module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Krishan, Jayalal Sarma, "On $CC^0$
   Lower Bounds for AND via Torus Polynomials", arXiv:2607.10236,
   https://arxiv.org/abs/2607.10236. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.Polynomial.ParityAmplifier
public import Papers.arxiv_2607_10236.Defs
import CslibFrontier.Foundations.Data.Nat.Choose.PrimePowerDvd
import CslibFrontier.Foundations.Data.Polynomial.CoeffSumBounds
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Modulus-Amplifying Polynomials and Lucas–Fermat Indicators

This module formalizes the multivariate `ℓ₁` coefficient norm `polyNorm1`, ordering-free elementary
symmetric and Lucas–Fermat prime-power `MOD_q` indicator polynomials, and Catalan base-`(X^2 - X)`
modulus-amplifying polynomials with shared-variable truncation factors from Sections 3, 4, and
Appendix A of Krishan and Sarma (`arXiv:2607.10236`) under standard Lean axioms.

## Main definitions

* `Papers.arxiv_2607_10236.polyNorm1`: `ℓ₁` coefficient norm `∑_d |coeff d|` on
  `MvPolynomial σ ℤ`.
* `Papers.arxiv_2607_10236.finsetEsymm`, `Papers.arxiv_2607_10236.finsetPrimePowIndicator`:
  ordering-free elementary symmetric and Lucas–Fermat `MOD_q` indicator polynomials over a finite
  wire subset `W : Finset σ`.
* `Papers.arxiv_2607_10236.catalanDigit`, `Papers.arxiv_2607_10236.catalanAmplifier`,
  `Papers.arxiv_2607_10236.catalanFactor`: Catalan base-`(X^2 - X)` modulus-amplifying digits
  (`‖d_t‖₁ ≤ 3 * 4 ^ t`) and shared-variable truncation factors.

## Main results

* `Papers.arxiv_2607_10236.eval_finsetPrimePowIndicator_modEq`: Lucas–Fermat congruence modulo
  `q.minFac` for `finsetPrimePowIndicator q W`.
* `Papers.arxiv_2607_10236.catalanAmplifier_eval_modEq_one_of_dvd`,
  `Papers.arxiv_2607_10236.catalanAmplifier_eval_modEq_zero_of_dvd_sub_one`: modulus-amplifying
  congruences modulo `R ^ M`.
* `Papers.arxiv_2607_10236.sumCoeffsBelow_prod_catalanFactor_modEq`: shared-variable truncated
  product congruence modulo `R ^ M`.

## References

* Vaibhav Krishan and Jayalal Sarma, *On $CC^0$ Lower Bounds for AND via Torus Polynomials*,
  `arXiv:2607.10236` (2026).
* Richard Beigel and Jun Tarui, *On ACC*, Computational Complexity 4 (1994), 350–366.
-/

public section

namespace Papers.arxiv_2607_10236

open Finset
open scoped BigOperators

/-! ### 1. Multivariate `ℓ₁` coefficient norm `polyNorm1` -/

/-- Multivariate `ℓ₁` coefficient norm `∑ d ∈ P.support, |P.coeff d|` of `P : MvPolynomial σ ℤ`. -/
@[expose] noncomputable def polyNorm1 {σ : Type*} (P : MvPolynomial σ ℤ) : ℕ :=
  ∑ d ∈ P.support, (P.coeff d).natAbs

@[simp]
theorem polyNorm1_zero {σ : Type*} : polyNorm1 (0 : MvPolynomial σ ℤ) = 0 := by
  simp [polyNorm1]

theorem polyNorm1_eq_sum_of_subset {σ : Type*} {P : MvPolynomial σ ℤ} {S : Finset (σ →₀ ℕ)}
    (hS : P.support ⊆ S) :
    polyNorm1 P = ∑ d ∈ S, (P.coeff d).natAbs :=
  Finset.sum_subset hS fun _ _ hd => by rw [MvPolynomial.notMem_support_iff.1 hd]; rfl

/-- Over `ℤ`, casting `polyNorm1 P` equals the sum of `|P.coeff d|` across `P.support`. -/
theorem cast_polyNorm1_eq_sum_abs {σ : Type*} (P : MvPolynomial σ ℤ) :
    (polyNorm1 P : ℤ) = ∑ d ∈ P.support, |P.coeff d| := by
  simp only [polyNorm1, Nat.cast_sum, Int.natCast_natAbs]

/-- Summing `(P.coeff d.1).natAbs` over the subtype `P.support` equals `polyNorm1 P`. -/
theorem sum_coe_support_natAbs_eq_polyNorm1 {σ : Type*} (P : MvPolynomial σ ℤ) :
    (∑ d : P.support, (P.coeff d.1).natAbs) = polyNorm1 P :=
  Finset.sum_coe_sort P.support (fun d => (P.coeff d).natAbs)

theorem polyNorm1_C {σ : Type*} (a : ℤ) :
    polyNorm1 (MvPolynomial.C a : MvPolynomial σ ℤ) = a.natAbs := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (MvPolynomial.C a : MvPolynomial σ ℤ).support = {0} := by
      ext d
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C, mem_singleton]
      split_ifs with h0
      · exact ⟨fun _ => h0.symm, fun _ => ha⟩
      · exact ⟨fun h => absurd rfl h, fun hd => absurd hd.symm h0⟩
    rw [polyNorm1, hsupp, sum_singleton, MvPolynomial.coeff_C, ite_eq_left rfl]

@[simp]
theorem polyNorm1_one {σ : Type*} : polyNorm1 (1 : MvPolynomial σ ℤ) = 1 :=
  polyNorm1_C 1

@[simp]
theorem polyNorm1_X {σ : Type*} (i : σ) : polyNorm1 (MvPolynomial.X i : MvPolynomial σ ℤ) = 1 := by
  classical
  rw [MvPolynomial.X, polyNorm1]
  have hsupp : (MvPolynomial.monomial (Finsupp.single i 1) (1 : ℤ)).support =
      {Finsupp.single i 1} := by
    ext d
    simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, eq_comm]
  rw [hsupp, sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl, Int.natAbs_one]

@[simp]
theorem polyNorm1_neg {σ : Type*} (P : MvPolynomial σ ℤ) : polyNorm1 (-P) = polyNorm1 P := by
  classical
  rw [polyNorm1_eq_sum_of_subset (S := P.support) (by intro d; simp [MvPolynomial.mem_support_iff]),
    polyNorm1]
  exact Finset.sum_congr rfl fun d _ => by simp

theorem polyNorm1_add_le {σ : Type*} (P Q : MvPolynomial σ ℤ) :
    polyNorm1 (P + Q) ≤ polyNorm1 P + polyNorm1 Q := by
  classical
  rw [polyNorm1_eq_sum_of_subset (MvPolynomial.support_add),
    polyNorm1_eq_sum_of_subset subset_union_left,
    polyNorm1_eq_sum_of_subset subset_union_right, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun d _ => by
    change (P.coeff d + Q.coeff d).natAbs ≤ _
    exact Int.natAbs_add_le _ _

theorem polyNorm1_sub_le {σ : Type*} (P Q : MvPolynomial σ ℤ) :
    polyNorm1 (P - Q) ≤ polyNorm1 P + polyNorm1 Q := by
  rw [sub_eq_add_neg, ← polyNorm1_neg Q]
  exact polyNorm1_add_le P (-Q)

theorem polyNorm1_sum_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polyNorm1 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, polyNorm1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha]
    exact (polyNorm1_add_le _ _).trans (Nat.add_le_add_left ih _)

theorem polyNorm1_monomial {σ : Type*} (d : σ →₀ ℕ) (a : ℤ) :
    polyNorm1 (MvPolynomial.monomial d a) = a.natAbs := by
  classical
  by_cases ha : a = 0
  · subst ha; simp
  · have hsupp : (MvPolynomial.monomial d a).support = {d} := by
      ext m
      simp [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial, ha, eq_comm]
    rw [polyNorm1, hsupp, sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl]

theorem polyNorm1_mul_le {σ : Type*} (P Q : MvPolynomial σ ℤ) :
    polyNorm1 (P * Q) ≤ polyNorm1 P * polyNorm1 Q := by
  classical
  conv_lhs => rw [P.as_sum, Q.as_sum, Finset.sum_mul_sum]
  refine (polyNorm1_sum_le _ _).trans ?_
  calc (∑ d₁ ∈ P.support, polyNorm1 (∑ d₂ ∈ Q.support,
          MvPolynomial.monomial d₁ (P.coeff d₁) * MvPolynomial.monomial d₂ (Q.coeff d₂)))
      ≤ ∑ d₁ ∈ P.support, ∑ d₂ ∈ Q.support,
          polyNorm1 (MvPolynomial.monomial (d₁ + d₂) (P.coeff d₁ * Q.coeff d₂)) :=
        Finset.sum_le_sum fun d₁ _ => (polyNorm1_sum_le _ _).trans
          (Finset.sum_le_sum fun d₂ _ => by rw [MvPolynomial.monomial_mul_monomial])
    _ = polyNorm1 P * polyNorm1 Q := by
        simp_rw [polyNorm1_monomial, Int.natAbs_mul]
        rw [← Finset.sum_mul_sum, polyNorm1, polyNorm1]

theorem polyNorm1_pow_le {σ : Type*} (P : MvPolynomial σ ℤ) (k : ℕ) :
    polyNorm1 (P ^ k) ≤ polyNorm1 P ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul_right _ ih)

theorem polyNorm1_prod_le {ι σ : Type*} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    polyNorm1 (∏ i ∈ s, f i) ≤ ∏ i ∈ s, polyNorm1 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, prod_insert ha]
    exact (polyNorm1_mul_le _ _).trans (Nat.mul_le_mul_left _ ih)

/-- On any `{0, 1}`-valued assignment `v : σ → ℤ`, `|eval v P| ≤ polyNorm1 P`. -/
theorem natAbs_eval_le_polyNorm1_of_boolVal {σ : Type*} (P : MvPolynomial σ ℤ) {v : σ → ℤ}
    (hv : ∀ i : σ, v i = 0 ∨ v i = 1) :
    (MvPolynomial.eval v P).natAbs ≤ polyNorm1 P := by
  classical
  conv_lhs => rw [P.as_sum, MvPolynomial.eval_sum]
  refine (Int.natAbs_sum_le _ _).trans ?_
  rw [polyNorm1]
  refine Finset.sum_le_sum fun d _ => ?_
  rw [MvPolynomial.eval_monomial, Int.natAbs_mul]
  have hprod : (d.prod fun i k => v i ^ k).natAbs ≤ 1 := by
    rw [Finsupp.prod]
    have h1 : ∀ i ∈ d.support, (v i ^ d i).natAbs ≤ 1 := fun i _ => by
      rcases hv i with h0 | h1
      · rw [h0]
        rcases Nat.eq_zero_or_pos (d i) with hk0 | hkpos <;> simp [*]
      · rw [h1, one_pow, Int.natAbs_one]
    have hp : (∏ i ∈ d.support, v i ^ d i).natAbs = ∏ i ∈ d.support, (v i ^ d i).natAbs := by
      induction d.support using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => rw [prod_insert ha, prod_insert ha, Int.natAbs_mul, ih]
    rw [hp]
    exact Finset.prod_le_one h1
  exact (Nat.mul_le_mul_left _ hprod).trans (Nat.mul_one _).le

/-! ### 2. Ordering-free `finsetEsymm` and prime-power Lucas–Fermat `MOD_q` indicators -/

theorem primePow_minFac_pow {q : ℕ} (hq : IsPrimePow q) :
    q.minFac.Prime ∧ 1 ≤ Nat.log q.minFac q ∧ q.minFac ^ Nat.log q.minFac q = q := by
  obtain ⟨r, k, hr_prime, hk_pos, hrk⟩ := (isPrimePow_nat_iff q).1 hq
  have hmin_prime : q.minFac.Prime := Nat.minFac_prime hq.ne_one
  have hdvd : q.minFac ∣ r ^ k := hrk ▸ Nat.minFac_dvd q
  have hreq : q.minFac = r :=
    ((hr_prime.dvd_iff_eq hmin_prime.ne_one).1 (hmin_prime.dvd_of_dvd_pow hdvd)).symm
  rw [hreq, ← hrk, Nat.log_pow hr_prime.one_lt k]
  exact ⟨hr_prime, hk_pos, rfl⟩

/-- Canonical `k`-th elementary symmetric polynomial over a wire subset `W : Finset σ`. -/
@[expose] noncomputable def finsetEsymm {σ : Type*} (W : Finset σ) (k : ℕ) : MvPolynomial σ ℤ :=
  ∑ S ∈ W.powersetCard k, ∏ i ∈ S, MvPolynomial.X i

theorem totalDegree_finsetEsymm_le {σ : Type*} (W : Finset σ) (k : ℕ) :
    (finsetEsymm W k).totalDegree ≤ k := by
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun S hS => ?_)
  have hcard : #S = k := (mem_powersetCard.1 hS).2
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  exact (sum_le_card_nsmul S (fun i => (MvPolynomial.X i : MvPolynomial σ ℤ).totalDegree) 1
    fun i _ => by simp).trans_eq (by simp [hcard])

theorem polyNorm1_finsetEsymm_le {σ : Type*} (W : Finset σ) (k : ℕ) :
    polyNorm1 (finsetEsymm W k) ≤ (#W).choose k := by
  refine (polyNorm1_sum_le _ _).trans ?_
  calc (∑ S ∈ W.powersetCard k, polyNorm1 (∏ i ∈ S, (MvPolynomial.X i : MvPolynomial σ ℤ)))
      ≤ ∑ _S ∈ W.powersetCard k, 1 := Finset.sum_le_sum fun S _ =>
        (polyNorm1_prod_le _ _).trans (by simp)
    _ = (#W).choose k := by simp [card_powersetCard]

theorem rename_finsetEsymm {σ τ : Type*} (e : σ ≃ τ) (W : Finset σ) (k : ℕ) :
    MvPolynomial.rename e (finsetEsymm W k) = finsetEsymm (W.map e.toEmbedding) k := by
  unfold finsetEsymm
  rw [map_sum, powersetCard_map]
  refine Finset.sum_nbij' (fun S => S.map e.toEmbedding) (fun T => T.map e.symm.toEmbedding)
    (fun S hS => mem_map.2 ⟨S, hS, rfl⟩)
    (fun T hT => by
      obtain ⟨S, hS, rfl⟩ := mem_map.1 hT
      convert hS using 1
      ext i; simp)
    (fun S _ => by ext i; simp)
    (fun T hT => by
      obtain ⟨S, _, rfl⟩ := mem_map.1 hT
      ext j; simp)
    (fun S _ => by
      rw [map_prod, prod_map]
      exact prod_congr rfl fun i _ => MvPolynomial.rename_X e i)

theorem eval_finsetEsymm_bool {σ : Type*} (W : Finset σ) (k : ℕ) (x : σ → Bool) :
    MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (x i)) (finsetEsymm W k) =
      ((#(W.filter fun i => x i = true)).choose k : ℤ) := by
  classical
  unfold finsetEsymm
  rw [MvPolynomial.eval_sum]
  set WT := W.filter fun i => x i = true
  have htermW : ∀ S ∈ W.powersetCard k,
      MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (x i))
        (∏ i ∈ S, MvPolynomial.X i) = if S ⊆ WT then (1 : ℤ) else 0 := by
    intro S hS
    have hSW : S ⊆ W := (mem_powersetCard.1 hS).1
    rw [MvPolynomial.eval_prod]
    split_ifs with hsub
    · exact prod_eq_one fun i hi => by simp [(mem_filter.1 (hsub hi)).2]
    · obtain ⟨i, hiS, hiWT⟩ := not_subset.1 hsub
      have hx : x i = false := by
        cases hxi : x i
        · rfl
        · exact absurd (mem_filter.2 ⟨hSW hiS, hxi⟩) hiWT
      exact prod_eq_zero hiS (by simp [hx])
  rw [Finset.sum_congr rfl htermW, ← sum_filter]
  have hfilt : (W.powersetCard k).filter (· ⊆ WT) = WT.powersetCard k := by
    ext S
    simp only [mem_filter, mem_powersetCard]
    exact ⟨fun ⟨⟨_, hc⟩, hST⟩ => ⟨hST, hc⟩,
      fun ⟨hST, hc⟩ => ⟨⟨hST.trans (filter_subset _ W), hc⟩, hST⟩⟩
  rw [hfilt, sum_const, card_powersetCard, nsmul_eq_mul, mul_one]

/-- Canonical Lucas–Fermat `MOD_q` indicator polynomial over `W : Finset σ` modulo `q.minFac`:
`∏_{t < log_r q} (1 - esymm_W(r ^ t) ^ (r - 1))`, of degree `≤ q - 1`. -/
@[expose] noncomputable def finsetPrimePowIndicator {σ : Type*} (q : ℕ) (W : Finset σ) :
    MvPolynomial σ ℤ :=
  let r := q.minFac
  let c := Nat.log r q
  ∏ t ∈ range c, (1 - finsetEsymm W (r ^ t) ^ (r - 1))

private theorem sum_geom_pred {r : ℕ} (hr : 1 ≤ r) (c : ℕ) :
    (∑ t ∈ range c, (r - 1) * r ^ t) = r ^ c - 1 := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [sum_range_succ, ih, pow_succ']
    have h1 : 1 ≤ r ^ c := Nat.one_le_pow c r hr
    have h2 := Nat.sub_mul r 1 (r ^ c)
    have h3 : r ^ c ≤ r * r ^ c := Nat.le_mul_of_pos_left _ hr
    rw [one_mul] at h2
    omega

theorem totalDegree_finsetPrimePowIndicator_le {σ : Type*} {q : ℕ} (hq : IsPrimePow q)
    (W : Finset σ) :
    (finsetPrimePowIndicator q W).totalDegree ≤ q - 1 := by
  obtain ⟨hr, _, hr_pow⟩ := primePow_minFac_pow hq
  unfold finsetPrimePowIndicator
  dsimp only
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  calc (∑ t ∈ range (Nat.log q.minFac q),
          (1 - finsetEsymm W (q.minFac ^ t) ^ (q.minFac - 1)).totalDegree)
      ≤ ∑ t ∈ range (Nat.log q.minFac q), (q.minFac - 1) * q.minFac ^ t := by
        refine Finset.sum_le_sum fun t _ => ?_
        refine (totalDegree_sub_le _ _).trans (max_le (by simp) ?_)
        exact (MvPolynomial.totalDegree_pow _ _).trans
          (Nat.mul_le_mul_left _ (totalDegree_finsetEsymm_le W _))
    _ = q.minFac ^ Nat.log q.minFac q - 1 := sum_geom_pred hr.pos _
    _ = q - 1 := by rw [hr_pow]

private theorem choose_le_pow_all (m k : ℕ) : m.choose k ≤ m ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [Nat.choose_eq_zero_of_lt hk, zero_pow hk.ne']
  calc m.choose k ≤ m.choose k * k.factorial :=
        Nat.le_mul_of_pos_right _ (Nat.factorial_pos k)
    _ = m.descFactorial k := (Nat.descFactorial_eq_factorial_mul_choose m k).symm |>
        fun h => by rw [mul_comm, h]
    _ ≤ m ^ k := Nat.descFactorial_le_pow m k

theorem polyNorm1_one_sub_finsetPrimePowIndicator_le {σ : Type*} {q s : ℕ} (hq : IsPrimePow q)
    {W : Finset σ} (hW : #W ≤ s) :
    polyNorm1 (1 - finsetPrimePowIndicator q W) ≤ (s + 2) ^ q := by
  obtain ⟨hr, _, hr_pow⟩ := primePow_minFac_pow hq
  have hq1 : 1 ≤ q := hq.pos
  have hprod : polyNorm1 (finsetPrimePowIndicator q W) ≤ (s + 1) ^ (q - 1) := by
    unfold finsetPrimePowIndicator
    dsimp only
    refine (polyNorm1_prod_le _ _).trans ?_
    calc (∏ t ∈ range (Nat.log q.minFac q),
            polyNorm1 (1 - finsetEsymm W (q.minFac ^ t) ^ (q.minFac - 1)))
        ≤ ∏ t ∈ range (Nat.log q.minFac q),
            (s + 1) ^ ((q.minFac - 1) * q.minFac ^ t) := by
          refine Finset.prod_le_prod fun t _ => ?_
          have he : polyNorm1 (finsetEsymm W (q.minFac ^ t)) ≤ s ^ (q.minFac ^ t) :=
            (polyNorm1_finsetEsymm_le W _).trans
              ((choose_le_pow_all _ _).trans (Nat.pow_le_pow_left hW _))
          have hp : polyNorm1 (finsetEsymm W (q.minFac ^ t) ^ (q.minFac - 1)) ≤
              s ^ ((q.minFac - 1) * q.minFac ^ t) :=
            (polyNorm1_pow_le _ _).trans
              ((Nat.pow_le_pow_left he _).trans_eq (by rw [← pow_mul, mul_comm]))
          have hpow_pos : 1 ≤ (q.minFac - 1) * q.minFac ^ t :=
            Nat.mul_pos (Nat.sub_pos_of_lt hr.one_lt) (Nat.pow_pos hr.pos)
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega :
            (q.minFac - 1) * q.minFac ^ t ≠ 0)
          calc polyNorm1 (1 - finsetEsymm W (q.minFac ^ t) ^ (q.minFac - 1))
              ≤ 1 + s ^ ((q.minFac - 1) * q.minFac ^ t) :=
                (polyNorm1_sub_le _ _).trans (by rw [polyNorm1_one]; exact Nat.add_le_add_left hp 1)
            _ = s ^ (k + 1) + 1 := by rw [hk, add_comm]
            _ ≤ (s + 1) ^ (k + 1) := by
                rcases Nat.eq_zero_or_pos s with rfl | hs
                · simp
                · exact add_one_pow_ge_pow_add_one hs k
            _ = (s + 1) ^ ((q.minFac - 1) * q.minFac ^ t) := congr_arg ((s + 1) ^ ·) hk.symm
      _ = (s + 1) ^ (∑ t ∈ range (Nat.log q.minFac q), (q.minFac - 1) * q.minFac ^ t) :=
          Finset.prod_pow_eq_pow_sum _ _ _
      _ = (s + 1) ^ (q - 1) := by rw [sum_geom_pred hr.pos, hr_pow]
  calc polyNorm1 (1 - finsetPrimePowIndicator q W)
      ≤ 1 + (s + 1) ^ (q - 1) :=
        (polyNorm1_sub_le _ _).trans (by rw [polyNorm1_one]; exact Nat.add_le_add_left hprod 1)
    _ ≤ 2 * (s + 1) ^ (q - 1) := by
        have : 1 ≤ (s + 1) ^ (q - 1) := Nat.one_le_pow _ _ (by omega)
        omega
    _ ≤ (s + 2) * (s + 2) ^ (q - 1) :=
        Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    _ = (s + 2) ^ q := by rw [← pow_succ', Nat.sub_add_cancel hq1]

theorem rename_finsetPrimePowIndicator {σ τ : Type*} (e : σ ≃ τ) (q : ℕ) (W : Finset σ) :
    MvPolynomial.rename e (finsetPrimePowIndicator q W) =
      finsetPrimePowIndicator q (W.map e.toEmbedding) := by
  unfold finsetPrimePowIndicator
  dsimp only
  rw [map_prod]
  refine prod_congr rfl fun t _ => ?_
  rw [map_sub, map_one, map_pow, rename_finsetEsymm]

private def suppSub {σ : Type*} (W : Finset σ) (P : MvPolynomial σ ℤ) : Prop :=
  ∀ d ∈ P.support, ∀ u ∈ d.support, u ∈ W

private theorem suppSub_one {σ : Type*} (W : Finset σ) : suppSub W 1 := fun d hd u hu => by
  classical
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hd
  split_ifs at hd with h0
  · simp [← h0] at hu
  · exact absurd rfl hd

private theorem suppSub_X {σ : Type*} {W : Finset σ} {i : σ} (hi : i ∈ W) :
    suppSub W (MvPolynomial.X i) := fun d hd u hu => by
  classical
  rw [MvPolynomial.X, MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial] at hd
  split_ifs at hd with hdg
  · subst hdg
    rw [Finsupp.mem_support_iff] at hu
    by_cases hui : u = i
    · subst hui; exact hi
    · simp [hui] at hu
  · exact absurd rfl hd

private theorem suppSub_add {σ : Type*} {W : Finset σ} {P Q : MvPolynomial σ ℤ}
    (hP : suppSub W P) (hQ : suppSub W Q) : suppSub W (P + Q) := fun d hd => by
  classical
  rcases mem_union.1 (MvPolynomial.support_add hd) with hdP | hdQ
  · exact hP d hdP
  · exact hQ d hdQ

private theorem suppSub_sub {σ : Type*} {W : Finset σ} {P Q : MvPolynomial σ ℤ}
    (hP : suppSub W P) (hQ : suppSub W Q) : suppSub W (P - Q) := by
  rw [sub_eq_add_neg]
  refine suppSub_add hP fun d hd => ?_
  rw [MvPolynomial.mem_support_iff] at hd
  exact hQ d (MvPolynomial.mem_support_iff.2 fun h0 =>
    hd (by change -Q.coeff d = 0; rw [h0, neg_zero]))

open scoped Pointwise in
private theorem suppSub_mul {σ : Type*} {W : Finset σ} {P Q : MvPolynomial σ ℤ}
    (hP : suppSub W P) (hQ : suppSub W Q) : suppSub W (P * Q) := fun d hd u hu => by
  classical
  obtain ⟨d₁, hd₁, d₂, hd₂, rfl⟩ := mem_add.1 (MvPolynomial.support_mul P Q hd)
  rcases mem_union.1 (Finsupp.support_add hu) with hu₁ | hu₂
  · exact hP d₁ hd₁ u hu₁
  · exact hQ d₂ hd₂ u hu₂

private theorem suppSub_pow {σ : Type*} {W : Finset σ} {P : MvPolynomial σ ℤ}
    (hP : suppSub W P) (k : ℕ) : suppSub W (P ^ k) := by
  induction k with
  | zero => exact suppSub_one W
  | succ k ih => rw [pow_succ]; exact suppSub_mul ih hP

private theorem suppSub_sum {ι σ : Type*} {W : Finset σ} (s : Finset ι)
    {f : ι → MvPolynomial σ ℤ} (hf : ∀ x ∈ s, suppSub W (f x)) :
    suppSub W (∑ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro d hd; simp at hd
  | insert a s ha ih =>
    rw [sum_insert ha]
    exact suppSub_add (hf a (mem_insert_self a s)) (ih fun x hx => hf x (mem_insert_of_mem hx))

private theorem suppSub_prod {ι σ : Type*} {W : Finset σ} (s : Finset ι)
    {f : ι → MvPolynomial σ ℤ} (hf : ∀ x ∈ s, suppSub W (f x)) :
    suppSub W (∏ x ∈ s, f x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact suppSub_one W
  | insert a s ha ih =>
    rw [prod_insert ha]
    exact suppSub_mul (hf a (mem_insert_self a s)) (ih fun x hx => hf x (mem_insert_of_mem hx))

/-- Every variable in the support of any monomial of `finsetPrimePowIndicator q W` belongs to
`W`. -/
theorem mem_of_mem_support_finsetPrimePowIndicator {σ : Type*} {q : ℕ} {W : Finset σ}
    {d : σ →₀ ℕ} (hd : d ∈ (finsetPrimePowIndicator q W).support) {u : σ} (hu : u ∈ d.support) :
    u ∈ W := by
  refine (?_ : suppSub W (finsetPrimePowIndicator q W)) d hd u hu
  unfold finsetPrimePowIndicator finsetEsymm
  dsimp only
  refine suppSub_prod _ fun _ _ => suppSub_sub (suppSub_one W) (suppSub_pow ?_ _)
  exact suppSub_sum _ fun S hS =>
    suppSub_prod S fun i hi => suppSub_X ((mem_powersetCard.1 hS).1 hi)

theorem eval_finsetPrimePowIndicator_modEq {σ : Type*} {q : ℕ} (hq : IsPrimePow q)
    (W : Finset σ) (x : σ → Bool) :
    MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (x i)) (finsetPrimePowIndicator q W) ≡
      Cslib.BitString.bitVal ℤ (decide (#(W.filter fun i => x i = true) % q = 0))
        [ZMOD (q.minFac : ℤ)] := by
  obtain ⟨hr, hc_pos, hr_pow⟩ := primePow_minFac_pow hq
  set r := q.minFac
  set c := Nat.log r q
  set wt := #(W.filter fun i => x i = true)
  unfold finsetPrimePowIndicator
  dsimp only
  rw [MvPolynomial.eval_prod]
  have hfactor (t : ℕ) :
      MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (x i))
        (1 - finsetEsymm W (r ^ t) ^ (r - 1)) ≡
        (if r ∣ wt.choose (r ^ t) then 1 else 0) [ZMOD (r : ℤ)] := by
    rw [map_sub, map_one, map_pow, eval_finsetEsymm_bool]
    set z : ℤ := (wt.choose (r ^ t) : ℤ)
    split_ifs with hdvd
    · have hrz : (r : ℤ) ∣ z := by dsimp only [z]; exact_mod_cast hdvd
      have hpow : (r : ℤ) ∣ z ^ (r - 1) := dvd_pow hrz (Nat.sub_ne_zero_of_lt hr.one_lt)
      rw [Int.modEq_iff_dvd]
      simpa using hpow
    · have hcop : IsCoprime z (r : ℤ) := by
        rw [isCoprime_comm, (Nat.prime_iff_prime_int.mp hr).coprime_iff_not_dvd]
        exact fun h => hdvd (by dsimp only [z] at h; exact_mod_cast h)
      have hfermat := Int.ModEq.pow_card_sub_one_eq_one hr hcop
      simpa using (Int.ModEq.sub_left 1 hfermat).trans (by simp)
  have hprod : (∏ t ∈ range c, MvPolynomial.eval (fun i => Cslib.BitString.bitVal ℤ (x i))
      (1 - finsetEsymm W (r ^ t) ^ (r - 1))) ≡
      (∏ t ∈ range c, if r ∣ wt.choose (r ^ t) then (1 : ℤ) else 0) [ZMOD (r : ℤ)] :=
    Int.ModEq.prod fun t _ => hfactor t
  refine hprod.trans ?_
  have hdvd_iff : q ∣ wt ↔ ∀ t < c, r ∣ wt.choose (r ^ t) := by
    rw [← hr_pow]
    exact Nat.pow_dvd_iff_forall_dvd_choose hr c wt
  by_cases hqw : wt % q = 0
  · have hall : ∀ t ∈ range c, r ∣ wt.choose (r ^ t) :=
      fun t ht => (hdvd_iff.1 (Nat.dvd_of_mod_eq_zero hqw)) t (mem_range.1 ht)
    rw [decide_eq_true hqw, Cslib.BitString.bitVal_true,
      Finset.prod_eq_one fun t ht => ite_eq_left (hall t ht)]
  · have hnot : ¬ ∀ t < c, r ∣ wt.choose (r ^ t) :=
      fun h => hqw (Nat.mod_eq_zero_of_dvd (hdvd_iff.2 h))
    push Not at hnot
    obtain ⟨t₀, ht₀, hndvd⟩ := hnot
    rw [decide_eq_false hqw, Cslib.BitString.bitVal_false,
      Finset.prod_eq_zero (mem_range.2 ht₀) (ite_eq_right hndvd)]

/-! ### 3. Explicit Catalan base-`(X^2 - X)` modulus amplifier and shared-`V` truncation -/

/-- The `t`-th linear digit in the Catalan expansion of the Beigel–Tarui modulus amplifier in powers
of `X ^ 2 - X`, with `‖catalanDigit t‖₁ ≤ 3 * 4 ^ t` independent of `M`. -/
noncomputable def catalanDigit : ℕ → Polynomial ℤ
  | 0 => 1 - Polynomial.X
  | k + 1 => (-1 : Polynomial ℤ) ^ (k + 1) *
      (Nat.choose (2 * k + 1) k : Polynomial ℤ) * (1 - 2 * Polynomial.X)

/-- The `M`-th Catalan modulus-amplifying polynomial
`∑ t ∈ range M, catalanDigit t * (X ^ 2 - X) ^ t` in `ℤ[X]`. -/
noncomputable def catalanAmplifier (M : ℕ) : Polynomial ℤ :=
  ∑ t ∈ range M, catalanDigit t * (Polynomial.X ^ 2 - Polynomial.X) ^ t

theorem natDegree_catalanDigit_le (t : ℕ) : (catalanDigit t).natDegree ≤ 1 := by
  rcases t with _ | k
  · rw [catalanDigit, sub_eq_add_neg]
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  · rw [catalanDigit]
    have hconst : ((-1 : Polynomial ℤ) ^ (k + 1) *
        (Nat.choose (2 * k + 1) k : Polynomial ℤ)) =
        Polynomial.C ((-1 : ℤ) ^ (k + 1) * (Nat.choose (2 * k + 1) k : ℤ)) := by
      simp
    rw [hconst]
    refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [sub_eq_add_neg, show (2 : Polynomial ℤ) = Polynomial.C 2 by simp]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      (by rw [Polynomial.natDegree_neg]; exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)))

theorem coeffNorm1_catalanDigit_le (t : ℕ) :
    Polynomial.coeffNorm1 (catalanDigit t) ≤ 3 * 4 ^ t := by
  rcases t with _ | k
  · have h : catalanDigit 0 = Polynomial.C 1 - Polynomial.X := by simp [catalanDigit]
    rw [h]
    have := Polynomial.coeffNorm1_sub_le (Polynomial.C (1 : ℤ)) Polynomial.X
    rw [Polynomial.coeffNorm1_C, Polynomial.coeffNorm1_X] at this
    omega
  · have hconst : (-1 : Polynomial ℤ) ^ (k + 1) *
        (Nat.choose (2 * k + 1) k : Polynomial ℤ) * (1 - 2 * Polynomial.X) =
        Polynomial.C ((-1 : ℤ) ^ (k + 1) * (Nat.choose (2 * k + 1) k : ℤ)) *
          (Polynomial.C 1 - Polynomial.C 2 * Polynomial.X) := by
      simp
    rw [catalanDigit, hconst]
    have hu : Polynomial.coeffNorm1
        (Polynomial.C (1 : ℤ) - Polynomial.C 2 * Polynomial.X) ≤ 3 := by
      refine (Polynomial.coeffNorm1_sub_le _ _).trans ?_
      rw [Polynomial.coeffNorm1_C]
      have h2 := Polynomial.coeffNorm1_C_mul_le (2 : ℤ) Polynomial.X
      rw [Polynomial.coeffNorm1_X] at h2
      omega
    have hc : ((-1 : ℤ) ^ (k + 1) * (Nat.choose (2 * k + 1) k : ℤ)).natAbs ≤ 4 ^ (k + 1) := by
      rw [Int.natAbs_mul, Int.natAbs_pow, show (-1 : ℤ).natAbs = 1 by rfl, one_pow, one_mul,
        Int.natAbs_natCast]
      calc Nat.choose (2 * k + 1) k ≤ 2 ^ (2 * k + 1) := Nat.choose_le_two_pow _ _
        _ ≤ 2 ^ (2 * (k + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
        _ = 4 ^ (k + 1) := by rw [pow_mul]; rfl
    exact (Polynomial.coeffNorm1_C_mul_le _ _).trans
      ((Nat.mul_le_mul hc hu).trans_eq (Nat.mul_comm _ _))

private theorem derivative_catalanAmplifier (m : ℕ) :
    (catalanAmplifier (m + 1)).derivative =
      (-1 : Polynomial ℤ) ^ (m + 1) * ((2 * m + 1 : ℕ) : Polynomial ℤ) *
        (Nat.choose (2 * m) m : Polynomial ℤ) * (Polynomial.X ^ 2 - Polynomial.X) ^ m := by
  induction m with
  | zero =>
    simp [catalanAmplifier, catalanDigit]
  | succ m ih =>
    rw [catalanAmplifier, sum_range_succ, map_add, ← catalanAmplifier, ih]
    set h : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.X
    set u : Polynomial ℤ := 1 - 2 * Polynomial.X
    have hu_deriv : u.derivative = -2 := by
      simp [u, map_sub]
    have hh_deriv : h.derivative = -u := by
      simp only [h, u, map_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X,
        Nat.cast_ofNat, Polynomial.C_ofNat]
      ring
    have hu_sq : u ^ 2 = 1 + 4 * h := by
      simp only [u, h]
      ring
    have hterm_deriv : (catalanDigit (m + 1) * h ^ (m + 1)).derivative =
        (-1 : Polynomial ℤ) ^ (m + 1) * (Nat.choose (2 * m + 1) m : Polynomial ℤ) *
          (-((m + 1 : ℕ) : Polynomial ℤ) * h ^ m -
            ((4 * m + 6 : ℕ) : Polynomial ℤ) * h ^ (m + 1)) := by
      change ((-1 : Polynomial ℤ) ^ (m + 1) * (Nat.choose (2 * m + 1) m : Polynomial ℤ) * u *
        h ^ (m + 1)).derivative = _
      have hc_deriv : ((-1 : Polynomial ℤ) ^ (m + 1) *
          (Nat.choose (2 * m + 1) m : Polynomial ℤ)).derivative = 0 := by
        have hC : (-1 : Polynomial ℤ) ^ (m + 1) * (Nat.choose (2 * m + 1) m : Polynomial ℤ) =
            Polynomial.C ((-1 : ℤ) ^ (m + 1) * (Nat.choose (2 * m + 1) m : ℤ)) := by simp
        rw [hC, Polynomial.derivative_C]
      rw [mul_assoc ((-1 : Polynomial ℤ) ^ (m + 1) * _), Polynomial.derivative_mul, hc_deriv,
        zero_mul, zero_add, Polynomial.derivative_mul, hu_deriv,
        Polynomial.derivative_pow, hh_deriv]
      simp only [Nat.add_sub_cancel, Polynomial.C_eq_natCast]
      have hpow_u : u * (↑(m + 1) * h ^ m * -u) = -((m + 1 : ℕ) : Polynomial ℤ) * u ^ 2 * h ^ m :=
        by ring
      rw [hpow_u, hu_sq]
      push_cast
      ring
    rw [hterm_deriv]
    have hid1 : (2 * m + 1) * Nat.choose (2 * m) m = (m + 1) * Nat.choose (2 * m + 1) m := by
      have h1 := Nat.choose_mul_succ_eq (2 * m) m
      have hsub : 2 * m + 1 - m = m + 1 := by omega
      rw [hsub] at h1
      linarith
    have hid2 : 2 * Nat.choose (2 * m + 1) m = Nat.choose (2 * (m + 1)) (m + 1) := by
      have heq : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [heq, Nat.choose_succ_succ, Nat.choose_symm_half]
      ring
    have hid1Z : ((2 * m + 1 : ℕ) : Polynomial ℤ) * (Nat.choose (2 * m) m : Polynomial ℤ) =
        ((m + 1 : ℕ) : Polynomial ℤ) * (Nat.choose (2 * m + 1) m : Polynomial ℤ) := by
      exact_mod_cast hid1
    have hid2Z : ((4 * m + 6 : ℕ) : Polynomial ℤ) * (Nat.choose (2 * m + 1) m : Polynomial ℤ) =
        ((2 * (m + 1) + 1 : ℕ) : Polynomial ℤ) *
          (Nat.choose (2 * (m + 1)) (m + 1) : Polynomial ℤ) := by
      have hnat : (4 * m + 6) * Nat.choose (2 * m + 1) m =
          (2 * (m + 1) + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by
        calc (4 * m + 6) * Nat.choose (2 * m + 1) m
            = (2 * (m + 1) + 1) * (2 * Nat.choose (2 * m + 1) m) := by ring
          _ = (2 * (m + 1) + 1) * Nat.choose (2 * (m + 1)) (m + 1) := by rw [hid2]
      exact_mod_cast hnat
    rw [pow_succ (-1 : Polynomial ℤ) (m + 1)]
    linear_combination h ^ m * (-1 : Polynomial ℤ) ^ (m + 1) * hid1Z +
      h ^ (m + 1) * (-1 : Polynomial ℤ) ^ (m + 2) * hid2Z

theorem X_pow_dvd_one_sub_catalanAmplifier {M : ℕ} (hM : 1 ≤ M) :
    (Polynomial.X : Polynomial ℤ) ^ M ∣ 1 - catalanAmplifier M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [Polynomial.X_pow_dvd_iff]
  intro j hj
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · rw [Polynomial.coeff_sub, catalanAmplifier, sum_range_succ' _ m, catalanDigit]
    have hsum0 : (∑ t ∈ range m, (catalanDigit (t + 1) *
        (Polynomial.X ^ 2 - Polynomial.X) ^ (t + 1)).coeff 0) = 0 := by
      refine Finset.sum_eq_zero fun t _ => ?_
      have hdvd : Polynomial.X ^ 1 ∣ catalanDigit (t + 1) *
          (Polynomial.X ^ 2 - Polynomial.X) ^ (t + 1) := by
        refine dvd_mul_of_dvd_right ?_ _
        rw [pow_one]
        exact dvd_pow (by refine ⟨Polynomial.X - 1, by ring⟩) (by omega)
      exact (Polynomial.X_pow_dvd_iff.1 hdvd) 0 (by omega)
    rw [Polynomial.coeff_add, Polynomial.finsetSum_coeff, hsum0, zero_add]
    simp
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
    have hderiv_dvd : (Polynomial.X : Polynomial ℤ) ^ m ∣
        (1 - catalanAmplifier (m + 1)).derivative := by
      rw [map_sub, Polynomial.derivative_one, zero_sub, dvd_neg, derivative_catalanAmplifier]
      refine dvd_mul_of_dvd_right ?_ _
      have hX : (Polynomial.X : Polynomial ℤ) ∣ Polynomial.X ^ 2 - Polynomial.X :=
        ⟨Polynomial.X - 1, by ring⟩
      exact pow_dvd_pow_of_dvd hX m
    have hcoeff0 : ((1 - catalanAmplifier (m + 1)).derivative).coeff k = 0 :=
      (Polynomial.X_pow_dvd_iff.1 hderiv_dvd) k (by omega)
    rw [Polynomial.coeff_derivative] at hcoeff0
    have hne : ((k : ℤ) + 1) ≠ 0 := by omega
    exact (mul_eq_zero.1 hcoeff0).resolve_right hne

private theorem catalanAmplifier_comp_one_sub_X {M : ℕ} (hM : 1 ≤ M) :
    (catalanAmplifier M).comp (1 - Polynomial.X) = 1 - catalanAmplifier M := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
  rw [catalanAmplifier, sum_range_succ' _ m, Polynomial.add_comp, Polynomial.sum_comp]
  have hh_comp : (Polynomial.X ^ 2 - Polynomial.X : Polynomial ℤ).comp (1 - Polynomial.X) =
      Polynomial.X ^ 2 - Polynomial.X := by
    simp only [Polynomial.sub_comp, Polynomial.pow_comp, Polynomial.X_comp]
    ring
  have h0 : (catalanDigit 0 * (Polynomial.X ^ 2 - Polynomial.X) ^ 0).comp (1 - Polynomial.X) =
      1 - catalanDigit 0 * (Polynomial.X ^ 2 - Polynomial.X) ^ 0 := by
    simp only [catalanDigit, pow_zero, mul_one, Polynomial.sub_comp, Polynomial.one_comp,
      Polynomial.X_comp]
  have hsucc (t : ℕ) : (catalanDigit (t + 1) *
      (Polynomial.X ^ 2 - Polynomial.X) ^ (t + 1)).comp (1 - Polynomial.X) =
      -(catalanDigit (t + 1) * (Polynomial.X ^ 2 - Polynomial.X) ^ (t + 1)) := by
    have hu_comp : (1 - 2 * Polynomial.X : Polynomial ℤ).comp (1 - Polynomial.X) =
        -(1 - 2 * Polynomial.X) := by
      simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.ofNat_comp, Polynomial.X_comp]
      ring
    have hc_comp : ((-1 : Polynomial ℤ) ^ (t + 1) *
        (Nat.choose (2 * t + 1) t : Polynomial ℤ)).comp (1 - Polynomial.X) =
        (-1 : Polynomial ℤ) ^ (t + 1) * (Nat.choose (2 * t + 1) t : Polynomial ℤ) := by
      have hC : (-1 : Polynomial ℤ) ^ (t + 1) * (Nat.choose (2 * t + 1) t : Polynomial ℤ) =
          Polynomial.C ((-1 : ℤ) ^ (t + 1) * (Nat.choose (2 * t + 1) t : ℤ)) := by simp
      rw [hC, Polynomial.C_comp]
    rw [catalanDigit, Polynomial.mul_comp, Polynomial.mul_comp, hc_comp, hu_comp,
      Polynomial.pow_comp, hh_comp]
    ring
  rw [h0, Finset.sum_congr rfl fun t _ => hsucc t, Finset.sum_neg_distrib]
  ring

theorem one_sub_X_pow_dvd_catalanAmplifier (M : ℕ) :
    (1 - Polynomial.X : Polynomial ℤ) ^ M ∣ catalanAmplifier M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · simp [catalanAmplifier]
  obtain ⟨Q, hQ⟩ := X_pow_dvd_one_sub_catalanAmplifier hM
  refine ⟨Q.comp (1 - Polynomial.X), ?_⟩
  have hcomp := congr_arg (fun P : Polynomial ℤ => P.comp (1 - Polynomial.X)) hQ
  rw [Polynomial.sub_comp, Polynomial.one_comp, catalanAmplifier_comp_one_sub_X hM,
    Polynomial.mul_comp, Polynomial.pow_comp, Polynomial.X_comp] at hcomp
  linear_combination hcomp

theorem catalanAmplifier_eval_modEq_one_of_dvd {M : ℕ} (hM : 1 ≤ M) {m y : ℤ} (hy : m ∣ y) :
    (catalanAmplifier M).eval y ≡ 1 [ZMOD m ^ M] := by
  rw [Int.modEq_iff_dvd]
  refine (pow_dvd_pow_of_dvd hy M).trans ?_
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_sub, Polynomial.eval_one,
    Polynomial.eval_pow, Polynomial.eval_X] using
    _root_.map_dvd (Polynomial.evalRingHom y) (X_pow_dvd_one_sub_catalanAmplifier hM)

theorem catalanAmplifier_eval_modEq_zero_of_dvd_sub_one (M : ℕ) {m y : ℤ} (hy : m ∣ y - 1) :
    (catalanAmplifier M).eval y ≡ 0 [ZMOD m ^ M] := by
  rw [Int.modEq_iff_dvd, zero_sub, dvd_neg]
  refine (pow_dvd_pow_of_dvd (neg_sub y 1 ▸ dvd_neg.2 hy) M).trans ?_
  simpa only [Polynomial.coe_evalRingHom, Polynomial.eval_pow, Polynomial.eval_sub,
    Polynomial.eval_one, Polynomial.eval_X] using
    _root_.map_dvd (Polynomial.evalRingHom y) (one_sub_X_pow_dvd_catalanAmplifier M)

/-- Shared-`V` Catalan series factor `∑ t ∈ range M, C (d_t(z) * (z ^ 2 - z) ^ t) * X ^ t` in
`A[X]` (`X` represents the shared formal truncation marker `V`). -/
noncomputable def catalanFactor {A : Type*} [CommRing A] (M : ℕ) (z : A) : Polynomial A :=
  ∑ t ∈ range M,
    Polynomial.C (Polynomial.evalInt z (catalanDigit t) * (z ^ 2 - z) ^ t) * Polynomial.X ^ t

theorem coeff_catalanFactor {A : Type*} [CommRing A] (M : ℕ) (z : A) (s : ℕ) :
    (catalanFactor M z).coeff s =
      if s < M then Polynomial.evalInt z (catalanDigit s) * (z ^ 2 - z) ^ s else 0 := by
  rw [catalanFactor, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_range]

theorem eval_one_catalanFactor {A : Type*} [CommRing A] (M : ℕ) (z : A) :
    (catalanFactor M z).eval 1 = Polynomial.evalInt z (catalanAmplifier M) := by
  rw [catalanFactor, ← Polynomial.coe_evalRingHom, map_sum, catalanAmplifier,
    Polynomial.evalInt, ← Polynomial.coe_eval₂RingHom, map_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one, Polynomial.evalInt,
    Polynomial.coe_eval₂RingHom, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_sub, Polynomial.eval₂_X]

/-- Shared-`V` Catalan truncation modulo `r ^ M` for an arbitrary modulus `r`! -/
theorem sumCoeffsBelow_prod_catalanFactor_modEq {ι : Type*} (I : Finset ι) {M : ℕ} (hM : 1 ≤ M)
    (r : ℤ) (z : ι → ℤ) (b : ι → Bool)
    (hz : ∀ i ∈ I, z i ≡ (if b i then 0 else 1) [ZMOD r]) :
    Polynomial.sumCoeffsBelow M (∏ i ∈ I, catalanFactor M (z i)) ≡
      Cslib.BitString.bitVal ℤ (decide (∀ i ∈ I, b i = true)) [ZMOD r ^ M] := by
  have hdvd_factor : ∀ i ∈ I, ∀ s : ℕ, r ^ s ∣ (catalanFactor M (z i)).coeff s := by
    intro i hi s
    rw [coeff_catalanFactor]
    split_ifs with hs
    · refine dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd ?_ s) _
      have hzi := hz i hi
      cases hbi : b i
      · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hzi
        have hd1 : r ∣ z i - 1 := by simpa [sub_eq_add_neg] using Int.modEq_iff_dvd.1 hzi.symm
        have hfac : z i ^ 2 - z i = z i * (z i - 1) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_right hd1 _
      · simp only [hbi, ↓reduceIte] at hzi
        have hd0 : r ∣ z i := by simpa using Int.modEq_iff_dvd.1 hzi.symm
        have hfac : z i ^ 2 - z i = z i * (z i - 1) := by ring
        rw [hfac]
        exact dvd_mul_of_dvd_left hd0 _
    · exact dvd_zero _
  have hdvd_prod : ∀ s : ℕ, r ^ s ∣ (∏ i ∈ I, catalanFactor M (z i)).coeff s := by
    classical
    induction I using Finset.induction_on with
    | empty =>
      intro s
      rw [prod_empty, Polynomial.coeff_one]
      split_ifs with hs <;> simp [hs]
    | insert a s ha ih =>
      intro t
      rw [prod_insert ha, Polynomial.coeff_mul]
      refine dvd_sum fun ij hij => ?_
      rw [mem_antidiagonal] at hij
      rw [← hij, pow_add]
      exact mul_dvd_mul (hdvd_factor a (mem_insert_self a s) ij.1)
        (ih (fun i hi => hz i (mem_insert_of_mem hi))
          (fun i hi => hdvd_factor i (mem_insert_of_mem hi)) ij.2)
  set P_prod := ∏ i ∈ I, catalanFactor M (z i)
  have htrunc : Polynomial.sumCoeffsBelow M P_prod ≡ P_prod.eval 1 [ZMOD r ^ M] := by
    rw [Polynomial.eval_eq_sum_range'
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_right M _))]
    simp only [one_pow, mul_one]
    rw [← sum_range_add_sum_Ico _ (le_max_left M _), Polynomial.sumCoeffsBelow, Int.modEq_iff_dvd,
      add_sub_cancel_left]
    exact dvd_sum fun s hs => (pow_dvd_pow r (mem_Ico.1 hs).1).trans (hdvd_prod s)
  refine htrunc.trans ?_
  dsimp only [P_prod]
  rw [Polynomial.eval_prod]
  have heval_each : ∀ i ∈ I, (catalanFactor M (z i)).eval 1 ≡
      (if b i then (1 : ℤ) else 0) [ZMOD r ^ M] := by
    intro i hi
    rw [eval_one_catalanFactor, Polynomial.evalInt_int]
    have hzi := hz i hi
    cases hbi : b i
    · simp only [hbi, Bool.false_eq_true, ↓reduceIte] at hzi ⊢
      exact catalanAmplifier_eval_modEq_zero_of_dvd_sub_one M
        (by simpa [sub_eq_add_neg] using Int.modEq_iff_dvd.1 hzi.symm)
    · simp only [hbi, ↓reduceIte] at hzi ⊢
      exact catalanAmplifier_eval_modEq_one_of_dvd hM
        (by simpa using Int.modEq_iff_dvd.1 hzi.symm)
  refine (Int.ModEq.prod heval_each).trans ?_
  by_cases hall : ∀ i ∈ I, b i = true
  · rw [decide_eq_true hall, Cslib.BitString.bitVal_true,
      Finset.prod_eq_one fun i hi => ite_eq_left (hall i hi)]
  · push Not at hall
    obtain ⟨i, hi, hbi⟩ := hall
    rw [decide_eq_false (by push Not; exact ⟨i, hi, hbi⟩), Cslib.BitString.bitVal_false,
      Finset.prod_eq_zero hi (ite_eq_right hbi)]

theorem totalDegree_sumCoeffsBelow_prod_catalanFactor_le {ι σ R : Type*} [CommRing R]
    (I : Finset ι) (M : ℕ) {z : ι → MvPolynomial σ R} {d : ℕ}
    (hz : ∀ i ∈ I, (z i).totalDegree ≤ d) :
    (Polynomial.sumCoeffsBelow M (∏ i ∈ I, catalanFactor M (z i))).totalDegree ≤
      d * (#I + 2 * (M - 1)) := by
  have hsingle {i : ι} (hi : i ∈ I) (s : ℕ) :
      ((catalanFactor M (z i)).coeff s).totalDegree ≤ d + 2 * d * s := by
    rw [coeff_catalanFactor]
    split_ifs with hs
    · refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
      · exact Polynomial.totalDegree_evalInt_of_natDegree_le_one (natDegree_catalanDigit_le s)
          (hz i hi)
      · have hz2 : (z i ^ 2 - z i).totalDegree ≤ 2 * d := by
          simpa using Polynomial.totalDegree_evalInt_hPoly_le (hz i hi)
        exact (MvPolynomial.totalDegree_pow _ s).trans
          ((Nat.mul_le_mul_left s hz2).trans_eq (by ring))
    · simp
  have hprod : ∀ (S : Finset ι), (∀ i ∈ S, (z i).totalDegree ≤ d) → ∀ s : ℕ,
      ((∏ i ∈ S, catalanFactor M (z i)).coeff s).totalDegree ≤ d * (#S + 2 * s) := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ s
      rw [prod_empty, Polynomial.coeff_one]
      split_ifs <;> simp
    | insert a S ha ih =>
      intro hS s
      rw [prod_insert ha, card_insert_of_notMem ha]
      have ha_le : ∀ t, ((catalanFactor M (z a)).coeff t).totalDegree ≤ d + 2 * d * t := by
        intro t
        rw [coeff_catalanFactor]
        split_ifs
        · refine (MvPolynomial.totalDegree_mul _ _).trans (add_le_add ?_ ?_)
          · exact Polynomial.totalDegree_evalInt_of_natDegree_le_one (natDegree_catalanDigit_le t)
              (hS a (mem_insert_self a S))
          · have hz2 : (z a ^ 2 - z a).totalDegree ≤ 2 * d := by
              simpa using Polynomial.totalDegree_evalInt_hPoly_le (hS a (mem_insert_self a S))
            exact (MvPolynomial.totalDegree_pow _ t).trans
              ((Nat.mul_le_mul_left t hz2).trans_eq (by ring))
        · simp
      refine (Polynomial.totalDegree_coeff_mul_le (M₁ := d) (M₂ := d * #S) (d := d) ha_le
        (fun t => (ih (fun i hi => hS i (mem_insert_of_mem hi)) t).trans_eq (by ring)) s).trans_eq
        (by ring)
  rw [Polynomial.sumCoeffsBelow]
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  exact (hprod I hz s).trans (Nat.mul_le_mul_left d (by have := mem_range.1 hs; omega))

private theorem sum_range_choose_hockey (m k : ℕ) :
    (∑ j ∈ range (k + 1), Nat.choose (m + j) j) = Nat.choose (m + 1 + k) k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ, ih, show m + (k + 1) = m + 1 + k by omega,
      show m + 1 + (k + 1) = (m + 1 + k) + 1 by omega,
      Nat.choose_succ_succ (m + 1 + k) k, add_comm]

private theorem polyNorm1_evalInt_catalanDigit_le {σ : Type*} (t : ℕ) {z : MvPolynomial σ ℤ}
    {B : ℕ} (hB : 1 ≤ B) (hz : polyNorm1 z ≤ B) :
    polyNorm1 (Polynomial.evalInt z (catalanDigit t)) ≤ 3 * B * 4 ^ t := by
  have hC : Int.castRingHom (MvPolynomial σ ℤ) = MvPolynomial.C := RingHom.ext_int _ _
  rw [Polynomial.evalInt, hC,
    Polynomial.eq_X_add_C_of_natDegree_le_one (natDegree_catalanDigit_le t),
    Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_X, Polynomial.eval₂_C,
    Polynomial.eval₂_C]
  have h1 : polyNorm1 (MvPolynomial.C ((catalanDigit t).coeff 1) * z +
      MvPolynomial.C ((catalanDigit t).coeff 0)) ≤
      ((catalanDigit t).coeff 1).natAbs * B + ((catalanDigit t).coeff 0).natAbs := by
    refine (polyNorm1_add_le _ _).trans ?_
    rw [polyNorm1_C]
    refine Nat.add_le_add_right ?_ _
    exact (polyNorm1_mul_le _ _).trans (by rw [polyNorm1_C]; exact Nat.mul_le_mul_left _ hz)
  have hc_sum : ((catalanDigit t).coeff 0).natAbs + ((catalanDigit t).coeff 1).natAbs ≤
      Polynomial.coeffNorm1 (catalanDigit t) := by
    simpa [Finset.sum_range_succ] using
      Polynomial.sum_natAbs_coeff_le_coeffNorm1 (catalanDigit t) (range 2)
  calc polyNorm1 _ ≤ ((catalanDigit t).coeff 1).natAbs * B +
        ((catalanDigit t).coeff 0).natAbs * B :=
        h1.trans (Nat.add_le_add_left (Nat.le_mul_of_pos_right _ hB) _)
    _ = (((catalanDigit t).coeff 0).natAbs + ((catalanDigit t).coeff 1).natAbs) * B := by ring
    _ ≤ Polynomial.coeffNorm1 (catalanDigit t) * B := Nat.mul_le_mul_right B hc_sum
    _ ≤ (3 * 4 ^ t) * B := Nat.mul_le_mul_right B (coeffNorm1_catalanDigit_le t)
    _ = 3 * B * 4 ^ t := by ring

theorem polyNorm1_sumCoeffsBelow_prod_catalanFactor_le {ι σ : Type*} (I : Finset ι) (M K B : ℕ)
    (hB : 1 ≤ B) (hI : #I ≤ K) {z : ι → MvPolynomial σ ℤ} (hz : ∀ i ∈ I, polyNorm1 (z i) ≤ B) :
    polyNorm1 (Polynomial.sumCoeffsBelow M (∏ i ∈ I, catalanFactor M (z i))) ≤
      M * 2 ^ (K + M) * (3 * B) ^ K * (8 * B ^ 2) ^ M := by
  set A := 3 * B
  set W := 8 * B ^ 2
  have hsingle {i : ι} (hi : i ∈ I) (s : ℕ) :
      polyNorm1 ((catalanFactor M (z i)).coeff s) ≤ A * W ^ s := by
    rw [coeff_catalanFactor]
    split_ifs with hs
    · refine (polyNorm1_mul_le _ _).trans ?_
      have hd := polyNorm1_evalInt_catalanDigit_le s hB (hz i hi)
      have hz2 : polyNorm1 (z i ^ 2 - z i) ≤ 2 * B ^ 2 := by
        refine (polyNorm1_sub_le _ _).trans ?_
        have hp2 : polyNorm1 (z i ^ 2) ≤ B ^ 2 :=
          (polyNorm1_pow_le _ 2).trans (Nat.pow_le_pow_left (hz i hi) 2)
        have hB2 : B ≤ B ^ 2 := by nlinarith
        linarith [hz i hi]
      have hpow : polyNorm1 ((z i ^ 2 - z i) ^ s) ≤ (2 * B ^ 2) ^ s :=
        (polyNorm1_pow_le _ s).trans (Nat.pow_le_pow_left hz2 s)
      calc polyNorm1 (Polynomial.evalInt (z i) (catalanDigit s)) *
            polyNorm1 ((z i ^ 2 - z i) ^ s)
          ≤ (3 * B * 4 ^ s) * (2 * B ^ 2) ^ s := Nat.mul_le_mul hd hpow
        _ = A * W ^ s := by
            simp only [A, W]
            rw [Nat.mul_pow 2 (B ^ 2) s, Nat.mul_pow 8 (B ^ 2) s,
              show 3 * B * 4 ^ s * (2 ^ s * (B ^ 2) ^ s) =
                3 * B * ((4 ^ s * 2 ^ s) * (B ^ 2) ^ s) by ring,
              ← Nat.mul_pow 4 2 s]
    · simp
  have hprod : ∀ (S : Finset ι), (∀ i ∈ S, polyNorm1 (z i) ≤ B) → ∀ s : ℕ,
      polyNorm1 ((∏ i ∈ S, catalanFactor M (z i)).coeff s) ≤
        Nat.choose (#S + s) s * A ^ #S * W ^ s := by
    classical
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ s
      rw [prod_empty, Polynomial.coeff_one]
      split_ifs with hs
      · subst hs; simp
      · simp
    | insert a S ha ih =>
      intro hS s
      rw [prod_insert ha, card_insert_of_notMem ha, Polynomial.coeff_mul]
      refine (polyNorm1_sum_le _ _).trans ?_
      have hterm : ∀ ij ∈ antidiagonal s,
          polyNorm1 ((catalanFactor M (z a)).coeff ij.1 *
            (∏ i ∈ S, catalanFactor M (z i)).coeff ij.2) ≤
          Nat.choose (#S + ij.2) ij.2 * A ^ (#S + 1) * W ^ s := by
        intro ij hij
        rw [mem_antidiagonal] at hij
        have h1 : polyNorm1 ((catalanFactor M (z a)).coeff ij.1) ≤ A * W ^ ij.1 := by
          rw [coeff_catalanFactor]
          split_ifs
          · refine (polyNorm1_mul_le _ _).trans ?_
            have hd := polyNorm1_evalInt_catalanDigit_le ij.1 hB (hS a (mem_insert_self a S))
            have hz2 : polyNorm1 (z a ^ 2 - z a) ≤ 2 * B ^ 2 := by
              refine (polyNorm1_sub_le _ _).trans ?_
              have hp2 := (polyNorm1_pow_le (z a) 2).trans
                (Nat.pow_le_pow_left (hS a (mem_insert_self a S)) 2)
              nlinarith [hS a (mem_insert_self a S)]
            calc _ ≤ (3 * B * 4 ^ ij.1) * (2 * B ^ 2) ^ ij.1 :=
                  Nat.mul_le_mul hd ((polyNorm1_pow_le _ _).trans (Nat.pow_le_pow_left hz2 _))
              _ = A * W ^ ij.1 := by
                  simp only [A, W]
                  rw [Nat.mul_pow 2 (B ^ 2) ij.1, Nat.mul_pow 8 (B ^ 2) ij.1,
                    show 3 * B * 4 ^ ij.1 * (2 ^ ij.1 * (B ^ 2) ^ ij.1) =
                      3 * B * ((4 ^ ij.1 * 2 ^ ij.1) * (B ^ 2) ^ ij.1) by ring,
                    ← Nat.mul_pow 4 2 ij.1]
          · simp
        have h2 := ih (fun i hi => hS i (mem_insert_of_mem hi)) ij.2
        refine (polyNorm1_mul_le _ _).trans ((Nat.mul_le_mul h1 h2).trans ?_)
        have heq : (A * W ^ ij.1) * (Nat.choose (#S + ij.2) ij.2 * A ^ #S * W ^ ij.2) =
            Nat.choose (#S + ij.2) ij.2 * A ^ (#S + 1) * (W ^ ij.1 * W ^ ij.2) := by
          rw [pow_succ]; ring
        rw [heq, ← pow_add, hij]
      refine (Finset.sum_le_sum hterm).trans ?_
      rw [← Finset.sum_mul, ← Finset.sum_mul]
      have hanti : (∑ ij ∈ antidiagonal s, Nat.choose (#S + ij.2) ij.2) =
          ∑ j ∈ range (s + 1), Nat.choose (#S + j) j := by
        rw [Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        simpa only [Nat.succ_sub_succ_eq_sub, tsub_zero] using
          Finset.sum_range_reflect (fun j => Nat.choose (#S + j) j) (s + 1)
      rw [hanti, sum_range_choose_hockey]
  rw [Polynomial.sumCoeffsBelow]
  refine (polyNorm1_sum_le _ _).trans ?_
  calc (∑ s ∈ range M, polyNorm1 ((∏ i ∈ I, catalanFactor M (z i)).coeff s))
      ≤ ∑ _s ∈ range M, 2 ^ (K + M) * A ^ K * W ^ M := by
        refine Finset.sum_le_sum fun s hs => (hprod I hz s).trans ?_
        have hsM : s ≤ M := (mem_range.1 hs).le
        have hc : Nat.choose (#I + s) s ≤ 2 ^ (K + M) :=
          (Nat.choose_le_two_pow _ _).trans
            (Nat.pow_le_pow_right (by decide) (Nat.add_le_add hI hsM))
        have hA : A ^ #I ≤ A ^ K := Nat.pow_le_pow_right (by positivity) hI
        have hW : W ^ s ≤ W ^ M := Nat.pow_le_pow_right (by positivity) hsM
        exact Nat.mul_le_mul (Nat.mul_le_mul hc hA) hW
    _ = M * 2 ^ (K + M) * A ^ K * W ^ M := by
        rw [sum_const, card_range, smul_eq_mul]
        ring

theorem rename_sumCoeffsBelow_prod_catalanFactor {ι ι' σ τ R : Type*} [CommRing R]
    (ev : σ ≃ τ) (eI : ι ≃ ι') (I : Finset ι) (M : ℕ)
    (z : ι → MvPolynomial σ R) (z' : ι' → MvPolynomial τ R)
    (hz : ∀ i ∈ I, MvPolynomial.rename ev (z i) = z' (eI i)) :
    MvPolynomial.rename ev (Polynomial.sumCoeffsBelow M (∏ i ∈ I, catalanFactor M (z i))) =
      Polynomial.sumCoeffsBelow M (∏ j ∈ I.map eI.toEmbedding, catalanFactor M (z' j)) := by
  let φ : MvPolynomial σ R →+* MvPolynomial τ R := (MvPolynomial.rename ev).toRingHom
  have hsum : ∀ P : Polynomial (MvPolynomial σ R),
      φ (Polynomial.sumCoeffsBelow M P) = Polynomial.sumCoeffsBelow M (P.map φ) := fun P => by
    simp only [Polynomial.sumCoeffsBelow, map_sum, Polynomial.coeff_map]
  have hfac : ∀ y : MvPolynomial σ R, (catalanFactor M y).map φ = catalanFactor M (φ y) :=
    fun y => by
      ext s
      rw [Polynomial.coeff_map, coeff_catalanFactor, coeff_catalanFactor]
      split_ifs with hs
      · simp only [map_mul, map_pow, map_sub, Polynomial.evalInt]
        congr 1
        rw [Polynomial.hom_eval₂ (catalanDigit s) (Int.castRingHom _) φ y,
          show φ.comp (Int.castRingHom _) = Int.castRingHom _ by ext n; simp]
      · simp
  change φ (Polynomial.sumCoeffsBelow M (∏ i ∈ I, catalanFactor M (z i))) = _
  rw [hsum, Polynomial.map_prod, prod_map]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [hfac]
  exact congr_arg (catalanFactor M) (hz i hi)

end Papers.arxiv_2607_10236
