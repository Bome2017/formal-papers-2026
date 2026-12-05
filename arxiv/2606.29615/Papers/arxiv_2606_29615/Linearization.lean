module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sofia de la Cerda, "A Characterization of
   the Cumulants as Continuous Moment-Based Statistics", arXiv:2606.29615,
   https://arxiv.org/abs/2606.29615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.TypeTags.Basic
public import Mathlib.Topology.Algebra.Group.Basic
public import Papers.arxiv_2606_29615.Cumulants
public import Papers.arxiv_2606_29615.Hurwitz
public import Papers.arxiv_2606_29615.MomentSpace

import Mathlib.Topology.Instances.RealVectorSpace

/-!
# Section 5: Linearization via Binomial Products and Cauchy Extension

This module formalizes Section 5 ("Linearization") of Sofia de la Cerda's paper *A
Characterization of the Cumulants as Continuous Moment-Based Statistics* (`arXiv:2606.29615`,
lines 208–280) under standard Lean axioms:

1. **Binomial-product coordinates and group isomorphism (`phi`)**: proves the truncated
   exponential generating function characterization of `phi n`, explicit low-degree coordinate
   formulas, triangular coordinate decomposition, recursive inverse `phiInv n`, continuity and
   homeomorphism structure `phiHomeomorph n`, Hurwitz group structure `HurwitzGroup n`, and the
   multiplicative group isomorphism `phiMulEquiv n : Multiplicative (Fin n → ℝ) ≃* HurwitzGroup n`
   sending addition on `ℝ^n` to the Hurwitz product.
2. **Cauchy functional equation on open-interior sub-semigroups**: proves that if `S ⊆ ℝ^n` is
   closed under addition and has nonempty interior, then `S - S = ℝ^n` and every continuous
   additive function on `S` extends to a unique linear functional `(Fin n → ℝ) →ₗ[ℝ] ℝ`; applies
   this to `S = phi n ⁻¹' momentSet P n`.
3. **Divisor-sum linearization (`\eqref{cumulantlinear}`)**: proves the power-series formula for
   `[z^m] log(1 + z^d)` and the closed-form divisor-sum identity
   $\overline{B}_\ell(\varphi(x)) = (\ell - 1)! \sum_{d \mid \ell} (-1)^{\ell / d + 1} d\, x_d$,
   packaging `x ↦ \overline{B}_{i + 1}(\varphi(x))` as a linear functional `logBellCompPhiLinear`.

## Main declarations

- `Papers.arxiv_2606_29615.coeff_binomialProdSeries_eq_truncEGF_phi`,
  `phi_eq_iff_coeff_truncEGF`, `phi_zero`, `phi_add`, `phi_apply_eq_add_lower`,
  `phi_apply_zero`, `phi_apply_one`, `phi_apply_two`, `phi_injective`, `phiInv`,
  `phiInv_apply_eq`, `phi_phiInv`, `phiInv_phi`, `phi_surjective`, `phi_bijective`, `phiEquiv`,
  `continuous_phi`, `continuous_phiInv`, `phiHomeomorph`.
- `Papers.arxiv_2606_29615.hurwitzInv`, `hurwitzMul_inv_left`, `hurwitzMul_inv_right`,
  `HurwitzGroup`, `phiMulEquiv`.
- `Papers.arxiv_2606_29615.sub_self_eq_univ_of_subsemigroup_interior_nonempty`,
  `existsUnique_linearMap_eq_on_of_continuousOn_add`,
  `existsUnique_linearMap_extension_of_subsemigroup`,
  `add_mem_preimage_phi_momentSet`, `interior_preimage_phi_momentSet_nonempty`,
  `existsUnique_linearMap_comp_phi_of_hurwitzMul_additive`.
- `Papers.arxiv_2606_29615.coeff_log_subst_X_pow`, `logarithmicBellPoly_extendSeq_phi`,
  `logBellCompPhiLinear`.

## Source correspondence

- `main.tex` (`arXiv:2606.29615`, Section 5, lines 208–280).

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory
open scoped PowerSeries Topology

namespace Papers.arxiv_2606_29615

section PhiAlgebraAndGroup

/-- Agreement up to degree `n` between `PowerSeries.binomialProdSeries n (extendSeq x)` and
`1 + PowerSeries.expGenSeries (extendSeq (phi n x))`. -/
theorem coeff_binomialProdSeries_eq_one_add_expGenSeries_phi {n k : ℕ} (hk : k ≤ n)
    (x : Fin n → ℝ) :
    PowerSeries.coeff k (PowerSeries.binomialProdSeries n (extendSeq x)) =
      PowerSeries.coeff k (1 + PowerSeries.expGenSeries (extendSeq (phi n x))) := by
  cases k with
  | zero => simp
  | succ m =>
    rw [map_add, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero m), zero_add,
      PowerSeries.coeff_expGenSeries_succ, extendSeq_phi x (Nat.succ_pos m) hk]
    have hfac : ((m + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m + 1))
    simp only [map_inv₀, map_natCast]
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]

/-- Truncated exponential generating polynomial form of the defining relation of `phi`:
for `k ≤ n`, `[z^k] \prod_{j=1}^n (1 + z^j)^{x_j} = [z^k] \bigl(1 + \sum_{\ell=1}^n
\frac{\varphi(x)_\ell}{\ell!} z^\ell\bigr)`. -/
theorem coeff_binomialProdSeries_eq_truncEGF_phi {n k : ℕ} (hk : k ≤ n) (x : Fin n → ℝ) :
    PowerSeries.coeff k (PowerSeries.binomialProdSeries n (extendSeq x)) =
      (truncEGF n (phi n x)).coeff k := by
  rw [coeff_truncEGF_eq_powerSeries hk, coeff_binomialProdSeries_eq_one_add_expGenSeries_phi hk]

/-- Uniqueness characterization of `phi n x` from the truncated binomial product identity. -/
theorem phi_eq_iff_coeff_truncEGF (n : ℕ) (x u : Fin n → ℝ) :
    phi n x = u ↔
      ∀ k ≤ n, PowerSeries.coeff k (PowerSeries.binomialProdSeries n (extendSeq x)) =
        (truncEGF n u).coeff k := by
  constructor
  · rintro rfl k hk
    exact coeff_binomialProdSeries_eq_truncEGF_phi hk x
  · intro h
    ext i
    have hi_le : i.1 + 1 ≤ n := Nat.succ_le_of_lt i.isLt
    have hi := h (i.1 + 1) hi_le
    rw [coeff_truncEGF, ite_eq_left hi_le, ite_eq_right (Nat.succ_ne_zero i.1),
      extendSeq_apply] at hi
    have hfac : ((i.1 + 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i.1 + 1))
    rw [phi_apply, hi, mul_div_cancel₀ _ hfac]

/-- `phi n` maps `0` to `0`. -/
@[simp]
theorem phi_zero (n : ℕ) : phi n 0 = 0 := by
  ext i
  rw [phi_apply, Pi.zero_apply]
  have h0 : PowerSeries.binomialProdSeries n (extendSeq (0 : Fin n → ℝ)) = 1 := by
    have hcongr : PowerSeries.binomialProdSeries n (extendSeq (0 : Fin n → ℝ)) =
        PowerSeries.binomialProdSeries n (0 : ℕ → ℝ) :=
      PowerSeries.binomialProdSeries_congr fun k _ _ ↦ extendSeq_zero_vec k
    rw [hcongr, PowerSeries.binomialProdSeries_def]
    refine Finset.prod_eq_one fun k hk ↦ ?_
    have hk0 : k ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hk).1
    rw [Pi.zero_apply, PowerSeries.binomialSeries_zero]
    ext m
    rw [PowerSeries.coeff_subst_X_pow hk0]
    by_cases hdvd : k ∣ m
    · rw [ite_eq_left hdvd, PowerSeries.coeff_one, PowerSeries.coeff_one]
      by_cases hm0 : m = 0
      · subst hm0; simp
      · have hq0 : m / k ≠ 0 :=
          Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) (by omega))
        simp [hm0, hq0]
    · simp [hdvd, PowerSeries.coeff_one, show m ≠ 0 from fun h ↦ hdvd (h ▸ dvd_zero k)]
  rw [h0, PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero i.1), mul_zero]

/-- **Homomorphism property of `phi`** (Section 5, Proposition 5.1):
`phi n (x + y) = hurwitzMul (phi n x) (phi n y)`. -/
theorem phi_add (n : ℕ) (x y : Fin n → ℝ) :
    phi n (x + y) = hurwitzMul (phi n x) (phi n y) := by
  ext i
  let ℓ := i.1 + 1
  have hℓn : ℓ ≤ n := i.isLt
  have hprod : PowerSeries.binomialProdSeries n (extendSeq (x + y)) =
      PowerSeries.binomialProdSeries n (extendSeq x) *
        PowerSeries.binomialProdSeries n (extendSeq y) := by
    have hcongr : PowerSeries.binomialProdSeries n (extendSeq (x + y)) =
        PowerSeries.binomialProdSeries n (fun k ↦ extendSeq x k + extendSeq y k) :=
      PowerSeries.binomialProdSeries_congr fun k _ _ ↦ extendSeq_add x y k
    rw [hcongr, PowerSeries.binomialProdSeries_add]
  have hcoeff : PowerSeries.coeff ℓ (PowerSeries.binomialProdSeries n (extendSeq (x + y))) =
      PowerSeries.coeff ℓ
        ((1 + PowerSeries.expGenSeries (extendSeq (phi n x))) *
          (1 + PowerSeries.expGenSeries (extendSeq (phi n y)))) := by
    rw [hprod, PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjℓ : j ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [coeff_binomialProdSeries_eq_one_add_expGenSeries_phi (hjℓ.trans hℓn) x,
      coeff_binomialProdSeries_eq_one_add_expGenSeries_phi ((Nat.sub_le ℓ j).trans hℓn) y]
  rw [coeff_one_add_expGenSeries_mul_extendSeq hℓn, map_add, PowerSeries.coeff_one,
    ite_eq_right (Nat.succ_ne_zero i.1), zero_add, PowerSeries.coeff_expGenSeries_succ,
    extendSeq_apply] at hcoeff
  rw [phi_apply, show i.1 + 1 = ℓ from rfl, hcoeff]
  have hfac : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  simp only [map_inv₀, map_natCast]
  rw [← mul_assoc, mul_inv_cancel₀ hfac, one_mul]

/-- Triangular coordinate decomposition of `phi n x`: the `i`-th coordinate equals
`(i + 1)! * x i` plus a term depending only on the earlier coordinates `0, ..., i - 1`. -/
theorem phi_apply_eq_add_lower (n : ℕ) (x : Fin n → ℝ) (i : Fin n) :
    phi n x i =
      ((i.1 + 1).factorial : ℝ) * x i +
        ((i.1 + 1).factorial : ℝ) *
          PowerSeries.coeff (i.1 + 1) (PowerSeries.binomialProdSeries i.1 (extendSeq x)) := by
  have h1 : 1 ≤ i.1 + 1 := by omega
  have hi : i.1 + 1 ≤ n := i.isLt
  rw [phi_apply, PowerSeries.coeff_binomialProdSeries_succ h1 hi, Nat.add_sub_cancel,
    extendSeq_apply, mul_add]

private lemma ringChoose_succ_real (r : ℝ) (d : ℕ) :
    ((d + 1 : ℕ) : ℝ) * Ring.choose r (d + 1) = r * Ring.choose (r - 1) d := by
  have h := Ring.choose_add_smul_choose (r - 1) d 1
  rw [Nat.choose_one_right, Nat.cast_one, sub_add_cancel, Ring.choose_one_right,
    nsmul_eq_mul] at h
  exact h

private lemma ringChoose_two_real (r : ℝ) : 2 * Ring.choose r 2 = r * (r - 1) := by
  have h := ringChoose_succ_real r 1
  norm_num [Ring.choose_one_right] at h
  exact h

private lemma ringChoose_three_real (r : ℝ) : 6 * Ring.choose r 3 = r * (r - 1) * (r - 2) := by
  have h := ringChoose_succ_real r 2
  norm_num at h
  have h2 := ringChoose_two_real (r - 1)
  calc
    6 * Ring.choose r 3 = 2 * (3 * Ring.choose r 3) := by ring
    _ = 2 * (r * Ring.choose (r - 1) 2) := by rw [h]
    _ = r * (2 * Ring.choose (r - 1) 2) := by ring
    _ = r * ((r - 1) * (r - 1 - 1)) := by rw [h2]
    _ = r * (r - 1) * (r - 2) := by ring

/-- First coordinate of `phi n x`: $\varphi(x)_1 = x_1$. -/
theorem phi_apply_zero {n : ℕ} (hn : 1 ≤ n) (x : Fin n → ℝ) :
    phi n x ⟨0, hn⟩ = x ⟨0, hn⟩ := by
  rw [phi_apply_eq_add_lower]
  simp

/-- Second coordinate of `phi n x`:
$\varphi(x)_2 = 2!\binom{x_1}{2} + 2 x_2 = x_1 (x_1 - 1) + 2 x_2$. -/
theorem phi_apply_one {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    phi n x ⟨1, hn⟩ = 2 * Ring.choose (x ⟨0, by omega⟩) 2 + 2 * x ⟨1, hn⟩ ∧
      phi n x ⟨1, hn⟩ = x ⟨0, by omega⟩ * (x ⟨0, by omega⟩ - 1) + 2 * x ⟨1, hn⟩ := by
  have h1 : phi n x ⟨1, hn⟩ = 2 * Ring.choose (x ⟨0, by omega⟩) 2 + 2 * x ⟨1, hn⟩ := by
    rw [phi_apply_eq_add_lower]
    simp only [Nat.reduceAdd, Nat.factorial_two, Nat.cast_ofNat, PowerSeries.binomialProdSeries_def,
      Finset.Icc_self, Finset.prod_singleton]
    rw [PowerSeries.coeff_subst_X_pow one_ne_zero, ite_eq_left (one_dvd 2), Nat.div_one,
      PowerSeries.binomialSeries_coeff, Algebra.algebraMap_self, RingHom.id_apply,
      extendSeq_eq_of_le x le_rfl (by omega)]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ringChoose_two_real]

/-- Third coordinate of `phi n x`:
$\varphi(x)_3 = 3!\binom{x_1}{3} + 6 x_1 x_2 + 6 x_3 = x_1(x_1 - 1)(x_1 - 2) + 6 x_1 x_2 + 6 x_3$.
-/
theorem phi_apply_two {n : ℕ} (hn : 3 ≤ n) (x : Fin n → ℝ) :
    phi n x ⟨2, hn⟩ =
        6 * Ring.choose (x ⟨0, by omega⟩) 3 + 6 * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ +
          6 * x ⟨2, hn⟩ ∧
      phi n x ⟨2, hn⟩ =
        x ⟨0, by omega⟩ * (x ⟨0, by omega⟩ - 1) * (x ⟨0, by omega⟩ - 2) +
          6 * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ + 6 * x ⟨2, hn⟩ := by
  have h1 : phi n x ⟨2, hn⟩ =
      6 * Ring.choose (x ⟨0, by omega⟩) 3 + 6 * x ⟨0, by omega⟩ * x ⟨1, by omega⟩ +
        6 * x ⟨2, hn⟩ := by
    rw [phi_apply_eq_add_lower]
    have hfac : ((2 + 1).factorial : ℝ) = 6 := by norm_num [Nat.factorial]
    rw [hfac, PowerSeries.binomialProdSeries_def, show Finset.Icc 1 2 = {1, 2} by decide,
      Finset.prod_pair (by decide), PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [PowerSeries.coeff_subst_X_pow (by decide : 1 ≠ 0),
      PowerSeries.coeff_subst_X_pow (by decide : 2 ≠ 0)]
    have hx1 : extendSeq x 1 = x ⟨0, by omega⟩ := extendSeq_eq_of_le x le_rfl (by omega)
    have hx2 : extendSeq x 2 = x ⟨1, by omega⟩ := extendSeq_eq_of_le x (by decide) (by omega)
    norm_num [hx1, hx2]
    ring
  refine ⟨h1, ?_⟩
  rw [h1, ringChoose_three_real]

/-- **Injectivity of `phi`** (Section 5, Proposition 5.1): extracted coordinate-by-coordinate via
the triangular structure of `phi`. -/
theorem phi_injective (n : ℕ) : Function.Injective (phi n) := by
  intro x y hxy
  have hcoord : ∀ k : ℕ, (hk : k < n) → x ⟨k, hk⟩ = y ⟨k, hk⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk
      have hbin :
          PowerSeries.binomialProdSeries k (extendSeq x) =
            PowerSeries.binomialProdSeries k (extendSeq y) := by
        refine PowerSeries.binomialProdSeries_congr fun m hm1 hmk ↦ ?_
        have hmn : m ≤ n := hmk.trans hk.le
        rw [extendSeq_eq_of_le x hm1 hmn, extendSeq_eq_of_le y hm1 hmn]
        exact ih (m - 1) (by omega) (by omega)
      have hi := congrFun hxy ⟨k, hk⟩
      rw [phi_apply_eq_add_lower, phi_apply_eq_add_lower, hbin] at hi
      have hmul : ((k + 1).factorial : ℝ) * x ⟨k, hk⟩ = ((k + 1).factorial : ℝ) * y ⟨k, hk⟩ :=
        add_right_cancel hi
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + 1))) hmul
  ext i
  exact hcoord i.1 i.2

private noncomputable def phiInvSeq {n : ℕ} (u : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : 1 ≤ k ∧ k ≤ n then
    ((k.factorial : ℝ))⁻¹ * u ⟨k - 1, by omega⟩ -
      PowerSeries.coeff k
        (PowerSeries.binomialProdSeries (k - 1)
          (fun m ↦ if _hm : m < k then phiInvSeq u m else 0))
  else 0
termination_by k
decreasing_by omega

private lemma phiInvSeq_of_le {n : ℕ} (u : Fin n → ℝ) {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    phiInvSeq u k =
      ((k.factorial : ℝ))⁻¹ * u ⟨k - 1, by omega⟩ -
        PowerSeries.coeff k
          (PowerSeries.binomialProdSeries (k - 1) (phiInvSeq u)) := by
  rw [phiInvSeq, dite_eq_left ⟨hk1, hkn⟩]
  congr 2
  refine PowerSeries.binomialProdSeries_congr fun m _ hmk ↦ ?_
  exact dite_eq_left (by omega)

private lemma phiInvSeq_of_not_mem {n : ℕ} (u : Fin n → ℝ) {k : ℕ} (hk : ¬ (1 ≤ k ∧ k ≤ n)) :
    phiInvSeq u k = 0 := by
  rw [phiInvSeq, dite_eq_right hk]

/-- Recursive coordinate inverse $\varphi^{-1} : \mathbb{R}^n \to \mathbb{R}^n$ solving
$\varphi(x) = u$ coordinate by coordinate (Section 5, lines 236–239). -/
noncomputable def phiInv (n : ℕ) (u : Fin n → ℝ) : Fin n → ℝ :=
  fun i ↦ phiInvSeq u (i.1 + 1)

private lemma extendSeq_phiInv {n : ℕ} (u : Fin n → ℝ) :
    extendSeq (phiInv n u) = phiInvSeq u := by
  ext k
  by_cases hk : 1 ≤ k ∧ k ≤ n
  · rw [extendSeq_eq_of_le _ hk.1 hk.2]
    change phiInvSeq u ((⟨k - 1, by omega⟩ : Fin n).1 + 1) = phiInvSeq u k
    congr 1
    dsimp
    omega
  · rw [extendSeq_def, dite_eq_right hk, phiInvSeq_of_not_mem u hk]

/-- Explicit triangular recursion for `phiInv n u`. -/
theorem phiInv_apply_eq (n : ℕ) (u : Fin n → ℝ) (i : Fin n) :
    phiInv n u i =
      (((i.1 + 1).factorial : ℝ))⁻¹ * u i -
        PowerSeries.coeff (i.1 + 1)
          (PowerSeries.binomialProdSeries i.1 (extendSeq (phiInv n u))) := by
  change phiInvSeq u (i.1 + 1) = _
  rw [phiInvSeq_of_le u (Nat.succ_pos i.1) i.isLt, extendSeq_phiInv]
  rfl

/-- Right-inverse identity `phi n (phiInv n u) = u`. -/
@[simp]
theorem phi_phiInv (n : ℕ) (u : Fin n → ℝ) : phi n (phiInv n u) = u := by
  ext i
  rw [phi_apply_eq_add_lower, phiInv_apply_eq]
  have hfac : ((i.1 + 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (i.1 + 1))
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hfac, one_mul, sub_add_cancel]

/-- Left-inverse identity `phiInv n (phi n x) = x`. -/
@[simp]
theorem phiInv_phi (n : ℕ) (x : Fin n → ℝ) : phiInv n (phi n x) = x :=
  phi_injective n (by rw [phi_phiInv])

/-- **Surjectivity of `phi`** (Section 5, Proposition 5.1). -/
theorem phi_surjective (n : ℕ) : Function.Surjective (phi n) :=
  fun u ↦ ⟨phiInv n u, phi_phiInv n u⟩

/-- **Bijectivity of `phi`** (Section 5, Proposition 5.1). -/
theorem phi_bijective (n : ℕ) : Function.Bijective (phi n) :=
  ⟨phi_injective n, phi_surjective n⟩

/-- Bundled bijection `phiEquiv n : (Fin n → ℝ) ≃ (Fin n → ℝ)` with forward map `phi n` and
inverse `phiInv n`. -/
@[expose] noncomputable def phiEquiv (n : ℕ) : (Fin n → ℝ) ≃ (Fin n → ℝ) where
  toFun := phi n
  invFun := phiInv n
  left_inv := phiInv_phi n
  right_inv := phi_phiInv n

/-- Forward evaluation of `phiEquiv`. -/
@[simp, grind =]
theorem phiEquiv_apply (n : ℕ) (x : Fin n → ℝ) : phiEquiv n x = phi n x := by
  rfl

/-- Inverse evaluation of `phiEquiv`. -/
@[simp, grind =]
theorem phiEquiv_symm_apply (n : ℕ) (u : Fin n → ℝ) : (phiEquiv n).symm u = phiInv n u := by
  rfl

/-- Inverse element for the Hurwitz product on `Fin n → ℝ`. -/
noncomputable def hurwitzInv {n : ℕ} (u : Fin n → ℝ) : Fin n → ℝ :=
  phi n (-phiInv n u)

/-- Definitional unfolding of `hurwitzInv`. -/
theorem hurwitzInv_def {n : ℕ} (u : Fin n → ℝ) :
    hurwitzInv u = phi n (-phiInv n u) := by
  rfl

/-- `phi n` maps negation to `hurwitzInv`. -/
theorem phi_neg (n : ℕ) (x : Fin n → ℝ) : phi n (-x) = hurwitzInv (phi n x) := by
  rw [hurwitzInv_def, phiInv_phi]

/-- Left-inverse law for `hurwitzMul` and `hurwitzInv`. -/
@[simp]
theorem hurwitzMul_inv_left {n : ℕ} (u : Fin n → ℝ) :
    hurwitzMul (hurwitzInv u) u = 0 := by
  conv_rhs => rw [← phi_zero n]
  rw [hurwitzInv_def]
  conv_lhs => rw [← phi_phiInv n u]
  rw [phiInv_phi, ← phi_add, neg_add_cancel]

/-- Right-inverse law for `hurwitzMul` and `hurwitzInv`. -/
@[simp]
theorem hurwitzMul_inv_right {n : ℕ} (u : Fin n → ℝ) :
    hurwitzMul u (hurwitzInv u) = 0 := by
  rw [hurwitzMul_comm, hurwitzMul_inv_left]

/-- The abelian group `(ℝ^n, *)` of `n`-tuples equipped with the Hurwitz product `hurwitzMul`
(Section 5, Proposition 5.1). -/
@[ext]
structure HurwitzGroup (n : ℕ) where
  /-- Underlying `n`-tuple in `Fin n → ℝ`. -/
  val : Fin n → ℝ

/-- Identity element `0` of `HurwitzGroup n`. -/
instance instOneHurwitzGroup (n : ℕ) : One (HurwitzGroup n) where
  one := ⟨0⟩

/-- Multiplication on `HurwitzGroup n` given by `hurwitzMul`. -/
instance instMulHurwitzGroup (n : ℕ) : Mul (HurwitzGroup n) where
  mul a b := ⟨hurwitzMul a.val b.val⟩

/-- Inversion on `HurwitzGroup n` given by `hurwitzInv`. -/
noncomputable instance instInvHurwitzGroup (n : ℕ) : Inv (HurwitzGroup n) where
  inv a := ⟨hurwitzInv a.val⟩

/-- Underlying vector of `1 : HurwitzGroup n`. -/
@[simp, grind =]
theorem HurwitzGroup.val_one (n : ℕ) : (1 : HurwitzGroup n).val = 0 := by
  rfl

/-- Underlying vector of `a * b` in `HurwitzGroup n`. -/
@[simp, grind =]
theorem HurwitzGroup.val_mul {n : ℕ} (a b : HurwitzGroup n) :
    (a * b).val = hurwitzMul a.val b.val := by
  rfl

/-- Underlying vector of `a⁻¹` in `HurwitzGroup n`. -/
@[simp, grind =]
theorem HurwitzGroup.val_inv {n : ℕ} (a : HurwitzGroup n) :
    a⁻¹.val = hurwitzInv a.val := by
  rfl

/-- `HurwitzGroup n` is a commutative group under the Hurwitz product. -/
noncomputable instance instCommGroupHurwitzGroup (n : ℕ) : CommGroup (HurwitzGroup n) where
  mul_assoc a b c := HurwitzGroup.ext (hurwitzMul_assoc a.val b.val c.val)
  one_mul a := HurwitzGroup.ext (hurwitzMul_zero_left a.val)
  mul_one a := HurwitzGroup.ext (hurwitzMul_zero_right a.val)
  inv_mul_cancel a := HurwitzGroup.ext (hurwitzMul_inv_left a.val)
  mul_comm a b := HurwitzGroup.ext (hurwitzMul_comm a.val b.val)

/-- **Proposition 5.1 (Group isomorphism)**: `phi n` induces a group isomorphism from the
additive group `(Fin n → ℝ, +)` (`Multiplicative (Fin n → ℝ)`) to `HurwitzGroup n`. -/
@[expose] noncomputable def phiMulEquiv (n : ℕ) :
    Multiplicative (Fin n → ℝ) ≃* HurwitzGroup n where
  toFun x := ⟨phi n (Multiplicative.toAdd x)⟩
  invFun u := Multiplicative.ofAdd (phiInv n u.val)
  left_inv x := by simp
  right_inv u := HurwitzGroup.ext (phi_phiInv n u.val)
  map_mul' x y := HurwitzGroup.ext (phi_add n (Multiplicative.toAdd x) (Multiplicative.toAdd y))

/-- Underlying tuple of `phiMulEquiv n x`. -/
@[simp, grind =]
theorem phiMulEquiv_val (n : ℕ) (x : Multiplicative (Fin n → ℝ)) :
    (phiMulEquiv n x).val = phi n (Multiplicative.toAdd x) := by
  rfl

/-- Inverse evaluation of `phiMulEquiv n`. -/
@[simp, grind =]
theorem phiMulEquiv_symm_apply (n : ℕ) (u : HurwitzGroup n) :
    Multiplicative.toAdd ((phiMulEquiv n).symm u) = phiInv n u.val := by
  rfl

private lemma continuous_ringChoose (d : ℕ) : Continuous (fun r : ℝ ↦ Ring.choose r d) := by
  induction d with
  | zero => simp [continuous_const]
  | succ d ih =>
    have hrec : ∀ r : ℝ, Ring.choose r (d + 1) =
        (((d + 1 : ℕ) : ℝ))⁻¹ * (r * Ring.choose (r - 1) d) := by
      intro r
      have h := ringChoose_succ_real r d
      have hd0 : ((d + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
      rw [← h, ← mul_assoc, inv_mul_cancel₀ hd0, one_mul]
    rw [show (fun r : ℝ ↦ Ring.choose r (d + 1)) =
      fun r ↦ (((d + 1 : ℕ) : ℝ))⁻¹ * (r * Ring.choose (r - 1) d) from funext hrec]
    exact continuous_const.mul (continuous_id.mul (ih.comp (continuous_id.sub continuous_const)))

private lemma continuous_coeff_binomialProdSeries {α : Type*} [TopologicalSpace α] {m : ℕ}
    {g : α → ℕ → ℝ} (hg : ∀ k, 1 ≤ k → k ≤ m → Continuous (fun a ↦ g a k)) :
    ∀ ℓ : ℕ, Continuous (fun a ↦ PowerSeries.coeff ℓ (PowerSeries.binomialProdSeries m (g a))) := by
  induction m with
  | zero =>
    intro ℓ
    simp [continuous_const]
  | succ m ih =>
    have ih' := ih (fun k hk1 hkm ↦ hg k hk1 (hkm.trans (Nat.le_succ m)))
    intro ℓ
    have hmul : (fun a ↦ PowerSeries.coeff ℓ (PowerSeries.binomialProdSeries (m + 1) (g a))) =
        fun a ↦ ∑ j ∈ Finset.range (ℓ + 1),
          PowerSeries.coeff j (PowerSeries.binomialProdSeries m (g a)) *
            PowerSeries.coeff (ℓ - j)
              ((PowerSeries.binomialSeries ℝ (g a (m + 1))).subst (PowerSeries.X ^ (m + 1))) := by
      ext a
      rw [PowerSeries.binomialProdSeries_succ, PowerSeries.coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    rw [hmul]
    refine continuous_finsetSum _ fun j _ ↦ (ih' j).mul ?_
    by_cases hdvd : (m + 1) ∣ (ℓ - j)
    · have hterm : (fun a ↦ PowerSeries.coeff (ℓ - j)
          ((PowerSeries.binomialSeries ℝ (g a (m + 1))).subst (PowerSeries.X ^ (m + 1)))) =
          fun a ↦ Ring.choose (g a (m + 1)) ((ℓ - j) / (m + 1)) := by
        ext a
        rw [PowerSeries.coeff_subst_X_pow (Nat.add_one_ne_zero m), ite_eq_left hdvd,
          PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
          Algebra.algebraMap_self, RingHom.id_apply]
      rw [hterm]
      exact (continuous_ringChoose _).comp (hg (m + 1) (Nat.succ_pos m) le_rfl)
    · have hterm : (fun a ↦ PowerSeries.coeff (ℓ - j)
          ((PowerSeries.binomialSeries ℝ (g a (m + 1))).subst (PowerSeries.X ^ (m + 1)))) =
          fun _ ↦ (0 : ℝ) := by
        ext a
        rw [PowerSeries.coeff_subst_X_pow (Nat.add_one_ne_zero m), ite_eq_right hdvd]
      rw [hterm]
      exact continuous_const

/-- `phi n` is continuous on `Fin n → ℝ`. -/
theorem continuous_phi (n : ℕ) : Continuous (phi n) := by
  refine continuous_pi fun i ↦ ?_
  simp_rw [phi_apply]
  exact continuous_const.mul
    (continuous_coeff_binomialProdSeries (fun k _ _ ↦ continuous_extendSeq_eval n k) (i.1 + 1))

/-- `phiInv n` is continuous on `Fin n → ℝ`. -/
theorem continuous_phiInv (n : ℕ) : Continuous (phiInv n) := by
  have hseq : ∀ k : ℕ, Continuous (fun u : Fin n → ℝ ↦ phiInvSeq u k) := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      by_cases hk : 1 ≤ k ∧ k ≤ n
      · have heq : (fun u : Fin n → ℝ ↦ phiInvSeq u k) =
            fun u ↦ ((k.factorial : ℝ))⁻¹ * u ⟨k - 1, by omega⟩ -
              PowerSeries.coeff k (PowerSeries.binomialProdSeries (k - 1) (phiInvSeq u)) :=
          funext fun u ↦ phiInvSeq_of_le u hk.1 hk.2
        rw [heq]
        refine (continuous_const.mul (continuous_apply _)).sub ?_
        exact continuous_coeff_binomialProdSeries
          (fun m _ hmk ↦ ih m (by omega)) k
      · have heq : (fun u : Fin n → ℝ ↦ phiInvSeq u k) = fun _ ↦ (0 : ℝ) :=
          funext fun u ↦ phiInvSeq_of_not_mem u hk
        rw [heq]
        exact continuous_const
  exact continuous_pi fun i ↦ hseq (i.1 + 1)

/-- `phi n` bundled as a homeomorphism `(Fin n → ℝ) ≃ₜ (Fin n → ℝ)`. -/
@[expose] noncomputable def phiHomeomorph (n : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) where
  toEquiv := phiEquiv n
  continuous_toFun := continuous_phi n
  continuous_invFun := continuous_phiInv n

/-- Forward evaluation of `phiHomeomorph`. -/
@[simp, grind =]
theorem phiHomeomorph_apply (n : ℕ) (x : Fin n → ℝ) : phiHomeomorph n x = phi n x := by
  rfl

/-- Inverse evaluation of `phiHomeomorph`. -/
@[simp, grind =]
theorem phiHomeomorph_symm_apply (n : ℕ) (u : Fin n → ℝ) :
    (phiHomeomorph n).symm u = phiInv n u := by
  rfl

end PhiAlgebraAndGroup

section CauchySubsemigroupExtension

/-- If `S ⊆ Fin n → ℝ` is closed under addition and has nonempty interior, then `S - S = ℝ^n`:
every vector `w : Fin n → ℝ` can be written as `x - y` with `x, y ∈ S` (Section 5, line 257). -/
theorem sub_self_eq_univ_of_subsemigroup_interior_nonempty {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hS_int : (interior S).Nonempty) :
    ∀ w : Fin n → ℝ, ∃ x ∈ S, ∃ y ∈ S, w = x - y := by
  obtain ⟨v, hv⟩ := hS_int
  have hvS : v ∈ S := interior_subset hv
  let D : AddSubgroup (Fin n → ℝ) :=
    { carrier := {w | ∃ x ∈ S, ∃ y ∈ S, w = x - y}
      add_mem' := by
        rintro _ _ ⟨x₁, hx₁, y₁, hy₁, rfl⟩ ⟨x₂, hx₂, y₂, hy₂, rfl⟩
        exact ⟨x₁ + x₂, hS_add x₁ hx₁ x₂ hx₂, y₁ + y₂, hS_add y₁ hy₁ y₂ hy₂, by abel⟩
      zero_mem' := ⟨v, hvS, v, hvS, (sub_self v).symm⟩
      neg_mem' := by
        rintro _ ⟨x, hx, y, hy, rfl⟩
        exact ⟨y, hy, x, hx, neg_sub x y⟩ }
  let V₀ : Set (Fin n → ℝ) := (fun z ↦ v + z) ⁻¹' interior S
  have hV₀_open : IsOpen V₀ := isOpen_interior.preimage (continuous_const.add continuous_id)
  have h0V₀ : (0 : Fin n → ℝ) ∈ V₀ := by simpa [V₀] using hv
  have hV₀_sub : V₀ ⊆ (D : Set (Fin n → ℝ)) := fun z hz ↦
    ⟨v + z, interior_subset hz, v, hvS, (add_sub_cancel_left v z).symm⟩
  intro w
  have hcont : Continuous (fun t : ℝ ↦ t • w) := continuous_id.smul continuous_const
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (Filter.tendsto_add_atTop_nat 1))
  have htend : Filter.Tendsto (fun m : ℕ ↦ (((m + 1 : ℕ) : ℝ))⁻¹ • w) Filter.atTop (𝓝 0) := by
    have h0 : (0 : ℝ) • w = (0 : Fin n → ℝ) := zero_smul ℝ w
    rw [← h0]
    exact (hcont.tendsto 0).comp hinv
  obtain ⟨m, hm⟩ := (htend.eventually (hV₀_open.mem_nhds h0V₀)).exists
  have hmD : (((m + 1 : ℕ) : ℝ))⁻¹ • w ∈ D := hV₀_sub hm
  have hnsmul : (m + 1) • ((((m + 1 : ℕ) : ℝ))⁻¹ • w) ∈ D := D.nsmul_mem hmD (m + 1)
  have hcancel : (m + 1) • ((((m + 1 : ℕ) : ℝ))⁻¹ • w) = w := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)), one_smul]
  rw [hcancel] at hnsmul
  exact hnsmul

/-- **Proposition 5.2 (ambient `ContinuousOn` form)**: any continuous additive function on an
additive sub-semigroup `S ⊆ Fin n → ℝ` with nonempty interior extends to a unique linear
functional `(Fin n → ℝ) →ₗ[ℝ] ℝ`. -/
theorem existsUnique_linearMap_eq_on_of_continuousOn_add {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hS_int : (interior S).Nonempty)
    {g : (Fin n → ℝ) → ℝ} (hg_cont : ContinuousOn g S)
    (hg_add : ∀ x ∈ S, ∀ y ∈ S, g (x + y) = g x + g y) :
    ∃! L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ S, L x = g x := by
  have hspan := sub_self_eq_univ_of_subsemigroup_interior_nonempty hS_add hS_int
  have hwd : ∀ {x₁ y₁ x₂ y₂ : Fin n → ℝ}, x₁ ∈ S → y₁ ∈ S → x₂ ∈ S → y₂ ∈ S →
      x₁ - y₁ = x₂ - y₂ → g x₁ - g y₁ = g x₂ - g y₂ := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ heq
    have hsum_eq : x₁ + y₂ = x₂ + y₁ := by
      calc
        x₁ + y₂ = (x₁ - y₁) + (y₁ + y₂) := by abel
        _ = (x₂ - y₂) + (y₁ + y₂) := by rw [heq]
        _ = x₂ + y₁ := by abel
    have hg_eq : g (x₁ + y₂) = g (x₂ + y₁) := congrArg g hsum_eq
    rw [hg_add x₁ hx₁ y₂ hy₂, hg_add x₂ hx₂ y₁ hy₁] at hg_eq
    linarith
  choose x_of hx_of y_of hy_of hrepr using hspan
  let gBarFun : (Fin n → ℝ) → ℝ := fun w ↦ g (x_of w) - g (y_of w)
  have hgBar_sub : ∀ {x y : Fin n → ℝ}, x ∈ S → y ∈ S → gBarFun (x - y) = g x - g y :=
    fun hx hy ↦ hwd (hx_of _) (hy_of _) hx hy (hrepr _).symm
  obtain ⟨v, hv⟩ := hS_int
  have hvS : v ∈ S := interior_subset hv
  have hgBar_on_S : ∀ s ∈ S, gBarFun s = g s := by
    intro s hs
    have hrepr_s : s = (s + v) - v := (add_sub_cancel_right s v).symm
    rw [hrepr_s, hgBar_sub (hS_add s hs v hvS) hvS, hg_add s hs v hvS]
    ring
  let gBar : (Fin n → ℝ) →+ ℝ :=
    { toFun := gBarFun
      map_zero' := by
        rw [← sub_self v, hgBar_sub hvS hvS, sub_self]
      map_add' := fun w₁ w₂ ↦ by
        have hw : w₁ + w₂ = (x_of w₁ + x_of w₂) - (y_of w₁ + y_of w₂) := by
          calc
            w₁ + w₂ = (x_of w₁ - y_of w₁) + (x_of w₂ - y_of w₂) :=
              congrArg₂ (· + ·) (hrepr w₁) (hrepr w₂)
            _ = (x_of w₁ + x_of w₂) - (y_of w₁ + y_of w₂) := by abel
        rw [hw, hgBar_sub (hS_add _ (hx_of w₁) _ (hx_of w₂)) (hS_add _ (hy_of w₁) _ (hy_of w₂)),
          hg_add _ (hx_of w₁) _ (hx_of w₂), hg_add _ (hy_of w₁) _ (hy_of w₂)]
        dsimp only [gBarFun]
        ring }
  have hgBar_cont : Continuous gBar := by
    refine continuous_of_continuousAt_zero gBar ?_
    have hV₀_nhds : (fun z : Fin n → ℝ ↦ v + z) ⁻¹' interior S ∈ 𝓝 (0 : Fin n → ℝ) :=
      (isOpen_interior.preimage (continuous_const.add continuous_id)).mem_nhds
        (by simpa using hv)
    have hev : (gBar : (Fin n → ℝ) → ℝ) =ᶠ[𝓝 0] fun z ↦ g (v + z) - g v := by
      filter_upwards [hV₀_nhds] with z hz
      change gBarFun z = g (v + z) - g v
      have hz_eq : z = (v + z) - v := (add_sub_cancel_left v z).symm
      conv_lhs => rw [hz_eq]
      exact hgBar_sub (interior_subset hz) hvS
    have hg_at_v : ContinuousAt g v := hg_cont.continuousAt (mem_interior_iff_mem_nhds.mp hv)
    have hshift_cont : ContinuousAt (fun z : Fin n → ℝ ↦ g (v + z) - g v) 0 := by
      have hadd0 : ContinuousAt (fun z : Fin n → ℝ ↦ v + z) 0 :=
        (continuous_const.add continuous_id).continuousAt
      have hcomp : ContinuousAt (fun z : Fin n → ℝ ↦ g (v + z)) 0 := by
        rw [show v = v + (0 : Fin n → ℝ) by simp] at hg_at_v
        exact hg_at_v.comp hadd0
      exact hcomp.sub continuousAt_const
    exact hshift_cont.congr_of_eventuallyEq hev
  let L : (Fin n → ℝ) →ₗ[ℝ] ℝ := (gBar.toRealLinearMap hgBar_cont).toLinearMap
  have hL : ∀ s ∈ S, L s = g s := fun s hs ↦ hgBar_on_S s hs
  refine ⟨L, hL, fun L' hL' ↦ LinearMap.ext fun w ↦ ?_⟩
  rw [hrepr w, map_sub, map_sub, hL' _ (hx_of w), hL' _ (hy_of w),
    hL _ (hx_of w), hL _ (hy_of w)]

/-- **Proposition 5.2 (subtype signature)**: let `S ⊆ Fin n → ℝ` be an additive sub-semigroup
with nonempty interior and `g : S → ℝ` a continuous additive function; then `g` extends to a
unique linear functional on `Fin n → ℝ`. -/
theorem existsUnique_linearMap_extension_of_subsemigroup {n : ℕ} {S : Set (Fin n → ℝ)}
    (hS_add : ∀ x ∈ S, ∀ y ∈ S, x + y ∈ S) (hS_int : (interior S).Nonempty)
    {g : S → ℝ} (hg_cont : Continuous g)
    (hg_add : ∀ x y : S, g ⟨x.1 + y.1, hS_add x.1 x.2 y.1 y.2⟩ = g x + g y) :
    ∃! L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x : S, L x.1 = g x := by
  classical
  let gAmb : (Fin n → ℝ) → ℝ := fun x ↦ if hx : x ∈ S then g ⟨x, hx⟩ else 0
  have hgAmb_on : ∀ x : S, gAmb x.1 = g x := fun x ↦ dite_eq_left x.2
  have hgAmb_cont : ContinuousOn gAmb S := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hrestrict : S.domRestrict gAmb = g := funext hgAmb_on
    rwa [hrestrict]
  have hgAmb_add : ∀ x ∈ S, ∀ y ∈ S, gAmb (x + y) = gAmb x + gAmb y := by
    intro x hx y hy
    rw [hgAmb_on ⟨x + y, hS_add x hx y hy⟩, hgAmb_on ⟨x, hx⟩, hgAmb_on ⟨y, hy⟩]
    exact hg_add ⟨x, hx⟩ ⟨y, hy⟩
  obtain ⟨L, hL, huniq⟩ :=
    existsUnique_linearMap_eq_on_of_continuousOn_add hS_add hS_int hgAmb_cont hgAmb_add
  refine ⟨L, fun x ↦ (hL x.1 x.2).trans (hgAmb_on x), fun L' hL' ↦ huniq L' fun x hx ↦ ?_⟩
  exact (hL' ⟨x, hx⟩).trans (hgAmb_on ⟨x, hx⟩).symm

/-- On an atomless standard Borel probability space, `phi n ⁻¹' momentSet P n` is closed under
addition. -/
theorem add_mem_preimage_phi_momentSet {Ω : Type*} [MeasurableSpace Ω] [StandardBorelSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P] {n : ℕ}
    {x y : Fin n → ℝ} (hx : x ∈ phi n ⁻¹' momentSet P n) (hy : y ∈ phi n ⁻¹' momentSet P n) :
    x + y ∈ phi n ⁻¹' momentSet P n := by
  simp only [Set.mem_preimage] at hx hy ⊢
  rw [phi_add]
  exact hurwitzMul_mem_momentSet P hx hy

/-- On an atomless standard Borel probability space, `phi n ⁻¹' momentSet P n` has nonempty
interior (Section 5, line 243). -/
theorem interior_preimage_phi_momentSet_nonempty {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    (n : ℕ) :
    (interior (phi n ⁻¹' momentSet P n)).Nonempty := by
  obtain ⟨U, hU_open, hU_mem, hU_sub⟩ := exists_open_nhd_factorialTuple_subset_momentSet P n
  refine ⟨phiInv n (factorialTuple n), interior_maximal (Set.preimage_mono hU_sub)
    (hU_open.preimage (continuous_phi n)) ?_⟩
  simpa using hU_mem

/-- Applying Proposition 5.2 to `S = phi n ⁻¹' momentSet P n`: any `f` continuous on
`momentSet P n` and Hurwitz-additive on `momentSet P n` satisfies that `f ∘ phi n` extends to a
unique linear functional on `Fin n → ℝ`. -/
theorem existsUnique_linearMap_comp_phi_of_hurwitzMul_additive {Ω : Type*} [MeasurableSpace Ω]
    [StandardBorelSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] [NullSingletonClass P]
    {n : ℕ} {f : (Fin n → ℝ) → ℝ} (hf_cont : ContinuousOn f (momentSet P n))
    (hf_add : ∀ u ∈ momentSet P n, ∀ v ∈ momentSet P n, f (hurwitzMul u v) = f u + f v) :
    ∃! L : (Fin n → ℝ) →ₗ[ℝ] ℝ, ∀ x ∈ phi n ⁻¹' momentSet P n, L x = f (phi n x) := by
  refine existsUnique_linearMap_eq_on_of_continuousOn_add
    (fun x hx y hy ↦ add_mem_preimage_phi_momentSet P hx hy)
    (interior_preimage_phi_momentSet_nonempty P n)
    (hf_cont.comp (continuous_phi n).continuousOn fun _ hx ↦ hx) ?_
  intro x hx y hy
  rw [phi_add]
  exact hf_add (phi n x) hx (phi n y) hy

end CauchySubsemigroupExtension

section CumulantLinearFormula

/-- Power series coefficient formula for $\log(1 + z^d)$ (Section 5, lines 268–271):
for `d ≥ 1` and `m ≥ 1`, `[z^m] \log(1 + z^d) = (-1)^{m / d + 1} / (m / d)` when `d ∣ m` and `0`
otherwise. -/
theorem coeff_log_subst_X_pow {d m : ℕ} (hd : 1 ≤ d) (hm : 1 ≤ m) :
    PowerSeries.coeff m ((PowerSeries.log ℝ).subst (PowerSeries.X ^ d : ℝ⟦X⟧)) =
      if d ∣ m then (-1 : ℝ) ^ (m / d + 1) / ((m / d : ℕ) : ℝ) else 0 := by
  have hd0 : d ≠ 0 := Nat.ne_of_gt hd
  rw [PowerSeries.coeff_subst_X_pow hd0 (PowerSeries.log ℝ)]
  by_cases hdvd : d ∣ m
  · have hq_pos : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm hdvd) hd
    rw [ite_eq_left hdvd, ite_eq_left hdvd, Algebra.algebraMap_self, RingHom.id_apply,
      PowerSeries.coeff_log, ite_eq_right (Nat.ne_of_gt hq_pos)]
    simp
  · rw [ite_eq_right hdvd, ite_eq_right hdvd]

/-- **Divisor-sum linearization formula (`\eqref{cumulantlinear}`)** (Section 5, line 276):
for `1 ≤ ℓ ≤ n` and `x : Fin n → ℝ`,
$\overline{B}_\ell(\varphi(x)) = (\ell - 1)! \sum_{d \mid \ell} (-1)^{\ell / d + 1} d\, x_d$. -/
theorem logarithmicBellPoly_extendSeq_phi {n ℓ : ℕ} (h1 : 1 ≤ ℓ) (hℓn : ℓ ≤ n)
    (x : Fin n → ℝ) :
    Combinatorics.logarithmicBellPoly ℓ (extendSeq (phi n x)) =
      ((ℓ - 1).factorial : ℝ) *
        ∑ d ∈ ℓ.divisors, (-1 : ℝ) ^ (ℓ / d + 1) * (d : ℝ) * extendSeq x d := by
  have hcongr :
      Combinatorics.logarithmicBellPoly ℓ (extendSeq (phi n x)) =
        Combinatorics.logarithmicBellPoly ℓ
          (fun m ↦ (m.factorial : ℝ) *
            PowerSeries.coeff m (PowerSeries.binomialProdSeries n (extendSeq x))) :=
    Combinatorics.logarithmicBellPoly_congr fun m hm1 hmℓ ↦
      extendSeq_phi x hm1 (hmℓ.trans hℓn)
  rw [hcongr, Combinatorics.logarithmicBellPoly_binomialProdSeries_of_pos h1 hℓn]

/-- The linear functional `x ↦ \overline{B}_{i + 1}(\varphi(x))` on `Fin n → ℝ` induced by the
divisor-sum formula `\eqref{cumulantlinear}`. -/
noncomputable def logBellCompPhiLinear (n : ℕ) (i : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ where
  toFun x := Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq (phi n x))
  map_add' x y := by
    rw [logarithmicBellPoly_extendSeq_phi (Nat.succ_pos i.1) i.isLt,
      logarithmicBellPoly_extendSeq_phi (Nat.succ_pos i.1) i.isLt,
      logarithmicBellPoly_extendSeq_phi (Nat.succ_pos i.1) i.isLt, ← mul_add,
      ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [extendSeq_add]
    ring
  map_smul' r x := by
    rw [logarithmicBellPoly_extendSeq_phi (Nat.succ_pos i.1) i.isLt,
      logarithmicBellPoly_extendSeq_phi (Nat.succ_pos i.1) i.isLt, RingHom.id_apply, smul_eq_mul,
      ← mul_assoc, mul_comm r ((i.1 + 1 - 1).factorial : ℝ), mul_assoc]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [extendSeq_smul]
    ring

/-- Definitional unfolding of `logBellCompPhiLinear`. -/
theorem logBellCompPhiLinear_def (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    logBellCompPhiLinear n i x =
      Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq (phi n x)) := by
  rfl

/-- Evaluation of `logBellCompPhiLinear` on a vector `x : Fin n → ℝ`. -/
@[simp, grind =]
theorem logBellCompPhiLinear_apply (n : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    logBellCompPhiLinear n i x =
      Combinatorics.logarithmicBellPoly (i.1 + 1) (extendSeq (phi n x)) := by
  rfl

end CumulantLinearFormula

end Papers.arxiv_2606_29615
