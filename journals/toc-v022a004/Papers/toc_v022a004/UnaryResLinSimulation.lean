module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yaroslav Alekseev ®, "A Lower Bound for
   Polynomial Calculus with Extension Rule", toc-v022a004, DOI:
   https://doi.org/10.4086/toc.2026.v022a004. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.toc_v022a004.AffineSumRange
public import Papers.toc_v022a004.Defs
public import Papers.toc_v022a004.ResLinSimulation

import Mathlib.Data.Rat.Cast.Lemmas

/-!
# `ΣΠΣ-PC_ℚ` Simulation of Unary `Res-Lin_ℤ` (Theorem 4.10)

This module formalizes Theorem 4.10 (Section 4.2) of Yaroslav Alekseev, *"A Lower Bound for
Polynomial Calculus with Extension Rule"*, Theory of Computing, Vol. 22, Article 4 (2026),
`doi:10.4086/toc.2026.v022a004`.

## Main results

* `Papers.toc_v022a004.theorem_4_10_unaryResLin_to_sigmaPiSigmaPC`: polynomial-size simulation
  of Unary `Res-Lin_ℤ` derivations in square-root-free `ΣΠΣ-PC_ℚ` (Theorem 4.10), eliminating
  idempotency factors iteratively without the square root rule.
-/

public section

namespace Papers.toc_v022a004

open MvPolynomial

/-! ### Prefix-sum affine forms for Unary `Res-Lin_ℤ` idempotency simulation -/

/-- Prefix `ℓ₁`-norm `M_i = |a_0| + ∑_{j < i} |a_j|` of an integer linear equation `L`. -/
def prefixM {n : ℕ} (L : LinearEq n ℤ) (i : ℕ) : ℕ :=
  L.rhs.natAbs + ∑ j : Fin n, if j.val < i then (L.coeffs j).natAbs else 0

theorem prefixM_zero {n : ℕ} (L : LinearEq n ℤ) : prefixM L 0 = L.rhs.natAbs := by
  simp [prefixM]

theorem prefixM_succ {n : ℕ} (L : LinearEq n ℤ) {i : ℕ} (hi : i < n) :
    prefixM L (i + 1) = prefixM L i + (L.coeffs ⟨i, hi⟩).natAbs := by
  unfold prefixM
  have hsum :
      (∑ j : Fin n, if j.val < i + 1 then (L.coeffs j).natAbs else 0) =
        (∑ j : Fin n, if j.val < i then (L.coeffs j).natAbs else 0) +
          (L.coeffs ⟨i, hi⟩).natAbs := by
    have hsplit : ∀ j : Fin n,
        (if j.val < i + 1 then (L.coeffs j).natAbs else 0) =
          (if j.val < i then (L.coeffs j).natAbs else 0) +
            (if j = ⟨i, hi⟩ then (L.coeffs j).natAbs else 0) := by
      intro j
      by_cases hlt : j.val < i
      · have hne : j ≠ ⟨i, hi⟩ := fun h => by subst h; simp at hlt
        have hlt1 : j.val < i + 1 := by omega
        simp [hlt, hlt1, hne]
      · by_cases heq : j = ⟨i, hi⟩
        · subst heq; simp
        · have hne : j.val ≠ i := fun h => heq (Fin.ext h)
          have hnot : ¬ j.val < i + 1 := by omega
          simp [hlt, heq, hnot]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  omega

theorem prefixM_le_intUnarySize {n : ℕ} (L : LinearEq n ℤ) (i : ℕ) :
    prefixM L i + n + 1 ≤ L.intUnarySize := by
  rw [prefixM, LinearEq.intUnarySize_eq]
  have hr : L.rhs.natAbs + 1 = intUnarySize L.rhs := by
    rw [intUnarySize_eq_one_add_natAbs]; omega
  have hs : (∑ j : Fin n, if j.val < i then (L.coeffs j).natAbs else 0) + n ≤
      ∑ j : Fin n, intUnarySize (L.coeffs j) := by
    calc (∑ j : Fin n, if j.val < i then (L.coeffs j).natAbs else 0) + n
        = ∑ j : Fin n, ((if j.val < i then (L.coeffs j).natAbs else 0) + 1) := by
            rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              smul_eq_mul, mul_one]
      _ ≤ ∑ j : Fin n, intUnarySize (L.coeffs j) := by
            refine Finset.sum_le_sum fun j _ => ?_
            rw [intUnarySize_eq_one_add_natAbs]
            split_ifs <;> omega
  omega

/-- Shifted prefix linear equation representing `(∑_{j < i} a_j x_j - a_0 + M_i) - k = 0`. -/
def prefixShiftEq {n : ℕ} (L : LinearEq n ℤ) (i k : ℕ) : LinearEq n ℚ where
  coeffs := fun j => if j.val < i then (L.coeffs j : ℚ) else 0
  rhs := (L.rhs : ℚ) - (prefixM L i : ℚ) + (k : ℚ)

/-- Single-variable shifted linear equation representing `(a_j x_j + |a_j|) - k = 0`. -/
def stepShiftEq {n : ℕ} (c : ℤ) (j : Fin n) (k : ℕ) : LinearEq n ℚ where
  coeffs := fun t => if t = j then (c : ℚ) else 0
  rhs := -(c.natAbs : ℚ) + (k : ℚ)

/-- Base affine form `∑_{j < i} a_j x_j - a_0 + M_i`. -/
def prefixAffineForm {n : ℕ} (L : LinearEq n ℤ) (i : ℕ) : AffineForm n ℚ where
  const := -(L.rhs : ℚ) + (prefixM L i : ℚ)
  coeffs := fun j => if j.val < i then (L.coeffs j : ℚ) else 0

/-- Step affine form `a_j x_j + |a_j|`. -/
def stepAffineForm {n : ℕ} (c : ℤ) (j : Fin n) : AffineForm n ℚ where
  const := (c.natAbs : ℚ)
  coeffs := fun t => if t = j then (c : ℚ) else 0

theorem prefixShiftEq_toPoly {n : ℕ} (L : LinearEq n ℤ) (i k : ℕ) :
    (prefixShiftEq L i k).toPoly = (prefixAffineForm L i).toPoly - C (k : ℚ) := by
  simp only [prefixShiftEq, prefixAffineForm, LinearEq.toPoly_eq, AffineForm.toPoly_eq,
    map_add, map_sub, map_neg]
  ring

theorem stepShiftEq_toPoly {n : ℕ} (c : ℤ) (j : Fin n) (k : ℕ) :
    (stepShiftEq c j k).toPoly = (stepAffineForm c j).toPoly - C (k : ℚ) := by
  simp only [stepShiftEq, stepAffineForm, LinearEq.toPoly_eq, AffineForm.toPoly_eq,
    map_add, map_neg]
  ring

theorem prefixAffineForm_succ_toPoly {n : ℕ} (L : LinearEq n ℤ) {i : ℕ} (hi : i < n) :
    (prefixAffineForm L (i + 1)).toPoly =
      (prefixAffineForm L i).toPoly + (stepAffineForm (L.coeffs ⟨i, hi⟩) ⟨i, hi⟩).toPoly := by
  simp only [prefixAffineForm, stepAffineForm, AffineForm.toPoly_eq, prefixM_succ L hi,
    Nat.cast_add, map_add]
  have hsum :
      (∑ j : Fin n, C (if j.val < i + 1 then (L.coeffs j : ℚ) else 0) * X j) =
        (∑ j : Fin n, C (if j.val < i then (L.coeffs j : ℚ) else 0) * X j) +
          ∑ j : Fin n, C (if j = ⟨i, hi⟩ then (L.coeffs ⟨i, hi⟩ : ℚ) else 0) * X j := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hlt : j.val < i
    · have hne : j ≠ ⟨i, hi⟩ := fun h => by subst h; simp at hlt
      have hlt1 : j.val < i + 1 := by omega
      simp [hlt, hlt1, hne]
    · by_cases heq : j = ⟨i, hi⟩
      · subst heq; simp
      · have hne : j.val ≠ i := fun h => heq (Fin.ext h)
        have hnot : ¬ j.val < i + 1 := by omega
        simp [hlt, heq, hnot]
  rw [hsum]
  ring

theorem prefixAffineForm_n_toPoly {n : ℕ} (L : LinearEq n ℤ) :
    (prefixAffineForm L n).toPoly = L.toRat.toPoly + C (prefixM L n : ℚ) := by
  simp only [prefixAffineForm, AffineForm.toPoly_eq, LinearEq.toPoly_eq, LinearEq.toRat_coeffs,
    LinearEq.toRat_rhs, Fin.isLt, ↓reduceIte, map_add, map_neg]
  ring

theorem ratPolySize_prefixAffineForm_le {n : ℕ} (L : LinearEq n ℤ) (i : ℕ) :
    ratPolySize (prefixAffineForm L i).toPoly ≤ 6 * L.intUnarySize := by
  have heq : (prefixAffineForm L i).toPoly = (prefixShiftEq L i 0).toPoly := by
    rw [prefixShiftEq_toPoly]; simp
  rw [heq]
  refine (ratPolySize_linearEq_toPoly_le (prefixShiftEq L i 0)).trans ?_
  rw [LinearEq.ratSize_eq, LinearEq.intUnarySize_eq]
  have hrat_int : ∀ z : ℤ, ratSize (z : ℚ) ≤ z.natAbs + 2 := by
    intro z
    rw [ratSize_intCast]
    have h1 := intBinSize_le_intUnarySize z
    rw [intUnarySize_eq_one_add_natAbs] at h1
    omega
  have hrhs : ratSize ((L.rhs : ℚ) - (prefixM L i : ℚ) + (0 : ℕ)) ≤ 3 * L.intUnarySize := by
    have hcast : ((L.rhs : ℚ) - (prefixM L i : ℚ) + (0 : ℕ)) =
        ((L.rhs - (prefixM L i : ℤ) : ℤ) : ℚ) := by push_cast; ring
    rw [hcast]
    have h1 := hrat_int (L.rhs - (prefixM L i : ℤ))
    have h2 : (L.rhs - (prefixM L i : ℤ)).natAbs ≤ L.rhs.natAbs + prefixM L i := by
      have := Int.natAbs_sub_le L.rhs (prefixM L i : ℤ)
      simpa using this
    have h3 := prefixM_le_intUnarySize L i
    have h4 : L.rhs.natAbs + 1 ≤ L.intUnarySize := by
      rw [LinearEq.intUnarySize_eq, intUnarySize_eq_one_add_natAbs]; omega
    omega
  have hsum : ∑ j : Fin n, ratSize (if j.val < i then (L.coeffs j : ℚ) else 0) ≤
      2 * ∑ j : Fin n, intUnarySize (L.coeffs j) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ => ?_
    split_ifs
    · have h1 := hrat_int (L.coeffs j)
      rw [intUnarySize_eq_one_add_natAbs]
      omega
    · have h0 : ratSize 0 = 2 := by decide
      rw [intUnarySize_eq_one_add_natAbs]
      omega
  have hsum_le : ∑ j : Fin n, intUnarySize (L.coeffs j) ≤ L.intUnarySize := by
    rw [LinearEq.intUnarySize_eq]; omega
  have hU_eq : L.intUnarySize = intUnarySize L.rhs + ∑ j : Fin n, intUnarySize (L.coeffs j) :=
    LinearEq.intUnarySize_eq L
  simp only [prefixShiftEq]
  omega

theorem ratPolySize_stepAffineForm_le {n : ℕ} (c : ℤ) (j : Fin n) :
    ratPolySize (stepAffineForm c j).toPoly ≤ 20 * (c.natAbs + 2) := by
  have h1 := ratPolySize_add_le (C (c.natAbs : ℚ)) (C (c : ℚ) * X j)
  have hform : (stepAffineForm c j).toPoly = C (c.natAbs : ℚ) + C (c : ℚ) * X j := by
    simp only [stepAffineForm, AffineForm.toPoly_eq, apply_ite C, map_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hform]
  have hrat_int : ∀ z : ℤ, ratSize (z : ℚ) ≤ z.natAbs + 2 := by
    intro z
    rw [ratSize_intCast]
    have h := intBinSize_le_intUnarySize z
    rw [intUnarySize_eq_one_add_natAbs] at h
    omega
  have h2 : ratPolySize (C (c.natAbs : ℚ) : MvPolynomial (Fin n) ℚ) ≤ c.natAbs + 2 := by
    have hc := ratPolySize_C_le (V := Fin n) (c.natAbs : ℚ)
    have hr := hrat_int (c.natAbs : ℤ)
    simp only [Int.natAbs_natCast] at hr
    exact hc.trans hr
  have h3 : ratPolySize (C (c : ℚ) * X j : MvPolynomial (Fin n) ℚ) ≤ c.natAbs + 2 := by
    rw [mul_comm, ratPolySize_mul_X]
    exact (ratPolySize_C_le (V := Fin n) (c : ℚ)).trans (hrat_int c)
  omega

/-- Derive the base range product `∏_{k = 0}^{2 M_0} X (u k) = 0` at level `i = 0` (no `x_j`). -/
private theorem derive_prefix_zero_range {n m : ℕ}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation false Γ ls) (L : LinearEq n ℤ)
    (idx : LinearEq n ℚ → Fin m)
    (hax : ∀ k ≤ 2 * prefixM L 0,
      X (Sum.inr (idx (prefixShiftEq L 0 k))) -
        rename Sum.inl (prefixShiftEq L 0 k).toPoly ∈ Γ) :
    ∃ ls', IsPCDerivation false Γ ls' ∧ ls ⊆ ls' ∧
      varRangeProd (fun k => Sum.inr (idx (prefixShiftEq L 0 k))) 0 (2 * prefixM L 0 + 1) ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls + 6 * prefixM L 0 + 3 := by
  let M0 := prefixM L 0
  have hM0 : M0 = L.rhs.natAbs := prefixM_zero L
  let k0 : ℕ := (L.rhs.natAbs - L.rhs).toNat
  have hk0_nonneg : (0 : ℤ) ≤ (L.rhs.natAbs : ℤ) - L.rhs := by
    have := le_abs_self L.rhs
    have habs : |L.rhs| = (L.rhs.natAbs : ℤ) := Int.abs_eq_natAbs L.rhs
    omega
  have hk0_cast : (k0 : ℤ) = (L.rhs.natAbs : ℤ) - L.rhs := Int.toNat_of_nonneg hk0_nonneg
  have hk0_le : k0 ≤ 2 * M0 := by
    have hneg : -(L.rhs.natAbs : ℤ) ≤ L.rhs := by
      have := neg_abs_le L.rhs
      have habs : |L.rhs| = (L.rhs.natAbs : ℤ) := Int.abs_eq_natAbs L.rhs
      omega
    omega
  have hpoly0 : (prefixShiftEq L 0 k0).toPoly = 0 := by
    rw [prefixShiftEq_toPoly, prefixAffineForm, AffineForm.toPoly_eq]
    have hsum0 : ∑ j : Fin n,
        C (if j.val < 0 then (L.coeffs j : ℚ) else 0) * X j = 0 := by
      refine Finset.sum_eq_zero fun j _ => by simp
    rw [hsum0, add_zero, ← map_sub]
    have hq : -(L.rhs : ℚ) + (M0 : ℚ) - (k0 : ℚ) = 0 := by
      have hk0_q : (k0 : ℚ) = (L.rhs.natAbs : ℚ) - (L.rhs : ℚ) := by
        rw [← Int.cast_natCast k0, hk0_cast, Int.cast_sub, Int.cast_natCast]
      rw [hM0, hk0_q]; ring
    simp [M0, hq]
  let v : ℕ → Fin n ⊕ Fin m := fun k => Sum.inr (idx (prefixShiftEq L 0 k))
  have hax0 : X (v k0) ∈ Γ := by
    simpa [v, hpoly0] using hax k0 hk0_le
  let ls1 := X (v k0) :: ls
  have h1 : IsPCDerivation false Γ ls1 := h.mem hax0
  let vs : List (Fin n ⊕ Fin m) :=
    (List.range' 0 k0).map v ++ (List.range' (k0 + 1) (2 * M0 - k0)).map v
  have hvs_len : vs.length = 2 * M0 := by
    simp only [vs, List.length_append, List.length_map, List.length_range']; omega
  obtain ⟨ls2, h2, hsub2, hmem2, hsz2⟩ := exists_pc_mul_varList h1 List.mem_cons_self vs
  have hprod_eq : (vs.map X).prod * X (v k0) = varRangeProd v 0 (2 * M0 + 1) := by
    rw [varRangeProd_split_one v (show k0 < 2 * M0 + 1 by omega)]
    have hsub : 2 * M0 + 1 - 1 - k0 = 2 * M0 - k0 := by omega
    rw [hsub]
    simp only [vs, List.map_append, List.prod_append, varRangeProd_eq_varProd, varProd_eq]
    ring
  refine ⟨ls2, h2, fun q hq => hsub2 (List.mem_cons_of_mem _ hq), hprod_eq ▸ hmem2, ?_⟩
  simp only [ls1, ratProofSize_cons, ratPolySize_X, hvs_len] at hsz2
  omega

/-- Derive the single-variable range product `∏_{k = 0}^{2 |c|} y_k = 0` for `y_k = c x_j + |c| - k`
from the Boolean axiom `x_j^2 - x_j = 0` (square-root-free). -/
private theorem derive_step_range {n m : ℕ}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation false Γ ls) (c : ℤ) (j : Fin n)
    (idx : LinearEq n ℚ → Fin m)
    (hbool : rename (Sum.inl : Fin n → Fin n ⊕ Fin m)
      (Cslib.Logic.PL.Algebraic.boolAxiom j) ∈ Γ)
    (hax : ∀ k ≤ 2 * c.natAbs,
      X (Sum.inr (idx (stepShiftEq c j k))) -
        rename Sum.inl (stepShiftEq c j k).toPoly ∈ Γ) :
    ∃ ls', IsPCDerivation false Γ ls' ∧ ls ⊆ ls' ∧
      varRangeProd (fun k => Sum.inr (idx (stepShiftEq c j k))) 0 (2 * c.natAbs + 1) ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls + 500 * (c.natAbs + 1) ^ 2 := by
  let v : ℕ → Fin n ⊕ Fin m := fun k => Sum.inr (idx (stepShiftEq c j k))
  by_cases hc : c = 0
  · subst hc
    have hpoly0 : (stepShiftEq 0 j 0).toPoly = 0 := by
      simp [stepShiftEq, LinearEq.toPoly_eq]
    have hax0 : X (v 0) ∈ Γ := by
      simpa [v, hpoly0] using hax 0 le_rfl
    refine ⟨X (v 0) :: ls, h.mem hax0, fun q hq => List.mem_cons_of_mem _ hq, ?_, ?_⟩
    · have hprod : varRangeProd v 0 1 = X (v 0) := by
        rw [varRangeProd_succ_left, varRangeProd_zero, mul_one]
      exact hprod ▸ List.mem_cons_self
    · rw [ratProofSize_cons, ratPolySize_X]; simp; omega
  · have hc_pos : 0 < c.natAbs := Int.natAbs_pos.mpr hc
    let k1 : ℕ := c.natAbs
    let k2 : ℕ := (c.natAbs + c).toNat
    have hk2_nonneg : (0 : ℤ) ≤ (c.natAbs : ℤ) + c := by
      have := neg_abs_le c
      have habs : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
      omega
    have hk2_cast : (k2 : ℤ) = (c.natAbs : ℤ) + c := Int.toNat_of_nonneg hk2_nonneg
    have hk2_le : k2 ≤ 2 * c.natAbs := by
      have := le_abs_self c
      have habs : |c| = (c.natAbs : ℤ) := Int.abs_eq_natAbs c
      omega
    have hk12_ne : k1 ≠ k2 := by intro heq; omega
    let xj : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inl j)
    let y1 : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (v k1)
    let y2 : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (v k2)
    have hpoly1 : rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (stepShiftEq c j k1).toPoly =
        C (c : ℚ) * xj := by
      simp only [stepShiftEq, LinearEq.toPoly_eq, k1, xj, map_mul, rename_C,
        rename_X, apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, neg_add_cancel, sub_zero]
    have hpoly2 : rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (stepShiftEq c j k2).toPoly =
        C (c : ℚ) * xj - C (c : ℚ) := by
      have hk2_q : (k2 : ℚ) = (c.natAbs : ℚ) + (c : ℚ) := by
        rw [← Int.cast_natCast k2, hk2_cast, Int.cast_add, Int.cast_natCast]
      simp only [stepShiftEq, LinearEq.toPoly_eq, map_sub, map_mul, rename_C, rename_X,
        apply_ite C, map_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        hk2_q, xj]
      rw [show -(c.natAbs : ℚ) + ((c.natAbs : ℚ) + (c : ℚ)) = (c : ℚ) by ring]
    have hax1 : y1 - C (c : ℚ) * xj ∈ Γ := by
      simpa [v, y1, hpoly1] using hax k1 (by omega)
    have hax2 : y2 - (C (c : ℚ) * xj - C (c : ℚ)) ∈ Γ := by
      simpa [v, y2, hpoly2] using hax k2 hk2_le
    have hbool' : xj ^ 2 - xj ∈ Γ := by
      simpa [xj, Cslib.Logic.PL.Algebraic.boolAxiom] using hbool
    -- Derive `y1 * y2` in 7 PC steps:
    let d1 := (xj ^ 2 - xj) :: ls
    have hd1 : IsPCDerivation false Γ d1 := h.mem hbool'
    let d2 := (y2 - (C (c : ℚ) * xj - C (c : ℚ))) :: d1
    have hd2 : IsPCDerivation false Γ d2 := hd1.mem hax2
    let d3 := (xj * (y2 - (C (c : ℚ) * xj - C (c : ℚ)))) :: d2
    have hd3 : IsPCDerivation false Γ d3 := hd2.mulVar (Sum.inl j) List.mem_cons_self
    let q1 : MvPolynomial (Fin n ⊕ Fin m) ℚ := C (c : ℚ) * (xj * y2)
    have hq1_eq : C (c : ℚ) * (xj * (y2 - (C (c : ℚ) * xj - C (c : ℚ)))) +
        C ((c : ℚ) ^ 2) * (xj ^ 2 - xj) = q1 := by
      simp only [q1, map_pow]; ring
    let d4 := q1 :: d3
    have hd4 : IsPCDerivation false Γ d4 := by
      dsimp only [d4]
      rw [← hq1_eq]
      exact hd3.linear (c : ℚ) ((c : ℚ) ^ 2) List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    let d5 := (y1 - C (c : ℚ) * xj) :: d4
    have hd5 : IsPCDerivation false Γ d5 := hd4.mem hax1
    let d6 := (y2 * (y1 - C (c : ℚ) * xj)) :: d5
    have hd6 : IsPCDerivation false Γ d6 := hd5.mulVar (v k2) List.mem_cons_self
    have hq2_eq : C (1 : ℚ) * (y2 * (y1 - C (c : ℚ) * xj)) + C (1 : ℚ) * q1 = y1 * y2 := by
      simp only [q1, map_one, one_mul]; ring
    let d7 := (y1 * y2) :: d6
    have hd7 : IsPCDerivation false Γ d7 := by
      dsimp only [d7]
      rw [← hq2_eq]
      exact hd6.linear 1 1 List.mem_cons_self
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    -- Multiply `y1 * y2` by the remaining `2 * |c| - 1` variables in `0 .. 2 * |c|`.
    let a := min k1 k2
    let b := max k1 k2
    have hab : a < b := by omega
    have hbm : b < 2 * c.natAbs + 1 := by omega
    have hy_eq : X (v a) * X (v b) = y1 * y2 := by
      simp only [a, b, y1, y2]
      rcases le_total k1 k2 with hle | hle
      · rw [min_eq_left hle, max_eq_right hle]
      · rw [min_eq_right hle, max_eq_left hle, mul_comm]
    let vs : List (Fin n ⊕ Fin m) :=
      (List.range' 0 a).map v ++ (List.range' (a + 1) (b - a - 1)).map v ++
        (List.range' (b + 1) (2 * c.natAbs + 1 - b - 1)).map v
    have hvs_len : vs.length ≤ 2 * c.natAbs := by
      simp only [vs, List.length_append, List.length_map, List.length_range']; omega
    obtain ⟨d8, hd8, hsub8, hmem8, hsz8⟩ := exists_pc_mul_varList hd7 List.mem_cons_self vs
    have hprod_eq : (vs.map X).prod * (y1 * y2) = varRangeProd v 0 (2 * c.natAbs + 1) := by
      rw [varRangeProd_split_two v hab hbm, hy_eq]
      simp only [vs, List.map_append, List.prod_append, varRangeProd_eq_varProd, varProd_eq]
      ring
    refine ⟨d8, hd8, fun q hq => hsub8 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))))))), hprod_eq ▸ hmem8, ?_⟩
    -- Size accounting
    have hrat_c : ratSize (c : ℚ) ≤ c.natAbs + 2 := by
      rw [ratSize_intCast]
      have h' := intBinSize_le_intUnarySize c
      rw [intUnarySize_eq_one_add_natAbs] at h'
      omega
    have hsz_b : ratPolySize (xj ^ 2 - xj) ≤ 42 := by
      have hsq : ratPolySize (xj ^ 2) = 3 := by rw [sq]; simp [xj, ratPolySize_mul_X]
      have h' := ratPolySize_sub_le (xj ^ 2) xj
      simp only [hsq, xj, ratPolySize_X] at h'; omega
    have hsz_cx : ratPolySize (C (c : ℚ) * xj) ≤ c.natAbs + 2 := by
      rw [mul_comm, show xj * C (c : ℚ) = X (Sum.inl j) * C (c : ℚ) from rfl, ratPolySize_mul_X]
      exact (ratPolySize_C_le (V := Fin n ⊕ Fin m) (c : ℚ)).trans hrat_c
    have hsz_c : ratPolySize (C (c : ℚ) : MvPolynomial (Fin n ⊕ Fin m) ℚ) ≤ c.natAbs + 2 :=
      (ratPolySize_C_le (V := Fin n ⊕ Fin m) (c : ℚ)).trans hrat_c
    have hsz_ax1 : ratPolySize (y1 - C (c : ℚ) * xj) ≤ 7 * (c.natAbs + 5) := by
      have h' := ratPolySize_sub_le y1 (C (c : ℚ) * xj)
      simp only [y1, ratPolySize_X] at h' ⊢; omega
    have hsz_ax2 : ratPolySize (y2 - (C (c : ℚ) * xj - C (c : ℚ))) ≤ 49 * (2 * c.natAbs + 7) := by
      have h1' := ratPolySize_sub_le y2 (C (c : ℚ) * xj - C (c : ℚ))
      have h2' := ratPolySize_sub_le (C (c : ℚ) * xj) (C (c : ℚ))
      simp only [y2, ratPolySize_X] at h1' ⊢; omega
    have hsz_d3 : ratPolySize (xj * (y2 - (C (c : ℚ) * xj - C (c : ℚ)))) ≤
        49 * (2 * c.natAbs + 7) := by
      simpa [xj, ratPolySize_mul_X] using hsz_ax2
    have hsz_q1 : ratPolySize q1 ≤ c.natAbs + 2 := by
      have heq : q1 = X (Sum.inl j) * (X (v k2) * C (c : ℚ)) := by simp [q1, xj, y2]; ring
      rw [heq, ratPolySize_mul_X, ratPolySize_mul_X]
      exact hsz_c
    have hsz_d6 : ratPolySize (y2 * (y1 - C (c : ℚ) * xj)) ≤ 7 * (c.natAbs + 5) := by
      simpa [y2, ratPolySize_mul_X] using hsz_ax1
    have hsz_y12 : ratPolySize (y1 * y2) = 3 := by simp [y1, y2, ratPolySize_mul_X]
    simp only [d7, d6, d5, d4, d3, d2, d1, ratProofSize_cons, hsz_y12] at hsz8
    nlinarith

/-- Derive the full range product `∏_{k = 0}^{2 M_n} z_{n, k} = 0` for `L : LinearEq n ℤ` in
square-root-free `ΣΠΣ-PC_ℚ` of polynomial size `O((L.intUnarySize + 1)^4)`. -/
private theorem derive_full_range_prod {n m : ℕ}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation false Γ ls) (L : LinearEq n ℤ)
    (idx : LinearEq n ℚ → Fin m)
    (hbool : ∀ j : Fin n,
      rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (Cslib.Logic.PL.Algebraic.boolAxiom j) ∈ Γ)
    (hax_pre : ∀ i ≤ n, ∀ k ≤ 2 * prefixM L i,
      X (Sum.inr (idx (prefixShiftEq L i k))) -
        rename Sum.inl (prefixShiftEq L i k).toPoly ∈ Γ)
    (hax_step : ∀ j : Fin n, ∀ k ≤ 2 * (L.coeffs j).natAbs,
      X (Sum.inr (idx (stepShiftEq (L.coeffs j) j k))) -
        rename Sum.inl (stepShiftEq (L.coeffs j) j k).toPoly ∈ Γ) :
    ∃ ls', IsPCDerivation false Γ ls' ∧ ls ⊆ ls' ∧
      varRangeProd (fun k => Sum.inr (idx (prefixShiftEq L n k))) 0 (2 * prefixM L n + 1) ∈ ls' ∧
      ratProofSize ls' ≤ ratProofSize ls + 20000000 * (L.intUnarySize + 1) ^ 4 := by
  let U := L.intUnarySize
  suffices hind : ∀ i ≤ n,
      ∃ ls', IsPCDerivation false Γ ls' ∧ ls ⊆ ls' ∧
        varRangeProd (fun k => Sum.inr (idx (prefixShiftEq L i k))) 0 (2 * prefixM L i + 1) ∈ ls' ∧
        ratProofSize ls' ≤
          ratProofSize ls + (i + 1) * (15000000 * (U + 1) ^ 3) by
    obtain ⟨ls', h', hsub', hmem', hsz'⟩ := hind n le_rfl
    refine ⟨ls', h', hsub', hmem', ?_⟩
    have hnU : n + 1 ≤ U := L.n_add_one_le_intUnarySize
    have hmul : (n + 1) * (15000000 * (U + 1) ^ 3) ≤ (U + 1) * (15000000 * (U + 1) ^ 3) :=
      Nat.mul_le_mul_right _ (by omega)
    have hpow : (U + 1) * (15000000 * (U + 1) ^ 3) = 15000000 * (U + 1) ^ 4 := by ring
    change ratProofSize ls' ≤ ratProofSize ls + 20000000 * (U + 1) ^ 4
    omega
  intro i
  induction i with
  | zero =>
    intro _
    obtain ⟨ls', h', hsub', hmem', hsz'⟩ :=
      derive_prefix_zero_range h L idx (hax_pre 0 (Nat.zero_le n))
    refine ⟨ls', h', hsub', hmem', ?_⟩
    have hM0 : prefixM L 0 ≤ U := by have := prefixM_le_intUnarySize L 0; omega
    have hU3 : U + 1 ≤ (U + 1) ^ 3 := Nat.le_self_pow (by decide) (U + 1)
    omega
  | succ i ih =>
    intro hi
    have hilt : i < n := by omega
    obtain ⟨ls₁, h₁, hsub₁, hprev, hsz₁⟩ := ih (by omega)
    let j : Fin n := ⟨i, hilt⟩
    let c : ℤ := L.coeffs j
    obtain ⟨ls₂, h₂, hsub₂, hstep, hsz₂⟩ :=
      derive_step_range h₁ c j idx (hbool j) (hax_step j)
    let a := 2 * prefixM L i
    let b := 2 * c.natAbs
    have hab : a + b = 2 * prefixM L (i + 1) := by
      have := prefixM_succ L hilt; dsimp only [a, b, c, j]; omega
    have hax_u : ∀ r ≤ a,
        X (Sum.inr (idx (prefixShiftEq L i r))) -
          (rename Sum.inl (prefixAffineForm L i).toPoly - C (r : ℚ)) ∈ Γ := by
      intro r hr
      have h1 := hax_pre i (by omega) r hr
      simpa [prefixShiftEq_toPoly, map_sub, rename_C] using h1
    have hax_v : ∀ s ≤ b,
        X (Sum.inr (idx (stepShiftEq c j s))) -
          (rename Sum.inl (stepAffineForm c j).toPoly - C (s : ℚ)) ∈ Γ := by
      intro s hs
      have h1 := hax_step j s hs
      simpa [stepShiftEq_toPoly, map_sub, rename_C] using h1
    have hax_z : ∀ k ≤ a + b,
        X (Sum.inr (idx (prefixShiftEq L (i + 1) k))) -
          (rename Sum.inl ((prefixAffineForm L i).toPoly + (stepAffineForm c j).toPoly) -
            C (k : ℚ)) ∈ Γ := by
      intro k hk
      have h1 := hax_pre (i + 1) hi k (hab ▸ hk)
      simpa [prefixShiftEq_toPoly, prefixAffineForm_succ_toPoly L hilt, map_sub, rename_C] using h1
    obtain ⟨ls₃, h₃, hsub₃, hmem₃, hsz₃⟩ :=
      lemma_4_11_affine_sum_range h₂ (prefixAffineForm L i) (stepAffineForm c j)
        (fun r => idx (prefixShiftEq L i r)) (fun s => idx (stepShiftEq c j s))
        (fun k => idx (prefixShiftEq L (i + 1) k)) a b (hsub₂ hprev) hstep hax_u hax_v hax_z
    refine ⟨ls₃, h₃, List.Subset.trans hsub₁ (List.Subset.trans hsub₂ hsub₃), hab ▸ hmem₃, ?_⟩
    have hMi : prefixM L i ≤ U := by have := prefixM_le_intUnarySize L i; omega
    have hcU : c.natAbs ≤ U := by
      have h1 := prefixM_le_intUnarySize L (i + 1)
      have h2 := prefixM_succ L hilt
      omega
    have hf_sz : ratPolySize (prefixAffineForm L i).toPoly ≤ 6 * U :=
      ratPolySize_prefixAffineForm_le L i
    have hg_sz : ratPolySize (stepAffineForm c j).toPoly ≤ 20 * (c.natAbs + 2) :=
      ratPolySize_stepAffineForm_le c j
    have ha_le : a + 2 ≤ 2 * (U + 1) := by omega
    have hb_le : b + 2 ≤ 2 * (U + 1) := by omega
    have hlin_le : ratPolySize (prefixAffineForm L i).toPoly +
        ratPolySize (stepAffineForm c j).toPoly + a + b + 1 ≤ 30 * (U + 1) + 40 := by omega
    have hstep_cost :
        500 * (c.natAbs + 1) ^ 2 +
          (a + 2) * (b + 2) *
            (50000 * (ratPolySize (prefixAffineForm L i).toPoly +
              ratPolySize (stepAffineForm c j).toPoly + a + b + 1)) ≤
          15000000 * (U + 1) ^ 3 := by
      have hprod_ab : (a + 2) * (b + 2) ≤ 4 * (U + 1) ^ 2 := by
        calc (a + 2) * (b + 2) ≤ (2 * (U + 1)) * (2 * (U + 1)) := Nat.mul_le_mul ha_le hb_le
          _ = 4 * (U + 1) ^ 2 := by ring
      have hbig : (a + 2) * (b + 2) *
          (50000 * (ratPolySize (prefixAffineForm L i).toPoly +
            ratPolySize (stepAffineForm c j).toPoly + a + b + 1)) ≤
          4 * (U + 1) ^ 2 * (50000 * (70 * (U + 1))) := by
        refine Nat.mul_le_mul hprod_ab (Nat.mul_le_mul_left 50000 (by omega))
      have hbig_eq : 4 * (U + 1) ^ 2 * (50000 * (70 * (U + 1))) = 14000000 * (U + 1) ^ 3 := by ring
      have hsq_c : (c.natAbs + 1) ^ 2 ≤ (U + 1) ^ 3 := by
        have h1 : (c.natAbs + 1) ^ 2 ≤ (U + 1) ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h2 : (U + 1) ^ 2 ≤ (U + 1) ^ 3 := by
          calc (U + 1) ^ 2 = (U + 1) ^ 2 * 1 := (mul_one _).symm
            _ ≤ (U + 1) ^ 2 * (U + 1) := Nat.mul_le_mul_left _ (by omega)
            _ = (U + 1) ^ 3 := by ring
        omega
      omega
    have hmul_step : (i + 1 + 1) * (15000000 * (U + 1) ^ 3) =
        (i + 1) * (15000000 * (U + 1) ^ 3) + 15000000 * (U + 1) ^ 3 := by ring
    omega

/-! ### 3-monomial iterative elimination for Unary `Res-Lin_ℤ` idempotency -/

private theorem map_X_map_inr_prod {n m : ℕ} (idx : LinearEq n ℚ → Fin m) (A : LinearDisj n ℚ) :
    ((A.map fun E' => Sum.inr (idx E')).map X).prod = clauseProd idx A := by
  induction A with
  | nil => simp
  | cons E' A' ih => simp only [List.map_cons, List.prod_cons, clauseProd_cons, ih]

/-- Eliminate a single factor `X (z k)` (`k ≠ M`) from `P * y * (X (z k) * varProd rest) = 0`
using `P * y * y = 0` and the affine relation `X (z k) - y - C ((M : ℚ) - (k : ℚ)) = 0`. -/
private theorem elim_single_range_factor {n m : ℕ}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation false Γ ls) (L : LinearEq n ℤ) (A : LinearDisj n ℚ)
    (idx : LinearEq n ℚ → Fin m) {k : ℕ} (hk_ne : k ≠ prefixM L n) (hk_le : k ≤ 2 * prefixM L n)
    (rest : List (Fin n ⊕ Fin m))
    (hcur : clauseProd idx A * X (Sum.inr (idx L.toRat)) *
      (X (Sum.inr (idx (prefixShiftEq L n k))) * varProd rest) ∈ ls)
    (hsq : clauseProd idx (L.toRat :: L.toRat :: A) ∈ ls)
    (hax_L : X (Sum.inr (idx L.toRat)) - rename Sum.inl L.toRat.toPoly ∈ Γ)
    (hax_z : X (Sum.inr (idx (prefixShiftEq L n k))) -
      rename Sum.inl (prefixShiftEq L n k).toPoly ∈ Γ) :
    ∃ ls', IsPCDerivation false Γ ls' ∧ ls ⊆ ls' ∧
      clauseProd idx A * X (Sum.inr (idx L.toRat)) * varProd rest ∈ ls' ∧
      ratProofSize ls' ≤
        ratProofSize ls + 5000 * (A.length + rest.length + 2) * (L.intUnarySize + 2) := by
  let M := prefixM L n
  let y : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inr (idx L.toRat))
  let zk : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inr (idx (prefixShiftEq L n k)))
  let c : ℚ := (M : ℚ) - (k : ℚ)
  have hc_ne : c ≠ 0 := by
    simp only [c, sub_ne_zero]
    exact_mod_cast hk_ne.symm
  let axL := y - rename Sum.inl L.toRat.toPoly
  let axZ := zk - rename Sum.inl (prefixShiftEq L n k).toPoly
  let d1 := axZ :: ls
  have hd1 : IsPCDerivation false Γ d1 := h.mem hax_z
  let d2 := axL :: d1
  have hd2 : IsPCDerivation false Γ d2 := hd1.mem hax_L
  let E : MvPolynomial (Fin n ⊕ Fin m) ℚ := zk - y - C c
  have hE_eq : C (1 : ℚ) * axZ + C (-1 : ℚ) * axL = E := by
    have hpoly : rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (prefixShiftEq L n k).toPoly =
        rename Sum.inl L.toRat.toPoly + C c := by
      rw [prefixShiftEq_toPoly, prefixAffineForm_n_toPoly]
      simp only [map_sub, map_add, rename_C, c, M]
      ring
    simp only [axZ, axL, E, hpoly, map_one, one_mul, map_neg, neg_mul]
    ring
  let d3 := E :: d2
  have hd3 : IsPCDerivation false Γ d3 := by
    dsimp only [d3]
    rw [← hE_eq]
    exact hd2.linear 1 (-1) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  -- Multiply `E` by `y`, `A`, and `rest`.
  let vs_E : List (Fin n ⊕ Fin m) :=
    Sum.inr (idx L.toRat) :: A.map (fun E' => Sum.inr (idx E')) ++ rest
  obtain ⟨d4, hd4, hsub4, hME, hsz4⟩ := exists_pc_mul_varList hd3 List.mem_cons_self vs_E
  have hvsE_prod : (vs_E.map X).prod = clauseProd idx A * y * varProd rest := by
    simp only [vs_E, List.cons_append, List.map_cons, List.prod_cons, List.map_append,
      List.prod_append, map_X_map_inr_prod, varProd_eq, y]
    ring
  -- Multiply `clauseProd idx (L.toRat :: L.toRat :: A)` by `rest`.
  have hmem_d3 : ∀ q ∈ ls, q ∈ d3 := fun q hq =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hq))
  obtain ⟨d5, hd5, hsub5, hMsq, hsz5⟩ :=
    exists_pc_mul_varList hd4 (hsub4 (hmem_d3 _ hsq)) rest
  -- Combine `hcur - hME = y^2 * P_A * R + c * (y * P_A * R)`.
  let target : MvPolynomial (Fin n ⊕ Fin m) ℚ := clauseProd idx A * y * varProd rest
  let step1 : MvPolynomial (Fin n ⊕ Fin m) ℚ := target * y + C c * target
  have hstep1_eq :
      C (1 : ℚ) * (clauseProd idx A * y * (zk * varProd rest)) +
        C (-1 : ℚ) * ((vs_E.map X).prod * E) = step1 := by
    rw [hvsE_prod]
    simp only [E, step1, target, map_one, one_mul, map_neg, neg_mul]
    ring
  let d6 := step1 :: d5
  have hd6 : IsPCDerivation false Γ d6 := by
    dsimp only [d6]
    rw [← hstep1_eq]
    exact hd5.linear 1 (-1) (hsub5 (hsub4 (hmem_d3 _ hcur))) (hsub5 hME)
  -- Cancel `y^2 * P_A * R` using `hMsq`:
  have hMsq_eq : (rest.map X).prod * clauseProd idx (L.toRat :: L.toRat :: A) = target * y := by
    simp only [target, varProd_eq, clauseProd_cons, y]
    ring
  have hstep2_eq :
      C (1 : ℚ) * step1 +
        C (-1 : ℚ) * ((rest.map X).prod * clauseProd idx (L.toRat :: L.toRat :: A)) =
        C c * target := by
    rw [hMsq_eq]
    simp only [step1, map_one, one_mul, map_neg, neg_mul]
    ring
  let d7 := (C c * target) :: d6
  have hd7 : IsPCDerivation false Γ d7 := by
    dsimp only [d7]
    rw [← hstep2_eq]
    exact hd6.linear 1 (-1) List.mem_cons_self (List.mem_cons_of_mem _ hMsq)
  -- Scale by `c⁻¹`:
  have hstep3_eq : C c⁻¹ * (C c * target) + C (0 : ℚ) * (C c * target) = target := by
    rw [map_zero, zero_mul, add_zero, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hc_ne, map_one,
      one_mul]
  let d8 := target :: d7
  have hd8 : IsPCDerivation false Γ d8 := by
    dsimp only [d8]
    rw [← hstep3_eq]
    exact hd7.linear c⁻¹ 0 List.mem_cons_self List.mem_cons_self
  refine ⟨d8, hd8, fun q hq =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (hsub5 (hsub4 (hmem_d3 q hq))))), List.mem_cons_self, ?_⟩
  -- Size accounting
  have hM_le : M ≤ L.intUnarySize := by have := prefixM_le_intUnarySize L n; omega
  have hrat_c : ratSize c ≤ 2 * L.intUnarySize + 2 := by
    have hc_int : c = (((M : ℤ) - (k : ℤ) : ℤ) : ℚ) := by simp [c]
    rw [hc_int, ratSize_intCast]
    have h1 := intBinSize_le_intUnarySize ((M : ℤ) - (k : ℤ))
    have h2 : ((M : ℤ) - (k : ℤ)).natAbs ≤ 2 * M := by omega
    rw [intUnarySize_eq_one_add_natAbs] at h1
    omega
  have hsz_axL : ratPolySize axL ≤ 7 * (2 * L.intUnarySize + 3) := by
    dsimp only [axL, y]
    have h1 := ratPolySize_sub_le (X (Sum.inr (idx L.toRat))) (rename Sum.inl L.toRat.toPoly)
    simp only [ratPolySize_X, ratPolySize_rename Sum.inl_injective] at h1
    have h2 := ratPolySize_linearEq_toPoly_le L.toRat
    have h3 := L.ratSize_toRat
    have h4 := L.intBinSize_le_intUnarySize
    have h5 := L.n_add_one_le_intUnarySize
    omega
  have hsz_axZ : ratPolySize axZ ≤ 49 * (8 * L.intUnarySize + 6) := by
    dsimp only [axZ, zk]
    rw [prefixShiftEq_toPoly]
    have h1 := ratPolySize_sub_le (X (Sum.inr (idx (prefixShiftEq L n k))))
      (rename Sum.inl ((prefixAffineForm L n).toPoly - C (k : ℚ)))
    simp only [ratPolySize_X, ratPolySize_rename Sum.inl_injective] at h1
    have h2 := ratPolySize_sub_le (prefixAffineForm L n).toPoly (C (k : ℚ))
    have h3 := ratPolySize_prefixAffineForm_le L n
    have h4 : ratPolySize (C (k : ℚ) : MvPolynomial (Fin n) ℚ) ≤ 2 * L.intUnarySize + 2 := by
      have hk1 := ratPolySize_C_le (V := Fin n) (k : ℚ)
      have hk2 : ratSize (k : ℚ) ≤ k + 2 := by
        have : (k : ℚ) = ((k : ℤ) : ℚ) := by simp
        rw [this, ratSize_intCast]
        have := intBinSize_le_intUnarySize (k : ℤ)
        rw [intUnarySize_eq_one_add_natAbs, Int.natAbs_natCast] at this
        omega
      omega
    omega
  have hsz_E : ratPolySize E ≤ 7 * (42 + 2 * L.intUnarySize + 2) := by
    have h1 := ratPolySize_sub_le (zk - y) (C c)
    have h2 := ratPolySize_sub_le zk y
    have h3 := ratPolySize_C_le (V := Fin n ⊕ Fin m) c
    dsimp only [E]
    simp only [zk, y, ratPolySize_X] at h1 h2 ⊢
    omega
  have hsz_target : ratPolySize target = 3 := by
    have h1 : target = varProd vs_E := by rw [varProd_eq, hvsE_prod]
    rw [h1]
    exact ratPolySize_varProd vs_E
  have hsz_target_y : ratPolySize (target * y) = 3 := by
    rw [mul_comm, show y * target = X (Sum.inr (idx L.toRat)) * target from rfl,
      ratPolySize_mul_X, hsz_target]
  have hsz_ctarget : ratPolySize (C c * target) ≤ 6 * (2 * L.intUnarySize + 2) + 15 := by
    have h1 := ratPolySize_C_mul_le c target
    rw [hsz_target] at h1
    omega
  have hsz_step1 : ratPolySize step1 ≤ 7 * (3 + (6 * (2 * L.intUnarySize + 2) + 15)) := by
    dsimp only [step1]
    have h1 := ratPolySize_add_le (target * y) (C c * target)
    rw [hsz_target_y] at h1
    omega
  have hvsE_len : vs_E.length = A.length + rest.length + 1 := by
    simp only [vs_E, List.length_append, List.length_cons, List.length_map]; omega
  simp only [d8, d7, d6, ratProofSize_cons, hsz_target]
  simp only [d3, d2, d1, ratProofSize_cons, hvsE_len] at hsz4
  rw [ratPolySize_clauseProd] at hsz5
  have hmul4 : (A.length + rest.length + 1) * ratPolySize E ≤
      (A.length + rest.length + 1) * (14 * L.intUnarySize + 308) :=
    Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- Simulate Unary `Res-Lin_ℤ` idempotency (`L :: L :: A ⊢ L :: A`) in square-root-free `ΣΠΣ-PC_ℚ`
with polynomial size `O((A.length + U + 1) * (U + 1)^3)`. -/
private theorem sim_unaryResLin_idempotency {n m : ℕ}
    {Γ ls : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)}
    (h : IsPCDerivation false Γ ls) (L : LinearEq n ℤ) (A : LinearDisj n ℚ)
    (idx : LinearEq n ℚ → Fin m)
    (hLLA : clauseProd idx (L.toRat :: L.toRat :: A) ∈ ls)
    (hbool : ∀ j : Fin n,
      rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (Cslib.Logic.PL.Algebraic.boolAxiom j) ∈ Γ)
    (hax_L : X (Sum.inr (idx L.toRat)) - rename Sum.inl L.toRat.toPoly ∈ Γ)
    (hax_pre : ∀ i ≤ n, ∀ k ≤ 2 * prefixM L i,
      X (Sum.inr (idx (prefixShiftEq L i k))) -
        rename Sum.inl (prefixShiftEq L i k).toPoly ∈ Γ)
    (hax_step : ∀ j : Fin n, ∀ k ≤ 2 * (L.coeffs j).natAbs,
      X (Sum.inr (idx (stepShiftEq (L.coeffs j) j k))) -
        rename Sum.inl (stepShiftEq (L.coeffs j) j k).toPoly ∈ Γ) :
    ∃ ls', IsPCDerivation false Γ ls' ∧ ls ⊆ ls' ∧
      clauseProd idx (L.toRat :: A) ∈ ls' ∧
      ratProofSize ls' ≤
        ratProofSize ls +
          30000000 * (A.length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 3 := by
  let M := prefixM L n
  let y : MvPolynomial (Fin n ⊕ Fin m) ℚ := X (Sum.inr (idx L.toRat))
  let zv : ℕ → Fin n ⊕ Fin m := fun k => Sum.inr (idx (prefixShiftEq L n k))
  -- 1. Derive `∏_{k = 0}^{2 M} z_{n, k} = 0`.
  obtain ⟨d1, hd1, hsub1, hrange, hsz1⟩ :=
    derive_full_range_prod h L idx hbool hax_pre hax_step
  -- 2. Stage 1: replace `z_{n, M}` by `y` and multiply by `clauseProd idx A`.
  let ks0 : List ℕ := List.range' 0 M ++ List.range' (M + 1) M
  let vs0 : List (Fin n ⊕ Fin m) := ks0.map zv
  have hks0_len : ks0.length = 2 * M := by
    simp only [ks0, List.length_append, List.length_range']; omega
  have hks0_prop : ∀ k ∈ ks0, k ≠ M ∧ k ≤ 2 * M := by
    intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · rw [List.mem_range'] at hk; omega
    · rw [List.mem_range'] at hk; omega
  have hrange_split : varRangeProd zv 0 (2 * M + 1) = X (zv M) * varProd vs0 := by
    rw [varRangeProd_split_one zv (show M < 2 * M + 1 by omega)]
    have hsub : 2 * M + 1 - 1 - M = M := by omega
    rw [hsub]
    simp only [vs0, ks0, List.map_append, varProd_append, varRangeProd_eq_varProd]
  obtain ⟨d2, hd2, hsub2, hPrange, hsz2⟩ := exists_pc_mul_clauseProd hd1 hrange idx A
  let axZM := X (zv M) - rename Sum.inl (prefixShiftEq L n M).toPoly
  let axL := y - rename Sum.inl L.toRat.toPoly
  let d3 := axZM :: d2
  have hd3 : IsPCDerivation false Γ d3 := hd2.mem (hax_pre n le_rfl M (by omega))
  let d4 := axL :: d3
  have hd4 : IsPCDerivation false Γ d4 := hd3.mem hax_L
  have hZM_sub : C (1 : ℚ) * axZM + C (-1 : ℚ) * axL = X (zv M) - y := by
    have hpoly : rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (prefixShiftEq L n M).toPoly =
        rename Sum.inl L.toRat.toPoly := by
      rw [prefixShiftEq_toPoly, prefixAffineForm_n_toPoly]
      simp [M]
    simp only [axZM, axL, hpoly, map_one, one_mul, map_neg, neg_mul]
    ring
  let d5 := (X (zv M) - y) :: d4
  have hd5 : IsPCDerivation false Γ d5 := by
    dsimp only [d5]
    rw [← hZM_sub]
    exact hd4.linear 1 (-1) (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self
  let vs_stage1 : List (Fin n ⊕ Fin m) := A.map (fun E' => Sum.inr (idx E')) ++ vs0
  obtain ⟨d6, hd6, hsub6, hMdiff, hsz6⟩ := exists_pc_mul_varList hd5 List.mem_cons_self vs_stage1
  have hvs1_prod : (vs_stage1.map X).prod = clauseProd idx A * varProd vs0 := by
    simp only [vs_stage1, List.map_append, List.prod_append, map_X_map_inr_prod, varProd_eq]
  have hstage1_eq :
      C (1 : ℚ) * (clauseProd idx A * varRangeProd zv 0 (2 * M + 1)) +
        C (-1 : ℚ) * ((vs_stage1.map X).prod * (X (zv M) - y)) =
        clauseProd idx A * y * varProd vs0 := by
    rw [hrange_split, hvs1_prod]
    simp only [map_one, one_mul, map_neg, neg_mul]
    ring
  let d7 := (clauseProd idx A * y * varProd vs0) :: d6
  have hd7 : IsPCDerivation false Γ d7 := by
    dsimp only [d7]
    rw [← hstage1_eq]
    exact hd6.linear 1 (-1)
      (hsub6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hPrange))))
      hMdiff
  have hsub_d7 : ls ⊆ d7 := fun q hq =>
    List.mem_cons_of_mem _ (hsub6 (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ (hsub2 (hsub1 hq))))))
  -- 3. Stage 2: eliminate each `k ∈ ks0` one by one via list induction.
  have helim : ∀ (ks : List ℕ) (ls_cur : List (MvPolynomial (Fin n ⊕ Fin m) ℚ)),
      IsPCDerivation false Γ ls_cur →
      (∀ k ∈ ks, k ≠ M ∧ k ≤ 2 * M) →
      clauseProd idx A * y * varProd (ks.map zv) ∈ ls_cur →
      clauseProd idx (L.toRat :: L.toRat :: A) ∈ ls_cur →
      ∃ ls_end, IsPCDerivation false Γ ls_end ∧ ls_cur ⊆ ls_end ∧
        clauseProd idx A * y ∈ ls_end ∧
        ratProofSize ls_end ≤
          ratProofSize ls_cur +
            ks.length * (5000 * (A.length + ks.length + 2) * (L.intUnarySize + 2)) := by
    intro ks
    induction ks with
    | nil =>
      intro ls_cur hcur _ hmem _
      exact ⟨ls_cur, hcur, List.Subset.refl _, by simpa using hmem, by simp⟩
    | cons k ks' ih =>
      intro ls_cur hcur hprops hmem hsq_cur
      have hk := hprops k List.mem_cons_self
      have hmem' : clauseProd idx A * y * (X (zv k) * varProd (ks'.map zv)) ∈ ls_cur := by
        simpa [varProd_cons] using hmem
      obtain ⟨ls_next, hnext, hsub_next, hmem_next, hsz_next⟩ :=
        elim_single_range_factor hcur L A idx hk.1 hk.2 (ks'.map zv) hmem' hsq_cur
          hax_L (hax_pre n le_rfl k hk.2)
      obtain ⟨ls_end, hend, hsub_end, hmem_end, hsz_end⟩ :=
        ih ls_next hnext (fun r hr => hprops r (List.mem_cons_of_mem _ hr))
          hmem_next (hsub_next hsq_cur)
      refine ⟨ls_end, hend, List.Subset.trans hsub_next hsub_end, hmem_end, ?_⟩
      simp only [List.length_map, List.length_cons] at hsz_next hsz_end ⊢
      have hle1 : 5000 * (A.length + ks'.length + 2) * (L.intUnarySize + 2) ≤
          5000 * (A.length + (ks'.length + 1) + 2) * (L.intUnarySize + 2) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 5000 (by omega))
      have hle2 : ks'.length * (5000 * (A.length + ks'.length + 2) * (L.intUnarySize + 2)) ≤
          ks'.length * (5000 * (A.length + (ks'.length + 1) + 2) * (L.intUnarySize + 2)) :=
        Nat.mul_le_mul_left _ hle1
      have hadd :
          (ks'.length + 1) * (5000 * (A.length + (ks'.length + 1) + 2) * (L.intUnarySize + 2)) =
            5000 * (A.length + (ks'.length + 1) + 2) * (L.intUnarySize + 2) +
              ks'.length * (5000 * (A.length + (ks'.length + 1) + 2) * (L.intUnarySize + 2)) := by
        ring
      omega
  obtain ⟨d8, hd8, hsub8, hfinal, hsz8⟩ :=
    helim ks0 d7 hd7 hks0_prop List.mem_cons_self (hsub_d7 hLLA)
  have hfinal_eq : clauseProd idx A * y = clauseProd idx (L.toRat :: A) := by
    rw [clauseProd_cons, mul_comm]
  refine ⟨d8, hd8, List.Subset.trans hsub_d7 hsub8, hfinal_eq ▸ hfinal, ?_⟩
  -- Combine size bounds
  have hM_le : M ≤ L.intUnarySize := by have := prefixM_le_intUnarySize L n; omega
  have hsz_axL : ratPolySize axL ≤ 7 * (2 * L.intUnarySize + 3) := by
    dsimp only [axL, y]
    have h1 := ratPolySize_sub_le (X (Sum.inr (idx L.toRat))) (rename Sum.inl L.toRat.toPoly)
    simp only [ratPolySize_X, ratPolySize_rename Sum.inl_injective] at h1
    have h2 := ratPolySize_linearEq_toPoly_le L.toRat
    have h3 := L.ratSize_toRat
    have h4 := L.intBinSize_le_intUnarySize
    have h5 := L.n_add_one_le_intUnarySize
    omega
  have hsz_axZM : ratPolySize axZM ≤ 7 * (2 * L.intUnarySize + 3) := by
    dsimp only [axZM]
    have hpoly : rename (Sum.inl : Fin n → Fin n ⊕ Fin m) (prefixShiftEq L n M).toPoly =
        rename Sum.inl L.toRat.toPoly := by
      rw [prefixShiftEq_toPoly, prefixAffineForm_n_toPoly]; simp [M]
    rw [hpoly]
    have h1 := ratPolySize_sub_le (X (zv M)) (rename Sum.inl L.toRat.toPoly)
    rw [ratPolySize_X, ratPolySize_rename Sum.inl_injective] at h1
    have h2 := ratPolySize_linearEq_toPoly_le L.toRat
    have h3 := L.ratSize_toRat
    have h4 := L.intBinSize_le_intUnarySize
    have h5 := L.n_add_one_le_intUnarySize
    omega
  have hsz_diff : ratPolySize (X (zv M) - y) ≤ 42 := by
    have h1 := ratPolySize_sub_le (X (zv M)) y
    simp only [y, ratPolySize_X] at h1; omega
  have hsz_d7_head : ratPolySize (clauseProd idx A * y * varProd vs0) = 3 := by
    have h1 : clauseProd idx A * y * varProd vs0 =
        X (Sum.inr (idx L.toRat)) * varProd vs_stage1 := by
      rw [varProd_eq vs_stage1, hvs1_prod]; simp only [y]; ring
    rw [h1, ratPolySize_mul_X, ratPolySize_varProd]
  have hvs1_len : vs_stage1.length = A.length + 2 * M := by
    simp only [vs_stage1, vs0, List.length_append, List.length_map, hks0_len]
  simp only [d7, ratProofSize_cons, hsz_d7_head] at hsz8
  simp only [d5, d4, d3, ratProofSize_cons, hvs1_len] at hsz6
  rw [ratPolySize_varRangeProd] at hsz2
  rw [hks0_len] at hsz8
  have hmul6 : (A.length + 2 * M) * ratPolySize (X (zv M) - y) ≤ (A.length + 2 * M) * 42 :=
    Nat.mul_le_mul_left _ hsz_diff
  have hstage2_le :
      2 * M * (5000 * (A.length + 2 * M + 2) * (L.intUnarySize + 2)) ≤
        30000 * ((A.length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 2) := by
    have h1 : 2 * M ≤ 2 * (L.intUnarySize + 2) := by omega
    have h2 : A.length + 2 * M + 2 ≤ 3 * (A.length + L.intUnarySize + 2) := by omega
    calc 2 * M * (5000 * (A.length + 2 * M + 2) * (L.intUnarySize + 2))
        = 5000 * (2 * M) * (A.length + 2 * M + 2) * (L.intUnarySize + 2) := by ring
      _ ≤ 5000 * (2 * (L.intUnarySize + 2)) * (3 * (A.length + L.intUnarySize + 2)) *
            (L.intUnarySize + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul (Nat.mul_le_mul_left 5000 h1) h2)
      _ = 30000 * ((A.length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 2) := by ring
  let B := (A.length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 3
  have hterm1 : (L.intUnarySize + 1) ^ 4 ≤ B := by
    calc (L.intUnarySize + 1) ^ 4
        = (L.intUnarySize + 1) * (L.intUnarySize + 1) ^ 3 := by ring
      _ ≤ (A.length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 3 :=
          Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) 3)
  have hterm2 : (A.length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 2 ≤ B := by
    calc (A.length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 2
        = (A.length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 2 * 1 := (mul_one _).symm
      _ ≤ (A.length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 2 * (L.intUnarySize + 2) :=
          Nat.mul_le_mul_left _ (by omega)
      _ = B := by dsimp only [B]; ring
  have hterm3 : A.length + L.intUnarySize + 2 ≤ B := by
    have hpos : 1 ≤ (L.intUnarySize + 2) ^ 3 := Nat.one_le_pow 3 _ (by omega)
    exact Nat.le_mul_of_pos_right _ hpos
  rw [mul_assoc 30000000]
  change ratProofSize d8 ≤ ratProofSize ls + 30000000 * B
  omega

/-! ### Collecting all affine forms for Theorem 4.10 -/

/-- All affine forms needed to simulate a single integer linear equation `L` (its own equation plus
all prefix-sum and single-variable shifted forms for Lemma 4.11). -/
def unaryFormsOfEq {n : ℕ} (L : LinearEq n ℤ) : List (LinearEq n ℚ) :=
  L.toRat ::
    ((List.range (n + 1)).flatMap fun i =>
      (List.range (2 * prefixM L i + 1)).map fun k => prefixShiftEq L i k) ++
    ((List.finRange n).flatMap fun j =>
      (List.range (2 * (L.coeffs j).natAbs + 1)).map fun k => stepShiftEq (L.coeffs j) j k)

/-- All affine forms needed to simulate an entire Unary `Res-Lin_ℤ` proof `π`. -/
def unaryFormsOfProof {n : ℕ} (seed : List (LinearEq n ℚ)) (π : List (LinearDisj n ℤ)) :
    List (LinearEq n ℚ) :=
  seed ++ (π.flatten.flatMap unaryFormsOfEq)

private theorem toRat_mem_unaryFormsOfEq {n : ℕ} (L : LinearEq n ℤ) :
    L.toRat ∈ unaryFormsOfEq L := by
  simp [unaryFormsOfEq]

private theorem prefixShiftEq_mem_unaryFormsOfEq {n : ℕ} (L : LinearEq n ℤ)
    {i k : ℕ} (hi : i ≤ n) (hk : k ≤ 2 * prefixM L i) :
    prefixShiftEq L i k ∈ unaryFormsOfEq L := by
  unfold unaryFormsOfEq
  refine List.mem_append_left _ (List.mem_cons_of_mem _ ?_)
  refine List.mem_flatMap.mpr ⟨i, List.mem_range.mpr (by omega), ?_⟩
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

private theorem stepShiftEq_mem_unaryFormsOfEq {n : ℕ} (L : LinearEq n ℤ)
    (j : Fin n) {k : ℕ} (hk : k ≤ 2 * (L.coeffs j).natAbs) :
    stepShiftEq (L.coeffs j) j k ∈ unaryFormsOfEq L := by
  unfold unaryFormsOfEq
  refine List.mem_append_right _ ?_
  refine List.mem_flatMap.mpr ⟨j, List.mem_finRange j, ?_⟩
  exact List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩

/-! ### Theorem 4.10: `ΣΠΣ-PC_ℚ` simulation of Unary `Res-Lin_ℤ` -/

private theorem quintic_mono {a b : ℕ} (h : a ≤ b) :
    a * (a + 2) ^ 4 ≤ b * (b + 2) ^ 4 :=
  Nat.mul_le_mul h (Nat.pow_le_pow_left (by omega) 4)

private theorem quintic_bound_mono {s a b : ℕ} {P : Prop} [Decidable P]
    (hsz : s ≤ 60000000 * (a * (a + 2) ^ 4) + if P then 400 * (a + 2) else 0)
    (hle : a ≤ b) :
    s ≤ 60000000 * (b * (b + 2) ^ 4) + if P then 400 * (b + 2) else 0 := by
  have hq := quintic_mono hle
  have hif : (if P then 400 * (a + 2) else 0) ≤ if P then 400 * (b + 2) else 0 := by
    split_ifs <;> omega
  exact hsz.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hq) hif)

private theorem quintic_bound_step {s s' a d cost : ℕ} {P Q : Prop} [Decidable P] [Decidable Q]
    (hsz : s ≤ 60000000 * (a * (a + 2) ^ 4) + if P then 400 * (a + 2) else 0)
    (hstep : s' ≤ s + cost) (hPQ : P → Q)
    (hcost : cost ≤ 60000000 * (d * (d + a + 2) ^ 4)) :
    s' ≤ 60000000 * ((d + a) * (d + a + 2) ^ 4) + if Q then 400 * (d + a + 2) else 0 := by
  have h1 : a * (a + 2) ^ 4 ≤ a * (d + a + 2) ^ 4 :=
    Nat.mul_le_mul_left a (Nat.pow_le_pow_left (by omega) 4)
  have h2 : a * (d + a + 2) ^ 4 + d * (d + a + 2) ^ 4 = (d + a) * (d + a + 2) ^ 4 := by ring
  have hif : (if P then 400 * (a + 2) else 0) ≤ if Q then 400 * (d + a + 2) else 0 := by
    by_cases hP : P
    · simp only [hP, hPQ hP, ↓reduceIte]; omega
    · simp only [hP, ↓reduceIte]; exact Nat.zero_le _
  have hmain : 60000000 * (a * (a + 2) ^ 4) + cost ≤ 60000000 * ((d + a) * (d + a + 2) ^ 4) := by
    have hmul : 60000000 * (a * (a + 2) ^ 4) + 60000000 * (d * (d + a + 2) ^ 4) ≤
        60000000 * ((d + a) * (d + a + 2) ^ 4) := by
      rw [← Nat.mul_add, ← h2]
      exact Nat.mul_le_mul_left _ (Nat.add_le_add_right h1 _)
    exact (Nat.add_le_add_left hcost _).trans hmul
  calc s' ≤ s + cost := hstep
    _ ≤ (60000000 * (a * (a + 2) ^ 4) + if P then 400 * (a + 2) else 0) + cost :=
        Nat.add_le_add_right hsz _
    _ = (60000000 * (a * (a + 2) ^ 4) + cost) + if P then 400 * (a + 2) else 0 := by
        ac_rfl
    _ ≤ 60000000 * ((d + a) * (d + a + 2) ^ 4) + if Q then 400 * (d + a + 2) else 0 :=
        Nat.add_le_add hmain hif

private theorem pow4_ge_sq (k : ℕ) : (k + 2) ^ 2 ≤ (k + 2) ^ 4 :=
  Nat.pow_le_pow_right (by omega) (by decide)

private theorem one_le_d_pow4 {d a : ℕ} (hd : 1 ≤ d) : 1 ≤ d * (d + a + 2) ^ 4 :=
  Nat.mul_pos (by omega) (Nat.one_le_pow 4 _ (by omega))

/-- **Theorem 4.10.** Any Unary `Res-Lin_ℤ` derivation `π` from initial disjunctions `K` can be
simulated in square-root-free `ΣΠΣ-PC_ℚ` from `K` (translated), the Boolean axioms, and the affine
extension axioms for `forms`, with polynomial bit size `O((resLinIntUnarySize π + 1)^5)`. -/
theorem theorem_4_10_unaryResLin_to_sigmaPiSigmaPC {n : ℕ} {K π : List (LinearDisj n ℤ)}
    (hπ : IsResLinProof K π)
    (forms : List (LinearEq n ℚ)) (hne : 0 < forms.length)
    (hforms : ∀ D ∈ π, ∀ L ∈ D, ∀ E ∈ unaryFormsOfEq L, E ∈ forms) :
    let idx := indexInForms forms hne
    let ext : Fin forms.length → AffineForm n ℚ := fun j => forms[j].toAffineForm
    let Γ_pc : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) :=
      (K.map LinearDisj.toRat).map (clauseProd idx) ++
        liftOrig (Cslib.Logic.PL.Algebraic.boolAxioms (Fin n) ℚ) ++
        extAxioms (sigmaPiSigmaExt ext)
    ∃ ls : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ),
      IsPCDerivation false Γ_pc ls ∧
      (∀ D ∈ π, clauseProd idx D.toRat ∈ ls) ∧
      ratProofSize ls ≤ 150000000 * (resLinIntUnarySize π + 2) ^ 5 := by
  intro idx ext Γ_pc
  have hax_form : ∀ E ∈ forms, X (Sum.inr (idx E)) - rename Sum.inl E.toPoly ∈ Γ_pc := by
    intro E hE
    have heq : extAxiom (sigmaPiSigmaExt ext) (idx E) =
        X (Sum.inr (idx E)) - rename Sum.inl E.toPoly := by
      rw [extAxiom_sigmaPiSigmaExt]
      simp only [ext, idx, getElem_indexInForms hne hE, LinearEq.toAffineForm_toPoly]
    rw [← heq]
    exact List.mem_append_right _ (extAxiom_mem_extAxioms _ (idx E))
  have hbool_ax : ∀ i : Fin n,
      rename (Sum.inl : Fin n → Fin n ⊕ Fin forms.length)
        (Cslib.Logic.PL.Algebraic.boolAxiom i) ∈ Γ_pc := fun i =>
    List.mem_append_left _ (List.mem_append_right _
      (rename_inl_mem_liftOrig (Cslib.Logic.PL.Algebraic.boolAxiom_mem_boolAxioms i)))
  have hrat_le_two_unary : ∀ L : LinearEq n ℤ, L.toRat.ratSize ≤ 2 * L.intUnarySize := by
    intro L
    have h1 := L.ratSize_toRat
    have h2 := L.intBinSize_le_intUnarySize
    have h3 := L.n_add_one_le_intUnarySize
    omega
  suffices hstrong :
      ∃ ls : List (MvPolynomial (Fin n ⊕ Fin forms.length) ℚ),
        IsPCDerivation false Γ_pc ls ∧
        (∀ D ∈ π, clauseProd idx D.toRat ∈ ls) ∧
        ratProofSize ls ≤
          60000000 * (resLinIntUnarySize π * (resLinIntUnarySize π + 2) ^ 4) +
            (if (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls then
              400 * (resLinIntUnarySize π + 2) else 0) by
    obtain ⟨ls, hderiv, hall, hsz⟩ := hstrong
    refine ⟨ls, hderiv, hall, ?_⟩
    have h1 : resLinIntUnarySize π * (resLinIntUnarySize π + 2) ^ 4 ≤
        (resLinIntUnarySize π + 2) ^ 5 := by
      calc resLinIntUnarySize π * (resLinIntUnarySize π + 2) ^ 4
          ≤ (resLinIntUnarySize π + 2) * (resLinIntUnarySize π + 2) ^ 4 :=
            Nat.mul_le_mul_right _ (by omega)
        _ = (resLinIntUnarySize π + 2) ^ 5 := by ring
    have h2 : resLinIntUnarySize π + 2 ≤ (resLinIntUnarySize π + 2) ^ 5 :=
      Nat.le_self_pow (by decide) (resLinIntUnarySize π + 2)
    have hif : (if (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls then
        400 * (resLinIntUnarySize π + 2) else 0) ≤ 400 * (resLinIntUnarySize π + 2) ^ 5 := by
      split_ifs
      · exact Nat.mul_le_mul_left 400 h2
      · exact Nat.zero_le _
    exact hsz.trans ((Nat.add_le_add (Nat.mul_le_mul_left _ h1) hif).trans (by omega))
  induction hπ with
  | nil => exact ⟨[], .nil, by simp, by simp⟩
  | @mem π₀ D _ hD ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L ∈ E, ∀ F ∈ unaryFormsOfEq L, F ∈ forms :=
      fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    by_cases halready : clauseProd idx D.toRat ∈ ls
    · refine ⟨ls, hderiv, ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact halready
        · exact hall E hE
      · exact quintic_bound_mono hsz (by simp only [resLinIntUnarySize_cons]; omega)
    · have hmemΓ : clauseProd idx D.toRat ∈ Γ_pc :=
        List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (List.mem_map_of_mem hD)))
      refine ⟨clauseProd idx D.toRat :: ls, hderiv.mem hmemΓ, ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hall E hE)
      · rw [resLinIntUnarySize_cons]
        cases D with
        | nil =>
          have hnot1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∉ ls := by
            simpa using halready
          have hin1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈
              clauseProd idx (LinearDisj.toRat ([] : LinearDisj n ℤ)) :: ls := by simp
          rw [ratProofSize_cons, ratPolySize_clauseProd]
          simp only [hnot1, ↓reduceIte, hin1, LinearDisj.intUnarySize_nil, zero_add] at hsz ⊢
          omega
        | cons L D' =>
          have hd1 : 1 ≤ LinearDisj.intUnarySize (L :: D') := by
            simp only [LinearDisj.intUnarySize_cons]; have := L.n_add_one_le_intUnarySize; omega
          refine quintic_bound_step (cost := 3) hsz
            (by rw [ratProofSize_cons, ratPolySize_clauseProd]; omega)
            (fun h1 => List.mem_cons_of_mem _ h1) ?_
          have hpos := one_le_d_pow4 (a := resLinIntUnarySize π₀) hd1
          omega
  | @boolAxiom π₀ _ i ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L ∈ E, ∀ F ∈ unaryFormsOfEq L, F ∈ forms :=
      fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    have hL0_eq : (LinearEq.varEq (R := ℤ) i 0).toRat = LinearEq.varEq (R := ℚ) i 0 := by
      ext j <;> simp [linearEq_varEq_coeffs, linearEq_varEq_rhs]
    have hL1_eq : (LinearEq.varEq (R := ℤ) i 1).toRat = LinearEq.varEq (R := ℚ) i 1 := by
      ext j <;> simp [linearEq_varEq_coeffs, linearEq_varEq_rhs]
    have hL0 : LinearEq.varEq (R := ℚ) i 0 ∈ forms :=
      hL0_eq ▸ hforms _ List.mem_cons_self _
        (by rw [resLinBoolAxiom_eq]; exact List.mem_cons_self) _ (toRat_mem_unaryFormsOfEq _)
    have hL1 : LinearEq.varEq (R := ℚ) i 1 ∈ forms :=
      hL1_eq ▸ hforms _ List.mem_cons_self _
        (by rw [resLinBoolAxiom_eq]; exact List.mem_cons_of_mem _ List.mem_cons_self) _
        (toRat_mem_unaryFormsOfEq _)
    obtain ⟨ls', hderiv', hsub', hmem', hsz'⟩ :=
      sim_resLin_boolAxiom hderiv idx i (hbool_ax i) (hax_form _ hL0) (hax_form _ hL1)
    have hba_eq : (resLinBoolAxiom (R := ℤ) i).toRat = resLinBoolAxiom (R := ℚ) i := by
      rw [resLinBoolAxiom_eq, resLinBoolAxiom_eq]
      simp [hL0_eq, hL1_eq]
    refine ⟨ls', hderiv', ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact hba_eq ▸ hmem'
      · exact hsub' (hall E hE)
    · have hd1 : 1 ≤ (resLinBoolAxiom (R := ℤ) i).intUnarySize := by
        rw [resLinBoolAxiom_eq, LinearDisj.intUnarySize_cons]
        have := (LinearEq.varEq (R := ℤ) i 0).n_add_one_le_intUnarySize
        omega
      rw [resLinIntUnarySize_cons]
      refine quintic_bound_step hsz hsz' (fun h1 => hsub' h1) ?_
      have hpos := one_le_d_pow4 (a := resLinIntUnarySize π₀) hd1
      omega
  | @perm π₀ D D' _ hD hp ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L ∈ E, ∀ F ∈ unaryFormsOfEq L, F ∈ forms :=
      fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    refine ⟨ls, hderiv, ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · rw [LinearDisj.toRat_eq_map, ← clauseProd_perm idx (hp.map LinearEq.toRat),
          ← LinearDisj.toRat_eq_map]
        exact hall D hD
      · exact hall E hE
    · exact quintic_bound_mono hsz (by simp only [resLinIntUnarySize_cons]; omega)
  | @resolution π₀ A B L₁ L₂ α β _ h1 h2 ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L ∈ E, ∀ F ∈ unaryFormsOfEq L, F ∈ forms :=
      fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    let L₃ := LinearEq.linComb α β L₁ L₂
    have hL₃_rat : L₃.toRat = LinearEq.linComb (α : ℚ) (β : ℚ) L₁.toRat L₂.toRat := by
      ext j <;> simp [L₃]
    have hL₁f : L₁.toRat ∈ forms :=
      hforms _ (List.mem_cons_of_mem _ h1) L₁ List.mem_cons_self _ (toRat_mem_unaryFormsOfEq L₁)
    have hL₂f : L₂.toRat ∈ forms :=
      hforms _ (List.mem_cons_of_mem _ h2) L₂ List.mem_cons_self _ (toRat_mem_unaryFormsOfEq L₂)
    have hL₃f : L₃.toRat ∈ forms :=
      hforms _ List.mem_cons_self L₃ List.mem_cons_self _ (toRat_mem_unaryFormsOfEq L₃)
    have h1' : clauseProd idx (L₁.toRat :: LinearDisj.toRat A) ∈ ls := by simpa using hall _ h1
    have h2' : clauseProd idx (L₂.toRat :: LinearDisj.toRat B) ∈ ls := by simpa using hall _ h2
    obtain ⟨ls', hderiv', hsub', hmem', hsz'⟩ :=
      sim_resLin_resolution hderiv idx h1' h2'
        (hax_form _ hL₁f) (hax_form _ hL₂f) (hL₃_rat ▸ hax_form _ hL₃f)
    have hmem_eq : LinearDisj.toRat (L₃ :: (A ++ B)) =
        LinearEq.linComb (α : ℚ) (β : ℚ) L₁.toRat L₂.toRat ::
          (LinearDisj.toRat A ++ LinearDisj.toRat B) := by
      simp [LinearDisj.toRat_eq_map, hL₃_rat]
    refine ⟨ls', hderiv', ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact hmem_eq ▸ hmem'
      · exact hsub' (hall E hE)
    · let d := LinearDisj.intUnarySize (L₃ :: (A ++ B))
      have hd1 : 1 ≤ d := by
        simp only [d, LinearDisj.intUnarySize_cons]; have := L₃.n_add_one_le_intUnarySize; omega
      have hAB_len : (LinearDisj.toRat A).length + (LinearDisj.toRat B).length ≤ d := by
        have hlen := LinearDisj.length_le_intUnarySize (L₃ :: (A ++ B))
        simp only [LinearDisj.toRat_eq_map, List.length_map, List.length_cons,
          List.length_append] at hlen ⊢
        omega
      have hL₁_le : L₁.toRat.ratSize ≤ 2 * resLinIntUnarySize π₀ := by
        have h' := (LinearEq.intUnarySize_le_disj List.mem_cons_self).trans
          (LinearDisj.intUnarySize_le_resLin h1)
        have := hrat_le_two_unary L₁; omega
      have hL₂_le : L₂.toRat.ratSize ≤ 2 * resLinIntUnarySize π₀ := by
        have h' := (LinearEq.intUnarySize_le_disj List.mem_cons_self).trans
          (LinearDisj.intUnarySize_le_resLin h2)
        have := hrat_le_two_unary L₂; omega
      have hL₃_le : (LinearEq.linComb (α : ℚ) (β : ℚ) L₁.toRat L₂.toRat).ratSize ≤ 2 * d := by
        rw [← hL₃_rat]
        have h1' : L₃.intUnarySize ≤ d := by simp only [d, LinearDisj.intUnarySize_cons]; omega
        have := hrat_le_two_unary L₃; omega
      let T := d + resLinIntUnarySize π₀
      have hstep_le :
          8000 * ((LinearDisj.toRat A).length + (LinearDisj.toRat B).length + 1) *
            (L₁.toRat.ratSize + L₂.toRat.ratSize +
              (LinearEq.linComb (α : ℚ) (β : ℚ) L₁.toRat L₂.toRat).ratSize + 1) ^ 2 ≤
            60000000 * (d * (T + 2) ^ 4) := by
        have h1' : (LinearDisj.toRat A).length + (LinearDisj.toRat B).length + 1 ≤ 2 * d := by omega
        have h2' : L₁.toRat.ratSize + L₂.toRat.ratSize +
            (LinearEq.linComb (α : ℚ) (β : ℚ) L₁.toRat L₂.toRat).ratSize + 1 ≤ 4 * (T + 2) := by
          omega
        have hsq' : (L₁.toRat.ratSize + L₂.toRat.ratSize +
            (LinearEq.linComb (α : ℚ) (β : ℚ) L₁.toRat L₂.toRat).ratSize + 1) ^ 2 ≤
            (4 * (T + 2)) ^ 2 := Nat.pow_le_pow_left h2' 2
        have hpow4 : (T + 2) ^ 2 ≤ (T + 2) ^ 4 := pow4_ge_sq T
        calc 8000 * ((LinearDisj.toRat A).length + (LinearDisj.toRat B).length + 1) *
              (L₁.toRat.ratSize + L₂.toRat.ratSize +
                (LinearEq.linComb (α : ℚ) (β : ℚ) L₁.toRat L₂.toRat).ratSize + 1) ^ 2
            ≤ 8000 * (2 * d) * (4 * (T + 2)) ^ 2 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 8000 h1') hsq'
          _ = 256000 * (d * (T + 2) ^ 2) := by ring
          _ ≤ 60000000 * (d * (T + 2) ^ 4) :=
              Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left d hpow4)
      rw [resLinIntUnarySize_cons]
      exact quintic_bound_step hsz hsz' (fun h1 => hsub' h1) hstep_le
  | @weakening π₀ A L _ hA ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L' ∈ E, ∀ F ∈ unaryFormsOfEq L', F ∈ forms :=
      fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    let ls' := clauseProd idx (LinearDisj.toRat (L :: A)) :: ls
    have hderiv' : IsPCDerivation false Γ_pc ls' := by
      dsimp only [ls']
      simp only [LinearDisj.toRat_cons, clauseProd_cons]
      exact hderiv.mulVar (Sum.inr (idx L.toRat)) (hall A hA)
    refine ⟨ls', hderiv', ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hall E hE)
    · have hd1 : 1 ≤ LinearDisj.intUnarySize (L :: A) := by
        simp only [LinearDisj.intUnarySize_cons]; have := L.n_add_one_le_intUnarySize; omega
      rw [resLinIntUnarySize_cons]
      refine quintic_bound_step (cost := 3) hsz
        (by simp only [ls', ratProofSize_cons, ratPolySize_clauseProd]; omega)
        (fun h1 => List.mem_cons_of_mem _ h1) ?_
      have hpos := one_le_d_pow4 (a := resLinIntUnarySize π₀) hd1
      omega
  | @simplification π₀ A L _ hLA hzero hrhs ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L' ∈ E, ∀ F ∈ unaryFormsOfEq L', F ∈ forms :=
      fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    by_cases halready : clauseProd idx (LinearDisj.toRat A) ∈ ls
    · refine ⟨ls, hderiv, ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact halready
        · exact hall E hE
      · exact quintic_bound_mono hsz (by simp only [resLinIntUnarySize_cons]; omega)
    · have hLf : L.toRat ∈ forms :=
        hforms _ (List.mem_cons_of_mem _ hLA) L List.mem_cons_self _ (toRat_mem_unaryFormsOfEq L)
      have hz_rat : L.toRat.coeffs = 0 := by ext j; simp [hzero]
      have hr_rat : L.toRat.rhs ≠ 0 := by simpa using hrhs
      have hLA' : clauseProd idx (L.toRat :: LinearDisj.toRat A) ∈ ls := by simpa using hall _ hLA
      obtain ⟨ls', hderiv', hsub', hmem', hsz'⟩ :=
        sim_resLin_simplification hderiv idx hLA' hz_rat hr_rat (hax_form _ hLf)
      refine ⟨ls', hderiv', ?_, ?_⟩
      · intro E hE
        rcases List.mem_cons.mp hE with rfl | hE
        · exact hmem'
        · exact hsub' (hall E hE)
      · have hL_le : L.toRat.ratSize ≤ 2 * resLinIntUnarySize π₀ := by
          have h1 := (LinearEq.intUnarySize_le_disj List.mem_cons_self).trans
            (LinearDisj.intUnarySize_le_resLin hLA)
          have := hrat_le_two_unary L; omega
        cases A with
        | nil =>
          have hnot1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∉ ls := by
            simpa using halready
          have hin1 : (1 : MvPolynomial (Fin n ⊕ Fin forms.length) ℚ) ∈ ls' := by
            simpa using hmem'
          simp only [hnot1, ↓reduceIte, hin1, resLinIntUnarySize_cons, LinearDisj.intUnarySize_nil,
            zero_add, LinearDisj.toRat_nil, List.length_nil] at hsz hsz' ⊢
          omega
        | cons L' A' =>
          have hd1 : 1 ≤ LinearDisj.intUnarySize (L' :: A') := by
            simp only [LinearDisj.intUnarySize_cons]; have := L'.n_add_one_le_intUnarySize; omega
          have hAlen : (LinearDisj.toRat (L' :: A')).length ≤ LinearDisj.intUnarySize (L' :: A') :=
            by simpa [LinearDisj.toRat_eq_map] using LinearDisj.length_le_intUnarySize (L' :: A')
          rw [resLinIntUnarySize_cons]
          let d := LinearDisj.intUnarySize (L' :: A')
          let T := d + resLinIntUnarySize π₀
          refine quintic_bound_step hsz hsz' (fun h1 => hsub' h1) ?_
          have h1 : (LinearDisj.toRat (L' :: A')).length + 2 ≤ 3 * d := by omega
          have h2 : L.toRat.ratSize + 3 ≤ 3 * (T + 2) := by omega
          have hpow : (T + 2) ≤ (T + 2) ^ 4 := Nat.le_self_pow (by decide) (T + 2)
          calc 20 * ((LinearDisj.toRat (L' :: A')).length + 2) * (L.toRat.ratSize + 3)
              ≤ 20 * (3 * d) * (3 * (T + 2)) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left 20 h1) h2
            _ = 180 * (d * (T + 2)) := by ring
            _ ≤ 60000000 * (d * (T + 2) ^ 4) :=
                Nat.mul_le_mul (by decide) (Nat.mul_le_mul_left d hpow)
  | @idempotency π₀ A L _ hLLA ih =>
    have hforms₀ : ∀ E ∈ π₀, ∀ L' ∈ E, ∀ F ∈ unaryFormsOfEq L', F ∈ forms :=
      fun E hE => hforms E (List.mem_cons_of_mem _ hE)
    obtain ⟨ls, hderiv, hall, hsz⟩ := ih hforms₀
    have hL_in : ∀ F ∈ unaryFormsOfEq L, F ∈ forms :=
      hforms _ List.mem_cons_self L List.mem_cons_self
    have hLLA' : clauseProd idx (L.toRat :: L.toRat :: LinearDisj.toRat A) ∈ ls := by
      simpa using hall _ hLLA
    obtain ⟨ls', hderiv', hsub', hmem', hsz'⟩ :=
      sim_unaryResLin_idempotency hderiv L (LinearDisj.toRat A) idx hLLA' hbool_ax
        (hax_form _ (hL_in _ (toRat_mem_unaryFormsOfEq L)))
        (fun i hi k hk => hax_form _ (hL_in _ (prefixShiftEq_mem_unaryFormsOfEq L hi hk)))
        (fun j k hk => hax_form _ (hL_in _ (stepShiftEq_mem_unaryFormsOfEq L j hk)))
    refine ⟨ls', hderiv', ?_, ?_⟩
    · intro E hE
      rcases List.mem_cons.mp hE with rfl | hE
      · simpa using hmem'
      · exact hsub' (hall E hE)
    · let d := LinearDisj.intUnarySize (L :: A)
      have hd1 : 1 ≤ d := by
        simp only [d, LinearDisj.intUnarySize_cons]; have := L.n_add_one_le_intUnarySize; omega
      have hL_le : L.intUnarySize ≤ d := by simp only [d, LinearDisj.intUnarySize_cons]; omega
      have hAlen : (LinearDisj.toRat A).length ≤ d := by
        have h1 := LinearDisj.length_le_intUnarySize (L :: A)
        simp only [LinearDisj.toRat_eq_map, List.length_map, List.length_cons] at h1 ⊢
        omega
      let T := d + resLinIntUnarySize π₀
      have hstep_le :
          30000000 * ((LinearDisj.toRat A).length + L.intUnarySize + 2) * (L.intUnarySize + 2) ^ 3 ≤
            60000000 * (d * (T + 2) ^ 4) := by
        have h1 : (LinearDisj.toRat A).length + L.intUnarySize + 2 ≤ 2 * (d + 1) := by omega
        have h2 : L.intUnarySize + 2 ≤ T + 2 := by omega
        have h3 : (L.intUnarySize + 2) ^ 3 ≤ (T + 2) ^ 3 := Nat.pow_le_pow_left h2 3
        have h4 : d + 1 ≤ 2 * d := by omega
        have h5 : 2 * (d + 1) ≤ 2 * d * (T + 2) := by nlinarith
        calc 30000000 * ((LinearDisj.toRat A).length + L.intUnarySize + 2) *
                (L.intUnarySize + 2) ^ 3
            ≤ 30000000 * (2 * d * (T + 2)) * (T + 2) ^ 3 :=
              Nat.mul_le_mul (Nat.mul_le_mul_left 30000000 (h1.trans h5)) h3
          _ = 60000000 * (d * (T + 2) ^ 4) := by ring
      rw [resLinIntUnarySize_cons]
      exact quintic_bound_step hsz hsz' (fun h1 => hsub' h1) hstep_le

end Papers.toc_v022a004
