module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitaly Tarasov, Alexander Varchenko,
   "Monodromy Eigenvectors for Difference Equations with Root-of-Unity Step", arXiv:2609.17742
   (v2), https://arxiv.org/abs/2609.17742v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17742.MonodromyBasis
public import Papers.arxiv_2609_17742.CyclotomicGaudinBethe

/-!
# Compiled-Source Counterexamples for arXiv:2609.17742v2

This module constructs concrete Lean 4 counterexamples on genuine carriers (quantum and classical
$\mathfrak{sl}_2$ Verma weight spaces and rank-one Bethe ansatz functions) refuting the three
remaining literal-formula discrepancies in `arXiv:2609.17742v2`, each paired with the repaired
statement proved in the main modules:

1. **Appendix B Theorem `\ref{thm:basis}` missing `q^{2 k Λ_m} ≠ 1`** (`L2450–2463`, specifically
   `L2452`): `erratum_thm_basis_missing_hyp` (repaired by `IsGenericBasisParams`, encoding
   `\eqref{B:ass}` at `L2541–2549`, in `thm_basis_cofinite_kappa` of `MonodromyBasis.lean`).
2. **Appendix A.5 Remark shift property in `t_l`** (`L2407–2421`, specifically `L2413`,
   `J(p t_l^0; z^0) = J(t^0; z^0)` failing when `ϑ ≠ 1`): `erratum_appendixA_remark_shift_t`
   (repaired by `gaudinBetheVec_shift_t` and `gaudinBetheVec_shift_t_one` in
   `CyclotomicGaudinBethe.lean`).
3. **Section 4.2 `R`-matrix numerator polynomiality in `q²`** (`L1479–1488`, specifically
   `L1486–1488`, under the Section 4.1 standing assumption `q ∈ ℂ^\times, q^2 ≠ 1` at `L1423`):
   `erratum_rmatrix_num_not_poly_q2` and `erratum_rmatrix_inv_num_not_poly_q2` (repaired by
   `mem_support_rMatrixNumLaurent` and `mem_support_rMatrixInvNumLaurent` in
   `VermaRMatrix.lean`).
-/

public section

namespace Papers.arxiv_2609_17742

open scoped BigOperators TensorProduct

/-! ### 1. Appendix B Theorem `\ref{thm:basis}` Missing `q^{2 k Λ_m} ≠ 1` (`L2450–2463`) -/

section AppendixBErratum

/-- Missing hypothesis `q^{2 k Λ_m} ≠ 1` at `L2452` (Appendix B, Theorem `\ref{thm:basis}`,
`L2450–2463`): when `Λ = 0` (`μ_i = 1` for all `i`), `\tilde\Phi_1(t; z^0) = \kappa^k`
identically on the non-pole locus, so for every generic `\kappa` with `\kappa^k ≠ 1` the Bethe
ansatz equation `\tilde\Phi_1(t; z^0) = 1` has zero solutions (refuting `L2452` without the
assumption `q^{2 k Λ_m} ≠ 1` from `\eqref{B:ass}`, `L2541–2549`). -/
theorem erratum_thm_basis_missing_hyp {n k : ℕ} {z0 : Fin n → ℂ} {κ : ℂ}
    (hκk : κ ^ k ≠ 1) (t : ℂ) (hd : ∀ i : Fin n, 1 - t ^ k / z0 i ^ k ≠ 0) :
    tildePhiOne (fun _ : Fin n ↦ (1 : ℂ)) κ k t z0 ≠ 1 := by
  rw [tildePhiOne_def]
  have hprod : (∏ i : Fin n, (1 - (1 : ℂ) ^ k * (t ^ k / z0 i ^ k)) /
      ((1 : ℂ) ^ k - t ^ k / z0 i ^ k)) = 1 :=
    Finset.prod_eq_one fun i _ ↦ by
      rw [one_pow, one_mul, div_self (hd i)]
  rw [hprod, mul_one]
  exact hκk

end AppendixBErratum

/-! ### 2. Appendix A.5 Remark Shift Property in `t_l` (`L2407–2421`, `L2413`) -/

section AppendixARemarkErratum

/-- For `n = 1, r = 1, k = 2, p = -1, ϑ = -1, Λ = ![1], μ_tw = -5/12, z0 = ![1], t0 = ![2]`, all
hypotheses of Theorem `\ref{thm VY BA}` hold (`p^2 = 1`, `ϑ^2 = 1`, `tildeXi = 0`) and
`J(t0; z0) ≠ 0`, yet `J(p t0; z0) = -J(t0; z0) ≠ J(t0; z0)`, refuting the literal `t_l`-shift
identity `J(p t_l^0; z^0) = J(t^0; z^0)` in the Appendix A.5 Remark (`L2407–2421`, specifically
`L2413`) whenever `ϑ ≠ 1` (repaired by `gaudinBetheVec_shift_t`, which carries the factor
`ϑ⁻¹`). -/
theorem erratum_appendixA_remark_shift_t :
    let Λ : Fin 1 → ℂ := ![1]
    let μ_tw : ℂ := -(5 / 12)
    let t0 : Fin 1 → ℂ := ![2]
    let z0 : Fin 1 → ℂ := ![1]
    IsPrimitiveRoot (-1 : ℂ) 2 ∧
      (-1 : ℂ) ^ 2 = 1 ∧
      tildeXi Λ μ_tw 2 0 t0 z0 = 0 ∧
      gaudinBetheVec Λ (-1) (-1) 2 t0 z0 ≠ 0 ∧
      gaudinBetheVec Λ (-1) (-1) 2 (mulShift t0 0 (-1)) z0 ≠
        gaudinBetheVec Λ (-1) (-1) 2 t0 z0 := by
  intro Λ μ_tw t0 z0
  have hbae : tildeXi Λ μ_tw 2 0 t0 z0 = 0 := by
    rw [tildeXi_def, Fin.sum_univ_one]
    have he : Finset.univ.erase (0 : Fin 1) = ∅ := by decide
    simp only [he, Finset.sum_empty, Λ, μ_tw, t0, z0, Matrix.cons_val_zero]
    norm_num
  have hJ_ne : gaudinBetheVec Λ (-1) (-1) 2 t0 z0 ≠ 0 := by
    intro h0
    have hcoord := congrArg (fun v ↦
      (classicalWeightSpaceBasis Λ 1).repr v (finEquivWeightIdxOne 1 0)) h0
    rw [LinearEquiv.map_zero, Finsupp.zero_apply, gaudinBetheVec_def] at hcoord
    have huniv : (Finset.univ : Finset (WeightIdx 1 1)) = {finEquivWeightIdxOne 1 0} := by
      ext idx; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      apply Subtype.ext; ext i; fin_cases i
      have hs := idx.2; simp only [Fin.sum_univ_one] at hs
      simp [finEquivWeightIdxOne_apply, hs]
    have hfun : (Finset.univ : Finset (Fin 1 → Fin 2)) = {fun _ ↦ 0, fun _ ↦ 1} := by decide
    have hperm : (Finset.univ : Finset (Equiv.Perm (Fin 1))) = {1} := by decide
    rw [hfun, Finset.sum_insert (by decide : (fun _ : Fin 1 ↦ (0 : Fin 2)) ∉
        ({fun _ ↦ 1} : Finset (Fin 1 → Fin 2))), Finset.sum_singleton] at hcoord
    simp only [classicalWeightVec_def, huniv, Finset.sum_singleton, map_add, map_smul,
      Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_eq_same, classicalWeightCoeff_def,
      Fin.sum_univ_one, Fin.prod_univ_one, finEquivWeightIdxOne_apply, Pi.single_eq_same,
      Nat.factorial_one, Nat.cast_one, hperm, Fin.val_zero, Fin.val_one, pow_zero, pow_one,
      one_mul, Equiv.Perm.one_apply, t0, z0, Matrix.cons_val_zero] at hcoord
    norm_num at hcoord
  have hshift : gaudinBetheVec Λ (-1) (-1) 2 (mulShift t0 0 (-1)) z0 =
      (-1 : ℂ)⁻¹ • gaudinBetheVec Λ (-1) (-1) 2 t0 z0 :=
    gaudinBetheVec_shift_t Λ (by norm_num) (by norm_num) 0 t0 z0
  refine ⟨isPrimitiveRoot_neg_one, by norm_num, hbae, hJ_ne, ?_⟩
  rw [hshift]
  intro heq
  have h2 : (2 : ℂ) • gaudinBetheVec Λ (-1) (-1) 2 t0 z0 = 0 := by
    have hneg : -(gaudinBetheVec Λ (-1) (-1) 2 t0 z0) = gaudinBetheVec Λ (-1) (-1) 2 t0 z0 := by
      simpa using heq
    rw [show (2 : ℂ) = 1 + 1 by norm_num, add_smul, one_smul]
    conv_lhs => rhs; rw [← hneg]
    exact add_neg_cancel _
  rcases smul_eq_zero.mp h2 with h20 | hv
  · norm_num at h20
  · exact hJ_ne hv

end AppendixARemarkErratum

/-! ### 3. Section 4.2 `R`-Matrix Numerator Polynomiality in `q²` (`L1479–1488`) -/

section RMatrixNumPolyErratum

private theorem rMatrixNumEntry_zero_two_one_one {q x : ℂ} (hq : q ≠ 0) (hx1 : 1 - x ≠ 0)
    (hx2 : 1 - q ^ 2 * x ≠ 0) :
    rMatrixNumEntry q 1 1 x 0 2 1 1 = (1 - x) * (q⁻¹ ^ 2 - q ^ 2) := by
  have hden : rMatrixDenom q 1 1 x 2 ≠ 0 := by
    rw [rMatrixDenom_succ, rMatrixDenom_succ, rMatrixDenom_zero]
    simp only [one_mul, pow_zero, pow_one]
    exact mul_ne_zero hx1 hx2
  have hnumVec : rMatrixNumVec q 1 1 x 0 2 =
      ((1 - x) * (q⁻¹ ^ 2 - q ^ 2)) •
        (TauCeti.UqSl2.VermaModule.vec q 1 1 ⊗ₜ[ℂ] TauCeti.UqSl2.VermaModule.vec q 1 1) +
      ((1 - x) * (1 - q ^ 2 * x)) •
        (TauCeti.UqSl2.VermaModule.vec q 1 0 ⊗ₜ[ℂ] TauCeti.UqSl2.VermaModule.vec q 1 2) := by
    have hv1 : rMatrixNumVec q 1 1 x 0 1 =
        (1 - x) • (TauCeti.UqSl2.VermaModule.vec q 1 0 ⊗ₜ[ℂ]
          TauCeti.UqSl2.VermaModule.vec q 1 1) := by
      rw [rMatrixNumVec_succ_right, rMatrixNumVec_zero_zero]
      simp only [pow_zero, one_smul, opY1_tmul, opY2_tmul, mul_one]; module
    rw [rMatrixNumVec_succ_right, hv1]
    simp only [pow_zero, pow_one, map_smul, opY1_tmul, opY2_tmul, one_mul, mul_one,
      smul_add, smul_smul, smul_sub]
    module
  have hrepr := vermaPairBasis_repr_rMatrix hq one_ne_zero one_ne_zero x 0 2 1 1
  rw [rMatrix_tmul, hnumVec, map_smul, map_add, map_smul, map_smul, Finsupp.smul_apply,
    Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    ← vermaPairBasis_apply hq one_ne_zero one_ne_zero 1 1,
    ← vermaPairBasis_apply hq one_ne_zero one_ne_zero 0 2,
    Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : ((1, 1) : ℕ × ℕ) ≠ (0, 2)),
    rMatrixEntry_def] at hrepr
  simp only [Nat.zero_add, smul_eq_mul, mul_one, mul_zero, add_zero, div_eq_inv_mul] at hrepr
  exact mul_left_cancel₀ (inv_ne_zero hden) hrepr.symm

/-- Under the Section 4.1 standing assumption (`q ∈ ℂ^\times, q^2 ≠ 1`, `L1423`), at
`(a, b) = (0, 2)`, `(c, d) = (1, 1)`, `μ₁ = μ₂ = 1`, `x = 2`, the `R`-matrix numerator
`P_{(0,2)→(1,1)}(2, q², 1, 1) = q^2 - q^{-2}` has a pole at `q² = 0` and therefore is not a
polynomial in `q²`, refuting the literal claim `P ∈ ℤ[x, q², q^{Λ₁}, q^{Λ₂}]` (Section 4.2,
`L1479–1488`, specifically `L1486–1488`; the repaired statement in `VermaRMatrix.lean`,
`mem_support_rMatrixNumLaurent`, places `P` in `ℤ[x, q^{±2}, q^{Λ₁}, q^{Λ₂}]`). -/
theorem erratum_rmatrix_num_not_poly_q2 :
    (∀ q : ℂ, q ≠ 0 → q ^ 2 ≠ 1 → 2 * q ^ 2 ≠ 1 →
      rMatrixNumEntry q 1 1 2 0 2 1 1 = q ^ 2 - q⁻¹ ^ 2) ∧
    (∀ q : ℂ, q ≠ 0 → q ^ 2 ≠ 1 → 2 * q ^ 2 ≠ 1 →
      laurentEval4 ![2, q, 1, 1] (rMatrixNumLaurent 0 2 1 1) = q ^ 2 - q⁻¹ ^ 2) ∧
    ¬ ∃ P : Polynomial ℂ, ∀ q : ℂ, q ≠ 0 → q ^ 2 ≠ 1 → 2 * q ^ 2 ≠ 1 →
      rMatrixNumEntry q 1 1 2 0 2 1 1 = P.eval (q ^ 2) := by
  have hval : ∀ q : ℂ, q ≠ 0 → q ^ 2 ≠ 1 → 2 * q ^ 2 ≠ 1 →
      rMatrixNumEntry q 1 1 2 0 2 1 1 = q ^ 2 - q⁻¹ ^ 2 := fun q hq _ hq2 ↦ by
    have h := rMatrixNumEntry_zero_two_one_one (x := 2) hq (by norm_num) (by
      intro h0; exact hq2 (by linear_combination -h0))
    rw [h]; ring
  refine ⟨hval, fun q hq hq1 hq2 ↦ by rw [laurentEval4_rMatrixNumLaurent hq, hval q hq hq1 hq2], ?_⟩
  rintro ⟨P, hP⟩
  let Q : Polynomial ℂ := Polynomial.X * P - Polynomial.X ^ 2 + Polynomial.C 1
  have hQ_zero : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → w ≠ (1 : ℂ) / 2 → Q.eval w = 0 :=
      fun w hw0 hw1 hw2 ↦ by
    obtain ⟨q, hq_sq⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
    have hq0 : q ≠ 0 := fun h ↦ hw0 (by rw [← hq_sq, h]; norm_num)
    have hq1 : q ^ 2 ≠ 1 := fun h ↦ hw1 (hq_sq.symm.trans h)
    have hq2 : 2 * q ^ 2 ≠ 1 := fun h ↦ hw2 (by rw [← hq_sq]; linear_combination h / 2)
    have hPq := hP q hq0 hq1 hq2
    rw [hval q hq0 hq1 hq2] at hPq
    simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← hq_sq, ← hPq]
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    rw [inv_pow]; field_simp [hq2_ne]; ring
  have hQ0 : Q = 0 := by
    by_contra hne
    have hfin := Q.roots.toFinset.finite_toSet
    have hfin2 : ({0, 1, (1 : ℂ) / 2} : Set ℂ).Finite := Set.toFinite _
    obtain ⟨w, hw⟩ := ((Set.infinite_univ.sdiff hfin2).sdiff hfin).nonempty
    have hw0 : w ≠ 0 := fun h ↦ hw.1.2 (by simp [h])
    have hw1 : w ≠ 1 := fun h ↦ hw.1.2 (by simp [h])
    have hw2 : w ≠ (1 : ℂ) / 2 := fun h ↦ hw.1.2 (by simp [h])
    exact hw.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
      (hQ_zero w hw0 hw1 hw2)))
  have hev0 := congrArg (Polynomial.eval 0) hQ0
  simp [Q] at hev0

/-- Symmetrically for `(R_{μ₁, μ₂}(x))⁻¹` under the Section 4.1 standing assumption
(`q ∈ ℂ^\times, q^2 ≠ 1`, `L1423`), at `(a, b) = (2, 0)`, `(c, d) = (1, 1)`, `μ₁ = μ₂ = 1`,
`x = 2`, the numerator `Q_{(2,0)→(1,1)}(2, q², 1, 1) = 2 (q⁻² - q²)` has a pole at `q² = 0` and
is not a polynomial in `q²`, refuting the literal claim `Q ∈ ℤ[x, q², q^{Λ₁}, q^{Λ₂}]`
(Section 4.2, `L1479–1488`, specifically `L1486–1488`; the repaired statement
`mem_support_rMatrixInvNumLaurent` in `VermaRMatrix.lean` places `Q` in
`ℤ[x, q^{±2}, q^{Λ₁}, q^{Λ₂}]`). -/
theorem erratum_rmatrix_inv_num_not_poly_q2 :
    (∀ q : ℂ, q ≠ 0 → q ^ 2 ≠ 1 → q ^ 2 ≠ 2 →
      laurentEval4 ![2, q, 1, 1] (rMatrixInvNumLaurent 2 0 1 1) = 2 * (q⁻¹ ^ 2 - q ^ 2)) ∧
    ¬ ∃ P : Polynomial ℂ, ∀ q : ℂ, q ≠ 0 → q ^ 2 ≠ 1 → q ^ 2 ≠ 2 →
      laurentEval4 ![2, q, 1, 1] (rMatrixInvNumLaurent 2 0 1 1) = P.eval (q ^ 2) := by
  have hval : ∀ q : ℂ, q ≠ 0 → q ^ 2 ≠ 1 → q ^ 2 ≠ 2 →
      laurentEval4 ![2, q, 1, 1] (rMatrixInvNumLaurent 2 0 1 1) = 2 * (q⁻¹ ^ 2 - q ^ 2) := by
    intro q hq _ hq2
    have hinv := rMatrixEntry_inv_eq_laurent (q := q) (μ₁ := 1) (μ₂ := 1) (x := 2) hq
      (by norm_num) 2 0 1 1
    have hden_inv : rMatrixInvDenom q 1 1 2 2 ≠ 0 := by
      rw [rMatrixInvDenom_def, Finset.prod_range_succ, Finset.prod_range_one]
      simp only [one_mul, pow_zero, pow_one]
      exact mul_ne_zero (by norm_num) (fun h ↦ hq2 (by linear_combination -h))
    have hnum := rMatrixNumEntry_zero_two_one_one (q := q) (x := (2 : ℂ)⁻¹) hq (by norm_num)
      (fun h ↦ hq2 (by linear_combination -2 * h))
    have hden : rMatrixDenom q 1 1 (2 : ℂ)⁻¹ 2 = (1 / 2) * (1 - q ^ 2 / 2) := by
      rw [rMatrixDenom_succ, rMatrixDenom_succ, rMatrixDenom_zero]
      simp only [one_mul, pow_zero, pow_one]; ring
    have hden_inv_eq : rMatrixInvDenom q 1 1 2 2 = 2 - q ^ 2 := by
      rw [rMatrixInvDenom_def, Finset.prod_range_succ, Finset.prod_range_one]
      simp only [one_mul, pow_zero, pow_one]; ring
    rw [rMatrixEntry_def, show (0 + 2 : ℕ) = 2 by rfl, hnum, hden, hden_inv_eq] at hinv
    have h2q : 2 - q ^ 2 ≠ 0 := fun h ↦ hq2 (by linear_combination -h)
    have heq := (eq_div_iff h2q).mp hinv
    rw [← heq]; field_simp [h2q]; ring
  refine ⟨hval, ?_⟩
  rintro ⟨P, hP⟩
  let Q : Polynomial ℂ := Polynomial.X * P + Polynomial.C 2 * Polynomial.X ^ 2 - Polynomial.C 2
  have hQ_zero : ∀ w : ℂ, w ≠ 0 → w ≠ 1 → w ≠ 2 → Q.eval w = 0 := fun w hw0 hw1 hw2 ↦ by
    obtain ⟨q, hq_sq⟩ := IsAlgClosed.exists_pow_nat_eq w (by decide : 0 < 2)
    have hq0 : q ≠ 0 := fun h ↦ hw0 (by rw [← hq_sq, h]; norm_num)
    have hq1 : q ^ 2 ≠ 1 := fun h ↦ hw1 (hq_sq.symm.trans h)
    have hq2 : q ^ 2 ≠ 2 := fun h ↦ hw2 (hq_sq.symm.trans h)
    have hPq := hP q hq0 hq1 hq2
    rw [hval q hq0 hq1 hq2] at hPq
    simp only [Q, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← hq_sq, ← hPq]
    have hq2_ne : q ^ 2 ≠ 0 := pow_ne_zero 2 hq0
    rw [inv_pow]; field_simp [hq2_ne]; ring
  have hQ0 : Q = 0 := by
    by_contra hne
    have hfin := Q.roots.toFinset.finite_toSet
    have hfin2 : ({0, 1, 2} : Set ℂ).Finite := Set.toFinite _
    obtain ⟨w, hw⟩ := ((Set.infinite_univ.sdiff hfin2).sdiff hfin).nonempty
    have hw0 : w ≠ 0 := fun h ↦ hw.1.2 (by simp [h])
    have hw1 : w ≠ 1 := fun h ↦ hw.1.2 (by simp [h])
    have hw2 : w ≠ 2 := fun h ↦ hw.1.2 (by simp [h])
    exact hw.2 (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr
      (hQ_zero w hw0 hw1 hw2)))
  have hev0 := congrArg (Polynomial.eval 0) hQ0
  simp [Q] at hev0

end RMatrixNumPolyErratum

end Papers.arxiv_2609_17742

end
