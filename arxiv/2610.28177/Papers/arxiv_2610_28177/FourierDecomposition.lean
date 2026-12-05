module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan-Hong Bao, Yi-Zheng Fan, Lili Liao,
   "Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian
   Groups", arXiv:2610.28177v1, https://arxiv.org/abs/2610.28177v1. Original paper copyright (c)
   2026 Yan-Hong Bao, Yi-Zheng Fan, and Lili Liao, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2610_28177.AbelianFourier
public import Papers.arxiv_2610_28177.Preliminaries

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# Fourier Decomposition, Complex Direct-Sum Structure, and Transformed Adjacency Tensors

This module formalizes Section 3.2 of Bao–Fan–Liao,
*Fourier Decomposition and E-Eigenvalues of Hypergraph Polynomials over Finite Abelian Groups*
(`arXiv:2610.28177v1`), developing:

1. **Fourier decomposition of hypergraph polynomials**: expressing the hypergraph polynomial of
   `Hypergraph.kCay G S k` as an indicator sum over `Fin k → G` (`Hypergraph.poly_kCay_eq_sum_ite`)
   and as a sum of products of Fourier linear forms `AddChar.kCayLinearForm` over
   `S.orthogonalAnnihilator` (`Hypergraph.poly_kCay_eq_fourier_linearForm`).
2. **Normalized Fourier coordinates and direct-sum decomposition**: transforming each linear form
   `AddChar.kCayLinearForm` into a scaled coordinate variable via
   `MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock G k)ᴴ`
   (`AddChar.linearSubst_conjTranspose_kCayLinearForm`), transforming `Hypergraph.poly ℂ (kCay G
   S k)`
   into a scalar multiple of `Hypergraph.poly ℂ (kCayFourier G S k)`
   (`Hypergraph.linearSubst_poly_kCay`, `Hypergraph.linearSubst_poly_kCay_eq_sum`,
   `Hypergraph.fourierScale_eq_sqrt_pow`, `Hypergraph.linearSubst_poly_kCay_sqrt`), characterizing
   occurring variables (`Hypergraph.vars_linearSubst_poly_kCay`,
   `Hypergraph.notMem_vars_linearSubst_poly_kCay`), and establishing `MvPolynomial.IsDirectSum`
   for `3 ≤ k` and `2 ≤ S.index` (`Hypergraph.kCay_poly_isDirectSum`).
3. **Fourier representation of the adjacency tensor**: proving via symmetric-tensor uniqueness that
   the all-mode matrix product of `((kCay G S k).adjTensor k).toComplex` by both
   `P.map star` and `P` (where `P = AddChar.normalizedFourierBlock G k`) equals
   `c • ((kCayFourier G S k).adjTensor k).toComplex`
   (`Hypergraph.allModeMatrixProd_conj_adjTensor_kCay_of_one_le`,
   `Hypergraph.allModeMatrixProd_conj_adjTensor_kCay`,
   `Hypergraph.allModeMatrixProd_adjTensor_kCay_of_one_le`,
   `Hypergraph.allModeMatrixProd_adjTensor_kCay`).
4. **Explicit worked example on $\mathbb{Z}_3 \times \mathbb{Z}_3$**: computing the group order,
   subgroup order and index (`Hypergraph.zmodThreeSq_card`, `Hypergraph.zmodThreeSq_subgroup_card`,
   `Hypergraph.zmodThreeSq_subgroup_index`), constructing the explicit character group isomorphism
   (`Hypergraph.zmodThreeOmega`, `Hypergraph.zmodThreeSqChar`, `Hypergraph.zmodThreeSqCharEquiv`)
   and characterizing `S.orthogonalAnnihilator`
   (`Hypergraph.zmodThreeSqChar_mem_orthogonalAnnihilator_iff`,
   `Hypergraph.zmodThreeSq_orthogonalAnnihilator_eq`,
   `Hypergraph.zmodThreeSq_card_orthogonalAnnihilator`), and verifying the Fourier and direct-sum
   transformations (`Hypergraph.exThreeDirectSum_fourier`,
   `Hypergraph.exThreeDirectSum_linearSubst`, `Hypergraph.exThreeDirectSum_linearSubst_explicit`,
   `Hypergraph.exThreeDirectSum_isDirectSum`).

## Main declarations

- `Hypergraph.poly_kCay_eq_sum_ite`, `Hypergraph.poly_kCay_eq_fourier_linearForm`.
- `AddChar.linearSubst_conjTranspose_kCayLinearForm`, `Hypergraph.fourierScale_eq_sqrt_pow`,
  `Hypergraph.linearSubst_poly_kCay`, `Hypergraph.linearSubst_poly_kCay_sqrt`,
  `Hypergraph.linearSubst_poly_kCay_eq_sum`, `Hypergraph.vars_linearSubst_poly_kCay`,
  `Hypergraph.notMem_vars_linearSubst_poly_kCay`, `Hypergraph.kCay_poly_isDirectSum`.
- `Hypergraph.allModeMatrixProd_conj_adjTensor_kCay_of_one_le`,
  `Hypergraph.allModeMatrixProd_conj_adjTensor_kCay`,
  `Hypergraph.allModeMatrixProd_adjTensor_kCay_of_one_le`,
  `Hypergraph.allModeMatrixProd_adjTensor_kCay`.
- `Hypergraph.zmodThreeSq_card`, `Hypergraph.zmodThreeSq_subgroup_card`,
  `Hypergraph.zmodThreeSq_subgroup_index`, `Hypergraph.zmodThreeOmega`,
  `Hypergraph.zmodThreeSqChar`, `Hypergraph.zmodThreeSqChar_zero`,
  `Hypergraph.zmodThreeSqChar_add`, `Hypergraph.zmodThreeSqChar_injective`,
  `Hypergraph.zmodThreeSqCharEquiv`,
  `Hypergraph.zmodThreeSqChar_mem_orthogonalAnnihilator_iff`,
  `Hypergraph.zmodThreeSq_orthogonalAnnihilator_eq`,
  `Hypergraph.zmodThreeSq_card_orthogonalAnnihilator`, `Hypergraph.exThreeDirectSum_fourier`,
  `Hypergraph.exThreeDirectSum_linearSubst`,
  `Hypergraph.exThreeDirectSum_linearSubst_explicit`, `Hypergraph.exThreeDirectSum_isDirectSum`.

## Source correspondence

- `arXiv:2610.28177v1` (Section 3.2):
  - Theorem 3.2 (Equation (3.8)):
    `Hypergraph.poly_kCay_eq_sum_ite`, `Hypergraph.poly_kCay_eq_fourier_linearForm`.
  - Equation (3.9) and Theorem 3.3 (Equation (3.10)):
    `AddChar.linearSubst_conjTranspose_kCayLinearForm`,
    `Hypergraph.linearSubst_poly_kCay`, `Hypergraph.linearSubst_poly_kCay_eq_sum`,
    `Hypergraph.vars_linearSubst_poly_kCay`, `Hypergraph.notMem_vars_linearSubst_poly_kCay`,
    `Hypergraph.kCay_poly_isDirectSum`.
  - Theorem 3.4: `Hypergraph.allModeMatrixProd_conj_adjTensor_kCay`,
    `Hypergraph.allModeMatrixProd_adjTensor_kCay`.
  - Example 3.6: `Hypergraph.zmodThreeSq_card`,
    `Hypergraph.zmodThreeSq_subgroup_card`, `Hypergraph.zmodThreeSq_subgroup_index`,
    `Hypergraph.zmodThreeSqChar`, `Hypergraph.zmodThreeSqCharEquiv`,
    `Hypergraph.zmodThreeSqChar_mem_orthogonalAnnihilator_iff`,
    `Hypergraph.zmodThreeSq_orthogonalAnnihilator_eq`,
    `Hypergraph.zmodThreeSq_card_orthogonalAnnihilator`, `Hypergraph.exThreeDirectSum_fourier`,
    `Hypergraph.exThreeDirectSum_linearSubst`,
    `Hypergraph.exThreeDirectSum_linearSubst_explicit`, `Hypergraph.exThreeDirectSum_isDirectSum`.
-/

@[expose] public section

open scoped BigOperators ComplexConjugate Matrix

namespace Papers.arxiv_2610_28177

/-! ### Section 1: Fourier Decomposition of `kCay` Hypergraph Polynomials -/

namespace Hypergraph

section FourierDecomposition

private lemma range_kCay_eq_iff {α : Type*} {k : ℕ} {g₁ g₂ : Fin k → α} :
    (Set.range fun i : Fin k ↦ (i, g₁ i)) = (Set.range fun i : Fin k ↦ (i, g₂ i)) ↔
      g₁ = g₂ := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : (i, g₁ i) ∈ Set.range fun j : Fin k ↦ (j, g₂ j) := h ▸ Set.mem_range_self i
  obtain ⟨j, hj⟩ := hmem
  have hij : j = i := congrArg Prod.fst hj
  subst hij
  exact (congrArg Prod.snd hj).symm

/-- Indicator-sum expansion of the hypergraph polynomial `poly R (kCay G S k)` over `Fin k → G`. -/
theorem poly_kCay_eq_sum_ite {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) (R : Type*) [CommSemiring R] :
    poly R (kCay G S k) =
      ∑ g : Fin k → G,
        by classical exact
          if (∑ i : Fin k, g i) ∈ S then ∏ i : Fin k, MvPolynomial.X (i, g i) else 0 := by
  classical
  rw [poly_def]
  let edgeFinsetOf : (Fin k → G) → Finset (Fin k × G) :=
    fun g ↦ Finset.univ.image fun i : Fin k ↦ (i, g i)
  have hcoe (g : Fin k → G) :
      (edgeFinsetOf g : Set (Fin k × G)) = Set.range fun i : Fin k ↦ (i, g i) := by
    ext x
    simp [edgeFinsetOf]
  have hedge_iff (g : Fin k → G) :
      edgeFinsetOf g ∈ (kCay G S k).edgeFinset ↔ (∑ i : Fin k, g i) ∈ S := by
    rw [Hypergraph.mem_edgeFinset, mem_kCay_edgeSet_iff, hcoe]
    refine ⟨fun ⟨g', hg'S, hEq⟩ ↦ ?_, fun hgS ↦ ⟨g, hgS, rfl⟩⟩
    have hgg' : g = g' := range_kCay_eq_iff.mp hEq
    rwa [hgg']
  symm
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun g _ ↦ edgeFinsetOf g)
    (fun g hg ↦ (hedge_iff g).mpr (Finset.mem_filter.mp hg).2)
    (fun g₁ _ g₂ _ hEq ↦ range_kCay_eq_iff.mp (by
      rw [← hcoe g₁, ← hcoe g₂, hEq]))
    (fun e he ↦ by
      obtain ⟨g, hgS, hg_eq⟩ := mem_kCay_edgeSet_iff.mp (Hypergraph.mem_edgeFinset.mp he)
      exact ⟨g, Finset.mem_filter.mpr ⟨Finset.mem_univ g, hgS⟩,
        Finset.coe_injective (by rw [hcoe, hg_eq])⟩)
    (fun g _ ↦ (Finset.prod_image fun i _ j _ hij ↦ congrArg Prod.fst hij).symm)

/-- Fourier decomposition of `poly ℂ (kCay G S k)` in terms of the character linear forms
`AddChar.kCayLinearForm i χ` summed over `χ ∈ S.orthogonalAnnihilator`. -/
theorem poly_kCay_eq_fourier_linearForm {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) :
    poly ℂ (kCay G S k) =
      ((Nat.card S : ℂ) / (Fintype.card G : ℂ)) •
        ∑ χ ∈ (by classical exact Finset.univ.filter (· ∈ S.orthogonalAnnihilator)),
          ∏ i : Fin k, AddChar.kCayLinearForm i χ := by
  classical
  rw [poly_kCay_eq_sum_ite]
  let ann : Finset (AddChar G ℂ) := Finset.univ.filter (· ∈ S.orthogonalAnnihilator)
  have hterm : ∀ g : Fin k → G,
      (if (∑ i : Fin k, g i) ∈ S then ∏ i : Fin k, MvPolynomial.X (R := ℂ) (i, g i) else 0) =
        ((Nat.card S : ℂ) / (Fintype.card G : ℂ)) •
          ∑ χ ∈ ann, ∏ i : Fin k, (MvPolynomial.C (χ (g i)) * MvPolynomial.X (i, g i)) := by
    intro g
    have hite :
        (if (∑ i : Fin k, g i) ∈ S then ∏ i : Fin k, MvPolynomial.X (R := ℂ) (i, g i) else 0) =
          MvPolynomial.C (if (∑ i : Fin k, g i) ∈ S then (1 : ℂ) else 0) *
            ∏ i : Fin k, MvPolynomial.X (i, g i) := by
      split_ifs <;> simp
    rw [hite, AddSubgroup.ite_sum_mem_eq_fourier_prod S g, map_mul, mul_assoc,
      ← MvPolynomial.smul_eq_C_mul, map_sum (MvPolynomial.C : ℂ →+* _), Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun χ _ ↦ ?_
    rw [map_prod, ← Finset.prod_mul_distrib]
  simp_rw [hterm, ← Finset.smul_sum]
  rw [Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun χ _ ↦ ?_
  have hprod := (Fintype.prod_sum fun (i : Fin k) (g : G) ↦
    MvPolynomial.C (χ g) * MvPolynomial.X (i, g)).symm
  rw [hprod]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [AddChar.kCayLinearForm_def]

end FourierDecomposition

end Hypergraph

/-! ### Section 2: Normalized Fourier Coordinates and Direct-Sum Decomposition -/

namespace AddChar

section LinearFormSubst

/-- Under the inverse normalized Fourier coordinate substitution
`MvPolynomial.rectLinearSubst (normalizedFourierBlock G k)ᴴ`, each character linear form
`kCayLinearForm i χ` transforms to `√|G| * X (i, χ)`. -/
theorem linearSubst_conjTranspose_kCayLinearForm {G : Type*} [AddCommGroup G] [Fintype G]
    {k : ℕ} (i : Fin k) (χ : AddChar G ℂ) :
    MvPolynomial.rectLinearSubst (normalizedFourierBlock G k)ᴴ (kCayLinearForm i χ) =
      MvPolynomial.C (((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ)) * MvPolynomial.X (i, χ) := by
  classical
  rw [kCayLinearForm_def, map_sum]
  have hstep (g : G) :
      MvPolynomial.rectLinearSubst (normalizedFourierBlock G k)ᴴ
          (MvPolynomial.C (χ g) * MvPolynomial.X (i, g)) =
        ∑ ψ : AddChar G ℂ,
          MvPolynomial.C ((((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (χ g * star (ψ g))) *
            MvPolynomial.X (i, ψ) := by
    rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.rectLinearSubst_X, Fintype.sum_prod_type, Finset.sum_eq_single i]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [Matrix.conjTranspose_apply, normalizedFourierBlock_apply, ite_eq_left rfl,
        normalizedFourierMatrix_apply, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def, ← mul_assoc, ← map_mul]
      congr 2
      ring
    · intro j _ hji
      refine Finset.sum_eq_zero fun ψ _ ↦ ?_
      rw [Matrix.conjTranspose_apply, normalizedFourierBlock_apply, ite_eq_right hji,
        star_zero, map_zero, zero_mul]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hstep]
  rw [Finset.sum_comm, Finset.sum_eq_single χ]
  · simp_rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum]
    have horth := fourierInnerProd_self_eq χ χ
    rw [fourierInnerProd_def, ite_eq_left rfl] at horth
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum : ∑ g : G, χ g * star (χ g) = (Fintype.card G : ℂ) := by
      calc ∑ g : G, χ g * star (χ g)
          = (Fintype.card G : ℂ) * ((Fintype.card G : ℂ)⁻¹ * ∑ g : G, χ g * star (χ g)) := by
              rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul]
        _ = (Fintype.card G : ℂ) := by rw [horth, mul_one]
    have hsqrt_pos : (0 : ℝ) < Real.sqrt (Fintype.card G : ℝ) :=
      Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
    have hreal :
        (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Fintype.card G : ℝ) =
          Real.sqrt (Fintype.card G : ℝ) := by
      calc (Real.sqrt (Fintype.card G : ℝ))⁻¹ * (Fintype.card G : ℝ)
          = (Real.sqrt (Fintype.card G : ℝ))⁻¹ *
              (Real.sqrt (Fintype.card G : ℝ) * Real.sqrt (Fintype.card G : ℝ)) := by
              rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]
        _ = Real.sqrt (Fintype.card G : ℝ) := by
              rw [← mul_assoc, inv_mul_cancel₀ hsqrt_pos.ne', one_mul]
    rw [hsum]
    have hcast :
        (((Real.sqrt (Fintype.card G : ℝ))⁻¹ : ℝ) : ℂ) * (Fintype.card G : ℂ) =
          ((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) := by
      exact_mod_cast hreal
    rw [hcast]
  · intro ψ _ hψχ
    simp_rw [← Finset.sum_mul, ← map_sum, ← Finset.mul_sum]
    have horth := fourierInnerProd_self_eq χ ψ
    rw [fourierInnerProd_def, ite_eq_right hψχ.symm] at horth
    have hcard : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsum0 : ∑ g : G, χ g * star (ψ g) = 0 := by
      have hmul := congrArg ((Fintype.card G : ℂ) * ·) horth
      rw [← mul_assoc, mul_inv_cancel₀ hcard, one_mul, mul_zero] at hmul
      exact hmul
    rw [hsum0, mul_zero, map_zero, zero_mul]
  · intro hχ; exact (hχ (Finset.mem_univ χ)).elim

end LinearFormSubst

end AddChar

namespace Hypergraph

section DirectSum

private lemma fourierScale_mul_pow_sqrt {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) :
    ((Nat.card S : ℂ) / (Fintype.card G : ℂ)) *
        (((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) ^ k) =
      (((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) := by
  have hq : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hreal :
      ((Nat.card S : ℝ) / (Fintype.card G : ℝ)) * (Real.sqrt (Fintype.card G : ℝ)) ^ k =
        (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) := by
    calc ((Nat.card S : ℝ) / (Fintype.card G : ℝ)) * (Real.sqrt (Fintype.card G : ℝ)) ^ k
        = (Nat.card S : ℝ) *
            ((Fintype.card G : ℝ)⁻¹ * ((Fintype.card G : ℝ) ^ ((1 : ℝ) / 2)) ^ (k : ℝ)) := by
            rw [div_eq_mul_inv, mul_assoc, Real.sqrt_eq_rpow, Real.rpow_natCast]
      _ = (Nat.card S : ℝ) *
            ((Fintype.card G : ℝ) ^ (-1 : ℝ) * (Fintype.card G : ℝ) ^ ((k : ℝ) / 2)) := by
            rw [Real.rpow_neg_one, ← Real.rpow_mul hq.le]
            congr 3
            ring
      _ = (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) := by
            rw [← Real.rpow_add hq]
            congr 2
            ring
  have hcast := congrArg ((↑) : ℝ → ℂ) hreal
  simpa using hcast

/-- For `2 ≤ k`, the normalized Fourier scaling constant `|S| * |G|^((k - 2) / 2)` equals
`|S| * (√|G|)^(k - 2)`. -/
theorem fourierScale_eq_sqrt_pow {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 2 ≤ k) :
    (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) =
      (Nat.card S : ℝ) * (Real.sqrt (Fintype.card G : ℝ)) ^ (k - 2) := by
  have hq : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((Fintype.card G : ℝ) ^ ((1 : ℝ) / 2)) (k - 2),
    ← Real.rpow_mul hq, Nat.cast_sub hk]
  congr 2
  push_cast
  ring

private lemma fourierScale_pos {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) :
    (0 : ℝ) < (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) := by
  have hS : 0 < Nat.card S := Nat.card_pos
  have hG : (0 : ℝ) < (Fintype.card G : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  exact mul_pos (Nat.cast_pos.mpr hS) (Real.rpow_pos_of_pos hG _)

/-- Explicit sum form of the normalized Fourier coordinate transformation of `poly ℂ (kCay G S k)`:
`rectLinearSubst (normalizedFourierBlock G k)ᴴ (poly ℂ (kCay G S k))` equals
`c • ∑ χ ∈ S^\perp, ∏ i, X (i, χ)` with `c = |S| * |G|^((k - 2) / 2)`. -/
theorem linearSubst_poly_kCay_eq_sum {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) :
    MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock G k)ᴴ (poly ℂ (kCay G S k)) =
      MvPolynomial.C (((Nat.card S : ℝ) *
          (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
        ∑ χ ∈ (by classical exact Finset.univ.filter (· ∈ S.orthogonalAnnihilator)),
          ∏ i : Fin k, MvPolynomial.X (i, χ) := by
  classical
  rw [poly_kCay_eq_fourier_linearForm S k, MvPolynomial.smul_eq_C_mul, map_mul,
    MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_sum]
  have hprod : ∀ χ : AddChar G ℂ,
      MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock G k)ᴴ
          (∏ i : Fin k, AddChar.kCayLinearForm i χ) =
        MvPolynomial.C (((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) ^ k) *
          ∏ i : Fin k, MvPolynomial.X (i, χ) := fun χ ↦ by
    rw [map_prod]
    simp_rw [AddChar.linearSubst_conjTranspose_kCayLinearForm]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin, map_pow]
  have h_ite : (∑ χ ∈ Finset.univ.filter (· ∈ S.orthogonalAnnihilator),
      MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock G k)ᴴ
        (∏ i : Fin k, AddChar.kCayLinearForm i χ)) =
      MvPolynomial.C (((Real.sqrt (Fintype.card G : ℝ) : ℝ) : ℂ) ^ k) *
        ∑ χ ∈ Finset.univ.filter (· ∈ S.orthogonalAnnihilator),
          ∏ i : Fin k, MvPolynomial.X (i, χ) := by
    simp_rw [hprod, ← Finset.mul_sum]
  rw [h_ite, ← mul_assoc, ← map_mul, fourierScale_mul_pow_sqrt S k]

/-- Normalized Fourier coordinate transformation of `poly ℂ (kCay G S k)` (`1 ≤ k`):
`rectLinearSubst (normalizedFourierBlock G k)ᴴ (poly ℂ (kCay G S k))` equals
`C c * poly ℂ (kCayFourier G S k)` with `c = |S| * |G|^((k - 2) / 2)`. -/
theorem linearSubst_poly_kCay {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 1 ≤ k) :
    MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock G k)ᴴ (poly ℂ (kCay G S k)) =
      MvPolynomial.C (((Nat.card S : ℝ) *
          (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ) *
        poly ℂ (kCayFourier G S k) := by
  rw [linearSubst_poly_kCay_eq_sum S k, poly_kCayFourier G S hk ℂ]

/-- Square-root exponent form of `Hypergraph.linearSubst_poly_kCay` for `2 ≤ k`:
`rectLinearSubst (normalizedFourierBlock G k)ᴴ (poly ℂ (kCay G S k)) = C (|S| * (√|G|)^(k - 2))`
times `poly ℂ (kCayFourier G S k)`. -/
theorem linearSubst_poly_kCay_sqrt {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 2 ≤ k) :
    MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock G k)ᴴ (poly ℂ (kCay G S k)) =
      MvPolynomial.C (((Nat.card S : ℝ) *
          (Real.sqrt (Fintype.card G : ℝ)) ^ (k - 2) : ℝ) : ℂ) *
        poly ℂ (kCayFourier G S k) := by
  rw [← fourierScale_eq_sqrt_pow S hk]
  exact linearSubst_poly_kCay S (by omega)

private lemma prod_X_eq_monomial {V K : Type*} [CommSemiring K] {k : ℕ} (f : Fin k → V) :
    (∏ j : Fin k, MvPolynomial.X (R := K) (f j)) =
      MvPolynomial.monomial (∑ j : Fin k, Finsupp.single (f j) 1) (1 : K) := by
  have h : ∀ s : Finset (Fin k),
      (∏ j ∈ s, MvPolynomial.X (R := K) (f j)) =
        MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (f j) 1) (1 : K) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  exact h Finset.univ

private lemma degreeTuple_apply {G : Type*} [AddCommGroup G] {k : ℕ} (χ : AddChar G ℂ)
    (i : Fin k) (ψ : AddChar G ℂ) [DecidableEq (AddChar G ℂ)] :
    (∑ j : Fin k, Finsupp.single (j, χ) (1 : ℕ)) (i, ψ) = if χ = ψ then 1 else 0 := by
  classical
  rw [Finsupp.finsetSum_apply, Finset.sum_eq_single i]
  · simp only [Finsupp.single_apply, Prod.mk.injEq, true_and]
  · intro j _ hji
    simp [hji.symm]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- A normalized Fourier variable `(i, χ)` occurs in
`MvPolynomial.rectLinearSubst (normalizedFourierBlock G k)ᴴ (poly ℂ (kCay G S k))` if and only if
`χ ∈ S.orthogonalAnnihilator`. -/
theorem vars_linearSubst_poly_kCay {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (i : Fin k) (χ : AddChar G ℂ) :
    ((i, χ) : Fin k × AddChar G ℂ) ∈
        (MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock G k)ᴴ
          (poly ℂ (kCay G S k))).vars ↔
      χ ∈ S.orthogonalAnnihilator := by
  classical
  rw [linearSubst_poly_kCay_eq_sum S k]
  set c : ℝ := (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fourierScale_pos S k).ne'
  set d : AddChar G ℂ → (Fin k × AddChar G ℂ) →₀ ℕ :=
    fun ψ ↦ ∑ j : Fin k, Finsupp.single (j, ψ) 1
  set ann : Finset (AddChar G ℂ) := Finset.univ.filter (· ∈ S.orthogonalAnnihilator)
  have hd_inj : Function.Injective d := fun ψ₁ ψ₂ h ↦ by
    have hv := DFunLike.congr_fun h (i, ψ₁)
    rw [degreeTuple_apply ψ₁ i ψ₁, degreeTuple_apply ψ₂ i ψ₁, ite_eq_left rfl] at hv
    by_contra hne
    rw [ite_eq_right (Ne.symm hne)] at hv
    exact one_ne_zero hv
  have hpoly :
      MvPolynomial.C (c : ℂ) * ∑ ψ ∈ ann, ∏ j : Fin k, MvPolynomial.X (j, ψ) =
        ∑ ψ ∈ ann, MvPolynomial.monomial (d ψ) (c : ℂ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    rw [prod_X_eq_monomial (fun j : Fin k ↦ (j, ψ)), MvPolynomial.C_mul_monomial, mul_one]
  rw [hpoly, MvPolynomial.mem_vars_iff_mem_support]
  constructor
  · rintro ⟨u, hu_supp, hiu⟩
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum] at hu_supp
    have hex : ∃ ψ ∈ ann, (MvPolynomial.monomial (d ψ) (c : ℂ)).coeff u ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hu_supp (Finset.sum_eq_zero hnone)
    obtain ⟨ψ, hψ, hcoeff⟩ := hex
    rw [MvPolynomial.coeff_monomial] at hcoeff
    have hu_eq : d ψ = u := by
      by_contra hne
      exact hcoeff (ite_eq_right hne)
    rw [← hu_eq, Finsupp.mem_support_iff, degreeTuple_apply ψ i χ] at hiu
    have hEq : ψ = χ := by
      by_contra hne
      exact hiu (ite_eq_right hne)
    subst hEq
    exact (Finset.mem_filter.mp hψ).2
  · intro hχ
    refine ⟨d χ, ?_, ?_⟩
    · rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_sum,
        Finset.sum_eq_single χ]
      · simp [hc_ne]
      · intro ψ _ hψχ
        rw [MvPolynomial.coeff_monomial, ite_eq_right (hd_inj.ne hψχ)]
      · intro hnot
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ χ, hχ⟩) hnot
    · rw [Finsupp.mem_support_iff, degreeTuple_apply χ i χ, ite_eq_left rfl]
      exact one_ne_zero

/-- Variables `(i, χ)` with `χ ∉ S.orthogonalAnnihilator` do not occur in the normalized Fourier
coordinate polynomial
`MvPolynomial.rectLinearSubst (normalizedFourierBlock G k)ᴴ (poly ℂ (kCay G S k))`. -/
theorem notMem_vars_linearSubst_poly_kCay {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (i : Fin k) {χ : AddChar G ℂ}
    (hχ : χ ∉ S.orthogonalAnnihilator) :
    ((i, χ) : Fin k × AddChar G ℂ) ∉
      (MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock G k)ᴴ
        (poly ℂ (kCay G S k))).vars :=
  mt (vars_linearSubst_poly_kCay S i χ).mp hχ

private lemma linearSubst_submatrix_id_eq_rename {σ τ R : Type*} [Fintype σ] [Fintype τ]
    [CommSemiring R] (A : Matrix σ τ R) (e : σ ≃ τ) (f : MvPolynomial σ R) :
    MvPolynomial.linearSubst (A.submatrix id e) f =
      MvPolynomial.rename e.symm (MvPolynomial.rectLinearSubst A f) := by
  have hcomp :
      MvPolynomial.linearSubst (A.submatrix id e) =
        (MvPolynomial.rename (R := R) e.symm).comp (MvPolynomial.rectLinearSubst A) := by
    refine MvPolynomial.algHom_ext fun i ↦ ?_
    simp only [AlgHom.comp_apply, MvPolynomial.linearSubst_X, MvPolynomial.rectLinearSubst_X,
      Matrix.submatrix_apply, id_eq, map_sum, map_mul, MvPolynomial.algHom_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.rename_X]
    exact Fintype.sum_equiv e
      (fun j ↦ MvPolynomial.C (A i (e j)) * MvPolynomial.X j)
      (fun y ↦ MvPolynomial.C (A i y) * MvPolynomial.X (e.symm y))
      fun j ↦ by simp
  exact DFunLike.congr_fun hcomp f

/-- When `3 ≤ k` and `2 ≤ S.index`, `poly ℂ (kCay G S k)` is a direct sum over `ℂ`. -/
theorem kCay_poly_isDirectSum {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) (hidx : 2 ≤ S.index) :
    MvPolynomial.IsDirectSum (poly ℂ (kCay G S k)) := by
  classical
  let eG : G ≃ AddChar G ℂ := Fintype.equivOfCardEq AddChar.card_eq.symm
  let e : (Fin k × G) ≃ (Fin k × AddChar G ℂ) := Equiv.prodCongr (Equiv.refl (Fin k)) eG
  let M : Matrix (Fin k × G) (Fin k × G) ℂ :=
    (AddChar.normalizedFourierBlock G k)ᴴ.submatrix id e
  have hM_bij : Function.Bijective M.mulVec := by
    have hmul :
        M.mulVec =
          (AddChar.normalizedFourierBlock G k)ᴴ.mulVec ∘ fun v x ↦ v (e.symm x) := by
      funext v i
      simp only [Matrix.mulVec, dotProduct, Function.comp_apply, M, Matrix.submatrix_apply, id_eq]
      exact Fintype.sum_equiv e
        (fun j ↦ (AddChar.normalizedFourierBlock G k)ᴴ i (e j) * v j)
        (fun y ↦ (AddChar.normalizedFourierBlock G k)ᴴ i y * v (e.symm y))
        fun j ↦ by simp
    have hpre : Function.Bijective (fun (v : Fin k × G → ℂ) (x : Fin k × AddChar G ℂ) ↦
        v (e.symm x)) := by
      refine Function.bijective_iff_has_inverse.mpr ⟨fun w y ↦ w (e y), ?_, ?_⟩
      · intro v; funext y; simp
      · intro w; funext x; simp
    rw [hmul]
    exact (AddChar.bijective_mulVec_conjTranspose_normalizedFourierBlock G k).comp hpre
  let ann : Finset (AddChar G ℂ) := Finset.univ.filter (· ∈ S.orthogonalAnnihilator)
  let t : ℕ := ann.card
  have ht : 2 ≤ t := by
    simpa [t, ann, AddSubgroup.card_filter_orthogonalAnnihilator_eq_index S] using hidx
  let eAnn : Fin t ≃ ann := (Finset.equivFin ann).symm
  let c : ℝ := (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (fourierScale_pos S k).ne'
  let g : Fin t → MvPolynomial (Fin k × G) ℂ :=
    fun a ↦ MvPolynomial.C (c : ℂ) * ∏ i : Fin k, MvPolynomial.X (i, eG.symm (eAnn a).1)
  have hg_mon : ∀ a : Fin t,
      g a = MvPolynomial.monomial
        (∑ i : Fin k, Finsupp.single (i, eG.symm (eAnn a).1) 1) (c : ℂ) := fun a ↦ by
    dsimp only [g]
    rw [prod_X_eq_monomial (fun i : Fin k ↦ (i, eG.symm (eAnn a).1)),
      MvPolynomial.C_mul_monomial, mul_one]
  refine ⟨k, hk, Or.inl ringChar.eq_zero, IsUniform.poly_isHomogeneous ℂ (kCay_isUniform G S k),
    M, hM_bij, t, g, ht, ?_, ?_, ?_⟩
  · intro a
    refine ⟨?_, ?_⟩
    · rw [hg_mon a]
      intro h0
      have hcoeff := congrArg (fun p : MvPolynomial (Fin k × G) ℂ ↦
        p.coeff (∑ i : Fin k, Finsupp.single (i, eG.symm (eAnn a).1) 1)) h0
      simp only [MvPolynomial.coeff_monomial, ↓reduceIte, AddMonoidAlgebra.coeff_zero] at hcoeff
      exact hc_ne hcoeff
    · dsimp only [g]
      have hprod :
          (∏ i : Fin k, MvPolynomial.X (R := ℂ) (i, eG.symm (eAnn a).1)).IsHomogeneous
            (∑ _i : Fin k, 1) :=
        MvPolynomial.IsHomogeneous.prod Finset.univ
          (fun i ↦ MvPolynomial.X (R := ℂ) (i, eG.symm (eAnn a).1)) (fun _ ↦ 1)
          fun _ _ ↦ MvPolynomial.isHomogeneous_X ℂ _
      have hcard : ∑ _i : Fin k, 1 = k := by simp
      rw [hcard] at hprod
      exact hprod.C_mul (c : ℂ)
  · intro a b hab
    rw [hg_mon a, hg_mon b, MvPolynomial.vars_monomial hc_ne, MvPolynomial.vars_monomial hc_ne,
      Finset.disjoint_left]
    intro v hva hvb
    rw [Finsupp.mem_support_iff, Finsupp.finsetSum_apply] at hva hvb
    have hva_snd : v.2 = eG.symm (eAnn a).1 := by
      by_contra hne
      refine hva (Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [Finsupp.single_apply, ite_eq_right (fun h ↦ hne (congrArg Prod.snd h).symm)]
    have hvb_snd : v.2 = eG.symm (eAnn b).1 := by
      by_contra hne
      refine hvb (Finset.sum_eq_zero fun j _ ↦ ?_)
      rw [Finsupp.single_apply, ite_eq_right (fun h ↦ hne (congrArg Prod.snd h).symm)]
    have heq : (eAnn a).1 = (eAnn b).1 := eG.symm.injective (hva_snd.symm.trans hvb_snd)
    exact hab (eAnn.injective (Subtype.ext heq))
  · rw [linearSubst_submatrix_id_eq_rename, linearSubst_poly_kCay_eq_sum S k, map_mul,
      MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_sum, Finset.mul_sum]
    have he_symm : ∀ (i : Fin k) (χ : AddChar G ℂ), e.symm (i, χ) = (i, eG.symm χ) :=
      fun _ _ ↦ rfl
    have hsum :
        (∑ χ ∈ ann, MvPolynomial.C (c : ℂ) *
            MvPolynomial.rename (R := ℂ) e.symm (∏ i : Fin k, MvPolynomial.X (i, χ))) =
          ∑ χ : ann, MvPolynomial.C (c : ℂ) *
            ∏ i : Fin k, MvPolynomial.X (i, eG.symm χ.1) := by
      rw [← Finset.sum_coe_sort ann]
      refine Finset.sum_congr rfl fun χ _ ↦ ?_
      rw [map_prod]
      simp_rw [MvPolynomial.rename_X, he_symm]
    rw [hsum, ← Equiv.sum_comp eAnn]

end DirectSum

/-! ### Section 3: Fourier Representation of the Adjacency Tensor -/

section AdjacencyTensor

/-- For `1 ≤ k`, the all-mode matrix product of `((kCay G S k).adjTensor k).toComplex` by
`P.map star` (where `P = AddChar.normalizedFourierBlock G k`) equals
`c • ((kCayFourier G S k).adjTensor k).toComplex` with `c = |S| * |G|^((k - 2) / 2)`. -/
theorem allModeMatrixProd_conj_adjTensor_kCay_of_one_le {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 1 ≤ k) :
    ((((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) •
        ((kCayFourier G S k).adjTensor k).toComplex =
      Hypermatrix.allModeMatrixProd
        ((AddChar.normalizedFourierBlock G k).map star)
        ((kCay G S k).adjTensor k).toComplex := by
  let c : ℝ := (Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2)
  let P : Matrix (Fin k × AddChar G ℂ) (Fin k × G) ℂ := AddChar.normalizedFourierBlock G k
  have hsymm_lhs :
      ((c : ℂ) • ((kCayFourier G S k).adjTensor k).toComplex).IsSymmetric := by
    refine Hypermatrix.IsSymmetric.smul (c : ℂ) fun σ m ↦ ?_
    simp only [Hypermatrix.toComplex_apply]
    exact congrArg ((↑) : ℝ → ℂ) ((kCayFourier G S k).isSymmetric_adjTensor k σ m)
  have hsymm_rhs :
      (Hypermatrix.allModeMatrixProd (P.map star)
        ((kCay G S k).adjTensor k).toComplex).IsSymmetric := by
    refine Hypermatrix.IsSymmetric.allModeMatrixProd (P.map star) fun σ m ↦ ?_
    simp only [Hypermatrix.toComplex_apply]
    exact congrArg ((↑) : ℝ → ℂ) ((kCay G S k).isSymmetric_adjTensor k σ m)
  refine Hypermatrix.eq_of_isSymmetric_of_eval_eq hsymm_lhs hsymm_rhs fun y ↦ ?_
  rw [Hypermatrix.eval_smul_left, eval_adjTensor_toComplex hk (kCayFourier_isUniform G S k),
    Hypermatrix.eval_allModeMatrixProd_map_star,
    eval_adjTensor_toComplex hk (kCay_isUniform G S k), ← MvPolynomial.eval_rectLinearSubst,
    linearSubst_poly_kCay S hk, MvPolynomial.eval_mul, MvPolynomial.eval_C]
  ring

/-- For `3 ≤ k`, the all-mode matrix product of `((kCay G S k).adjTensor k).toComplex` by
`P.map star` (where `P = AddChar.normalizedFourierBlock G k`) equals
`c • ((kCayFourier G S k).adjTensor k).toComplex` with `c = |S| * |G|^((k - 2) / 2)`. -/
theorem allModeMatrixProd_conj_adjTensor_kCay {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) :
    ((((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) •
        ((kCayFourier G S k).adjTensor k).toComplex =
      Hypermatrix.allModeMatrixProd
        ((AddChar.normalizedFourierBlock G k).map star)
        ((kCay G S k).adjTensor k).toComplex :=
  allModeMatrixProd_conj_adjTensor_kCay_of_one_le S (by omega)

/-- For `1 ≤ k`, the all-mode matrix product of `((kCay G S k).adjTensor k).toComplex` by
`P = AddChar.normalizedFourierBlock G k` equals
`c • ((kCayFourier G S k).adjTensor k).toComplex` with `c = |S| * |G|^((k - 2) / 2)`. -/
theorem allModeMatrixProd_adjTensor_kCay_of_one_le {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 1 ≤ k) :
    ((((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) •
        ((kCayFourier G S k).adjTensor k).toComplex =
      Hypermatrix.allModeMatrixProd
        (AddChar.normalizedFourierBlock G k)
        ((kCay G S k).adjTensor k).toComplex := by
  have h := allModeMatrixProd_conj_adjTensor_kCay_of_one_le S hk
  funext i
  have hi := congrArg (starRingEnd ℂ) (congrFun h i)
  simp only [Pi.smul_apply, smul_eq_mul, Hypermatrix.toComplex_apply, map_mul,
    Complex.conj_ofReal, Hypermatrix.allModeMatrixProd_apply, map_sum, map_prod,
    Matrix.map_apply] at hi
  have hstar : ∀ (l : Fin k) (j : Fin k → Fin k × G),
      (starRingEnd ℂ) (star (AddChar.normalizedFourierBlock G k (i l) (j l))) =
        AddChar.normalizedFourierBlock G k (i l) (j l) := fun l j ↦ by
    rw [Complex.star_def, Complex.conj_conj]
  simpa [hstar, Hypermatrix.allModeMatrixProd_apply, Hypermatrix.toComplex_apply] using hi

/-- For `3 ≤ k`, the all-mode matrix product of `((kCay G S k).adjTensor k).toComplex` by
`P = AddChar.normalizedFourierBlock G k` equals
`c • ((kCayFourier G S k).adjTensor k).toComplex` with `c = |S| * |G|^((k - 2) / 2)`. -/
theorem allModeMatrixProd_adjTensor_kCay {G : Type*} [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 3 ≤ k) :
    ((((Nat.card S : ℝ) * (Fintype.card G : ℝ) ^ (((k : ℝ) - 2) / 2) : ℝ) : ℂ)) •
        ((kCayFourier G S k).adjTensor k).toComplex =
      Hypermatrix.allModeMatrixProd
        (AddChar.normalizedFourierBlock G k)
        ((kCay G S k).adjTensor k).toComplex :=
  allModeMatrixProd_adjTensor_kCay_of_one_le S (by omega)

end AdjacencyTensor

/-! ### Section 4: Explicit Worked Example on $\mathbb{Z}_3 \times \mathbb{Z}_3$ -/

section ZModThreeSqExample

/-- Cardinality of `ZMod 3 × ZMod 3` is `9`. -/
theorem zmodThreeSq_card : Fintype.card (ZMod 3 × ZMod 3) = 9 := by
  rw [Fintype.card_prod, ZMod.card]

private lemma mem_zmultiples_one_zero_iff (s : ZMod 3 × ZMod 3) :
    s ∈ AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3) ↔ s.2 = 0 := by
  constructor
  · rintro ⟨n, rfl⟩
    simp
  · intro hs2
    refine ⟨(s.1.val : ℤ), ?_⟩
    ext
    · simp
    · simp [hs2]

/-- Cardinality of the subgroup `AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)` is `3`. -/
theorem zmodThreeSq_subgroup_card :
    Nat.card (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) = 3 := by
  let e : ZMod 3 ≃ AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3) :=
    { toFun := fun u ↦ ⟨(u, 0), (mem_zmultiples_one_zero_iff (u, 0)).mpr rfl⟩
      invFun := fun s ↦ s.1.1
      left_inv := fun _ ↦ rfl
      right_inv := fun s ↦
        Subtype.ext (Prod.ext rfl ((mem_zmultiples_one_zero_iff s.1).mp s.2).symm) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, ZMod.card]

/-- Index of `AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)` in `ZMod 3 × ZMod 3` is `3`. -/
theorem zmodThreeSq_subgroup_index :
    (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)).index = 3 := by
  have hmul := AddSubgroup.index_mul_card (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3))
  rw [zmodThreeSq_subgroup_card, Nat.card_eq_fintype_card, zmodThreeSq_card] at hmul
  omega

/-- The primitive third root of unity $\omega = e^{2\pi i / 3}$. -/
noncomputable def zmodThreeOmega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Definitional formula for `Hypergraph.zmodThreeOmega`. -/
theorem zmodThreeOmega_def :
    zmodThreeOmega = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl

private lemma zmodThreeOmega_pow_three : zmodThreeOmega ^ 3 = 1 := by
  rw [zmodThreeOmega_def, ← Complex.exp_nat_mul]
  have harg : ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I := by
    push_cast
    ring
  rw [harg, Complex.exp_two_pi_mul_I]

private lemma zmodThreeOmega_pow_ne_one {n : ℕ} (hn : n = 1 ∨ n = 2) :
    zmodThreeOmega ^ n ≠ 1 := by
  intro h
  rw [zmodThreeOmega_def, ← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h
  rcases h with ⟨k, hk⟩
  have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hmul :
      (n : ℂ) * (2 * Real.pi * Complex.I / 3) =
        ((n : ℂ) / 3) * (2 * Real.pi * Complex.I) := by ring
  rw [hmul] at hk
  have hdiv := mul_right_cancel₀ hpi hk
  have hre := congrArg Complex.re hdiv
  simp only [Complex.div_ofNat_re, Complex.natCast_re, Complex.intCast_re] at hre
  have hz : (n : ℝ) = 3 * (k : ℝ) := by linarith
  have hz_int : (n : ℤ) = 3 * k := by exact_mod_cast hz
  rcases hn with rfl | rfl <;> omega

private lemma zmodThreeOmega_pow_val_add (a b : ZMod 3) :
    zmodThreeOmega ^ (a + b).val = zmodThreeOmega ^ a.val * zmodThreeOmega ^ b.val := by
  have mod3 (n : ℕ) : zmodThreeOmega ^ n = zmodThreeOmega ^ (n % 3) := by
    conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, zmodThreeOmega_pow_three, one_pow,
      one_mul]
  rw [← pow_add, ZMod.val_add, ← mod3]

/-- The additive character $\chi_{(\alpha,\beta)}(u, v) = \omega^{\alpha u + \beta v}$ on
`ZMod 3 × ZMod 3`. -/
noncomputable def zmodThreeSqChar (α β : ZMod 3) : AddChar (ZMod 3 × ZMod 3) ℂ where
  toFun g := zmodThreeOmega ^ (α * g.1 + β * g.2).val
  map_zero_eq_one' := by simp
  map_add_eq_mul' g₁ g₂ := by
    have hadd :
        α * (g₁ + g₂).1 + β * (g₁ + g₂).2 =
          (α * g₁.1 + β * g₁.2) + (α * g₂.1 + β * g₂.2) := by
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    rw [hadd, zmodThreeOmega_pow_val_add]

/-- Definitional formula for `Hypergraph.zmodThreeSqChar`. -/
theorem zmodThreeSqChar_def (α β : ZMod 3) :
    (zmodThreeSqChar α β : (ZMod 3 × ZMod 3) → ℂ) =
      fun g ↦ zmodThreeOmega ^ (α * g.1 + β * g.2).val := rfl

/-- Pointwise evaluation formula for `Hypergraph.zmodThreeSqChar`. -/
@[simp, grind =]
theorem zmodThreeSqChar_apply (α β : ZMod 3) (g : ZMod 3 × ZMod 3) :
    zmodThreeSqChar α β g = zmodThreeOmega ^ (α * g.1 + β * g.2).val := rfl

private lemma zmodThree_eq_zero_or_one_or_two (a : ZMod 3) : a = 0 ∨ a = 1 ∨ a = 2 := by
  revert a; decide

private lemma zmodThreeOmega_pow_val_eq_one_iff (a : ZMod 3) :
    zmodThreeOmega ^ a.val = 1 ↔ a = 0 := by
  rcases zmodThree_eq_zero_or_one_or_two a with rfl | rfl | rfl
  · simp
  · refine ⟨fun h ↦ absurd h (zmodThreeOmega_pow_ne_one (Or.inl rfl)), fun h ↦ absurd h (by decide)⟩
  · refine ⟨fun h ↦ absurd h (zmodThreeOmega_pow_ne_one (Or.inr rfl)), fun h ↦ absurd h (by decide)⟩

/-- The `(0, 0)` character `zmodThreeSqChar 0 0` is the trivial character `0`. -/
theorem zmodThreeSqChar_zero : zmodThreeSqChar 0 0 = 0 := by
  ext g
  simp

/-- Additivity of `p ↦ zmodThreeSqChar p.1 p.2` on `ZMod 3 × ZMod 3`. -/
theorem zmodThreeSqChar_add (p₁ p₂ : ZMod 3 × ZMod 3) :
    zmodThreeSqChar (p₁ + p₂).1 (p₁ + p₂).2 =
      zmodThreeSqChar p₁.1 p₁.2 + zmodThreeSqChar p₂.1 p₂.2 := by
  ext g
  simp only [Prod.fst_add, Prod.snd_add, zmodThreeSqChar_apply, AddChar.add_apply]
  have hadd :
      (p₁.1 + p₂.1) * g.1 + (p₁.2 + p₂.2) * g.2 =
        (p₁.1 * g.1 + p₁.2 * g.2) + (p₂.1 * g.1 + p₂.2 * g.2) := by ring
  rw [hadd, zmodThreeOmega_pow_val_add]

/-- Injectivity of `p ↦ zmodThreeSqChar p.1 p.2` on `ZMod 3 × ZMod 3`. -/
theorem zmodThreeSqChar_injective :
    Function.Injective (fun p : ZMod 3 × ZMod 3 ↦ zmodThreeSqChar p.1 p.2) := by
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
  have h1 := DFunLike.congr_fun h (1, 0)
  have h2 := DFunLike.congr_fun h (0, 1)
  simp only [zmodThreeSqChar_apply, mul_one, mul_zero, add_zero, zero_add] at h1 h2
  have hsub1 : zmodThreeOmega ^ (α₁ - α₂).val = 1 := by
    have hmul := congrArg (· * zmodThreeOmega ^ (-α₂).val) h1
    rw [← zmodThreeOmega_pow_val_add, ← zmodThreeOmega_pow_val_add, add_neg_cancel,
      ZMod.val_zero, pow_zero, ← sub_eq_add_neg] at hmul
    exact hmul
  have hsub2 : zmodThreeOmega ^ (β₁ - β₂).val = 1 := by
    have hmul := congrArg (· * zmodThreeOmega ^ (-β₂).val) h2
    rw [← zmodThreeOmega_pow_val_add, ← zmodThreeOmega_pow_val_add, add_neg_cancel,
      ZMod.val_zero, pow_zero, ← sub_eq_add_neg] at hmul
    exact hmul
  have hα : α₁ = α₂ := sub_eq_zero.mp ((zmodThreeOmega_pow_val_eq_one_iff _).mp hsub1)
  have hβ : β₁ = β₂ := sub_eq_zero.mp ((zmodThreeOmega_pow_val_eq_one_iff _).mp hsub2)
  exact Prod.ext hα hβ

/-- Canonical additive equivalence `(ZMod 3 × ZMod 3) ≃+ AddChar (ZMod 3 × ZMod 3) ℂ` sending
`(α, β)` to `zmodThreeSqChar α β`. -/
noncomputable def zmodThreeSqCharEquiv :
    (ZMod 3 × ZMod 3) ≃+ AddChar (ZMod 3 × ZMod 3) ℂ :=
  AddEquiv.ofBijective
    ({ toFun := fun p ↦ zmodThreeSqChar p.1 p.2
       map_zero' := zmodThreeSqChar_zero
       map_add' := zmodThreeSqChar_add } : (ZMod 3 × ZMod 3) →+ AddChar (ZMod 3 × ZMod 3) ℂ)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨zmodThreeSqChar_injective, by simp [AddChar.card_eq]⟩)

/-- Definitional formula for `Hypergraph.zmodThreeSqCharEquiv`. -/
theorem zmodThreeSqCharEquiv_def :
    (zmodThreeSqCharEquiv : (ZMod 3 × ZMod 3) → AddChar (ZMod 3 × ZMod 3) ℂ) =
      fun p ↦ zmodThreeSqChar p.1 p.2 := rfl

/-- Evaluation of `Hypergraph.zmodThreeSqCharEquiv` agrees with `Hypergraph.zmodThreeSqChar`. -/
@[simp, grind =]
theorem zmodThreeSqCharEquiv_apply (p : ZMod 3 × ZMod 3) :
    zmodThreeSqCharEquiv p = zmodThreeSqChar p.1 p.2 := rfl

/-- A character `zmodThreeSqChar α β` lies in the orthogonal annihilator of
`AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)` iff `α = 0`. -/
theorem zmodThreeSqChar_mem_orthogonalAnnihilator_iff (α β : ZMod 3) :
    zmodThreeSqChar α β ∈
        (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)).orthogonalAnnihilator ↔
      α = 0 := by
  rw [AddSubgroup.mem_orthogonalAnnihilator_iff]
  constructor
  · intro h
    have h1 := h (1, 0) (AddSubgroup.mem_zmultiples (1, 0))
    simp only [zmodThreeSqChar_apply, mul_one, mul_zero, add_zero] at h1
    exact (zmodThreeOmega_pow_val_eq_one_iff α).mp h1
  · rintro rfl s hs
    rw [mem_zmultiples_one_zero_iff] at hs
    simp [hs]

/-- The orthogonal annihilator of `AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)` is
`{zmodThreeSqChar 0 0, zmodThreeSqChar 0 1, zmodThreeSqChar 0 2}`. -/
theorem zmodThreeSq_orthogonalAnnihilator_eq :
    ((AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)).orthogonalAnnihilator :
        Set (AddChar (ZMod 3 × ZMod 3) ℂ)) =
      {zmodThreeSqChar 0 0, zmodThreeSqChar 0 1, zmodThreeSqChar 0 2} := by
  ext χ
  rw [SetLike.mem_coe, Set.mem_insert_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hχ
    obtain ⟨⟨α, β⟩, rfl⟩ := zmodThreeSqCharEquiv.surjective χ
    rw [zmodThreeSqCharEquiv_apply, zmodThreeSqChar_mem_orthogonalAnnihilator_iff] at hχ
    subst hχ
    rcases zmodThree_eq_zero_or_one_or_two β with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl) <;>
      exact (zmodThreeSqChar_mem_orthogonalAnnihilator_iff _ _).mpr rfl

/-- Cardinality of the orthogonal annihilator of
`AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)` is `3`. -/
theorem zmodThreeSq_card_orthogonalAnnihilator :
    Nat.card (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)).orthogonalAnnihilator = 3 := by
  rw [AddSubgroup.card_orthogonalAnnihilator_eq_index, zmodThreeSq_subgroup_index]

/-- Fourier linear-form decomposition for `kCay (ZMod 3 × ZMod 3) (zmultiples (1, 0)) 3`:
$f_K(\bm{x}) = \frac{1}{3} \sum_{\chi \in S^\perp} L_{1,\chi} L_{2,\chi} L_{3,\chi}$. -/
theorem exThreeDirectSum_fourier :
    poly ℂ (kCay (ZMod 3 × ZMod 3) (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) 3) =
      ((1 : ℂ) / 3) •
        ∑ χ ∈ (by
          classical
          exact Finset.univ.filter
            (· ∈ (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)).orthogonalAnnihilator)),
          ∏ i : Fin 3, AddChar.kCayLinearForm i χ := by
  have h := poly_kCay_eq_fourier_linearForm
    (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) 3
  have hcoeff :
      ((Nat.card (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) : ℂ) /
          (Fintype.card (ZMod 3 × ZMod 3) : ℂ)) = (1 : ℂ) / 3 := by
    rw [zmodThreeSq_subgroup_card, zmodThreeSq_card]
    norm_num
  rw [hcoeff] at h
  exact h

/-- Normalized Fourier transformation identity for
`kCay (ZMod 3 × ZMod 3) (zmultiples (1, 0)) 3`:
`rectLinearSubst (normalizedFourierBlock G 3)ᴴ (poly ℂ (kCay G S 3))` equals
`C 9 * poly ℂ (kCayFourier G S 3)`. -/
theorem exThreeDirectSum_linearSubst :
    MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock (ZMod 3 × ZMod 3) 3)ᴴ
        (poly ℂ (kCay (ZMod 3 × ZMod 3) (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) 3)) =
      MvPolynomial.C (9 : ℂ) *
        poly ℂ (kCayFourier (ZMod 3 × ZMod 3)
          (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) 3) := by
  have h := linearSubst_poly_kCay (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3))
    (k := 3) (by omega)
  simp only [Nat.cast_ofNat] at h
  have hc :
      ((Nat.card (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) : ℝ) *
          (Fintype.card (ZMod 3 × ZMod 3) : ℝ) ^ (((3 : ℝ) - 2) / 2)) = 9 := by
    rw [zmodThreeSq_subgroup_card, zmodThreeSq_card]
    norm_num [show ((3 : ℝ) - 2) / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow]
  rw [hc] at h
  simpa using h

/-- Explicit 3-term normalized Fourier decomposition for
`kCay (ZMod 3 × ZMod 3) (zmultiples (1, 0)) 3`:
$f_K(P^* \bm{y}) = 9 \bigl(y_{1,\chi_{(0,0)}} y_{2,\chi_{(0,0)}} y_{3,\chi_{(0,0)}} +
y_{1,\chi_{(0,1)}} y_{2,\chi_{(0,1)}} y_{3,\chi_{(0,1)}} +
y_{1,\chi_{(0,2)}} y_{2,\chi_{(0,2)}} y_{3,\chi_{(0,2)}}\bigr)$. -/
theorem exThreeDirectSum_linearSubst_explicit :
    MvPolynomial.rectLinearSubst (AddChar.normalizedFourierBlock (ZMod 3 × ZMod 3) 3)ᴴ
        (poly ℂ (kCay (ZMod 3 × ZMod 3) (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) 3)) =
      MvPolynomial.C (9 : ℂ) *
        ((∏ i : Fin 3, MvPolynomial.X (i, zmodThreeSqChar 0 0)) +
          (∏ i : Fin 3, MvPolynomial.X (i, zmodThreeSqChar 0 1)) +
          (∏ i : Fin 3, MvPolynomial.X (i, zmodThreeSqChar 0 2))) := by
  classical
  rw [exThreeDirectSum_linearSubst, poly_kCayFourier _ _ (by omega) ℂ]
  congr 1
  have h01 : zmodThreeSqChar 0 0 ≠ zmodThreeSqChar 0 1 := fun h ↦
    (by decide : ((0, 0) : ZMod 3 × ZMod 3) ≠ (0, 1)) (zmodThreeSqChar_injective h)
  have h02 : zmodThreeSqChar 0 0 ≠ zmodThreeSqChar 0 2 := fun h ↦
    (by decide : ((0, 0) : ZMod 3 × ZMod 3) ≠ (0, 2)) (zmodThreeSqChar_injective h)
  have h12 : zmodThreeSqChar 0 1 ≠ zmodThreeSqChar 0 2 := fun h ↦
    (by decide : ((0, 1) : ZMod 3 × ZMod 3) ≠ (0, 2)) (zmodThreeSqChar_injective h)
  have hann :
      Finset.univ.filter
          (· ∈ (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)).orthogonalAnnihilator) =
        {zmodThreeSqChar 0 0, zmodThreeSqChar 0 1, zmodThreeSqChar 0 2} := by
    ext χ
    simp [← SetLike.mem_coe, zmodThreeSq_orthogonalAnnihilator_eq]
  rw [hann, Finset.sum_insert (by simp [h01, h02]), Finset.sum_insert (by simp [h12]),
    Finset.sum_singleton]
  ring

/-- The hypergraph polynomial of `kCay (ZMod 3 × ZMod 3) (zmultiples (1, 0)) 3` is a direct sum
over `ℂ`. -/
theorem exThreeDirectSum_isDirectSum :
    MvPolynomial.IsDirectSum
      (poly ℂ (kCay (ZMod 3 × ZMod 3)
        (AddSubgroup.zmultiples ((1, 0) : ZMod 3 × ZMod 3)) 3)) :=
  kCay_poly_isDirectSum _ (by omega) (by rw [zmodThreeSq_subgroup_index]; omega)

end ZModThreeSqExample

end Hypergraph

end Papers.arxiv_2610_28177
