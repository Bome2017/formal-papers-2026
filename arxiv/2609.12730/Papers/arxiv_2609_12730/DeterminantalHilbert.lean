module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paramhans Kushwaha, "On the Hilbert Series
   and Multiplicity of Generalized Binomial Edge Ideals", arXiv:2609.12730,
   https://arxiv.org/abs/2609.12730. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Finprod
public import Papers.arxiv_2609_12730.Defs
public import Papers.arxiv_2609_12730.Decomposition
public import Papers.arxiv_2609_12730.HilbertSeries
public import Papers.arxiv_2609_12730.PrimaryMultiplicity

import PaperLib.RingTheory.SegreSubalgebra.Grading
import PaperLib.RingTheory.SegreSubalgebra.Presentation
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.RingTheory.MvPolynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Determinantal Hilbert Series, Cut-Set Prime Invariants, and Disjoint Graph Sums

Under standard Lean axioms, this module formalizes:
* **Corollary 2.5** (`arx-corrected.tex:189-203`): Hilbert function, series, Krull dimension, and
  multiplicity of $S / J_{m, K_n}$ via the Segre diagonal grading and Chu–Vandermonde identities.
* **Section 2.2** (`arx-corrected.tex:170-176`): Tensor-product multiplicativity over connected
  components of $G \setminus T$, giving exact formulas for `hilbertSeries`, `krullDimQuotient`,
  `height`, and multiplicity `e_0` (`hilbertCoeff ... 0`) of `primeIdealCut` and
  `genBinomEdgeIdeal`.
* **Disjoint graph sums** (`G₁ ⊕g G₂`): `genBinomEdgeIdeal_sum` and invariant multiplicativity.
-/

public section

namespace Papers.arxiv_2609_12730

open MvPolynomial (homogeneousSubmodule rename renameEquiv)

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### Determinantal Hilbert function via the Segre diagonal grading -/

section DeterminantalHilbertFun

open MvPolynomial.SegreSubalgebra in
private lemma segreHom_map_homogeneousSubmodule (K : Type*) [CommRing K] (σ τ : Type*) (k : ℕ) :
    (homogeneousSubmodule (σ × τ) K k).map (MvPolynomial.segreHom K σ τ).toLinearMap =
      diagonalSubmodule K σ τ k := by
  refine le_antisymm ?_ ?_
  · rw [Submodule.map_le_iff_le_comap]; intro p hp
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    rw [Submodule.mem_comap, AlgHom.toLinearMap_apply, ← p.support_sum_monomial_coeff, map_sum]
    refine Submodule.sum_mem _ fun u hu ↦ ?_
    have hdeg : u.degree = k := by
      rw [Finsupp.degree_eq_weight_one]; exact hp (MvPolynomial.mem_support_iff.mp hu)
    rw [MvPolynomial.segreHom_monomial]; exact monomial_mem_diagonalSubmodule (p.coeff u)
      (by rw [MvPolynomial.degLeft_linearCombination_segreExponent, hdeg])
      (by rw [MvPolynomial.degRight_linearCombination_segreExponent, hdeg])
  · induction k with
    | zero =>
      rw [diagonalSubmodule_zero]; rintro _ hx; obtain ⟨c, rfl⟩ := Submodule.mem_one.mp hx
      exact ⟨MvPolynomial.C c, (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr
          (MvPolynomial.isHomogeneous_C _ c),
        by rw [AlgHom.toLinearMap_apply, MvPolynomial.C_eq_algebraMap, AlgHom.commutes]⟩
    | succ k ih =>
      rw [diagonalSubmodule_eq_pow, pow_succ, ← diagonalSubmodule_eq_pow]
      refine Submodule.mul_le.mpr fun a ha b hb ↦ ?_
      obtain ⟨pa, hpa, rfl⟩ := ih ha
      obtain ⟨pb, hpb, rfl⟩ : b ∈ (homogeneousSubmodule (σ × τ) K 1).map
          (MvPolynomial.segreHom K σ τ).toLinearMap := by
        rw [diagonalSubmodule_one] at hb
        refine Submodule.span_induction (fun _ ⟨p, hp⟩ ↦ hp ▸ ⟨MvPolynomial.X p,
            (MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X K p),
            by rw [AlgHom.toLinearMap_apply, MvPolynomial.segreHom_X]⟩)
          (zero_mem _) (fun _ _ _ _ ↦ add_mem) (fun r _ _ ↦ Submodule.smul_mem _ r) hb
      exact ⟨pa * pb, SetLike.mul_mem_graded hpa hpb, by simp [AlgHom.toLinearMap_apply]⟩

private noncomputable def quotientDeterminantalPieceEquiv (K : Type*) [Field K] (σ τ : Type*)
    (k : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (σ × τ) K)
        (MvPolynomial.determinantalIdeal K σ τ (Fin 2)) k ≃ₗ[K]
      MvPolynomial.SegreSubalgebra.diagonalSubmodule K σ τ k := by
  let I := MvPolynomial.determinantalIdeal K σ τ (Fin 2)
  let eqv := MvPolynomial.SegreSubalgebra.quotientDeterminantalIdealAlgEquiv K σ τ
  let φ : (MvPolynomial (σ × τ) K ⧸ I) →ₗ[K] MvPolynomial (σ ⊕ τ) K :=
    (MvPolynomial.segreSubalgebra K σ τ).val.toLinearMap ∘ₗ eqv.toLinearEquiv.toLinearMap
  have hcomp : φ ∘ₗ (Ideal.Quotient.mkₐ K I).toLinearMap =
      (MvPolynomial.segreHom K σ τ).toLinearMap := LinearMap.ext fun p ↦ by
    simp only [φ, LinearMap.comp_apply, AlgHom.coe_toLinearMap, Ideal.Quotient.mkₐ_eq_mk,
      AlgEquiv.toLinearEquiv_toLinearMap, AlgEquiv.toLinearMap_apply, Subalgebra.coe_val]
    exact MvPolynomial.SegreSubalgebra.coe_quotientDeterminantalIdealAlgEquiv_mk p
  have hmap : (TauCeti.GradedAlgebra.quotientPiece (homogeneousSubmodule (σ × τ) K) I k).map φ =
      MvPolynomial.SegreSubalgebra.diagonalSubmodule K σ τ k := by
    rw [TauCeti.GradedAlgebra.quotientPiece_def, ← Submodule.map_comp, hcomp]
    exact segreHom_map_homogeneousSubmodule K σ τ k
  exact ((TauCeti.GradedAlgebra.quotientPiece
    (homogeneousSubmodule (σ × τ) K) I k).equivMapOfInjective φ
      (Subtype.val_injective.comp eqv.injective)).trans (LinearEquiv.ofEq _ _ hmap)

private noncomputable def bidegreeFinsuppEquiv (σ τ : Type*) [Fintype σ] [Fintype τ] (k : ℕ) :
    {d : σ ⊕ τ →₀ ℕ | MvPolynomial.degLeft d = k ∧ MvPolynomial.degRight d = k} ≃
      ({d₁ : σ →₀ ℕ | d₁.degree = k} × {d₂ : τ →₀ ℕ | d₂.degree = k}) where
  toFun d :=
    (⟨Finsupp.equivFunOnFinite.symm (fun i ↦ d.1 (.inl i)),
        by simpa [Finsupp.degree_eq_sum, MvPolynomial.degLeft_eq_sum] using d.2.1⟩,
     ⟨Finsupp.equivFunOnFinite.symm (fun j ↦ d.1 (.inr j)),
        by simpa [Finsupp.degree_eq_sum, MvPolynomial.degRight_eq_sum] using d.2.2⟩)
  invFun x := ⟨Finsupp.equivFunOnFinite.symm (Sum.elim x.1.1 x.2.1),
    ⟨by simpa [MvPolynomial.degLeft_eq_sum, Finsupp.degree_eq_sum] using x.1.2,
     by simpa [MvPolynomial.degRight_eq_sum, Finsupp.degree_eq_sum] using x.2.2⟩⟩
  left_inv d := Subtype.ext (by ext v; cases v <;> simp)
  right_inv x := by ext v <;> simp

/-- Degree-`k` Hilbert function of `MvPolynomial.determinantalIdeal K σ τ (Fin 2)` over a field
`K`: `HF = (|σ| multichoose k) * (|τ| multichoose k)`. -/
theorem hilbertFun_determinantalIdeal_fin_two (K : Type*) [Field K] (σ τ : Type*) [Fintype σ]
    [Fintype τ] (k : ℕ) :
    hilbertFun K (MvPolynomial.determinantalIdeal K σ τ (Fin 2)) k =
      (Fintype.card σ).multichoose k * (Fintype.card τ).multichoose k := by
  have hdiag : MvPolynomial.SegreSubalgebra.diagonalSubmodule K σ τ k =
      MvPolynomial.restrictSupport K
        {d : σ ⊕ τ →₀ ℕ | MvPolynomial.degLeft d = k ∧ MvPolynomial.degRight d = k} := by
    ext p; simp [MvPolynomial.SegreSubalgebra.mem_diagonalSubmodule_iff,
      MvPolynomial.mem_restrictSupport_iff, Set.subset_def]
  rw [hilbertFun_def, (quotientDeterminantalPieceEquiv K σ τ k).finrank_eq, hdiag,
    Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _),
    Nat.card_congr (bidegreeFinsuppEquiv σ τ k), Nat.card_prod,
    ← TauCeti.finrank_homogeneousSubmodule σ K k, ← TauCeti.finrank_homogeneousSubmodule τ K k,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose,
    TauCeti.finrank_homogeneousSubmodule_eq_multichoose]

/-- Degree-`k` Hilbert function of `genBinomEdgeIdeal K m (⊤ : SimpleGraph V)` for any finite
vertex type `V`: `HF = m.multichoose k * (Fintype.card V).multichoose k`. -/
theorem hilbertFun_genBinomEdgeIdeal_top (K : Type*) [Field K] (m : ℕ) (V : Type*) [Fintype V]
    (k : ℕ) :
    hilbertFun K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) k =
      m.multichoose k * (Fintype.card V).multichoose k := by
  rw [genBinomEdgeIdeal_top_eq_determinantalIdeal, hilbertFun_determinantalIdeal_fin_two,
    Fintype.card_fin]

/-- Binomial form of `hilbertFun_genBinomEdgeIdeal_top` for `1 ≤ m` and nonempty `V`. -/
theorem hilbertFun_genBinomEdgeIdeal_top_eq_choose (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    {V : Type*} [Fintype V] [Nonempty V] (k : ℕ) :
    hilbertFun K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) k =
      (m - 1 + k).choose (m - 1) * (Fintype.card V - 1 + k).choose (Fintype.card V - 1) := by
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos
  rw [hilbertFun_genBinomEdgeIdeal_top, Nat.multichoose_eq, Nat.multichoose_eq, show m + k - 1 =
      m - 1 + k by omega, show Fintype.card V + k - 1 = Fintype.card V - 1 + k by omega,
    Nat.choose_symm_add, Nat.choose_symm_add]

end DeterminantalHilbertFun

/-! ### Conca–Herzog power-series identity and Corollary 2.5 -/

section Corollary25

private lemma coeff_one_sub_X_pow_int (n j : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ n).coeff j = (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
  rw [sub_eq_neg_add, add_pow, Polynomial.finsetSum_coeff, Finset.sum_congr rfl fun k _ ↦
    show ((-Polynomial.X : Polynomial ℤ) ^ k * (1 : Polynomial ℤ) ^ (n - k) *
      (n.choose k : Polynomial ℤ)).coeff j =
      if j = k then (-1 : ℤ) ^ k * (n.choose k : ℤ) else 0 by
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← Polynomial.C_1, ← map_neg, ← map_pow,
      ← map_natCast (Polynomial.C : ℤ →+* Polynomial ℤ), mul_right_comm _ (Polynomial.X ^ k),
      ← map_mul, Polynomial.coeff_C_mul_X_pow], Finset.sum_ite_eq]
  split_ifs with hj
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa [Finset.mem_range] using hj), Nat.cast_zero, mul_zero]

private lemma sum_range_neg_one_pow_choose_mul_choose (a r : ℕ) :
    ∑ i ∈ Finset.range (r + 1),
        (r.choose i : ℤ) * (-1 : ℤ) ^ (r - i) * ((a + i).choose a : ℤ) = (a.choose r : ℤ) := by
  let S : PowerSeries ℤ := (PowerSeries.invOneSubPow ℤ (a + 1)).val
  let P : Polynomial ℤ := (1 - Polynomial.X) ^ r
  rw [← show PowerSeries.coeff r (S * (P : PowerSeries ℤ)) = ∑ i ∈ Finset.range (r + 1),
      (r.choose i : ℤ) * (-1 : ℤ) ^ (r - i) * ((a + i).choose a : ℤ) by
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ S.coeff i * (P : PowerSeries ℤ).coeff j) r]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [show S.coeff i = ((a + i).choose a : ℤ) by
        simp [S, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose],
      show (P : PowerSeries ℤ).coeff (r - i) = (-1 : ℤ) ^ (r - i) * (r.choose (r - i) : ℤ) by
        rw [Polynomial.coeff_coe]; exact coeff_one_sub_X_pow_int r (r - i),
      Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))]; ring, mul_comm]
  rcases le_or_gt r a with hra | har
  · rw [show (P : PowerSeries ℤ) * S = (PowerSeries.invOneSubPow ℤ (a - r + 1)).val by
        have h := PowerSeries.one_sub_pow_mul_invOneSubPow_val_add_eq_invOneSubPow_val
          (S := ℤ) (d := a - r + 1) r
        rw [← show a + 1 = (a - r + 1) + r by omega] at h; simpa [P, S] using h,
      PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_mk,
      Nat.sub_add_cancel hra, Nat.choose_symm hra]
  · rw [show (P : PowerSeries ℤ) * S = (((1 - Polynomial.X : Polynomial ℤ) ^ (r - a - 1) :
          Polynomial ℤ) : PowerSeries ℤ) by
        have h := PowerSeries.one_sub_pow_add_mul_invOneSubPow_val_eq_one_sub_pow
          (S := ℤ) (d := r - a - 1) (a + 1)
        rw [← show r = (r - a - 1) + (a + 1) by omega] at h; simpa [P, S] using h,
      Polynomial.coeff_coe, Polynomial.coeff_eq_zero_of_natDegree_lt
        ((Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left _ (by compute_degree! :
          (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1))).trans_lt (by omega)),
      Nat.choose_eq_zero_of_lt har, Nat.cast_zero]

private lemma choose_add_mul_choose_eq_sum_range (b k : ℕ) :
    (b + k).choose b = ∑ i ∈ Finset.range (b + 1), b.choose i * k.choose i := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ b.choose i * k.choose j) b,
    ← Finset.sum_range_reflect (fun i ↦ b.choose i * k.choose (b - i)) (b + 1)]
  exact Finset.sum_congr rfl fun i hi ↦ by
    have hib : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show b + 1 - 1 - i = b - i by omega, Nat.choose_symm hib, Nat.sub_sub_self hib]

private lemma powerSeries_choose_mul_choose_mul_one_sub_pow (a b : ℕ) :
    (PowerSeries.mk fun k ↦ ((a + k).choose a * (b + k).choose b : ℤ)) *
        (1 - PowerSeries.X) ^ (a + b + 1) =
      ((∑ i ∈ Finset.range (min a b + 1),
        ((a.choose i * b.choose i : ℕ) : ℤ) • Polynomial.X ^ i : Polynomial ℤ) :
          PowerSeries ℤ) := by
  let F : PowerSeries ℤ := PowerSeries.mk fun k ↦ ((a + k).choose a * (b + k).choose b : ℤ)
  let term : ℕ → PowerSeries ℤ := fun i ↦
    PowerSeries.C ((b.choose i * (a + i).choose a : ℕ) : ℤ) *
      (PowerSeries.X ^ i * (1 - PowerSeries.X) ^ (b - i))
  have hFG : F = ∑ i ∈ Finset.range (b + 1),
      PowerSeries.C ((b.choose i * (a + i).choose a : ℕ) : ℤ) *
        (PowerSeries.X ^ i * (PowerSeries.invOneSubPow ℤ (a + i + 1)).val) := by
    ext k; rw [PowerSeries.coeff_mk, choose_add_mul_choose_eq_sum_range b k, Nat.cast_sum,
      Finset.mul_sum]; simp only [map_sum, PowerSeries.coeff_C_mul, Nat.cast_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose, PowerSeries.coeff_X_pow_mul']
    split_ifs with hik
    · rw [PowerSeries.coeff_mk, add_assoc a i (k - i), Nat.add_sub_cancel' hik]
      have hc := Nat.choose_mul (n := a + k) (k := a + i) (s := a) (by omega)
      rw [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hc
      exact_mod_cast (by rw [mul_left_comm ((a + k).choose a), ← hc]; ring :
        (a + k).choose a * (b.choose i * k.choose i) =
          b.choose i * (a + i).choose a * (a + k).choose (a + i))
    · rw [Nat.choose_eq_zero_of_lt (by omega : k < i)]; simp
  rw [show F * (1 - PowerSeries.X) ^ (a + b + 1) = ∑ i ∈ Finset.range (b + 1), term i by
    rw [hFG, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hib : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [mul_assoc, mul_assoc]; congr 2
    rw [show a + b + 1 = (a + i + 1) + (b - i) by omega, pow_add, ← mul_assoc,
      mul_comm ((PowerSeries.invOneSubPow ℤ (a + i + 1)).val),
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow, (PowerSeries.invOneSubPow ℤ _).inv_val,
      one_mul]]
  ext r; rw [Polynomial.coeff_coe, Polynomial.finsetSum_coeff, map_sum]
  simp only [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    mul_ite, mul_one, mul_zero]
  rw [show (∑ i ∈ Finset.range (min a b + 1),
      if r = i then ((a.choose i * b.choose i : ℕ) : ℤ) else 0) =
      (a.choose r : ℤ) * (b.choose r : ℤ) by
    rw [Finset.sum_ite_eq]; split_ifs with hmem
    · rfl
    · simp only [Finset.mem_range, not_lt] at hmem; rcases le_total a b with h | h
      · rw [Nat.choose_eq_zero_of_lt (by omega : a < r), Nat.cast_zero, zero_mul]
      · rw [Nat.choose_eq_zero_of_lt (by omega : b < r), Nat.cast_zero, mul_zero]]
  have hterm (i : ℕ) : PowerSeries.coeff r (term i) =
      if i ≤ r then ((b.choose i * (a + i).choose a : ℕ) : ℤ) *
        ((-1 : ℤ) ^ (r - i) * ((b - i).choose (r - i) : ℤ)) else 0 := by
    dsimp only [term]; rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
    split_ifs with hir
    · rw [show (1 - PowerSeries.X : PowerSeries ℤ) ^ (b - i) =
          (((1 - Polynomial.X : Polynomial ℤ) ^ (b - i) : Polynomial ℤ) : PowerSeries ℤ) by simp,
        Polynomial.coeff_coe, coeff_one_sub_X_pow_int]
    · rfl
  by_cases hrb : r ≤ b
  · rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ b + 1)) fun i _ hni ↦ by
          have hri : ¬ i ≤ r := by simp [Finset.mem_range] at hni; omega
          rw [hterm i, ite_eq_right_iff.mpr fun h ↦ (hri h).elim],
      Finset.sum_congr rfl fun i hi ↦ by
        rw [hterm i, ite_eq_left_iff.mpr fun h ↦
          (h (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))).elim],
      show ∑ i ∈ Finset.range (r + 1), ((b.choose i * (a + i).choose a : ℕ) : ℤ) *
          ((-1 : ℤ) ^ (r - i) * ((b - i).choose (r - i) : ℤ)) =
        (b.choose r : ℤ) * ∑ i ∈ Finset.range (r + 1),
          (r.choose i : ℤ) * (-1 : ℤ) ^ (r - i) * ((a + i).choose a : ℤ) by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hch : (b.choose r : ℤ) * (r.choose i : ℤ) =
            (b.choose i : ℤ) * ((b - i).choose (r - i) : ℤ) :=
          by exact_mod_cast Nat.choose_mul (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
        push_cast; rw [show (b.choose i : ℤ) * ((a + i).choose a : ℕ) * ((-1 : ℤ) ^ (r - i) *
            ((b - i).choose (r - i) : ℕ)) = ((b.choose i : ℤ) * ((b - i).choose (r - i) : ℤ)) *
              (-1 : ℤ) ^ (r - i) * ((a + i).choose a : ℤ) by ring, ← hch]; ring,
      sum_range_neg_one_pow_choose_mul_choose, mul_comm]
  · have hbr : b < r := by omega
    rw [Finset.sum_eq_zero fun i hi ↦ by
        have hib : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hterm i, ite_eq_left_iff.mpr fun h ↦ (h (hib.trans hbr.le)).elim,
          Nat.choose_eq_zero_of_lt (by omega : b - i < r - i)]; simp,
      Nat.choose_eq_zero_of_lt hbr, Nat.cast_zero, mul_zero]

private lemma eval_one_determinantal_numerator (m n : ℕ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (∑ i ∈ Finset.range (min m n),
        (((m - 1).choose i * (n - 1).choose i : ℕ) : ℤ) • Polynomial.X ^ i).eval 1 =
      ((m + n - 2).choose (m - 1) : ℤ) := by
  change (Polynomial.evalRingHom (1 : ℤ)) _ = _
  simp only [map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_smul, Polynomial.eval_pow,
    Polynomial.eval_X, one_pow, smul_eq_mul, mul_one]; norm_cast
  have hsum : ∑ i ∈ Finset.range (min m n), (m - 1).choose i * (n - 1).choose i =
      ∑ i ∈ Finset.range ((m - 1) + 1), (m - 1).choose i * (n - 1).choose (m - 1 - i) := by
    rw [Finset.sum_subset (Finset.range_mono (by omega : min m n ≤ (m - 1) + 1)) fun i hi hni ↦ by
        rw [Finset.mem_range] at hi hni
        rw [Nat.choose_eq_zero_of_lt (by omega : n - 1 < i), mul_zero],
      ← Finset.sum_range_reflect (fun i ↦ (m - 1).choose i * (n - 1).choose i) ((m - 1) + 1)]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have him : i ≤ m - 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show m - 1 + 1 - 1 - i = m - 1 - i by omega, Nat.choose_symm him]
  rw [hsum, ← Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (m - 1).choose i * (n - 1).choose j) (m - 1), ← Nat.add_choose_eq,
    show m - 1 + (n - 1) = m + n - 2 by omega]

private lemma krullDimQuotient_and_hilbertNumerator_genBinomEdgeIdeal_top (K : Type*) [Field K]
    {m : ℕ} (hm : 1 ≤ m) (V : Type*) [Fintype V] [Nonempty V] :
    krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) = m + Fintype.card V - 1 ∧
      hilbertNumerator K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) =
        ∑ i ∈ Finset.range (min m (Fintype.card V)),
          (((m - 1).choose i * (Fintype.card V - 1).choose i : ℕ) : ℤ) • Polynomial.X ^ i := by
  have hV : 1 ≤ Fintype.card V := Fintype.card_pos
  have hmul : hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) *
      (1 - PowerSeries.X) ^ (m + Fintype.card V - 1) =
      ((∑ i ∈ Finset.range (min m (Fintype.card V)),
        (((m - 1).choose i * (Fintype.card V - 1).choose i : ℕ) : ℤ) • Polynomial.X ^ i :
          Polynomial ℤ) : PowerSeries ℤ) := by
    rw [show hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) =
        PowerSeries.mk fun k ↦ (((m - 1 + k).choose (m - 1) *
          (Fintype.card V - 1 + k).choose (Fintype.card V - 1) : ℕ) : ℤ) by
        ext k; rw [coeff_hilbertSeries_eq_hilbertFun, PowerSeries.coeff_mk,
          hilbertFun_genBinomEdgeIdeal_top_eq_choose K hm k],
      show m + Fintype.card V - 1 = (m - 1) + (Fintype.card V - 1) + 1 by omega]
    have hid := powerSeries_choose_mul_choose_mul_one_sub_pow (m - 1) (Fintype.card V - 1)
    rwa [show min (m - 1) (Fintype.card V - 1) + 1 = min m (Fintype.card V) by omega] at hid
  exact krullDimQuotient_and_hilbertNumerator_eq_of_mul_eq K
    (isHomogeneous_genBinomEdgeIdeal K m _)
    (Ideal.Quotient.nontrivial_iff.mp (instNontrivialQuotientGenBinomEdgeIdeal K m _)) hmul
    (by rw [eval_one_determinantal_numerator m (Fintype.card V) hm hV]
        exact_mod_cast (Nat.choose_pos (by omega : m - 1 ≤ m + Fintype.card V - 2)).ne')

/-- **Corollary 2.5 (Dimension of $S / J_{m, K_n}$).** -/
theorem krullDimQuotient_genBinomEdgeIdeal_top (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    (V : Type*) [Fintype V] [Nonempty V] :
    krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) = m + Fintype.card V - 1 :=
  (krullDimQuotient_and_hilbertNumerator_genBinomEdgeIdeal_top K hm V).1

/-- **Corollary 2.5 (Hilbert numerator of $S / J_{m, K_n}$).** -/
theorem hilbertNumerator_genBinomEdgeIdeal_top (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    (V : Type*) [Fintype V] [Nonempty V] :
    hilbertNumerator K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) =
      ∑ i ∈ Finset.range (min m (Fintype.card V)),
        (((m - 1).choose i * (Fintype.card V - 1).choose i : ℕ) : ℤ) • Polynomial.X ^ i :=
  (krullDimQuotient_and_hilbertNumerator_genBinomEdgeIdeal_top K hm V).2

/-- **Corollary 2.5 (Conca–Herzog Hilbert series of $S / J_{m, K_n}$).** -/
theorem hilbertSeries_genBinomEdgeIdeal_top (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    (V : Type*) [Fintype V] [Nonempty V] :
    hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) =
      ((∑ i ∈ Finset.range (min m (Fintype.card V)),
          (((m - 1).choose i * (Fintype.card V - 1).choose i : ℕ) : ℤ) • Polynomial.X ^ i :
            Polynomial ℤ) : PowerSeries ℤ) *
        (PowerSeries.invOneSubPow ℤ (m + Fintype.card V - 1)).val := by
  rw [hilbertSeries_eq_hilbertNumerator_mul_invOneSubPow K (isHomogeneous_genBinomEdgeIdeal K m _)
      (Ideal.Quotient.nontrivial_iff.mp (instNontrivialQuotientGenBinomEdgeIdeal K m _)),
    hilbertNumerator_genBinomEdgeIdeal_top K hm V, krullDimQuotient_genBinomEdgeIdeal_top K hm V]

/-- **Corollary 2.5 (Multiplicity of $S / J_{m, K_n}$).** -/
theorem hilbertCoeff_zero_genBinomEdgeIdeal_top (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    (V : Type*) [Fintype V] [Nonempty V] :
    hilbertCoeff K (genBinomEdgeIdeal K m (⊤ : SimpleGraph V)) 0 =
      ((m + Fintype.card V - 2).choose (m - 1) : ℤ) := by
  rw [hilbertCoeff_zero_eq_eval_one, hilbertNumerator_genBinomEdgeIdeal_top K hm V,
    eval_one_determinantal_numerator m (Fintype.card V) hm Fintype.card_pos]

/-- `Fin n` specialization of `krullDimQuotient_genBinomEdgeIdeal_top`. -/
theorem krullDimQuotient_genBinomEdgeIdeal_top_fin (K : Type*) [Field K] {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    krullDimQuotient K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin n))) = m + n - 1 :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by simpa using krullDimQuotient_genBinomEdgeIdeal_top K hm (Fin n)

/-- `Fin n` specialization of `hilbertSeries_genBinomEdgeIdeal_top`. -/
theorem hilbertSeries_genBinomEdgeIdeal_top_fin (K : Type*) [Field K] {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin n))) =
      ((∑ i ∈ Finset.range (min m n),
          (((m - 1).choose i * (n - 1).choose i : ℕ) : ℤ) • Polynomial.X ^ i : Polynomial ℤ) :
            PowerSeries ℤ) *
        (PowerSeries.invOneSubPow ℤ (m + n - 1)).val :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by simpa using hilbertSeries_genBinomEdgeIdeal_top K hm (Fin n)

/-- `Fin n` specialization of `hilbertCoeff_zero_genBinomEdgeIdeal_top`. -/
theorem hilbertCoeff_zero_genBinomEdgeIdeal_top_fin (K : Type*) [Field K] {m n : ℕ} (hm : 1 ≤ m)
    (hn : 1 ≤ n) :
    hilbertCoeff K (genBinomEdgeIdeal K m (⊤ : SimpleGraph (Fin n))) 0 =
      ((m + n - 2).choose (m - 1) : ℤ) :=
  let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  by simpa using hilbertCoeff_zero_genBinomEdgeIdeal_top K hm (Fin n)

end Corollary25

/-! ### Tensor-product invariants for disjoint vertex sums and indexed `Sigma` blocks -/

section TensorProductsAndSigmaBlocks

private lemma one_le_hilbertFun_zero {K : Type*} [Field K] {ι : Type*} [Finite ι]
    {I : Ideal (MvPolynomial ι K)} (hI : I ≠ ⊤) : 1 ≤ hilbertFun K I 0 := by
  have _ : Nontrivial (MvPolynomial ι K ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  rw [hilbertFun_def]
  exact Module.finrank_pos_iff.mpr ⟨⟨⟨1, TauCeti.GradedAlgebra.mk_mem_quotientPiece _ I
    ((MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (MvPolynomial.isHomogeneous_one _ K))⟩,
    0, fun h ↦ one_ne_zero (congrArg Subtype.val h)⟩⟩

private lemma ne_top_of_map_bijective {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (hf : Function.Bijective f) {I : Ideal R} (hI : I ≠ ⊤) : I.map f ≠ ⊤ := fun htop ↦ by
  obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective f hf.2).mp (htop ▸ Submodule.mem_top)
  exact hI (Ideal.eq_top_of_isUnit_mem I ((hf.1 (hx1.trans (map_one f).symm)) ▸ hx) isUnit_one)

private lemma map_prodInl_sup_map_prodInr_eq_map_renameEquiv (K : Type*) [CommRing K] (m : ℕ)
    {V₁ V₂ : Type*} (I₁ : Ideal (MvPolynomial (Fin m × V₁) K))
    (I₂ : Ideal (MvPolynomial (Fin m × V₂) K)) :
    (I₁.map (rename Sum.inl).toRingHom ⊔ I₂.map (rename Sum.inr).toRingHom).map
        (renameEquiv K (Equiv.prodSumDistrib (Fin m) V₁ V₂).symm).toRingHom =
      I₁.map (rename (Prod.map id (Sum.inl : V₁ → V₁ ⊕ V₂))).toRingHom ⊔
        I₂.map (rename (Prod.map id (Sum.inr : V₂ → V₁ ⊕ V₂))).toRingHom := by
  rw [Ideal.map_sup, Ideal.map_map, Ideal.map_map]
  congr 1 <;> congr 1 <;> exact MvPolynomial.ringHom_ext (fun _ ↦ by simp) (fun ⟨_, _⟩ ↦ by simp)

/-- Additivity of `krullDimQuotient` for disjoint `V₁ ⊕ V₂` blocks. -/
theorem krullDimQuotient_map_prodInl_sup_map_prodInr (K : Type*) [Field K] (m : ℕ) {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {I₁ : Ideal (MvPolynomial (Fin m × V₁) K)}
    {I₂ : Ideal (MvPolynomial (Fin m × V₂) K)}
    (hI₁ : I₁.IsHomogeneous (homogeneousSubmodule (Fin m × V₁) K))
    (hI₂ : I₂.IsHomogeneous (homogeneousSubmodule (Fin m × V₂) K))
    (hI₁_ne : I₁ ≠ ⊤) (hI₂_ne : I₂ ≠ ⊤) :
    krullDimQuotient K (I₁.map (rename (Prod.map id (Sum.inl : V₁ → V₁ ⊕ V₂))).toRingHom ⊔
        I₂.map (rename (Prod.map id (Sum.inr : V₂ → V₁ ⊕ V₂))).toRingHom) =
      krullDimQuotient K I₁ + krullDimQuotient K I₂ := by
  rw [← map_prodInl_sup_map_prodInr_eq_map_renameEquiv, krullDimQuotient_map_renameEquiv,
    krullDimQuotient_map_inl_sup_map_inr K hI₁ hI₂ hI₁_ne hI₂_ne]

/-- Multiplicativity of `hilbertNumerator` for disjoint `V₁ ⊕ V₂` blocks. -/
theorem hilbertNumerator_map_prodInl_sup_map_prodInr (K : Type*) [Field K] (m : ℕ) {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] {I₁ : Ideal (MvPolynomial (Fin m × V₁) K)}
    {I₂ : Ideal (MvPolynomial (Fin m × V₂) K)}
    (hI₁ : I₁.IsHomogeneous (homogeneousSubmodule (Fin m × V₁) K))
    (hI₂ : I₂.IsHomogeneous (homogeneousSubmodule (Fin m × V₂) K))
    (hI₁_ne : I₁ ≠ ⊤) (hI₂_ne : I₂ ≠ ⊤) :
    hilbertNumerator K (I₁.map (rename (Prod.map id (Sum.inl : V₁ → V₁ ⊕ V₂))).toRingHom ⊔
        I₂.map (rename (Prod.map id (Sum.inr : V₂ → V₁ ⊕ V₂))).toRingHom) =
      hilbertNumerator K I₁ * hilbertNumerator K I₂ := by
  rw [← map_prodInl_sup_map_prodInr_eq_map_renameEquiv, hilbertNumerator_map_renameEquiv,
    hilbertNumerator_map_inl_sup_map_inr K hI₁ hI₂ hI₁_ne hI₂_ne]

/-- Multiplicativity of `e_0` (`hilbertCoeff ... 0`) for disjoint `V₁ ⊕ V₂` blocks. -/
theorem hilbertCoeff_zero_map_prodInl_sup_map_prodInr (K : Type*) [Field K] (m : ℕ)
    {V₁ V₂ : Type*} [Finite V₁] [Finite V₂] {I₁ : Ideal (MvPolynomial (Fin m × V₁) K)}
    {I₂ : Ideal (MvPolynomial (Fin m × V₂) K)}
    (hI₁ : I₁.IsHomogeneous (homogeneousSubmodule (Fin m × V₁) K))
    (hI₂ : I₂.IsHomogeneous (homogeneousSubmodule (Fin m × V₂) K))
    (hI₁_ne : I₁ ≠ ⊤) (hI₂_ne : I₂ ≠ ⊤) :
    hilbertCoeff K (I₁.map (rename (Prod.map id (Sum.inl : V₁ → V₁ ⊕ V₂))).toRingHom ⊔
        I₂.map (rename (Prod.map id (Sum.inr : V₂ → V₁ ⊕ V₂))).toRingHom) 0 =
      hilbertCoeff K I₁ 0 * hilbertCoeff K I₂ 0 := by
  rw [← map_prodInl_sup_map_prodInr_eq_map_renameEquiv, hilbertCoeff_map_renameEquiv,
    hilbertCoeff_zero_map_inl_sup_map_inr K hI₁ hI₂ hI₁_ne hI₂_ne]

private noncomputable def sigmaBlockIdeal (K : Type*) [CommRing K] (m : ℕ) {ι : Type*}
    (α : ι → Type*) (I : ∀ i : ι, Ideal (MvPolynomial (Fin m × α i) K)) :
    Ideal (MvPolynomial (Fin m × Σ i : ι, α i) K) :=
  ⨆ i : ι, (I i).map (rename (Prod.map id (Sigma.mk i))).toRingHom

private lemma isHomogeneous_sigmaBlockIdeal (K : Type*) [CommRing K] (m : ℕ) {ι : Type*}
    (α : ι → Type*) (I : ∀ i : ι, Ideal (MvPolynomial (Fin m × α i) K))
    (hI : ∀ i, (I i).IsHomogeneous (homogeneousSubmodule (Fin m × α i) K)) :
    (sigmaBlockIdeal K m α I).IsHomogeneous (homogeneousSubmodule (Fin m × Σ i : ι, α i) K) :=
  Ideal.IsHomogeneous.iSup fun i ↦ isHomogeneous_map_rename K _ (hI i)

private def sigmaFinSuccEquiv {r : ℕ} (α : Fin (r + 1) → Type*) :
    (Σ i : Fin r, α i.castSucc) ⊕ α (Fin.last r) ≃ Σ i : Fin (r + 1), α i where
  toFun | .inl ⟨i, x⟩ => ⟨i.castSucc, x⟩ | .inr y => ⟨Fin.last r, y⟩
  invFun | ⟨i, x⟩ => Fin.lastCases (fun y ↦ Sum.inr y) (fun j y ↦ Sum.inl ⟨j, y⟩) i x
  left_inv x := by rcases x with ⟨i, x⟩ | y <;> simp
  right_inv x := by rcases x with ⟨i, x⟩; induction i using Fin.lastCases <;> simp

private lemma ideal_map_iSup {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) {ι : Type*}
    (s : ι → Ideal R) : (⨆ i, s i).map f = ⨆ i, (s i).map f :=
  le_antisymm (Ideal.map_le_iff_le_comap.mpr (iSup_le fun i ↦
    Ideal.map_le_iff_le_comap.mp (le_iSup (fun j ↦ (s j).map f) i)))
    (iSup_le fun i ↦ Ideal.map_mono (le_iSup s i))

private lemma map_sigmaFinSuccEquiv_sigmaBlockIdeal (K : Type*) [CommRing K] (m : ℕ) {r : ℕ}
    (α : Fin (r + 1) → Type*) (I : ∀ i : Fin (r + 1), Ideal (MvPolynomial (Fin m × α i) K)) :
    ((sigmaBlockIdeal K m (fun i : Fin r ↦ α i.castSucc) (fun i ↦ I i.castSucc)).map
          (rename (Prod.map id (Sum.inl : _ → _ ⊕ α (Fin.last r)))).toRingHom ⊔
        (I (Fin.last r)).map
          (rename (Prod.map id (Sum.inr : _ → (Σ i : Fin r, α i.castSucc) ⊕ _))).toRingHom).map
        (renameEquiv K (Equiv.prodCongr (Equiv.refl (Fin m)) (sigmaFinSuccEquiv α))).toRingHom =
      sigmaBlockIdeal K m α I := by
  let eProd := Equiv.prodCongr (Equiv.refl (Fin m)) (sigmaFinSuccEquiv α)
  let blk (j : Fin (r + 1)) := (I j).map (rename (Prod.map id (Sigma.mk j))).toRingHom
  rw [Ideal.map_sup, show ((sigmaBlockIdeal K m (fun i : Fin r ↦ α i.castSucc)
        (fun i ↦ I i.castSucc)).map (rename (Prod.map id Sum.inl)).toRingHom).map
        (renameEquiv K eProd).toRingHom = ⨆ i : Fin r, blk i.castSucc by
      dsimp only [sigmaBlockIdeal, blk]; rw [ideal_map_iSup, ideal_map_iSup]
      refine iSup_congr fun i ↦ ?_; rw [Ideal.map_map, Ideal.map_map]
      exact congrArg (fun f ↦ (I i.castSucc).map f) (MvPolynomial.ringHom_ext
        (fun _ ↦ by simp) (fun ⟨_, _⟩ ↦ by simp [eProd, sigmaFinSuccEquiv])),
    show ((I (Fin.last r)).map (rename (Prod.map id Sum.inr)).toRingHom).map
        (renameEquiv K eProd).toRingHom = blk (Fin.last r) by
      dsimp only [blk]; rw [Ideal.map_map]
      exact congrArg (fun f ↦ (I (Fin.last r)).map f) (MvPolynomial.ringHom_ext
        (fun _ ↦ by simp) (fun ⟨_, _⟩ ↦ by simp [eProd, sigmaFinSuccEquiv]))]
  exact le_antisymm (sup_le (iSup_le fun i ↦ le_iSup blk i.castSucc)
    (le_iSup blk (Fin.last r))) (iSup_le (Fin.lastCases le_sup_right
    (fun j ↦ (le_iSup (fun k : Fin r ↦ blk k.castSucc) j).trans le_sup_left)))

private lemma sigmaBlockIdeal_fin_properties (K : Type*) [Field K] (m : ℕ) :
    ∀ {r : ℕ} (α : Fin r → Type*) [∀ i, Finite (α i)]
      (I : ∀ i, Ideal (MvPolynomial (Fin m × α i) K)),
      (∀ i, (I i).IsHomogeneous (homogeneousSubmodule (Fin m × α i) K)) → (∀ i, I i ≠ ⊤) →
      sigmaBlockIdeal K m α I ≠ ⊤ ∧
        hilbertSeries K (sigmaBlockIdeal K m α I) = ∏ i : Fin r, hilbertSeries K (I i) ∧
        krullDimQuotient K (sigmaBlockIdeal K m α I) = ∑ i : Fin r, krullDimQuotient K (I i) ∧
        hilbertCoeff K (sigmaBlockIdeal K m α I) 0 = ∏ i : Fin r, hilbertCoeff K (I i) 0
  | 0, α, _, I, _, _ => by
    have _ : IsEmpty (Fin m × Σ i : Fin 0, α i) := ⟨fun ⟨_, ⟨i, _⟩⟩ ↦ Fin.elim0 i⟩
    let _ := Fintype.ofFinite (Fin m × Σ i : Fin 0, α i)
    have hc : Fintype.card (Fin m × Σ i : Fin 0, α i) = 0 := Fintype.card_eq_zero
    rw [show sigmaBlockIdeal K m α I = ⊥ from iSup_of_empty _]
    refine ⟨bot_ne_top, by rw [hilbertSeries_bot, hc, PowerSeries.invOneSubPow_zero,
        Units.val_one, Fin.prod_univ_zero],
      by rw [krullDimQuotient_bot, hc, Fin.sum_univ_zero],
      by rw [hilbertCoeff_bot, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim, Fin.prod_univ_zero]⟩
  | r + 1, α, hα, I, hI_hom, hI_ne => by
    let α' : Fin r → Type _ := fun i ↦ α i.castSucc
    let I' : ∀ i : Fin r, Ideal (MvPolynomial (Fin m × α' i) K) := fun i ↦ I i.castSucc
    have ih := sigmaBlockIdeal_fin_properties K m α' I'
      (fun i ↦ hI_hom i.castSucc) (fun i ↦ hI_ne i.castSucc)
    let L := sigmaBlockIdeal K m α' I'; let R := I (Fin.last r)
    have hL_hom := isHomogeneous_sigmaBlockIdeal K m α' I' (fun i ↦ hI_hom i.castSucc)
    have hR_hom := hI_hom (Fin.last r)
    let φ := renameEquiv K (Equiv.prodCongr (Equiv.refl (Fin m)) (sigmaFinSuccEquiv α))
    let S := L.map (rename (Prod.map id (Sum.inl : _ → _ ⊕ α (Fin.last r)))).toRingHom ⊔
      R.map (rename (Prod.map id (Sum.inr : _ → (Σ i : Fin r, α' i) ⊕ _))).toRingHom
    have hmap_S : S.map φ.toRingHom = sigmaBlockIdeal K m α I :=
      map_sigmaFinSuccEquiv_sigmaBlockIdeal K m α I
    have hS_ne : S ≠ ⊤ := fun htop ↦ by
      have h0 : hilbertFun K S 0 = 0 := by rw [htop, hilbertFun_top]
      dsimp only [S] at h0; rw [← map_prodInl_sup_map_prodInr_eq_map_renameEquiv K m L R,
        hilbertFun_map_renameEquiv, hilbertFun_map_inl_sup_map_inr K hL_hom hR_hom 0,
        Finset.Nat.antidiagonal_zero, Finset.sum_singleton] at h0
      nlinarith [one_le_hilbertFun_zero ih.1, one_le_hilbertFun_zero (hI_ne (.last r))]
    refine ⟨hmap_S ▸ ne_top_of_map_bijective φ.toRingHom φ.bijective hS_ne,
      by rw [← hmap_S, hilbertSeries_map_renameEquiv, hilbertSeries_map_prodInl_sup_map_prodInr
          K m hL_hom hR_hom, ih.2.1, Fin.prod_univ_castSucc],
      by rw [← hmap_S, krullDimQuotient_map_renameEquiv,
          krullDimQuotient_map_prodInl_sup_map_prodInr K m hL_hom hR_hom ih.1 (hI_ne (.last r)),
          ih.2.2.1, Fin.sum_univ_castSucc],
      by rw [← hmap_S, hilbertCoeff_map_renameEquiv, hilbertCoeff_zero_map_prodInl_sup_map_prodInr
          K m hL_hom hR_hom ih.1 (hI_ne (.last r)), ih.2.2.2, Fin.prod_univ_castSucc]⟩

end TensorProductsAndSigmaBlocks

/-! ### Invariants of `primeIdealCut` and `genBinomEdgeIdeal` -/

section CutSetPrimeAndIdealInvariants

private lemma primeIdealCut_eq_varIdeal_sup_and_invariants (K : Type*) [Field K] (m : ℕ)
    {V : Type*} [Finite V] (G : SimpleGraph V) (T : Set V) :
    let H := deleteVertices G T
    let α : H.ConnectedComponent → Type _ := fun C ↦ C
    let I : ∀ C : H.ConnectedComponent, Ideal (MvPolynomial (Fin m × α C) K) :=
      fun C ↦ genBinomEdgeIdeal K m (⊤ : SimpleGraph C)
    let Kcut := (sigmaBlockIdeal K m α I).map (renameEquiv K
      (Equiv.prodCongr (Equiv.refl (Fin m))
        H.verticesEquivSigmaConnectedComponent.symm)).toRingHom
    primeIdealCut K m G T = varIdeal K m {u : V | u ∈ T} ⊔
        Kcut.map (rename (Prod.map id (Subtype.val : {u : V // u ∉ T} → V))).toRingHom ∧
      Kcut ≠ ⊤ ∧
      Kcut.IsHomogeneous (homogeneousSubmodule (Fin m × {u : V // ¬ (u ∈ T)}) K) ∧
      hilbertSeries K Kcut = ∏ᶠ C : H.ConnectedComponent, hilbertSeries K (I C) ∧
      krullDimQuotient K Kcut = ∑ᶠ C : H.ConnectedComponent, krullDimQuotient K (I C) ∧
      hilbertCoeff K Kcut 0 = ∏ᶠ C : H.ConnectedComponent, hilbertCoeff K (I C) 0 := by
  intro H α I Kcut
  let φ := renameEquiv K (Equiv.prodCongr (Equiv.refl (Fin m))
    H.verticesEquivSigmaConnectedComponent.symm)
  let _ := Fintype.ofFinite H.ConnectedComponent
  let e : H.ConnectedComponent ≃ Fin (Fintype.card H.ConnectedComponent) := Fintype.equivFin _
  let α' : Fin (Fintype.card H.ConnectedComponent) → Type _ := fun i ↦ α (e.symm i)
  let I' : ∀ i, Ideal (MvPolynomial (Fin m × α' i) K) := fun i ↦ I (e.symm i)
  let eSigma : (Σ i, α (e.symm i)) ≃ (Σ C, α C) := e.symm.sigmaCongrLeft
  let ψ := renameEquiv K (Equiv.prodCongr (Equiv.refl (Fin m)) eSigma)
  have hcut : primeIdealCut K m G T = varIdeal K m {u : V | u ∈ T} ⊔
      Kcut.map (rename (Prod.map id Subtype.val)).toRingHom := by
    rw [primeIdealCut_eq_varIdeal_sup_iSup_connectedComponent]; congr 1
    dsimp only [Kcut, sigmaBlockIdeal]; rw [ideal_map_iSup, ideal_map_iSup]
    refine iSup_congr fun C ↦ ?_; rw [Ideal.map_map, Ideal.map_map]
    exact congrArg (fun f ↦ (I C).map f)
      (MvPolynomial.ringHom_ext (fun _ ↦ by simp) fun ⟨i, x⟩ ↦ by simp; rfl)
  have hblk (i : Fin (Fintype.card H.ConnectedComponent)) :
      ((I' i).map (rename (Prod.map id (Sigma.mk (β := α') i))).toRingHom).map ψ.toRingHom =
        (I (e.symm i)).map (rename (Prod.map id (Sigma.mk (e.symm i)))).toRingHom := by
    rw [Ideal.map_map]; exact congrArg (fun f ↦ (I' i).map f)
      (MvPolynomial.ringHom_ext (fun _ ↦ by simp [ψ]) (fun ⟨_, _⟩ ↦ by simp [ψ, eSigma]))
  have hmap : (sigmaBlockIdeal K m α' I').map ψ.toRingHom = sigmaBlockIdeal K m α I := by
    dsimp only [sigmaBlockIdeal]; rw [ideal_map_iSup]
    refine le_antisymm (iSup_le fun i ↦ (hblk i).le.trans (le_iSup
      (fun C : H.ConnectedComponent ↦
        (I C).map (rename (Prod.map id (Sigma.mk C))).toRingHom) (e.symm i)))
      (iSup_le fun C ↦ ?_)
    obtain ⟨i, rfl⟩ := e.symm.surjective C
    exact (hblk i).ge.trans (le_iSup (fun j : Fin (Fintype.card H.ConnectedComponent) ↦
      ((I' j).map (rename (Prod.map id (Sigma.mk (β := α') j))).toRingHom).map ψ.toRingHom) i)
  have hfin := sigmaBlockIdeal_fin_properties K m α' I'
    (fun _ ↦ isHomogeneous_genBinomEdgeIdeal K m _)
    (fun _ ↦ Ideal.Quotient.nontrivial_iff.mp (instNontrivialQuotientGenBinomEdgeIdeal K m _))
  have hK : Kcut = (sigmaBlockIdeal K m α I).map φ.toRingHom := rfl
  refine ⟨hcut, ne_top_of_map_bijective φ.toRingHom φ.bijective
      (hmap ▸ ne_top_of_map_bijective ψ.toRingHom ψ.bijective hfin.1),
    isHomogeneous_map_rename K _ (isHomogeneous_sigmaBlockIdeal K m α I
      (fun _ ↦ isHomogeneous_genBinomEdgeIdeal K m _)),
    by rw [hK, hilbertSeries_map_renameEquiv, ← hmap, hilbertSeries_map_renameEquiv, hfin.2.1,
        Fintype.prod_equiv e.symm _ (fun C ↦ hilbertSeries K (I C)) (fun _ ↦ rfl),
        ← finprod_eq_prod_of_fintype],
    by rw [hK, krullDimQuotient_map_renameEquiv, ← hmap, krullDimQuotient_map_renameEquiv,
        hfin.2.2.1, Fintype.sum_equiv e.symm _ (fun C ↦ krullDimQuotient K (I C)) (fun _ ↦ rfl),
        ← finsum_eq_sum_of_fintype],
    by rw [hK, hilbertCoeff_map_renameEquiv, ← hmap, hilbertCoeff_map_renameEquiv, hfin.2.2.2,
        Fintype.prod_equiv e.symm _ (fun C ↦ hilbertCoeff K (I C) 0) (fun _ ↦ rfl),
        ← finprod_eq_prod_of_fintype]⟩

/-- **Hilbert series of $P_T(m, G)$.** -/
theorem hilbertSeries_primeIdealCut (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (G : SimpleGraph V) (T : Set V) :
    hilbertSeries K (primeIdealCut K m G T) =
      ∏ᶠ C : (deleteVertices G T).ConnectedComponent,
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph C)) := by
  obtain ⟨hcut, _, hhom, hser, _⟩ := primeIdealCut_eq_varIdeal_sup_and_invariants K m G T
  rw [hcut, hilbertSeries_varIdeal_sup_map K m (· ∈ T) hhom, hser]

/-- `Fintype`-product variant of `hilbertSeries_primeIdealCut`. -/
theorem hilbertSeries_primeIdealCut_eq_prod (K : Type*) [Field K] (m : ℕ) {V : Type*} [Finite V]
    (G : SimpleGraph V) (T : Set V) [Fintype (deleteVertices G T).ConnectedComponent] :
    hilbertSeries K (primeIdealCut K m G T) =
      ∏ C : (deleteVertices G T).ConnectedComponent,
        hilbertSeries K (genBinomEdgeIdeal K m (⊤ : SimpleGraph C)) := by
  rw [hilbertSeries_primeIdealCut, finprod_eq_prod_of_fintype]

private lemma card_compl_set_eq {V : Type*} [Fintype V] (T : Set V)
    [Fintype {u : V // u ∉ T}] :
    Fintype.card {u : V // u ∉ T} = Fintype.card V - Nat.card T := by
  let _ := Classical.decPred (· ∈ T); let _ := Fintype.ofFinite {u : V // u ∈ T}
  have hsum : Fintype.card V = Fintype.card {u : V // u ∈ T} + Fintype.card {u : V // u ∉ T} :=
    (Fintype.card_congr (Equiv.Set.sumCompl T)).symm.trans Fintype.card_sum
  rw [Nat.card_eq_fintype_card]; change _ = Fintype.card V - Fintype.card {u : V // u ∈ T}; omega

private lemma compCount_le_card_compl {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Set V)
    [Fintype {u : V // u ∉ T}] : compCount G T ≤ Fintype.card {u : V // u ∉ T} := by
  let H := deleteVertices G T; let _ := Fintype.ofFinite H.ConnectedComponent
  let _ := fun C : H.ConnectedComponent ↦ Fintype.ofFinite C
  rw [compCount_eq_numComponents, numComponents_eq_fintype_card,
    Fintype.card_congr H.verticesEquivSigmaConnectedComponent, Fintype.card_sigma,
    show Fintype.card H.ConnectedComponent = ∑ _ : H.ConnectedComponent, 1 by simp]
  exact Finset.sum_le_sum fun C _ ↦ @Fintype.card_pos C _ (C.ind fun x ↦ ⟨⟨x, rfl⟩⟩)

private lemma mul_sub_comp_add_eq {m n c t : ℕ} (hm : 1 ≤ m) (hct : c ≤ n - t) (ht : t ≤ n) :
    ((m - 1) * c + (n - t)) + ((m - 1) * (n - c) + t) = m * n := by
  have h1 : (m - 1) * n + n = m * n :=
    (by ring : (m - 1) * n + n = (m - 1 + 1) * n).trans (by rw [Nat.sub_add_cancel hm])
  have h2 : (m - 1) * (n - c) + (m - 1) * c = (m - 1) * n := by
    rw [← mul_add, Nat.sub_add_cancel (hct.trans (Nat.sub_le _ _))]
  omega

/-- **Krull dimension of $S / P_T(m, G)$**. -/
theorem krullDimQuotient_primeIdealCut (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [Fintype V] (G : SimpleGraph V) (T : Set V) :
    krullDimQuotient K (primeIdealCut K m G T) =
      (m - 1) * compCount G T + (Fintype.card V - Nat.card T) := by
  let H := deleteVertices G T
  obtain ⟨hcut, hne, hhom, _, hdim, _⟩ := primeIdealCut_eq_varIdeal_sup_and_invariants K m G T
  rw [hcut, krullDimQuotient_varIdeal_sup_map K m (· ∈ T) hhom hne, hdim]
  let _ := Classical.decPred (· ∈ T); let _ := Fintype.ofFinite H.ConnectedComponent
  let _ := fun C : H.ConnectedComponent ↦ Fintype.ofFinite C
  have hterm (C : H.ConnectedComponent) : krullDimQuotient K
      (genBinomEdgeIdeal K m (⊤ : SimpleGraph C)) = (m - 1) + Fintype.card C := by
    have _ : Nonempty C := C.ind fun x ↦ ⟨⟨x, rfl⟩⟩
    have hpos : 1 ≤ Fintype.card C := Fintype.card_pos
    rw [krullDimQuotient_genBinomEdgeIdeal_top K hm C]; omega
  rw [finsum_eq_sum_of_fintype]; simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, smul_eq_mul]
  rw [mul_comm (Fintype.card H.ConnectedComponent) (m - 1), ← numComponents_eq_fintype_card H,
    ← compCount_eq_numComponents G T, ← Fintype.card_sigma,
    ← Fintype.card_congr H.verticesEquivSigmaConnectedComponent, card_compl_set_eq T]

/-- `Finset V` variant of `krullDimQuotient_primeIdealCut`. -/
theorem krullDimQuotient_primeIdealCut_finset (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    {V : Type*} [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    krullDimQuotient K (primeIdealCut K m G (T : Set V)) =
      (m - 1) * compCount G (T : Set V) + (Fintype.card V - T.card) := by
  rw [krullDimQuotient_primeIdealCut K hm G (T : Set V), Nat.card_coe_set_eq,
    Set.ncard_coe_finset]

/-- **Height of $P_T(m, G)$**. -/
theorem height_primeIdealCut (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V : Type*} [Fintype V]
    (G : SimpleGraph V) (T : Set V) :
    (primeIdealCut K m G T).height =
      (((m - 1) * (Fintype.card V - compCount G T) + Nat.card T : ℕ) : ℕ∞) := by
  rw [height_eq_natCast_sub_krullDimQuotient K (isPrime_primeIdealCut K m G T).ne_top,
    krullDimQuotient_primeIdealCut K hm G T, show Nat.card (Fin m × V) = m * Fintype.card V by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]]
  let _ := Classical.decPred (· ∈ T); let _ := Fintype.ofFinite {u : V // u ∈ T}
  have hc_le : compCount G T ≤ Fintype.card V - Nat.card T :=
    (compCount_le_card_compl G T).trans_eq (card_compl_set_eq T)
  have ht_le : Nat.card T ≤ Fintype.card V := by
    rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_of_injective _ Subtype.val_injective
  have hsum := mul_sub_comp_add_eq hm hc_le ht_le; congr 1; omega

/-- `Finset V` variant of `height_primeIdealCut`. -/
theorem height_primeIdealCut_finset (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [Fintype V] (G : SimpleGraph V) (T : Finset V) :
    (primeIdealCut K m G (T : Set V)).height =
      (((m - 1) * (Fintype.card V - compCount G (T : Set V)) + T.card : ℕ) : ℕ∞) := by
  rw [height_primeIdealCut K hm G (T : Set V), Nat.card_coe_set_eq, Set.ncard_coe_finset]

/-- **Multiplicity of $S / P_T(m, G)$**. -/
theorem hilbertCoeff_zero_primeIdealCut (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [Finite V] (G : SimpleGraph V) (T : Set V) :
    hilbertCoeff K (primeIdealCut K m G T) 0 =
      ∏ᶠ C : (deleteVertices G T).ConnectedComponent,
        ((m + Nat.card C - 2).choose (m - 1) : ℤ) := by
  obtain ⟨hcut, hne, hhom, _, _, hmul⟩ := primeIdealCut_eq_varIdeal_sup_and_invariants K m G T
  rw [hcut, hilbertCoeff_varIdeal_sup_map K m (· ∈ T) hhom hne 0, hmul]
  refine finprod_congr fun C ↦ ?_
  let _ := Fintype.ofFinite C; have _ : Nonempty C := C.ind fun x ↦ ⟨⟨x, rfl⟩⟩
  rw [hilbertCoeff_zero_genBinomEdgeIdeal_top K hm C, Nat.card_eq_fintype_card]

/-- `Fintype`-product variant of `hilbertCoeff_zero_primeIdealCut`. -/
theorem hilbertCoeff_zero_primeIdealCut_eq_prod (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    {V : Type*} [Finite V] (G : SimpleGraph V) (T : Set V)
    [Fintype (deleteVertices G T).ConnectedComponent]
    [∀ C : (deleteVertices G T).ConnectedComponent, Fintype C] :
    hilbertCoeff K (primeIdealCut K m G T) 0 =
      ∏ C : (deleteVertices G T).ConnectedComponent,
        ((m + Fintype.card C - 2).choose (m - 1) : ℤ) := by
  rw [hilbertCoeff_zero_primeIdealCut K hm G T, finprod_eq_prod_of_fintype]
  exact Finset.prod_congr rfl fun C _ ↦ by rw [Nat.card_eq_fintype_card]

/-- If every connected component of `G \ T` is a singleton, then `e_0(S / P_T(m, G)) = 1`. -/
theorem hilbertCoeff_zero_primeIdealCut_eq_one_of_card_eq_one (K : Type*) [Field K] {m : ℕ}
    (hm : 1 ≤ m) {V : Type*} [Finite V] (G : SimpleGraph V) (T : Set V)
    (h1 : ∀ C : (deleteVertices G T).ConnectedComponent, Nat.card C = 1) :
    hilbertCoeff K (primeIdealCut K m G T) 0 = 1 := by
  rw [hilbertCoeff_zero_primeIdealCut K hm G T]
  exact finprod_eq_one_of_forall_eq_one fun C ↦ by
    rw [h1 C, show m + 1 - 2 = m - 1 by omega, Nat.choose_self, Nat.cast_one]

/-- **Krull dimension of $S / J_{m, G}$**. -/
theorem krullDimQuotient_genBinomEdgeIdeal (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m)
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    krullDimQuotient K (genBinomEdgeIdeal K m G) =
      (cutSets G).sup fun T ↦ (m - 1) * compCount G (T : Set V) + (Fintype.card V - T.card) := by
  rw [genBinomEdgeIdeal_eq_biInf_cutSets, ← Finset.inf_eq_iInf, krullDimQuotient_finsetInf]
  exact Finset.sup_congr rfl fun T _ ↦ krullDimQuotient_primeIdealCut_finset K hm G T

/-- **Height of $J_{m, G}$**. -/
theorem height_genBinomEdgeIdeal (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [Fintype V] (G : SimpleGraph V) :
    (genBinomEdgeIdeal K m G).height =
      (((cutSets G).inf' ⟨∅, empty_mem_cutSets G⟩ fun T ↦
        (m - 1) * (Fintype.card V - compCount G (T : Set V)) + T.card : ℕ) : ℕ∞) := by
  have hne_cut : (cutSets G).Nonempty := ⟨∅, empty_mem_cutSets G⟩
  rw [height_eq_natCast_sub_krullDimQuotient K
      (Ideal.Quotient.nontrivial_iff.mp (instNontrivialQuotientGenBinomEdgeIdeal K m G)),
    krullDimQuotient_genBinomEdgeIdeal K hm G, show Nat.card (Fin m × V) = m * Fintype.card V by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin],
    ← Finset.sup'_eq_sup hne_cut]
  congr 1
  let dimT : Finset V → ℕ := fun T ↦ (m - 1) * compCount G (T : Set V) + (Fintype.card V - T.card)
  let htT : Finset V → ℕ := fun T ↦ (m - 1) * (Fintype.card V - compCount G (T : Set V)) + T.card
  have hsumT (T : Finset V) : dimT T + htT T = m * Fintype.card V := by
    let _ := Classical.decPred (· ∈ (T : Set V))
    have hc := compCount_le_card_compl G (T : Set V)
    rw [card_compl_set_eq, Nat.card_coe_set_eq, Set.ncard_coe_finset] at hc
    exact mul_sub_comp_add_eq hm hc (Finset.card_le_univ T)
  obtain ⟨T₁, hT₁, _⟩ := (cutSets G).exists_mem_eq_sup' hne_cut dimT
  obtain ⟨T₂, hT₂, _⟩ := (cutSets G).exists_mem_eq_inf' hne_cut htT
  have hle1 := Finset.inf'_le htT hT₁; have hle2 := Finset.le_sup' dimT hT₂
  have hs1 := hsumT T₁; have hs2 := hsumT T₂
  change m * Fintype.card V - (cutSets G).sup' hne_cut dimT = (cutSets G).inf' hne_cut htT; omega

/-- Natural-number height formula for `genBinomEdgeIdeal K m G` when `1 ≤ m`. -/
theorem height_toNat_genBinomEdgeIdeal (K : Type*) [Field K] {m : ℕ} (hm : 1 ≤ m) {V : Type*}
    [Fintype V] (G : SimpleGraph V) :
    (genBinomEdgeIdeal K m G).height.toNat =
      (cutSets G).inf' ⟨∅, empty_mem_cutSets G⟩ fun T ↦
        (m - 1) * (Fintype.card V - compCount G (T : Set V)) + T.card := by
  rw [height_genBinomEdgeIdeal K hm G, ENat.toNat_natCast]

/-- **Multiplicity of $S / J_{m, G}$ in terms of cut-set primes** for `2 ≤ m`. -/
theorem hilbertCoeff_zero_genBinomEdgeIdeal_eq_sum_cutSets (K : Type*) [Field K] {m : ℕ}
    (hm : 2 ≤ m) {V : Type*} [Fintype V] (G : SimpleGraph V) :
    hilbertCoeff K (genBinomEdgeIdeal K m G) 0 =
      ∑ T ∈ (cutSets G).filter (fun T : Finset V ↦
          krullDimQuotient K (primeIdealCut K m G (T : Set V)) =
            krullDimQuotient K (genBinomEdgeIdeal K m G)),
        hilbertCoeff K (primeIdealCut K m G (T : Set V)) 0 := by
  classical
  let f : Finset V → Ideal (MvPolynomial (Fin m × V) K) := fun T ↦ primeIdealCut K m G (T : Set V)
  let P : Ideal (MvPolynomial (Fin m × V) K) → Prop :=
    fun Q ↦ krullDimQuotient K Q = krullDimQuotient K (genBinomEdgeIdeal K m G)
  rw [hilbertCoeff_zero_of_isMinimalPrimaryDecomposition K
      (Ideal.Quotient.nontrivial_iff.mp (instNontrivialQuotientGenBinomEdgeIdeal K m G))
      (isMinimalPrimaryDecomposition_genBinomEdgeIdeal K hm G) (by
        rintro Q hQ; obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hQ
        exact isHomogeneous_primeIdealCut K m G (T : Set V)),
    show ((cutSets G).image f).filter P = ((cutSets G).filter (fun T ↦ P (f T))).image f by
      ext Q; simp only [Finset.mem_filter, Finset.mem_image]
      exact ⟨fun ⟨⟨T, hT, hTf⟩, hQP⟩ ↦ ⟨T, ⟨hT, hTf ▸ hQP⟩, hTf⟩,
        fun ⟨T, ⟨hT, hTP⟩, hTf⟩ ↦ ⟨⟨T, hT, hTf⟩, hTf ▸ hTP⟩⟩]
  exact Finset.sum_image fun T₁ _ T₂ hT₂ hEq ↦
    (primeIdealCut_eq_primeIdealCut_iff hm (Finset.mem_filter.mp hT₂).1).mp hEq

/-- **Explicit combinatorial multiplicity of $S / J_{m, G}$** for `2 ≤ m`. -/
theorem hilbertCoeff_zero_genBinomEdgeIdeal (K : Type*) [Field K] {m : ℕ} (hm : 2 ≤ m)
    {V : Type*} [Fintype V] (G : SimpleGraph V) :
    hilbertCoeff K (genBinomEdgeIdeal K m G) 0 =
      ∑ T ∈ (cutSets G).filter (fun T : Finset V ↦
          (m - 1) * compCount G (T : Set V) + (Fintype.card V - T.card) =
            krullDimQuotient K (genBinomEdgeIdeal K m G)),
        ∏ᶠ C : (deleteVertices G (T : Set V)).ConnectedComponent,
          ((m + Nat.card C - 2).choose (m - 1) : ℤ) := by
  have hm1 : 1 ≤ m := by omega
  rw [hilbertCoeff_zero_genBinomEdgeIdeal_eq_sum_cutSets K hm G,
    Finset.filter_congr fun T _ ↦ by rw [krullDimQuotient_primeIdealCut_finset K hm1 G T]]
  exact Finset.sum_congr rfl fun T _ ↦ hilbertCoeff_zero_primeIdealCut K hm1 G (T : Set V)

end CutSetPrimeAndIdealInvariants

/-! ### Disjoint graph sums `G₁ ⊕g G₂` -/

section DisjointGraphSum

private lemma ne_top_genBinomEdgeIdeal (K : Type*) [Field K] (m : ℕ) {V : Type*}
    (G : SimpleGraph V) : genBinomEdgeIdeal K m G ≠ ⊤ :=
  Ideal.Quotient.nontrivial_iff.mp (instNontrivialQuotientGenBinomEdgeIdeal K m G)

/-- The generalized binomial edge ideal of a disjoint graph sum `G₁ ⊕g G₂`. -/
theorem genBinomEdgeIdeal_sum (K : Type*) [CommRing K] (m : ℕ) {V₁ V₂ : Type*}
    (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    genBinomEdgeIdeal K m (G₁ ⊕g G₂) =
      (genBinomEdgeIdeal K m G₁).map
          (rename (Prod.map id (Sum.inl : V₁ → V₁ ⊕ V₂))).toRingHom ⊔
        (genBinomEdgeIdeal K m G₂).map
          (rename (Prod.map id (Sum.inr : V₂ → V₁ ⊕ V₂))).toRingHom := by
  rw [genBinomEdgeIdeal_eq_span, genBinomEdgeIdeal_eq_span, genBinomEdgeIdeal_eq_span,
    Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
  congr 1; ext p; simp only [Set.mem_union, Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, ?_⟩
  · rintro ⟨i₁, i₂, x, y, hi, hadj, rfl⟩; cases x <;> cases y
    · exact Or.inl ⟨_, ⟨i₁, i₂, _, _, hi, SimpleGraph.sum_adj_inl.mp hadj, rfl⟩, by simp⟩
    · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj).elim
    · exact (SimpleGraph.not_adj_sum_inl_inr _ _ hadj.symm).elim
    · exact Or.inr ⟨_, ⟨i₁, i₂, _, _, hi, SimpleGraph.sum_adj_inr.mp hadj, rfl⟩, by simp⟩
  · rintro (⟨_, ⟨i₁, i₂, u₁, u₂, hi, hadj, rfl⟩, rfl⟩ |
      ⟨_, ⟨i₁, i₂, v₁, v₂, hi, hadj, rfl⟩, rfl⟩)
    · exact ⟨i₁, i₂, .inl u₁, .inl u₂, hi, SimpleGraph.sum_adj_inl.mpr hadj, by simp⟩
    · exact ⟨i₁, i₂, .inr v₁, .inr v₂, hi, SimpleGraph.sum_adj_inr.mpr hadj, by simp⟩

/-- Multiplicativity of `hilbertSeries` for disjoint graph sums `G₁ ⊕g G₂`. -/
theorem hilbertSeries_genBinomEdgeIdeal_sum (K : Type*) [Field K] (m : ℕ) {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    hilbertSeries K (genBinomEdgeIdeal K m (G₁ ⊕g G₂)) =
      hilbertSeries K (genBinomEdgeIdeal K m G₁) *
        hilbertSeries K (genBinomEdgeIdeal K m G₂) :=
  (genBinomEdgeIdeal_sum K m G₁ G₂).symm ▸ hilbertSeries_map_prodInl_sup_map_prodInr K m
    (isHomogeneous_genBinomEdgeIdeal K m G₁) (isHomogeneous_genBinomEdgeIdeal K m G₂)

/-- Additivity of `krullDimQuotient` for disjoint graph sums `G₁ ⊕g G₂`. -/
theorem krullDimQuotient_genBinomEdgeIdeal_sum (K : Type*) [Field K] (m : ℕ) {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    krullDimQuotient K (genBinomEdgeIdeal K m (G₁ ⊕g G₂)) =
      krullDimQuotient K (genBinomEdgeIdeal K m G₁) +
        krullDimQuotient K (genBinomEdgeIdeal K m G₂) :=
  (genBinomEdgeIdeal_sum K m G₁ G₂).symm ▸ krullDimQuotient_map_prodInl_sup_map_prodInr K m
    (isHomogeneous_genBinomEdgeIdeal K m G₁) (isHomogeneous_genBinomEdgeIdeal K m G₂)
    (ne_top_genBinomEdgeIdeal K m G₁) (ne_top_genBinomEdgeIdeal K m G₂)

/-- Multiplicativity of `hilbertNumerator` for disjoint graph sums `G₁ ⊕g G₂`. -/
theorem hilbertNumerator_genBinomEdgeIdeal_sum (K : Type*) [Field K] (m : ℕ) {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    hilbertNumerator K (genBinomEdgeIdeal K m (G₁ ⊕g G₂)) =
      hilbertNumerator K (genBinomEdgeIdeal K m G₁) *
        hilbertNumerator K (genBinomEdgeIdeal K m G₂) :=
  (genBinomEdgeIdeal_sum K m G₁ G₂).symm ▸ hilbertNumerator_map_prodInl_sup_map_prodInr K m
    (isHomogeneous_genBinomEdgeIdeal K m G₁) (isHomogeneous_genBinomEdgeIdeal K m G₂)
    (ne_top_genBinomEdgeIdeal K m G₁) (ne_top_genBinomEdgeIdeal K m G₂)

/-- Multiplicativity of `e_0` (`hilbertCoeff ... 0`) for disjoint graph sums `G₁ ⊕g G₂`. -/
theorem hilbertCoeff_zero_genBinomEdgeIdeal_sum (K : Type*) [Field K] (m : ℕ) {V₁ V₂ : Type*}
    [Finite V₁] [Finite V₂] (G₁ : SimpleGraph V₁) (G₂ : SimpleGraph V₂) :
    hilbertCoeff K (genBinomEdgeIdeal K m (G₁ ⊕g G₂)) 0 =
      hilbertCoeff K (genBinomEdgeIdeal K m G₁) 0 *
        hilbertCoeff K (genBinomEdgeIdeal K m G₂) 0 :=
  (genBinomEdgeIdeal_sum K m G₁ G₂).symm ▸ hilbertCoeff_zero_map_prodInl_sup_map_prodInr K m
    (isHomogeneous_genBinomEdgeIdeal K m G₁) (isHomogeneous_genBinomEdgeIdeal K m G₂)
    (ne_top_genBinomEdgeIdeal K m G₁) (ne_top_genBinomEdgeIdeal K m G₂)

end DisjointGraphSum

end Papers.arxiv_2609_12730
