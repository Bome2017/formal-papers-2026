module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deep Bhattacharjee, Priyabrata Mandal,
   Ushashi Bhattacharya, "Spectral Algebras of Abelian Cayley Graphs", arXiv:2609.09222v1,
   https://arxiv.org/abs/2609.09222v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_09222.MainDecomposition
public import Papers.arxiv_2609_09222.IntegralAndBoseMesner
public import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Shared Algebraic Helpers for Cayley Spectral Algebras

This module collects reusable spectral, character, cyclotomic, and quotient-ring lemmas used
across the invariants, spectral-gap, and worked-example modules of `arXiv:2609.09222`:

- **Matrix polynomial evaluation and complex descent** (`matrix_map_pow_alg`,
  `aeval_matrix_map_alg`, `aeval_int_matrix_eq_zero`, `finrank_spectralAlgebra_rat_eq_complex`,
  `adjMatrix_mulVec_addChar_complex`, `finrank_spectralAlgebra_rat_eq_card_image_charSum`,
  `aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum`).
- **Minimal polynomials and Wedderburn factor comparison** (`exists_equiv_of_multiset_map_eq`,
  `multiset_eq_of_rel_associated_of_monic`, `piField_maximalIdeal_eq_ker_proj`,
  `piFieldEquivFactors`, `finrank_eq_one_of_algHom_coprime_cyclotomic`,
  `minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec`,
  `card_orbitPartition_eq_of_minpoly_eq_prod`).
- **Cyclic characters and CRT quotient equivalences** (`zmodAddChar`, `zmodAddChar_apply`,
  `zmodAddChar_surjective`, `quotientSpanProdEquivPiQuotient`, `quotientSpanXSubCAlgEquiv`,
  `prodCongrAlgEquiv`, `twoFactorProdAlgEquiv`, `threeFactorProdAlgEquiv`,
  `fourFactorProdAlgEquiv`, `card_idempotent_of_algEquiv`).

## Main declarations

- `Papers.arxiv_2609_09222.isSymmetricConnectionSet_of_finset`,
  `Papers.arxiv_2609_09222.matrix_map_pow_alg`,
  `Papers.arxiv_2609_09222.aeval_matrix_map_alg`,
  `Papers.arxiv_2609_09222.aeval_int_matrix_eq_zero`,
  `Papers.arxiv_2609_09222.finrank_spectralAlgebra_rat_eq_complex`,
  `Papers.arxiv_2609_09222.adjMatrix_mulVec_addChar_complex`,
  `Papers.arxiv_2609_09222.finrank_spectralAlgebra_rat_eq_card_image_charSum`,
  `Papers.arxiv_2609_09222.aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum`.
- `Papers.arxiv_2609_09222.exists_equiv_of_multiset_map_eq`,
  `Papers.arxiv_2609_09222.multiset_eq_of_rel_associated_of_monic`,
  `Papers.arxiv_2609_09222.piField_maximalIdeal_eq_ker_proj`,
  `Papers.arxiv_2609_09222.piFieldEquivFactors`,
  `Papers.arxiv_2609_09222.finrank_eq_one_of_algHom_coprime_cyclotomic`,
  `Papers.arxiv_2609_09222.zmodAddChar`,
  `Papers.arxiv_2609_09222.zmodAddChar_apply`,
  `Papers.arxiv_2609_09222.zmodAddChar_surjective`,
  `Papers.arxiv_2609_09222.minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec`,
  `Papers.arxiv_2609_09222.card_orbitPartition_eq_of_minpoly_eq_prod`.
- `Papers.arxiv_2609_09222.quotientSpanProdEquivPiQuotient`,
  `Papers.arxiv_2609_09222.quotientSpanXSubCAlgEquiv`,
  `Papers.arxiv_2609_09222.prodCongrAlgEquiv`,
  `Papers.arxiv_2609_09222.twoFactorProdAlgEquiv`,
  `Papers.arxiv_2609_09222.threeFactorProdAlgEquiv`,
  `Papers.arxiv_2609_09222.fourFactorProdAlgEquiv`,
  `Papers.arxiv_2609_09222.card_idempotent_of_algEquiv`.

## Source correspondence

Supports the formalization of `Spec_Clay.tex`
(`arXiv:2609.09222`, Sections 13, 15, 18, 20, 21, and 23).
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

section ConnectionSetAndMatrixEval

/-- Construct `IsSymmetricConnectionSet` for a finite subset `S` from `0 ∉ S` and closure under
negation. -/
theorem isSymmetricConnectionSet_of_finset {G : Type*} [AddCommGroup G] (S : Finset G)
    (h0 : (0 : G) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) :
    IsSymmetricConnectionSet (S : Set G) :=
  ⟨h0, Set.ext fun x ↦ ⟨fun hx ↦ by simpa using hneg (-x) hx,
    fun hx ↦ by simpa [Set.mem_neg] using hneg x hx⟩⟩

/-- Matrix entrywise ring homomorphism commutes with matrix powers. -/
theorem matrix_map_pow_alg {K L n : Type*} [Semiring K] [Semiring L] [Fintype n] [DecidableEq n]
    (i : K →+* L) (A : Matrix n n K) (k : ℕ) :
    (A.map i) ^ k = (A ^ k).map i := by
  induction k with
  | zero =>
    ext u v
    by_cases huv : u = v <;> simp [huv]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext u v
    simp [Matrix.mul_apply, map_sum, map_mul]

/-- Matrix entrywise commutative ring homomorphism commutes with polynomial evaluation
`Polynomial.aeval`. -/
theorem aeval_matrix_map_alg {K L n : Type*} [CommRing K] [CommRing L] [Fintype n] [DecidableEq n]
    (i : K →+* L) (A : Matrix n n K) (p : K[X]) :
    Polynomial.aeval (A.map i) (p.map i) = (Polynomial.aeval A p).map i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.map_add, map_add, ihp, ihq]
    ext u v
    simp
  | monomial k c =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, matrix_map_pow_alg]
    ext u v
    by_cases huv : u = v <;> simp [huv]

/-- Descend polynomial vanishing `p(A_int) = 0` from `ℤ` to `ℚ`. -/
theorem aeval_int_matrix_eq_zero {n : Type*} [Fintype n] [DecidableEq n]
    (A : Matrix n n ℚ) (A_int : Matrix n n ℤ)
    (hA : A = A_int.map (Int.castRingHom ℚ)) (P : ℚ[X]) (P_int : ℤ[X])
    (hP : P = P_int.map (Int.castRingHom ℚ)) (h0 : Polynomial.aeval A_int P_int = 0) :
    Polynomial.aeval A P = 0 := by
  rw [hA, hP, aeval_matrix_map_alg (Int.castRingHom ℚ) A_int P_int, h0]
  ext u v
  simp

/-- The dimension of the spectral algebra of a finite simple graph is the same over `ℚ` and over
`ℂ`. -/
theorem finrank_spectralAlgebra_rat_eq_complex {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Module.finrank ℚ (spectralAlgebra ℚ Γ) = Module.finrank ℂ (spectralAlgebra ℂ Γ) := by
  let i : ℚ →+* ℂ := algebraMap ℚ ℂ
  let A : Matrix V V ℚ := Γ.adjMatrix ℚ
  let AC : Matrix V V ℂ := Γ.adjMatrix ℂ
  have hAC : AC = A.map i := by
    ext u v
    simp [AC, A, adjMatrix_apply]
  have haevC : Polynomial.aeval AC ((minpoly ℚ A).map i) = 0 := by
    rw [hAC, aeval_matrix_map_alg, minpoly.aeval ℚ A]
    ext; simp
  have hdvdC : minpoly ℂ AC ∣ (minpoly ℚ A).map i := minpoly.dvd ℂ AC haevC
  have hle₁ : (minpoly ℂ AC).natDegree ≤ (minpoly ℚ A).natDegree := by
    calc
      (minpoly ℂ AC).natDegree ≤ ((minpoly ℚ A).map i).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvdC
          ((minpoly.monic (Algebra.IsIntegral.isIntegral A)).map i).ne_zero
      _ = (minpoly ℚ A).natDegree :=
        (minpoly.monic (Algebra.IsIntegral.isIntegral A)).natDegree_map i
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℂ))
  have hπ_one : π 1 = 1 := by
    simpa using DFunLike.congr_fun hπ (1 : ℚ)
  let q := minpoly ℂ AC
  set d := q.natDegree
  let qQ : ℚ[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (π (q.coeff k))
  have hqQ_deg_le : qQ.natDegree ≤ d := by
    refine le_trans (Polynomial.natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    exact ⟨Nat.zero_le d, fun k hk ↦
      le_trans (Polynomial.natDegree_monomial_le _)
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))⟩
  have hcoeff_sum : ∀ (s : Finset ℕ) (g : ℕ → ℚ[X]) (n : ℕ),
      (∑ k ∈ s, g k).coeff n = ∑ k ∈ s, (g k).coeff n := by
    intro s g n
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha _ => simp [Finset.sum_insert ha]
  have hqQ_coeff_d : qQ.coeff d = 1 := by
    dsimp [qQ]
    rw [hcoeff_sum, Finset.sum_eq_single d]
    · rw [Polynomial.coeff_monomial_same,
        (minpoly.monic (Algebra.IsIntegral.isIntegral AC)).coeff_natDegree, hπ_one]
    · intro k _ hk
      simp [Polynomial.coeff_monomial, hk]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self d))).elim
  have hqQ_monic : qQ.Monic :=
    Polynomial.monic_of_natDegree_le_of_coeff_eq_one d hqQ_deg_le hqQ_coeff_d
  have haevQ : Polynomial.aeval A qQ = 0 := by
    have haevC0 := minpoly.aeval ℂ AC
    rw [Polynomial.aeval_eq_sum_range] at haevC0
    ext u v
    have huv := congrArg π (congrFun (congrFun haevC0 u) v)
    simp only [Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul, map_zero,
      Matrix.zero_apply] at huv
    simp only [qQ, map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.sum_apply, Matrix.zero_apply]
    refine Eq.trans ?_ huv
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hpow : (AC ^ k) u v = i ((A ^ k) u v) := by
      rw [hAC, matrix_map_pow_alg, Matrix.map_apply]
    have hterm : ((π (q.coeff k) • (1 : Matrix V V ℚ)) * A ^ k) u v =
        π (q.coeff k) * (A ^ k) u v := by
      rw [Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [hterm, hpow, mul_comm (q.coeff k), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  have hle₂ : (minpoly ℚ A).natDegree ≤ d :=
    le_trans (Polynomial.natDegree_le_of_dvd (minpoly.dvd ℚ A haevQ) hqQ_monic.ne_zero)
      hqQ_deg_le
  rw [finrank_spectralAlgebra_eq_natDegree_minpoly, finrank_spectralAlgebra_eq_natDegree_minpoly]
  exact le_antisymm hle₂ hle₁

/-- Over `ℂ`, every additive character `ψ` is an eigenvector of the adjacency matrix of
`addCayley S` with eigenvalue `charSum S ψ`. -/
theorem adjMatrix_mulVec_addChar_complex {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] (ψ : AddChar G ℂ) :
    (SimpleGraph.addCayley (S : Set G)).adjMatrix ℂ *ᵥ (ψ : G → ℂ) =
      charSum S ψ • (ψ : G → ℂ) := by
  classical
  ext h
  rw [adjMatrix_addCayley_eq_sum_translationMatrix ℂ S hS, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, translationMatrix_apply, ite_mul,
    one_mul, zero_mul, Pi.smul_apply, smul_eq_mul, charSum_def]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (h + s)]
  · simp [AddChar.map_add_eq_mul, mul_comm]
  · intro h' _ hh'
    simp [hh']
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private lemma aeval_addCayley_adjMatrix_complex_mulVec {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] (f : ℂ[X]) (ψ : AddChar G ℂ) :
    Polynomial.aeval ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℂ) f *ᵥ (ψ : G → ℂ) =
      f.eval (charSum S ψ) • (ψ : G → ℂ) := by
  set A : Matrix G G ℂ := (SimpleGraph.addCayley (S : Set G)).adjMatrix ℂ
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => simp [Matrix.add_mulVec, ihp, ihq, add_smul]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Polynomial.eval_monomial, mul_smul]
    have hpow : (A ^ n) *ᵥ (ψ : G → ℂ) = (charSum S ψ ^ n) • (ψ : G → ℂ) := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, ← Matrix.mulVec_mulVec, adjMatrix_mulVec_addChar_complex S hS ψ,
          Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
    rw [smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow]

private lemma aeval_addCayley_adjMatrix_complex_eq_zero_of_forall_charSum {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] (f : ℂ[X])
    (hf : ∀ ψ : AddChar G ℂ, f.eval (charSum S ψ) = 0) :
    Polynomial.aeval ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℂ) f = 0 := by
  classical
  ext h h'
  let hbasis := AddChar.complexBasis G
  have hvec : ∀ ψ : AddChar G ℂ,
      (Polynomial.aeval ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℂ) f *ᵥ
        (ψ : G → ℂ)) h = 0 := by
    intro ψ
    rw [aeval_addCayley_adjMatrix_complex_mulVec hS f ψ, hf ψ, zero_smul, Pi.zero_apply]
  have hcoe : ∀ ψ : AddChar G ℂ, (hbasis ψ : G → ℂ) = (ψ : G → ℂ) := fun ψ ↦
    AddChar.complexBasis_apply ψ
  have hsing : (Pi.single h' (1 : ℂ) : G → ℂ) =
      ∑ ψ : AddChar G ℂ, hbasis.repr (Pi.single h' 1) ψ • (ψ : G → ℂ) := by
    have hr : ∑ ψ : AddChar G ℂ, hbasis.repr (Pi.single h' 1) ψ • hbasis ψ =
        Pi.single h' (1 : ℂ) := hbasis.sum_repr (Pi.single h' (1 : ℂ))
    simp_rw [hcoe] at hr
    exact hr.symm
  have hcol : (Polynomial.aeval ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℂ) f *ᵥ
      Pi.single h' (1 : ℂ)) h = 0 := by
    rw [hsing, Matrix.mulVec_sum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun ψ _ ↦ ?_
    rw [Matrix.mulVec_smul, Pi.smul_apply, hvec ψ, smul_zero]
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol

/-- If a polynomial $p \in \mathbb{Q}[X]$ vanishes at every complex character sum
$\lambda_\psi$ ($\psi \in \widehat{G}$), then $p(A) = 0$ for the rational adjacency matrix
$A$ of $\mathrm{Cay}(G, S)$. -/
theorem aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (p : ℚ[X])
    (hp : ∀ ψ : AddChar G ℂ,
      Polynomial.eval (charSum S ψ) (p.map (algebraMap ℚ ℂ)) = 0) :
    Polynomial.aeval ((addCayley (S : Set G)).adjMatrix ℚ) p = 0 := by
  let i : ℚ →+* ℂ := algebraMap ℚ ℂ
  have hAC : (addCayley (S : Set G)).adjMatrix ℂ =
      ((addCayley (S : Set G)).adjMatrix ℚ).map i := by
    ext u v
    simp [adjMatrix_apply]
  have hmap0 : (Polynomial.aeval ((addCayley (S : Set G)).adjMatrix ℚ) p).map i = 0 := by
    rw [← aeval_matrix_map_alg i _ p, ← hAC]
    exact aeval_addCayley_adjMatrix_complex_eq_zero_of_forall_charSum hS (p.map i) hp
  ext u v
  exact (FaithfulSMul.algebraMap_injective ℚ ℂ)
    (by simpa [i] using congrFun (congrFun hmap0 u) v)

/-- The `ℚ`-dimension of the rational spectral algebra of `addCayley S` equals the number of
distinct complex character sums `{charSum S ψ : ψ : AddChar G ℂ}`. -/
theorem finrank_spectralAlgebra_rat_eq_card_image_charSum {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) =
      (Finset.univ.image (charSum S : AddChar G ℂ → ℂ)).card := by
  classical
  rw [finrank_spectralAlgebra_rat_eq_complex]
  set A : Matrix G G ℂ := (SimpleGraph.addCayley (S : Set G)).adjMatrix ℂ
  set Λ : Finset ℂ := Finset.univ.image (charSum S : AddChar G ℂ → ℂ)
  set P : ℂ[X] := ∏ lam ∈ Λ, (X - Polynomial.C lam)
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun lam _ ↦ monic_X_sub_C lam
  have hP_deg : P.natDegree = Λ.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun lam _ ↦ monic_X_sub_C lam]
    simp
  have hP_aeval : Polynomial.aeval A P = 0 := by
    refine aeval_addCayley_adjMatrix_complex_eq_zero_of_forall_charSum hS P fun ψ ↦ ?_
    have hmem : charSum S ψ ∈ Λ := Finset.mem_image_of_mem _ (Finset.mem_univ ψ)
    simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
    exact Finset.prod_eq_zero hmem (sub_self _)
  have hdvd1 : minpoly ℂ A ∣ P := minpoly.dvd ℂ A hP_aeval
  have hdvd2 : P ∣ minpoly ℂ A := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C (fun _ _ h ↦ h) hab
    · intro lam hlam
      rcases Finset.mem_image.mp hlam with ⟨ψ, _, rfl⟩
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      have h0 := congr_fun (aeval_addCayley_adjMatrix_complex_mulVec hS (minpoly ℂ A) ψ) 0
      rw [minpoly.aeval ℂ A, Matrix.zero_mulVec, Pi.zero_apply, Pi.smul_apply,
        AddChar.map_zero_eq_one, smul_eq_mul, mul_one] at h0
      exact h0.symm
  have hmin_eq : minpoly ℂ A = P :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral A))
      hP_monic (associated_of_dvd_dvd hdvd1 hdvd2)
  rw [finrank_spectralAlgebra_eq_natDegree_minpoly, hmin_eq, hP_deg]

end ConnectionSetAndMatrixEval

section MultisetAndFactors

/-- Two finite sets whose images as multisets coincide admit a value-preserving bijection. -/
theorem exists_equiv_of_multiset_map_eq {α β γ : Type*}
    {s : Finset α} {t : Finset β} {f : α → γ} {g : β → γ}
    (h : Multiset.map f s.val = Multiset.map g t.val) :
    ∃ e : s ≃ t, ∀ x : s, g (e x) = f x := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    have ht0 : Multiset.map g t.val = 0 := h.symm
    have ht_empty : t = ∅ := Finset.val_eq_zero.mp (Multiset.map_eq_zero.mp ht0)
    subst ht_empty
    exact ⟨Equiv.equivOfIsEmpty _ _, fun x ↦ False.elim (Finset.notMem_empty x.1 x.2)⟩
  | @insert a s ha ih =>
    have hcons : f a ::ₘ Multiset.map f s.val = Multiset.map g t.val := by
      simpa [Finset.insert_val_of_notMem ha] using h
    have hmem : f a ∈ Multiset.map g t.val := hcons ▸ Multiset.mem_cons_self _ _
    obtain ⟨b, hb, hgb⟩ := Multiset.mem_map.mp hmem
    have hsub : Multiset.map f s.val = Multiset.map g (t.erase b).val := by
      rw [Finset.erase_val, Multiset.map_erase_of_mem (s := t.val) g (Finset.mem_val.mpr hb),
        hgb, ← hcons, Multiset.erase_cons_head]
    obtain ⟨e', he'⟩ := ih hsub
    refine ⟨
      { toFun := fun x ↦
          if hx : x.1 = a then ⟨b, hb⟩
          else ⟨(e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).1,
            Finset.mem_of_mem_erase (e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).2⟩
        invFun := fun y ↦
          if hy : y.1 = b then ⟨a, Finset.mem_insert_self a s⟩
          else ⟨(e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1,
            Finset.mem_insert_of_mem (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2⟩
        left_inv := fun x ↦ by
          by_cases hx : x.1 = a
          · ext; simp [hx]
          · have hne : (e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).1 ≠ b :=
              Finset.ne_of_mem_erase (e' ⟨x.1, (Finset.mem_insert.mp x.2).resolve_left hx⟩).2
            ext
            simp [hx, hne]
        right_inv := fun y ↦ by
          by_cases hy : y.1 = b
          · ext; simp [hy]
          · have hne : (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).1 ≠ a := fun hxa ↦
              ha (hxa ▸ (e'.symm ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2)
            ext
            simp [hy, hne] },
      fun x ↦ ?_⟩
    by_cases hx : x.1 = a
    · simp [hx, hgb]
    · simp [hx, he']

/-- Associated multisets of monic polynomials over a field are equal. -/
theorem multiset_eq_of_rel_associated_of_monic {K : Type*} [Field K]
    {s t : Multiset K[X]} (hrel : Multiset.Rel Associated s t)
    (hs : ∀ p ∈ s, p.Monic) (ht : ∀ q ∈ t, q.Monic) :
    s = t := by
  induction hrel with
  | zero => rfl
  | @cons a b s t hab _ ih =>
    have ha : a.Monic := hs a (Multiset.mem_cons_self a s)
    have hb : b.Monic := ht b (Multiset.mem_cons_self b t)
    have heq : a = b := Polynomial.eq_of_monic_of_associated ha hb hab
    have hst : s = t := ih (fun p hp ↦ hs p (Multiset.mem_cons_of_mem hp))
      (fun q hq ↦ ht q (Multiset.mem_cons_of_mem hq))
    rw [heq, hst]

/-- Every maximal ideal of a finite product of fields is the kernel of a unique coordinate
projection. -/
theorem piField_maximalIdeal_eq_ker_proj {K ι : Type*} [Field K] [Finite ι]
    {F : ι → Type*} [∀ i, Field (F i)] [∀ i, Algebra K (F i)]
    (M : Ideal (∀ i, F i)) [hM : M.IsMaximal] :
    ∃! i : ι, M = RingHom.ker (Pi.evalAlgHom K F i).toRingHom := by
  have : Fintype ι := Fintype.ofFinite ι
  classical
  have h1_notMem : (1 : ∀ i, F i) ∉ M :=
    fun h1 ↦ hM.ne_top ((Ideal.eq_top_iff_one M).mpr h1)
  have hex : ∃ i : ι, (Pi.single i (1 : F i) : ∀ k, F k) ∉ M := by
    by_contra hall
    push Not at hall
    have hsum1 : (∑ i : ι, (Pi.single i (1 : F i) : ∀ k, F k)) = 1 := by
      ext k
      simp
    exact h1_notMem (hsum1 ▸ sum_mem fun i _ ↦ hall i)
  obtain ⟨i, hi⟩ := hex
  have hker_le : RingHom.ker (Pi.evalAlgHom K F i).toRingHom ≤ M := by
    intro x hx
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Pi.evalAlgHom_apply] at hx
    have hmul0 : (Pi.single i (1 : F i) : ∀ k, F k) * x = 0 := by
      ext k
      by_cases hk : k = i
      · subst hk; simp [hx]
      · simp [hk]
    have hmem0 : (Pi.single i (1 : F i) : ∀ k, F k) * x ∈ M := hmul0 ▸ M.zero_mem
    exact (hM.isPrime.mem_or_mem hmem0).resolve_left hi
  have hker_max : (RingHom.ker (Pi.evalAlgHom K F i).toRingHom).IsMaximal := by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    have hsurj : Function.Surjective (Pi.evalAlgHom K F i).toRingHom := fun y ↦
      ⟨Pi.single i y, by simp⟩
    exact (RingHom.quotientKerEquivOfSurjective hsurj).toMulEquiv.isField (Field.toIsField (F i))
  refine ⟨i, (hker_max.eq_of_le hM.ne_top hker_le).symm, fun j hj ↦ ?_⟩
  by_contra hji
  have hmemj : (Pi.single i (1 : F i) : ∀ k, F k) ∈
      RingHom.ker (Pi.evalAlgHom K F j).toRingHom := by
    rw [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Pi.evalAlgHom_apply,
      Pi.single_eq_of_ne hji]
  rw [← hj] at hmemj
  exact hi hmemj

/-- A `K`-algebra isomorphism between finite products of field extensions induces a bijection on
factor indices together with factorwise `K`-algebra isomorphisms. -/
noncomputable def piFieldEquivFactors {K ι₁ ι₂ : Type*} [Field K] [Finite ι₁] [Finite ι₂]
    {F₁ : ι₁ → Type*} {F₂ : ι₂ → Type*}
    [∀ i, Field (F₁ i)] [∀ i, Algebra K (F₁ i)]
    [∀ j, Field (F₂ j)] [∀ j, Algebra K (F₂ j)]
    (Φ : (∀ i, F₁ i) ≃ₐ[K] (∀ j, F₂ j)) :
    Σ' e : ι₁ ≃ ι₂, ∀ i : ι₁, F₁ i ≃ₐ[K] F₂ (e i) := by
  classical
  let ker₁ (i : ι₁) : Ideal (∀ k, F₁ k) := RingHom.ker (Pi.evalAlgHom K F₁ i).toRingHom
  let ker₂ (j : ι₂) : Ideal (∀ k, F₂ k) := RingHom.ker (Pi.evalAlgHom K F₂ j).toRingHom
  have hmax₁ : ∀ i : ι₁, (ker₁ i).IsMaximal := fun i ↦ by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (RingHom.quotientKerEquivOfSurjective fun y ↦
      ⟨Pi.single i y, by simp⟩).toMulEquiv.isField (Field.toIsField (F₁ i))
  have hmax₂ : ∀ j : ι₂, (ker₂ j).IsMaximal := fun j ↦ by
    rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
    exact (RingHom.quotientKerEquivOfSurjective fun y ↦
      ⟨Pi.single j y, by simp⟩).toMulEquiv.isField (Field.toIsField (F₂ j))
  have hex_to : ∀ i : ι₁, ∃! j : ι₂, Ideal.map Φ.toRingHom (ker₁ i) = ker₂ j := by
    intro i
    have := hmax₁ i
    have hmap_max : (Ideal.map Φ.toRingHom (ker₁ i)).IsMaximal :=
      Ideal.map_isMaximal_of_equiv Φ.toRingEquiv
    exact piField_maximalIdeal_eq_ker_proj (K := K) (Ideal.map Φ.toRingHom (ker₁ i))
  have hex_inv : ∀ j : ι₂, ∃! i : ι₁, Ideal.map Φ.symm.toRingHom (ker₂ j) = ker₁ i := by
    intro j
    have := hmax₂ j
    have hmap_max : (Ideal.map Φ.symm.toRingHom (ker₂ j)).IsMaximal :=
      Ideal.map_isMaximal_of_equiv Φ.symm.toRingEquiv
    exact piField_maximalIdeal_eq_ker_proj (K := K) (Ideal.map Φ.symm.toRingHom (ker₂ j))
  let e : ι₁ ≃ ι₂ :=
    { toFun := fun i ↦ (hex_to i).choose
      invFun := fun j ↦ (hex_inv j).choose
      left_inv := fun i ↦ by
        have h1 : Ideal.map Φ.toRingHom (ker₁ i) = ker₂ ((hex_to i).choose) :=
          (hex_to i).choose_spec.1
        have h2 : Ideal.map Φ.symm.toRingHom (ker₂ ((hex_to i).choose)) = ker₁ i := by
          rw [← h1]
          ext x
          rw [Ideal.mem_map_iff_of_surjective Φ.symm.toRingHom Φ.symm.surjective]
          constructor
          · rintro ⟨_, hy, hxy⟩
            rw [Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective] at hy
            obtain ⟨z, hz, rfl⟩ := hy
            have hzx : z = x := by simpa using hxy
            exact hzx ▸ hz
          · intro hx
            exact ⟨Φ x,
              (Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective).mpr ⟨x, hx, rfl⟩,
              Φ.symm_apply_apply x⟩
        exact ((hex_inv ((hex_to i).choose)).choose_spec.2 i h2).symm
      right_inv := fun j ↦ by
        have h1 : Ideal.map Φ.symm.toRingHom (ker₂ j) = ker₁ ((hex_inv j).choose) :=
          (hex_inv j).choose_spec.1
        have h2 : Ideal.map Φ.toRingHom (ker₁ ((hex_inv j).choose)) = ker₂ j := by
          rw [← h1]
          ext x
          rw [Ideal.mem_map_iff_of_surjective Φ.toRingHom Φ.surjective]
          constructor
          · rintro ⟨_, hy, hxy⟩
            rw [Ideal.mem_map_iff_of_surjective Φ.symm.toRingHom Φ.symm.surjective] at hy
            obtain ⟨z, hz, rfl⟩ := hy
            have hzx : z = x := by simpa using hxy
            exact hzx ▸ hz
          · intro hx
            refine ⟨Φ.symm x, ?_, Φ.apply_symm_apply x⟩
            exact (Ideal.mem_map_iff_of_surjective
              Φ.symm.toRingHom Φ.symm.surjective).mpr ⟨x, hx, rfl⟩
        exact ((hex_to ((hex_inv j).choose)).choose_spec.2 j h2).symm }
  refine ⟨e, fun i ↦ ?_⟩
  let q₁ : ((∀ k, F₁ k) ⧸ ker₁ i) ≃ₐ[K] F₁ i :=
    AlgEquiv.ofRingEquiv (f := RingHom.quotientKerEquivOfSurjective
      (fun y ↦ ⟨Pi.single i y, by simp⟩)) fun c ↦ by
        change (Pi.evalAlgHom K F₁ i) (algebraMap K (∀ k, F₁ k) c) = algebraMap K (F₁ i) c
        exact AlgHom.commutes (Pi.evalAlgHom K F₁ i) c
  let q₂ : ((∀ k, F₂ k) ⧸ ker₂ (e i)) ≃ₐ[K] F₂ (e i) :=
    AlgEquiv.ofRingEquiv (f := RingHom.quotientKerEquivOfSurjective
      (fun y ↦ ⟨Pi.single (e i) y, by simp⟩)) fun c ↦ by
        change (Pi.evalAlgHom K F₂ (e i)) (algebraMap K (∀ k, F₂ k) c) =
          algebraMap K (F₂ (e i)) c
        exact AlgHom.commutes (Pi.evalAlgHom K F₂ (e i)) c
  let qMid : ((∀ k, F₁ k) ⧸ ker₁ i) ≃ₐ[K] ((∀ k, F₂ k) ⧸ ker₂ (e i)) :=
    AlgEquiv.ofRingEquiv
      (f := Ideal.quotientEquiv (ker₁ i) (ker₂ (e i)) Φ.toRingEquiv
        ((hex_to i).choose_spec.1).symm)
      fun c ↦ by
        change Ideal.Quotient.mk _ (Φ (algebraMap K (∀ k, F₁ k) c)) =
          Ideal.Quotient.mk _ (algebraMap K (∀ k, F₂ k) c)
        rw [Φ.commutes]
  exact q₁.symm.trans (qMid.trans q₂)

/-- A field extension `E / ℚ` embedding into two coprime cyclotomic fields over `ℚ` has degree
`1`. -/
theorem finrank_eq_one_of_algHom_coprime_cyclotomic {E : Type*} [Field E] [Algebra ℚ E]
    {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (fa : E →ₐ[ℚ] CyclotomicField a ℚ) (fb : E →ₐ[ℚ] CyclotomicField b ℚ) :
    Module.finrank ℚ E = 1 := by
  have : NeZero a := ⟨Nat.ne_of_gt ha⟩
  have : NeZero b := ⟨Nat.ne_of_gt hb⟩
  have : NeZero (a * b) := ⟨Nat.ne_of_gt (Nat.mul_pos ha hb)⟩
  let Ka := CyclotomicField a ℚ
  let Kb := CyclotomicField b ℚ
  let Kab := CyclotomicField (a * b) ℚ
  have : IsCyclotomicExtension {a} ℚ Ka :=
    @CyclotomicField.isCyclotomicExtension a inferInstance ℚ _ _
  have : IsCyclotomicExtension {b} ℚ Kb :=
    @CyclotomicField.isCyclotomicExtension b inferInstance ℚ _ _
  have : IsCyclotomicExtension {a * b} ℚ Kab :=
    @CyclotomicField.isCyclotomicExtension (a * b) inferInstance ℚ _ _
  have : FiniteDimensional ℚ Ka := IsCyclotomicExtension.finiteDimensional {a} ℚ Ka
  have : FiniteDimensional ℚ Kb := IsCyclotomicExtension.finiteDimensional {b} ℚ Kb
  have : FiniteDimensional ℚ Kab := IsCyclotomicExtension.finiteDimensional {a * b} ℚ Kab
  have : IsGalois ℚ Kab := IsCyclotomicExtension.isGalois {a * b} ℚ Kab
  let ζab : Kab := IsCyclotomicExtension.zeta (a * b) ℚ Kab
  have hζab : IsPrimitiveRoot ζab (a * b) := IsCyclotomicExtension.zeta_spec (a * b) ℚ Kab
  have hζa_root : IsPrimitiveRoot (ζab ^ b) a := by
    have h1 := hζab.pow_of_dvd (Nat.ne_of_gt hb) (dvd_mul_left b a)
    rwa [Nat.mul_div_cancel a hb] at h1
  have hζb_root : IsPrimitiveRoot (ζab ^ a) b := by
    have h1 := hζab.pow_of_dvd (Nat.ne_of_gt ha) (dvd_mul_right a b)
    rwa [Nat.mul_div_cancel_left b ha] at h1
  let ζa : Ka := IsCyclotomicExtension.zeta a ℚ Ka
  have hζa : IsPrimitiveRoot ζa a := IsCyclotomicExtension.zeta_spec a ℚ Ka
  let ζb : Kb := IsCyclotomicExtension.zeta b ℚ Kb
  have hζb : IsPrimitiveRoot ζb b := IsCyclotomicExtension.zeta_spec b ℚ Kb
  let pba : PowerBasis ℚ Ka := hζa.powerBasis ℚ
  let pbb : PowerBasis ℚ Kb := hζb.powerBasis ℚ
  have hpba_gen : pba.gen = ζa := hζa.powerBasis_gen ℚ
  have hpbb_gen : pbb.gen = ζb := hζb.powerBasis_gen ℚ
  have hmin_a : minpoly ℚ ζa = Polynomial.cyclotomic a ℚ :=
    (hζa.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat ha)).symm
  have hmin_b : minpoly ℚ ζb = Polynomial.cyclotomic b ℚ :=
    (hζb.minpoly_eq_cyclotomic_of_irreducible (Polynomial.cyclotomic.irreducible_rat hb)).symm
  have haev_a : Polynomial.aeval (ζab ^ b) (minpoly ℚ pba.gen) = 0 := by
    rw [hpba_gen, hmin_a, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact (Polynomial.isRoot_cyclotomic_iff.mpr hζa_root).eq_zero
  have haev_b : Polynomial.aeval (ζab ^ a) (minpoly ℚ pbb.gen) = 0 := by
    rw [hpbb_gen, hmin_b, Polynomial.aeval_def, ← Polynomial.eval_map, Polynomial.map_cyclotomic]
    exact (Polynomial.isRoot_cyclotomic_iff.mpr hζb_root).eq_zero
  let ia : Ka →ₐ[ℚ] Kab := pba.lift (ζab ^ b) haev_a
  let ib : Kb →ₐ[ℚ] Kab := pbb.lift (ζab ^ a) haev_b
  have hia_ζ : ia ζa = ζab ^ b := by
    rw [← hpba_gen]
    exact pba.lift_gen (ζab ^ b) haev_a
  have hib_ζ : ib ζb = ζab ^ a := by
    rw [← hpbb_gen]
    exact pbb.lift_gen (ζab ^ a) haev_b
  let Ka_img : IntermediateField ℚ Kab := ia.fieldRange
  let Kb_img : IntermediateField ℚ Kab := ib.fieldRange
  have hsup_top : Ka_img ⊔ Kb_img = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hadj : Algebra.adjoin ℚ ({ζab} : Set Kab) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζab
    have hx_adj : x ∈ Algebra.adjoin ℚ ({ζab} : Set Kab) := hadj ▸ Algebra.mem_top
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hx_adj
    · rintro _ rfl
      have hbez : (1 : ℤ) = (a : ℤ) * Nat.gcdA a b + (b : ℤ) * Nat.gcdB a b := by
        have hg := Nat.gcd_eq_gcd_ab a b
        rw [hcop] at hg
        exact_mod_cast hg
      have hζab_ne : ζab ≠ 0 := hζab.ne_zero (Nat.mul_pos ha hb).ne'
      have hdecomp : ζab =
          (ia ζa) ^ (Nat.gcdB a b) * (ib ζb) ^ (Nat.gcdA a b) := by
        rw [hia_ζ, hib_ζ, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul,
          ← zpow_add₀ hζab_ne, add_comm, ← hbez, zpow_one]
      rw [hdecomp]
      exact mul_mem (zpow_mem (le_sup_left (a := Ka_img) (b := Kb_img) ⟨ζa, rfl⟩) _)
        (zpow_mem (le_sup_right (a := Ka_img) (b := Kb_img) ⟨ζb, rfl⟩) _)
    · intro r
      exact algebraMap_mem (Ka_img ⊔ Kb_img) r
    · intro u v _ _ hu hv
      exact add_mem hu hv
    · intro u v _ _ hu hv
      exact mul_mem hu hv
  let E' : IntermediateField ℚ Kab := (ia.comp fa).fieldRange
  have hE'_le_Ka : E' ≤ Ka_img := by
    rintro _ ⟨y, rfl⟩
    exact ⟨fa y, rfl⟩
  let eE : E ≃ₐ[ℚ] E' := AlgEquiv.ofInjectiveField (ia.comp fa)
  let embEb : E' →ₐ[ℚ] Kab := (ib.comp fb).comp eE.symm.toAlgHom
  let σ_hom : Kab →ₐ[ℚ] Kab := embEb.liftNormal Kab
  let σ : Kab ≃ₐ[ℚ] Kab := AlgEquiv.ofBijective σ_hom
    ⟨σ_hom.injective, LinearMap.injective_iff_surjective.mp
      (show Function.Injective σ_hom.toLinearMap from σ_hom.injective)⟩
  have hσ_ζa : IsPrimitiveRoot (σ (ζab ^ b)) a := hζa_root.map_of_injective σ.injective
  have hKa_img_eq : Ka_img = IntermediateField.adjoin ℚ ({ζab ^ b} : Set Kab) := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      have hy_adj : y ∈ Algebra.adjoin ℚ ({ζa} : Set Ka) := by
        rw [IsCyclotomicExtension.adjoin_primitive_root_eq_top hζa]
        exact Algebra.mem_top
      refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy_adj
      · rintro _ rfl
        change ia ζa ∈ _
        rw [hia_ζ]
        exact IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)
      · intro r
        change ia (algebraMap ℚ Ka r) ∈ _
        rw [ia.commutes]
        exact algebraMap_mem _ r
      · intro u v _ _ hu hv
        rw [map_add]
        exact add_mem hu hv
      · intro u v _ _ hu hv
        rw [map_mul]
        exact mul_mem hu hv
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      exact ⟨ζa, hia_ζ⟩
  have hσ_adjoin : IntermediateField.adjoin ℚ ({σ (ζab ^ b)} : Set Kab) = Ka_img := by
    rw [hKa_img_eq]
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      obtain ⟨k, _, hk⟩ := hζa_root.eq_pow_of_pow_eq_one hσ_ζa.pow_eq_one
      rw [← hk]
      exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) k
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ rfl
      have hσinv_ζa : IsPrimitiveRoot (σ.symm (ζab ^ b)) a :=
        hζa_root.map_of_injective σ.symm.injective
      obtain ⟨k, _, hk⟩ := hζa_root.eq_pow_of_pow_eq_one hσinv_ζa.pow_eq_one
      have hmem : σ.symm (ζab ^ b) ∈ IntermediateField.adjoin ℚ ({ζab ^ b} : Set Kab) := by
        rw [← hk]
        exact pow_mem (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)) k
      have hmap_mem : σ (σ.symm (ζab ^ b)) ∈
          (IntermediateField.adjoin ℚ ({ζab ^ b} : Set Kab)).map σ.toAlgHom :=
        ⟨σ.symm (ζab ^ b), hmem, rfl⟩
      rw [σ.apply_symm_apply, IntermediateField.adjoin_map, Set.image_singleton] at hmap_mem
      exact hmap_mem
  have hσE'_le_Kb : E'.map σ.toAlgHom ≤ Kb_img := by
    rintro _ ⟨y, hy, rfl⟩
    change σ y ∈ Kb_img
    have hcomp : σ y = embEb ⟨y, hy⟩ := embEb.liftNormal_commutes Kab ⟨y, hy⟩
    rw [hcomp]
    exact ⟨fb (eE.symm ⟨y, hy⟩), rfl⟩
  let α : Kab := σ (ζab ^ b)
  let M_adj := IntermediateField.adjoin Kb_img ({α} : Set Kab)
  have htop_eq_adj_Kb : M_adj = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx_sup : x ∈ Ka_img ⊔ Kb_img := hsup_top ▸ trivial
    have hle_M : Ka_img ⊔ Kb_img ≤ M_adj.restrictScalars ℚ := by
      refine sup_le ?_ ?_
      · rw [← hσ_adjoin, IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact IntermediateField.subset_adjoin Kb_img _ (Set.mem_singleton _)
      · intro z hz
        exact IntermediateField.algebraMap_mem M_adj (⟨z, hz⟩ : Kb_img)
    exact hle_M hx_sup
  have halg_α : IsAlgebraic ℚ α := Algebra.IsAlgebraic.isAlgebraic α
  have hmin_dvd : minpoly Kb_img α ∣
      (minpoly (E'.map σ.toAlgHom) α).map (IntermediateField.inclusion hσE'_le_Kb).toRingHom := by
    refine minpoly.dvd Kb_img α ?_
    rw [Polynomial.aeval_def, Polynomial.eval₂_map]
    exact minpoly.aeval (E'.map σ.toAlgHom) α
  have hdeg_le : (minpoly Kb_img α).natDegree ≤ (minpoly (E'.map σ.toAlgHom) α).natDegree := by
    calc
      (minpoly Kb_img α).natDegree ≤
          ((minpoly (E'.map σ.toAlgHom) α).map
            (IntermediateField.inclusion hσE'_le_Kb).toRingHom).natDegree :=
        Polynomial.natDegree_le_of_dvd hmin_dvd
          ((minpoly.monic (IsAlgebraic.isIntegral (halg_α.tower_top _))).map _).ne_zero
      _ = (minpoly (E'.map σ.toAlgHom) α).natDegree :=
        (minpoly.monic (IsAlgebraic.isIntegral (halg_α.tower_top _))).natDegree_map _
  have hfin_Kb_top : Module.finrank Kb_img Kab = (minpoly Kb_img α).natDegree := by
    have h1 := IntermediateField.adjoin.finrank (IsAlgebraic.isIntegral (halg_α.tower_top Kb_img))
    change Module.finrank Kb_img M_adj = _ at h1
    rw [htop_eq_adj_Kb] at h1
    simpa using h1
  let eDom : E' ≃+* (E'.map σ.toAlgHom) := (IntermediateField.equivMap E' σ.toAlgHom).toRingEquiv
  have hmin_σ_eq : minpoly (E'.map σ.toAlgHom) α = (minpoly E' (ζab ^ b)).map eDom.toRingHom := by
    have hintE' : IsIntegral E' (ζab ^ b) :=
      IsAlgebraic.isIntegral ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (ζab ^ b)).tower_top E')
    have hintMap : IsIntegral (E'.map σ.toAlgHom) α :=
      IsAlgebraic.isIntegral (halg_α.tower_top (E'.map σ.toAlgHom))
    refine Polynomial.eq_of_monic_of_associated
      (minpoly.monic hintMap) ((minpoly.monic hintE').map _) (associated_of_dvd_dvd ?_ ?_)
    · refine minpoly.dvd _ α ?_
      rw [Polynomial.aeval_def, Polynomial.eval₂_map]
      have hcomm : (algebraMap (E'.map σ.toAlgHom) Kab).comp eDom.toRingHom =
          σ.toRingEquiv.toRingHom.comp (algebraMap E' Kab) := by
        ext ⟨c, hc⟩
        rfl
      have hα_eq : α = σ.toRingEquiv.toRingHom (ζab ^ b) := rfl
      rw [hcomm, hα_eq, ← Polynomial.hom_eval₂ (minpoly E' (ζab ^ b))
          (algebraMap E' Kab) σ.toRingEquiv.toRingHom (ζab ^ b),
        ← Polynomial.aeval_def, minpoly.aeval, map_zero]
    · have h1 : minpoly E' (ζab ^ b) ∣
          (minpoly (E'.map σ.toAlgHom) α).map eDom.symm.toRingHom := by
        refine minpoly.dvd E' (ζab ^ b) ?_
        rw [Polynomial.aeval_def, Polynomial.eval₂_map]
        have hcomm : (algebraMap E' Kab).comp eDom.symm.toRingHom =
            σ.symm.toRingEquiv.toRingHom.comp (algebraMap (E'.map σ.toAlgHom) Kab) := by
          ext ⟨c, hc⟩
          apply σ.injective
          have h1' : σ (((algebraMap E' Kab).comp eDom.symm.toRingHom) ⟨c, hc⟩) = c := by
            change (eDom (eDom.symm ⟨c, hc⟩) : Kab) = c
            rw [eDom.apply_symm_apply]
          have h2' : σ ((σ.symm.toRingEquiv.toRingHom.comp
              (algebraMap (E'.map σ.toAlgHom) Kab)) ⟨c, hc⟩) = c := by
            change σ (σ.symm c) = c
            exact σ.apply_symm_apply c
          exact h1'.trans h2'.symm
        have hsymm_α : ζab ^ b = σ.symm.toRingEquiv.toRingHom α :=
          (σ.symm_apply_apply (ζab ^ b)).symm
        rw [hcomm, hsymm_α,
          ← Polynomial.hom_eval₂ (minpoly (E'.map σ.toAlgHom) α)
            (algebraMap (E'.map σ.toAlgHom) Kab) σ.symm.toRingEquiv.toRingHom α,
          ← Polynomial.aeval_def, minpoly.aeval, map_zero]
      have h2 := Polynomial.map_dvd eDom.toRingHom h1
      rw [Polynomial.map_map] at h2
      have hid : eDom.toRingHom.comp eDom.symm.toRingHom = RingHom.id _ :=
        RingHom.ext fun x ↦ eDom.apply_symm_apply x
      rwa [hid, Polynomial.map_id] at h2
  let Ka_E' := IntermediateField.extendScalars hE'_le_Ka
  have hfin_E'_Ka : Module.finrank E' Ka_E' = (minpoly E' (ζab ^ b)).natDegree := by
    have hadj_E' : IntermediateField.adjoin E' ({ζab ^ b} : Set Kab) = Ka_E' := by
      apply le_antisymm
      · rw [IntermediateField.adjoin_le_iff]
        rintro _ rfl
        exact ⟨ζa, hia_ζ⟩
      · intro y hy
        have hy_Q : y ∈ IntermediateField.adjoin ℚ ({ζab ^ b} : Set Kab) := hKa_img_eq ▸ hy
        have hle : IntermediateField.adjoin ℚ ({ζab ^ b} : Set Kab) ≤
            (IntermediateField.adjoin E' ({ζab ^ b} : Set Kab)).restrictScalars ℚ :=
          IntermediateField.adjoin_le_iff.mpr fun z hz ↦ IntermediateField.subset_adjoin E' _ hz
        exact hle hy_Q
    rw [← hadj_E']
    exact IntermediateField.adjoin.finrank
      (IsAlgebraic.isIntegral ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (ζab ^ b)).tower_top E'))
  have hfin_Ka : Module.finrank ℚ Ka_E' = a.totient := by
    change Module.finrank ℚ Ka_img = a.totient
    rw [ia.equivFieldRange.symm.toLinearEquiv.finrank_eq]
    exact IsCyclotomicExtension.finrank Ka (Polynomial.cyclotomic.irreducible_rat ha)
  have hfin_Kb : Module.finrank ℚ Kb_img = b.totient := by
    rw [ib.equivFieldRange.symm.toLinearEquiv.finrank_eq]
    exact IsCyclotomicExtension.finrank Kb (Polynomial.cyclotomic.irreducible_rat hb)
  have hfin_Kab : Module.finrank ℚ Kab = (a * b).totient :=
    IsCyclotomicExtension.finrank Kab (Polynomial.cyclotomic.irreducible_rat (Nat.mul_pos ha hb))
  have hmul_Kb : Module.finrank ℚ Kb_img * Module.finrank Kb_img Kab = (a * b).totient := by
    rw [Module.finrank_mul_finrank ℚ Kb_img Kab, hfin_Kab]
  have hmul_E' : Module.finrank ℚ E' * Module.finrank E' Ka_E' = a.totient := by
    rw [Module.finrank_mul_finrank ℚ E' Ka_E', hfin_Ka]
  rw [Nat.totient_mul hcop, hfin_Kb, hfin_Kb_top] at hmul_Kb
  have hb_pos : 0 < b.totient := Nat.totient_pos.mpr hb
  have hle_tot : a.totient ≤ Module.finrank E' Ka_E' := by
    have hintE' : IsIntegral E' (ζab ^ b) :=
      IsAlgebraic.isIntegral ((Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (ζab ^ b)).tower_top E')
    have h1 : b.totient * a.totient ≤ b.totient * Module.finrank E' Ka_E' := by
      calc
        b.totient * a.totient = a.totient * b.totient := mul_comm _ _
        _ = b.totient * (minpoly Kb_img α).natDegree := hmul_Kb.symm
        _ ≤ b.totient * (minpoly (E'.map σ.toAlgHom) α).natDegree :=
          Nat.mul_le_mul_left _ hdeg_le
        _ = b.totient * Module.finrank E' Ka_E' := by
          rw [hmin_σ_eq, (minpoly.monic hintE').natDegree_map, hfin_E'_Ka]
    exact Nat.le_of_mul_le_mul_left h1 hb_pos
  have ha_tot_pos : 0 < a.totient := Nat.totient_pos.mpr ha
  have hfin_E'1 : Module.finrank ℚ E' = 1 := by
    nlinarith [Module.finrank_pos (R := ℚ) (M := E'), ha_tot_pos]
  rwa [eE.toLinearEquiv.finrank_eq]

/-- Additive character of `ZMod N` determined by a primitive `N`-th root of unity `ζ` and an
index `k : ZMod N`. -/
@[expose] def zmodAddChar {K : Type*} [CommMonoid K] {N : ℕ} [NeZero N] (ζ : K)
    (hζ : IsPrimitiveRoot ζ N) (k : ZMod N) : AddChar (ZMod N) K where
  toFun x := ζ ^ (k.val * x.val)
  map_zero_eq_one' := by simp
  map_add_eq_mul' x y := by
    rw [ZMod.val_add, ← pow_add, ← mul_add]
    exact pow_eq_pow_of_modEq ((Nat.mod_modEq (x.val + y.val) N).mul_left k.val) hζ.pow_eq_one

/-- Evaluation formula for `zmodAddChar`. -/
@[simp]
theorem zmodAddChar_apply {K : Type*} [CommMonoid K] {N : ℕ} [NeZero N] (ζ : K)
    (hζ : IsPrimitiveRoot ζ N) (k x : ZMod N) :
    zmodAddChar ζ hζ k x = ζ ^ (k.val * x.val) :=
  rfl

/-- Every additive character `ZMod N → K` into a domain arises from `zmodAddChar ζ hζ`. -/
theorem zmodAddChar_surjective {K : Type*} [CommRing K] [IsDomain K] {N : ℕ} [NeZero N]
    {ζ : K} (hζ : IsPrimitiveRoot ζ N) :
    Function.Surjective (zmodAddChar ζ hζ) := by
  intro χ
  have h1_pow : (χ 1) ^ N = 1 := by
    simpa [ZMod.card N] using addChar_apply_pow_card_eq_one χ (1 : ZMod N)
  obtain ⟨k, hk_lt, hk⟩ := hζ.eq_pow_of_pow_eq_one h1_pow
  let k₀ : ZMod N := (k : ZMod N)
  have hk₀ : k₀.val = k := ZMod.val_natCast_of_lt hk_lt
  refine ⟨k₀, ?_⟩
  ext x
  have hx : x = x.val • (1 : ZMod N) := by simp
  conv_lhs => rw [zmodAddChar_apply, hk₀]
  conv_rhs => rw [hx, AddChar.map_nsmul_eq_pow, ← hk, ← pow_mul]

/-- A product of pairwise distinct monic irreducible polynomials annihilating `A`, each of which
annihilates a nonzero vector `v i`, equals `minpoly K A`. -/
theorem minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec {K n ι : Type*} [Field K]
    [Fintype n] [DecidableEq n] [Fintype ι]
    (A : Matrix n n K) (f : ι → K[X]) (v : ι → (n → K))
    (hmon : ∀ i, (f i).Monic) (hirr : ∀ i, Irreducible (f i))
    (hne : Pairwise (fun i j ↦ f i ≠ f j))
    (haev : Polynomial.aeval A (∏ i : ι, f i) = 0)
    (hv : ∀ i, v i ≠ 0 ∧ ((Polynomial.aeval A (f i)) *ᵥ (v i)) = 0) :
    minpoly K A = ∏ i : ι, f i := by
  have hdvd₁ : minpoly K A ∣ ∏ i : ι, f i := minpoly.dvd K A haev
  have hdvd₂ : (∏ i : ι, f i) ∣ minpoly K A := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro i _ j _ hij
      exact (hirr i).coprime_iff_not_dvd.mpr fun hdvd ↦ hne hij (by
        rcases (hirr j).dvd_iff.mp hdvd with hunit | hassoc
        · exact ((hirr i).not_isUnit hunit).elim
        · exact Polynomial.eq_of_monic_of_associated (hmon i) (hmon j) hassoc.symm)
    · intro i _
      by_contra hndvd
      obtain ⟨a, b, hab⟩ := (hirr i).coprime_iff_not_dvd.mpr hndvd
      have h1 : Polynomial.aeval A a * Polynomial.aeval A (f i) +
          Polynomial.aeval A b * Polynomial.aeval A (minpoly K A) = 1 := by
        simpa only [map_add, map_mul, map_one] using congrArg (Polynomial.aeval A) hab
      have hvec : (1 : Matrix n n K) *ᵥ (v i) = 0 := by
        rw [← h1, Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
          (hv i).2, Matrix.mulVec_zero, minpoly.aeval K A, Matrix.zero_mulVec, Matrix.mulVec_zero,
          add_zero]
      rw [Matrix.one_mulVec] at hvec
      exact (hv i).1 hvec
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral A))
    (Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hmon i) (associated_of_dvd_dvd hdvd₁ hdvd₂)

/-- When `minpoly K A` factors as a product of `|ι|` irreducible polynomials `f i`, the Galois
orbit partition has cardinality `|ι|`. -/
theorem card_orbitPartition_eq_of_minpoly_eq_prod (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) {ι : Type*} [Fintype ι]
    (f : ι → K[X]) (hirr : ∀ i, Irreducible (f i))
    (hmin : minpoly K ((addCayley (S : Set G)).adjMatrix K) = ∏ i : ι, f i) :
    (orbitPartition K G S).card = Fintype.card ι := by
  classical
  let m₁ := Multiset.map (orbitMinpoly K G S) (orbitPartition K G S).val
  let m₂ := Multiset.map f Finset.univ.val
  have hprod : m₁.prod = m₂.prod := by
    change (∏ 𝒪 ∈ orbitPartition K G S, orbitMinpoly K G S 𝒪) = ∏ i : ι, f i
    rw [← minpoly_adjMatrix_addCayley_eq_prod_orbitMinpoly K hS hchar, hmin]
  have hrel : Multiset.Rel Associated m₁ m₂ :=
    UniqueFactorizationMonoid.factors_unique
      (fun p hp ↦ by
        rcases Multiset.mem_map.mp hp with ⟨𝒪, h𝒪, rfl⟩
        exact irreducible_orbitMinpoly h𝒪)
      (fun q hq ↦ by
        rcases Multiset.mem_map.mp hq with ⟨i, _, rfl⟩
        exact hirr i)
      (Associated.of_eq hprod)
  have hrel_card : ∀ {a b : Multiset K[X]}, Multiset.Rel Associated a b → a.card = b.card :=
    fun h ↦ by
      induction h with
      | zero => rfl
      | cons _ _ ih => simp [ih]
  have hcard := hrel_card hrel
  simpa [m₁, m₂] using hcard

end MultisetAndFactors

section QuotientEquivs

universe v

/-- Chinese remainder isomorphism `K[X] / (∏ i, f i) ≃ₐ[K] ∀ i, K[X] / (f i)` for pairwise
coprime polynomials `f i`. -/
noncomputable def quotientSpanProdEquivPiQuotient (K : Type*) [Field K]
    {ι : Type*} [Fintype ι] (f : ι → K[X]) (hcop : Pairwise (Function.onFun IsCoprime f)) :
    (K[X] ⧸ Ideal.span {∏ i : ι, f i}) ≃ₐ[K] (∀ i : ι, K[X] ⧸ Ideal.span {f i}) :=
  let hcop_id : Pairwise (Function.onFun IsCoprime fun i : ι ↦ Ideal.span {f i}) :=
    fun _ _ hij ↦ ideal_isCoprime_span_singleton (hcop hij)
  (Ideal.quotientEquivAlgOfEq K (ideal_span_prod_eq_iInf f hcop)).trans
    (AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient _ hcop_id) fun c ↦ funext
      (Ideal.quotientInfRingEquivPiQuotient_mk_apply hcop_id (algebraMap K K[X] c)))

/-- Canonical `K`-algebra isomorphism `K[X] / (X - r) ≃ₐ[K] K`. -/
noncomputable def quotientSpanXSubCAlgEquiv (K : Type*) [Field K] (r : K) :
    (K[X] ⧸ Ideal.span {X - C r}) ≃ₐ[K] K :=
  AlgEquiv.ofBijective
    (Ideal.Quotient.liftₐ (Ideal.span {X - C r}) (Polynomial.aeval r) fun f hf ↦ by
      obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
      simp)
    ⟨(RingHom.injective_iff_ker_eq_bot _).mpr (eq_bot_iff.mpr fun x hx ↦ by
      induction x using Submodule.Quotient.induction_on with
      | H f =>
        rw [RingHom.mem_ker] at hx
        change Polynomial.aeval r f = 0 at hx
        rw [Polynomial.aeval_def, Algebra.algebraMap_self, Polynomial.eval₂_id] at hx
        change Polynomial.IsRoot f r at hx
        rw [← Polynomial.dvd_iff_isRoot, ← Ideal.mem_span_singleton] at hx
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hx),
     fun c ↦ ⟨Ideal.Quotient.mk _ (C c), by simp⟩⟩

/-- Product of two `K`-algebra isomorphisms. -/
noncomputable def prodCongrAlgEquiv {K A A' B B' : Type*} [CommSemiring K]
    [Semiring A] [Algebra K A] [Semiring A'] [Algebra K A']
    [Semiring B] [Algebra K B] [Semiring B'] [Algebra K B']
    (e₁ : A ≃ₐ[K] A') (e₂ : B ≃ₐ[K] B') :
    (A × B) ≃ₐ[K] (A' × B') where
  toFun x := (e₁ x.1, e₂ x.2)
  invFun y := (e₁.symm y.1, e₂.symm y.2)
  left_inv x := by ext <;> simp
  right_inv y := by ext <;> simp
  map_mul' _ _ := by ext <;> simp
  map_add' _ _ := by ext <;> simp
  commutes' c := by ext <;> simp

/-- Currying `K`-algebra isomorphism `(∀ i : Fin 2, F i) ≃ₐ[K] F 0 × F 1`. -/
noncomputable def twoFactorProdAlgEquiv (K : Type*) {F : Fin 2 → Type v} [Field K]
    [∀ i, Ring (F i)] [∀ i, Algebra K (F i)] :
    (∀ i : Fin 2, F i) ≃ₐ[K] (F 0 × F 1) where
  toFun f := (f 0, f 1)
  invFun x i := match i with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a, b⟩; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Currying `K`-algebra isomorphism `(∀ i : Fin 3, F i) ≃ₐ[K] F 0 × F 1 × F 2`. -/
noncomputable def threeFactorProdAlgEquiv (K : Type*) {F : Fin 3 → Type v} [Field K]
    [∀ i, Ring (F i)] [∀ i, Algebra K (F i)] :
    (∀ i : Fin 3, F i) ≃ₐ[K] (F 0 × F 1 × F 2) where
  toFun f := (f 0, f 1, f 2)
  invFun x i := match i with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2.1
    | ⟨2, _⟩ => x.2.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a, b, c⟩; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- Currying `K`-algebra isomorphism `(∀ i : Fin 4, F i) ≃ₐ[K] F 0 × F 1 × F 2 × F 3`. -/
noncomputable def fourFactorProdAlgEquiv (K : Type*) {F : Fin 4 → Type v} [Field K]
    [∀ i, Ring (F i)] [∀ i, Algebra K (F i)] :
    (∀ i : Fin 4, F i) ≃ₐ[K] (F 0 × F 1 × F 2 × F 3) where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun x i := match i with
    | ⟨0, _⟩ => x.1
    | ⟨1, _⟩ => x.2.1
    | ⟨2, _⟩ => x.2.2.1
    | ⟨3, _⟩ => x.2.2.2
  left_inv f := funext fun i ↦ by fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a, b, c, d⟩; rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- A `K`-algebra isomorphism preserves the number of idempotents. -/
theorem card_idempotent_of_algEquiv {K A B : Type*} [Field K] [Ring A] [Algebra K A]
    [Ring B] [Algebra K B] (e : A ≃ₐ[K] B)
    [instA : Fintype {x : A // IsIdempotentElem x}]
    [instB : Fintype {y : B // IsIdempotentElem y}] :
    @Fintype.card _ instA = @Fintype.card _ instB := by
  refine @Fintype.card_congr _ _ instA instB
    { toFun := fun x ↦ ⟨e x.1, by change e x.1 * e x.1 = e x.1; rw [← map_mul, x.2]⟩
      invFun := fun y ↦ ⟨e.symm y.1, by
        change e.symm y.1 * e.symm y.1 = e.symm y.1; rw [← map_mul, y.2]⟩
      left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1) }

end QuotientEquivs

end Papers.arxiv_2609_09222
