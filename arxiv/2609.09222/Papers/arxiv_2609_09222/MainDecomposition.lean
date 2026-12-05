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

public import Papers.arxiv_2609_09222.DftAndOrbits
public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Character-Orbit Decomposition, Structural Corollaries, and Primitive Idempotents

This module formalizes Sections 6, 7, 8, and Appendix B (plus Figure 1) of `arXiv:2609.09222`:

- **Section 6 (`\label{thm:main}`, `\label{fig:cd}`)**: factorization of `minpoly K A` into orbit
  minimal polynomials, Wedderburn isomorphism `spectralAlgebraEquivPiOrbitQuotient`, commutativity
  of the Chinese Remainder Theorem diagram (`commutative_diagram_character_orbit`),
  semisimplicity, and embedding of each rational summand into $\mathbb{Q}(\zeta_{|G|})^+$.
- **Section 7 (`\label{cor:dim}`, `\label{cor:idem}`, `\label{cor:homs}`)**: $K$-dimension,
  idempotent count $2^{|\mathcal{O}_K(G, S)|}$, and count of $K$-algebra homomorphisms to $K$.
- **Section 8 & Appendix B (`\label{prop:idem}`, `\label{ex:Q2-idem}`, `\label{ex:Z5Z2-idem}`,
  `\label{app:idem-verify}`)**: Bezout primitive idempotents $e_{\mathcal{O}}$ and explicit
  verification on $Q_2$ and $\mathbb{Z}/5\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z}$.

## Main declarations

- `Papers.«arxiv-2609.09222».minpoly_adjMatrix_addCayley_eq_prod_orbitMinpoly`,
  `Papers.«arxiv-2609.09222».instFieldOrbitQuotient`,
  `Papers.«arxiv-2609.09222».spectralAlgebraEquivPiOrbitQuotient`,
  `Papers.«arxiv-2609.09222».commutative_diagram_character_orbit`,
  `Papers.«arxiv-2609.09222».isSemisimpleRing_spectralAlgebra_addCayley`,
  `Papers.«arxiv-2609.09222».orbitQuotientAlgHomMaximalRealSubfield`,
  `Papers.«arxiv-2609.09222».orbitQuotientAlgHomMaximalRealSubfield_injective`.
- `Papers.«arxiv-2609.09222».finrank_spectralAlgebra_eq_card_eigenvalues`,
  `Papers.«arxiv-2609.09222».card_isIdempotentElem_spectralAlgebra`,
  `Papers.«arxiv-2609.09222».card_algHom_spectralAlgebra_self`.
- `Papers.«arxiv-2609.09222».bezoutComplementaryPoly`,
  `Papers.«arxiv-2609.09222».bezoutMultiplier`,
  `Papers.«arxiv-2609.09222».primitiveIdempotent`,
  `Papers.«arxiv-2609.09222».primitiveIdempotent_sq`,
  `Papers.«arxiv-2609.09222».primitiveIdempotent_mul_of_ne`,
  `Papers.«arxiv-2609.09222».sum_primitiveIdempotent_eq_one`,
  `Papers.«arxiv-2609.09222».primitiveIdempotent_ne_zero`,
  `Papers.«arxiv-2609.09222».primitiveIdempotent_unique_of_proj`,
  `Papers.«arxiv-2609.09222».primitiveIdempotent_eq_of_bezout`,
  `Papers.«arxiv-2609.09222».primitiveIdempotent_isPrimitive`,
  `Papers.«arxiv-2609.09222».primitiveIdempotent_unique_of_orthogonal`,
  `Papers.«arxiv-2609.09222».mem_ideal_span_primitiveIdempotent_iff`,
  `Papers.«arxiv-2609.09222».mem_ideal_span_primitiveIdempotent_iff_exists`,
  `Papers.«arxiv-2609.09222».primitiveIdempotentSummandEquiv`,
  `Papers.«arxiv-2609.09222».primitiveIdempotentSummandEquiv_apply`,
  `Papers.«arxiv-2609.09222».primitiveIdempotentSummandEquiv_self`,
  `Papers.«arxiv-2609.09222».example_Q2_idempotents`,
  `Papers.«arxiv-2609.09222».example_Z5Z2_bezout`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Figure 1,
Sections 6, 7, 8, and Appendix B).

## Formalization notes

None.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Section 6: Character-Orbit Decomposition Theorem -/

section MainTheorem

private lemma matrix_map_pow' {K L n : Type*} [Semiring K] [Semiring L] [Fintype n]
    [DecidableEq n] (i : K →+* L) (A : Matrix n n K) (k : ℕ) :
    (A.map i) ^ k = (A ^ k).map i := by
  induction k with
  | zero =>
    ext u v
    by_cases huv : u = v <;> simp [huv]
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    ext u v
    simp [Matrix.mul_apply, map_sum, map_mul]

private lemma aeval_matrix_map' {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
    (i : K →+* L) (A : Matrix n n K) (p : K[X]) :
    Polynomial.aeval (A.map i) (p.map i) = (Polynomial.aeval A p).map i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    simp only [Polynomial.map_add, map_add, ihp, ihq]
    ext u v
    simp
  | monomial k c =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, matrix_map_pow']
    ext u v
    by_cases huv : u = v <;> simp [huv]

private lemma aeval_conj_matrix' {L m n : Type*} [Field L] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m n L) (Finv : Matrix n m L)
    (hFF : F * Finv = 1) (hFF' : Finv * F = 1) (D : Matrix n n L) (p : L[X]) :
    Polynomial.aeval (F * D * Finv) p = F * Polynomial.aeval D p * Finv := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq, map_add, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hFF]
    | succ k ih =>
      calc
        (F * D * Finv) ^ (k + 1) = (F * D ^ k * Finv) * (F * D * Finv) := by rw [pow_succ, ih]
        _ = F * D ^ k * (Finv * F) * D * Finv := by simp only [Matrix.mul_assoc]
        _ = F * (D ^ k * D) * Finv := by rw [hFF', Matrix.mul_one]; simp only [Matrix.mul_assoc]

private lemma aeval_diagonal_apply' {L n : Type*} [Field L] [Fintype n] [DecidableEq n]
    (d : n → L) (p : L[X]) :
    Polynomial.aeval (Matrix.diagonal d) p =
      Matrix.diagonal (fun i ↦ Polynomial.aeval (d i) p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, ihp, ihq]
    ext i j
    by_cases hij : i = j <;> simp [hij]
  | monomial k c =>
    simp only [Polynomial.aeval_def, Polynomial.eval₂_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.diagonal_pow]
    ext i j
    by_cases hij : i = j <;> simp [hij]

private lemma aeval_matrix_eq_zero_iff_of_dft_conj {K H : Type*} [Field K] [AddCommGroup H]
    [Fintype H] [DecidableEq H] (hchar : ¬ (ringChar K ∣ Fintype.card H))
    (M : Matrix H H K) (d : AddChar H (AlgebraicClosure K) → AlgebraicClosure K)
    (hconj : M.map (algebraMap K (AlgebraicClosure K)) =
      dftMatrix K H * Matrix.diagonal d * dftMatrixInv K H) (p : K[X]) :
    Polynomial.aeval M p = 0 ↔
      ∀ ψ : AddChar H (AlgebraicClosure K), Polynomial.aeval (d ψ) p = 0 := by
  let L := AlgebraicClosure K
  let i : K →+* L := algebraMap K L
  have hFF := dftMatrix_mul_dftMatrixInv K H hchar
  have hFF' := dftMatrixInv_mul_dftMatrix K H hchar
  have haev_map : Polynomial.aeval (M.map i) (p.map i) =
      dftMatrix K H * Matrix.diagonal (fun ψ ↦ Polynomial.aeval (d ψ) p) * dftMatrixInv K H := by
    rw [hconj, aeval_conj_matrix' _ _ hFF hFF', aeval_diagonal_apply']
    congr 2
    ext ψ₁ ψ₂
    by_cases hψ : ψ₁ = ψ₂
    · subst hψ
      simp only [Matrix.diagonal_apply_eq]
      rw [Polynomial.aeval_map_algebraMap]
    · simp [hψ]
  constructor
  · intro hp0 ψ
    have hML0 : Polynomial.aeval (M.map i) (p.map i) = 0 := by
      rw [aeval_matrix_map', hp0]
      ext
      simp
    have hD0 : Matrix.diagonal (fun ψ' ↦ Polynomial.aeval (d ψ') p) = 0 := by
      calc
        Matrix.diagonal (fun ψ' ↦ Polynomial.aeval (d ψ') p)
            = (dftMatrixInv K H * dftMatrix K H) *
                Matrix.diagonal (fun ψ' ↦ Polynomial.aeval (d ψ') p) *
                (dftMatrixInv K H * dftMatrix K H) := by
              rw [hFF', Matrix.one_mul, Matrix.mul_one]
        _ = dftMatrixInv K H *
              (dftMatrix K H * Matrix.diagonal (fun ψ' ↦ Polynomial.aeval (d ψ') p) *
                dftMatrixInv K H) * dftMatrix K H := by
              simp only [Matrix.mul_assoc]
        _ = 0 := by rw [← haev_map, hML0, Matrix.mul_zero, Matrix.zero_mul]
    simpa using congrFun (congrFun hD0 ψ) ψ
  · intro hall
    have hD0 : Matrix.diagonal (fun ψ' ↦ Polynomial.aeval (d ψ') p) = 0 := by
      ext ψ₁ ψ₂
      by_cases hψ : ψ₁ = ψ₂
      · subst hψ
        simpa using hall ψ₁
      · simp [hψ]
    have hML0 : Polynomial.aeval (M.map i) (p.map i) = 0 := by
      rw [haev_map, hD0, Matrix.mul_zero, Matrix.zero_mul]
    rw [aeval_matrix_map'] at hML0
    ext u v
    exact (RingHom.injective i) (by simpa using congrFun (congrFun hML0 u) v)

private lemma aeval_adjMatrix_addCayley_eq_zero_iff (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) (p : K[X]) :
    Polynomial.aeval ((addCayley (S : Set G)).adjMatrix K) p = 0 ↔
      ∀ ψ : AddChar G (AlgebraicClosure K), Polynomial.aeval (charSum S ψ) p = 0 := by
  refine aeval_matrix_eq_zero_iff_of_dft_conj hchar _ (fun ψ ↦ charSum S ψ) ?_ p
  have hAL_eq : ((addCayley (S : Set G)).adjMatrix K).map (algebraMap K (AlgebraicClosure K)) =
      (addCayley (S : Set G)).adjMatrix (AlgebraicClosure K) := by
    ext u v
    simp [adjMatrix_apply]
  rw [hAL_eq, ← Matrix.one_mul ((addCayley (S : Set G)).adjMatrix _),
    ← Matrix.mul_one ((addCayley (S : Set G)).adjMatrix _),
    ← dftMatrix_mul_dftMatrixInv K G hchar, Matrix.mul_assoc,
    ← Matrix.mul_assoc (dftMatrixInv K G), ← dft_diagonalize K hS hchar]
  simp only [Matrix.mul_assoc]

/-- Theorem 6.1 (i) (`\label{thm:main}`): when $\mathrm{char}(K) \nmid |G|$, the minimal
polynomial $m_{G, S, K}$ of the adjacency matrix of $\mathrm{Cay}(G, S)$ factors over $K$ as the
product of the orbit minimal polynomials $\Psi_{\mathcal{O}, K}$ over all Galois orbits
$\mathcal{O} \in \mathcal{O}_K(G, S)$. -/
theorem minpoly_adjMatrix_addCayley_eq_prod_orbitMinpoly (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    minpoly K ((addCayley (S : Set G)).adjMatrix K) =
      ∏ 𝒪 ∈ orbitPartition K G S, orbitMinpoly K G S 𝒪 := by
  classical
  set A := (addCayley (S : Set G)).adjMatrix K
  set m := minpoly K A
  set P := ∏ 𝒪 ∈ orbitPartition K G S, orbitMinpoly K G S 𝒪
  have hP_dvd_m : P ∣ m := by
    refine Finset.prod_dvd_of_coprime
      (fun 𝒪 h𝒪 𝒪' h𝒪' hne ↦ isCoprime_orbitMinpoly h𝒪 h𝒪' hne) fun 𝒪 h𝒪 ↦ ?_
    obtain ⟨x, hx_eig, rfl⟩ := mem_orbitPartition_iff.mp h𝒪
    obtain ⟨ψ, rfl⟩ := (mem_cayleyEigenvalues_iff K G S x).mp hx_eig
    rw [orbitMinpoly_eq_minpoly_of_mem h𝒪 (self_mem_galoisOrbit K (charSum S ψ))]
    exact minpoly.dvd K (charSum S ψ)
      ((aeval_adjMatrix_addCayley_eq_zero_iff K hS hchar m).mp (minpoly.aeval K A) ψ)
  have hm_dvd_P : m ∣ P := by
    refine minpoly.dvd K A ((aeval_adjMatrix_addCayley_eq_zero_iff K hS hchar P).mpr fun ψ ↦ ?_)
    have hmem_part : galoisOrbit K (charSum S ψ) ∈ orbitPartition K G S :=
      mem_orbitPartition_iff.mpr ⟨charSum S ψ, (mem_cayleyEigenvalues_iff K G S _).mpr ⟨ψ, rfl⟩,
        rfl⟩
    have hdvd : orbitMinpoly K G S (galoisOrbit K (charSum S ψ)) ∣ P :=
      Finset.dvd_prod_of_mem _ hmem_part
    rw [orbitMinpoly_eq_minpoly_of_mem hmem_part (self_mem_galoisOrbit K (charSum S ψ))] at hdvd
    exact minpoly.dvd_iff.mp hdvd
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral A))
    (Polynomial.monic_prod_of_monic _ _ fun 𝒪 h𝒪 ↦ monic_orbitMinpoly h𝒪)
    (associated_of_dvd_dvd hm_dvd_P hP_dvd_m)

/-- Each Galois orbit factor $K[X] / (\Psi_{\mathcal{O}, K})$ is a field because
$\Psi_{\mathcal{O}, K}$ is irreducible in the PID $K[X]$. -/
noncomputable instance instFieldOrbitQuotient {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} (𝒪 : orbitPartition K G S) :
    Field (K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1}) :=
  have : Fact (Irreducible (orbitMinpoly K G S 𝒪.1)) := ⟨irreducible_orbitMinpoly 𝒪.2⟩
  Ideal.Quotient.field (Ideal.span {orbitMinpoly K G S 𝒪.1})

lemma ideal_isCoprime_span_singleton {R : Type*} [CommRing R] {a b : R} (hcop : IsCoprime a b) :
    IsCoprime (Ideal.span {a}) (Ideal.span {b}) := by
  rw [Ideal.isCoprime_iff_add, Ideal.one_eq_top]
  apply le_antisymm le_top
  intro x _
  obtain ⟨u, v, huv⟩ := hcop
  rw [← mul_one x, ← huv, mul_add, ← mul_assoc, ← mul_assoc]
  exact Submodule.add_mem_sup (Ideal.mul_mem_left _ (x * u) (Ideal.mem_span_singleton_self a))
    (Ideal.mul_mem_left _ (x * v) (Ideal.mem_span_singleton_self b))

lemma ideal_span_prod_eq_iInf {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] (f : ι → R) (hcop : Pairwise (Function.onFun IsCoprime f)) :
    Ideal.span {∏ i : ι, f i} = ⨅ i : ι, Ideal.span {f i} := by
  classical
  have hfin : ∀ s : Finset ι, (∀ i ∈ s, ∀ j ∈ s, i ≠ j → IsCoprime (f i) (f j)) →
      Ideal.span {∏ i ∈ s, f i} = ⨅ i ∈ s, Ideal.span {f i} := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; simp [Ideal.span_singleton_one]
    | @insert a s ha ih =>
      intro hcop_s
      have hih := ih fun i hi j hj hij ↦
        hcop_s i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
      rw [Finset.prod_insert ha, Finset.iInf_insert, ← Ideal.span_singleton_mul_span_singleton,
        hih]
      have hcop_id := ideal_isCoprime_span_singleton (IsCoprime.prod_right fun i hi ↦
        hcop_s a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) fun h ↦ ha (h ▸ hi))
      rw [hih] at hcop_id
      exact Ideal.mul_eq_inf_of_isCoprime hcop_id
  simpa using hfin Finset.univ fun i _ j _ hij ↦ hcop hij

/-- Theorem 6.1 (ii) (`\label{thm:main}`): Wedderburn decomposition of the spectral algebra of an
abelian Cayley graph when $\mathrm{char}(K) \nmid |G|$:
$$\mathcal{A}_K(\mathrm{Cay}(G, S)) \;\simeq_a[K]\;
\prod_{\mathcal{O} \in \mathcal{O}_K(G, S)} K[X] / (\Psi_{\mathcal{O}, K}).$$ -/
noncomputable def spectralAlgebraEquivPiOrbitQuotient (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    spectralAlgebra K (addCayley (S : Set G)) ≃ₐ[K]
      ∀ 𝒪 : orbitPartition K G S, K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1} := by
  classical
  have hm_prod : Ideal.span {minpoly K ((addCayley (S : Set G)).adjMatrix K)} =
      ⨅ 𝒪 : orbitPartition K G S, Ideal.span {orbitMinpoly K G S 𝒪.1} := by
    rw [minpoly_adjMatrix_addCayley_eq_prod_orbitMinpoly K hS hchar,
      ← Finset.prod_coe_sort (orbitPartition K G S) (orbitMinpoly K G S)]
    exact ideal_span_prod_eq_iInf (fun 𝒪 : orbitPartition K G S ↦ orbitMinpoly K G S 𝒪.1)
      (fun 𝒪₁ 𝒪₂ hne ↦ isCoprime_orbitMinpoly 𝒪₁.2 𝒪₂.2 (Subtype.coe_ne_coe.mpr hne))
  have hcop_ideals : Pairwise (Function.onFun IsCoprime
      fun 𝒪 : orbitPartition K G S ↦ Ideal.span {orbitMinpoly K G S 𝒪.1}) :=
    fun 𝒪₁ 𝒪₂ hne ↦ ideal_isCoprime_span_singleton
      (isCoprime_orbitMinpoly 𝒪₁.2 𝒪₂.2 (Subtype.coe_ne_coe.mpr hne))
  let eQuot := Ideal.quotientEquivAlgOfEq K hm_prod
  let eCRT := AlgEquiv.ofRingEquiv (f := Ideal.quotientInfRingEquivPiQuotient _ hcop_ideals)
    fun (c : K) ↦ funext
      (Ideal.quotientInfRingEquivPiQuotient_mk_apply hcop_ideals (algebraMap K K[X] c))
  exact (spectralAlgebraEquivQuotientMinpoly K (addCayley (S : Set G))).trans (eQuot.trans eCRT)

/-- Componentwise evaluation of `spectralAlgebraEquivPiOrbitQuotient` on polynomial evaluations
`aevalSpectralAlgebra K (addCayley S) f`. -/
@[simp]
theorem spectralAlgebraEquivPiOrbitQuotient_aeval (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) (f : K[X]) (𝒪 : orbitPartition K G S) :
    spectralAlgebraEquivPiOrbitQuotient K hS hchar
      (aevalSpectralAlgebra K (addCayley (S : Set G)) f) 𝒪 =
      Ideal.Quotient.mk (Ideal.span {orbitMinpoly K G S 𝒪.1}) f := by
  have h1 : spectralAlgebraEquivQuotientMinpoly K (addCayley (S : Set G))
      (aevalSpectralAlgebra K (addCayley (S : Set G)) f) = Ideal.Quotient.mk _ f := by
    apply (spectralAlgebraEquivQuotientMinpoly K (addCayley (S : Set G))).symm.injective
    rw [AlgEquiv.symm_apply_apply]
    rfl
  dsimp [spectralAlgebraEquivPiOrbitQuotient]
  rw [h1]
  rfl

/-- Figure 1 (`\label{fig:cd}`): commutativity of the character-orbit diagram relating
polynomial evaluation $\mathrm{ev}_A : K[X] \to \mathcal{A}_K(\mathrm{Cay}(G, S))$,
canonical quotient $\pi : K[X] \to K[X]/(m_{G, S, K})$, the quotient isomorphism
$\mathcal{A}_K(\mathrm{Cay}(G, S)) \simeq_a[K] K[X]/(m_{G, S, K})$, and the CRT decomposition
$\overline{\Phi} : \mathcal{A}_K(\mathrm{Cay}(G, S)) \simeq_a[K]
\prod_{\mathcal{O}} K[X]/(\Psi_{\mathcal{O}, K})$. -/
theorem commutative_diagram_character_orbit (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) (f : K[X]) (𝒪 : orbitPartition K G S) :
    spectralAlgebraEquivPiOrbitQuotient K hS hchar
        (aevalSpectralAlgebra K (addCayley (S : Set G)) f) 𝒪 =
      Ideal.Quotient.mk (Ideal.span {orbitMinpoly K G S 𝒪.1}) f ∧
    spectralAlgebraEquivQuotientMinpoly K (addCayley (S : Set G))
        (aevalSpectralAlgebra K (addCayley (S : Set G)) f) =
      Ideal.Quotient.mk (Ideal.span {minpoly K ((addCayley (S : Set G)).adjMatrix K)}) f := by
  refine ⟨spectralAlgebraEquivPiOrbitQuotient_aeval K hS hchar f 𝒪, ?_⟩
  apply (spectralAlgebraEquivQuotientMinpoly K (addCayley (S : Set G))).symm.injective
  rw [AlgEquiv.symm_apply_apply]
  rfl

/-- Theorem 6.1 (iii) (`\label{thm:main}`): when $\mathrm{char}(K) \nmid |G|$, the spectral algebra
$\mathcal{A}_K(\mathrm{Cay}(G, S))$ is semisimple. -/
theorem isSemisimpleRing_spectralAlgebra_addCayley (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    IsSemisimpleRing (spectralAlgebra K (addCayley (S : Set G))) :=
  (isSemisimpleRing_spectralAlgebra_iff_squarefree K _).mpr
    (squarefree_minpoly_adjMatrix_addCayley K hS hchar)

lemma exists_cyclotomic_addChar_comp_eq {G : Type*} [AddCommGroup G] [Fintype G]
    (S : Finset G) (φ : CyclotomicField (Fintype.card G) ℚ →ₐ[ℚ] AlgebraicClosure ℚ)
    (ψ : AddChar G (AlgebraicClosure ℚ)) :
    ∃ χ : AddChar G (CyclotomicField (Fintype.card G) ℚ), φ (charSum S χ) = charSum S ψ := by
  classical
  let N := Fintype.card G
  let L := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ L := @CyclotomicField.isCyclotomicExtension N inferInstance
    ℚ _ _
  let ζ : L := IsCyclotomicExtension.zeta N ℚ L
  have hζ : IsPrimitiveRoot ζ N := IsCyclotomicExtension.zeta_spec N ℚ L
  let rootsL : Finset L := (Finset.range N).image (fun k ↦ ζ ^ k)
  have hrootsL_card : rootsL.card = N := by
    rw [Finset.card_image_of_injOn, Finset.card_range]
    exact fun a ha b hb hab ↦ hζ.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  let Q : (AlgebraicClosure ℚ)[X] := X ^ N - 1
  have hQ_ne : Q ≠ 0 := X_pow_sub_C_ne_zero Fintype.card_pos 1
  have hQ_sep : Q.Separable := by
    simpa [Q] using Polynomial.separable_X_pow_sub_C (1 : AlgebraicClosure ℚ)
      (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) one_ne_zero
  have hcard_Q : (Q.roots.toFinset).card = N := by
    rw [Multiset.toFinset_card_of_nodup (nodup_roots hQ_sep),
      splits_iff_card_roots.mp (IsAlgClosed.splits Q),
      show Q.natDegree = N by simpa [Q] using natDegree_X_pow_sub_C (1 : AlgebraicClosure ℚ)]
  have hsub : rootsL.image φ ⊆ Q.roots.toFinset := by
    rintro y hy
    rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
    rcases Finset.mem_image.mp hz with ⟨k, _, rfl⟩
    rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
      sub_eq_zero, ← map_pow, ← pow_mul, mul_comm k N, pow_mul, hζ.pow_eq_one, one_pow, map_one]
  have hcard_img : (rootsL.image φ).card = N :=
    (Finset.card_image_of_injOn fun a _ b _ hab ↦ φ.injective hab).trans hrootsL_card
  have himg_eq : rootsL.image φ = Q.roots.toFinset :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard_img, hcard_Q])
  have hex_root : ∀ z : AlgebraicClosure ℚ, z ^ N = 1 → ∃ w : L, φ w = z := fun z hz ↦ by
    have hz_mem : z ∈ Q.roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots hQ_ne, IsRoot, eval_sub, eval_pow, eval_X, eval_one,
        sub_eq_zero]
      exact hz
    rcases Finset.mem_image.mp (himg_eq ▸ hz_mem) with ⟨w, _, hw⟩
    exact ⟨w, hw⟩
  choose liftRoot hliftRoot using hex_root
  let χ : AddChar G L :=
    { toFun := fun g ↦ liftRoot (ψ g) (addChar_apply_pow_card_eq_one ψ g),
      map_zero_eq_one' := φ.injective (by
        change φ (liftRoot (ψ 0) _) = φ 1
        rw [hliftRoot, AddChar.map_zero_eq_one, map_one]),
      map_add_eq_mul' := fun a b ↦ φ.injective (by
        change φ (liftRoot (ψ (a + b)) _) = φ (liftRoot (ψ a) _ * liftRoot (ψ b) _)
        rw [map_mul, hliftRoot, hliftRoot, hliftRoot, AddChar.map_add_eq_mul]) }
  refine ⟨χ, ?_⟩
  rw [charSum_def, charSum_def, map_sum]
  dsimp [χ]
  exact Finset.sum_congr rfl fun s _ ↦ hliftRoot (ψ s) (addChar_apply_pow_card_eq_one ψ s)

/-- Auxiliary embedding bundling the chosen cyclotomic character $\chi \in \widehat{G}$ and
$\mathbb{Q}$-algebra homomorphism from $K[X]/(\Psi_{\mathcal{O}, \mathbb{Q}})$ into
$\mathbb{Q}(\zeta_{|G|})^+$. -/
noncomputable def orbitQuotientAlgHomMaximalRealSubfieldAux {G : Type*} [AddCommGroup G]
    [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    (𝒪 : orbitPartition ℚ G S) :
    Σ' χ : AddChar G (CyclotomicField (Fintype.card G) ℚ),
      {f : (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) →ₐ[ℚ]
        NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ) //
        IsScalarTower.toAlgHom ℚ
            (NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ))
            (CyclotomicField (Fintype.card G) ℚ)
          (f (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) X)) = charSum S χ} := by
  let L := CyclotomicField (Fintype.card G) ℚ
  let Kplus := NumberField.maximalRealSubfield L
  have : IsCyclotomicExtension {Fintype.card G} ℚ L :=
    @CyclotomicField.isCyclotomicExtension (Fintype.card G) inferInstance ℚ _ _
  have : FiniteDimensional ℚ L := IsCyclotomicExtension.finiteDimensional {Fintype.card G} ℚ L
  have : Algebra.IsAlgebraic ℚ L := Algebra.IsAlgebraic.of_finite ℚ L
  let φ : L →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let y := (mem_orbitPartition_iff.mp 𝒪.2).choose
  have hy_spec := (mem_orbitPartition_iff.mp 𝒪.2).choose_spec
  let ψ : AddChar G (AlgebraicClosure ℚ) :=
    ((mem_cayleyEigenvalues_iff ℚ G S y).mp hy_spec.1).choose
  have hψ_spec : charSum S ψ = y := ((mem_cayleyEigenvalues_iff ℚ G S y).mp hy_spec.1).choose_spec
  let χ : AddChar G L := (exists_cyclotomic_addChar_comp_eq S φ ψ).choose
  have hχ : φ (charSum S χ) = charSum S ψ := (exists_cyclotomic_addChar_comp_eq S φ ψ).choose_spec
  let α : Kplus := ⟨charSum S χ, charSum_mem_maximalRealSubfield hS χ⟩
  let embPlus : Kplus →ₐ[ℚ] AlgebraicClosure ℚ := φ.comp (IsScalarTower.toAlgHom ℚ Kplus L)
  have hemb_α : embPlus α = y := hχ.trans hψ_spec
  have hmin_eq : minpoly ℚ α = orbitMinpoly ℚ G S 𝒪.1 := by
    have hmin_emb : minpoly ℚ (embPlus α) = minpoly ℚ α :=
      minpoly.algHom_eq embPlus embPlus.injective α
    rw [hemb_α] at hmin_emb
    rw [orbitMinpoly_eq_minpoly_of_mem 𝒪.2 (hy_spec.2 ▸ self_mem_galoisOrbit ℚ y), hmin_emb]
  exact ⟨χ, ⟨Ideal.Quotient.liftₐ (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) (Polynomial.aeval α)
    fun f hf ↦ by
      rw [Ideal.mem_span_singleton] at hf
      obtain ⟨q, rfl⟩ := hf
      rw [map_mul, ← hmin_eq, minpoly.aeval ℚ α, zero_mul], by
    change (IsScalarTower.toAlgHom ℚ Kplus L) (Polynomial.aeval α X) = charSum S χ
    rw [Polynomial.aeval_X]
    rfl⟩⟩

/-- Theorem 6.1 (iv) (`\label{thm:main}`): over $K = \mathbb{Q}$, every Wedderburn summand
$\mathbb{Q}[X] / (\Psi_{\mathcal{O}, \mathbb{Q}})$ embeds as a $\mathbb{Q}$-algebra into the
maximal real subfield $\mathbb{Q}(\zeta_{|G|})^+$ of the $|G|$-th cyclotomic field. -/
noncomputable def orbitQuotientAlgHomMaximalRealSubfield {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G)) (𝒪 : orbitPartition ℚ G S) :
    (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) →ₐ[ℚ]
      NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ) :=
  (orbitQuotientAlgHomMaximalRealSubfieldAux hS 𝒪).2.1

/-- Every `ℚ`-algebra homomorphism `orbitQuotientAlgHomMaximalRealSubfield hS 𝒪` is injective. -/
theorem orbitQuotientAlgHomMaximalRealSubfield_injective {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G)) (𝒪 : orbitPartition ℚ G S) :
    Function.Injective (orbitQuotientAlgHomMaximalRealSubfield hS 𝒪) := RingHom.injective _

lemma orbitQuotientAlgHomMaximalRealSubfield_mk_X_eq_charSum {G : Type*} [AddCommGroup G]
    [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    (𝒪 : orbitPartition ℚ G S) :
    ∃ χ : AddChar G (CyclotomicField (Fintype.card G) ℚ),
      IsScalarTower.toAlgHom ℚ
          (NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ))
          (CyclotomicField (Fintype.card G) ℚ)
        (orbitQuotientAlgHomMaximalRealSubfield hS 𝒪
          (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) X)) = charSum S χ :=
  ⟨(orbitQuotientAlgHomMaximalRealSubfieldAux hS 𝒪).1,
    (orbitQuotientAlgHomMaximalRealSubfieldAux hS 𝒪).2.2⟩

end MainTheorem

/-! ### Section 7: Structural Consequences -/

section StructuralConsequences

/-- Corollary 7.1 (`\label{cor:dim}`): when $\mathrm{char}(K) \nmid |G|$, the $K$-dimension of
$\mathcal{A}_K(\mathrm{Cay}(G, S))$ equals the number of distinct Cayley eigenvalues in
$\overline{K}$. -/
theorem finrank_spectralAlgebra_eq_card_eigenvalues (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    Module.finrank K (spectralAlgebra K (addCayley (S : Set G))) =
      (cayleyEigenvalues K G S).card := by
  classical
  rw [finrank_spectralAlgebra_eq_natDegree_minpoly K _,
    minpoly_adjMatrix_addCayley_eq_prod_orbitMinpoly K hS hchar,
    Polynomial.natDegree_prod_of_monic _ _ (fun 𝒪 h𝒪 ↦ monic_orbitMinpoly h𝒪),
    Finset.sum_congr rfl fun 𝒪 h𝒪 ↦ natDegree_orbitMinpoly_eq_card hchar h𝒪]
  have hbi : (orbitPartition K G S).biUnion id = cayleyEigenvalues K G S := by
    ext x
    simp only [Finset.mem_biUnion, id_eq, mem_orbitPartition_iff]
    constructor
    · rintro ⟨_, ⟨y, hy_eig, rfl⟩, hx⟩
      obtain ⟨σ, hσ⟩ := (mem_galoisOrbit_iff_exists_algEquiv K y x).mp hx
      obtain ⟨ψ, rfl⟩ := (mem_cayleyEigenvalues_iff K G S y).mp hy_eig
      let ψ' : AddChar G (AlgebraicClosure K) :=
        { toFun := fun g ↦ σ (ψ g), map_zero_eq_one' := by simp,
          map_add_eq_mul' := fun a b ↦ by simp [AddChar.map_add_eq_mul] }
      refine (mem_cayleyEigenvalues_iff K G S x).mpr ⟨ψ', ?_⟩
      rw [← hσ, charSum_def, charSum_def, map_sum]
      rfl
    · intro hx
      exact ⟨galoisOrbit K x, ⟨x, hx, rfl⟩, self_mem_galoisOrbit K x⟩
  rw [← hbi, Finset.card_biUnion (t := id)
    fun 𝒪 h𝒪 𝒪' h𝒪' hne ↦ disjoint_of_mem_orbitPartition h𝒪 h𝒪' hne]
  simp

private def fieldIdempotentEquivBool (F : Type*) [Field F] [DecidableEq F] :
    {a : F // IsIdempotentElem a} ≃ Bool where
  toFun a := decide (a.1 = 1)
  invFun b := if b then ⟨1, mul_one 1⟩ else ⟨0, mul_zero 0⟩
  left_inv := fun ⟨a, ha⟩ ↦ by
    rcases mul_eq_zero.mp (show a * (a - 1) = 0 by rw [mul_sub_one]; exact sub_eq_zero.mpr ha)
      with rfl | h1
    · simp
    · simp [sub_eq_zero.mp h1]
  right_inv b := by cases b <;> simp

/-- Corollary 7.2 (`\label{cor:idem}`): when $\mathrm{char}(K) \nmid |G|$, the spectral algebra
$\mathcal{A}_K(\mathrm{Cay}(G, S))$ has exactly $2^r$ idempotents, where
$r = |\mathcal{O}_K(G, S)|$ is the number of Galois orbits of eigenvalues. -/
theorem card_isIdempotentElem_spectralAlgebra (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G))
    [instF : Fintype {e : spectralAlgebra K (addCayley (S : Set G)) // IsIdempotentElem e}] :
    @Fintype.card _ instF = 2 ^ (orbitPartition K G S).card := by
  classical
  let eAlg := spectralAlgebraEquivPiOrbitQuotient K hS hchar
  let eIdem : {e : spectralAlgebra K (addCayley (S : Set G)) // IsIdempotentElem e} ≃
      {x : ∀ 𝒪 : orbitPartition K G S, K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1} //
        IsIdempotentElem x} :=
    { toFun := fun e ↦ ⟨eAlg e.1, by change eAlg e.1 * eAlg e.1 = eAlg e.1; rw [← map_mul, e.2]⟩,
      invFun := fun x ↦ ⟨eAlg.symm x.1, by
        change eAlg.symm x.1 * eAlg.symm x.1 = eAlg.symm x.1
        rw [← map_mul, x.2]⟩,
      left_inv := fun e ↦ Subtype.ext (eAlg.symm_apply_apply e.1),
      right_inv := fun x ↦ Subtype.ext (eAlg.apply_symm_apply x.1) }
  let ePi : {x : ∀ 𝒪 : orbitPartition K G S, K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1} //
        IsIdempotentElem x} ≃
      (∀ 𝒪 : orbitPartition K G S,
        {a : K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1} // IsIdempotentElem a}) :=
    { toFun := fun x 𝒪 ↦ ⟨x.1 𝒪, congrFun x.2 𝒪⟩,
      invFun := fun f ↦ ⟨fun 𝒪 ↦ (f 𝒪).1, funext fun 𝒪 ↦ (f 𝒪).2⟩,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let eBool := Equiv.piCongrRight fun 𝒪 : orbitPartition K G S ↦
    fieldIdempotentEquivBool (K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1})
  rw [@Fintype.card_congr _ _ instF inferInstance (eIdem.trans (ePi.trans eBool)),
    Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]

private lemma quotient_mk_eq_aeval {K : Type*} [Field K] (I : Ideal K[X])
    (φ : (K[X] ⧸ I) →ₐ[K] K) (f : K[X]) :
    φ (Ideal.Quotient.mk I f) = Polynomial.aeval (φ (Ideal.Quotient.mk I X)) f := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, map_add, ihp, ihq, map_add]
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, Polynomial.aeval_mul,
      Polynomial.aeval_C, Polynomial.aeval_X_pow, ← Polynomial.algebraMap_eq]
    change φ (algebraMap K (K[X] ⧸ I) c) * _ = _
    rw [AlgHom.commutes]

/-- Corollary 7.3 (`\label{cor:homs}`): when $\mathrm{char}(K) \nmid |G|$, the number of
$K$-algebra homomorphisms from $\mathcal{A}_K(\mathrm{Cay}(G, S))$ to $K$ equals the number of
Galois orbits $\mathcal{O} \in \mathcal{O}_K(G, S)$ whose minimal polynomial
$\Psi_{\mathcal{O}, K}$ has degree $1$. -/
theorem card_algHom_spectralAlgebra_self (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G))
    [instF : Fintype (spectralAlgebra K (addCayley (S : Set G)) →ₐ[K] K)] :
    @Fintype.card _ instF =
      ((orbitPartition K G S).filter (fun 𝒪 ↦ (orbitMinpoly K G S 𝒪).natDegree = 1)).card := by
  classical
  set A := (addCayley (S : Set G)).adjMatrix K
  set m := minpoly K A
  let eQuot := spectralAlgebraEquivQuotientMinpoly K (addCayley (S : Set G))
  let eHomRoot : (spectralAlgebra K (addCayley (S : Set G)) →ₐ[K] K) ≃
      {r : K // Polynomial.aeval r m = 0} :=
    { toFun := fun φ ↦
        ⟨(φ.comp eQuot.symm.toAlgHom) (Ideal.Quotient.mk (Ideal.span {m}) X), by
          rw [← quotient_mk_eq_aeval,
            Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self m), map_zero]⟩,
      invFun := fun r ↦
        (Ideal.Quotient.liftₐ (Ideal.span {m}) (Polynomial.aeval r.1) fun f hf ↦ by
          obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf
          rw [map_mul, r.2, zero_mul]).comp eQuot.toAlgHom,
      left_inv := fun φ ↦ by
        ext x
        obtain ⟨y, rfl⟩ := eQuot.symm.surjective x
        induction y using Submodule.Quotient.induction_on with
        | H f =>
          simp only [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.coe_toAlgHom,
            AlgEquiv.apply_symm_apply, Ideal.Quotient.liftₐ_apply]
          exact (quotient_mk_eq_aeval (Ideal.span {m}) (φ.comp eQuot.symm.toAlgHom) f).symm,
      right_inv := fun r ↦ by
        ext
        simp [AlgHom.coe_comp, Function.comp_apply, AlgEquiv.apply_symm_apply,
          Ideal.Quotient.liftₐ_apply] }
  let i : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hroot_mem_eig : ∀ r : K, Polynomial.aeval r m = 0 → i r ∈ cayleyEigenvalues K G S := by
    intro r hr
    have hmem_root : i r ∈ (m.map i).roots.toFinset := by
      rw [Multiset.mem_toFinset, mem_roots (Polynomial.map_ne_zero (minpoly.ne_zero
        (Algebra.IsIntegral.isIntegral A))), IsRoot, eval_map, ← Polynomial.aeval_def,
        Polynomial.aeval_algebraMap_apply, hr, map_zero]
    dsimp [m] at hmem_root
    rw [minpoly_adjMatrix_addCayley_eq_prod_orbitMinpoly K hS hchar, Polynomial.map_prod,
      Multiset.mem_toFinset, mem_roots (Finset.prod_ne_zero_iff.mpr fun 𝒪 h𝒪 ↦
        Polynomial.map_ne_zero (monic_orbitMinpoly h𝒪).ne_zero),
      IsRoot, Polynomial.eval_prod, Finset.prod_eq_zero_iff] at hmem_root
    obtain ⟨𝒪, h𝒪, h𝒪_root⟩ := hmem_root
    obtain ⟨x, hx_eig, rfl⟩ := mem_orbitPartition_iff.mp h𝒪
    rw [orbitMinpoly_eq_minpoly_of_mem h𝒪 (self_mem_galoisOrbit K x), eval_map,
      ← Polynomial.aeval_def, Polynomial.aeval_algebraMap_apply] at h𝒪_root
    have hr_min_x : Polynomial.aeval r (minpoly K x) = 0 :=
      (RingHom.injective i) (by simpa [i] using h𝒪_root)
    have hmin_eq_xr : minpoly K x = minpoly K (i r) := by
      rw [show i r = Algebra.ofId K (AlgebraicClosure K) r from rfl,
        minpoly.algHom_eq (Algebra.ofId K (AlgebraicClosure K)) (RingHom.injective i) r]
      exact minpoly.eq_of_irreducible_of_monic
        (minpoly.irreducible (Algebra.IsIntegral.isIntegral x)) hr_min_x
        (minpoly.monic (Algebra.IsIntegral.isIntegral x))
    obtain ⟨σ, hσ⟩ := (mem_galoisOrbit_iff_exists_algEquiv K x (i r)).mp
      ((mem_galoisOrbit_iff_minpoly_eq K x (i r)).mpr hmin_eq_xr.symm)
    obtain ⟨ψ, rfl⟩ := (mem_cayleyEigenvalues_iff K G S x).mp hx_eig
    let ψ' : AddChar G (AlgebraicClosure K) :=
      { toFun := fun g ↦ σ (ψ g), map_zero_eq_one' := by simp,
        map_add_eq_mul' := fun a b ↦ by simp [AddChar.map_add_eq_mul] }
    refine (mem_cayleyEigenvalues_iff K G S (i r)).mpr ⟨ψ', ?_⟩
    rw [← hσ, charSum_def, charSum_def, map_sum]
    rfl
  let DegOneOrbit := {𝒪 : Finset (AlgebraicClosure K) //
    𝒪 ∈ (orbitPartition K G S).filter (fun 𝒪 ↦ (orbitMinpoly K G S 𝒪).natDegree = 1)}
  have horb_root : ∀ 𝒪 : DegOneOrbit, ∃! r : K, Polynomial.aeval r m = 0 ∧ i r ∈ 𝒪.1 := by
    rintro ⟨𝒪, h𝒪_filt⟩
    rcases Finset.mem_filter.mp h𝒪_filt with ⟨h𝒪, hdeg1⟩
    obtain ⟨x, hx_eq⟩ :=
      Finset.card_eq_one.mp (by rw [← natDegree_orbitMinpoly_eq_card hchar h𝒪, hdeg1])
    have hx_mem : x ∈ 𝒪 := hx_eq ▸ Finset.mem_singleton_self x
    have hmin_x : minpoly K x = orbitMinpoly K G S 𝒪 :=
      (orbitMinpoly_eq_minpoly_of_mem h𝒪 hx_mem).symm
    have hdeg_x : (minpoly K x).natDegree = 1 := hmin_x.symm ▸ hdeg1
    let r : K := -((minpoly K x).coeff 0)
    have hmin_lin : minpoly K x = X - C r := by
      have hmon : (minpoly K x).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral x)
      ext k
      rcases k with _ | _ | k
      · simp [r]
      · rw [zero_add, ← hdeg_x]; exact hmon.coeff_natDegree.trans (by simp [hdeg_x])
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]; simp [Polynomial.coeff_X]
    have hx_ir : i r = x := by
      have haev := minpoly.aeval K x
      rw [hmin_lin, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at haev
      exact haev.symm
    have hr_root : Polynomial.aeval r m = 0 := by
      have hdvd : orbitMinpoly K G S 𝒪 ∣ m := by
        dsimp [m]
        rw [minpoly_adjMatrix_addCayley_eq_prod_orbitMinpoly K hS hchar]
        exact Finset.dvd_prod_of_mem _ h𝒪
      apply (RingHom.injective i)
      rw [map_zero, ← Polynomial.aeval_algebraMap_apply, hx_ir]
      exact minpoly.dvd_iff.mp (hmin_x ▸ hdvd)
    refine ⟨r, ⟨hr_root, hx_ir ▸ hx_mem⟩, fun r' ⟨_, hr'⟩ ↦ ?_⟩
    dsimp only at hr'
    rw [hx_eq, Finset.mem_singleton] at hr'
    exact (RingHom.injective i) (hr'.trans hx_ir.symm)
  let eRootOrbit : {r : K // Polynomial.aeval r m = 0} ≃ DegOneOrbit :=
    { toFun := fun r ↦
        ⟨galoisOrbit K (i r.1), Finset.mem_filter.mpr
          ⟨mem_orbitPartition_iff.mpr ⟨i r.1, hroot_mem_eig r.1 r.2, rfl⟩, by
            rw [natDegree_orbitMinpoly_eq_card hchar
                (mem_orbitPartition_iff.mpr ⟨i r.1, hroot_mem_eig r.1 r.2, rfl⟩),
              galoisOrbit_def, show i r.1 = Algebra.ofId K (AlgebraicClosure K) r.1 from rfl,
              minpoly.algHom_eq (Algebra.ofId K (AlgebraicClosure K)) (RingHom.injective i) r.1,
              (minpoly.eq_of_irreducible_of_monic (Polynomial.irreducible_X_sub_C r.1)
                (by simp) (Polynomial.monic_X_sub_C r.1)).symm, Polynomial.aroots_X_sub_C]
            simp⟩⟩,
      invFun := fun 𝒪 ↦ ⟨(horb_root 𝒪).choose, (horb_root 𝒪).choose_spec.1.1⟩,
      left_inv := fun r ↦
        Subtype.ext ((horb_root _).choose_spec.2 r.1 ⟨r.2, self_mem_galoisOrbit K (i r.1)⟩).symm,
      right_inv := fun 𝒪 ↦ by
        obtain ⟨z, _, hz_orb⟩ := mem_orbitPartition_iff.mp (Finset.mem_filter.mp 𝒪.2).1
        apply Subtype.ext
        exact (galoisOrbit_eq_of_mem (hz_orb ▸ (horb_root 𝒪).choose_spec.1.2)).trans hz_orb }
  rw [@Fintype.card_congr _ _ instF inferInstance (eHomRoot.trans eRootOrbit), Fintype.card_coe]

end StructuralConsequences

/-! ### Section 8 & Appendix B: Primitive Idempotents via Bezout and Explicit Examples -/

section PrimitiveIdempotents

/-- The complementary product $M_{\mathcal{O}} = \prod_{\mathcal{O}' \ne \mathcal{O}}
\Psi_{\mathcal{O}', K} = m_{G, S, K} / \Psi_{\mathcal{O}, K}$. -/
noncomputable def bezoutComplementaryPoly (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (S : Finset G) (𝒪 : Finset (AlgebraicClosure K)) : K[X] :=
  let _ := Classical.decEq (AlgebraicClosure K)
  ∏ 𝒪' ∈ (orbitPartition K G S).erase 𝒪, orbitMinpoly K G S 𝒪'

/-- For every orbit $\mathcal{O} \in \mathcal{O}_K(G, S)$, the complementary product
$M_{\mathcal{O}}$ is coprime to $\Psi_{\mathcal{O}, K}$. -/
theorem isCoprime_bezoutComplementaryPoly {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    {S : Finset G} {𝒪 : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S) :
    IsCoprime (bezoutComplementaryPoly K G S 𝒪) (orbitMinpoly K G S 𝒪) := by
  classical
  rw [bezoutComplementaryPoly]
  exact IsCoprime.prod_left fun 𝒪' h𝒪' ↦
    isCoprime_orbitMinpoly (Finset.mem_of_mem_erase h𝒪') h𝒪 (Finset.ne_of_mem_erase h𝒪')

/-- A Bezout multiplier $u_{\mathcal{O}} \in K[X]$ satisfying
$M_{\mathcal{O}} u_{\mathcal{O}} \equiv 1 \pmod{\Psi_{\mathcal{O}, K}}$. -/
noncomputable def bezoutMultiplier (K G : Type*) [Field K] [AddCommGroup G] [Fintype G]
    (S : Finset G) (𝒪 : Finset (AlgebraicClosure K)) : K[X] :=
  let _ := Classical.propDecidable (𝒪 ∈ orbitPartition K G S)
  if h : 𝒪 ∈ orbitPartition K G S then (isCoprime_bezoutComplementaryPoly h).choose else 0

/-- Bezout identity
$M_{\mathcal{O}} u_{\mathcal{O}} + v_{\mathcal{O}} \Psi_{\mathcal{O}, K} = 1$. -/
theorem bezoutComplementaryPoly_mul_bezoutMultiplier_spec {K G : Type*}
    [Field K] [AddCommGroup G] [Fintype G] {S : Finset G}
    {𝒪 : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S) :
    ∃ v : K[X],
      bezoutComplementaryPoly K G S 𝒪 * bezoutMultiplier K G S 𝒪 +
        v * orbitMinpoly K G S 𝒪 = 1 := by
  obtain ⟨v, hv⟩ := (isCoprime_bezoutComplementaryPoly h𝒪).choose_spec
  refine ⟨v, ?_⟩
  unfold bezoutMultiplier
  rw [dite_eq_left h𝒪, mul_comm (bezoutComplementaryPoly K G S 𝒪)]
  exact hv

/-- Proposition 8.1 (`\label{prop:idem}`): primitive idempotent
$e_{\mathcal{O}} = M_{\mathcal{O}}(A) u_{\mathcal{O}}(A) \in \mathcal{A}_K(\mathrm{Cay}(G, S))$. -/
noncomputable def primitiveIdempotent (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (S : Finset G) [DecidableRel (addCayley (S : Set G)).Adj]
    (𝒪 : Finset (AlgebraicClosure K)) : spectralAlgebra K (addCayley (S : Set G)) :=
  aevalSpectralAlgebra K (addCayley (S : Set G))
    (bezoutComplementaryPoly K G S 𝒪 * bezoutMultiplier K G S 𝒪)

/-- Under `spectralAlgebraEquivPiOrbitQuotient`, $e_{\mathcal{O}}$ maps to $1$ in the
$\mathcal{O}$-th factor and $0$ in all other factors. -/
theorem spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) {𝒪 : Finset (AlgebraicClosure K)}
    (h𝒪 : 𝒪 ∈ orbitPartition K G S) (𝒪' : orbitPartition K G S)
    [Decidable (𝒪'.1 = 𝒪)] :
    spectralAlgebraEquivPiOrbitQuotient K hS hchar (primitiveIdempotent K S 𝒪) 𝒪' =
      if 𝒪'.1 = 𝒪 then 1 else 0 := by
  classical
  rw [primitiveIdempotent, spectralAlgebraEquivPiOrbitQuotient_aeval]
  by_cases h : 𝒪'.1 = 𝒪
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
    obtain ⟨v, hv⟩ := bezoutComplementaryPoly_mul_bezoutMultiplier_spec h𝒪
    refine sub_eq_zero.mp (by
      rw [← map_one (Ideal.Quotient.mk (Ideal.span {orbitMinpoly K G S 𝒪'.1})),
        ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, h]
      exact ⟨-v, by linear_combination hv⟩)
  · rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    have hdvd : orbitMinpoly K G S 𝒪'.1 ∣ bezoutComplementaryPoly K G S 𝒪 := by
      rw [bezoutComplementaryPoly]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, 𝒪'.2⟩)
    exact dvd_mul_of_dvd_left hdvd _

/-- Proposition 8.1: $e_{\mathcal{O}}$ is idempotent ($e_{\mathcal{O}}^2 = e_{\mathcal{O}}$). -/
theorem primitiveIdempotent_sq (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G))
    {𝒪 : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S) :
    IsIdempotentElem (primitiveIdempotent K S 𝒪) := by
  classical
  apply (spectralAlgebraEquivPiOrbitQuotient K hS hchar).injective
  ext 𝒪'
  rw [map_mul, Pi.mul_apply,
    spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar h𝒪 𝒪']
  by_cases h : 𝒪'.1 = 𝒪
  · simp [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
  · simp [ite_eq_right_iff.mpr fun hp ↦ (h hp).elim]

/-- Proposition 8.1: distinct primitive idempotents are orthogonal
($e_{\mathcal{O}} e_{\mathcal{O}'} = 0$ for $\mathcal{O} \ne \mathcal{O}'$). -/
theorem primitiveIdempotent_mul_of_ne (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (hchar : ¬ (ringChar K ∣ Fintype.card G))
    {𝒪 𝒪' : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S)
    (h𝒪' : 𝒪' ∈ orbitPartition K G S) (hne : 𝒪 ≠ 𝒪') :
    primitiveIdempotent K S 𝒪 * primitiveIdempotent K S 𝒪' = 0 := by
  classical
  apply (spectralAlgebraEquivPiOrbitQuotient K hS hchar).injective
  ext 𝒪''
  rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply,
    spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar h𝒪 𝒪'',
    spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar h𝒪' 𝒪'']
  by_cases h1 : 𝒪''.1 = 𝒪
  · have h2 : 𝒪''.1 ≠ 𝒪' := fun h2 ↦ hne (h1.symm.trans h2)
    rw [ite_eq_left_iff.mpr fun hn ↦ (hn h1).elim, ite_eq_right_iff.mpr fun hp ↦ (h2 hp).elim,
      mul_zero]
  · rw [ite_eq_right_iff.mpr fun hp ↦ (h1 hp).elim, zero_mul]

/-- Proposition 8.1: the primitive idempotents form a partition of unity
($\sum_{\mathcal{O} \in \mathcal{O}_K(G, S)} e_{\mathcal{O}} = 1$). -/
theorem sum_primitiveIdempotent_eq_one (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    ∑ 𝒪 ∈ orbitPartition K G S, primitiveIdempotent K S 𝒪 = 1 := by
  classical
  apply (spectralAlgebraEquivPiOrbitQuotient K hS hchar).injective
  ext 𝒪'
  rw [map_sum, map_one, Finset.sum_apply, Pi.one_apply,
    Finset.sum_congr rfl fun 𝒪 h𝒪 ↦
      spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar h𝒪 𝒪',
    Finset.sum_ite_eq, ite_eq_left_iff.mpr fun hn ↦ (hn 𝒪'.2).elim]

/-- Proposition 8.1: each primitive idempotent $e_{\mathcal{O}}$ is nonzero. -/
theorem primitiveIdempotent_ne_zero (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (hchar : ¬ (ringChar K ∣ Fintype.card G))
    {𝒪 : Finset (AlgebraicClosure K)} (h𝒪 : 𝒪 ∈ orbitPartition K G S) :
    primitiveIdempotent K S 𝒪 ≠ 0 := by
  classical
  intro hzero
  have h1 := congrArg (fun x ↦ spectralAlgebraEquivPiOrbitQuotient K hS hchar x ⟨𝒪, h𝒪⟩) hzero
  rw [spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar h𝒪 ⟨𝒪, h𝒪⟩,
    ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim, map_zero, Pi.zero_apply] at h1
  let _ := instFieldOrbitQuotient ⟨𝒪, h𝒪⟩
  exact one_ne_zero h1

/-- Proposition 8.1: `primitiveIdempotent K S 𝒪` is uniquely characterized by having image `1`
at the `𝒪`-th factor and `0` at all other factors under `spectralAlgebraEquivPiOrbitQuotient`. -/
theorem primitiveIdempotent_unique_of_proj (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) {𝒪 : Finset (AlgebraicClosure K)}
    (h𝒪 : 𝒪 ∈ orbitPartition K G S) (e : spectralAlgebra K (addCayley (S : Set G)))
    [∀ 𝒪' : orbitPartition K G S, Decidable (𝒪'.1 = 𝒪)]
    (he : ∀ 𝒪' : orbitPartition K G S,
      spectralAlgebraEquivPiOrbitQuotient K hS hchar e 𝒪' = if 𝒪'.1 = 𝒪 then 1 else 0) :
    e = primitiveIdempotent K S 𝒪 := by
  apply (spectralAlgebraEquivPiOrbitQuotient K hS hchar).injective
  ext 𝒪'
  rw [he 𝒪', spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar h𝒪 𝒪']

/-- Proposition 8.1: `primitiveIdempotent K S 𝒪` is independent of the choice of Bezout
multiplier $u \in K[X]$ satisfying $M_{\mathcal{O}} u \equiv 1 \pmod{\Psi_{\mathcal{O}, K}}$. -/
theorem primitiveIdempotent_eq_of_bezout (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) {𝒪 : Finset (AlgebraicClosure K)}
    (h𝒪 : 𝒪 ∈ orbitPartition K G S) (u : K[X])
    (hu : orbitMinpoly K G S 𝒪 ∣ bezoutComplementaryPoly K G S 𝒪 * u - 1) :
    aevalSpectralAlgebra K (addCayley (S : Set G)) (bezoutComplementaryPoly K G S 𝒪 * u) =
      primitiveIdempotent K S 𝒪 := by
  classical
  refine primitiveIdempotent_unique_of_proj K hS hchar h𝒪 _ fun 𝒪' ↦ ?_
  rw [spectralAlgebraEquivPiOrbitQuotient_aeval]
  by_cases h : 𝒪'.1 = 𝒪
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
    refine sub_eq_zero.mp ?_
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {orbitMinpoly K G S 𝒪'.1})),
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, h]
    exact hu
  · rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton]
    have hdvd : orbitMinpoly K G S 𝒪'.1 ∣ bezoutComplementaryPoly K G S 𝒪 := by
      rw [bezoutComplementaryPoly]
      exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨h, 𝒪'.2⟩)
    exact dvd_mul_of_dvd_left hdvd u

/-- Proposition 8.1: each idempotent $e_{\mathcal{O}}$ is primitive in
$\mathcal{A}_K(\mathrm{Cay}(G, S))$. -/
theorem primitiveIdempotent_isPrimitive (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) {𝒪 : Finset (AlgebraicClosure K)}
    (h𝒪 : 𝒪 ∈ orbitPartition K G S)
    {e₁ e₂ : spectralAlgebra K (addCayley (S : Set G))}
    (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hmul : e₁ * e₂ = 0) (hsum : e₁ + e₂ = primitiveIdempotent K S 𝒪) :
    e₁ = 0 ∨ e₂ = 0 := by
  classical
  let φ := spectralAlgebraEquivPiOrbitQuotient K hS hchar
  have horth_off : ∀ 𝒪' : orbitPartition K G S, 𝒪'.1 ≠ 𝒪 → φ e₁ 𝒪' = 0 ∧ φ e₂ 𝒪' = 0 := by
    intro 𝒪' hne
    have hsum' : φ e₁ 𝒪' + φ e₂ 𝒪' = 0 := by
      have h := congrArg (fun x ↦ φ x 𝒪') hsum
      rw [map_add, Pi.add_apply,
        spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar h𝒪 𝒪',
        ite_eq_right_iff.mpr fun hp ↦ (hne hp).elim] at h
      exact h
    have hmul' : φ e₁ 𝒪' * φ e₂ 𝒪' = 0 := by
      have h := congrArg (fun x ↦ φ x 𝒪') hmul
      rwa [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply] at h
    have hsq1 : φ e₁ 𝒪' * φ e₁ 𝒪' = φ e₁ 𝒪' := by
      have h := congrArg (fun x ↦ φ x 𝒪') he₁
      rwa [map_mul, Pi.mul_apply] at h
    have hsq2 : φ e₂ 𝒪' * φ e₂ 𝒪' = φ e₂ 𝒪' := by
      have h := congrArg (fun x ↦ φ x 𝒪') he₂
      rwa [map_mul, Pi.mul_apply] at h
    have he1_0 : φ e₁ 𝒪' = 0 := by
      calc
        φ e₁ 𝒪' = φ e₁ 𝒪' * φ e₁ 𝒪' := hsq1.symm
        _ = φ e₁ 𝒪' * (-φ e₂ 𝒪') := by rw [eq_neg_of_add_eq_zero_left hsum']
        _ = -(φ e₁ 𝒪' * φ e₂ 𝒪') := mul_neg _ _
        _ = 0 := by rw [hmul', neg_zero]
    have he2_0 : φ e₂ 𝒪' = 0 := by
      calc
        φ e₂ 𝒪' = φ e₂ 𝒪' * φ e₂ 𝒪' := hsq2.symm
        _ = (-φ e₁ 𝒪') * φ e₂ 𝒪' := by rw [eq_neg_of_add_eq_zero_right hsum']
        _ = -(φ e₁ 𝒪' * φ e₂ 𝒪') := neg_mul _ _
        _ = 0 := by rw [hmul', neg_zero]
    exact ⟨he1_0, he2_0⟩
  have hmul0 : φ e₁ ⟨𝒪, h𝒪⟩ * φ e₂ ⟨𝒪, h𝒪⟩ = 0 := by
    have h := congrArg (fun x ↦ φ x ⟨𝒪, h𝒪⟩) hmul
    rwa [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply] at h
  let _ := instFieldOrbitQuotient ⟨𝒪, h𝒪⟩
  rcases mul_eq_zero.mp hmul0 with h1 | h2
  · left
    apply φ.injective
    ext 𝒪'
    by_cases h : 𝒪'.1 = 𝒪
    · have hsub : 𝒪' = ⟨𝒪, h𝒪⟩ := Subtype.ext h
      rw [hsub, map_zero, Pi.zero_apply]
      exact h1
    · simpa using (horth_off 𝒪' h).1
  · right
    apply φ.injective
    ext 𝒪'
    by_cases h : 𝒪'.1 = 𝒪
    · have hsub : 𝒪' = ⟨𝒪, h𝒪⟩ := Subtype.ext h
      rw [hsub, map_zero, Pi.zero_apply]
      exact h2
    · simpa using (horth_off 𝒪' h).2

/-- Proposition 8.1: `primitiveIdempotent K S 𝒪` is the unique nonzero idempotent orthogonal to
`primitiveIdempotent K S 𝒪'` for all $\mathcal{O}' \ne \mathcal{O}$. -/
theorem primitiveIdempotent_unique_of_orthogonal (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) {𝒪 : Finset (AlgebraicClosure K)}
    (h𝒪 : 𝒪 ∈ orbitPartition K G S) {e : spectralAlgebra K (addCayley (S : Set G))}
    (hidem : IsIdempotentElem e) (hne : e ≠ 0)
    (horth : ∀ 𝒪' ∈ orbitPartition K G S, 𝒪' ≠ 𝒪 → e * primitiveIdempotent K S 𝒪' = 0) :
    e = primitiveIdempotent K S 𝒪 := by
  classical
  let φ := spectralAlgebraEquivPiOrbitQuotient K hS hchar
  have hoff : ∀ 𝒪' : orbitPartition K G S, 𝒪'.1 ≠ 𝒪 → φ e 𝒪' = 0 := by
    intro 𝒪' hne'
    have h := congrArg (fun x ↦ φ x 𝒪') (horth 𝒪'.1 𝒪'.2 hne')
    rw [map_mul, map_zero, Pi.mul_apply, Pi.zero_apply,
      spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar 𝒪'.2 𝒪',
      ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim, mul_one] at h
    exact h
  refine primitiveIdempotent_unique_of_proj K hS hchar h𝒪 e fun 𝒪' ↦ ?_
  by_cases h : 𝒪'.1 = 𝒪
  · rw [ite_eq_left_iff.mpr fun hn ↦ (hn h).elim]
    let _ := instFieldOrbitQuotient 𝒪'
    have hsq : φ e 𝒪' * (φ e 𝒪' - 1) = 0 := by
      have h' := congrArg (fun x ↦ φ x 𝒪') hidem
      rw [map_mul, Pi.mul_apply] at h'
      rw [mul_sub_one, sub_eq_zero]
      exact h'
    rcases mul_eq_zero.mp hsq with h0 | h1
    · exfalso
      apply hne
      apply φ.injective
      ext 𝒪''
      by_cases h'' : 𝒪''.1 = 𝒪
      · have hsub : 𝒪'' = 𝒪' := Subtype.ext (h''.trans h.symm)
        rw [hsub, map_zero, Pi.zero_apply]
        exact h0
      · simpa using hoff 𝒪'' h''
    · exact sub_eq_zero.mp h1
  · rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim]
    exact hoff 𝒪' h

/-- An element $x \in \mathcal{A}_K(\mathrm{Cay}(G, S))$ belongs to the direct summand
$e_{\mathcal{O}} \cdot \mathcal{A}_K(\mathrm{Cay}(G, S))$ if and only if
$e_{\mathcal{O}} x = x$. -/
theorem mem_ideal_span_primitiveIdempotent_iff (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) {𝒪 : Finset (AlgebraicClosure K)}
    (h𝒪 : 𝒪 ∈ orbitPartition K G S) (x : spectralAlgebra K (addCayley (S : Set G))) :
    x ∈ Ideal.span {primitiveIdempotent K S 𝒪} ↔ primitiveIdempotent K S 𝒪 * x = x := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [← mul_assoc, primitiveIdempotent_sq K hS hchar h𝒪]
  · intro hx
    exact ⟨x, hx.symm⟩

/-- An element $x \in \mathcal{A}_K(\mathrm{Cay}(G, S))$ belongs to
`Ideal.span {primitiveIdempotent K S 𝒪}` if and only if it has the form
$e_{\mathcal{O}} \cdot y$. -/
theorem mem_ideal_span_primitiveIdempotent_iff_exists (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G)
    [DecidableRel (addCayley (S : Set G)).Adj] (𝒪 : Finset (AlgebraicClosure K))
    (x : spectralAlgebra K (addCayley (S : Set G))) :
    x ∈ Ideal.span {primitiveIdempotent K S 𝒪} ↔
      ∃ y : spectralAlgebra K (addCayley (S : Set G)), x = primitiveIdempotent K S 𝒪 * y :=
  Ideal.mem_span_singleton

/-- Proposition 8.1 (`\label{prop:idem}`): for each Galois orbit $\mathcal{O} \in
\mathcal{O}_K(G, S)$, the direct summand $e_{\mathcal{O}} \cdot \mathcal{A}_K(\mathrm{Cay}(G, S))$
is isomorphic as a non-unital $K$-algebra to the field $K[X] / (\Psi_{\mathcal{O}, K})$. -/
noncomputable def primitiveIdempotentSummandEquiv (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) (𝒪 : orbitPartition K G S) :
    Ideal.span {primitiveIdempotent K S 𝒪} ≃ₙₐ[K]
      (K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1}) where
  toFun x := spectralAlgebraEquivPiOrbitQuotient K hS hchar x.1 𝒪
  invFun z :=
    ⟨aevalSpectralAlgebra K (addCayley (S : Set G)) (Quotient.out z) *
        primitiveIdempotent K S 𝒪,
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl)⟩
  left_inv x := Subtype.ext (by
    classical
    apply (spectralAlgebraEquivPiOrbitQuotient K hS hchar).injective
    ext 𝒪'
    rw [map_mul, Pi.mul_apply, spectralAlgebraEquivPiOrbitQuotient_aeval,
      spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar 𝒪.2 𝒪']
    by_cases h : 𝒪'.1 = 𝒪.1
    · have hsub : 𝒪' = 𝒪 := Subtype.ext h
      subst hsub
      rw [ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim, mul_one]
      exact Quotient.out_eq _
    · have hx := (mem_ideal_span_primitiveIdempotent_iff K hS hchar 𝒪.2 x.1).mp x.2
      have h0 := congrArg (fun y ↦ spectralAlgebraEquivPiOrbitQuotient K hS hchar y 𝒪') hx
      rw [map_mul, Pi.mul_apply,
        spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar 𝒪.2 𝒪',
        ite_eq_right_iff.mpr fun heq ↦ (h heq).elim, zero_mul] at h0
      rw [ite_eq_right_iff.mpr fun heq ↦ (h heq).elim, mul_zero, h0])
  right_inv z := by
    classical
    change spectralAlgebraEquivPiOrbitQuotient K hS hchar
      (aevalSpectralAlgebra K (addCayley (S : Set G)) (Quotient.out z) *
        primitiveIdempotent K S 𝒪) 𝒪 = z
    rw [map_mul, Pi.mul_apply, spectralAlgebraEquivPiOrbitQuotient_aeval,
      spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar 𝒪.2 𝒪,
      ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim, mul_one]
    exact Quotient.out_eq z
  map_mul' x y := by
    change spectralAlgebraEquivPiOrbitQuotient K hS hchar (x.1 * y.1) 𝒪 =
      spectralAlgebraEquivPiOrbitQuotient K hS hchar x.1 𝒪 *
        spectralAlgebraEquivPiOrbitQuotient K hS hchar y.1 𝒪
    rw [map_mul, Pi.mul_apply]
  map_add' x y := by
    change spectralAlgebraEquivPiOrbitQuotient K hS hchar (x.1 + y.1) 𝒪 =
      spectralAlgebraEquivPiOrbitQuotient K hS hchar x.1 𝒪 +
        spectralAlgebraEquivPiOrbitQuotient K hS hchar y.1 𝒪
    rw [map_add, Pi.add_apply]
  map_smul' c x := by
    rw [Submodule.coe_smul_of_tower, map_smul, Pi.smul_apply]

/-- Pointwise evaluation of `primitiveIdempotentSummandEquiv`. -/
@[simp]
theorem primitiveIdempotentSummandEquiv_apply (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) (𝒪 : orbitPartition K G S)
    (x : Ideal.span {primitiveIdempotent K S 𝒪}) :
    primitiveIdempotentSummandEquiv K hS hchar 𝒪 x =
      spectralAlgebraEquivPiOrbitQuotient K hS hchar x.1 𝒪 :=
  rfl

/-- Under `primitiveIdempotentSummandEquiv`, the primitive idempotent $e_{\mathcal{O}}$ maps to
the identity element $1 \in K[X] / (\Psi_{\mathcal{O}, K})$. -/
theorem primitiveIdempotentSummandEquiv_self (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) (𝒪 : orbitPartition K G S) :
    primitiveIdempotentSummandEquiv K hS hchar 𝒪
        ⟨primitiveIdempotent K S 𝒪, Ideal.subset_span rfl⟩ = 1 := by
  classical
  rw [primitiveIdempotentSummandEquiv_apply,
    spectralAlgebraEquivPiOrbitQuotient_primitiveIdempotent K hS hchar 𝒪.2 𝒪,
    ite_eq_left_iff.mpr fun hn ↦ (hn rfl).elim]

end PrimitiveIdempotents

section ExplicitExamples

private lemma isSymmetricConnectionSet_of_finset {G : Type*} [AddCommGroup G]
    (S : Finset G) (h0 : (0 : G) ∉ S) (hneg : ∀ x ∈ S, -x ∈ S) :
    IsSymmetricConnectionSet (S : Set G) :=
  ⟨h0, Set.ext fun x ↦ ⟨fun hx ↦ by simpa using hneg (-x) hx,
    fun hx ↦ by simpa [Set.mem_neg] using hneg x hx⟩⟩

/-- Example 8.2 (`\label{ex:Q2-idem}`) and Appendix B (`\label{app:idem-verify}`): for
$Q_2 = \mathrm{Cay}((\mathbb{Z}/2\mathbb{Z})^2, \{e_1, e_2\})$, $A$ has minimal polynomial
$X^3 - 4X$ over $\mathbb{Q}$, and $e_2 = \frac{1}{8} A(A + 2I)$,
$e_0 = -\frac{1}{4}(A^2 - 4I)$, $e_{-2} = \frac{1}{8} A(A - 2I)$ are mutually orthogonal
idempotents summing to $I$. -/
theorem example_Q2_idempotents :
    let G := Fin 2 → ZMod 2
    let S : Finset G := {Pi.single 0 1, Pi.single 1 1}
    let A : Matrix G G ℚ := (addCayley (S : Set G)).adjMatrix ℚ
    let e₂ : Matrix G G ℚ := (1 / 8 : ℚ) • (A * (A + (2 : ℚ) • 1))
    let e₀ : Matrix G G ℚ := (-1 / 4 : ℚ) • (A ^ 2 - (4 : ℚ) • 1)
    let e_neg2 : Matrix G G ℚ := (1 / 8 : ℚ) • (A * (A - (2 : ℚ) • 1))
    minpoly ℚ A = X ^ 3 - 4 * X ∧ e₂ ^ 2 = e₂ ∧ e₀ ^ 2 = e₀ ∧ e_neg2 ^ 2 = e_neg2 ∧
      e₂ * e₀ = 0 ∧ e₀ * e₂ = 0 ∧ e₂ * e_neg2 = 0 ∧ e_neg2 * e₂ = 0 ∧
      e₀ * e_neg2 = 0 ∧ e_neg2 * e₀ = 0 ∧ e₂ + e₀ + e_neg2 = 1 := by
  intro G S A e₂ e₀ e_neg2
  have hS_sym : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  have hall : ∀ x : G, x = ![0, 0] ∨ x = ![0, 1] ∨ x = ![1, 0] ∨ x = ![1, 1] := by
    intro x
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    have h0 : x 0 = 0 ∨ x 0 = 1 := by generalize x 0 = a; fin_cases a <;> [left; right] <;> rfl
    have h1 : x 1 = 0 ∨ x 1 = 1 := by generalize x 1 = b; fin_cases b <;> [left; right] <;> rfl
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; rw [hx, h0, h1]
    · right; left; rw [hx, h0, h1]
    · right; right; left; rw [hx, h0, h1]
    · right; right; right; rw [hx, h0, h1]
  have hsum4 : ∀ f : G → ℚ, ∑ x : G, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
    intro f
    have huniv : (Finset.univ : Finset G) = {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact hall x
    rw [huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hsub_vec : ∀ a b c d : ZMod 2,
      (![a, b] : G) - ![c, d] = ![a - c, b - d] := by intro a b c d; ext i; fin_cases i <;> rfl
  have hmemS : ∀ a b : ZMod 2,
      ((![a, b] : G) ∈ S) ↔ (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by
    intro a b
    simp only [S, Finset.mem_insert, Finset.mem_singleton, funext_iff, Fin.forall_fin_two,
      Matrix.cons_val_zero, Matrix.cons_val_one, Pi.single_apply, zero_ne_one, one_ne_zero,
      ↓reduceIte]
  have hA3 : A ^ 3 = (4 : ℚ) • A := by
    ext i j
    simp only [pow_succ, pow_zero, one_mul, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul,
      A, adjMatrix_addCayley_apply hS_sym, Finset.mem_coe, hsum4]
    rcases hall i with rfl | rfl | rfl | rfl <;> rcases hall j with rfl | rfl | rfl | rfl <;>
      (simp only [hsub_vec, hmemS, zero_sub, sub_zero, sub_self, ZMod.neg_eq_self_mod_two,
        zero_ne_one, one_ne_zero, and_self, and_false, and_true,
        or_self, or_false, false_or, ↓reduceIte]; norm_num)
  have haev0 : Polynomial.aeval A (X ^ 3 - 4 * X : ℚ[X]) = 0 := by
    simp only [map_sub, map_pow, Polynomial.aeval_X, map_mul, map_ofNat, hA3]
    rw [Algebra.smul_def, map_ofNat, sub_self]
  have hdeg_ge : 3 ≤ (minpoly ℚ A).natDegree := by
    by_contra hlt
    push Not at hlt
    have hsum : Polynomial.aeval A (minpoly ℚ A) =
        (minpoly ℚ A).coeff 0 • (1 : Matrix G G ℚ) + (minpoly ℚ A).coeff 1 • A +
          (minpoly ℚ A).coeff 2 • A ^ 2 := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp hlt)),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
      simp [add_assoc]
    rw [minpoly.aeval ℚ A] at hsum
    have h00 := congrFun (congrFun hsum ![0, 0]) ![0, 0]
    have h01 := congrFun (congrFun hsum ![0, 0]) ![0, 1]
    have h03 := congrFun (congrFun hsum ![0, 0]) ![1, 1]
    simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h00 h01 h03
    have hv : (1 : Matrix G G ℚ) ![0, 0] ![0, 0] = 1 ∧ (1 : Matrix G G ℚ) ![0, 0] ![0, 1] = 0 ∧
        (1 : Matrix G G ℚ) ![0, 0] ![1, 1] = 0 ∧ A ![0, 0] ![0, 0] = 0 ∧
        A ![0, 0] ![0, 1] = 1 ∧ A ![0, 0] ![1, 1] = 0 ∧
        (A ^ 2) ![0, 0] ![0, 0] = 2 ∧ (A ^ 2) ![0, 0] ![0, 1] = 0 ∧
        (A ^ 2) ![0, 0] ![1, 1] = 2 := by
      simp only [sq, Matrix.mul_apply, A, adjMatrix_addCayley_apply hS_sym, Finset.mem_coe,
        hsum4, hsub_vec, hmemS, zero_sub, sub_zero, sub_self, ZMod.neg_eq_self_mod_two,
        zero_ne_one, one_ne_zero, and_self, and_false, true_and, and_true,
        or_self, or_false, false_or, ↓reduceIte]
      refine ⟨by norm_num, by norm_num⟩
    rcases hv with ⟨v1, v2, v3, v4, v5, v6, v7, v8, v9⟩
    rw [v1, v4, v7] at h00
    rw [v2, v5, v8] at h01
    rw [v3, v6, v9] at h03
    have hm0 : minpoly ℚ A = 0 := by
      ext k
      rcases k with _ | _ | _ | k
      · simp only [Polynomial.coeff_zero]; linarith
      · simp only [Nat.zero_add, Polynomial.coeff_zero]; linarith
      · simp only [Nat.reduceAdd, Polynomial.coeff_zero]; linarith
      · exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral A) hm0
  refine ⟨(Polynomial.eq_of_monic_of_dvd_of_natDegree_le (p := minpoly ℚ A) (q := X ^ 3 - 4 * X)
    (minpoly.monic (Algebra.IsIntegral.isIntegral A)) (by monicity!)
    (minpoly.dvd ℚ A haev0) (by compute_degree!)).symm, ?_⟩
  have he₂_exp : e₂ = (1 / 8 : ℚ) • A ^ 2 + (1 / 4 : ℚ) • A := by
    dsimp [e₂]; rw [mul_add, mul_smul_comm, mul_one, ← sq, smul_add, smul_smul]; norm_num
  have he₀_exp : e₀ = (-1 / 4 : ℚ) • A ^ 2 + (1 : Matrix G G ℚ) := by
    dsimp [e₀]; rw [sub_eq_add_neg, smul_add, smul_neg, smul_smul]; norm_num
  have hen2_exp : e_neg2 = (1 / 8 : ℚ) • A ^ 2 + (-1 / 4 : ℚ) • A := by
    dsimp [e_neg2]; rw [mul_sub, mul_smul_comm, mul_one, ← sq, sub_eq_add_neg,
      smul_add, smul_neg, smul_smul]; norm_num
  have hAA : A * A = A ^ 2 := (sq A).symm
  have hA2_A : A ^ 2 * A = (4 : ℚ) • A := (pow_succ A 2).symm.trans hA3
  have hA_A2 : A * A ^ 2 = (4 : ℚ) • A := (pow_succ' A 2).symm.trans hA3
  have hA2_A2 : A ^ 2 * A ^ 2 = (4 : ℚ) • A ^ 2 := by
    rw [← hAA, mul_assoc, hAA, hA_A2, mul_smul_comm, hAA]
  rw [sq, sq, sq, he₂_exp, he₀_exp, hen2_exp]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (try simp only [mul_add, add_mul, smul_mul_assoc, mul_smul_comm, mul_one, one_mul,
      hAA, hA2_A, hA_A2, hA2_A2, smul_smul]) <;>
    (ext i j; simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul];
      ring)

/-- Example 8.3 (`\label{ex:Z5Z2-idem}`): for $\mathrm{Cay}(\mathbb{Z}/5\mathbb{Z} \times
\mathbb{Z}/2\mathbb{Z}, \{(1, 0), (-1, 0), (0, 1)\})$, the adjacency matrix has minimal
polynomial $(X - 3)(X - 1)(X^2 - X - 1)(X^2 + 3X + 1)$ over $\mathbb{Q}$, and the Bezout
multiplier for the factor $X^2 - X - 1$ satisfies
$(X - 3)(X - 1)(X^2 + 3X + 1) \cdot \frac{X - 3}{10} \equiv 1 \pmod{X^2 - X - 1}$. -/
theorem example_Z5Z2_bezout :
    let G := ZMod 5 × ZMod 2
    let S : Finset G := {((1 : ZMod 5), (0 : ZMod 2)), ((-1 : ZMod 5), (0 : ZMod 2)),
      ((0 : ZMod 5), (1 : ZMod 2))}
    let A : Matrix G G ℚ := (addCayley (S : Set G)).adjMatrix ℚ
    minpoly ℚ A = (X - 3) * (X - 1) * (X ^ 2 - X - 1) * (X ^ 2 + 3 * X + 1) ∧
      Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X - 1 : ℚ[X])})
        (((X - 3) * (X - 1) * (X ^ 2 + 3 * X + 1)) * ((X - 3) * C (1 / 10 : ℚ))) = 1 := by
  intro G S A
  set P : ℚ[X] := (X - 3) * (X - 1) * (X ^ 2 - X - 1) * (X ^ 2 + 3 * X + 1)
  have hP_expand :
      P = X ^ 6 - 2 * X ^ 5 - 8 * X ^ 4 + 14 * X ^ 3 + 6 * X ^ 2 - 8 * X - 3 := by
    dsimp [P]; ring
  set A_int : Matrix G G ℤ :=
    Matrix.of fun x y : G ↦ if y - x ∈ ({(1, 0), (4, 0), (0, 1)} : Finset G) then 1 else 0
  have hS_sym : IsSymmetricConnectionSet (S : Set G) :=
    isSymmetricConnectionSet_of_finset S (by decide) (by decide)
  have hA_map : A = A_int.map (Int.castRingHom ℚ) := by
    ext x y
    change (addCayley (S : Set G)).adjMatrix ℚ x y = (A_int.map (Int.castRingHom ℚ)) x y
    rw [adjMatrix_addCayley_apply hS_sym, Matrix.map_apply]
    fin_cases x <;> fin_cases y <;> decide
  have hpow_map : ∀ k : ℕ, A ^ k = (A_int ^ k).map (Int.castRingHom ℚ) :=
    fun k ↦ by rw [hA_map, matrix_map_pow']
  have haev_int : A_int ^ 6 - 2 • A_int ^ 5 - 8 • A_int ^ 4 + 14 • A_int ^ 3 +
      6 • A_int ^ 2 - 8 • A_int - 3 • 1 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have haev0 : Polynomial.aeval A P = 0 := by
    rw [hP_expand]
    have hmap : Polynomial.aeval A
        (X ^ 6 - 2 * X ^ 5 - 8 * X ^ 4 + 14 * X ^ 3 + 6 * X ^ 2 - 8 * X - 3 : ℚ[X]) =
        (A_int ^ 6 - 2 • A_int ^ 5 - 8 • A_int ^ 4 + 14 • A_int ^ 3 +
          6 • A_int ^ 2 - 8 • A_int - 3 • 1).map (Int.castRingHom ℚ) := by
      simp only [map_sub, map_add, map_pow, Polynomial.aeval_X, map_mul, map_ofNat,
        hA_map, matrix_map_pow']
      ext u v
      by_cases huv : u = v <;>
        simp [huv, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply, Matrix.ofNat_apply,
          Matrix.map_apply]
    rw [hmap, haev_int]
    ext u v
    simp
  have hdeg_ge : 6 ≤ (minpoly ℚ A).natDegree := by
    by_contra hlt
    push Not at hlt
    have hsum : Polynomial.aeval A (minpoly ℚ A) =
        (minpoly ℚ A).coeff 0 • (1 : Matrix G G ℚ) + (minpoly ℚ A).coeff 1 • A +
          (minpoly ℚ A).coeff 2 • A ^ 2 + (minpoly ℚ A).coeff 3 • A ^ 3 +
          (minpoly ℚ A).coeff 4 • A ^ 4 + (minpoly ℚ A).coeff 5 • A ^ 5 := by
      rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le (Nat.lt_succ_iff.mp hlt)),
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_zero]
      simp [add_assoc]
    rw [minpoly.aeval ℚ A, hpow_map 2, hpow_map 3, hpow_map 4, hpow_map 5, hA_map] at hsum
    have h0 := congrFun (congrFun hsum (0, 0)) (0, 0)
    have h1 := congrFun (congrFun hsum (0, 0)) (1, 0)
    have h2 := congrFun (congrFun hsum (0, 0)) (2, 0)
    have h3 := congrFun (congrFun hsum (0, 0)) (0, 1)
    have h4 := congrFun (congrFun hsum (0, 0)) (1, 1)
    have h5 := congrFun (congrFun hsum (0, 0)) (2, 1)
    simp only [Matrix.zero_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, eq_intCast] at h0 h1 h2 h3 h4 h5
    have hrow : A_int (0, 0) (0, 0) = 0 ∧ (A_int ^ 2) (0, 0) (0, 0) = 3 ∧
        (A_int ^ 3) (0, 0) (0, 0) = 0 ∧ (A_int ^ 4) (0, 0) (0, 0) = 19 ∧
        (A_int ^ 5) (0, 0) (0, 0) = 2 ∧ A_int (0, 0) (1, 0) = 1 ∧
        (A_int ^ 2) (0, 0) (1, 0) = 0 ∧ (A_int ^ 3) (0, 0) (1, 0) = 6 ∧
        (A_int ^ 4) (0, 0) (1, 0) = 1 ∧ (A_int ^ 5) (0, 0) (1, 0) = 45 ∧
        A_int (0, 0) (2, 0) = 0 ∧ (A_int ^ 2) (0, 0) (2, 0) = 1 ∧
        (A_int ^ 3) (0, 0) (2, 0) = 1 ∧ (A_int ^ 4) (0, 0) (2, 0) = 10 ∧
        (A_int ^ 5) (0, 0) (2, 0) = 15 ∧ A_int (0, 0) (0, 1) = 1 ∧
        (A_int ^ 2) (0, 0) (0, 1) = 0 ∧ (A_int ^ 3) (0, 0) (0, 1) = 7 ∧
        (A_int ^ 4) (0, 0) (0, 1) = 0 ∧ (A_int ^ 5) (0, 0) (0, 1) = 51 ∧
        A_int (0, 0) (1, 1) = 0 ∧ (A_int ^ 2) (0, 0) (1, 1) = 2 ∧
        (A_int ^ 3) (0, 0) (1, 1) = 0 ∧ (A_int ^ 4) (0, 0) (1, 1) = 16 ∧
        (A_int ^ 5) (0, 0) (1, 1) = 5 ∧ A_int (0, 0) (2, 1) = 0 ∧
        (A_int ^ 2) (0, 0) (2, 1) = 0 ∧ (A_int ^ 3) (0, 0) (2, 1) = 3 ∧
        (A_int ^ 4) (0, 0) (2, 1) = 4 ∧ (A_int ^ 5) (0, 0) (2, 1) = 30 ∧
        (1 : Matrix G G ℚ) (0, 0) (0, 0) = 1 ∧ (1 : Matrix G G ℚ) (0, 0) (1, 0) = 0 ∧
        (1 : Matrix G G ℚ) (0, 0) (2, 0) = 0 ∧ (1 : Matrix G G ℚ) (0, 0) (0, 1) = 0 ∧
        (1 : Matrix G G ℚ) (0, 0) (1, 1) = 0 ∧ (1 : Matrix G G ℚ) (0, 0) (2, 1) = 0 := by decide
    simp only [hrow, Int.cast_zero, Int.cast_one, Int.cast_ofNat] at h0 h1 h2 h3 h4 h5
    norm_num at h0 h1 h2 h3 h4 h5
    have hlt' : (minpoly ℚ (A_int.map fun x : ℤ ↦ (x : ℚ))).natDegree < 6 := by
      simpa [hA_map] using hlt
    have hm0 : minpoly ℚ A = 0 := by
      rw [hA_map]
      change minpoly ℚ (A_int.map fun x : ℤ ↦ (x : ℚ)) = 0
      ext k
      simp only [Polynomial.coeff_zero]
      rcases k with _ | _ | _ | _ | _ | _ | k <;>
        [linarith; linarith; linarith; linarith; linarith; linarith;
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
    exact minpoly.ne_zero (Algebra.IsIntegral.isIntegral A) hm0
  have hdegP : P.natDegree = 6 := by rw [hP_expand]; compute_degree!
  refine ⟨(Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral A)) (by rw [hP_expand]; monicity!)
    (minpoly.dvd ℚ A haev0) (by omega)).symm, ?_⟩
  have h10 : (C (10 : ℚ) : ℚ[X]) * C (1 / 10 : ℚ) = 1 := by rw [← map_mul]; norm_num
  have hbez10 : (((X - 3) * (X - 1) * (X ^ 2 + 3 * X + 1)) * (X - 3) - C 10 : ℚ[X]) =
      (X ^ 2 - X - 1) * (X ^ 3 - 3 * X ^ 2 - 7 * X + 19) := by
    rw [show (C (10 : ℚ) : ℚ[X]) = 10 from map_ofNat C 10]
    ring
  have hbez : (((X - 3) * (X - 1) * (X ^ 2 + 3 * X + 1)) * ((X - 3) * C (1 / 10 : ℚ)) - 1 :
      ℚ[X]) = (X ^ 2 - X - 1) * ((X ^ 3 - 3 * X ^ 2 - 7 * X + 19) * C (1 / 10 : ℚ)) := by
    calc
      _ = ((X - 3) * (X - 1) * (X ^ 2 + 3 * X + 1)) * (X - 3) * C (1 / 10 : ℚ) -
            C 10 * C (1 / 10 : ℚ) := by rw [h10]; ring
      _ = (((X - 3) * (X - 1) * (X ^ 2 + 3 * X + 1)) * (X - 3) - C 10) * C (1 / 10 : ℚ) := by ring
      _ = _ := by rw [hbez10]; ring
  exact sub_eq_zero.mp (by
    rw [← map_one (Ideal.Quotient.mk (Ideal.span {(X ^ 2 - X - 1 : ℚ[X])})),
      ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact ⟨_, hbez⟩)

end ExplicitExamples

end Papers.arxiv_2609_09222
