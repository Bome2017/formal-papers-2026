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
public import Mathlib.FieldTheory.Galois.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations

import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.FieldTheory.Normal.Closure
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Sylow
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Jacobson.Ideal
import Mathlib.RingTheory.Jacobson.Radical
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Characteristic $p$ Reduction and Galois Group Structure of Wedderburn Summands

This module formalizes Sections 14, 15, and 17 of `arXiv:2609.09222`:

1. **Finite-field summands (Section 14.1, Proposition 14.1 and
   Example 14.3)**: over a finite field $K = \mathbb{F}_q$ with $\mathrm{char}(K) \nmid |G|$, each
   Wedderburn summand $K[X] / (\Psi_{\mathcal{O}, K})$ is a finite field of cardinality
   $|K|^{\deg \Psi_{\mathcal{O}, K}}$ (`card_orbitQuotient_of_finiteField`), and over
   $\mathbb{F}_3$ the $3$-cube $Q_3$ collapses its eigenvalues $\{3, 1, -1, -3\}$ to
   $\{0, 1, -1\}$ (`example_Q3_over_F3`).
2. **Non-semisimple characteristic $p \mid |G|$ reduction (Section 14.2, Proposition 14.4)**: when
   $p = \mathrm{char}(K)$ is prime and divides $|G|$, letting $G' = G / G_{(p)}$ be the
   prime-to-$p$ quotient of $G$ with quotient map $\pi : G \to G'$ and weight function
   $w(s') = |\{s \in S : \pi(s) = s'\}|$, the minimal polynomial $m_{G', w, K}$ of the weighted
   Cayley matrix on $G'$ is squarefree, divides $m_{G, S, K}$, shares the exact same irreducible
   factors as $m_{G, S, K}$, and satisfies
   $$\mathcal{A}_K(\mathrm{Cay}(G, S)) / \mathrm{Jac}(\mathcal{A}_K(\mathrm{Cay}(G, S)))
   \;\simeq_a[K]\; K[X] / (m_{G', w, K})$$
   (`char_dvd_quotient_jacobson_iso`).
3. **Coding-theory scope (Section 15, Remark 15.1)**: exhibits
   $Q_2$ over $\mathbb{F}_3$ and $C_5$ over $\mathbb{F}_2$ where $m_{G, S, \mathbb{F}_q}$ fails
   to divide $X^{|G|} - 1$ (`remark_coding_scope_not_dvd_X_pow_card_sub_one`).
4. **Galois module structure of Wedderburn summands over $\mathbb{Q}$ (Section 17,
   Proposition 17.1, Example 17.2, Corollary 17.3)**:
   proves that for every orbit $\mathcal{O} \in \mathcal{O}_{\mathbb{Q}}(G, S)$, the summand
   $L_{\mathcal{O}} = \mathbb{Q}[X] / (\Psi_{\mathcal{O}, \mathbb{Q}})$ is a Galois extension of
   $\mathbb{Q}$ (`isGalois_orbitQuotient_rat`) with abelian Galois group isomorphic to
   $(\mathbb{Z}/|G|\mathbb{Z})^\times / \mathrm{Stab}(\lambda_{\mathcal{O}})$, where
   $\langle -1 \rangle$ lies in the kernel
   (`zpowers_neg_one_le_ker_galoisCyclotomicToOrbitQuotient`,
   `galoisGroup_orbitQuotient_equiv_quotient`), verifies $d = 12$ (`example_galoisGroup_d12`), and
   packages abelian Galois containment in $\mathbb{Q}(\zeta_{|G|})^+$
   (`summand_abelian_galois_and_cyclotomic_containment`).

## Main declarations

- `Papers.arxiv_2609_09222.card_orbitQuotient_of_finiteField`,
  `Papers.arxiv_2609_09222.example_Q3_over_F3`.
- `Papers.arxiv_2609_09222.weightedCayleyMatrix`,
  `Papers.arxiv_2609_09222.pPrimaryAddSubgroup`,
  `Papers.arxiv_2609_09222.char_dvd_quotient_jacobson_iso`.
- `Papers.arxiv_2609_09222.remark_coding_scope_not_dvd_X_pow_card_sub_one`.
- `Papers.arxiv_2609_09222.cyclotomicAutEquiv`,
  `Papers.arxiv_2609_09222.restrictCyclotomicAut`,
  `Papers.arxiv_2609_09222.orbitQuotientCyclotomicEmb`,
  `Papers.arxiv_2609_09222.isGalois_orbitQuotient_rat`,
  `Papers.arxiv_2609_09222.galoisCyclotomicToOrbitQuotient`,
  `Papers.arxiv_2609_09222.galoisCyclotomicToOrbitQuotient_surjective`,
  `Papers.arxiv_2609_09222.zpowers_neg_one_le_ker_galoisCyclotomicToOrbitQuotient`,
  `Papers.arxiv_2609_09222.galoisGroup_orbitQuotient_equiv_quotient`,
  `Papers.arxiv_2609_09222.example_galoisGroup_d12`,
  `Papers.arxiv_2609_09222.summand_abelian_galois_and_cyclotomic_containment`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Sections 14,
15, and 17):
- Proposition 14.1: `card_orbitQuotient_of_finiteField`.
- Example 14.3: `example_Q3_over_F3`.
- Proposition 14.4: `weightedCayleyMatrix`, `pPrimaryAddSubgroup`,
  `char_dvd_quotient_jacobson_iso`.
- Remark 15.1: `remark_coding_scope_not_dvd_X_pow_card_sub_one`.
- Proposition 17.1, Example 17.2, Corollary 17.3:
  `isGalois_orbitQuotient_rat`, `galoisCyclotomicToOrbitQuotient`,
  `galoisCyclotomicToOrbitQuotient_surjective`,
  `zpowers_neg_one_le_ker_galoisCyclotomicToOrbitQuotient`,
  `galoisGroup_orbitQuotient_equiv_quotient`, `example_galoisGroup_d12`,
  `summand_abelian_galois_and_cyclotomic_containment`.
-/

@[expose] public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Section 14: Characteristic $p$ -/

section CharacteristicP

/-- Proposition 14.1: over a finite field $K = \mathbb{F}_q$ with
$p \nmid |G|$, each Wedderburn summand $K[X] / (\Psi_{\mathcal{O}, K})$ is a finite field
of cardinality $q^{\deg \Psi_{\mathcal{O}, K}}$. -/
theorem card_orbitQuotient_of_finiteField (K : Type*) [Field K] [Fintype K] {G : Type*}
    [AddCommGroup G] [Fintype G] {S : Finset G} (𝒪 : orbitPartition K G S)
    [instF : Fintype (K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1})] :
    Fintype.card (K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1}) =
      Fintype.card K ^ (orbitMinpoly K G S 𝒪.1).natDegree := by
  have hm_ne : orbitMinpoly K G S 𝒪.1 ≠ 0 := (monic_orbitMinpoly 𝒪.2).ne_zero
  let _ := instF
  have _ : Module.Finite K (K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1}) :=
    (AdjoinRoot.powerBasis hm_ne).finite
  rw [Module.card_eq_pow_finrank (K := K) (V := K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1})]
  congr 1
  change Module.finrank K (AdjoinRoot (orbitMinpoly K G S 𝒪.1)) = _
  rw [(AdjoinRoot.powerBasis hm_ne).finrank, AdjoinRoot.powerBasis_dim]

/-- The **weighted Cayley matrix** on an additive group $H$ with weight function $w : H \to K$,
whose $(x, y)$-entry is $w(y - x)$. -/
def weightedCayleyMatrix (K : Type*) {H : Type*} [AddGroup H] (w : H → K) :
    Matrix H H K :=
  Matrix.of fun x y : H ↦ w (y - x)

/-- Definitional unfolding of `weightedCayleyMatrix`. -/
lemma weightedCayleyMatrix_def (K : Type*) {H : Type*} [AddGroup H] (w : H → K) :
    weightedCayleyMatrix K w = Matrix.of fun x y : H ↦ w (y - x) :=
  rfl

/-- Entry evaluation of `weightedCayleyMatrix`. -/
@[simp]
lemma weightedCayleyMatrix_apply (K : Type*) {H : Type*} [AddGroup H] (w : H → K) (x y : H) :
    weightedCayleyMatrix K w x y = w (y - x) :=
  rfl

/-- The $p$-primary torsion subgroup $G_{(p)} = \{g \in G : \exists k \ge 0,\; p^k g = 0\}$ of an
additive abelian group $G$. -/
def pPrimaryAddSubgroup (p : ℕ) (G : Type*) [AddCommGroup G] : AddSubgroup G where
  carrier := {g : G | ∃ k : ℕ, (p ^ k) • g = 0}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro g₁ g₂ ⟨k₁, hk₁⟩ ⟨k₂, hk₂⟩
    refine ⟨k₁ + k₂, ?_⟩
    have h1 : (p ^ (k₁ + k₂)) • g₁ = 0 := by
      rw [pow_add, mul_comm, mul_nsmul', hk₁, nsmul_zero]
    have h2 : (p ^ (k₁ + k₂)) • g₂ = 0 := by
      rw [pow_add, mul_nsmul', hk₂, nsmul_zero]
    rw [smul_add, h1, h2, add_zero]
  neg_mem' := fun ⟨k, hk⟩ ↦ ⟨k, by rw [smul_neg, hk, neg_zero]⟩

private lemma not_prime_dvd_card_quotient_pPrimary {p : ℕ} (hp : p.Prime) (G : Type*)
    [AddCommGroup G] [Finite G] :
    ¬ (p ∣ Nat.card (G ⧸ pPrimaryAddSubgroup p G)) := by
  classical
  let _ := Fintype.ofFinite G; have : Fact p.Prime := ⟨hp⟩
  intro hdvd; rw [Nat.card_eq_fintype_card] at hdvd
  obtain ⟨xbar, hxbar_ord⟩ := exists_prime_addOrderOf_dvd_card p hdvd
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk'_surjective (pPrimaryAddSubgroup p G) xbar
  have hpx_zero : QuotientAddGroup.mk' (pPrimaryAddSubgroup p G) (p • x) = 0 := by
    have hord := addOrderOf_nsmul_eq_zero (QuotientAddGroup.mk' (pPrimaryAddSubgroup p G) x)
    rw [hxbar_ord] at hord; rwa [map_nsmul]
  obtain ⟨k, hk⟩ := (QuotientAddGroup.eq_zero_iff (p • x)).mp hpx_zero
  have hxbar_zero : QuotientAddGroup.mk' (pPrimaryAddSubgroup p G) x = 0 :=
    (QuotientAddGroup.eq_zero_iff x).mpr ⟨k + 1, by rw [pow_succ, mul_nsmul', hk]⟩
  rw [hxbar_zero, addOrderOf_zero] at hxbar_ord
  exact hp.ne_one hxbar_ord.symm

private lemma common_eigenvector_of_commuting_family {L V : Type*} [Field L] [IsAlgClosed L]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    {ι : Type*} (T : ι → Module.End L V) (hcomm : ∀ i j : ι, T i * T j = T j * T i)
    (W : Submodule L V) (hW_ne : W ≠ ⊥) (hW_inv : ∀ i : ι, ∀ v ∈ W, T i v ∈ W) :
    ∃ v ∈ W, v ≠ 0 ∧ ∀ i : ι, ∃ c : L, T i v = c • v := by
  suffices h : ∀ n : ℕ, Module.finrank L W = n →
      ∃ v ∈ W, v ≠ 0 ∧ ∀ i : ι, ∃ c : L, T i v = c • v from h (Module.finrank L W) rfl
  intro n
  induction n using Nat.strong_induction_on generalizing W with
  | ind n ih =>
    intro hfin
    by_cases hall_scalar : ∀ i : ι, ∃ c : L, ∀ v ∈ W, T i v = c • v
    · obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      exact ⟨v, hvW, hv0, fun i ↦ let ⟨c, hc⟩ := hall_scalar i; ⟨c, hc v hvW⟩⟩
    · push Not at hall_scalar; obtain ⟨i₀, hi₀⟩ := hall_scalar
      have : Nontrivial W := Submodule.nontrivial_iff_ne_bot.mpr hW_ne
      obtain ⟨α, hα⟩ := Module.End.exists_eigenvalue (LinearMap.restrict (T i₀) (hW_inv i₀))
      let W' : Submodule L V := W ⊓ LinearMap.ker (T i₀ - α • LinearMap.id)
      have hker_iff : ∀ v, v ∈ LinearMap.ker (T i₀ - α • LinearMap.id) ↔ T i₀ v = α • v :=
        fun v ↦ by simp [sub_eq_zero]
      have hW'_ne : W' ≠ ⊥ := by
        rw [Submodule.ne_bot_iff]
        obtain ⟨w, hw_mem, hw_ne⟩ :=
          Submodule.exists_mem_ne_zero_of_ne_bot (Module.End.hasEigenvalue_iff.mp hα)
        exact ⟨(w : V), Submodule.mem_inf.mpr ⟨w.2, (hker_iff (w : V)).mpr
          (congrArg Subtype.val (Module.End.mem_eigenspace_iff.mp hw_mem))⟩,
          fun h0 ↦ hw_ne (Subtype.ext h0)⟩
      have hW'_lt : W' < W := lt_of_le_of_ne inf_le_left fun heq ↦ by
        obtain ⟨v₀, hv₀W, hv₀_ne⟩ := hi₀ α
        exact hv₀_ne ((hker_iff v₀).mp (Submodule.mem_inf.mp (heq.symm ▸ hv₀W)).2)
      have hW'_inv : ∀ j : ι, ∀ v ∈ W', T j v ∈ W' := fun j v hv ↦ by
        rcases Submodule.mem_inf.mp hv with ⟨hvW, hvKer⟩
        refine Submodule.mem_inf.mpr ⟨hW_inv j v hvW, (hker_iff _).mpr ?_⟩
        change (T i₀ * T j) v = α • T j v
        rw [LinearMap.congr_fun (hcomm i₀ j) v]
        change T j (T i₀ v) = α • T j v
        rw [(hker_iff v).mp hvKer, map_smul]
      obtain ⟨v, hvW', hv0, hv_eig⟩ :=
        ih (Module.finrank L W') (hfin ▸ Submodule.finrank_lt_finrank_of_lt hW'_lt)
          W' hW'_ne hW'_inv rfl
      exact ⟨v, (Submodule.mem_inf.mp hvW').1, hv0, hv_eig⟩

private lemma matrix_map_pow'' {K L n : Type*} [Semiring K] [Semiring L] [Fintype n]
    [DecidableEq n] (i : K →+* L) (A : Matrix n n K) (k : ℕ) :
    (A.map i) ^ k = (A ^ k).map i := by
  simpa [RingHom.mapMatrix_apply] using (map_pow i.mapMatrix A k).symm

private lemma aeval_matrix_map'' {K L n : Type*} [Field K] [Field L] [Fintype n] [DecidableEq n]
    (i : K →+* L) (A : Matrix n n K) (p : K[X]) :
    Polynomial.aeval (A.map i) (p.map i) = (Polynomial.aeval A p).map i := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => simp only [Polynomial.map_add, map_add, ihp, ihq]; ext; simp
  | monomial k c =>
    rw [Polynomial.map_monomial, Polynomial.aeval_monomial, Polynomial.aeval_monomial,
      Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, matrix_map_pow'']
    ext u v; by_cases huv : u = v <;> simp [huv]

private lemma aeval_conj_matrix'' {L m n : Type*} [Field L] [Fintype m] [DecidableEq m]
    [Fintype n] [DecidableEq n] (F : Matrix m n L) (Finv : Matrix n m L)
    (hFF : F * Finv = 1) (hFF' : Finv * F = 1) (D : Matrix n n L) (p : L[X]) :
    Polynomial.aeval (F * D * Finv) p = F * Polynomial.aeval D p * Finv := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, ihp, ihq, map_add, Matrix.mul_add, Matrix.add_mul]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
      Algebra.algebraMap_eq_smul_one, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    induction k with
    | zero => rw [pow_zero, pow_zero, Matrix.mul_one, hFF]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Finv F, hFF', Matrix.one_mul]

private lemma aeval_diagonal_apply'' {L n : Type*} [Field L] [Fintype n] [DecidableEq n]
    (d : n → L) (p : L[X]) :
    Polynomial.aeval (Matrix.diagonal d) p =
      Matrix.diagonal (fun i ↦ Polynomial.aeval (d i) p) := by
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq => rw [map_add, ihp, ihq]; ext i j; by_cases hij : i = j <;> simp [hij]
  | monomial k c =>
    simp only [Polynomial.aeval_def, Polynomial.eval₂_monomial, Algebra.algebraMap_eq_smul_one,
      Matrix.diagonal_pow]
    ext i j; by_cases hij : i = j <;> simp [hij]

private lemma aeval_matrix_eq_zero_iff_of_dft_conj' {K H : Type*} [Field K] [AddCommGroup H]
    [Fintype H] [DecidableEq H] (hchar : ¬ (ringChar K ∣ Fintype.card H))
    (M : Matrix H H K) (d : AddChar H (AlgebraicClosure K) → AlgebraicClosure K)
    (hconj : M.map (algebraMap K (AlgebraicClosure K)) =
      dftMatrix K H * Matrix.diagonal d * dftMatrixInv K H) (p : K[X]) :
    Polynomial.aeval M p = 0 ↔
      ∀ ψ : AddChar H (AlgebraicClosure K), Polynomial.aeval (d ψ) p = 0 := by
  let L := AlgebraicClosure K; let i : K →+* L := algebraMap K L
  have hFF := dftMatrix_mul_dftMatrixInv K H hchar
  have hFF' := dftMatrixInv_mul_dftMatrix K H hchar
  let D : Matrix (AddChar H L) (AddChar H L) L :=
    Matrix.diagonal fun ψ ↦ Polynomial.aeval (d ψ) p
  have haev_map : Polynomial.aeval (M.map i) (p.map i) =
      dftMatrix K H * D * dftMatrixInv K H := by
    rw [hconj, aeval_conj_matrix'' _ _ hFF hFF', aeval_diagonal_apply'']
    congr 2; ext ψ₁ ψ₂
    by_cases hψ : ψ₁ = ψ₂
    · subst hψ
      simp only [D, Matrix.diagonal_apply_eq, Polynomial.aeval_def, Polynomial.eval₂_map]
      rfl
    · simp [D, hψ]
  constructor
  · intro hp0 ψ
    have hML0 : Polynomial.aeval (M.map i) (p.map i) = 0 := by
      rw [aeval_matrix_map'', hp0]; ext; simp
    have hD0 : D = 0 := by
      calc D = (dftMatrixInv K H * dftMatrix K H) * D * (dftMatrixInv K H * dftMatrix K H) := by
            rw [hFF', Matrix.one_mul, Matrix.mul_one]
        _ = dftMatrixInv K H * (dftMatrix K H * D * dftMatrixInv K H) * dftMatrix K H := by
            simp only [Matrix.mul_assoc]
        _ = 0 := by rw [← haev_map, hML0, Matrix.mul_zero, Matrix.zero_mul]
    simpa [D] using congrFun (congrFun hD0 ψ) ψ
  · intro hall
    have hD0 : D = 0 := by
      ext ψ₁ ψ₂
      by_cases hψ : ψ₁ = ψ₂
      · subst hψ; simpa [D] using hall ψ₁
      · simp [D, hψ]
    have hML0 : Polynomial.aeval (M.map i) (p.map i) = 0 := by
      rw [haev_map, hD0, Matrix.mul_zero, Matrix.zero_mul]
    rw [aeval_matrix_map''] at hML0
    ext u v; exact (RingHom.injective i) (by simpa using congrFun (congrFun hML0 u) v)

private lemma root_minpoly_adjMatrix_mem_cayleyEigenvalues (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (μ : AlgebraicClosure K) :
    Polynomial.aeval μ (minpoly K ((addCayley (S : Set G)).adjMatrix K)) = 0 ↔
      μ ∈ cayleyEigenvalues K G S := by
  let L := AlgebraicClosure K; let i : K →+* L := algebraMap K L
  let A_K : Matrix G G K := (addCayley (S : Set G)).adjMatrix K
  let A_L : Matrix G G L := (addCayley (S : Set G)).adjMatrix L
  have hAL_eq : A_L = A_K.map i := by ext u v; simp [A_L, A_K, adjMatrix_apply]
  constructor
  · intro hμ
    let T_A : Module.End L (G → L) := Matrix.toLin' A_L
    have haev_TA :
        ∀ p : L[X], Polynomial.aeval T_A p = Matrix.toLin' (Polynomial.aeval A_L p) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => rw [map_add, ihp, ihq, map_add, map_add]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, smul_mul_assoc, one_mul, one_mul,
          map_smul]
        congr 1; induction k with
        | zero => simp [Matrix.toLin'_one]; rfl
        | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.toLin'_mul]; rfl
    have hmin_TA : minpoly L T_A = minpoly L A_L := by
      have hdvd1 : minpoly L T_A ∣ minpoly L A_L :=
        minpoly.dvd L T_A (by rw [haev_TA, minpoly.aeval L A_L, map_zero])
      have hdvd2 : minpoly L A_L ∣ minpoly L T_A :=
        minpoly.dvd L A_L ((LinearEquiv.injective (Matrix.toLin' : Matrix G G L ≃ₗ[L] _))
          (by rw [← haev_TA, minpoly.aeval L T_A, map_zero]))
      exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
        (minpoly.monic (Algebra.IsIntegral.isIntegral T_A))
        (minpoly.monic (Algebra.IsIntegral.isIntegral A_L)) hdvd1
        (Polynomial.natDegree_le_of_dvd hdvd2
          (minpoly.ne_zero (Algebra.IsIntegral.isIntegral (R := L) T_A)))).symm
    have heig : Module.End.HasEigenvalue T_A μ := by
      have hneg_unit : IsUnit (-(T_A - algebraMap L (Module.End L (G → L)) μ)) ↔
          IsUnit (T_A - algebraMap L (Module.End L (G → L)) μ) :=
        ⟨fun h ↦ by simpa using h.neg, fun h ↦ h.neg⟩
      rw [Module.End.hasEigenvalue_iff_mem_spectrum, spectrum.mem_iff, ← neg_sub T_A, hneg_unit]
      intro hunit
      have hmin_eq_map : minpoly L A_L = (minpoly K A_K).map i := by
        have hdvd1 : minpoly L A_L ∣ (minpoly K A_K).map i := minpoly.dvd L A_L (by
          rw [hAL_eq, aeval_matrix_map'', minpoly.aeval K A_K]; ext; simp)
        set mL := minpoly L A_L
        have hmL_mon : mL.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral A_L)
        obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap K L)
          (LinearMap.ker_eq_bot.mpr i.injective)
        let p₀ : K[X] := ∑ d ∈ Finset.range (mL.natDegree + 1),
          Polynomial.monomial d (π (mL.coeff d))
        have hp₀_coeff_eq : ∀ k, p₀.coeff k =
            ∑ d ∈ Finset.range (mL.natDegree + 1),
              (Polynomial.monomial d (π (mL.coeff d))).coeff k := fun k ↦ by
          dsimp [p₀]; exact map_sum (Polynomial.lcoeff K k) _ (Finset.range (mL.natDegree + 1))
        have hp₀_coeff : p₀.coeff mL.natDegree = 1 := by
          have h1 : π 1 = 1 := DFunLike.congr_fun hπ 1
          rw [hp₀_coeff_eq, Finset.sum_eq_single mL.natDegree]
          · simp [hmL_mon.coeff_natDegree, h1]
          · intro d _ hd; simp [Polynomial.coeff_monomial, hd]
          · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _))).elim
        have hp₀_ne : p₀ ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hp₀_coeff, h0, coeff_zero])
        have hp₀_deg : p₀.natDegree ≤ mL.natDegree :=
          natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ by
            rw [hp₀_coeff_eq]; refine Finset.sum_eq_zero fun d hd ↦ ?_
            simp [Polynomial.coeff_monomial, show d ≠ k by have := Finset.mem_range.mp hd; omega]
        have haev_p₀ : Polynomial.aeval A_K p₀ = 0 := by
          have haev_mL := minpoly.aeval L A_L
          rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le le_rfl)] at haev_mL
          change ∑ d ∈ Finset.range (mL.natDegree + 1), mL.coeff d • A_L ^ d = 0 at haev_mL
          rw [hAL_eq] at haev_mL; ext u v
          have huv := congrArg π (congrFun (congrFun haev_mL u) v)
          simp only [Matrix.zero_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
            matrix_map_pow'', Matrix.map_apply, map_zero, map_sum] at huv
          have hlin : ∑ d ∈ Finset.range (mL.natDegree + 1),
              π (mL.coeff d) * (A_K ^ d) u v = 0 := by
            rw [← huv]; refine Finset.sum_congr rfl fun d _ ↦ ?_
            rw [mul_comm (mL.coeff d), ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
          simpa [p₀, map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
            Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using hlin
        have hdeg_le : (minpoly K A_K).natDegree ≤ mL.natDegree :=
          (natDegree_le_of_dvd (minpoly.dvd K A_K haev_p₀) hp₀_ne).trans hp₀_deg
        exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le hmL_mon
          ((minpoly.monic (Algebra.IsIntegral.isIntegral A_K)).map i) hdvd1
          (by simpa [Polynomial.natDegree_map] using hdeg_le)).symm
      have haev_mu : Polynomial.aeval μ (minpoly L T_A) = 0 := by
        rw [hmin_TA, hmin_eq_map, Polynomial.aeval_def, Polynomial.eval₂_map]; exact hμ
      obtain ⟨q, hq⟩ := (Polynomial.dvd_iff_isRoot (p := minpoly L T_A) (a := μ)).mpr
        (Polynomial.IsRoot.def.mpr haev_mu)
      have hq_ne : q ≠ 0 := fun hq0 ↦
        minpoly.ne_zero (Algebra.IsIntegral.isIntegral T_A) (by rw [hq, hq0, mul_zero])
      have hdeg_lt : q.natDegree < (minpoly L T_A).natDegree := by
        rw [hq, Polynomial.natDegree_mul (Polynomial.X_sub_C_ne_zero μ) hq_ne,
          Polynomial.natDegree_X_sub_C]; omega
      have haev_q_ne : Polynomial.aeval T_A q ≠ 0 := fun hq0 ↦
        not_le_of_gt hdeg_lt (Polynomial.natDegree_le_of_dvd (minpoly.dvd L T_A hq0) hq_ne)
      have hprod0 :
          (T_A - algebraMap L (Module.End L (G → L)) μ) * Polynomial.aeval T_A q = 0 := by
        have := congrArg (Polynomial.aeval T_A) hq
        simpa [map_mul, minpoly.aeval L T_A] using this.symm
      exact haev_q_ne (hunit.mul_right_eq_zero.mp hprod0)
    let shift : G → Module.End L (G → L) := fun x ↦
      { toFun := fun f g ↦ f (g + x), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have hshift_comm : ∀ x y : G, shift x * shift y = shift y * shift x := fun x y ↦ by
      refine LinearMap.ext fun f ↦ _root_.funext fun g ↦ ?_
      change f (g + x + y) = f (g + y + x); rw [add_assoc, add_comm x y, ← add_assoc]
    have hTA_shift : ∀ x : G, shift x * T_A = T_A * shift x := fun x ↦ by
      refine LinearMap.ext fun f ↦ _root_.funext fun g ↦ ?_
      change ∑ h : G, A_L (g + x) h * f h = ∑ h : G, A_L g h * f (h + x)
      rw [← Equiv.sum_comp (Equiv.addRight x) fun h ↦ A_L (g + x) h * f h]
      refine Finset.sum_congr rfl fun h _ ↦ ?_
      change (if (addCayley (S : Set G)).Adj (g + x) (h + x) then (1 : L) else 0) * f (h + x) =
        (if (addCayley (S : Set G)).Adj g h then (1 : L) else 0) * f (h + x)
      simp only [addCayley_adj_iff_sub_mem hS, add_sub_add_right_eq_sub]
    obtain ⟨f, hfE, hf0, hf_eig⟩ :=
      common_eigenvector_of_commuting_family shift hshift_comm (Module.End.eigenspace T_A μ)
        (Module.End.hasEigenvalue_iff.mp heig) fun x f hf ↦ by
          rw [Module.End.mem_eigenspace_iff] at hf ⊢
          calc T_A (shift x f) = (shift x * T_A) f := by rw [hTA_shift x]; rfl
            _ = shift x (μ • f) := by change shift x (T_A f) = _; rw [hf]
            _ = μ • shift x f := map_smul (shift x) μ f
    choose χ hχ using hf_eig
    have hf0_zero : f 0 ≠ 0 := fun h0 ↦ hf0 (_root_.funext fun x ↦ by
      have hx := congrFun (hχ x) 0; change f (0 + x) = χ x * f 0 at hx
      rwa [zero_add, h0, mul_zero] at hx)
    let ψ : AddChar G L :=
      { toFun := χ,
        map_zero_eq_one' := mul_right_cancel₀ hf0_zero (by
          have h0 := congrFun (hχ 0) 0; change f (0 + 0) = χ 0 * f 0 at h0
          rw [add_zero] at h0; exact h0.symm.trans (one_mul (f 0)).symm),
        map_add_eq_mul' := fun x y ↦ mul_right_cancel₀ hf0_zero (by
          have hxy := congrFun (hχ (x + y)) 0; change f (0 + (x + y)) = χ (x + y) * f 0 at hxy
          have hy := congrFun (hχ y) x; change f (x + y) = χ y * f x at hy
          have hx := congrFun (hχ x) 0; change f (0 + x) = χ x * f 0 at hx
          rw [zero_add] at hxy hx; rw [hy, hx] at hxy; linear_combination -hxy) }
    refine (mem_cayleyEigenvalues_iff K G S μ).mpr ⟨ψ, ?_⟩
    have h0 := congrFun (Module.End.mem_eigenspace_iff.mp hfE) 0
    change ∑ h : G, A_L 0 h * f h = μ * f 0 at h0
    have hsum_eq : ∑ h : G, A_L 0 h * f h = charSum S ψ * f 0 := by
      simp_rw [A_L, adjMatrix_addCayley_apply hS, sub_zero, boole_mul]
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun h _ hh ↦ by simp [hh])]
      have hcongr : ∑ s ∈ S, (if s ∈ (S : Set G) then f s else 0) = ∑ s ∈ S, χ s * f 0 :=
        Finset.sum_congr rfl fun s hs ↦ by
          have hs0 := congrFun (hχ s) 0; change f (0 + s) = χ s * f 0 at hs0
          rw [zero_add] at hs0; simp [hs, hs0]
      rw [hcongr, ← Finset.sum_mul]; rfl
    rw [hsum_eq] at h0; exact mul_right_cancel₀ hf0_zero h0
  · intro hμ; obtain ⟨ψ, rfl⟩ := (mem_cayleyEigenvalues_iff K G S μ).mp hμ
    let v : G → L := fun g ↦ ψ g
    have hv_ne : v ≠ 0 := fun hv0 ↦ (one_ne_zero : (1 : L) ≠ 0) (by
      have h0 := congrFun hv0 0; change ψ 0 = 0 at h0; simp at h0)
    have hv_eig : A_L.mulVec v = charSum S ψ • v := by
      ext g
      simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, v, A_L,
        adjMatrix_addCayley_apply hS, boole_mul]
      rw [Fintype.sum_equiv (Equiv.subRight g) (fun h ↦ if h - g ∈ (S : Set G) then ψ h else 0)
        (fun s ↦ if s ∈ (S : Set G) then ψ (s + g) else 0)
        (fun h ↦ by simp [Equiv.subRight_apply]),
        ← Finset.sum_subset (Finset.subset_univ S) (fun s _ hs ↦ by simp [hs])]
      trans ∑ s ∈ S, ψ s * ψ g
      · exact Finset.sum_congr rfl fun s hs ↦ by simp [hs, ψ.map_add_eq_mul]
      · rw [← Finset.sum_mul]; rfl
    have hpow : ∀ k : ℕ, (A_L ^ k).mulVec v = (charSum S ψ) ^ k • v := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, hv_eig, smul_smul,
          pow_succ]
    have haev_poly :
        ∀ p : L[X], (Polynomial.aeval A_L p).mulVec v =
          (Polynomial.aeval (charSum S ψ) p) • v := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => rw [map_add, Matrix.add_mulVec, ihp, ihq, map_add, add_smul]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
          smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow, smul_smul,
          Algebra.algebraMap_self, RingHom.id_apply]
    have haev_vec : (Polynomial.aeval A_L ((minpoly K A_K).map i)).mulVec v = 0 := by
      rw [show Polynomial.aeval A_L ((minpoly K A_K).map i) = 0 by
        rw [hAL_eq, aeval_matrix_map'', minpoly.aeval K A_K]; ext; simp, Matrix.zero_mulVec]
    rw [haev_poly, Polynomial.aeval_map_algebraMap] at haev_vec
    by_contra hne0; apply hv_ne
    have h1 := congrArg ((Polynomial.aeval (charSum S ψ) (minpoly K A_K))⁻¹ • ·) haev_vec
    rwa [smul_smul, inv_mul_cancel₀ hne0, one_smul, smul_zero] at h1

private lemma weightedCayleyMatrix_pPrimary_properties (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (hp : (ringChar K).Prime)
    [Fintype (G ⧸ pPrimaryAddSubgroup (ringChar K) G)]
    [DecidableEq (G ⧸ pPrimaryAddSubgroup (ringChar K) G)]
    (w : (G ⧸ pPrimaryAddSubgroup (ringChar K) G) → K)
    (hw : ∀ s', w s' = ((S.filter fun s ↦
      QuotientAddGroup.mk' (pPrimaryAddSubgroup (ringChar K) G) s = s').card : K)) :
    Squarefree (minpoly K (weightedCayleyMatrix K w)) ∧
      minpoly K (weightedCayleyMatrix K w) ∣ minpoly K ((addCayley (S : Set G)).adjMatrix K) ∧
      ∀ q : K[X], Irreducible q → q ∣ minpoly K ((addCayley (S : Set G)).adjMatrix K) →
        q ∣ minpoly K (weightedCayleyMatrix K w) := by
  classical
  let p := ringChar K; let P := pPrimaryAddSubgroup p G; let π := QuotientAddGroup.mk' P
  let W := weightedCayleyMatrix K w; let A := (addCayley (S : Set G)).adjMatrix K
  have : Fact p.Prime := ⟨hp⟩
  have hchar_G' : ¬ (ringChar K ∣ Fintype.card (G ⧸ P)) :=
    Nat.card_eq_fintype_card (α := G ⧸ P) ▸ not_prime_dvd_card_quotient_pPrimary hp G
  let L := AlgebraicClosure K; let i : K →+* L := algebraMap K L
  have hcharK : CharP K p := ringChar.charP K
  have hcharL : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
  have hW_mul_dft :
      W.map i * dftMatrix K (G ⧸ P) = dftMatrix K (G ⧸ P) *
        Matrix.diagonal (fun ψ' : AddChar (G ⧸ P) L ↦ charSum S (ψ'.compAddMonoidHom π)) := by
    ext x' ψ'
    rw [Matrix.mul_apply, Matrix.mul_diagonal]
    simp_rw [Matrix.map_apply, W, weightedCayleyMatrix_apply, dftMatrix_apply]
    rw [Fintype.sum_equiv (Equiv.subRight x') _ (fun s' ↦ i (w s') * ψ' (s' + x'))
      fun y' ↦ by simp [Equiv.subRight_apply]]
    have hfiber : (∑ s' : G ⧸ P, i (w s') * ψ' (s' + x')) = ∑ s ∈ S, ψ' (π s + x') := by
      have hpart : (∑ s' : G ⧸ P, ∑ s ∈ S.filter (fun s ↦ π s = s'), ψ' (π s + x')) =
          ∑ s ∈ S, ψ' (π s + x') := by
        rw [← Finset.sum_biUnion]
        · congr 1; ext s; simp
        · intro s₁ _ s₂ _ hne; rw [Function.onFun, Finset.disjoint_filter]
          intro s _ h1 h2; exact hne (h1.symm.trans h2)
      rw [← hpart]; refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [Finset.sum_congr rfl fun s hs ↦ by rw [(Finset.mem_filter.mp hs).2],
        Finset.sum_const, nsmul_eq_mul, hw s', map_natCast]
    rw [hfiber]; simp_rw [AddChar.map_add_eq_mul, mul_comm _ (ψ' x')]
    rw [← Finset.mul_sum, charSum_def]; rfl
  have hWL_conj :
      W.map i = dftMatrix K (G ⧸ P) *
        Matrix.diagonal (fun ψ' : AddChar (G ⧸ P) L ↦ charSum S (ψ'.compAddMonoidHom π)) *
        dftMatrixInv K (G ⧸ P) := by
    rw [← hW_mul_dft, Matrix.mul_assoc, dftMatrix_mul_dftMatrixInv K (G ⧸ P) hchar_G',
      Matrix.mul_one]
  have haeval_W_iff := aeval_matrix_eq_zero_iff_of_dft_conj' hchar_G' W
    (fun ψ' : AddChar (G ⧸ P) L ↦ charSum S (ψ'.compAddMonoidHom π)) hWL_conj
  have hchar_factor :
      ∀ ψ : AddChar G L, ∃ ψ' : AddChar (G ⧸ P) L, ψ'.compAddMonoidHom π = ψ := fun ψ ↦ by
    have hker_le : ∀ g ∈ P, ψ g = 1 := by
      rintro g ⟨k, hk⟩
      have hpow1 : (ψ g) ^ (p ^ k) = 1 := by
        rw [← AddChar.map_nsmul_eq_pow, hk, AddChar.map_zero_eq_one]
      have hneg1_pow : (-1 : L) ^ p = -1 := by
        rcases hp.eq_two_or_odd with hp2 | hp_odd
        · have hp0 : (p : L) = 0 := CharP.cast_eq_zero L p
          change p = 2 at hp2; rw [hp2] at hp0 ⊢; push_cast at hp0; linear_combination hp0
        · exact (Nat.odd_iff.mpr hp_odd).neg_one_pow
      have hsub_pow : ∀ m : ℕ, (ψ g - 1) ^ (p ^ m) = (ψ g) ^ (p ^ m) - 1 := fun m ↦ by
        induction m with
        | zero => simp
        | succ m ihm =>
          rw [pow_succ, pow_mul, ihm, sub_eq_add_neg, add_pow_char, hneg1_pow, ← pow_mul,
            ← pow_succ, ← sub_eq_add_neg]
      have hadd := hsub_pow k; rw [hpow1, sub_self] at hadd
      exact sub_eq_zero.mp ((pow_eq_zero_iff (pow_ne_zero k hp.ne_zero)).mp hadd)
    let ψ' : AddChar (G ⧸ P) L :=
      { toFun := Quotient.lift ψ fun a b hab ↦ by
          have h1 : ψ (-a + b) = 1 := hker_le _ (QuotientAddGroup.leftRel_apply.mp hab)
          rw [AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv] at h1
          have hne0 : ψ a ≠ 0 := fun h0 ↦ one_ne_zero (by
            have h0' := AddChar.map_zero_eq_one ψ
            rw [← add_neg_cancel a, AddChar.map_add_eq_mul, h0, zero_mul] at h0'; exact h0'.symm)
          have h2 := congrArg (ψ a * ·) h1; rw [mul_inv_cancel_left₀ hne0, mul_one] at h2
          exact h2.symm,
        map_zero_eq_one' := AddChar.map_zero_eq_one ψ,
        map_add_eq_mul' := fun a b ↦ Quotient.inductionOn₂' a b fun x y ↦
          AddChar.map_add_eq_mul ψ x y }
    exact ⟨ψ', by ext g; rfl⟩
  have hsq_W : Squarefree (minpoly K W) := by
    set mW := minpoly K W
    have hmW_ne : mW ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral W)
    intro d hd; by_contra hd_nunit
    obtain ⟨q, hq_irr, hq_dvd_d⟩ := WfDvdMonoid.exists_irreducible_factor hd_nunit
      fun hd0 ↦ hmW_ne (by simpa [hd0] using hd)
    obtain ⟨r, hr⟩ := dvd_trans (mul_dvd_mul hq_dvd_d hq_dvd_d) hd
    let u : K[X] := q * r
    have hm_qu : mW = q * u := by dsimp [u]; rw [hr, mul_assoc]
    have hu_ne : u ≠ 0 := fun hu0 ↦ hmW_ne (by rw [hm_qu, hu0, mul_zero])
    have haev_u_ne : Polynomial.aeval W u ≠ 0 := fun hu0 ↦ by
      obtain ⟨c, hc⟩ := minpoly.dvd K W hu0
      have hquc : q * u * c = u := by rw [← hm_qu, ← hc]
      exact hq_irr.not_isUnit (isUnit_iff_exists_inv.mpr ⟨c, mul_left_cancel₀ hu_ne
        (by linear_combination hquc)⟩)
    obtain ⟨ψ', hψ'_u⟩ : ∃ ψ' : AddChar (G ⧸ P) L,
        Polynomial.aeval (charSum S (ψ'.compAddMonoidHom π)) u ≠ 0 := by
      by_contra hall; push Not at hall; exact haev_u_ne ((haeval_W_iff u).mpr hall)
    have hψ'_m : Polynomial.aeval (charSum S (ψ'.compAddMonoidHom π)) mW = 0 :=
      (haeval_W_iff mW).mp (minpoly.aeval K W) ψ'
    rw [hm_qu, map_mul, mul_eq_zero] at hψ'_m
    exact hψ'_u (minpoly.dvd_iff.mp (dvd_trans
      (minpoly.dvd K _ (hψ'_m.resolve_right hψ'_u)) (dvd_mul_right q r)))
  refine ⟨hsq_W, minpoly.dvd K W ((haeval_W_iff _).mpr fun ψ' ↦
    (root_minpoly_adjMatrix_mem_cayleyEigenvalues K hS _).mpr
      ((mem_cayleyEigenvalues_iff K G S _).mpr ⟨ψ'.compAddMonoidHom π, rfl⟩)), ?_⟩
  intro q hq_irr hq_dvd
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_aeval_eq_zero L q
    (Polynomial.degree_pos_of_irreducible hq_irr).ne'
  obtain ⟨ψ, rfl⟩ := (mem_cayleyEigenvalues_iff K G S μ).mp
    ((root_minpoly_adjMatrix_mem_cayleyEigenvalues K hS μ).mp
      (minpoly.dvd_iff.mp (dvd_trans (minpoly.dvd K μ hμ) hq_dvd)))
  obtain ⟨ψ', rfl⟩ := hchar_factor ψ
  obtain ⟨c, hc⟩ := minpoly.dvd K _ hμ
  have hc_unit : IsUnit c := (hq_irr.isUnit_or_isUnit hc).resolve_left
    (minpoly.irreducible (Algebra.IsIntegral.isIntegral _)).not_isUnit
  obtain ⟨u, rfl⟩ := hc_unit
  have hdvd_q : q ∣ minpoly K (charSum S (ψ'.compAddMonoidHom π)) :=
    ⟨(u⁻¹ : K[X]ˣ), by
      rw [hc, mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, mul_one]⟩
  exact dvd_trans hdvd_q
    (minpoly.dvd K _ ((haeval_W_iff (minpoly K W)).mp (minpoly.aeval K W) ψ'))

private lemma quotient_jacobson_iso_of_radical {K : Type*} [Field K] {m m_rad : K[X]}
    (hm_ne : m ≠ 0) (hm_rad_ne : m_rad ≠ 0) (hsq : Squarefree m_rad)
    (hdvd : m_rad ∣ m) (hirr : ∀ q : K[X], Irreducible q → q ∣ m → q ∣ m_rad) :
    Nonempty (((K[X] ⧸ Ideal.span {m}) ⧸ Ring.jacobson (K[X] ⧸ Ideal.span {m})) ≃ₐ[K]
      (K[X] ⧸ Ideal.span {m_rad})) := by
  have hex_pow : ∃ k : ℕ, m ∣ m_rad ^ k := by
    suffices h : ∀ f : K[X], f ≠ 0 → (∀ q : K[X], Irreducible q → q ∣ f → q ∣ m_rad) →
        ∃ k : ℕ, f ∣ m_rad ^ k from h m hm_ne hirr
    intro f; induction f using UniqueFactorizationMonoid.induction_on_prime with
    | h₁ => intro hf0 _; exact (hf0 rfl).elim
    | h₂ u hu => exact fun _ _ ↦ ⟨0, pow_zero m_rad ▸ hu.dvd⟩
    | h₃ f' q hf'_ne hq_prime ih =>
      intro _ hall
      obtain ⟨k, hk⟩ := ih hf'_ne fun r hr hr_dvd ↦ hall r hr (dvd_mul_of_dvd_right hr_dvd q)
      exact ⟨k + 1, pow_succ' m_rad k ▸
        mul_dvd_mul (hall q hq_prime.irreducible (dvd_mul_right q f')) hk⟩
  obtain ⟨k_pow, hk_pow⟩ := hex_pow
  let R := K[X] ⧸ Ideal.span {m}; let Q := K[X] ⧸ Ideal.span {m_rad}
  have hfin_Q : Module.Finite K Q := (AdjoinRoot.powerBasis hm_rad_ne).finite
  have hart_Q : IsArtinianRing Q := isArtinian_of_tower K (isArtinian_of_tower K inferInstance)
  have hred_Q : IsReduced Q := by
    have hsq_pow : ∀ {g f : K[X]} {n : ℕ}, g ≠ 0 → Squarefree g → g ∣ f ^ n → g ∣ f := by
      intro g; induction g using UniqueFactorizationMonoid.induction_on_prime with
      | h₁ => intro _ _ hg0; exact (hg0 rfl).elim
      | h₂ u hu => exact fun _ _ _ ↦ hu.dvd
      | h₃ g' r hg'_ne hr_prime ih =>
        intro f n _ hsq_gr hdvd_pow
        have hcop : IsCoprime r g' := hr_prime.irreducible.coprime_iff_not_dvd.mpr
          fun hrg' ↦ hr_prime.not_isUnit (hsq_gr r (mul_dvd_mul_left r hrg'))
        obtain ⟨c, rfl⟩ := hr_prime.dvd_of_dvd_pow (dvd_of_mul_right_dvd hdvd_pow)
        refine mul_dvd_mul_left r (ih (f := c) (n := n) hg'_ne
          (fun d hd ↦ hsq_gr d (dvd_mul_of_dvd_right hd r)) ?_)
        rcases Nat.eq_zero_or_pos n with rfl | hn_pos
        · exact (hr_prime.not_isUnit (isUnit_of_mul_isUnit_left
            (isUnit_of_dvd_one (by simpa using hdvd_pow)))).elim
        · have h1 : r * g' ∣ r * (r ^ (n - 1) * c ^ n) := by
            rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel hn_pos, ← mul_pow]; exact hdvd_pow
          exact hcop.symm.pow_right.dvd_of_dvd_mul_left (dvd_trans
            ((mul_dvd_mul_iff_left hr_prime.ne_zero).mp h1)
            (mul_dvd_mul_right (pow_dvd_pow r (Nat.sub_le n 1)) _))
    refine ⟨fun x ⟨n, hn⟩ ↦ ?_⟩
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      change Ideal.Quotient.mk (Ideal.span {m_rad}) f ^ n = 0 at hn
      rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hn
      change Ideal.Quotient.mk (Ideal.span {m_rad}) f = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      exact hsq_pow hm_rad_ne hsq hn
  have hss_Q : IsSemisimpleRing Q :=
    @IsArtinianRing.isSemisimpleRing_of_isReduced Q inferInstance hart_Q hred_Q
  let φ : R →ₐ[K] Q :=
    Ideal.Quotient.liftₐ (Ideal.span {m})
      (Ideal.Quotient.mkₐ K (Ideal.span {m_rad})) fun f hf ↦ by
      rw [Ideal.mem_span_singleton] at hf
      change Ideal.Quotient.mk (Ideal.span {m_rad}) f = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]; exact dvd_trans hdvd hf
  have hφ_surj : Function.Surjective φ := fun y ↦ by
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective y; exact ⟨Ideal.Quotient.mk _ f, rfl⟩
  have hker_eq : RingHom.ker φ = Ring.jacobson R := by
    apply le_antisymm
    · intro x hx
      induction x using Submodule.Quotient.induction_on with
      | H f =>
        rw [RingHom.mem_ker] at hx
        change Ideal.Quotient.mk (Ideal.span {m_rad}) f = 0 at hx
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
        let x₀ : R := Ideal.Quotient.mk (Ideal.span {m}) f
        have hx0 : x₀ ^ k_pow = 0 := by
          change (Ideal.Quotient.mk (Ideal.span {m}) f) ^ k_pow = 0
          rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
          exact dvd_trans hk_pow (pow_dvd_pow_of_dvd hx k_pow)
        rw [Ring.mem_jacobson_iff]; intro y
        refine isUnit_iff_exists_inv.mpr ⟨∑ j ∈ Finset.range k_pow, (-x₀ * y) ^ j, ?_⟩
        have hgeom := geom_sum_mul (-x₀ * y) k_pow
        have hpow0 : (-x₀ * y) ^ k_pow = 0 := by
          rw [mul_pow, neg_pow x₀ k_pow, hx0, mul_zero, zero_mul]
        rw [hpow0, zero_sub] at hgeom
        change (x₀ * y + 1) * ∑ j ∈ Finset.range k_pow, (-x₀ * y) ^ j = 1
        rw [← sub_eq_zero]; linear_combination -hgeom
    · intro x hx; rw [RingHom.mem_ker]
      have hφx_jac : φ x ∈ Ring.jacobson Q := by
        rw [Ring.mem_jacobson_iff]; intro y
        obtain ⟨z, rfl⟩ := hφ_surj y; rw [← map_mul, ← map_one φ, ← map_add]
        exact (Ring.mem_jacobson_iff.mp hx z).map φ
      rwa [IsArtinianRing.isSemisimpleRing_iff_jacobson.mp hss_Q, Submodule.mem_bot] at hφx_jac
  exact ⟨(Ideal.quotientEquivAlgOfEq K hker_eq.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hφ_surj)⟩

/-- Proposition 14.4: when $\mathrm{char}(K) = p$ is prime and divides
$|G|$, let $G' = G / G_{(p)}$ be the prime-to-$p$ quotient of $G$ with quotient map
$\pi : G \to G'$, and define $w(s') = |\{s \in S : \pi(s) = s'\}|$ on $G'$.
Then $|G'| < |G|$, $m_{G', w, K}$ is squarefree, divides $m_{G, S, K}$, shares the exact same
irreducible factors as $m_{G, S, K}$, and satisfies
$\mathcal{A}_K(\mathrm{Cay}(G, S)) / \mathrm{Jac}(\mathcal{A}_K(\mathrm{Cay}(G, S)))
\simeq_a[K] K[X] / (m_{G', w, K})$. -/
theorem char_dvd_quotient_jacobson_iso (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj]
    (hp : (ringChar K).Prime) (hdvd : ringChar K ∣ Fintype.card G) :
    let p := ringChar K
    let P := pPrimaryAddSubgroup p G
    let _ := Classical.decEq (G ⧸ P)
    let _ := Classical.decPred (· ∈ P)
    let π := QuotientAddGroup.mk' P
    let w : (G ⧸ P) → K := fun s' ↦ ((S.filter (fun s ↦ π s = s')).card : K)
    let W := weightedCayleyMatrix K w
    let A := (addCayley (S : Set G)).adjMatrix K
    Fintype.card (G ⧸ P) < Fintype.card G ∧ Squarefree (minpoly K W) ∧ minpoly K W ∣ minpoly K A ∧
      (∀ q : K[X], Irreducible q → q ∣ minpoly K A → q ∣ minpoly K W) ∧
      Nonempty ((spectralAlgebra K (addCayley (S : Set G)) ⧸
        Ring.jacobson (spectralAlgebra K (addCayley (S : Set G)))) ≃ₐ[K]
          K[X] ⧸ Ideal.span {minpoly K W}) := by
  intro p P _ _ π w W A; classical
  have : Fact p.Prime := ⟨hp⟩
  have hlt_card : Fintype.card (G ⧸ P) < Fintype.card G := by
    obtain ⟨g, hg_ord⟩ := exists_prime_addOrderOf_dvd_card p hdvd
    have hg_mem : g ∈ P := ⟨1, by simpa [hg_ord] using addOrderOf_nsmul_eq_zero g⟩
    have hg_ne : (⟨g, hg_mem⟩ : P) ≠ 0 := fun h0 ↦ by
      have hg0 : g = 0 := congrArg Subtype.val h0
      rw [hg0, addOrderOf_zero] at hg_ord; exact hp.ne_one hg_ord.symm
    have hP_gt1 : 1 < Fintype.card P := Fintype.one_lt_card_iff.mpr ⟨0, ⟨g, hg_mem⟩, hg_ne.symm⟩
    have hmul : Fintype.card P * Fintype.card (G ⧸ P) = Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
        ← AddSubgroup.index_eq_card, AddSubgroup.card_mul_index]
    calc Fintype.card (G ⧸ P) < Fintype.card P * Fintype.card (G ⧸ P) :=
          lt_mul_of_one_lt_left Fintype.card_pos hP_gt1
      _ = Fintype.card G := hmul
  obtain ⟨hsq_W, hmW_dvd_mA, hirr_dvd⟩ :=
    weightedCayleyMatrix_pPrimary_properties K hS hp w fun _ ↦ rfl
  obtain ⟨eRQ⟩ := quotient_jacobson_iso_of_radical
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral A))
    (minpoly.ne_zero (Algebra.IsIntegral.isIntegral W)) hsq_W hmW_dvd_mA hirr_dvd
  let eSpec := spectralAlgebraEquivQuotientMinpoly K (addCayley (S : Set G))
  have hjac_map : Ring.jacobson (K[X] ⧸ Ideal.span {minpoly K A}) =
      Ideal.map eSpec.toRingEquiv.toRingHom
        (Ring.jacobson (spectralAlgebra K (addCayley (S : Set G)))) := by
    ext y
    rw [Ideal.mem_map_iff_of_surjective eSpec.toRingEquiv.toRingHom eSpec.toRingEquiv.surjective]
    simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, Ring.mem_jacobson_iff]
    constructor
    · intro hy; refine ⟨eSpec.symm y, fun z ↦ ?_, eSpec.apply_symm_apply y⟩
      have hu := hy (eSpec z)
      rw [← eSpec.apply_symm_apply y, ← map_mul, ← map_one eSpec, ← map_add] at hu
      exact isUnit_of_map_unit eSpec _ hu
    · rintro ⟨x, hx, rfl⟩ z
      simpa [eSpec.apply_symm_apply] using (hx (eSpec.symm z)).map eSpec.toRingHom
  exact ⟨hlt_card, hsq_W, hmW_dvd_mA, hirr_dvd,
    ⟨(Ideal.quotientEquivAlg (Ring.jacobson _) (Ring.jacobson _) eSpec hjac_map).trans eRQ⟩⟩

private def zmod2DotChar {L : Type*} [Field L] {k : ℕ} (w : Fin k → ZMod 2) :
    AddChar (Fin k → ZMod 2) L where
  toFun g := ∏ i : Fin k, (-1 : L) ^ ((w i).val * (g i).val)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have h2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
    have hv1 : (1 : ZMod 2).val = 1 := rfl
    have hv2 : ((1 : ZMod 2) + 1).val = 0 := by decide
    rcases h2 (w i) with hw | hw <;> rcases h2 (a i) with ha | ha <;>
      rcases h2 (b i) with hb | hb <;> simp [hw, ha, hb, hv1, hv2]

private lemma zmod2DotChar_single {L : Type*} [Field L] {k : ℕ} (w : Fin k → ZMod 2)
    (i : Fin k) :
    zmod2DotChar (L := L) w (Pi.single i (1 : ZMod 2)) = (-1 : L) ^ (w i).val := by
  change (∏ j : Fin k, (-1 : L) ^ ((w j).val *
    ((Pi.single i (1 : ZMod 2) : Fin k → ZMod 2) j).val)) = _
  rw [Finset.prod_eq_single i]
  · simp [show (1 : ZMod 2).val = 1 from rfl]
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro hnot; exact (hnot (Finset.mem_univ _)).elim

private lemma zmod2_cube_charSum_eq {L : Type*} [Field L] {k : ℕ}
    (ψ : AddChar (Fin k → ZMod 2) L) :
    charSum (Finset.univ.image fun i : Fin k ↦ Pi.single i (1 : ZMod 2)) ψ =
        ∑ i : Fin k, ψ (Pi.single i (1 : ZMod 2)) ∧
      ∀ i : Fin k, ψ (Pi.single i (1 : ZMod 2)) ^ 2 = 1 := by
  refine ⟨?_, fun i ↦ ?_⟩
  · rw [charSum_def, Finset.sum_image]
    intro i _ j _ hij; by_contra hne
    have h0 := congrFun hij i; dsimp only at h0
    rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h0
    exact one_ne_zero h0
  · rw [sq, ← AddChar.map_add_eq_mul, ← Pi.single_add,
      show (1 : ZMod 2) + 1 = 0 by decide, Pi.single_zero, AddChar.map_zero_eq_one]

private lemma isSymmetricConnectionSet_zmod2_cube (k : ℕ) :
    IsSymmetricConnectionSet
      ((Finset.univ.image fun i : Fin k ↦ Pi.single i (1 : ZMod 2) : Finset _) :
        Set (Fin k → ZMod 2)) := by
  have h2 : ∀ x : ZMod 2, -x = x := by decide
  refine ⟨?_, ?_⟩
  · simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, not_exists]
    intro i hi; have h0 := congrFun hi i; simp at h0
  · ext x; have hneg : ∀ y : Fin k → ZMod 2, -y = y := fun y ↦ funext fun j ↦ h2 (y j)
    simp [Set.mem_neg, hneg]

private lemma minpoly_eval_algebraMap_root_dvd {K : Type*} [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) [DecidableRel (addCayley (S : Set G)).Adj]
    (c : K) (ψ : AddChar G (AlgebraicClosure K))
    (hval : charSum S ψ = algebraMap K (AlgebraicClosure K) c) :
    (X - C c) ∣ minpoly K ((addCayley (S : Set G)).adjMatrix K) := by
  have hroot : Polynomial.aeval (algebraMap K (AlgebraicClosure K) c)
      (minpoly K ((addCayley (S : Set G)).adjMatrix K)) = 0 := by
    rw [← hval]
    exact (root_minpoly_adjMatrix_mem_cayleyEigenvalues K hS _).mpr
      ((mem_cayleyEigenvalues_iff K G S _).mpr ⟨ψ, rfl⟩)
  rw [Polynomial.aeval_algebraMap_apply] at hroot
  exact Polynomial.dvd_iff_isRoot.mpr ((RingHom.injective (algebraMap K (AlgebraicClosure K)))
    (by simpa [Polynomial.IsRoot] using hroot))

private lemma zmod2_cube_root_dvd {K : Type*} [Field K] {k : ℕ} (w : Fin k → ZMod 2)
    (c : K) (hc : (∑ i : Fin k, (-1 : K) ^ (w i).val) = c)
    [DecidableRel (addCayley ((Finset.univ.image fun i : Fin k ↦
      Pi.single i (1 : ZMod 2) : Finset _) : Set (Fin k → ZMod 2))).Adj] :
    (X - C c) ∣ minpoly K ((addCayley ((Finset.univ.image fun i : Fin k ↦
      Pi.single i (1 : ZMod 2) : Finset _) : Set (Fin k → ZMod 2))).adjMatrix K) := by
  refine minpoly_eval_algebraMap_root_dvd (isSymmetricConnectionSet_zmod2_cube k) c
    (zmod2DotChar w) ?_
  rw [(zmod2_cube_charSum_eq _).1, ← hc, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [zmod2DotChar_single]; simp

private lemma minpoly_eq_of_charSum_roots {K G : Type*} [Field K] [AddCommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (hchar : ¬ (ringChar K ∣ Fintype.card G))
    {p : K[X]} (hp : p.Monic)
    (h1 : ∀ ψ : AddChar G (AlgebraicClosure K), Polynomial.aeval (charSum S ψ) p = 0)
    (h2 : p ∣ minpoly K ((addCayley (S : Set G)).adjMatrix K)) :
    minpoly K ((addCayley (S : Set G)).adjMatrix K) = p := by
  classical
  let A := (addCayley (S : Set G)).adjMatrix K
  have hconj : A.map (algebraMap K (AlgebraicClosure K)) =
      dftMatrix K G * Matrix.diagonal (fun ψ ↦ charSum S ψ) * dftMatrixInv K G := by
    have hAL : (addCayley (S : Set G)).adjMatrix (AlgebraicClosure K) =
        A.map (algebraMap K (AlgebraicClosure K)) := by ext u v; simp [A, adjMatrix_apply]
    rw [← hAL, ← Matrix.one_mul ((addCayley (S : Set G)).adjMatrix _),
      ← Matrix.mul_one ((addCayley (S : Set G)).adjMatrix _),
      ← dftMatrix_mul_dftMatrixInv K G hchar, Matrix.mul_assoc,
      ← Matrix.mul_assoc (dftMatrixInv K G), ← dft_diagonalize K hS hchar]
    simp only [Matrix.mul_assoc]
  have hdvd : minpoly K A ∣ p :=
    minpoly.dvd K A ((aeval_matrix_eq_zero_iff_of_dft_conj' hchar A _ hconj p).mpr h1)
  exact Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral A))
    hp (associated_of_dvd_dvd hdvd h2)

private lemma algClosure_zmod_natCast_zero (p : ℕ) [Fact p.Prime] :
    ((p : ℕ) : AlgebraicClosure (ZMod p)) = 0 := by
  rw [← map_natCast (algebraMap (ZMod p) (AlgebraicClosure (ZMod p))), ZMod.natCast_self,
    map_zero]

/-- Example 14.3: over $\mathbb{F}_3$, the $3$-cube $Q_3$ collapses its eigenvalues
$\{3, 1, -1, -3\}$ to $\{0, 1, -1\}$, giving minimal polynomial $X^3 - X$ and
$\mathcal{A}_{\mathbb{F}_3}(Q_3) \simeq_a[\mathbb{F}_3] \mathbb{F}_3^3$ of dimension
$3 < 4 = \dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(Q_3)$. -/
theorem example_Q3_over_F3 :
    let G := Fin 3 → ZMod 2
    let S : Finset G := Finset.univ.image fun i ↦ Pi.single i (1 : ZMod 2)
    minpoly (ZMod 3) ((addCayley (S : Set G)).adjMatrix (ZMod 3)) = X ^ 3 - X ∧
      Module.finrank (ZMod 3) (spectralAlgebra (ZMod 3) (addCayley (S : Set G))) = 3 ∧
      Nonempty (spectralAlgebra (ZMod 3) (addCayley (S : Set G)) ≃ₐ[ZMod 3] (Fin 3 → ZMod 3)) ∧
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = 4 ∧
      Module.finrank (ZMod 3) (spectralAlgebra (ZMod 3) (addCayley (S : Set G))) <
        Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) := by
  classical
  intro G S
  have hS : IsSymmetricConnectionSet (S : Set G) := isSymmetricConnectionSet_zmod2_cube 3
  have hcardG : Fintype.card G = 8 := by simp [G]
  have hchar3 : ¬ (ringChar (ZMod 3) ∣ Fintype.card G) := by
    rw [ZMod.ringChar_zmod_n, hcardG]; decide
  have hcharQ : ¬ (ringChar ℚ ∣ Fintype.card G) := by rw [ringChar.eq_zero, hcardG]; decide
  have hprod3 : (∏ r ∈ ({0, 1, 2} : Finset (ZMod 3)), (X - C r)) = X ^ 3 - X := by
    rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton,
      show (2 : ZMod 3) = -1 by decide, map_neg, map_one]
    simp only [map_zero, sub_zero, sub_neg_eq_add]; ring
  have hmin3 : minpoly (ZMod 3) ((addCayley (S : Set G)).adjMatrix (ZMod 3)) = X ^ 3 - X := by
    refine minpoly_eq_of_charSum_roots hS hchar3 (by monicity!) (fun ψ ↦ ?_) ?_
    · obtain ⟨hsum, hsq⟩ := zmod2_cube_charSum_eq ψ
      have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := by
        simpa using algClosure_zmod_natCast_zero 3
      rw [map_sub, map_pow, Polynomial.aeval_X, hsum, Fin.sum_univ_three]
      rcases sq_eq_one_iff.mp (hsq 0) with h0 | h0 <;>
        rcases sq_eq_one_iff.mp (hsq 1) with h1 | h1 <;>
        rcases sq_eq_one_iff.mp (hsq 2) with h2 | h2 <;>
        (rw [h0, h1, h2]; ring_nf)
      · rw [show (24 : AlgebraicClosure (ZMod 3)) = 8 * 3 by norm_num, h3, mul_zero]
      · rw [show (-24 : AlgebraicClosure (ZMod 3)) = -8 * 3 by norm_num, h3, mul_zero]
    · rw [← hprod3]
      refine Finset.prod_dvd_of_coprime
        (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C (fun _ _ h ↦ h) hab) fun r hr ↦ ?_
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact zmod2_cube_root_dvd ![0, 0, 0] (0 : ZMod 3) (by decide)
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact zmod2_cube_root_dvd ![1, 0, 0] (1 : ZMod 3) (by decide)
      rcases Finset.mem_singleton.mp hr with rfl
      exact zmod2_cube_root_dvd ![1, 1, 0] (2 : ZMod 3) (by decide)
  have hdim3 :
      Module.finrank (ZMod 3) (spectralAlgebra (ZMod 3) (addCayley (S : Set G))) = 3 := by
    rw [finrank_spectralAlgebra_eq_natDegree_minpoly, hmin3]; compute_degree!
  let φ : ((ZMod 3)[X] ⧸ Ideal.span {X ^ 3 - X}) →ₐ[ZMod 3] (Fin 3 → ZMod 3) :=
    Ideal.Quotient.liftₐ (Ideal.span {X ^ 3 - X})
      { toFun := fun f i ↦ Polynomial.eval ((i : ℕ) : ZMod 3) f,
        map_one' := by ext i; simp, map_mul' := fun f g ↦ by ext i; simp,
        map_zero' := by ext i; simp, map_add' := fun f g ↦ by ext i; simp,
        commutes' := fun c ↦ by ext i; simp }
      fun f hf ↦ by obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp hf; ext i; simp
  have hφ_bij : Function.Bijective φ := by
    refine ⟨(injective_iff_map_eq_zero φ).mpr fun x hx ↦ ?_, fun v ↦ ?_⟩
    · induction x using Submodule.Quotient.induction_on with
      | H f =>
        change Ideal.Quotient.mk (Ideal.span {X ^ 3 - X}) f = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton, ← hprod3]
        refine Finset.prod_dvd_of_coprime
          (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C (fun _ _ h ↦ h) hab)
          fun r _ ↦ ?_
        rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
        fin_cases r <;> [exact congrFun hx 0; exact congrFun hx 1; exact congrFun hx 2]
    · let f : (ZMod 3)[X] := ∑ j : Fin 3, C (v j) * (1 - (X - C ((j : ℕ) : ZMod 3)) ^ 2)
      refine ⟨Ideal.Quotient.mk _ f, funext fun i ↦ ?_⟩
      change Polynomial.evalRingHom ((i : ℕ) : ZMod 3) f = v i
      dsimp only [f]
      rw [map_sum, Finset.sum_eq_single i]
      · simp [Polynomial.coe_evalRingHom]
      · intro j _ hji
        have hsq1 : (((i : ℕ) : ZMod 3) - ((j : ℕ) : ZMod 3)) ^ 2 = 1 := by
          fin_cases i <;> fin_cases j <;> revert hji <;> decide
        simp [Polynomial.coe_evalRingHom, hsq1]
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  let eAlg := (spectralAlgebraEquivQuotientMinpoly (ZMod 3) (addCayley (S : Set G))).trans
    ((Ideal.quotientEquivAlgOfEq (ZMod 3) (by rw [hmin3])).trans (AlgEquiv.ofBijective φ hφ_bij))
  have hminQ : minpoly ℚ ((addCayley (S : Set G)).adjMatrix ℚ) =
      (X - 3) * (X - 1) * (X + 1) * (X + 3) := by
    refine minpoly_eq_of_charSum_roots hS hcharQ (by monicity!) (fun ψ ↦ ?_) ?_
    · obtain ⟨hsum, hsq⟩ := zmod2_cube_charSum_eq ψ
      rw [map_mul, map_mul, map_mul, map_sub, map_sub, map_add, map_add, map_ofNat, map_one,
        Polynomial.aeval_X]
      dsimp only [S]; rw [hsum, Fin.sum_univ_three]
      rcases sq_eq_one_iff.mp (hsq 0) with h0 | h0 <;>
        rcases sq_eq_one_iff.mp (hsq 1) with h1 | h1 <;>
        rcases sq_eq_one_iff.mp (hsq 2) with h2 | h2 <;> (rw [h0, h1, h2]; ring)
    · have hp_eq : (∏ r ∈ ({3, 1, -1, -3} : Finset ℚ), (X - C r)) =
          (X - 3) * (X - 1) * (X + 1) * (X + 3) := by
        rw [Finset.prod_insert (by norm_num), Finset.prod_insert (by norm_num),
          Finset.prod_insert (by norm_num), Finset.prod_singleton]
        simp only [map_neg, map_one, map_ofNat, sub_neg_eq_add]; ring
      rw [← hp_eq]
      refine Finset.prod_dvd_of_coprime
        (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C (fun _ _ h ↦ h) hab) fun r hr ↦ ?_
      have hz1 : (1 : ZMod 2).val = 1 := rfl
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact zmod2_cube_root_dvd ![0, 0, 0] (3 : ℚ) (by norm_num [Fin.sum_univ_three])
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact zmod2_cube_root_dvd ![1, 0, 0] (1 : ℚ) (by norm_num [Fin.sum_univ_three, hz1])
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact zmod2_cube_root_dvd ![1, 1, 0] (-1 : ℚ) (by norm_num [Fin.sum_univ_three, hz1])
      rcases Finset.mem_singleton.mp hr with rfl
      exact zmod2_cube_root_dvd ![1, 1, 1] (-3 : ℚ) (by norm_num [Fin.sum_univ_three, hz1])
  have hdimQ : Module.finrank ℚ (spectralAlgebra ℚ (addCayley (S : Set G))) = 4 := by
    rw [finrank_spectralAlgebra_eq_natDegree_minpoly, hminQ]; compute_degree!
  exact ⟨hmin3, hdim3, ⟨eAlg⟩, hdimQ, by omega⟩

end CharacteristicP

/-! ### Section 15: Coding-Theory Scope -/

section CodingScope

/-- Remark 15.1: in general, $m_{G, S, \mathbb{F}_q}$ does not
divide $X^{|G|} - 1$. Both $Q_2$ over $\mathbb{F}_3$ (with minimal polynomial
$X(X - 1)(X + 1)$ and $|G| = 4$) and $C_5$ over $\mathbb{F}_2$ (with minimal polynomial
$X(X^2 + X + 1)$ and $|G| = 5$) are counterexamples. -/
theorem remark_coding_scope_not_dvd_X_pow_card_sub_one :
    let G₂ := Fin 2 → ZMod 2
    let S₂ : Finset G₂ := Finset.univ.image fun i ↦ Pi.single i (1 : ZMod 2)
    let G₅ := ZMod 5
    let S₅ : Finset G₅ := {(1 : ZMod 5), (-1 : ZMod 5)}
    minpoly (ZMod 3) ((addCayley (S₂ : Set G₂)).adjMatrix (ZMod 3)) = X * (X - 1) * (X + 1) ∧
      ¬ (minpoly (ZMod 3) ((addCayley (S₂ : Set G₂)).adjMatrix (ZMod 3)) ∣
        X ^ Fintype.card G₂ - 1) ∧
      minpoly (ZMod 2) ((addCayley (S₅ : Set G₅)).adjMatrix (ZMod 2)) = X * (X ^ 2 + X + 1) ∧
      ¬ (minpoly (ZMod 2) ((addCayley (S₅ : Set G₅)).adjMatrix (ZMod 2)) ∣
        X ^ Fintype.card G₅ - 1) := by
  classical
  intro G₂ S₂ G₅ S₅
  have hS₂ : IsSymmetricConnectionSet (S₂ : Set G₂) := isSymmetricConnectionSet_zmod2_cube 2
  have hcard₂ : Fintype.card G₂ = 4 := by simp [G₂]
  have hchar₂ : ¬ (ringChar (ZMod 3) ∣ Fintype.card G₂) := by
    rw [ZMod.ringChar_zmod_n, hcard₂]; decide
  have hmin₂ : minpoly (ZMod 3) ((addCayley (S₂ : Set G₂)).adjMatrix (ZMod 3)) =
      X * (X - 1) * (X + 1) := by
    refine minpoly_eq_of_charSum_roots hS₂ hchar₂ (by monicity!) (fun ψ ↦ ?_) ?_
    · obtain ⟨hsum, hsq⟩ := zmod2_cube_charSum_eq ψ
      have h3 : (3 : AlgebraicClosure (ZMod 3)) = 0 := by
        simpa using algClosure_zmod_natCast_zero 3
      rw [map_mul, map_mul, map_sub, map_add, map_one, Polynomial.aeval_X, hsum, Fin.sum_univ_two]
      rcases sq_eq_one_iff.mp (hsq 0) with h0 | h0 <;>
        rcases sq_eq_one_iff.mp (hsq 1) with h1 | h1 <;>
        (rw [h0, h1]; ring_nf)
      · rw [show (6 : AlgebraicClosure (ZMod 3)) = 2 * 3 by norm_num, h3, mul_zero]
      · rw [show (-6 : AlgebraicClosure (ZMod 3)) = -2 * 3 by norm_num, h3, mul_zero]
    · have hp_eq : (∏ r ∈ ({0, 1, -1} : Finset (ZMod 3)), (X - C r)) =
          X * (X - 1) * (X + 1) := by
        rw [Finset.prod_insert (by decide), Finset.prod_insert (by decide), Finset.prod_singleton]
        simp [sub_neg_eq_add, mul_assoc]
      rw [← hp_eq]
      refine Finset.prod_dvd_of_coprime
        (fun a _ b _ hab ↦ Polynomial.pairwise_coprime_X_sub_C (fun _ _ h ↦ h) hab) fun r hr ↦ ?_
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact zmod2_cube_root_dvd ![1, 0] (0 : ZMod 3) (by decide)
      rcases Finset.mem_insert.mp hr with rfl | hr
      · exact zmod2_cube_root_dvd ![1, 1] (1 : ZMod 3) (by decide)
      rcases Finset.mem_singleton.mp hr with rfl
      exact zmod2_cube_root_dvd ![0, 0] (-1 : ZMod 3) (by decide)
  have hndvd₂ : ¬ (minpoly (ZMod 3) ((addCayley (S₂ : Set G₂)).adjMatrix (ZMod 3)) ∣
      X ^ Fintype.card G₂ - 1) := by
    intro hd; rw [hmin₂, hcard₂] at hd
    have hev := Polynomial.dvd_iff_isRoot.mp
      (by simpa using dvd_trans (dvd_mul_of_dvd_left (dvd_mul_right X (X - 1)) (X + 1)) hd :
        (X - C (0 : ZMod 3)) ∣ X ^ 4 - 1)
    simp [Polynomial.IsRoot] at hev
  have hS₅ : IsSymmetricConnectionSet (S₅ : Set G₅) :=
    ⟨by simp only [Finset.mem_coe, S₅, Finset.mem_insert, Finset.mem_singleton]; decide,
      by ext x; simp [S₅, or_comm]⟩
  have hcard₅ : Fintype.card G₅ = 5 := ZMod.card 5
  have hchar₅ : ¬ (ringChar (ZMod 2) ∣ Fintype.card G₅) := by
    rw [ZMod.ringChar_zmod_n, hcard₅]; decide
  have hcharSum₅ : ∀ ψ : AddChar G₅ (AlgebraicClosure (ZMod 2)),
      charSum S₅ ψ = ψ 1 + (ψ 1)⁻¹ := fun ψ ↦ by
    rw [charSum_def, Finset.sum_pair (by decide : (1 : ZMod 5) ≠ -1), AddChar.map_neg_eq_inv]
  have h2_zero : (2 : AlgebraicClosure (ZMod 2)) = 0 := by
    simpa using algClosure_zmod_natCast_zero 2
  have hquad_of : ∀ z : AlgebraicClosure (ZMod 2), z ^ 5 = 1 → z ≠ 1 →
      (z + z⁻¹) ^ 2 + (z + z⁻¹) + 1 = 0 := fun z hz5 hz1 ↦ by
    have hz_ne0 : z ≠ 0 := fun h0 ↦ one_ne_zero (by rw [← hz5, h0, zero_pow (by decide)])
    have hcyc : z ^ 4 + z ^ 3 + z ^ 2 + z + 1 = 0 :=
      (mul_eq_zero.mp (by
        calc (z - 1) * (z ^ 4 + z ^ 3 + z ^ 2 + z + 1) = z ^ 5 - 1 := by ring
        _ = 0 := sub_eq_zero.mpr hz5)).resolve_left (sub_ne_zero.mpr hz1)
    have hmul : z * (z + z⁻¹) = z ^ 2 + 1 := by rw [mul_add, mul_inv_cancel₀ hz_ne0, sq]
    apply mul_left_cancel₀ (pow_ne_zero 2 hz_ne0)
    calc z ^ 2 * ((z + z⁻¹) ^ 2 + (z + z⁻¹) + 1)
          = (z * (z + z⁻¹)) ^ 2 + z * (z * (z + z⁻¹)) + z ^ 2 := by ring
      _ = (z ^ 2 + 1) ^ 2 + z * (z ^ 2 + 1) + z ^ 2 := by rw [hmul]
      _ = (z ^ 4 + z ^ 3 + z ^ 2 + z + 1) + 2 * z ^ 2 := by ring
      _ = z ^ 2 * 0 := by rw [hcyc, h2_zero]; ring
  have hmin₅ : minpoly (ZMod 2) ((addCayley (S₅ : Set G₅)).adjMatrix (ZMod 2)) =
      X * (X ^ 2 + X + 1) := by
    refine minpoly_eq_of_charSum_roots hS₅ hchar₅ (by monicity!) (fun ψ ↦ ?_) ?_
    · rw [hcharSum₅, map_mul, map_add, map_add, map_pow, Polynomial.aeval_one, Polynomial.aeval_X]
      by_cases hz1 : ψ 1 = 1
      · rw [hz1, inv_one]
        simp [show (1 : AlgebraicClosure (ZMod 2)) + 1 = 0 by linear_combination h2_zero]
      · rw [hquad_of (ψ 1) (by simpa [hcard₅] using addChar_apply_pow_card_eq_one ψ 1) hz1,
          mul_zero]
    · have hX : X ∣ minpoly (ZMod 2) ((addCayley (S₅ : Set G₅)).adjMatrix (ZMod 2)) := by
        simpa using minpoly_eval_algebraMap_root_dvd hS₅ (0 : ZMod 2) (0 : AddChar G₅ _) (by
          rw [charSum_zero_eq_card, show S₅.card = 2 by decide]; simpa using h2_zero)
      have hquad_irr : Irreducible (X ^ 2 + X + 1 : (ZMod 2)[X]) :=
        Polynomial.irreducible_of_degree_le_three_of_not_isRoot
          (by rw [show (X ^ 2 + X + 1 : (ZMod 2)[X]).natDegree = 2 by compute_degree!]; decide)
          fun x hx ↦ by
            simp only [Polynomial.IsRoot, eval_add, eval_pow, eval_X, eval_one] at hx
            fin_cases x <;> revert hx <;> decide
      let Φ₅ : (AlgebraicClosure (ZMod 2))[X] := X ^ 4 + X ^ 3 + X ^ 2 + X + 1
      have hΦ₅_deg : Φ₅.degree ≠ 0 := by
        have h : Φ₅.natDegree = 4 := by dsimp [Φ₅]; compute_degree!
        rw [degree_eq_natDegree (fun h0 ↦ by simp [h0] at h), h]; decide
      obtain ⟨ζ, hζ_root⟩ := IsAlgClosed.exists_root Φ₅ hΦ₅_deg
      have hζ_cyc : ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1 = 0 := by
        simpa [Φ₅, Polynomial.IsRoot] using hζ_root
      have hζ_pow : ζ ^ 5 = 1 := sub_eq_zero.mp (by
        calc ζ ^ 5 - 1 = (ζ - 1) * (ζ ^ 4 + ζ ^ 3 + ζ ^ 2 + ζ + 1) := by ring
        _ = 0 := by rw [hζ_cyc, mul_zero])
      have hζ_ne1 : ζ ≠ 1 := fun h1 ↦ by
        rw [h1] at hζ_cyc
        have h5 : (5 : AlgebraicClosure (ZMod 2)) = 0 := by linear_combination hζ_cyc
        exact one_ne_zero (calc (1 : AlgebraicClosure (ZMod 2)) = 5 - 2 * 2 := by ring
          _ = 0 := by rw [h5, h2_zero]; ring)
      let ψ₁ : AddChar G₅ (AlgebraicClosure (ZMod 2)) :=
        { toFun := fun j ↦ ζ ^ j.val, map_zero_eq_one' := by simp,
          map_add_eq_mul' := fun a b ↦ by
            rw [ZMod.val_add, ← pow_add]
            exact pow_eq_pow_of_modEq (Nat.mod_modEq _ 5) hζ_pow }
      have hψ₁ : ψ₁ 1 = ζ := by
        rw [show ψ₁ 1 = ζ ^ (1 : ZMod 5).val from rfl,
          show (1 : ZMod 5).val = 1 from rfl, pow_one]
      have hquad_ev : Polynomial.aeval (charSum S₅ ψ₁) (X ^ 2 + X + 1 : (ZMod 2)[X]) = 0 := by
        rw [hcharSum₅, map_add, map_add, map_pow, Polynomial.aeval_one, Polynomial.aeval_X]
        exact hquad_of (ψ₁ 1) (hψ₁ ▸ hζ_pow) (hψ₁ ▸ hζ_ne1)
      have hquad_dvd : X ^ 2 + X + 1 ∣
          minpoly (ZMod 2) ((addCayley (S₅ : Set G₅)).adjMatrix (ZMod 2)) := by
        rw [minpoly.eq_of_irreducible_of_monic hquad_irr hquad_ev (by monicity!)]
        exact minpoly.dvd (ZMod 2) _ ((root_minpoly_adjMatrix_mem_cayleyEigenvalues
          (ZMod 2) hS₅ _).mpr ((mem_cayleyEigenvalues_iff (ZMod 2) G₅ S₅ _).mpr ⟨ψ₁, rfl⟩))
      have hcop : IsCoprime (X : (ZMod 2)[X]) (X ^ 2 + X + 1) := by
        refine ⟨X + 1, 1, ?_⟩
        have h2p : (1 + 1 : (ZMod 2)[X]) = 0 := by
          rw [← map_one C, ← map_add, show (1 : ZMod 2) + 1 = 0 by decide, map_zero]
        calc (X + 1) * X + 1 * (X ^ 2 + X + 1) = (1 + 1) * X ^ 2 + (1 + 1) * X + 1 := by ring
          _ = 1 := by rw [h2p]; ring
      exact hcop.mul_dvd hX hquad_dvd
  have hndvd₅ : ¬ (minpoly (ZMod 2) ((addCayley (S₅ : Set G₅)).adjMatrix (ZMod 2)) ∣
      X ^ Fintype.card G₅ - 1) := by
    intro hd; rw [hmin₅, hcard₅] at hd
    have hev := Polynomial.dvd_iff_isRoot.mp
      (by simpa using dvd_trans (dvd_mul_right X (X ^ 2 + X + 1)) hd :
        (X - C (0 : ZMod 2)) ∣ X ^ 5 - 1)
    simp [Polynomial.IsRoot] at hev
  exact ⟨hmin₂, hndvd₂, hmin₅, hndvd₅⟩

end CodingScope

/-! ### Section 17: Galois Group of Wedderburn Summands over $\mathbb{Q}$ -/

section GaloisGroups

/-- Canonical isomorphism $\mathrm{Gal}(\mathbb{Q}(\zeta_N) / \mathbb{Q}) \simeq^*
(\mathbb{Z}/N\mathbb{Z})^\times$. -/
noncomputable def cyclotomicAutEquiv (N : ℕ) [NeZero N] :
    (CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) ≃* (ZMod N)ˣ :=
  @IsCyclotomicExtension.autEquivPow N inferInstance ℚ _ (CyclotomicField N ℚ) _ _ _
    (@CyclotomicField.isCyclotomicExtension N inferInstance ℚ _ _)
    (Polynomial.cyclotomic.irreducible_rat (NeZero.pos N))

private lemma cyclotomic_rat_galois_comm {N : ℕ} [NeZero N]
    (σ τ : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) :
    σ * τ = τ * σ := by
  apply (cyclotomicAutEquiv N).injective; rw [map_mul, map_mul, mul_comm]

lemma cyclotomic_rat_intermediate_stable {N : ℕ} [NeZero N]
    (E : IntermediateField ℚ (CyclotomicField N ℚ))
    (σ : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) {y : CyclotomicField N ℚ} (hy : y ∈ E) :
    σ y ∈ E := by
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    @CyclotomicField.isCyclotomicExtension N inferInstance ℚ _ _
  have : IsGalois ℚ (CyclotomicField N ℚ) := IsCyclotomicExtension.isGalois {N} ℚ _
  rw [← IsGalois.fixedField_fixingSubgroup E, IntermediateField.mem_fixedField_iff] at hy ⊢
  intro τ hτ
  have hcomm := AlgEquiv.congr_fun (cyclotomic_rat_galois_comm τ σ) y
  change τ (σ y) = σ (τ y) at hcomm
  rw [hcomm, hy τ hτ]

/-- Restriction of a cyclotomic Galois automorphism to $E \subseteq \mathbb{Q}(\zeta_N)$. -/
noncomputable def restrictCyclotomicAut {N : ℕ} [NeZero N]
    (E : IntermediateField ℚ (CyclotomicField N ℚ)) :
    (CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ) →* (E ≃ₐ[ℚ] E) where
  toFun σ :=
    { toFun := fun y ↦ ⟨σ y.1, cyclotomic_rat_intermediate_stable E σ y.2⟩,
      invFun := fun y ↦ ⟨σ.symm y.1, cyclotomic_rat_intermediate_stable E σ.symm y.2⟩,
      left_inv := fun y ↦ Subtype.ext (σ.symm_apply_apply y.1),
      right_inv := fun y ↦ Subtype.ext (σ.apply_symm_apply y.1),
      map_mul' := fun x y ↦ Subtype.ext (map_mul σ x.1 y.1),
      map_add' := fun x y ↦ Subtype.ext (map_add σ x.1 y.1),
      commutes' := fun q ↦ Subtype.ext (σ.commutes q) }
  map_one' := by ext y; rfl
  map_mul' _ _ := by ext y; rfl

private lemma restrictCyclotomicAut_surjective {N : ℕ} [NeZero N]
    (E : IntermediateField ℚ (CyclotomicField N ℚ)) :
    Function.Surjective (restrictCyclotomicAut E) := by
  have : IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) :=
    @CyclotomicField.isCyclotomicExtension N inferInstance ℚ _ _
  have : IsGalois ℚ (CyclotomicField N ℚ) := IsCyclotomicExtension.isGalois {N} ℚ _
  have : Normal ℚ (CyclotomicField N ℚ) := IsGalois.to_normal
  exact fun τ ↦ ⟨τ.liftNormal (CyclotomicField N ℚ),
    by ext y; exact AlgEquiv.liftNormal_commutes τ (CyclotomicField N ℚ) y⟩

/-- Canonical $\mathbb{Q}$-algebra embedding of the Wedderburn summand $L_{\mathcal{O}}$ into
the cyclotomic field $\mathbb{Q}(\zeta_{|G|})$. -/
noncomputable def orbitQuotientCyclotomicEmb {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G)) (𝒪 : orbitPartition ℚ G S) :
    (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) →ₐ[ℚ] CyclotomicField (Fintype.card G) ℚ :=
  (IsScalarTower.toAlgHom ℚ (NumberField.maximalRealSubfield _) _).comp
    (orbitQuotientAlgHomMaximalRealSubfield hS 𝒪)

/-- Proposition 17.1 and Corollary 17.3: for $K = \mathbb{Q}$ and
$\mathcal{O} \in \mathcal{O}_{\mathbb{Q}}(G, S)$,
$L_{\mathcal{O}} = \mathbb{Q}[X] / (\Psi_{\mathcal{O}, \mathbb{Q}})$ is a Galois extension of
$\mathbb{Q}$ whose Galois group is abelian. -/
theorem isGalois_orbitQuotient_rat {G : Type*} [AddCommGroup G] [Fintype G] {S : Finset G}
    (hS : IsSymmetricConnectionSet (S : Set G)) (𝒪 : orbitPartition ℚ G S) :
    IsGalois ℚ (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ∧
      ∀ σ τ : (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ]
          (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}),
        σ * τ = τ * σ := by
  let N := Fintype.card G
  let K := CyclotomicField N ℚ
  have : IsCyclotomicExtension {N} ℚ K :=
    @CyclotomicField.isCyclotomicExtension N inferInstance ℚ _ _
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N} ℚ K
  let emb := orbitQuotientCyclotomicEmb hS 𝒪
  let E : IntermediateField ℚ K := emb.fieldRange
  have hnorm_E : Normal ℚ E := IntermediateField.normal_iff_forall_map_le'.mpr fun σ z hz ↦ by
    obtain ⟨y, hy, rfl⟩ := (IntermediateField.mem_map E).mp hz
    exact cyclotomic_rat_intermediate_stable E σ hy
  have hgal_E : IsGalois ℚ E := {}
  let eLE := emb.equivFieldRange
  refine ⟨IsGalois.of_algEquiv eLE.symm, fun f g ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := restrictCyclotomicAut_surjective E (eLE.symm.trans (f.trans eLE))
  obtain ⟨τ, hτ⟩ := restrictCyclotomicAut_surjective E (eLE.symm.trans (g.trans eLE))
  have hfgE : eLE.symm.trans (f.trans eLE) * eLE.symm.trans (g.trans eLE) =
      eLE.symm.trans (g.trans eLE) * eLE.symm.trans (f.trans eLE) := by
    rw [← hσ, ← hτ, ← map_mul, ← map_mul, cyclotomic_rat_galois_comm σ τ]
  ext x; apply eLE.injective; simpa using AlgEquiv.congr_fun hfgE (eLE x)

/-- Canonical surjective homomorphism $(\mathbb{Z}/|G|\mathbb{Z})^\times \to^*
\mathrm{Gal}(L_{\mathcal{O}} / \mathbb{Q})$ induced by the cyclotomic Galois action. -/
noncomputable def galoisCyclotomicToOrbitQuotient {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G)) (𝒪 : orbitPartition ℚ G S) :
    (ZMod (Fintype.card G))ˣ →*
      ((ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ]
        (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1})) :=
  let eLE := (orbitQuotientCyclotomicEmb hS 𝒪).equivFieldRange
  let conjAut : ((orbitQuotientCyclotomicEmb hS 𝒪).fieldRange ≃ₐ[ℚ]
      (orbitQuotientCyclotomicEmb hS 𝒪).fieldRange) →* _ :=
    { toFun := fun τ ↦ eLE.trans (τ.trans eLE.symm),
      map_one' := by ext x; simp
      map_mul' := fun τ₁ τ₂ ↦ by ext x; simp }
  conjAut.comp ((restrictCyclotomicAut _).comp
    (cyclotomicAutEquiv (Fintype.card G)).symm.toMonoidHom)

/-- `galoisCyclotomicToOrbitQuotient` is surjective. -/
theorem galoisCyclotomicToOrbitQuotient_surjective {G : Type*} [AddCommGroup G] [Fintype G]
    {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G)) (𝒪 : orbitPartition ℚ G S) :
    Function.Surjective (galoisCyclotomicToOrbitQuotient hS 𝒪) := by
  let eLE := (orbitQuotientCyclotomicEmb hS 𝒪).equivFieldRange
  intro f
  obtain ⟨σ, hσ⟩ := restrictCyclotomicAut_surjective _ (eLE.symm.trans (f.trans eLE))
  refine ⟨cyclotomicAutEquiv (Fintype.card G) σ, ?_⟩
  simp only [galoisCyclotomicToOrbitQuotient, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
    MonoidHom.coe_mk, OneHom.coe_mk, (cyclotomicAutEquiv (Fintype.card G)).symm_apply_apply, hσ]
  ext x; simp [eLE]

/-- Proposition 17.1: $\langle -1 \rangle \le
(\mathbb{Z}/|G|\mathbb{Z})^\times$ lies in the kernel of the Galois action on
$L_{\mathcal{O}}$, yielding $(\mathbb{Z}/|G|\mathbb{Z})^\times / \mathrm{Stab} \simeq^*
\mathrm{Gal}(L_{\mathcal{O}} / \mathbb{Q})$. -/
theorem zpowers_neg_one_le_ker_galoisCyclotomicToOrbitQuotient {G : Type*} [AddCommGroup G]
    [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    (𝒪 : orbitPartition ℚ G S) :
    Subgroup.zpowers (-1 : (ZMod (Fintype.card G))ˣ) ≤
      MonoidHom.ker (galoisCyclotomicToOrbitQuotient hS 𝒪) := by
  rw [Subgroup.zpowers_le, MonoidHom.mem_ker]
  let N := Fintype.card G
  let emb := orbitQuotientCyclotomicEmb hS 𝒪
  let σ : CyclotomicField N ℚ ≃ₐ[ℚ] CyclotomicField N ℚ := (cyclotomicAutEquiv N).symm (-1)
  obtain ⟨χ, hX_emb⟩ := orbitQuotientAlgHomMaximalRealSubfield_mk_X_eq_charSum hS 𝒪
  have hX_emb' : emb (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) X) = charSum S χ :=
    hX_emb
  have hσ_charSum : σ (charSum S χ) = charSum S χ := by
    have hact := galois_action_charSum S σ χ
    change σ (charSum S χ) = charSum S (χ ^ (cyclotomicAutEquiv N σ : ZMod N).val) at hact
    rw [(cyclotomicAutEquiv N).apply_symm_apply (-1)] at hact
    have hpow_neg : χ ^ ((-1 : (ZMod N)ˣ) : ZMod N).val = -χ := by
      ext s; rw [pow_apply, AddChar.neg_apply']
      obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ N).mp
        (show ((((-1 : (ZMod N)ˣ) : ZMod N).val + 1 : ℕ) : ZMod N) = 0 by push_cast; simp)
      exact (inv_eq_of_mul_eq_one_left (by
        rw [← pow_succ, hm, pow_mul, addChar_apply_pow_card_eq_one χ s, one_pow])).symm
    rw [hact, hpow_neg, charSum_neg_eq_charSum S hS χ]
  have hσ_emb : ∀ x, σ (emb x) = emb x := fun x ↦ by
    induction x using Submodule.Quotient.induction_on with
    | H f =>
      change σ (emb (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) f)) =
        emb (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) f)
      induction f using Polynomial.induction_on' with
      | add p q ihp ihq => rw [map_add, map_add, map_add, ihp, ihq]
      | monomial k c =>
        rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, map_mul, map_pow, hX_emb',
          map_mul, map_pow, hσ_charSum,
          show emb (Ideal.Quotient.mk (Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) (C c)) =
            algebraMap ℚ (CyclotomicField N ℚ) c from AlgHom.commutes emb c, σ.commutes c]
  ext x; apply emb.injective
  have h1 : emb (galoisCyclotomicToOrbitQuotient hS 𝒪 (-1) x) = σ (emb x) := by
    let eLE := (orbitQuotientCyclotomicEmb hS 𝒪).equivFieldRange
    have hemb_symm : ∀ z : (orbitQuotientCyclotomicEmb hS 𝒪).fieldRange,
        emb (eLE.symm z) = (z : CyclotomicField N ℚ) :=
      fun z ↦ congrArg Subtype.val (eLE.apply_symm_apply z)
    have hact_x : (restrictCyclotomicAut (orbitQuotientCyclotomicEmb hS 𝒪).fieldRange σ) (eLE x) =
        ⟨σ (emb x), cyclotomic_rat_intermediate_stable _ σ (eLE x).2⟩ := rfl
    rw [galoisCyclotomicToOrbitQuotient]
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MonoidHom.coe_mk, OneHom.coe_mk,
      AlgEquiv.trans_apply, σ, N]
    rw [hact_x, hemb_symm]
  exact h1.trans (hσ_emb x)

/-- Proposition 17.1: isomorphism between
$\mathrm{Gal}(L_{\mathcal{O}} / \mathbb{Q})$ and the quotient of
$(\mathbb{Z}/|G|\mathbb{Z})^\times$ by the stabilizer of the orbit eigenvalue. -/
noncomputable def galoisGroup_orbitQuotient_equiv_quotient {G : Type*} [AddCommGroup G]
    [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    (𝒪 : orbitPartition ℚ G S) :
    ((ZMod (Fintype.card G))ˣ ⧸ MonoidHom.ker (galoisCyclotomicToOrbitQuotient hS 𝒪)) ≃*
      ((ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ]
        (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1})) :=
  QuotientGroup.quotientKerEquivOfSurjective (galoisCyclotomicToOrbitQuotient hS 𝒪)
    (galoisCyclotomicToOrbitQuotient_surjective hS 𝒪)

/-- Example 17.2 ($d = 12$): $(\mathbb{Z}/12\mathbb{Z})^\times / \langle -1 \rangle$ has
cardinality $2$ and is isomorphic to $\mathbb{Z}/2\mathbb{Z}$, matching
$[\mathbb{Q}(\zeta_{12})^+ : \mathbb{Q}] = 2$. -/
theorem example_galoisGroup_d12 :
    Nat.card ((ZMod 12)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 12)ˣ)) = 2 ∧
      Nonempty (((ZMod 12)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 12)ˣ)) ≃*
        Multiplicative (ZMod 2)) ∧
      Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField 12 ℚ)) = 2 := by
  let φ : (ZMod 12)ˣ →* Multiplicative (ZMod 2) :=
    { toFun := fun u ↦ Multiplicative.ofAdd (if u = 1 ∨ u = -1 then 0 else 1)
      map_one' := by simp
      map_mul' := fun u v ↦ by fin_cases u <;> fin_cases v <;> decide }
  have hzp : ∀ u : (ZMod 12)ˣ,
      u ∈ Subgroup.zpowers (-1 : (ZMod 12)ˣ) ↔ u = 1 ∨ u = -1 := by
    intro u; rw [Subgroup.mem_zpowers_iff]
    refine ⟨fun ⟨k, hk⟩ ↦ ?_, ?_⟩
    · subst hk
      rcases Int.even_or_odd k with hk | hk
      · exact Or.inl hk.neg_one_zpow
      · exact Or.inr hk.neg_one_zpow
    · rintro (rfl | rfl); exacts [⟨0, by simp⟩, ⟨1, by simp⟩]
  have hker : MonoidHom.ker φ = Subgroup.zpowers (-1 : (ZMod 12)ˣ) := by
    ext u; rw [MonoidHom.mem_ker, hzp u]; dsimp [φ]
    split_ifs with h
    · exact iff_of_true (by simp) h
    · exact iff_of_false (fun heq ↦ one_ne_zero (Multiplicative.ofAdd.injective heq)) h
  have hsurj : Function.Surjective φ := fun x ↦ by
    rcases (by fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl] :
        x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 1) with rfl | rfl
    · exact ⟨1, by simp [φ]⟩
    · exact ⟨⟨5, 5, by decide, by decide⟩, by decide⟩
  let e : ((ZMod 12)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 12)ˣ)) ≃* Multiplicative (ZMod 2) :=
    (QuotientGroup.quotientMulEquivOfEq hker.symm).trans
      (QuotientGroup.quotientKerEquivOfSurjective φ hsurj)
  have hcard : Nat.card ((ZMod 12)ˣ ⧸ Subgroup.zpowers (-1 : (ZMod 12)ˣ)) = 2 := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_multiplicative,
      ZMod.card]
  have hfin : Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField 12 ℚ)) = 2 :=
    (finrank_maximalRealSubfield_cyclotomicField (ZMod 12) (by decide)).trans
      (by rw [ZMod.card]; decide)
  exact ⟨hcard, ⟨e⟩, hfin⟩

/-- Corollary 17.3: for any symmetric connection set $S$ on a finite abelian group $G$ and any
rational Galois orbit $\mathcal{O} \in \mathcal{O}_{\mathbb{Q}}(G, S)$, the Wedderburn summand
$L_{\mathcal{O}} = \mathbb{Q}[X] / (\Psi_{\mathcal{O}, \mathbb{Q}})$ is an abelian Galois
extension of $\mathbb{Q}$ admitting a $\mathbb{Q}$-algebra embedding into
$\mathbb{Q}(\zeta_{|G|})^+$. -/
theorem summand_abelian_galois_and_cyclotomic_containment {G : Type*} [AddCommGroup G]
    [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    (𝒪 : orbitPartition ℚ G S) :
    IsGalois ℚ (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ∧
      (∀ σ τ : (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) ≃ₐ[ℚ]
          (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}), σ * τ = τ * σ) ∧
      ∃ f : (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ G S 𝒪.1}) →ₐ[ℚ]
        NumberField.maximalRealSubfield (CyclotomicField (Fintype.card G) ℚ),
        Function.Injective f := by
  obtain ⟨hgal, hcomm⟩ := isGalois_orbitQuotient_rat hS 𝒪
  exact ⟨hgal, hcomm, orbitQuotientAlgHomMaximalRealSubfield hS 𝒪,
    orbitQuotientAlgHomMaximalRealSubfield_injective hS 𝒪⟩

end GaloisGroups

end Papers.arxiv_2609_09222
