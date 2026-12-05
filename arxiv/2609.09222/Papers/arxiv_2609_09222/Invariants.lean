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

public import Papers.arxiv_2609_09222.AlgebraHelpers
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Data.Nat.Totient
import Mathlib.FieldTheory.Finiteness
import Mathlib.FieldTheory.Normal.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Graph Isomorphism Invariants and Two-Element Cyclic Cayley Graphs

This module formalizes Section 18 of `arXiv:2609.09222` (`\label{sec:invariant}`), establishing
spectral-algebra invariants under graph isomorphism, the rigidity of two-element cyclic Cayley
graphs, and a sharp counterexample and repair for Remark 18.3:

1. **Graph isomorphism invariants (Proposition 18.2)**: a graph isomorphism
   $\varphi : \mathrm{Cay}(G, S) \simeq_g \mathrm{Cay}(G', S')$ conjugates adjacency matrices by
   the permutation matrix $P_\varphi$, induces a $K$-algebra isomorphism
   $\mathcal{A}_K(\mathrm{Cay}(G, S)) \simeq_a[K] \mathcal{A}_K(\mathrm{Cay}(G', S'))$, and
   preserves minimal polynomials, Wedderburn orbit-factor degrees, and orbit-factor isomorphism
   types when $\mathrm{char}(K) \nmid |G|$.
2. **Cyclic two-element graphs (Proposition 18.4)**: for $N \ge 3$ and $2s \ne 0$ in
   $\mathbb{Z}/N\mathbb{Z}$, $\dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(
   \mathbb{Z}/N\mathbb{Z}, \{s, -s\})) = \lfloor (N / \gcd(s, N)) / 2 \rfloor + 1$, and
   $\mathbb{Q}$-isomorphism of spectral algebras determines $\gcd(s, N)$ and the graph
   isomorphism class.
3. **Remark 18.3 counterexample and sharp repair**: disproves the source claim that $K_{3,3}$ and
   $C_6$ share spectrum $\{-2, -1, -1, 1, 1, 2\}$ and spectral algebra $\mathbb{Q}^4$ (showing
   $K_{3,3}$ has minimal polynomial $X^3 - 9X$ and spectral algebra $\mathbb{Q}^3$), and
   exhibits the non-isomorphic pair $\mathrm{Cay}(\mathbb{Z}/6\mathbb{Z}, \{1, -1\})$ and
   $\mathrm{Cay}(\mathbb{Z}/6\mathbb{Z}, \{2, -2, 3\})$ sharing spectral algebra $\mathbb{Q}^4$.

## Main declarations

- `Papers.«arxiv-2609.09222».permMatrixOfEquiv`,
  `Papers.«arxiv-2609.09222».permMatrixOfEquiv_apply`,
  `Papers.«arxiv-2609.09222».permMatrixOfEquiv_mul_symm`,
  `Papers.«arxiv-2609.09222».permMatrixOfEquiv_symm_mul`,
  `Papers.«arxiv-2609.09222».permMatrixOfEquiv_conj_adjMatrix`,
  `Papers.«arxiv-2609.09222».matrixConjAlgEquivOfEquiv`,
  `Papers.«arxiv-2609.09222».spectralAlgebraAlgEquivOfGraphIso`,
  `Papers.«arxiv-2609.09222».minpoly_adjMatrix_eq_of_graphIso`,
  `Papers.«arxiv-2609.09222».orbitMinpoly_natDegree_multiset_eq_of_graphIso`,
  `Papers.«arxiv-2609.09222».exists_orbitPartition_equiv_algEquiv_of_graphIso`.
- `Papers.«arxiv-2609.09222».cyclic_twoElement_finrank_eq`,
  `Papers.«arxiv-2609.09222».cyclic_twoElement_gcd_eq_and_iso_of_algEquiv`.
- `Papers.«arxiv-2609.09222».K33_iso_cayley_ZMod6`,
  `Papers.«arxiv-2609.09222».erratum_remark_18_3_K33_false`,
  `Papers.«arxiv-2609.09222».remark_18_3_non_isomorphic_same_type`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Section 18).

## Formalization notes

- **Remark 18.3** (`Spec_Clay.tex:1493–1499`): `erratum_remark_18_3_K33_false` refutes the claim
  that $K_{3,3}$ and $C_6$ have the same spectrum and spectral algebra $\mathbb{Q}^4$ ($K_{3,3}$
  has minimal polynomial $X^3 - 9X$ and spectral algebra $\mathbb{Q}^3$);
  `remark_18_3_non_isomorphic_same_type` supplies a sharp non-isomorphic pair on
  $\mathbb{Z}/6\mathbb{Z}$ with spectral algebra $\mathbb{Q}^4$.
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

section GraphIsoInvariants

/-- Rectangular permutation matrix $P_e \in M_{W \times V}(K)$ associated to a bijection
$e : V \simeq W$, defined by $(P_e)_{w, v} = 1$ if $e(v) = w$ and $0$ otherwise. -/
@[expose] def permMatrixOfEquiv (K : Type*) [Semiring K] {V W : Type*} [DecidableEq W]
    (e : V ≃ W) : Matrix W V K :=
  Matrix.of fun w v ↦ if e v = w then 1 else 0

/-- Entry formula for `permMatrixOfEquiv`. -/
@[simp]
theorem permMatrixOfEquiv_apply (K : Type*) [Semiring K] {V W : Type*} [DecidableEq W]
    (e : V ≃ W) (w : W) (v : V) :
    permMatrixOfEquiv K e w v = if e v = w then 1 else 0 :=
  rfl

/-- Right-inverse identity $P_e P_{e^{-1}} = I_W$. -/
theorem permMatrixOfEquiv_mul_symm (K : Type*) [Semiring K] {V W : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq W] (e : V ≃ W) :
    permMatrixOfEquiv K e * permMatrixOfEquiv K e.symm = 1 := by
  ext w₁ w₂
  simp only [Matrix.mul_apply, permMatrixOfEquiv_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single (e.symm w₁)]
  · simp only [Equiv.apply_symm_apply, ↓reduceIte, one_mul]
    by_cases h : w₁ = w₂
    · subst h; simp
    · have hne : ¬ (e.symm w₂ = e.symm w₁) := fun heq ↦ h (e.symm.injective heq).symm
      simp [h, hne]
  · intro v _ hv
    have hne : e v ≠ w₁ := fun heq ↦ hv (e.symm_apply_eq.mpr heq.symm).symm
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Left-inverse identity $P_{e^{-1}} P_e = I_V$. -/
theorem permMatrixOfEquiv_symm_mul (K : Type*) [Semiring K] {V W : Type*} [DecidableEq V]
    [Fintype W] [DecidableEq W] (e : V ≃ W) :
    permMatrixOfEquiv K e.symm * permMatrixOfEquiv K e = 1 := by
  simpa using permMatrixOfEquiv_mul_symm K e.symm

/-- Conjugation of adjacency matrices by a graph isomorphism's permutation matrix. -/
theorem permMatrixOfEquiv_conj_adjMatrix (K : Type*) [Semiring K] {V W : Type*} [Fintype V]
    [DecidableEq V] [DecidableEq W] {Γ : SimpleGraph V} {Γ' : SimpleGraph W}
    [DecidableRel Γ.Adj] [DecidableRel Γ'.Adj] (φ : SimpleGraph.Iso Γ Γ') :
    permMatrixOfEquiv K φ.toEquiv * Γ.adjMatrix K * permMatrixOfEquiv K φ.toEquiv.symm =
      Γ'.adjMatrix K := by
  ext w₁ w₂
  simp only [Matrix.mul_apply, permMatrixOfEquiv_apply, adjMatrix_apply]
  rw [Finset.sum_eq_single (φ.symm w₂)]
  · rw [Finset.sum_eq_single (φ.symm w₁)]
    · have h1 : φ.toEquiv (φ.symm w₁) = w₁ := φ.apply_symm_apply w₁
      have h2 : φ.toEquiv.symm w₂ = φ.symm w₂ := rfl
      simp only [h1, h2, ↓reduceIte, one_mul, mul_one]
      by_cases hadj : Γ'.Adj w₁ w₂
      · have hadj' : Γ.Adj (φ.symm w₁) (φ.symm w₂) := φ.symm.map_rel_iff.mpr hadj
        simp [hadj, hadj']
      · have hadj' : ¬ Γ.Adj (φ.symm w₁) (φ.symm w₂) :=
          fun h ↦ hadj (φ.symm.map_rel_iff.mp h)
        simp [hadj, hadj']
    · intro v₁ _ hv₁
      have hne : φ v₁ ≠ w₁ := fun heq ↦ hv₁ (by rw [← heq, φ.symm_apply_apply])
      change (if φ v₁ = w₁ then (1 : K) else 0) * _ = 0
      simp [hne]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  · intro v₂ _ hv₂
    have hne : φ.toEquiv.symm w₂ ≠ v₂ := fun heq ↦ hv₂ heq.symm
    simp [hne]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Conjugation by `permMatrixOfEquiv K e` as a $K$-algebra isomorphism
$M_V(K) \simeq_a[K] M_W(K)$. -/
@[expose] def matrixConjAlgEquivOfEquiv (K : Type*) [Field K] {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] (e : V ≃ W) :
    Matrix V V K ≃ₐ[K] Matrix W W K where
  toFun M := permMatrixOfEquiv K e * M * permMatrixOfEquiv K e.symm
  invFun N := permMatrixOfEquiv K e.symm * N * permMatrixOfEquiv K e
  left_inv M := by
    calc
      permMatrixOfEquiv K e.symm * (permMatrixOfEquiv K e * M * permMatrixOfEquiv K e.symm) *
          permMatrixOfEquiv K e
          = (permMatrixOfEquiv K e.symm * permMatrixOfEquiv K e) * M *
              (permMatrixOfEquiv K e.symm * permMatrixOfEquiv K e) := by
            simp only [Matrix.mul_assoc]
      _ = M := by rw [permMatrixOfEquiv_symm_mul, Matrix.one_mul, Matrix.mul_one]
  right_inv N := by
    calc
      permMatrixOfEquiv K e * (permMatrixOfEquiv K e.symm * N * permMatrixOfEquiv K e) *
          permMatrixOfEquiv K e.symm
          = (permMatrixOfEquiv K e * permMatrixOfEquiv K e.symm) * N *
              (permMatrixOfEquiv K e * permMatrixOfEquiv K e.symm) := by
            simp only [Matrix.mul_assoc]
      _ = N := by rw [permMatrixOfEquiv_mul_symm, Matrix.one_mul, Matrix.mul_one]
  map_mul' M₁ M₂ := by
    calc
      permMatrixOfEquiv K e * (M₁ * M₂) * permMatrixOfEquiv K e.symm
          = permMatrixOfEquiv K e * M₁ * (permMatrixOfEquiv K e.symm * permMatrixOfEquiv K e) *
              M₂ * permMatrixOfEquiv K e.symm := by
            rw [permMatrixOfEquiv_symm_mul, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
      _ = (permMatrixOfEquiv K e * M₁ * permMatrixOfEquiv K e.symm) *
            (permMatrixOfEquiv K e * M₂ * permMatrixOfEquiv K e.symm) := by
            simp only [Matrix.mul_assoc]
  map_add' M₁ M₂ := by simp only [Matrix.mul_add, Matrix.add_mul]
  commutes' c := by
    simp only [Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      permMatrixOfEquiv_mul_symm]

/-- Evaluation formula for `matrixConjAlgEquivOfEquiv`. -/
@[simp]
theorem matrixConjAlgEquivOfEquiv_apply (K : Type*) [Field K] {V W : Type*} [Fintype V]
    [DecidableEq V] [Fintype W] [DecidableEq W] (e : V ≃ W) (M : Matrix V V K) :
    matrixConjAlgEquivOfEquiv K e M =
      permMatrixOfEquiv K e * M * permMatrixOfEquiv K e.symm :=
  rfl

private noncomputable def spectralAlgebraAlgEquivOfSimpleGraphIso (K : Type*) [Field K]
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {Γ : SimpleGraph V} {Γ' : SimpleGraph W}
    [DecidableRel Γ.Adj] [DecidableRel Γ'.Adj] (φ : SimpleGraph.Iso Γ Γ') :
    spectralAlgebra K Γ ≃ₐ[K] spectralAlgebra K Γ' := by
  let ψ := matrixConjAlgEquivOfEquiv K φ.toEquiv
  have hA : ψ (Γ.adjMatrix K) = Γ'.adjMatrix K :=
    permMatrixOfEquiv_conj_adjMatrix K φ
  have hmap : (spectralAlgebra K Γ).map ψ.toAlgHom = spectralAlgebra K Γ' := by
    rw [spectralAlgebra_def, spectralAlgebra_def, AlgHom.map_adjoin, Set.image_singleton]
    change Algebra.adjoin K ({ψ (Γ.adjMatrix K)} : Set (Matrix W W K)) = _
    rw [hA]
  exact (AlgEquiv.ofInjective (ψ.toAlgHom.comp (spectralAlgebra K Γ).val)
    (ψ.injective.comp Subtype.val_injective)).trans
    (Subalgebra.equivOfEq _ _ (by
      rw [← hmap]
      ext x
      simp [Subalgebra.mem_map]))

private lemma minpoly_adjMatrix_eq_of_simpleGraphIso (K : Type*) [Field K]
    {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    {Γ : SimpleGraph V} {Γ' : SimpleGraph W}
    [DecidableRel Γ.Adj] [DecidableRel Γ'.Adj] (φ : SimpleGraph.Iso Γ Γ') :
    minpoly K (Γ.adjMatrix K) = minpoly K (Γ'.adjMatrix K) := by
  let ψ := matrixConjAlgEquivOfEquiv K φ.toEquiv
  have hA : ψ (Γ.adjMatrix K) = Γ'.adjMatrix K :=
    permMatrixOfEquiv_conj_adjMatrix K φ
  exact (minpoly.algHom_eq ψ.toAlgHom ψ.injective (Γ.adjMatrix K)).symm.trans (by simp [hA])

/-- Proposition 18.2 (`\label{sec:invariant}`): a graph isomorphism
$\varphi : \mathrm{Cay}(G, S) \simeq_g \mathrm{Cay}(G', S')$ conjugates adjacency matrices by
the permutation matrix of $\varphi$ and induces a $K$-algebra isomorphism
$\mathcal{A}_K(\mathrm{Cay}(G, S)) \simeq_a[K] \mathcal{A}_K(\mathrm{Cay}(G', S'))$. -/
noncomputable def spectralAlgebraAlgEquivOfGraphIso (K : Type*) [Field K] {G G' : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    {S : Finset G} {S' : Finset G'}
    [DecidableRel (addCayley (S : Set G)).Adj] [DecidableRel (addCayley (S' : Set G')).Adj]
    (φ : SimpleGraph.Iso (addCayley (S : Set G)) (addCayley (S' : Set G'))) :
    spectralAlgebra K (addCayley (S : Set G)) ≃ₐ[K]
      spectralAlgebra K (addCayley (S' : Set G')) :=
  spectralAlgebraAlgEquivOfSimpleGraphIso K φ

/-- Proposition 18.2: isomorphic Cayley graphs have identical adjacency minimal polynomials over
every field $K$. -/
theorem minpoly_adjMatrix_eq_of_graphIso (K : Type*) [Field K] {G G' : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    {S : Finset G} {S' : Finset G'}
    [DecidableRel (addCayley (S : Set G)).Adj] [DecidableRel (addCayley (S' : Set G')).Adj]
    (φ : SimpleGraph.Iso (addCayley (S : Set G)) (addCayley (S' : Set G'))) :
    minpoly K ((addCayley (S : Set G)).adjMatrix K) =
      minpoly K ((addCayley (S' : Set G')).adjMatrix K) :=
  minpoly_adjMatrix_eq_of_simpleGraphIso K φ

private lemma orbitMinpoly_multiset_eq_of_minpoly_eq (K : Type*) [Field K] {G G' : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] [AddCommGroup G'] [Fintype G'] [DecidableEq G']
    {S : Finset G} {S' : Finset G'}
    (hS : IsSymmetricConnectionSet (S : Set G)) (hS' : IsSymmetricConnectionSet (S' : Set G'))
    [DecidableRel (addCayley (S : Set G)).Adj] [DecidableRel (addCayley (S' : Set G')).Adj]
    (hchar : ¬ (ringChar K ∣ Fintype.card G)) (hchar' : ¬ (ringChar K ∣ Fintype.card G'))
    (hmin : minpoly K ((addCayley (S : Set G)).adjMatrix K) =
      minpoly K ((addCayley (S' : Set G')).adjMatrix K)) :
    Multiset.map (orbitMinpoly K G S) (orbitPartition K G S).val =
      Multiset.map (orbitMinpoly K G' S') (orbitPartition K G' S').val := by
  let m₁ := Multiset.map (orbitMinpoly K G S) (orbitPartition K G S).val
  let m₂ := Multiset.map (orbitMinpoly K G' S') (orbitPartition K G' S').val
  have hprod₁ : m₁.prod = minpoly K ((addCayley (S : Set G)).adjMatrix K) := by
    rw [minpoly_adjMatrix_addCayley_eq_prod_orbitMinpoly K hS hchar]
    rfl
  have hprod₂ : m₂.prod = minpoly K ((addCayley (S' : Set G')).adjMatrix K) := by
    rw [minpoly_adjMatrix_addCayley_eq_prod_orbitMinpoly K hS' hchar']
    rfl
  have hirr₁ : ∀ p ∈ m₁, Irreducible p := by
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨𝒪, h𝒪, rfl⟩
    exact irreducible_orbitMinpoly h𝒪
  have hirr₂ : ∀ q ∈ m₂, Irreducible q := by
    intro q hq
    rcases Multiset.mem_map.mp hq with ⟨𝒪', h𝒪', rfl⟩
    exact irreducible_orbitMinpoly h𝒪'
  have hmon₁ : ∀ p ∈ m₁, p.Monic := by
    intro p hp
    rcases Multiset.mem_map.mp hp with ⟨𝒪, h𝒪, rfl⟩
    exact monic_orbitMinpoly h𝒪
  have hmon₂ : ∀ q ∈ m₂, q.Monic := by
    intro q hq
    rcases Multiset.mem_map.mp hq with ⟨𝒪', h𝒪', rfl⟩
    exact monic_orbitMinpoly h𝒪'
  have hrel : Multiset.Rel Associated m₁ m₂ :=
    UniqueFactorizationMonoid.factors_unique hirr₁ hirr₂
      (Associated.of_eq (by rw [hprod₁, hprod₂, hmin]))
  exact multiset_eq_of_rel_associated_of_monic hrel hmon₁ hmon₂

/-- Proposition 18.2 (`\label{sec:invariant}`): isomorphic Cayley graphs have the same multiset of
Wedderburn orbit-factor degrees when $\mathrm{char}(K) \nmid |G|$. -/
theorem orbitMinpoly_natDegree_multiset_eq_of_graphIso (K : Type*) [Field K] {G G' : Type*}
    [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']
    {S : Finset G} {S' : Finset G'}
    (hS : IsSymmetricConnectionSet (S : Set G)) (hS' : IsSymmetricConnectionSet (S' : Set G'))
    (hchar : ¬ (ringChar K ∣ Fintype.card G))
    (φ : SimpleGraph.Iso (addCayley (S : Set G)) (addCayley (S' : Set G'))) :
    Multiset.map (fun 𝒪 ↦ (orbitMinpoly K G S 𝒪).natDegree) (orbitPartition K G S).val =
      Multiset.map (fun 𝒪' ↦ (orbitMinpoly K G' S' 𝒪').natDegree)
        (orbitPartition K G' S').val := by
  classical
  have hchar' : ¬ (ringChar K ∣ Fintype.card G') := by
    rwa [← Fintype.card_congr φ.toEquiv]
  have hm := orbitMinpoly_multiset_eq_of_minpoly_eq K hS hS' hchar hchar'
    (minpoly_adjMatrix_eq_of_graphIso K φ)
  simpa [Multiset.map_map, Function.comp] using congrArg (Multiset.map Polynomial.natDegree) hm

/-- Proposition 18.2 (`\label{sec:invariant}`): isomorphic Cayley graphs have the same multiset of
$K$-isomorphism types of Wedderburn orbit summands when $\mathrm{char}(K) \nmid |G|$. -/
theorem exists_orbitPartition_equiv_algEquiv_of_graphIso (K : Type*) [Field K] {G G' : Type*}
    [AddCommGroup G] [Fintype G] [AddCommGroup G'] [Fintype G']
    {S : Finset G} {S' : Finset G'}
    (hS : IsSymmetricConnectionSet (S : Set G)) (hS' : IsSymmetricConnectionSet (S' : Set G'))
    (hchar : ¬ (ringChar K ∣ Fintype.card G))
    (φ : SimpleGraph.Iso (addCayley (S : Set G)) (addCayley (S' : Set G'))) :
    ∃ e : orbitPartition K G S ≃ orbitPartition K G' S',
      ∀ 𝒪 : orbitPartition K G S,
        Nonempty ((K[X] ⧸ Ideal.span {orbitMinpoly K G S 𝒪.1}) ≃ₐ[K]
          (K[X] ⧸ Ideal.span {orbitMinpoly K G' S' (e 𝒪).1})) := by
  classical
  have hchar' : ¬ (ringChar K ∣ Fintype.card G') := by
    rwa [← Fintype.card_congr φ.toEquiv]
  obtain ⟨e, he⟩ := exists_equiv_of_multiset_map_eq
    (orbitMinpoly_multiset_eq_of_minpoly_eq K hS hS' hchar hchar'
      (minpoly_adjMatrix_eq_of_graphIso K φ))
  refine ⟨e, fun 𝒪 ↦ ⟨Ideal.quotientEquivAlgOfEq K ?_⟩⟩
  rw [he 𝒪]

private lemma charSum_zmod_twoElement {K : Type*} [Field K] {N : ℕ} [NeZero N] (_hN : 3 ≤ N)
    {ζ : K} (hζ : IsPrimitiveRoot ζ N) {s : ZMod N} (hs : (2 : ZMod N) * s ≠ 0) (k : ZMod N) :
    charSum ({s, -s} : Finset (ZMod N)) (zmodAddChar ζ hζ k) =
      ζ ^ (k.val * s.val) + (ζ ^ (k.val * s.val))⁻¹ := by
  have hs_ne_neg : s ≠ -s := fun h ↦ hs (by rw [two_mul, ← eq_neg_iff_add_eq_zero]; exact h)
  have hs_ne0 : s ≠ 0 := fun h ↦ hs (by simp [h])
  have hs_lt : s.val < N := s.val_lt
  have hneg_val : (-s).val = N - s.val := by
    rw [ZMod.neg_val]
    split_ifs with h
    · exact absurd h hs_ne0
    · rfl
  have hinv : ζ ^ (k.val * (-s).val) = (ζ ^ (k.val * s.val))⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← pow_add, ← mul_add, hneg_val, Nat.sub_add_cancel (le_of_lt hs_lt), mul_comm k.val N,
      pow_mul, hζ.pow_eq_one, one_pow]
  rw [charSum_def, Finset.sum_pair hs_ne_neg]
  change ζ ^ (k.val * s.val) + ζ ^ (k.val * (-s).val) = _
  rw [hinv]

private lemma adjMatrix_eq_of_addCayley_set_eq {K G : Type*} [Semiring K] [AddCommGroup G]
    {S T : Set G} [DecidableRel (addCayley S).Adj] [DecidableRel (addCayley T).Adj]
    (h : S = T) :
    (addCayley S).adjMatrix K = (addCayley T).adjMatrix K := by
  ext u v
  simp only [adjMatrix_apply]
  by_cases h1 : (addCayley S).Adj u v <;> by_cases h2 : (addCayley T).Adj u v
  · simp [h1, h2]
  · exfalso; apply h2; simpa [addCayley_adj, h] using h1
  · exfalso; apply h1; simpa [addCayley_adj, h] using h2
  · simp [h1, h2]

private noncomputable def spectralAlgebraEquivOfAddCayleyEq (K : Type*) [Field K]
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {S T : Set G}
    [DecidableRel (addCayley S).Adj] [DecidableRel (addCayley T).Adj] (h : S = T) :
    spectralAlgebra K (addCayley S) ≃ₐ[K] spectralAlgebra K (addCayley T) :=
  Subalgebra.equivOfEq _ _ (by
    rw [spectralAlgebra_def, spectralAlgebra_def, adjMatrix_eq_of_addCayley_set_eq (K := K) h])

private lemma twoElement_reduced_order_ge_three {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {s : ZMod N} (hs : (2 : ZMod N) * s ≠ 0) :
    3 ≤ N / Nat.gcd s.val N := by
  have h2_val : (2 : ZMod N).val = 2 :=
    ZMod.val_natCast_of_lt (Nat.lt_of_lt_of_le (by decide : 2 < 3) hN)
  have hs_ne0 : s ≠ 0 := fun h ↦ hs (by simp [h])
  have hs_pos : 0 < s.val := Nat.pos_of_ne_zero fun h ↦ hs_ne0 ((ZMod.val_eq_zero s).mp h)
  set d := Nat.gcd s.val N
  have hd_dvd_s : d ∣ s.val := Nat.gcd_dvd_left _ _
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right _ _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left N hs_pos
  have hd_lt : d < N := lt_of_le_of_lt (Nat.le_of_dvd hs_pos hd_dvd_s) s.val_lt
  have hN'_ge2 : 2 ≤ N / d := by
    have hmul : d * (N / d) = N := Nat.mul_div_cancel' hd_dvd_N
    nlinarith
  by_contra hlt
  have hN'_eq2 : N / d = 2 := by omega
  have hN_eq : N = d * 2 := by rw [← hN'_eq2]; exact (Nat.mul_div_cancel' hd_dvd_N).symm
  obtain ⟨q, hq⟩ := hd_dvd_s
  have h2s : (2 : ZMod N) * s = 0 := by
    rw [← ZMod.val_eq_zero, ZMod.val_mul, h2_val, hq, hN_eq]
    have hdiv : d * 2 ∣ 2 * (d * q) := ⟨q, by ring⟩
    exact Nat.mod_eq_zero_of_dvd hdiv
  exact hs h2s

private lemma mul_mod_of_modEq_gcdA {m a q N' : ℕ} (hcop : Nat.Coprime q N')
    (hm : (m : ℤ) ≡ (a : ℤ) * Nat.gcdA q N' [ZMOD (N' : ℤ)]) :
    (m * q) % N' = a % N' := by
  have hbez : (q : ℤ) * Nat.gcdA q N' ≡ 1 [ZMOD (N' : ℤ)] := by
    rw [Int.modEq_iff_dvd]
    have hg := Nat.gcd_eq_gcd_ab q N'
    rw [hcop] at hg
    push_cast at hg
    exact ⟨Nat.gcdB q N', by linarith⟩
  have htot : ((m * q : ℕ) : ℤ) ≡ (a : ℤ) [ZMOD (N' : ℤ)] :=
    calc ((m * q : ℕ) : ℤ) = (m : ℤ) * (q : ℤ) := by push_cast; rfl
      _ ≡ ((a : ℤ) * Nat.gcdA q N') * (q : ℤ) [ZMOD (N' : ℤ)] := hm.mul_right (q : ℤ)
      _ = (a : ℤ) * ((q : ℤ) * Nat.gcdA q N') := by ring
      _ ≡ (a : ℤ) * 1 [ZMOD (N' : ℤ)] := hbez.mul_left (a : ℤ)
      _ = (a : ℤ) := mul_one _
  have heq : ((m * q : ℕ) : ℤ) % (N' : ℤ) = (a : ℤ) % (N' : ℤ) := htot
  exact Nat.cast_inj.mp (by simpa only [← Int.natCast_emod] using heq)

/-- Proposition 18.4 (`\label{sec:invariant}`): for $N \ge 3$ and $s \in \mathbb{Z}/N\mathbb{Z}$
with $2s \ne 0$, the rational spectral algebra of
$\mathrm{Cay}(\mathbb{Z}/N\mathbb{Z}, \{s, -s\})$ has dimension
$\lfloor (N / \gcd(s, N)) / 2 \rfloor + 1$. -/
theorem cyclic_twoElement_finrank_eq {N : ℕ} [NeZero N] (hN : 3 ≤ N) (s : ZMod N)
    (hs : (2 : ZMod N) * s ≠ 0) :
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley ({s, -s} : Set (ZMod N)))) =
      (N / Nat.gcd s.val N) / 2 + 1 := by
  let S : Finset (ZMod N) := {s, -s}
  have hS_coe : (S : Set (ZMod N)) = ({s, -s} : Set (ZMod N)) := by simp [S]
  have hS_sym : IsSymmetricConnectionSet (S : Set (ZMod N)) :=
    isSymmetricConnectionSet_of_finset S
      (by
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hs (by simp [h.symm]), fun h ↦ hs (by
          have : s = 0 := neg_eq_zero.mp h.symm
          simp [this])⟩)
      (by
        intro x hx
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
  rw [(spectralAlgebraEquivOfAddCayleyEq ℚ hS_coe.symm).toLinearEquiv.finrank_eq,
    finrank_spectralAlgebra_rat_eq_card_image_charSum hS_sym]
  classical
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hζ : IsPrimitiveRoot ζ N := Complex.isPrimitiveRoot_exp N (by omega)
  set d := Nat.gcd s.val N
  set N' := N / d
  have hN'_ge3 : 3 ≤ N' := twoElement_reduced_order_ge_three hN hs
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right _ _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  let η : ℂ := ζ ^ d
  have hη : IsPrimitiveRoot η N' := hζ.pow_of_dvd (by omega) hd_dvd_N
  set q := s.val / d
  have hs_eq : s.val = d * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hcop : Nat.Coprime q N' := Nat.coprime_div_gcd_div_gcd hd_pos
  have himg_eq : Finset.univ.image (charSum S) =
      (Finset.range N').image (fun r ↦ η ^ r + (η ^ r)⁻¹) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨χ, rfl⟩
      obtain ⟨k, rfl⟩ := zmodAddChar_surjective hζ χ
      rw [charSum_zmod_twoElement hN hζ hs k, hs_eq, ← mul_assoc, mul_comm k.val d, mul_assoc,
        pow_mul]
      refine ⟨(k.val * q) % N', Nat.mod_lt _ (by omega), ?_⟩
      have hpow : η ^ ((k.val * q) % N') = η ^ (k.val * q) :=
        pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hη.pow_eq_one
      rw [hpow]
    · rintro ⟨r, hr, rfl⟩
      have hN'_pos : (0 : ℤ) < N' := by positivity
      let m : ℕ := Int.toNat (((r : ℤ) * Nat.gcdA q N') % (N' : ℤ))
      have hm_int : (m : ℤ) = ((r : ℤ) * Nat.gcdA q N') % (N' : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg _ hN'_pos.ne')
      have hm_lt : m < N' := Int.ofNat_lt.mp (hm_int ▸ Int.emod_lt_of_pos _ hN'_pos)
      have hN'_le_N : N' ≤ N := Nat.div_le_self N d
      let k : ZMod N := (m : ZMod N)
      have hk_val : k.val = m := ZMod.val_natCast_of_lt (lt_of_lt_of_le hm_lt hN'_le_N)
      refine ⟨zmodAddChar ζ hζ k, ?_⟩
      rw [charSum_zmod_twoElement hN hζ hs k, hs_eq, ← mul_assoc, mul_comm k.val d, mul_assoc,
        pow_mul, hk_val]
      have hmod : (m * q) % N' = r := by
        have hm : (m : ℤ) ≡ (r : ℤ) * Nat.gcdA q N' [ZMOD (N' : ℤ)] :=
          hm_int ▸ Int.mod_modEq _ _
        exact (mul_mod_of_modEq_gcdA hcop hm).trans (Nat.mod_eq_of_lt hr)
      have hpow : η ^ (m * q) = η ^ r :=
        pow_eq_pow_of_modEq (Nat.ModEq.trans (Nat.mod_modEq _ _).symm (by rw [hmod]))
          hη.pow_eq_one
      rw [hpow]
  have himg_fold : (Finset.range N').image (fun r ↦ η ^ r + (η ^ r)⁻¹) =
      (Finset.range (N' / 2 + 1)).image (fun r ↦ η ^ r + (η ^ r)⁻¹) := by
    ext z
    simp only [Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩
      by_cases hle : r ≤ N' / 2
      · exact ⟨r, by omega, rfl⟩
      · refine ⟨N' - r, by omega, ?_⟩
        have hinv : η ^ (N' - r) = (η ^ r)⁻¹ := by
          apply eq_inv_of_mul_eq_one_left
          rw [← pow_add, Nat.sub_add_cancel (by omega), hη.pow_eq_one]
        rw [hinv, inv_inv, add_comm]
    · rintro ⟨r, hr, rfl⟩
      exact ⟨r, by omega, rfl⟩
  have hinj : Set.InjOn (fun r ↦ η ^ r + (η ^ r)⁻¹) (Finset.range (N' / 2 + 1)) := by
    intro r₁ hr₁ r₂ hr₂ heq
    dsimp only at heq
    simp only [Finset.coe_range, Set.mem_Iio] at hr₁ hr₂
    have hu_ne : η ^ r₁ ≠ 0 := pow_ne_zero _ (hη.ne_zero (by omega))
    have hv_ne : η ^ r₂ ≠ 0 := pow_ne_zero _ (hη.ne_zero (by omega))
    have hid : (η ^ r₁ + (η ^ r₁)⁻¹) - (η ^ r₂ + (η ^ r₂)⁻¹) =
        (η ^ r₁ - η ^ r₂) * (1 - (η ^ (r₁ + r₂))⁻¹) := by
      rw [pow_add, mul_inv]
      field_simp
      ring
    have hmul0 : (η ^ r₁ - η ^ r₂) * (1 - (η ^ (r₁ + r₂))⁻¹) = 0 := by
      rw [← hid, heq, sub_self]
    rcases mul_eq_zero.mp hmul0 with hsub | hinv
    · exact hη.pow_inj (by omega) (by omega) (sub_eq_zero.mp hsub)
    · have hp1 : η ^ (r₁ + r₂) = 1 :=
        inv_injective ((sub_eq_zero.mp hinv).symm.trans inv_one.symm)
      obtain ⟨t, ht⟩ := (hη.pow_eq_one_iff_dvd (r₁ + r₂)).mp hp1
      have hleN' : r₁ + r₂ ≤ N' := by omega
      have ht_le : t ≤ 1 := by nlinarith
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht_le with rfl | rfl <;> omega
  rw [himg_eq, himg_fold, Finset.card_image_of_injOn hinj, Finset.card_range]

private lemma totient_le_three_imp_le_six {n : ℕ} (htot : n.totient ≤ 3) :
    n ≤ 6 := by
  by_contra hgt
  push Not at hgt
  have hnot_prime : ∀ p : ℕ, p.Prime → p ∣ n → p < 5 := by
    intro p hp hdvd
    by_contra hp5
    have h4 : 4 ≤ p - 1 := by omega
    have hle : p - 1 ≤ n.totient := by
      rw [← Nat.totient_prime hp]
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hdvd)
    omega
  have h8 : ¬ (8 ∣ n) := fun hdvd ↦ by
    have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hdvd)
    have : Nat.totient 8 = 4 := by decide
    omega
  have h9 : ¬ (9 ∣ n) := fun hdvd ↦ by
    have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hdvd)
    have : Nat.totient 9 = 6 := by decide
    omega
  have h12 : ¬ (12 ∣ n) := fun hdvd ↦ by
    have := Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hdvd)
    have : Nat.totient 12 = 4 := by decide
    omega
  have hfac : ∀ m : ℕ, 0 < m → (∀ p : ℕ, p.Prime → p ∣ m → p < 5) →
      ¬ (8 ∣ m) → ¬ (9 ∣ m) → ¬ (12 ∣ m) → m ≤ 6 := by
    intro m
    induction m using Nat.strongRecOn with
    | ind m ih =>
      intro hm_pos hp5' h8' h9' h12'
      by_cases hm1 : m ≤ 6
      · exact hm1
      · obtain ⟨p, hp, hpm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
        have hp_lt := hp5' p hp hpm
        obtain ⟨k, rfl⟩ := hpm
        have hk_pos : 0 < k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hm_pos
        have hk_le : k ≤ 6 := ih k (lt_mul_of_one_lt_left hk_pos hp.one_lt) hk_pos
          (fun q hq hqk ↦ hp5' q hq (dvd_mul_of_dvd_right hqk p))
          (fun h ↦ h8' (dvd_mul_of_dvd_right h p))
          (fun h ↦ h9' (dvd_mul_of_dvd_right h p))
          (fun h ↦ h12' (dvd_mul_of_dvd_right h p))
        have hp_cases : p = 2 ∨ p = 3 := by
          rcases hp.eq_two_or_odd with rfl | _
          · exact Or.inl rfl
          · right; have := hp.two_le; omega
        rcases hp_cases with rfl | rfl <;> interval_cases k
        · omega
        · omega
        · omega
        · exact absurd ⟨1, rfl⟩ h8'
        · exact absurd (hp5' 5 (by decide) ⟨2, rfl⟩) (by omega)
        · exact absurd ⟨1, rfl⟩ h12'
        · omega
        · omega
        · exact absurd ⟨1, rfl⟩ h9'
        · exact absurd ⟨1, rfl⟩ h12'
        · exact absurd (hp5' 5 (by decide) ⟨3, rfl⟩) (by omega)
        · exact absurd ⟨2, rfl⟩ h9'
  exact absurd (hfac n (by omega) hnot_prime h8 h9 h12) (by omega)

private lemma finrank_maximalRealSubfield_cyclotomicField_nat (n : ℕ) (hn : 3 ≤ n) :
    Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField n ℚ)) = n.totient / 2 := by
  have : NeZero n := ⟨by omega⟩
  have hcard : Fintype.card (ZMod n) = n := ZMod.card n
  have h := finrank_maximalRealSubfield_cyclotomicField (ZMod n) (by simpa [hcard] using hn)
  have heq : ∀ m (hm : m = n),
      Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField m ℚ)) =
        m.totient / 2 →
      Module.finrank ℚ (NumberField.maximalRealSubfield (CyclotomicField n ℚ)) =
        n.totient / 2 := by
    rintro m rfl h'
    exact h'
  exact heq _ hcard h

private lemma exists_twoElement_orbit_maximalReal_and_all_embed {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    {s : ZMod N} (hs : (2 : ZMod N) * s ≠ 0) :
    let S : Finset (ZMod N) := {s, -s}
    let N' := N / Nat.gcd s.val N
    (∃ 𝒪 : orbitPartition ℚ (ZMod N) S,
      Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S 𝒪.1}) = N'.totient / 2 ∧
      Nonempty ((ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S 𝒪.1}) →ₐ[ℚ]
        CyclotomicField N' ℚ)) ∧
    (∀ 𝒪 : orbitPartition ℚ (ZMod N) S,
      Nonempty ((ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S 𝒪.1}) →ₐ[ℚ]
        CyclotomicField N' ℚ)) := by
  classical
  intro S N'
  set d := Nat.gcd s.val N
  have hN'_ge3 : 3 ≤ N' := twoElement_reduced_order_ge_three hN hs
  have : NeZero N' := ⟨by omega⟩
  have hd_dvd_N : d ∣ N := Nat.gcd_dvd_right _ _
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  set q := s.val / d
  have hs_eq : s.val = d * q := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hcop : Nat.Coprime q N' := Nat.coprime_div_gcd_div_gcd hd_pos
  let L' := CyclotomicField N' ℚ
  have : IsCyclotomicExtension {N'} ℚ L' :=
    @CyclotomicField.isCyclotomicExtension N' inferInstance ℚ _ _
  have : FiniteDimensional ℚ L' := IsCyclotomicExtension.finiteDimensional {N'} ℚ L'
  have : Algebra.IsAlgebraic ℚ L' := Algebra.IsAlgebraic.of_finite ℚ L'
  let ζ' : L' := IsCyclotomicExtension.zeta N' ℚ L'
  have hζ' : IsPrimitiveRoot ζ' N' := IsCyclotomicExtension.zeta_spec N' ℚ L'
  let φ : L' →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  let ηAlg : AlgebraicClosure ℚ := φ ζ'
  have hηAlg : IsPrimitiveRoot ηAlg N' := hζ'.map_of_injective φ.injective
  have : NeZero (N : AlgebraicClosure ℚ) := ⟨by exact_mod_cast (NeZero.ne N)⟩
  obtain ⟨ζAlg, hζAlg_root⟩ :=
    IsAlgClosed.exists_root (Polynomial.cyclotomic N (AlgebraicClosure ℚ)) (by
      rw [Polynomial.degree_cyclotomic]
      exact_mod_cast (Nat.totient_pos.mpr (by omega)).ne')
  have hζAlg : IsPrimitiveRoot ζAlg N := Polynomial.isRoot_cyclotomic_iff.mp hζAlg_root
  have hζd_root : IsPrimitiveRoot (ζAlg ^ d) N' := hζAlg.pow_of_dvd (by omega) hd_dvd_N
  obtain ⟨u₀, _, hu₀⟩ := hηAlg.eq_pow_of_pow_eq_one hζd_root.pow_eq_one
  obtain ⟨v₀, hv₀_lt, hv₀⟩ := hζd_root.eq_pow_of_pow_eq_one hηAlg.pow_eq_one
  have hembed_of_val : ∀ (α' : L') (hmem : φ α' ∈ cayleyEigenvalues ℚ (ZMod N) S),
      Nonempty ((ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S (galoisOrbit ℚ (φ α'))}) →ₐ[ℚ]
        L') := by
    intro α' hmem
    have h𝒪_mem : galoisOrbit ℚ (φ α') ∈ orbitPartition ℚ (ZMod N) S :=
      mem_orbitPartition_iff.mpr ⟨φ α', hmem, rfl⟩
    have hmin_eq : orbitMinpoly ℚ (ZMod N) S (galoisOrbit ℚ (φ α')) = minpoly ℚ α' := by
      rw [orbitMinpoly_eq_minpoly_of_mem h𝒪_mem (self_mem_galoisOrbit ℚ (φ α')),
        minpoly.algHom_eq φ φ.injective α']
    refine ⟨Ideal.Quotient.liftₐ _ (Polynomial.aeval α') fun f hf ↦ ?_⟩
    obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
    rw [map_mul, hmin_eq, minpoly.aeval ℚ α', zero_mul]
  refine ⟨?_, ?_⟩
  · have hN'_pos : (0 : ℤ) < N' := by positivity
    let r₀ : ℕ := Int.toNat ((Nat.gcdA q N') % (N' : ℤ))
    have hr₀_int : (r₀ : ℤ) = (Nat.gcdA q N') % (N' : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg _ hN'_pos.ne')
    have hr₀_lt : r₀ < N' := Int.ofNat_lt.mp (hr₀_int ▸ Int.emod_lt_of_pos _ hN'_pos)
    let m₁ := (v₀ * r₀) % N'
    have hm₁_lt : m₁ < N' := Nat.mod_lt _ (by omega)
    have hN'_le_N : N' ≤ N := Nat.div_le_self N d
    let k₁ : ZMod N := (m₁ : ZMod N)
    have hk₁_val : k₁.val = m₁ := ZMod.val_natCast_of_lt (lt_of_lt_of_le hm₁_lt hN'_le_N)
    have hmod₁ : (m₁ * q) % N' = v₀ % N' :=
      mul_mod_of_modEq_gcdA hcop
        ((show (m₁ : ℤ) ≡ (v₀ : ℤ) * (r₀ : ℤ) [ZMOD (N' : ℤ)] by
            dsimp [m₁]; exact Int.mod_modEq _ _).trans
          ((hr₀_int ▸ Int.mod_modEq _ _).mul_left (v₀ : ℤ)))
    have hpow_m₁ : (ζAlg ^ d) ^ (k₁.val * q) = ηAlg := by
      rw [hk₁_val,
        pow_eq_pow_of_modEq (Nat.ModEq.trans (Nat.mod_modEq _ _).symm (by rw [hmod₁]))
          hζd_root.pow_eq_one,
        pow_eq_pow_of_modEq (Nat.mod_modEq _ _) hζd_root.pow_eq_one, hv₀]
    have hφ_real : φ (ζ' + ζ'⁻¹) = charSum S (zmodAddChar ζAlg hζAlg k₁) := by
      rw [charSum_zmod_twoElement hN hζAlg hs k₁, hs_eq, ← mul_assoc, mul_comm k₁.val d,
        mul_assoc, pow_mul, hpow_m₁]
      simp [ηAlg]
    have hmem_eig : φ (ζ' + ζ'⁻¹) ∈ cayleyEigenvalues ℚ (ZMod N) S :=
      (mem_cayleyEigenvalues_iff ℚ (ZMod N) S _).mpr ⟨zmodAddChar ζAlg hζAlg k₁, hφ_real.symm⟩
    let 𝒪 : orbitPartition ℚ (ZMod N) S :=
      ⟨galoisOrbit ℚ (φ (ζ' + ζ'⁻¹)), mem_orbitPartition_iff.mpr ⟨_, hmem_eig, rfl⟩⟩
    refine ⟨𝒪, ?_, hembed_of_val (ζ' + ζ'⁻¹) hmem_eig⟩
    have hmin_eq : orbitMinpoly ℚ (ZMod N) S 𝒪.1 = minpoly ℚ (ζ' + ζ'⁻¹) := by
      rw [orbitMinpoly_eq_minpoly_of_mem 𝒪.2 (self_mem_galoisOrbit ℚ _),
        minpoly.algHom_eq φ φ.injective]
    let F := IntermediateField.adjoin ℚ ({ζ' + ζ'⁻¹} : Set L')
    have hF_equiv : (ℚ[X] ⧸ Ideal.span {minpoly ℚ (ζ' + ζ'⁻¹)}) ≃ₐ[ℚ] F := by
      let α : F := ⟨ζ' + ζ'⁻¹, IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
      have hminF : minpoly ℚ α = minpoly ℚ (ζ' + ζ'⁻¹) :=
        (minpoly.algHom_eq (IsScalarTower.toAlgHom ℚ F L')
          (IsScalarTower.toAlgHom ℚ F L').injective α).symm
      let fHom : (ℚ[X] ⧸ Ideal.span {minpoly ℚ (ζ' + ζ'⁻¹)}) →ₐ[ℚ] F :=
        Ideal.Quotient.liftₐ _ (Polynomial.aeval α) fun f hf ↦ by
          obtain ⟨g, rfl⟩ := Ideal.mem_span_singleton.mp hf
          rw [map_mul, ← hminF, minpoly.aeval, zero_mul]
      have hfHom_inj : Function.Injective fHom := by
        rw [RingHom.injective_iff_ker_eq_bot, RingHom.ker_eq_bot_iff_eq_zero]
        intro x hx
        obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
        have hmem : p ∈ Ideal.span {minpoly ℚ (ζ' + ζ'⁻¹)} := by
          rw [Ideal.mem_span_singleton]
          apply minpoly.dvd
          have hx' : (IsScalarTower.toAlgHom ℚ F L') (fHom (Ideal.Quotient.mk _ p)) = 0 := by
            rw [hx, map_zero]
          change (IsScalarTower.toAlgHom ℚ F L') (Polynomial.aeval α p) = 0 at hx'
          rwa [← Polynomial.aeval_algHom_apply] at hx'
        exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
      have hfHom_surj : Function.Surjective fHom := by
        rintro ⟨y, hy⟩
        have hy_alg : y ∈ Algebra.adjoin ℚ ({ζ' + ζ'⁻¹} : Set L') := by
          rw [← IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
            (fun z _ ↦ Algebra.IsAlgebraic.isAlgebraic z)]
          exact hy
        have hex : ∃ a : ℚ[X] ⧸ Ideal.span {minpoly ℚ (ζ' + ζ'⁻¹)}, (fHom a : L') = y := by
          refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy_alg
          · rintro _ rfl
            refine ⟨Ideal.Quotient.mk _ X, ?_⟩
            change (Polynomial.aeval α X : L') = ζ' + ζ'⁻¹
            simp [α]
          · intro r
            exact ⟨algebraMap ℚ _ r, by simp⟩
          · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
            exact ⟨a + b, by simp [ha, hb]⟩
          · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
            exact ⟨a * b, by simp [ha, hb]⟩
        obtain ⟨a, ha⟩ := hex
        exact ⟨a, Subtype.ext ha⟩
      exact AlgEquiv.ofBijective fHom ⟨hfHom_inj, hfHom_surj⟩
    rw [hmin_eq, hF_equiv.toLinearEquiv.finrank_eq]
    let Kplus := NumberField.maximalRealSubfield L'
    have hmem_Kplus : ζ' + ζ'⁻¹ ∈ Kplus := by
      rw [NumberField.mem_maximalRealSubfield_iff]
      intro ψ
      have hpow : (ψ ζ') ^ N' = 1 := by
        rw [← map_pow, hζ'.pow_eq_one, map_one]
      have hstar : star (ψ ζ') = (ψ ζ')⁻¹ := by
        have hnorm : ‖ψ ζ'‖ = 1 :=
          (pow_eq_one_iff_of_nonneg (norm_nonneg _) (NeZero.ne N')).mp
            (by rw [← norm_pow, hpow, norm_one])
        have hmul : ψ ζ' * star (ψ ζ') = 1 := by
          rw [RCLike.star_def, Complex.mul_conj', hnorm, Complex.ofReal_one, one_pow]
        exact (inv_eq_of_mul_eq_one_right hmul).symm
      rw [map_add, star_add, map_inv₀, star_inv₀, hstar, inv_inv, add_comm]
    let KplusField : IntermediateField ℚ L' :=
      Kplus.toIntermediateField
        (fun q ↦ by rw [eq_ratCast]; exact SubfieldClass.ratCast_mem Kplus q)
    have hF_le_Kplus : F ≤ KplusField :=
      IntermediateField.adjoin_le_iff.mpr fun z hz ↦ by rcases hz with rfl; exact hmem_Kplus
    have hdeg_L'_F : Module.finrank F L' ≤ 2 := by
      have htopF : IntermediateField.adjoin F ({ζ'} : Set L') = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx_alg : x ∈ Algebra.adjoin ℚ ({ζ'} : Set L') :=
          (IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ' (A := ℚ) (B := L')) ▸
            Algebra.mem_top
        have hle : Algebra.adjoin ℚ ({ζ'} : Set L') ≤
            ((IntermediateField.adjoin (↥F) ({ζ'} : Set L')).restrictScalars ℚ).toSubalgebra :=
          Algebra.adjoin_le fun z hz ↦ IntermediateField.subset_adjoin (↥F) ({ζ'} : Set L') hz
        exact hle hx_alg
      rw [← IntermediateField.finrank_top' (F := ↥F) (E := L'), ← htopF,
        IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral ζ')]
      let Q : F[X] := X ^ 2 - C (⟨ζ' + ζ'⁻¹,
        IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩ : F) * X + 1
      have hQ_monic : Q.Monic := by
        dsimp [Q]; monicity!
      have hQ_deg : Q.natDegree = 2 := by
        dsimp [Q]; compute_degree!
      have hQ_aeval : Polynomial.aeval ζ' Q = 0 := by
        dsimp [Q]
        simp only [map_add, map_sub, map_pow, Polynomial.aeval_X, map_mul, Polynomial.aeval_C,
          map_one]
        change ζ' ^ 2 - (ζ' + ζ'⁻¹) * ζ' + 1 = 0
        have hζ'_ne : ζ' ≠ 0 := hζ'.ne_zero (NeZero.ne N')
        field_simp
        ring
      exact le_trans (Polynomial.natDegree_le_of_dvd (minpoly.dvd F ζ' hQ_aeval) hQ_monic.ne_zero)
        (le_of_eq hQ_deg)
    have hmul_F : Module.finrank ℚ F * Module.finrank F L' = N'.totient := by
      rw [Module.finrank_mul_finrank ℚ F L',
        IsCyclotomicExtension.finrank (n := N') L'
          (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne N')))]
    have hKplus_fin : Module.finrank ℚ KplusField = N'.totient / 2 :=
      finrank_maximalRealSubfield_cyclotomicField_nat N' hN'_ge3
    have hF_le : Module.finrank ℚ F ≤ N'.totient / 2 := by
      have h1 : Module.finrank ℚ F ≤ Module.finrank ℚ KplusField :=
        Submodule.finrank_mono (show F.toSubmodule ≤ KplusField.toSubmodule from hF_le_Kplus)
      omega
    have hmul_le : N'.totient ≤ 2 * Module.finrank ℚ F := by
      calc N'.totient = Module.finrank ℚ F * Module.finrank F L' := hmul_F.symm
        _ ≤ Module.finrank ℚ F * 2 := Nat.mul_le_mul_left _ hdeg_L'_F
        _ = 2 * Module.finrank ℚ F := Nat.mul_comm _ _
    omega
  · intro 𝒪
    obtain ⟨y, hy_eig, hy_eq⟩ := mem_orbitPartition_iff.mp 𝒪.2
    obtain ⟨χ, rfl⟩ := (mem_cayleyEigenvalues_iff ℚ (ZMod N) S y).mp hy_eig
    obtain ⟨k, rfl⟩ := zmodAddChar_surjective hζAlg χ
    let α' : L' := ζ' ^ (u₀ * k.val * q) + (ζ' ^ (u₀ * k.val * q))⁻¹
    have hφα' : φ α' = charSum S (zmodAddChar ζAlg hζAlg k) := by
      rw [charSum_zmod_twoElement hN hζAlg hs k, hs_eq, ← mul_assoc, mul_comm k.val d, mul_assoc,
        pow_mul, ← hu₀, ← pow_mul, ← mul_assoc]
      simp [α', ηAlg]
    rw [← hy_eq, ← hφα']
    exact hembed_of_val α' (hφα' ▸ hy_eig)

/-- Proposition 18.4 (`\label{sec:invariant}`): for $N \ge 3$ and
$s_1, s_2 \in \mathbb{Z}/N\mathbb{Z}$ with $2s_i \ne 0$, a $\mathbb{Q}$-algebra isomorphism
between the rational spectral algebras of $\mathrm{Cay}(\mathbb{Z}/N\mathbb{Z}, \{s_1, -s_1\})$
and $\mathrm{Cay}(\mathbb{Z}/N\mathbb{Z}, \{s_2, -s_2\})$ uniquely determines
$\gcd(s_1, N) = \gcd(s_2, N)$ and yields a graph isomorphism between the two Cayley graphs. -/
theorem cyclic_twoElement_gcd_eq_and_iso_of_algEquiv {N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (s₁ s₂ : ZMod N) (hs₁ : (2 : ZMod N) * s₁ ≠ 0) (hs₂ : (2 : ZMod N) * s₂ ≠ 0)
    (hiso : Nonempty (spectralAlgebra ℚ (addCayley ({s₁, -s₁} : Set (ZMod N))) ≃ₐ[ℚ]
      spectralAlgebra ℚ (addCayley ({s₂, -s₂} : Set (ZMod N))))) :
    Nat.gcd s₁.val N = Nat.gcd s₂.val N ∧
      Nonempty (SimpleGraph.Iso (addCayley ({s₁, -s₁} : Set (ZMod N)))
        (addCayley ({s₂, -s₂} : Set (ZMod N)))) := by
  classical
  obtain ⟨Φ⟩ := hiso
  set d₁ := Nat.gcd s₁.val N
  set d₂ := Nat.gcd s₂.val N
  set N₁ := N / d₁
  set N₂ := N / d₂
  have hN₁_ge3 : 3 ≤ N₁ := twoElement_reduced_order_ge_three hN hs₁
  have hN₂_ge3 : 3 ≤ N₂ := twoElement_reduced_order_ge_three hN hs₂
  have hdim_eq : N₁ / 2 + 1 = N₂ / 2 + 1 := by
    rw [← cyclic_twoElement_finrank_eq hN s₁ hs₁, ← cyclic_twoElement_finrank_eq hN s₂ hs₂]
    exact Φ.toLinearEquiv.finrank_eq
  let S₁ : Finset (ZMod N) := {s₁, -s₁}
  let S₂ : Finset (ZMod N) := {s₂, -s₂}
  have hS₁_coe : (S₁ : Set (ZMod N)) = ({s₁, -s₁} : Set (ZMod N)) := by simp [S₁]
  have hS₂_coe : (S₂ : Set (ZMod N)) = ({s₂, -s₂} : Set (ZMod N)) := by simp [S₂]
  have hS₁_sym : IsSymmetricConnectionSet (S₁ : Set (ZMod N)) :=
    isSymmetricConnectionSet_of_finset S₁
      (by
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hs₁ (by simp [h.symm]), fun h ↦ hs₁ (by
          have : s₁ = 0 := neg_eq_zero.mp h.symm
          simp [this])⟩)
      (by
        intro x hx
        simp only [S₁, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
  have hS₂_sym : IsSymmetricConnectionSet (S₂ : Set (ZMod N)) :=
    isSymmetricConnectionSet_of_finset S₂
      (by
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨fun h ↦ hs₂ (by simp [h.symm]), fun h ↦ hs₂ (by
          have : s₂ = 0 := neg_eq_zero.mp h.symm
          simp [this])⟩)
      (by
        intro x hx
        simp only [S₂, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl <;> simp)
  have hN₁_eq_N₂ : N₁ = N₂ := by
    by_contra hne
    have hcop : Nat.Coprime N₁ N₂ := by
      have hdiv2 : N₁ / 2 = N₂ / 2 := by omega
      have hdiff : N₁ + 1 = N₂ ∨ N₂ + 1 = N₁ := by omega
      rcases hdiff with h | h
      · rw [← h]
        exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right N₁)
      · rw [← h]
        exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left N₂)
    have hchar : ¬ (ringChar ℚ ∣ Fintype.card (ZMod N)) := by simp [NeZero.ne N]
    let Ψ : (∀ 𝒪 : orbitPartition ℚ (ZMod N) S₁,
          ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S₁ 𝒪.1})
        ≃ₐ[ℚ]
        (∀ 𝒪' : orbitPartition ℚ (ZMod N) S₂,
          ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S₂ 𝒪'.1}) :=
      (spectralAlgebraEquivPiOrbitQuotient ℚ hS₁_sym hchar).symm.trans
        ((spectralAlgebraEquivOfAddCayleyEq ℚ hS₁_coe).trans
          (Φ.trans ((spectralAlgebraEquivOfAddCayleyEq ℚ hS₂_coe.symm).trans
            (spectralAlgebraEquivPiOrbitQuotient ℚ hS₂_sym hchar))))
    obtain ⟨e, he⟩ := piFieldEquivFactors Ψ
    obtain ⟨⟨𝒪₁, hdeg₁, ⟨emb₁₁⟩⟩, hall₁⟩ :=
      exists_twoElement_orbit_maximalReal_and_all_embed hN hs₁
    obtain ⟨⟨𝒪₂, hdeg₂, ⟨emb₂₂⟩⟩, hall₂⟩ :=
      exists_twoElement_orbit_maximalReal_and_all_embed hN hs₂
    obtain ⟨emb₁₂⟩ := hall₂ (e 𝒪₁)
    obtain ⟨emb₂₁⟩ := hall₁ (e.symm 𝒪₂)
    have hfin₁ : Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S₁ 𝒪₁.1}) = 1 :=
      finrank_eq_one_of_algHom_coprime_cyclotomic (by omega) (by omega) hcop emb₁₁
        (emb₁₂.comp (he 𝒪₁).toAlgHom)
    let iso₂ : (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S₂ 𝒪₂.1}) ≃ₐ[ℚ]
        (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S₁ (e.symm 𝒪₂).1}) :=
      (Ideal.quotientEquivAlgOfEq ℚ (by rw [e.apply_symm_apply])).trans (he (e.symm 𝒪₂)).symm
    have hfin₂ : Module.finrank ℚ (ℚ[X] ⧸ Ideal.span {orbitMinpoly ℚ (ZMod N) S₂ 𝒪₂.1}) = 1 :=
      finrank_eq_one_of_algHom_coprime_cyclotomic (by omega) (by omega) hcop.symm emb₂₂
        (emb₂₁.comp iso₂.toAlgHom)
    have htot₁_eq : N₁.totient / 2 = 1 := hdeg₁.symm.trans hfin₁
    have htot₂_eq : N₂.totient / 2 = 1 := hdeg₂.symm.trans hfin₂
    have hle₆₁ : N₁ ≤ 6 := totient_le_three_imp_le_six (by omega)
    have hle₆₂ : N₂ ≤ 6 := totient_le_three_imp_le_six (by omega)
    have h5t : Nat.totient 5 / 2 = 2 := by decide
    interval_cases N₁ <;> interval_cases N₂ <;> simp_all
  have hd_eq : d₁ = d₂ := by
    have h1 : d₁ * N₁ = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    have h2 : d₂ * N₂ = N := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    rw [hN₁_eq_N₂] at h1
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < N₂) (h1.trans h2.symm)
  refine ⟨hd_eq, ?_⟩
  set d := d₁
  set N' := N₁
  set q₁ := s₁.val / d
  set q₂ := s₂.val / d
  have hs₁_eq : s₁.val = d * q₁ := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hs₂_eq : s₂.val = d * q₂ := by
    have : d ∣ s₂.val := hd_eq ▸ Nat.gcd_dvd_left _ _
    exact (Nat.mul_div_cancel' this).symm
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  have hcop₁ : Nat.Coprime q₁ N' := Nat.coprime_div_gcd_div_gcd hd_pos
  have hd₂_pos : 0 < Nat.gcd s₂.val N := Nat.gcd_pos_of_pos_right _ (by omega)
  have hcop₂ : Nat.Coprime q₂ N' := by
    have h := Nat.coprime_div_gcd_div_gcd hd₂_pos
    change Nat.Coprime (s₂.val / d₂) N₂ at h
    rwa [← hd_eq, ← hN₁_eq_N₂] at h
  have hN'_pos : (0 : ℤ) < N' := by positivity
  let a₀ : ℕ := Int.toNat ((Nat.gcdA q₁ N') % (N' : ℤ))
  have ha₀_int : (a₀ : ℤ) = (Nat.gcdA q₁ N') % (N' : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN'_pos.ne')
  let u₀ : ℕ := (q₂ * a₀) % N'
  have hu₀_cop : Nat.Coprime u₀ N' := by
    have ha_cop : Nat.Coprime a₀ N' := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hbez : (q₁ : ℤ) * Nat.gcdA q₁ N' + (N' : ℤ) * Nat.gcdB q₁ N' = 1 := by
        have hg := Nat.gcd_eq_gcd_ab q₁ N'
        rw [hcop₁] at hg
        exact_mod_cast hg.symm
      refine Nat.dvd_antisymm ?_ (Nat.one_dvd _)
      set g := Nat.gcd a₀ N'
      have hg1 : (g : ℤ) ∣ a₀ := Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)
      have hg2 : (g : ℤ) ∣ (N' : ℤ) := Int.ofNat_dvd.mpr (Nat.gcd_dvd_right _ _)
      have hg_a : (g : ℤ) ∣ Nat.gcdA q₁ N' := by
        have hmod := Int.mul_ediv_add_emod (Nat.gcdA q₁ N') (N' : ℤ)
        rw [← ha₀_int] at hmod
        rw [← hmod]
        exact dvd_add (dvd_mul_of_dvd_left hg2 _) hg1
      have hg_one : (g : ℤ) ∣ 1 := by
        rw [← hbez]
        exact dvd_add (dvd_mul_of_dvd_right hg_a _) (dvd_mul_of_dvd_left hg2 _)
      exact Int.ofNat_dvd.mp hg_one
    have hmul_cop : Nat.Coprime (q₂ * a₀) N' := Nat.Coprime.mul_left hcop₂ ha_cop
    rwa [Nat.coprime_iff_gcd_eq_one, ← (Nat.mod_modEq (q₂ * a₀) N').gcd_eq,
      ← Nat.coprime_iff_gcd_eq_one] at hmul_cop
  let M : ℕ := (N.primeFactors.filter (fun p ↦ ¬ p ∣ u₀)).prod id
  let u : ℕ := u₀ + N' * M
  have hu_cop : Nat.Coprime u N := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne1
    obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne1
    have hpu : p ∣ u := dvd_trans hpg (Nat.gcd_dvd_left _ _)
    have hpN : p ∣ N := dvd_trans hpg (Nat.gcd_dvd_right _ _)
    by_cases hpN' : p ∣ N'
    · have hpu₀ : p ∣ u₀ := (Nat.dvd_add_left (dvd_mul_of_dvd_left hpN' M)).mp hpu
      exact hp.not_dvd_one (hu₀_cop.gcd_eq_one ▸ Nat.dvd_gcd hpu₀ hpN')
    · by_cases hpu₀ : p ∣ u₀
      · have hpNM : p ∣ N' * M := (Nat.dvd_add_right hpu₀).mp hpu
        rcases hp.dvd_mul.mp hpNM with h1 | h2
        · exact hpN' h1
        · have hpM_not : ¬ p ∣ M := by
            intro hdvd
            obtain ⟨q, hq_mem, hpq⟩ := Prime.exists_mem_finset_dvd hp.prime hdvd
            simp only [Finset.mem_filter, Nat.mem_primeFactors] at hq_mem
            have : p = q := (Nat.prime_dvd_prime_iff_eq hp hq_mem.1.1).mp hpq
            exact hq_mem.2 (this ▸ hpu₀)
          exact hpM_not h2
      · have hp_mem : p ∈ N.primeFactors.filter (fun p ↦ ¬ p ∣ u₀) :=
          Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpN, by omega⟩, hpu₀⟩
        have hpM : p ∣ M := Finset.dvd_prod_of_mem id hp_mem
        have hpu₀' : p ∣ u₀ := (Nat.dvd_add_left (dvd_mul_of_dvd_right hpM N')).mp hpu
        exact hpu₀ hpu₀'
  have huq : (u * q₁) % N' = q₂ % N' :=
    mul_mod_of_modEq_gcdA hcop₁
      ((show (u : ℤ) ≡ (u₀ : ℤ) [ZMOD (N' : ℤ)] by
          dsimp [u]; rw [Int.ModEq, Int.add_mul_emod_self_left]).trans
        ((show (u₀ : ℤ) ≡ (q₂ : ℤ) * (a₀ : ℤ) [ZMOD (N' : ℤ)] by
            dsimp [u₀]; exact Int.mod_modEq _ _).trans
          ((ha₀_int ▸ Int.mod_modEq _ _).mul_left (q₂ : ℤ))))
  have hus₁ : (u : ZMod N) * s₁ = s₂ := by
    rw [← ZMod.natCast_zmod_val s₁, ← ZMod.natCast_zmod_val s₂, ← Nat.cast_mul,
      ZMod.natCast_eq_natCast_iff]
    rw [hs₁_eq, hs₂_eq, ← mul_assoc, mul_comm u d, mul_assoc]
    have hN_eq : N = d * N' := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
    rw [hN_eq]
    exact Nat.ModEq.mul_left' d (show u * q₁ ≡ q₂ [MOD N'] from huq)
  let uUnit : (ZMod N)ˣ := ZMod.unitOfCoprime u hu_cop
  have huUnit_coe : (uUnit : ZMod N) = (u : ZMod N) := ZMod.coe_unitOfCoprime u hu_cop
  have hS₁_set_sym : IsSymmetricConnectionSet ({s₁, -s₁} : Set (ZMod N)) := hS₁_coe ▸ hS₁_sym
  have hS₂_set_sym : IsSymmetricConnectionSet ({s₂, -s₂} : Set (ZMod N)) := hS₂_coe ▸ hS₂_sym
  refine ⟨
    { toFun := fun x ↦ (uUnit : ZMod N) * x
      invFun := fun y ↦ (uUnit⁻¹ : (ZMod N)ˣ) * y
      left_inv := fun x ↦ by simp [← mul_assoc]
      right_inv := fun y ↦ by simp [← mul_assoc]
      map_rel_iff' := fun {x y} ↦ by
        rw [addCayley_adj_iff_sub_mem hS₁_set_sym, addCayley_adj_iff_sub_mem hS₂_set_sym]
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Equiv.coe_fn_mk]
        have hsub : (uUnit : ZMod N) * y - (uUnit : ZMod N) * x = (uUnit : ZMod N) * (y - x) := by
          ring
        have hu_inj : ∀ a b : ZMod N, (uUnit : ZMod N) * a = (uUnit : ZMod N) * b → a = b := by
          intro a b hab
          simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
            using congrArg (fun z : ZMod N ↦ (uUnit⁻¹ : (ZMod N)ˣ) * z) hab
        rw [hsub]
        constructor
        · rintro (h | h)
          · exact Or.inl (hu_inj _ _ (h.trans (by rw [huUnit_coe, hus₁])))
          · exact Or.inr (hu_inj _ _ (h.trans (by rw [mul_neg, huUnit_coe, hus₁])))
        · rintro (h | h)
          · exact Or.inl (by rw [h, huUnit_coe, hus₁])
          · exact Or.inr (by rw [h, mul_neg, huUnit_coe, hus₁]) }⟩

end GraphIsoInvariants

section Remark18_3_Erratum

private lemma adjMatrix_addCayley_mulVec_apply {K G : Type*} [CommRing K] [AddCommGroup G]
    [Fintype G] {S : Finset G} (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (addCayley (S : Set G)).Adj] (v : G → K) (x : G) :
    ((addCayley (S : Set G)).adjMatrix K *ᵥ v) x = ∑ s ∈ S, v (x + s) := by
  classical
  rw [adjMatrix_addCayley_eq_sum_translationMatrix K S hS, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, translationMatrix_apply, ite_mul,
    one_mul, zero_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [Finset.sum_eq_single (x + s)]
  · simp
  · intro y _ hy
    simp [hy]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

private lemma zmod6_primitive_root_identities {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 6) :
    ζ ^ 2 = ζ - 1 ∧ ζ ^ 3 = -1 ∧ ζ ^ 4 = -ζ ∧ ζ ^ 5 = 1 - ζ ∧ ζ ^ 6 = 1 := by
  have h6 : ζ ^ 6 = 1 := hζ.pow_eq_one
  have hsq3 : (ζ ^ 3) ^ 2 = 1 := by
    calc (ζ ^ 3) ^ 2 = ζ ^ 6 := by ring
      _ = 1 := h6
  have h3_ne : ζ ^ 3 ≠ 1 := hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide)
  have h3 : ζ ^ 3 = -1 := (sq_eq_one_iff.mp hsq3).resolve_left h3_ne
  have hζ_ne_neg1 : ζ + 1 ≠ 0 := by
    intro h
    have hζ_eq : ζ = -1 := eq_neg_of_add_eq_zero_left h
    have h2 : ζ ^ 2 = 1 := by rw [hζ_eq]; ring
    exact hζ.pow_ne_one_of_pos_of_lt (by decide) (by decide) h2
  have hmul : (ζ + 1) * (ζ ^ 2 - ζ + 1) = 0 := by
    calc (ζ + 1) * (ζ ^ 2 - ζ + 1) = ζ ^ 3 + 1 := by ring
      _ = 0 := by rw [h3]; ring
  have hquad : ζ ^ 2 - ζ + 1 = 0 := (mul_eq_zero.mp hmul).resolve_left hζ_ne_neg1
  have h2 : ζ ^ 2 = ζ - 1 := by linear_combination hquad
  have h4 : ζ ^ 4 = -ζ := by
    calc ζ ^ 4 = ζ ^ 3 * ζ := by ring
      _ = -ζ := by rw [h3]; ring
  have h5 : ζ ^ 5 = 1 - ζ := by
    calc ζ ^ 5 = ζ ^ 3 * ζ ^ 2 := by ring
      _ = 1 - ζ := by rw [h3, h2]; ring
  exact ⟨h2, h3, h4, h5, h6⟩

private noncomputable def spectralAlgebraEquivFinFunOfMinpoly {V : Type*} [Fintype V]
    [DecidableEq V] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] {k : ℕ} (r : Fin k → ℚ)
    (hr : Function.Injective r)
    (hmin : minpoly ℚ (Γ.adjMatrix ℚ) = ∏ i : Fin k, (X - C (r i))) :
    spectralAlgebra ℚ Γ ≃ₐ[ℚ] (Fin k → ℚ) :=
  let f : Fin k → ℚ[X] := fun i ↦ X - C (r i)
  have hcop : Pairwise (Function.onFun IsCoprime f) := Polynomial.pairwise_coprime_X_sub_C hr
  (spectralAlgebraEquivQuotientMinpoly ℚ Γ).trans
    ((Ideal.quotientEquivAlgOfEq ℚ (by rw [hmin])).trans
      ((quotientSpanProdEquivPiQuotient ℚ f hcop).trans
        (AlgEquiv.piCongrRight fun i ↦ quotientSpanXSubCAlgEquiv ℚ (r i))))

private lemma aeval_X_sub_C_mulVec_eq_zero_iff {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℚ) (c : ℚ) (v : V → ℚ) :
    (Polynomial.aeval A (X - C c)) *ᵥ v = 0 ↔ ∀ x, (A *ᵥ v) x = c * v x := by
  simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one,
    Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, funext_iff,
    Pi.smul_apply, smul_eq_mul, sub_eq_zero]

/-- Graph isomorphism between the complete bipartite graph $K_{3,3}$ and
$\mathrm{Cay}(\mathbb{Z}/6\mathbb{Z}, \{1, 3, 5\})$. -/
theorem K33_iso_cayley_ZMod6 :
    Nonempty (completeBipartiteGraph (Fin 3) (Fin 3) ≃g
      addCayley ({(1 : ZMod 6), 3, 5} : Set (ZMod 6))) := by
  refine ⟨
    { toFun := fun x ↦ match x with
        | Sum.inl a => (2 * a.val : ZMod 6)
        | Sum.inr b => (2 * b.val + 1 : ZMod 6)
      invFun := fun y ↦
        if y.val % 2 = 0 then Sum.inl ⟨y.val / 2 % 3, Nat.mod_lt _ (by decide)⟩
        else Sum.inr ⟨y.val / 2 % 3, Nat.mod_lt _ (by decide)⟩
      left_inv := fun x ↦ by
        rcases x with a | b
        · fin_cases a <;> decide
        · fin_cases b <;> decide
      right_inv := fun y ↦ by
        fin_cases y <;> (apply ZMod.val_injective 6; decide)
      map_rel_iff' := fun {x y} ↦ by
        simp only [completeBipartiteGraph_adj, addCayley_adj, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        rcases x with a | a <;> rcases y with b | b <;> fin_cases a <;> fin_cases b <;> decide }⟩

/-- Source Erratum 3 (Remark 18.3, `Spec_Clay.tex:1493–1499`): refutes the paper's claim that
$K_{3,3}$ and $C_6$ share spectrum $\{-2, -1, -1, 1, 1, 2\}$ and spectral algebra $\mathbb{Q}^4$.
In fact $K_{3,3} \cong \mathrm{Cay}(\mathbb{Z}/6\mathbb{Z}, \{1, 3, 5\})$ has minimal polynomial
$X^3 - 9X = X(X - 3)(X + 3)$ and spectral algebra $\mathbb{Q}^3$ (not $\mathbb{Q}^4$), whereas
$C_6 = \mathrm{Cay}(\mathbb{Z}/6\mathbb{Z}, \{1, -1\})$ has spectral algebra $\mathbb{Q}^4$. -/
theorem erratum_remark_18_3_K33_false :
    let K33 := completeBipartiteGraph (Fin 3) (Fin 3)
    let : DecidableRel K33.Adj := Classical.decRel _
    minpoly ℚ (K33.adjMatrix ℚ) = X ^ 3 - 9 * X ∧
    minpoly ℚ (K33.adjMatrix ℚ) = X * (X - 3) * (X + 3) ∧
    Module.finrank ℚ (spectralAlgebra ℚ K33) = 3 ∧
    Nonempty (spectralAlgebra ℚ K33 ≃ₐ[ℚ] (Fin 3 → ℚ)) ∧
    IsEmpty (spectralAlgebra ℚ K33 ≃ₐ[ℚ] (Fin 4 → ℚ)) ∧
    Module.finrank ℚ (spectralAlgebra ℚ (addCayley ({(1 : ZMod 6), -1} : Set (ZMod 6)))) = 4 ∧
    Nonempty (spectralAlgebra ℚ (addCayley ({(1 : ZMod 6), -1} : Set (ZMod 6))) ≃ₐ[ℚ]
      (Fin 4 → ℚ)) := by
  classical
  intro K33
  let : DecidableRel K33.Adj := Classical.decRel _
  obtain ⟨φ⟩ := K33_iso_cayley_ZMod6
  let S_K33 : Finset (ZMod 6) := {1, 3, 5}
  have hS_K33_coe : (S_K33 : Set (ZMod 6)) = ({(1 : ZMod 6), 3, 5} : Set (ZMod 6)) := by
    simp [S_K33]
  have hS_K33_sym : IsSymmetricConnectionSet (S_K33 : Set (ZMod 6)) :=
    isSymmetricConnectionSet_of_finset S_K33 (by decide) (by decide)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)
  have hζ : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
  obtain ⟨h2, h3, h4, h5, h6⟩ := zmod6_primitive_root_identities hζ
  have hmod (m : ℕ) : ζ ^ m = ζ ^ (m % 6) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq m 6).symm h6
  let r_K33 : Fin 3 → ℚ := fun i ↦ match i with | 0 => 3 | 1 => 0 | 2 => -3
  let f_K33 : Fin 3 → ℚ[X] := fun i ↦ X - C (r_K33 i)
  have hr_K33 : Function.Injective r_K33 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [r_K33] at hij; norm_num at hij)
  have hprod_K33 : (∏ i : Fin 3, f_K33 i) = X ^ 3 - 9 * X := by
    dsimp [f_K33, r_K33]
    simp only [Fin.prod_univ_three, map_zero, map_neg, map_ofNat]
    ring
  have hprod_K33' : (∏ i : Fin 3, f_K33 i) = X * (X - 3) * (X + 3) := by
    dsimp [f_K33, r_K33]
    simp only [Fin.prod_univ_three, map_zero, map_neg, map_ofNat]
    ring
  have haev_K33 : Polynomial.aeval ((addCayley (S_K33 : Set (ZMod 6))).adjMatrix ℚ)
      (∏ i : Fin 3, f_K33 i) = 0 := by
    refine aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum hS_K33_sym _ fun ψ ↦ ?_
    obtain ⟨k, rfl⟩ := zmodAddChar_surjective hζ ψ
    rw [hprod_K33]
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_mul, Polynomial.eval_ofNat]
    have hcs : charSum S_K33 (zmodAddChar ζ hζ k) =
        ζ ^ ((k.val * 1) % 6) + ζ ^ ((k.val * 3) % 6) + ζ ^ ((k.val * 5) % 6) := by
      rw [charSum_def]
      have h13 : (1 : ZMod 6) ∉ ({3, 5} : Finset (ZMod 6)) := by decide
      have h35 : (3 : ZMod 6) ∉ ({5} : Finset (ZMod 6)) := by decide
      simp only [S_K33, Finset.sum_insert h13, Finset.sum_insert h35, Finset.sum_singleton,
        zmodAddChar_apply]
      rw [show (1 : ZMod 6).val = 1 from rfl, show (3 : ZMod 6).val = 3 from rfl,
        show (5 : ZMod 6).val = 5 from rfl, add_assoc,
        hmod (k.val * 1), hmod (k.val * 3), hmod (k.val * 5)]
    have hcs_val : charSum S_K33 (zmodAddChar ζ hζ k) = 3 ∨
        charSum S_K33 (zmodAddChar ζ hζ k) = 0 ∨
        charSum S_K33 (zmodAddChar ζ hζ k) = -3 := by
      rw [hcs]
      have hk : k.val < 6 := k.val_lt
      interval_cases k.val
      · left; norm_num
      · right; left; norm_num [h3, h5]; ring
      · right; left; norm_num [h2, h4]
      · right; right; norm_num [h3]
      · right; left; norm_num [h2, h4]
      · right; left; norm_num [h3, h5]; ring
    rcases hcs_val with h | h | h <;> rw [h] <;> ring
  let v_K33 : Fin 3 → ZMod 6 → ℚ := fun i x ↦ match i, x.val with
    | 0, _ => 1
    | 1, 0 => 1 | 1, 2 => -1 | 1, _ => 0
    | 2, 0 | 2, 2 | 2, 4 => 1 | 2, _ => -1
  have hmulVec_K33 : ∀ (v : ZMod 6 → ℚ) (x : ZMod 6),
      ((addCayley (S_K33 : Set (ZMod 6))).adjMatrix ℚ *ᵥ v) x =
        v (x + 1) + v (x + 3) + v (x + 5) := by
    intro v x
    rw [adjMatrix_addCayley_mulVec_apply hS_K33_sym v x]
    dsimp only [S_K33]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hmin_cay : minpoly ℚ ((addCayley (S_K33 : Set (ZMod 6))).adjMatrix ℚ) =
      ∏ i : Fin 3, f_K33 i :=
    minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec _ f_K33 v_K33
      (fun i ↦ Polynomial.monic_X_sub_C (r_K33 i))
      (fun i ↦ Polynomial.irreducible_X_sub_C (r_K33 i))
      (fun _ _ hij heq ↦ hij (hr_K33 (Polynomial.C_inj.mp (sub_right_inj.mp heq))))
      haev_K33
      (fun i ↦ by
        fin_cases i <;>
        · refine ⟨fun h ↦ by simpa [v_K33, ZMod.val_zero] using congrFun h 0,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ ?_⟩
          rw [hmulVec_K33]; dsimp [r_K33, v_K33]
          have hx := x.val_lt
          try simp only [ZMod.val_add, show (1 : ZMod 6).val = 1 from rfl,
            show (3 : ZMod 6).val = 3 from rfl, show (5 : ZMod 6).val = 5 from rfl]
          interval_cases x.val <;> norm_num)
  have hA_K33_eq : (addCayley (S_K33 : Set (ZMod 6))).adjMatrix ℚ =
      (addCayley ({(1 : ZMod 6), 3, 5} : Set (ZMod 6))).adjMatrix ℚ :=
    adjMatrix_eq_of_addCayley_set_eq hS_K33_coe
  have hmin_K33 : minpoly ℚ (K33.adjMatrix ℚ) = ∏ i : Fin 3, f_K33 i := by
    rw [minpoly_adjMatrix_eq_of_simpleGraphIso ℚ φ, ← hA_K33_eq, hmin_cay]
  let e_K33 : spectralAlgebra ℚ K33 ≃ₐ[ℚ] (Fin 3 → ℚ) :=
    spectralAlgebraEquivFinFunOfMinpoly K33 r_K33 hr_K33 hmin_K33
  have hfin_K33 : Module.finrank ℚ (spectralAlgebra ℚ K33) = 3 := by
    rw [e_K33.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hempty_K33 : IsEmpty (spectralAlgebra ℚ K33 ≃ₐ[ℚ] (Fin 4 → ℚ)) := ⟨fun e4 ↦ by
    have h1 := e4.toLinearEquiv.finrank_eq
    rw [hfin_K33, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1; omega⟩
  let S_C6 : Finset (ZMod 6) := {1, -1}
  have hS_C6_coe : (S_C6 : Set (ZMod 6)) = ({(1 : ZMod 6), -1} : Set (ZMod 6)) := by simp [S_C6]
  have hS_C6_sym : IsSymmetricConnectionSet (S_C6 : Set (ZMod 6)) :=
    isSymmetricConnectionSet_of_finset S_C6 (by decide) (by decide)
  let r_C6 : Fin 4 → ℚ := fun i ↦ match i with | 0 => 2 | 1 => 1 | 2 => -1 | 3 => -2
  let f_C6 : Fin 4 → ℚ[X] := fun i ↦ X - C (r_C6 i)
  have hr_C6 : Function.Injective r_C6 := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [r_C6] at hij; norm_num at hij)
  have hprod_C6 : (∏ i : Fin 4, f_C6 i) = (X - 2) * (X - 1) * (X + 1) * (X + 2) := by
    dsimp [f_C6, r_C6]; simp only [Fin.prod_univ_four, map_neg, map_one, map_ofNat]; ring
  have haev_C6 : Polynomial.aeval ((addCayley (S_C6 : Set (ZMod 6))).adjMatrix ℚ)
      (∏ i : Fin 4, f_C6 i) = 0 := by
    refine aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum hS_C6_sym _ fun ψ ↦ ?_
    obtain ⟨k, rfl⟩ := zmodAddChar_surjective hζ ψ
    rw [hprod_C6]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    have hcs : charSum S_C6 (zmodAddChar ζ hζ k) =
        ζ ^ ((k.val * 1) % 6) + ζ ^ ((k.val * 5) % 6) := by
      rw [charSum_def]
      have h15 : (1 : ZMod 6) ∉ ({-1} : Finset (ZMod 6)) := by decide
      simp only [S_C6, Finset.sum_insert h15, Finset.sum_singleton, zmodAddChar_apply]
      rw [show (1 : ZMod 6).val = 1 from rfl, show (-1 : ZMod 6).val = 5 from rfl,
        hmod (k.val * 1), hmod (k.val * 5)]
    have hcs_val : charSum S_C6 (zmodAddChar ζ hζ k) = 2 ∨
        charSum S_C6 (zmodAddChar ζ hζ k) = 1 ∨
        charSum S_C6 (zmodAddChar ζ hζ k) = -1 ∨
        charSum S_C6 (zmodAddChar ζ hζ k) = -2 := by
      rw [hcs]
      have hk : k.val < 6 := k.val_lt
      interval_cases k.val
      · left; norm_num
      · right; left; norm_num [h5]
      · right; right; left; norm_num [h2, h4]; ring
      · right; right; right; norm_num [h3]
      · right; right; left; norm_num [h2, h4]; ring
      · right; left; norm_num [h5]
    rcases hcs_val with h | h | h | h <;> rw [h] <;> ring
  let v_C6 : Fin 4 → ZMod 6 → ℚ := fun i x ↦ match i, x.val with
    | 0, _ => 1
    | 1, 0 => 2 | 1, 1 | 1, 5 => 1 | 1, 2 | 1, 4 => -1 | 1, _ => -2
    | 2, 0 | 2, 3 => 2 | 2, _ => -1
    | 3, 0 | 3, 2 | 3, 4 => 1 | 3, _ => -1
  have hmulVec_C6 : ∀ (v : ZMod 6 → ℚ) (x : ZMod 6),
      ((addCayley (S_C6 : Set (ZMod 6))).adjMatrix ℚ *ᵥ v) x = v (x + 1) + v (x + (-1)) := by
    intro v x
    rw [adjMatrix_addCayley_mulVec_apply hS_C6_sym v x]
    dsimp only [S_C6]
    rw [Finset.sum_insert (by decide), Finset.sum_singleton]
  have hmin_C6 : minpoly ℚ ((addCayley (S_C6 : Set (ZMod 6))).adjMatrix ℚ) =
      ∏ i : Fin 4, f_C6 i :=
    minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec _ f_C6 v_C6
      (fun i ↦ Polynomial.monic_X_sub_C (r_C6 i))
      (fun i ↦ Polynomial.irreducible_X_sub_C (r_C6 i))
      (fun _ _ hij heq ↦ hij (hr_C6 (Polynomial.C_inj.mp (sub_right_inj.mp heq))))
      haev_C6
      (fun i ↦ by
        fin_cases i <;>
        · refine ⟨fun h ↦ by simpa [v_C6, ZMod.val_zero] using congrFun h 0,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ ?_⟩
          rw [hmulVec_C6]; dsimp [r_C6, v_C6]
          have hx := x.val_lt
          try simp only [ZMod.val_add, show (1 : ZMod 6).val = 1 from rfl,
            show (-1 : ZMod 6).val = 5 from rfl]
          interval_cases x.val <;> norm_num)
  let e_C6 : spectralAlgebra ℚ (addCayley ({(1 : ZMod 6), -1} : Set (ZMod 6))) ≃ₐ[ℚ]
      (Fin 4 → ℚ) :=
    (spectralAlgebraEquivOfAddCayleyEq ℚ hS_C6_coe).symm.trans
      (spectralAlgebraEquivFinFunOfMinpoly (addCayley (S_C6 : Set (ZMod 6))) r_C6 hr_C6 hmin_C6)
  have hfin_C6 :
      Module.finrank ℚ (spectralAlgebra ℚ (addCayley ({(1 : ZMod 6), -1} : Set (ZMod 6)))) =
        4 := by
    rw [e_C6.toLinearEquiv.finrank_eq, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  exact ⟨hmin_K33.trans hprod_K33, hmin_K33.trans hprod_K33', hfin_K33, ⟨e_K33⟩, hempty_K33,
    hfin_C6, ⟨e_C6⟩⟩

/-- Sharp repair for Remark 18.3 (`Spec_Clay.tex:1493–1499`): on $\mathbb{Z}/6\mathbb{Z}$, the
2-regular cycle $S_1 = \{1, -1\}$ and the 3-regular prism $S_2 = \{2, -2, 3\}$ are non-isomorphic
Cayley graphs (their vertex degrees $2$ and $3$ differ) while both have rational spectral algebra
isomorphic to $\mathbb{Q}^4$. -/
theorem remark_18_3_non_isomorphic_same_type :
    let S₁ : Finset (ZMod 6) := {1, -1}
    let S₂ : Finset (ZMod 6) := {2, -2, 3}
    IsEmpty (addCayley (S₁ : Set (ZMod 6)) ≃g addCayley (S₂ : Set (ZMod 6))) ∧
    Nonempty (spectralAlgebra ℚ (addCayley (S₁ : Set (ZMod 6))) ≃ₐ[ℚ] (Fin 4 → ℚ)) ∧
    Nonempty (spectralAlgebra ℚ (addCayley (S₂ : Set (ZMod 6))) ≃ₐ[ℚ] (Fin 4 → ℚ)) := by
  intro S₁ S₂
  have hS₁_sym : IsSymmetricConnectionSet (S₁ : Set (ZMod 6)) :=
    isSymmetricConnectionSet_of_finset S₁ (by decide) (by decide)
  have hS₂_sym : IsSymmetricConnectionSet (S₂ : Set (ZMod 6)) :=
    isSymmetricConnectionSet_of_finset S₂ (by decide) (by decide)
  have hempty : IsEmpty (addCayley (S₁ : Set (ZMod 6)) ≃g addCayley (S₂ : Set (ZMod 6))) := by
    refine ⟨fun φ ↦ ?_⟩
    have hdeg1 : (addCayley (S₁ : Set (ZMod 6))).degree 0 = S₁.card :=
      (isRegularOfDegree_addCayley S₁ hS₁_sym).degree_eq 0
    have hdeg2 : (addCayley (S₂ : Set (ZMod 6))).degree (φ 0) = S₂.card :=
      (isRegularOfDegree_addCayley S₂ hS₂_sym).degree_eq (φ 0)
    have hdeg_iso : (addCayley (S₂ : Set (ZMod 6))).degree (φ 0) =
        (addCayley (S₁ : Set (ZMod 6))).degree 0 := φ.degree_eq 0
    have hc1 : S₁.card = 2 := by decide
    have hc2 : S₂.card = 3 := by decide
    omega
  obtain ⟨e_C6⟩ := erratum_remark_18_3_K33_false.2.2.2.2.2.2
  have hS₁_coe : (S₁ : Set (ZMod 6)) = ({(1 : ZMod 6), -1} : Set (ZMod 6)) := by simp [S₁]
  have hC6 : Nonempty (spectralAlgebra ℚ (addCayley (S₁ : Set (ZMod 6))) ≃ₐ[ℚ] (Fin 4 → ℚ)) :=
    ⟨(spectralAlgebraEquivOfAddCayleyEq ℚ hS₁_coe).trans e_C6⟩
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / 6)
  have hζ : IsPrimitiveRoot ζ 6 := Complex.isPrimitiveRoot_exp 6 (by decide)
  obtain ⟨h2, h3, h4, h5, h6⟩ := zmod6_primitive_root_identities hζ
  have hmod (m : ℕ) : ζ ^ m = ζ ^ (m % 6) :=
    pow_eq_pow_of_modEq (Nat.mod_modEq m 6).symm h6
  let r₂ : Fin 4 → ℚ := fun i ↦ match i with | 0 => 3 | 1 => 1 | 2 => 0 | 3 => -2
  let f₂ : Fin 4 → ℚ[X] := fun i ↦ X - C (r₂ i)
  have hr₂ : Function.Injective r₂ := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> first | rfl | (dsimp [r₂] at hij; norm_num at hij)
  have hprod₂ : (∏ i : Fin 4, f₂ i) = (X - 3) * (X - 1) * X * (X + 2) := by
    dsimp [f₂, r₂]
    simp only [Fin.prod_univ_four, map_zero, map_neg, map_one, map_ofNat]; ring
  have haev₂ : Polynomial.aeval ((addCayley (S₂ : Set (ZMod 6))).adjMatrix ℚ)
      (∏ i : Fin 4, f₂ i) = 0 := by
    refine aeval_addCayley_adjMatrix_rat_eq_zero_of_forall_charSum hS₂_sym _ fun ψ ↦ ?_
    obtain ⟨k, rfl⟩ := zmodAddChar_surjective hζ ψ
    rw [hprod₂]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_X,
      Polynomial.map_ofNat, Polynomial.map_one, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    have hcs : charSum S₂ (zmodAddChar ζ hζ k) =
        ζ ^ ((k.val * 2) % 6) + ζ ^ ((k.val * 4) % 6) + ζ ^ ((k.val * 3) % 6) := by
      rw [charSum_def]
      have h2m2 : (2 : ZMod 6) ∉ ({-2, 3} : Finset (ZMod 6)) := by decide
      have hm23 : (-2 : ZMod 6) ∉ ({3} : Finset (ZMod 6)) := by decide
      simp only [S₂, Finset.sum_insert h2m2, Finset.sum_insert hm23, Finset.sum_singleton,
        zmodAddChar_apply]
      rw [show (2 : ZMod 6).val = 2 from rfl, show (-2 : ZMod 6).val = 4 from rfl,
        show (3 : ZMod 6).val = 3 from rfl, add_assoc,
        hmod (k.val * 2), hmod (k.val * 4), hmod (k.val * 3)]
    have hcs_val : charSum S₂ (zmodAddChar ζ hζ k) = 3 ∨
        charSum S₂ (zmodAddChar ζ hζ k) = 1 ∨
        charSum S₂ (zmodAddChar ζ hζ k) = 0 ∨
        charSum S₂ (zmodAddChar ζ hζ k) = -2 := by
      rw [hcs]
      have hk : k.val < 6 := k.val_lt
      interval_cases k.val
      · left; norm_num
      · right; right; right; norm_num [h2, h3, h4]; ring
      · right; right; left; norm_num [h2, h4]; ring
      · right; left; norm_num [h3]
      · right; right; left; norm_num [h2, h4]; ring
      · right; right; right; norm_num [h2, h3, h4]; ring
    rcases hcs_val with h | h | h | h <;> rw [h] <;> ring
  let v₂ : Fin 4 → ZMod 6 → ℚ := fun i x ↦ match i, x.val with
    | 0, _ => 1
    | 1, 0 | 1, 2 | 1, 4 => 1 | 1, _ => -1
    | 2, 0 | 2, 3 => 2 | 2, _ => -1
    | 3, 0 | 3, 1 => 1 | 3, 3 | 3, 4 => -1 | 3, _ => 0
  have hmulVec₂ : ∀ (v : ZMod 6 → ℚ) (x : ZMod 6),
      ((addCayley (S₂ : Set (ZMod 6))).adjMatrix ℚ *ᵥ v) x =
        v (x + 2) + v (x + (-2)) + v (x + 3) := by
    intro v x
    rw [adjMatrix_addCayley_mulVec_apply hS₂_sym v x]
    dsimp only [S₂]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    ring
  have hmin₂ : minpoly ℚ ((addCayley (S₂ : Set (ZMod 6))).adjMatrix ℚ) =
      ∏ i : Fin 4, f₂ i :=
    minpoly_eq_prod_of_aeval_eq_zero_of_annihilates_vec _ f₂ v₂
      (fun i ↦ Polynomial.monic_X_sub_C (r₂ i))
      (fun i ↦ Polynomial.irreducible_X_sub_C (r₂ i))
      (fun _ _ hij heq ↦ hij (hr₂ (Polynomial.C_inj.mp (sub_right_inj.mp heq))))
      haev₂
      (fun i ↦ by
        fin_cases i <;>
        · refine ⟨fun h ↦ by simpa [v₂, ZMod.val_zero] using congrFun h 0,
            (aeval_X_sub_C_mulVec_eq_zero_iff _ _ _).mpr fun x ↦ ?_⟩
          rw [hmulVec₂]; dsimp [r₂, v₂]
          have hx := x.val_lt
          try simp only [ZMod.val_add, show (2 : ZMod 6).val = 2 from rfl,
            show (-2 : ZMod 6).val = 4 from rfl, show (3 : ZMod 6).val = 3 from rfl]
          interval_cases x.val <;> norm_num)
  let e₂ : spectralAlgebra ℚ (addCayley (S₂ : Set (ZMod 6))) ≃ₐ[ℚ] (Fin 4 → ℚ) :=
    spectralAlgebraEquivFinFunOfMinpoly (addCayley (S₂ : Set (ZMod 6))) r₂ hr₂ hmin₂
  exact ⟨hempty, hC6, ⟨e₂⟩⟩

end Remark18_3_Erratum

end Papers.arxiv_2609_09222
