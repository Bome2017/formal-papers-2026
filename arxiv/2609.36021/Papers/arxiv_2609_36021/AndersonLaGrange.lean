module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ganesh S. Kadu, Vishnu Tanpure, "Zero
   divisors of Gorenstein Rings", arXiv:2609.36021, https://arxiv.org/abs/2609.36021v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.Rat
public import Papers.arxiv_2609_36021.ArtinianProduct
public import Papers.arxiv_2609_36021.CompressedGraphs
public import Papers.arxiv_2609_36021.SingletonClassification

import Mathlib.Algebra.Field.ZMod
import Papers.arxiv_2609_36021.CompressedDominationCount
import Papers.arxiv_2609_36021.CoreStructure

/-!
# Finiteness Reduction and the Anderson–LaGrange Classification for Artinian Rings

This module completes the answer to the question of Anderson and LaGrange for commutative Artinian
rings under standard Lean axioms, characterizing when the zero-divisor graph $\Gamma(R)$ is
isomorphic as an abstract graph to its compressed zero-divisor graph $\Gamma_E(R)$:

1. **Finite-compression bridge**: whenever $V(\Gamma_E(R))$ (`CompressedVertex R`) is finite, any
   abstract graph isomorphism $\Gamma(R) \simeq_g \Gamma_E(R)$ forces $V(\Gamma(R))$ to be finite of
   the same cardinality, making the surjective natural compression map
   $\eta : \Gamma(R) \to \Gamma_E(R)$ (`toCompressedVertex R`) injective and hence a graph
   isomorphism. For finite nontrivial non-field commutative rings, this yields the graph-isomorphism
   form of the Anderson–LaGrange classification.
2. **Local-factor finiteness from core-domination counts**: for a commutative Artinian ring
   $R \cong \prod_{i=1}^k R_i \times \prod_{j=1}^m K_j$ (`SplitArtinianProd Rloc Kfld`), an
   isomorphism $\Gamma(R) \simeq_g \Gamma_E(R)$ transfers the unconditional finiteness of
   $D(\Gamma_E(R))$ to $D(\Gamma(R))$, forcing every local socle $\mathrm{Soc}(R_i)$, every residue
   field $k_i$, and every non-reduced Artinian local factor $R_i$ to be finite.
3. **Global finiteness of non-field Artinian rings with $\Gamma(R) \simeq_g \Gamma_E(R)$**: when
   every $R_i$ is finite and each field $K_j$ has only the two ideals $\{0, K_j\}$, the product $R$
   has only finitely many principal annihilator ideals, so $V(\Gamma_E(R))$ and hence $Z^*(R)$ are
   finite; when $R$ is not a field ($1 \le k \lor 2 \le m$), embedding $K_j \setminus \{0\}$ into
   $Z^*(R)$ via $\varepsilon_j c$ forces every field factor $K_j$ and therefore $R$ itself to be
   finite.
4. **Main equivalence and classification**: for a nontrivial commutative Artinian ring $R$ that is
   not a field, the equivalence (`List.TFAE`) between $\Gamma(R) \simeq_g \Gamma_E(R)$,
   `IsGraphIso` of `toCompressedVertex R`, singleton annihilator classes on
   `Ring.nonZeroZeroDivisors R`, and `IsAndersonLaGrangeArtinianRing R`
   ($R \cong \mathbb{Z}_2^n$ for some $n \ge 2$, $R \cong \mathbb{Z}_4$, or
   $R \cong \mathbb{Z}_2[X] / (X^2)$).
5. **Intended-domain benchmarks and hypothesis sharpness**: positive verification on
   $\mathbb{Z}_2^3$, $\mathbb{Z}_4$, and $\mathbb{Z}_2[X] / (X^2)$, necessity of `¬ IsField R` on
   $\mathbb{Q}$ and `[Nontrivial R]` on `PUnit`, and separation from the Gorenstein associate-graph
   property on $\mathbb{Z}_8$.

## Main declarations

* `Papers.arxiv_2609_36021.isGraphIso_toCompressedVertex_of_finite_compressedVertex_of_iso`,
  `Papers.arxiv_2609_36021.zds_annihilatorClass_subsingleton_of_finite_compressedVertex_of_iso`,
  `Papers.arxiv_2609_36021.nonempty_zeroDivisorGraph_iso_compressed_iff_of_finite`.
* `finite_localFactor_of_zeroDivisorGraph_iso_compressed_splitArtinianProd`,
  `Papers.arxiv_2609_36021.finite_localFactor_of_zeroDivisorGraph_iso_compressed`.
* `finite_compressedVertex_splitArtinianProd_of_forall_finite_localFactor`,
  `Papers.arxiv_2609_36021.finite_fieldFactor_of_finite_nonZeroZeroDivisors`,
  `Papers.arxiv_2609_36021.finite_of_nonempty_zeroDivisorGraph_iso_compressed`,
  `Papers.arxiv_2609_36021.finite_compressedVertex_of_nonempty_zeroDivisorGraph_iso_compressed`,
  `isGraphIso_toCompressedVertex_of_nonempty_zeroDivisorGraph_iso_compressed`.
* `Papers.arxiv_2609_36021.andersonLaGrange_mainB_tfae`,
  `Papers.arxiv_2609_36021.andersonLaGrange_mainB_ncard_tfae`,
  `Papers.arxiv_2609_36021.nonempty_zeroDivisorGraph_iso_compressed_iff_isAndersonLaGrange`,
  `Papers.arxiv_2609_36021.nonempty_zeroDivisorGraph_iso_compressed_iff`,
  `nonempty_zeroDivisorGraph_iso_compressed_iff_isBooleanRing_or_zmod_four_or_dualRingF2`.
* Benchmarks and sharpness: `nonempty_zeroDivisorGraph_iso_compressed_fin_three_zmod_two`,
  `nonempty_zeroDivisorGraph_iso_compressed_zmod_four`,
  `nonempty_zeroDivisorGraph_iso_compressed_dualRingF2`,
  `nonempty_zeroDivisorGraph_iso_compressed_rat_and_not_alg`,
  `nonempty_zeroDivisorGraph_iso_compressed_unit_and_not_alg`,
  `not_nonempty_zeroDivisorGraph_iso_compressed_zmod_eight`.

## Source correspondence

* Section 1, Theorem B (`\newtheorem*{theoremB}`):
  `nonempty_zeroDivisorGraph_iso_compressed_iff_isAndersonLaGrange`,
  `nonempty_zeroDivisorGraph_iso_compressed_iff`,
  `nonempty_zeroDivisorGraph_iso_compressed_iff_isBooleanRing_or_zmod_four_or_dualRingF2`.
* Section 6, Theorem 6.2:
  * Claim 1 (`R_i` is finite for `1 ≤ i ≤ k`):
    `finite_localFactor_of_zeroDivisorGraph_iso_compressed_splitArtinianProd`,
    `finite_localFactor_of_zeroDivisorGraph_iso_compressed`.
  * Claim 2 (`R` is finite):
    `finite_compressedVertex_splitArtinianProd_of_forall_finite_localFactor`,
    `finite_fieldFactor_of_finite_nonZeroZeroDivisors`,
    `finite_of_nonempty_zeroDivisorGraph_iso_compressed`.
  * Finite-compression bridge and `[ALB, Corollary 2.10]`:
    `isGraphIso_toCompressedVertex_of_finite_compressedVertex_of_iso`,
    `nonempty_zeroDivisorGraph_iso_compressed_iff_of_finite`.
  * Four-way equivalence: `andersonLaGrange_mainB_tfae`, `andersonLaGrange_mainB_ncard_tfae`.

## Formalization Notes

* In Section 6, Theorem 6.2(3), the prose states "every annihilator class of
  $R$ is a singleton", whereas Preliminaries 2.2 defines $[a]_E$ on all $a \in R$ and the proof
  cites Lemma 6.1, which restricts to $a \in Z^*(R)$. For $R = \mathbb{Z}_4$
  and $R = \mathbb{Z}_2[x] / (x^2)$, the unit class $[1]_E = R^\times$ has cardinality $2$ while
  items (1), (2), and (4) hold (`zmod_four_compressed_iso_and_unit_class_witness`,
  `dualRingF2_compressed_iso_and_unit_class_witness` in `SingletonClassification`). Restricting item
  (3) to `a : Ring.nonZeroZeroDivisors R` yields the four-way equivalence
  (`andersonLaGrange_mainB_tfae`, `andersonLaGrange_mainB_ncard_tfae`), while quantifying over all
  `a : R` characterizes $R \cong \mathbb{Z}_2^n$ ($n \ge 2$) alone
  (`forall_annihilatorClass_subsingleton_iff_exists_ringEquiv_pi_zmod_two`).
-/

public section

namespace Papers.arxiv_2609_36021

universe u

/-! ### 1. Finite-Compression Bridge -/

section FiniteCompressionBridge

/-- Whenever `CompressedVertex R` is finite, any abstract graph isomorphism
`e : SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R` forces the natural compression
map `toCompressedVertex R` itself to be a graph isomorphism. -/
theorem isGraphIso_toCompressedVertex_of_finite_compressedVertex_of_iso
    {R : Type*} [CommSemiring R] [Finite (CompressedVertex R)]
    (e : SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R) :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
      (toCompressedVertex R) := by
  have _ : Finite (Ring.nonZeroZeroDivisors R) :=
    Finite.of_equiv (CompressedVertex R) e.toEquiv.symm
  have hsurj : Function.Surjective (e.toEquiv.symm ∘ toCompressedVertex R) :=
    e.symm.surjective.comp (toCompressedVertex_surjective R)
  have hbij : Function.Bijective (e.toEquiv.symm ∘ toCompressedVertex R) :=
    Finite.surjective_iff_bijective.mp hsurj
  exact isGraphIso_toCompressedVertex_iff_injective.mpr (Function.Injective.of_comp hbij.1)

/-- Whenever `CompressedVertex R` is finite and `SimpleGraph.zeroDivisorGraph R` is isomorphic to
`compressedZeroDivisorGraph R`, every nonzero zero-divisor annihilator class of `R` is a
subsingleton. -/
theorem zds_annihilatorClass_subsingleton_of_finite_compressedVertex_of_iso
    {R : Type*} [CommSemiring R] [Finite (CompressedVertex R)]
    (hIso : Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R)) :
    ∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).Subsingleton := by
  obtain ⟨e⟩ := hIso
  exact isGraphIso_toCompressedVertex_iff_subsingleton.mp
    (isGraphIso_toCompressedVertex_of_finite_compressedVertex_of_iso e)

/-- Finite-ring Anderson–LaGrange graph-isomorphism classification: for a finite nontrivial
commutative ring `R` that is not a field, `SimpleGraph.zeroDivisorGraph R` is isomorphic to
`compressedZeroDivisorGraph R` if and only if `R` is a Boolean ring, `R ≃+* ZMod 4`, or
`R ≃+* (ZMod 2)[X] / (X^2)`. -/
theorem nonempty_zeroDivisorGraph_iso_compressed_iff_of_finite
    (R : Type u) [CommRing R] [Finite R] [Nontrivial R] (hNF : ¬ IsField R) :
    Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R) ↔
      IsBooleanRing R ∨
        Nonempty (R ≃+* ZMod 4) ∨
        Nonempty
          (R ≃+* (Polynomial (ZMod 2) ⧸
            Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})) := by
  rw [← singleton_zds_annihilatorClass_iff_of_finite R hNF]
  refine ⟨zds_annihilatorClass_subsingleton_of_finite_compressedVertex_of_iso, fun h ↦ ?_⟩
  exact ⟨(isGraphIso_toCompressedVertex_iff_subsingleton.mpr h).toIso⟩

end FiniteCompressionBridge

/-! ### 2. Local-Factor Finiteness from Core-Domination Invariance -/

section LocalFactorFiniteness

/-- On `SplitArtinianProd Rloc Kfld` with non-reduced Artinian local factors `Rloc i` and field
factors `Kfld j`, if `SimpleGraph.zeroDivisorGraph` is isomorphic to `compressedZeroDivisorGraph`,
then every local factor `Rloc i` is finite. -/
theorem finite_localFactor_of_zeroDivisorGraph_iso_compressed_splitArtinianProd
    {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ i, IsArtinianRing (Rloc i)]
    [∀ j, Field (Kfld j)] (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (hIso : Nonempty
      (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld) ≃g
        compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld)))
    (i : Fin k) : Finite (Rloc i) := by
  have hk1 : 1 ≤ k := by have := i.isLt; omega
  obtain ⟨g⟩ := hIso
  have _ : Finite (coreDominatingSet (compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld))) :=
    (finite_coreDominatingSet_compressedZeroDivisorGraph
      (SplitArtinianProd Rloc Kfld)).to_subtype
  have _ : Finite
      (coreDominatingSet (SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld))) :=
    Finite.of_equiv _ (coreDominatingSetEquivOfIso g).symm
  exact finite_localFactor_of_finite_coreDominatingSet (Kfld := Kfld) hNR (Or.inl hk1) i

/-- Given a split-product presentation `e : R ≃+* SplitArtinianProd Rloc Kfld` of a commutative
Artinian ring `R` and a graph isomorphism `SimpleGraph.zeroDivisorGraph R ≃g
compressedZeroDivisorGraph R`, every non-reduced local factor `Rloc i` is finite. -/
theorem finite_localFactor_of_zeroDivisorGraph_iso_compressed
    {R : Type u} [CommRing R] {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ i, IsArtinianRing (Rloc i)]
    [∀ j, Field (Kfld j)] (hNR : ∀ i, ¬ IsReduced (Rloc i))
    (e : R ≃+* SplitArtinianProd Rloc Kfld)
    (hIso : Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R))
    (i : Fin k) : Finite (Rloc i) := by
  obtain ⟨g⟩ := hIso
  exact finite_localFactor_of_zeroDivisorGraph_iso_compressed_splitArtinianProd (Kfld := Kfld) hNR
    ⟨e.symm.zeroDivisorGraphIso.trans (g.trans (compressedZeroDivisorGraphIso e))⟩ i

end LocalFactorFiniteness

/-! ### 3. Global Finiteness from Compressed-Graph Isomorphism -/

section GlobalFiniteness

private lemma finite_ideal_of_field (K : Type*) [Field K] : Finite (Ideal K) := by
  classical
  have hinj : Function.Injective (fun I : Ideal K ↦ decide (I = ⊤)) := by
    intro I J h
    rcases Ideal.eq_bot_or_top I with rfl | rfl <;>
      rcases Ideal.eq_bot_or_top J with rfl | rfl
    · rfl
    · simp only [bot_ne_top, decide_false, decide_true] at h
      exact absurd h Bool.false_ne_true
    · simp only [bot_ne_top, decide_false, decide_true] at h
      exact absurd h.symm Bool.false_ne_true
    · rfl
  exact Finite.of_injective _ hinj

private lemma finite_ideal_of_finite (A : Type*) [Semiring A] [Finite A] : Finite (Ideal A) :=
  Finite.of_injective (fun I : Ideal A ↦ (I : Set A)) SetLike.coe_injective

private lemma finite_compressedVertex_of_finite_annihilatorIdeals
    (A : Type*) [CommRing A]
    (hFin : Finite {I : Ideal A | ∃ x : A, I = (Ideal.span {x}).annihilator}) :
    Finite (CompressedVertex A) := by
  have _ := hFin
  let f : CompressedVertex A → {I : Ideal A | ∃ x : A, I = (Ideal.span {x}).annihilator} :=
    fun u ↦ ⟨compressedVertexAnnihilator u, by
      induction u using CompressedVertex.ind with | mk x =>
      exact ⟨x.1, by rw [compressedVertexAnnihilator_mk, elemAnnihilator_def]⟩⟩
  have hf : Function.Injective f := fun u v h ↦
    compressedVertexAnnihilator_injective A (congrArg Subtype.val h)
  exact Finite.of_injective f hf

/-- On `SplitArtinianProd Rloc Kfld`, if every local factor `Rloc i` is finite, then
`CompressedVertex (SplitArtinianProd Rloc Kfld)` is finite, even before any finiteness assumption
on the field factors `Kfld j`. -/
theorem finite_compressedVertex_splitArtinianProd_of_forall_finite_localFactor
    {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ j, Field (Kfld j)]
    (hFinLoc : ∀ i : Fin k, Finite (Rloc i)) :
    Finite (CompressedVertex (SplitArtinianProd Rloc Kfld)) := by
  have hIdeal : ∀ t : Fin k ⊕ Fin m, Finite (Ideal (Sum.elim Rloc Kfld t)) := by
    rintro (i | j)
    · have _ : Finite (Rloc i) := hFinLoc i
      exact finite_ideal_of_finite (Rloc i)
    · exact finite_ideal_of_field (Kfld j)
  have hPi : Finite (CompressedVertex (∀ t : Fin k ⊕ Fin m, Sum.elim Rloc Kfld t)) :=
    finite_compressedVertex_of_finite_annihilatorIdeals _
      (ideal_pi_finite_of_forall_finite hIdeal)
  exact Finite.of_equiv _
    (compressedZeroDivisorGraphIso
      (splitArtinianProdEquivPiSum (Rloc := Rloc) (Kfld := Kfld))).toEquiv.symm

/-- On `SplitArtinianProd Rloc Kfld` with `1 ≤ k ∨ 2 ≤ m`, if `Ring.nonZeroZeroDivisors` is finite,
then every field factor `Kfld j` is finite. -/
theorem finite_fieldFactor_of_finite_nonZeroZeroDivisors
    {k m : ℕ} {Rloc : Fin k → Type u} {Kfld : Fin m → Type u}
    [∀ i, CommRing (Rloc i)] [∀ i, IsLocalRing (Rloc i)] [∀ j, Field (Kfld j)]
    (hNF : 1 ≤ k ∨ 2 ≤ m)
    [Finite (Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld))]
    (j : Fin m) : Finite (Kfld j) := by
  classical
  let emb : {c : Kfld j // c ≠ 0} → Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld) :=
    fun c ↦ ⟨fldSingle j c.1, fldSingle_mem_nonZeroZeroDivisors hNF c.2⟩
  have hemb : Function.Injective emb := fun a b h ↦
    Subtype.ext (fldSingle_injective j (congrArg Subtype.val h))
  have _ : Finite {c : Kfld j // c ≠ 0} := Finite.of_injective emb hemb
  let optMap : Kfld j → Option {c : Kfld j // c ≠ 0} :=
    fun c ↦ if hc : c = 0 then none else some ⟨c, hc⟩
  have hopt : Function.Injective optMap := by
    intro a b h
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · exact ha.trans hb.symm
    · simp only [optMap, ha, hb, ↓reduceDIte, reduceCtorEq] at h
    · simp only [optMap, ha, hb, ↓reduceDIte, reduceCtorEq] at h
    · simp only [optMap, ha, hb, ↓reduceDIte, Option.some.injEq, Subtype.mk.injEq] at h
      exact h
  exact Finite.of_injective optMap hopt

/-- Every commutative Artinian ring `R` that is not a field and satisfies
`SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R` is finite. -/
theorem finite_of_nonempty_zeroDivisorGraph_iso_compressed
    (R : Type u) [CommRing R] [IsArtinianRing R] (hNF : ¬ IsField R)
    (hIso : Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R)) :
    Finite R := by
  by_cases hNt : Nontrivial R
  · obtain ⟨k, m, Rloc, Kfld, instCR, instLoc, instArt, instFld, hNR, ⟨e⟩⟩ :=
      exists_splitArtinianProd_ringEquiv R
    have hNtP : Nontrivial (SplitArtinianProd Rloc Kfld) := e.symm.toEquiv.nontrivial
    have hNFP : ¬ IsField (SplitArtinianProd Rloc Kfld) :=
      fun hF ↦ hNF (e.toMulEquiv.isField hF)
    have hkm : 1 ≤ k ∨ 2 ≤ m :=
      (nontrivial_and_not_isField_splitArtinianProd_iff hNR).mp ⟨hNtP, hNFP⟩
    obtain ⟨g⟩ := hIso
    let gP : SimpleGraph.zeroDivisorGraph (SplitArtinianProd Rloc Kfld) ≃g
        compressedZeroDivisorGraph (SplitArtinianProd Rloc Kfld) :=
      e.symm.zeroDivisorGraphIso.trans (g.trans (compressedZeroDivisorGraphIso e))
    have hFinLoc : ∀ i : Fin k, Finite (Rloc i) :=
      finite_localFactor_of_zeroDivisorGraph_iso_compressed_splitArtinianProd
        (Kfld := Kfld) hNR ⟨gP⟩
    have _ : ∀ i : Fin k, Finite (Rloc i) := hFinLoc
    have _ : Finite (CompressedVertex (SplitArtinianProd Rloc Kfld)) :=
      finite_compressedVertex_splitArtinianProd_of_forall_finite_localFactor hFinLoc
    have _ : Finite (Ring.nonZeroZeroDivisors (SplitArtinianProd Rloc Kfld)) :=
      Finite.of_equiv _ gP.toEquiv.symm
    have _ : ∀ j : Fin m, Finite (Kfld j) :=
      finite_fieldFactor_of_finite_nonZeroZeroDivisors (Rloc := Rloc) hkm
    have _ : Finite (SplitArtinianProd Rloc Kfld) := inferInstance
    exact Finite.of_equiv _ e.symm.toEquiv
  · have _ : Subsingleton R := not_nontrivial_iff_subsingleton.mp hNt
    exact Finite.of_subsingleton

/-- For *any* commutative Artinian ring `R` (including fields and subsingletons), the existence of a
graph isomorphism `SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R` implies that
`CompressedVertex R` is finite. -/
theorem finite_compressedVertex_of_nonempty_zeroDivisorGraph_iso_compressed
    (R : Type u) [CommRing R] [IsArtinianRing R]
    (hIso : Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R)) :
    Finite (CompressedVertex R) := by
  by_cases hF : IsField R
  · let _ : Field R := hF.toField
    exact Finite.of_subsingleton
  · have _ : Finite R := finite_of_nonempty_zeroDivisorGraph_iso_compressed R hF hIso
    exact inferInstance

/-- For *any* commutative Artinian ring `R`, if `SimpleGraph.zeroDivisorGraph R` is isomorphic to
`compressedZeroDivisorGraph R` as an abstract graph, then the natural compression map
`toCompressedVertex R` is itself a graph isomorphism. -/
theorem isGraphIso_toCompressedVertex_of_nonempty_zeroDivisorGraph_iso_compressed
    (R : Type u) [CommRing R] [IsArtinianRing R]
    (hIso : Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R)) :
    IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
      (toCompressedVertex R) := by
  have _ : Finite (CompressedVertex R) :=
    finite_compressedVertex_of_nonempty_zeroDivisorGraph_iso_compressed R hIso
  obtain ⟨e⟩ := hIso
  exact isGraphIso_toCompressedVertex_of_finite_compressedVertex_of_iso e

end GlobalFiniteness

/-! ### 4. Main Equivalence and Classification for Artinian Rings -/

section MainClassification

/-- Four-way equivalence (`List.TFAE`) for a nontrivial commutative Artinian ring `R` that is not a
field between:
1. $\Gamma(R) \simeq_g \Gamma_E(R)$ as graphs;
2. the natural compression map $\eta : \Gamma(R) \to \Gamma_E(R)$ (`toCompressedVertex R`) is a
   graph isomorphism;
3. every nonzero zero-divisor annihilator class of `R` is a subsingleton;
4. `IsAndersonLaGrangeArtinianRing R` ($R \cong \mathbb{Z}_2^n$ for some $n \ge 2$,
   $R \cong \mathbb{Z}_4$, or $R \cong \mathbb{Z}_2[X] / (X^2)$). -/
theorem andersonLaGrange_mainB_tfae
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    List.TFAE
      [ Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R),
        IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
          (toCompressedVertex R),
        ∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).Subsingleton,
        IsAndersonLaGrangeArtinianRing R ] := by
  tfae_have 1 → 2 := isGraphIso_toCompressedVertex_of_nonempty_zeroDivisorGraph_iso_compressed R
  tfae_have 2 → 1 := fun h ↦ ⟨h.toIso⟩
  tfae_have 2 ↔ 3 := isGraphIso_toCompressedVertex_iff_subsingleton
  tfae_have 3 ↔ 4 := singleton_zds_annihilatorClass_iff_isAndersonLaGrange R hNF
  tfae_finish

/-- `Set.ncard = 1` formulation of `andersonLaGrange_mainB_tfae` matching `|[a]_E| = 1` for every
`a : Ring.nonZeroZeroDivisors R`. -/
theorem andersonLaGrange_mainB_ncard_tfae
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    List.TFAE
      [ Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R),
        IsGraphIso (SimpleGraph.zeroDivisorGraph R) (compressedZeroDivisorGraph R)
          (toCompressedVertex R),
        ∀ a : Ring.nonZeroZeroDivisors R, (annihilatorClass R a.1).ncard = 1,
        IsAndersonLaGrangeArtinianRing R ] := by
  tfae_have 1 ↔ 2 := (andersonLaGrange_mainB_tfae R hNF).out 1 2
  tfae_have 2 ↔ 3 := isGraphIso_toCompressedVertex_iff_ncard_eq_one
  tfae_have 2 ↔ 4 := (andersonLaGrange_mainB_tfae R hNF).out 2 4
  tfae_finish

/-- Answer to the question of Anderson and LaGrange for commutative Artinian rings: for a
nontrivial commutative Artinian ring `R` that is not a field, `SimpleGraph.zeroDivisorGraph R` is
isomorphic to `compressedZeroDivisorGraph R` if and only if `IsAndersonLaGrangeArtinianRing R`
holds. -/
theorem nonempty_zeroDivisorGraph_iso_compressed_iff_isAndersonLaGrange
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R) ↔
      IsAndersonLaGrangeArtinianRing R :=
  (andersonLaGrange_mainB_tfae R hNF).out 1 4

/-- Expanded classification of nontrivial non-field commutative Artinian rings `R` satisfying
`SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R`: either `R ≃+* (Fin n → ZMod 2)`
for some `n ≥ 2`, `R ≃+* ZMod 4`, or `R ≃+* (ZMod 2)[X] / (X^2)`. -/
theorem nonempty_zeroDivisorGraph_iso_compressed_iff
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R) ↔
      (∃ n : ℕ, 2 ≤ n ∧ Nonempty (R ≃+* (Fin n → ZMod 2))) ∨
        Nonempty (R ≃+* ZMod 4) ∨
        Nonempty
          (R ≃+* (Polynomial (ZMod 2) ⧸
            Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})) :=
  (nonempty_zeroDivisorGraph_iso_compressed_iff_isAndersonLaGrange R hNF).trans
    isAndersonLaGrangeArtinianRing_iff

/-- Boolean-ring formulation of `nonempty_zeroDivisorGraph_iso_compressed_iff` for nontrivial
non-field commutative Artinian rings. -/
theorem nonempty_zeroDivisorGraph_iso_compressed_iff_isBooleanRing_or_zmod_four_or_dualRingF2
    (R : Type u) [CommRing R] [Nontrivial R] [IsArtinianRing R] (hNF : ¬ IsField R) :
    Nonempty (SimpleGraph.zeroDivisorGraph R ≃g compressedZeroDivisorGraph R) ↔
      IsBooleanRing R ∨
        Nonempty (R ≃+* ZMod 4) ∨
        Nonempty
          (R ≃+* (Polynomial (ZMod 2) ⧸
            Ideal.span {(Polynomial.X : Polynomial (ZMod 2)) ^ 2})) :=
  (nonempty_zeroDivisorGraph_iso_compressed_iff_isAndersonLaGrange R hNF).trans
    (isAndersonLaGrangeArtinianRing_iff_isBooleanRing_or_zmod_four_or_dualRingF2 R hNF)

end MainClassification

/-! ### 5. Intended-Domain Benchmarks and Hypothesis Sharpness -/

section BenchmarksAndSharpness

/-- Positive multi-factor witness `Fin 3 → ZMod 2` ($n = 3 \ge 2$): a nontrivial, non-local,
non-field Artinian Boolean ring whose zero-divisor graph is isomorphic to its compressed
zero-divisor graph. -/
theorem nonempty_zeroDivisorGraph_iso_compressed_fin_three_zmod_two :
    Nontrivial (Fin 3 → ZMod 2) ∧
      IsArtinianRing (Fin 3 → ZMod 2) ∧
      ¬ IsField (Fin 3 → ZMod 2) ∧
      ¬ IsLocalRing (Fin 3 → ZMod 2) ∧
      Nonempty
        (SimpleGraph.zeroDivisorGraph (Fin 3 → ZMod 2) ≃g
          compressedZeroDivisorGraph (Fin 3 → ZMod 2)) := by
  have hALG : IsAndersonLaGrangeArtinianRing (Fin 3 → ZMod 2) :=
    isAndersonLaGrangeArtinianRing_iff.mpr (Or.inl ⟨3, by decide, ⟨RingEquiv.refl _⟩⟩)
  have hNt : Nontrivial (Fin 3 → ZMod 2) := hALG.nontrivial
  have hArt : IsArtinianRing (Fin 3 → ZMod 2) := hALG.isArtinianRing
  have hNF : ¬ IsField (Fin 3 → ZMod 2) := hALG.not_isField
  have hNL : ¬ IsLocalRing (Fin 3 → ZMod 2) := by
    intro _
    let e0 : Fin 3 → ZMod 2 := ![1, 0, 0]
    have hnu1 : ¬ IsUnit e0 := fun ⟨u, hu⟩ ↦ by
      have h1 : (u.val * u.inv) 1 = (1 : Fin 3 → ZMod 2) 1 := congrFun u.val_inv 1
      rw [hu, Pi.mul_apply, Pi.one_apply] at h1
      have he01 : e0 1 = 0 := rfl
      rw [he01, zero_mul] at h1
      exact zero_ne_one h1
    have hnu2 : ¬ IsUnit (1 - e0) := fun ⟨u, hu⟩ ↦ by
      have h0 : (u.val * u.inv) 0 = (1 : Fin 3 → ZMod 2) 0 := congrFun u.val_inv 0
      rw [hu, Pi.mul_apply, Pi.one_apply] at h0
      have he00 : (1 - e0) 0 = 0 := by decide
      rw [he00, zero_mul] at h0
      exact zero_ne_one h0
    exact (IsLocalRing.isUnit_or_isUnit_one_sub_self e0).elim hnu1 hnu2
  exact ⟨hNt, hArt, hNF, hNL,
    (nonempty_zeroDivisorGraph_iso_compressed_iff_isAndersonLaGrange (Fin 3 → ZMod 2) hNF).mpr
      hALG⟩

/-- Positive local witness `ZMod 4`: its zero-divisor graph is isomorphic to its compressed
zero-divisor graph. -/
theorem nonempty_zeroDivisorGraph_iso_compressed_zmod_four :
    Nonempty (SimpleGraph.zeroDivisorGraph (ZMod 4) ≃g compressedZeroDivisorGraph (ZMod 4)) :=
  ⟨isGraphIso_toCompressedVertex_zmod_four.toIso⟩

/-- Positive local witness `DualRingF2` ($\mathbb{Z}_2[X] / (X^2)$): its zero-divisor graph is
isomorphic to its compressed zero-divisor graph. -/
theorem nonempty_zeroDivisorGraph_iso_compressed_dualRingF2 :
    Nonempty (SimpleGraph.zeroDivisorGraph DualRingF2 ≃g compressedZeroDivisorGraph DualRingF2) :=
  ⟨isGraphIso_toCompressedVertex_dualRingF2.toIso⟩

/-- Sharpness of `hNF : ¬ IsField R` on `ℚ`: `ℚ` is an infinite commutative Artinian field for
which `SimpleGraph.zeroDivisorGraph ℚ ≃g compressedZeroDivisorGraph ℚ` holds (both vertex sets are
empty), yet `ℚ` is neither finite nor in `IsAndersonLaGrangeArtinianRing`. -/
theorem nonempty_zeroDivisorGraph_iso_compressed_rat_and_not_alg :
    IsArtinianRing ℚ ∧ IsField ℚ ∧ Infinite ℚ ∧
      Nonempty (SimpleGraph.zeroDivisorGraph ℚ ≃g compressedZeroDivisorGraph ℚ) ∧
      ¬ IsAndersonLaGrangeArtinianRing ℚ := by
  have hIso : SimpleGraph.zeroDivisorGraph ℚ ≃g compressedZeroDivisorGraph ℚ :=
    { toFun := isEmptyElim
      invFun := isEmptyElim
      left_inv := isEmptyElim
      right_inv := isEmptyElim
      map_rel_iff' := fun {a} ↦ isEmptyElim a }
  exact ⟨inferInstance, Field.toIsField ℚ, inferInstance, ⟨hIso⟩,
    fun hALG ↦ hALG.not_isField (Field.toIsField ℚ)⟩

/-- Sharpness of `[Nontrivial R]` on `Unit`: the zero ring `Unit` is a commutative Artinian
non-field ring whose zero-divisor graph and compressed zero-divisor graph are isomorphic, yet
`¬ IsAndersonLaGrangeArtinianRing Unit`. -/
theorem nonempty_zeroDivisorGraph_iso_compressed_unit_and_not_alg :
    IsArtinianRing Unit ∧ ¬ IsField Unit ∧
      Nonempty (SimpleGraph.zeroDivisorGraph Unit ≃g compressedZeroDivisorGraph Unit) ∧
      ¬ IsAndersonLaGrangeArtinianRing Unit := by
  have _ : IsEmpty (Ring.nonZeroZeroDivisors Unit) :=
    ⟨fun x ↦ x.2.1 (Subsingleton.elim x.1 0)⟩
  have hIso : SimpleGraph.zeroDivisorGraph Unit ≃g compressedZeroDivisorGraph Unit :=
    { toFun := isEmptyElim
      invFun := isEmptyElim
      left_inv := isEmptyElim
      right_inv := isEmptyElim
      map_rel_iff' := fun {a} ↦ isEmptyElim a }
  refine ⟨inferInstance, fun hF ↦ ?_, ⟨hIso⟩, fun hALG ↦ ?_⟩
  · obtain ⟨x, y, hxy⟩ := hF.exists_pair_ne
    exact hxy (Subsingleton.elim x y)
  · have _ : Nontrivial Unit := hALG.nontrivial
    exact not_subsingleton Unit inferInstance

/-- Negative witness `ZMod 8`: `ZMod 8` is a nontrivial non-field Artinian Gorenstein ring (so
$\Gamma_A(\mathbb{Z}_8) \simeq_g \Gamma_E(\mathbb{Z}_8)$ holds), yet
$\Gamma(\mathbb{Z}_8) \not\simeq_g \Gamma_E(\mathbb{Z}_8)$. -/
theorem not_nonempty_zeroDivisorGraph_iso_compressed_zmod_eight :
    Nontrivial (ZMod 8) ∧ IsArtinianRing (ZMod 8) ∧ ¬ IsField (ZMod 8) ∧
      ¬ Nonempty
        (SimpleGraph.zeroDivisorGraph (ZMod 8) ≃g compressedZeroDivisorGraph (ZMod 8)) := by
  have hNt : Nontrivial (ZMod 8) := ⟨⟨0, 1, by decide⟩⟩
  have _ : Nontrivial (ZMod 8) := hNt
  have hArt : IsArtinianRing (ZMod 8) := IsArtinianRing.of_finite (ZMod 8) (ZMod 8)
  have _ : IsArtinianRing (ZMod 8) := hArt
  have hNF : ¬ IsField (ZMod 8) := by
    intro hF
    obtain ⟨u, hu⟩ := hF.mul_inv_cancel (by decide : (2 : ZMod 8) ≠ 0)
    have h0 : (4 : ZMod 8) * (2 * u) = 4 * 1 := congrArg ((4 : ZMod 8) * ·) hu
    have h42 : (4 : ZMod 8) * 2 = 0 := by decide
    rw [← mul_assoc, h42, zero_mul, mul_one] at h0
    exact absurd h0 (by decide)
  refine ⟨hNt, hArt, hNF, fun hIso ↦ ?_⟩
  have hSub : ∀ a : Ring.nonZeroZeroDivisors (ZMod 8),
      (annihilatorClass (ZMod 8) a.1).Subsingleton :=
    (andersonLaGrange_mainB_tfae (ZMod 8) hNF).out 1 3 |>.mp hIso
  have h2zd : (2 : ZMod 8) ∈ Ring.nonZeroZeroDivisors (ZMod 8) :=
    Ring.mem_nonZeroZeroDivisors_iff.mpr ⟨by decide, 4, by decide, by decide⟩
  have h6mem : (6 : ZMod 8) ∈ annihilatorClass (ZMod 8) 2 := by
    rw [mem_annihilatorClass_iff]
    have h6 : (6 : ZMod 8) = 3 * 2 := by decide
    have hu3 : IsUnit (3 : ZMod 8) := IsUnit.of_mul_eq_one 3 (by decide)
    rw [h6, elemAnnihilator_mul_of_isUnit hu3]
  have heq : (6 : ZMod 8) = 2 :=
    hSub ⟨2, h2zd⟩ h6mem (self_mem_annihilatorClass (ZMod 8) 2)
  exact absurd heq (by decide)

end BenchmarksAndSharpness

end Papers.arxiv_2609_36021
