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

public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Papers.arxiv_2609_09222.Defs

import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RepresentationTheory.Maschke

/-!
# Bose–Mesner Algebras, Group Algebras, and Integral Spectral Algebras

This module formalizes Sections 12, 19, and 22 of `arXiv:2609.09222`:

1. **Bose–Mesner algebra of the Cayley scheme (Section 12, Proposition 12.1)**: defines the
   translation matrices $P_g \in M_G(K)$ (`translationMatrix`), proves their group-law
   multiplication $P_{g_1} P_{g_2} = P_{g_1 + g_2}$ and $K$-linear independence, defines the
   Bose–Mesner algebra $\mathcal{M} = K[P_g : g \in G]$ (`boseMesnerAlgebra`), proves
   $\dim_K \mathcal{M} = |G|$ (`finrank_boseMesnerAlgebra`), shows that
   $A = \sum_{s \in S} P_s \in \mathcal{M}$ gives
   $\mathcal{A}_K(\mathrm{Cay}(G, S)) \subseteq \mathcal{M}$
   (`spectralAlgebra_le_boseMesnerAlgebra`), and verifies that the complete Cayley graph on
   $|G| \ge 3$ has minimal polynomial $(X - (|G| - 1))(X + 1)$ and $2$-dimensional spectral
   algebra strictly contained in $\mathcal{M}$.
2. **Group algebra isomorphism and proper subalgebra bound (Section 19, Propositions 19.1 &
   19.3)**: constructs the $K$-algebra isomorphism
   $K[G] \simeq_a[K] \mathcal{M}$ (`groupAlgebraToBoseMesnerAlgEquiv`), derives semisimplicity of
   $K[G]$ when $\mathrm{char}(K) \nmid |G|$ (`isSemisimpleRing_addMonoidAlgebra`), identifies $A$ as
   the image of $\sum_{s \in S} [s]$ (`adjMatrix_eq_groupAlgebra_image`), proves the sharp dimension
   upper bound $2 \dim_K \mathcal{A}_K(\mathrm{Cay}(G, S)) \le |G| + |\{g \in G : g = -g\}|$
   (`finrank_spectralAlgebra_le_half_card_add_twoTorsion`, giving
   $\dim_K \mathcal{A}_K(\mathrm{Cay}(G, S)) \le \lfloor |G|/2 \rfloor + 1$ whenever $G$ has at
   most two $2$-torsion elements, in particular for every cyclic group), and deduces strict
   inclusion $\mathcal{A}_K(\mathrm{Cay}(G, S)) \subsetneq \mathcal{M}$ for every symmetric $S$
   whenever $|G| \ge 3$ (`spectralAlgebra_lt_boseMesnerAlgebra_of_three_le_card`).
3. **Integral spectral algebra and discriminant (Section 22, Proposition 22.1 and
   Example 22.2)**: defines
   $\mathcal{A}_{\mathbb{Z}}(\mathrm{Cay}(G, S)) = \mathbb{Z}[A] \subseteq M_G(\mathbb{Z})$
   (`integralSpectralAlgebra`), proves that $\{I, A, \ldots, A^{r-1}\}$ is a $\mathbb{Z}$-basis
   of rank $r = \dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(G, S))$
   (`integralSpectralAlgebraBasis`, `finrank_integralSpectralAlgebra`), and computes the
   discriminant $\mathrm{disc}(X^3 - 4X) = 256$ for the $2$-cube $Q_2$ (`discr_minpoly_Q2`).

## Main declarations

- `Papers.arxiv_2609_09222.translationMatrix`,
  `Papers.arxiv_2609_09222.boseMesnerAlgebra`,
  `Papers.arxiv_2609_09222.adjMatrix_addCayley_eq_sum_translationMatrix`,
  `Papers.arxiv_2609_09222.spectralAlgebra_le_boseMesnerAlgebra`,
  `Papers.arxiv_2609_09222.finrank_boseMesnerAlgebra`,
  `Papers.arxiv_2609_09222.minpoly_adjMatrix_completeCayley`,
  `Papers.arxiv_2609_09222.finrank_spectralAlgebra_completeCayley`,
  `Papers.arxiv_2609_09222.spectralAlgebra_lt_boseMesnerAlgebra_completeCayley`.
- `Papers.arxiv_2609_09222.groupAlgebraToBoseMesnerAlgEquiv`,
  `Papers.arxiv_2609_09222.isSemisimpleRing_addMonoidAlgebra`,
  `Papers.arxiv_2609_09222.adjMatrix_eq_groupAlgebra_image`,
  `Papers.arxiv_2609_09222.finrank_spectralAlgebra_le_half_card_add_twoTorsion`,
  `Papers.arxiv_2609_09222.finrank_spectralAlgebra_le_half_add_one_of_twoTorsion_le_two`,
  `Papers.arxiv_2609_09222.spectralAlgebra_lt_boseMesnerAlgebra_of_three_le_card`.
- `Papers.arxiv_2609_09222.integralSpectralAlgebra`,
  `Papers.arxiv_2609_09222.integralSpectralAlgebraBasis`,
  `Papers.arxiv_2609_09222.finrank_integralSpectralAlgebra`,
  `Papers.arxiv_2609_09222.discr_minpoly_Q2`.

## Source correspondence

Corresponds to `Spec_Clay.tex` (`arXiv:2609.09222`, Sections 12, 19,
and 22):
- Section 12 (Proposition 12.1): `translationMatrix`,
  `boseMesnerAlgebra`, `adjMatrix_addCayley_eq_sum_translationMatrix`,
  `spectralAlgebra_le_boseMesnerAlgebra`, `finrank_boseMesnerAlgebra`,
  `minpoly_adjMatrix_completeCayley`, `finrank_spectralAlgebra_completeCayley`,
  `spectralAlgebra_lt_boseMesnerAlgebra_completeCayley`.
- Section 19 (Propositions 19.1 & 19.3):
  `groupAlgebraToBoseMesnerAlgEquiv`, `isSemisimpleRing_addMonoidAlgebra`,
  `adjMatrix_eq_groupAlgebra_image`, `finrank_spectralAlgebra_le_half_card_add_twoTorsion`,
  `finrank_spectralAlgebra_le_half_add_one_of_twoTorsion_le_two`,
  `spectralAlgebra_lt_boseMesnerAlgebra_of_three_le_card`.
- Section 22 (Proposition 22.1, Example 22.2):
  `integralSpectralAlgebra`, `integralSpectralAlgebraBasis`, `finrank_integralSpectralAlgebra`,
  `discr_minpoly_Q2`.

## Formalization notes

Remark 19.4 (`Spec_Clay.tex:1601–1608`) omits a $2$-torsion hypothesis on $G$:
`Papers.arxiv_2609_09222.erratum_remark_19_4_false` (in `BoseMesnerCounterexample.lean`)
constructs a connected symmetric Cayley graph on
$\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/5\mathbb{Z}$
($|G| = 20$) of rational spectral-algebra dimension $12 > 11$, paired with the sharp repairs
`finrank_spectralAlgebra_le_half_card_add_twoTorsion` and
`finrank_spectralAlgebra_le_half_add_one_of_twoTorsion_le_two`.
-/

public section

open scoped BigOperators Matrix Polynomial Pointwise
open SimpleGraph Polynomial

namespace Papers.arxiv_2609_09222

/-! ### Section 12: Bose–Mesner Algebra of the Cayley Scheme -/

section BoseMesner

/-- The translation permutation matrix $P_g \in M_G(K)$ for $g \in G$, defined by
$(P_g)_{h, h'} = 1$ if $h' = h + g$ and $0$ otherwise. -/
@[expose] def translationMatrix (K : Type*) [Semiring K] {G : Type*} [AddCommGroup G]
    [DecidableEq G] (g : G) : Matrix G G K :=
  Matrix.of fun h h' ↦ if h' = h + g then 1 else 0

/-- Entry formula for `translationMatrix`. -/
@[simp, grind =]
theorem translationMatrix_apply (K : Type*) [Semiring K] {G : Type*} [AddCommGroup G]
    [DecidableEq G] (g h h' : G) :
    translationMatrix K g h h' = if h' = h + g then 1 else 0 :=
  rfl

/-- Translation by $0 \in G$ gives the identity matrix. -/
@[simp]
theorem translationMatrix_zero (K : Type*) [Semiring K] (G : Type*) [AddCommGroup G]
    [DecidableEq G] :
    translationMatrix K (0 : G) = 1 := by
  ext h h'
  simp [Matrix.one_apply, eq_comm]

/-- Product of two translation matrices: $P_{g_1} P_{g_2} = P_{g_1 + g_2}$. -/
@[simp]
theorem translationMatrix_mul_translationMatrix (K : Type*) [Semiring K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (g₁ g₂ : G) :
    translationMatrix K g₁ * translationMatrix K g₂ = translationMatrix K (g₁ + g₂) := by
  ext h h'
  simp only [Matrix.mul_apply, translationMatrix_apply]
  rw [Finset.sum_eq_single (h + g₁)]
  · simp [add_assoc]
  · intro x _ hx
    simp [hx]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Translation matrices convert group addition into matrix multiplication. -/
theorem translationMatrix_add (K : Type*) [Semiring K] {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (g₁ g₂ : G) :
    translationMatrix K (g₁ + g₂) = translationMatrix K g₁ * translationMatrix K g₂ :=
  (translationMatrix_mul_translationMatrix K g₁ g₂).symm

/-- Over any semiring $K$, the family $\{P_g : g \in G\}$ of translation matrices is
$K$-linearly independent. -/
theorem linearIndependent_translationMatrix (K : Type*) [Semiring K] (G : Type*)
    [AddCommGroup G] [DecidableEq G] :
    LinearIndependent K (translationMatrix K : G → Matrix G G K) := by
  rw [LinearIndependent]
  intro f₁ f₂ hf
  ext g₀
  have h0 := congr_fun (congr_fun hf 0) g₀
  rw [Finsupp.linearCombination_apply, Finsupp.linearCombination_apply, Finsupp.sum, Finsupp.sum,
    Matrix.sum_apply, Matrix.sum_apply, Finset.sum_eq_single g₀, Finset.sum_eq_single g₀] at h0
  · simpa using h0
  · intro g _ hg
    simp [Ne.symm hg]
  · intro hnot
    simp [Finsupp.notMem_support_iff.mp hnot]
  · intro g _ hg
    simp [Ne.symm hg]
  · intro hnot
    simp [Finsupp.notMem_support_iff.mp hnot]

/-- The **Bose–Mesner algebra** $\mathcal{M} = K[P_g : g \in G] \subseteq M_G(K)$ of the Cayley
association scheme on a finite abelian group $G$. -/
@[expose] def boseMesnerAlgebra (K : Type*) [Field K] (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] : Subalgebra K (Matrix G G K) :=
  Algebra.adjoin K (Set.range (translationMatrix K : G → Matrix G G K))

/-- Definitional unfolding of `boseMesnerAlgebra`. -/
lemma boseMesnerAlgebra_def (K : Type*) [Field K] (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    boseMesnerAlgebra K G =
      Algebra.adjoin K (Set.range (translationMatrix K : G → Matrix G G K)) :=
  rfl

/-- Every translation matrix $P_g$ belongs to `boseMesnerAlgebra K G`. -/
lemma translationMatrix_mem_boseMesnerAlgebra (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (g : G) :
    translationMatrix K g ∈ boseMesnerAlgebra K G :=
  Algebra.subset_adjoin ⟨g, rfl⟩

/-- As a $K$-submodule, `boseMesnerAlgebra K G` equals the linear span of $\{P_g : g \in G\}$. -/
theorem boseMesnerAlgebra_toSubmodule_eq_span (K : Type*) [Field K] (G : Type*) [AddCommGroup G]
    [Fintype G] [DecidableEq G] :
    (boseMesnerAlgebra K G).toSubmodule =
      Submodule.span K (Set.range (translationMatrix K : G → Matrix G G K)) := by
  apply le_antisymm
  · let M : Subalgebra K (Matrix G G K) :=
      { Submodule.span K (Set.range (translationMatrix K : G → Matrix G G K)) with
        one_mem' := by
          rw [← translationMatrix_zero K G]
          exact Submodule.subset_span ⟨0, rfl⟩
        algebraMap_mem' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, ← translationMatrix_zero K G]
          exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
        mul_mem' := by
          intro x y hx hy
          refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
          · rintro _ ⟨g₁, rfl⟩
            refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
            · rintro _ ⟨g₂, rfl⟩
              rw [translationMatrix_mul_translationMatrix]
              exact Submodule.subset_span ⟨g₁ + g₂, rfl⟩
            · simp
            · intro u v _ _ hu hv
              rw [mul_add]
              exact Submodule.add_mem _ hu hv
            · intro c u _ hu
              rw [mul_smul_comm]
              exact Submodule.smul_mem _ c hu
          · simp
          · intro u v _ _ hu hv
            rw [add_mul]
            exact Submodule.add_mem _ hu hv
          · intro c u _ hu
            rw [smul_mul_assoc]
            exact Submodule.smul_mem _ c hu }
    intro x hx
    have hle : boseMesnerAlgebra K G ≤ M := by
      rw [boseMesnerAlgebra_def, Algebra.adjoin_le_iff]
      rintro _ ⟨g, rfl⟩
      exact Submodule.subset_span ⟨g, rfl⟩
    exact hle hx
  · rw [Submodule.span_le]
    rintro _ ⟨g, rfl⟩
    exact translationMatrix_mem_boseMesnerAlgebra K g

/-- Proposition 12.1: the Bose–Mesner algebra of the Cayley scheme on $G$
has $K$-dimension $|G|$. -/
theorem finrank_boseMesnerAlgebra (K : Type*) [Field K] (G : Type*) [AddCommGroup G]
    [Fintype G] [DecidableEq G] :
    Module.finrank K (boseMesnerAlgebra K G) = Fintype.card G := by
  change Module.finrank K (boseMesnerAlgebra K G).toSubmodule = Fintype.card G
  rw [boseMesnerAlgebra_toSubmodule_eq_span,
    finrank_span_eq_card (linearIndependent_translationMatrix K G)]

/-- Proposition 12.1: for a symmetric connection set $S \subseteq G$, the
adjacency matrix of `SimpleGraph.addCayley S` equals $\sum_{s \in S} P_s$. -/
theorem adjMatrix_addCayley_eq_sum_translationMatrix (K : Type*) [Semiring K] {G : Type*}
    [AddCommGroup G] [DecidableEq G] (S : Finset G) (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    (SimpleGraph.addCayley (S : Set G)).adjMatrix K = ∑ s ∈ S, translationMatrix K s := by
  ext h h'
  rw [adjMatrix_addCayley_apply hS, Matrix.sum_apply]
  simp only [translationMatrix_apply, Finset.mem_coe]
  split_ifs with hh
  · have huniq : ∀ s ∈ S, (if h' = h + s then (1 : K) else 0) = if s = h' - h then 1 else 0 := by
      intro s _
      have heq : h' = h + s ↔ s = h' - h :=
        ⟨fun h1 ↦ by subst h1; abel, fun h2 ↦ by subst h2; abel⟩
      simp [heq]
    rw [Finset.sum_congr rfl huniq, Finset.sum_ite_eq' S (h' - h)]
    exact (ite_eq_left_iff.mpr fun hnot ↦ (hnot hh).elim).symm
  · refine (Finset.sum_eq_zero fun s hs ↦ ?_).symm
    split_ifs with heq
    · subst heq
      rw [add_sub_cancel_left] at hh
      exact (hh hs).elim
    · rfl

/-- Proposition 12.1: the spectral algebra $\mathcal{A}_K(\mathrm{Cay}(G, S))$
is a subalgebra of the Bose–Mesner algebra $\mathcal{M}$. -/
theorem spectralAlgebra_le_boseMesnerAlgebra (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G)
    (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    spectralAlgebra K (SimpleGraph.addCayley (S : Set G)) ≤ boseMesnerAlgebra K G := by
  rw [spectralAlgebra_def, Algebra.adjoin_le_iff]
  rintro _ rfl
  rw [adjMatrix_addCayley_eq_sum_translationMatrix K S hS]
  exact sum_mem fun s _ ↦ translationMatrix_mem_boseMesnerAlgebra K s

private lemma isSymmetricConnectionSet_univ_erase_zero {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] :
    IsSymmetricConnectionSet ((Finset.univ.erase (0 : G) : Finset G) : Set G) := by
  refine ⟨by simp, ?_⟩
  ext x
  simp [neg_eq_zero]

/-- Proposition 12.1 (complete Cayley graph): for $|G| \ge 3$, the adjacency
matrix of the complete Cayley graph $\mathrm{Cay}(G, G \setminus \{0\})$ has minimal polynomial
$(X - (|G| - 1))(X + 1)$ over any field $K$. -/
theorem minpoly_adjMatrix_completeCayley (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (hcard : 3 ≤ Fintype.card G)
    [DecidableRel (SimpleGraph.addCayley
      ((Finset.univ.erase (0 : G) : Finset G) : Set G)).Adj] :
    minpoly K ((SimpleGraph.addCayley
      ((Finset.univ.erase (0 : G) : Finset G) : Set G)).adjMatrix K) =
      (X - Polynomial.C ((Fintype.card G : K) - 1)) * (X + 1) := by
  let S : Finset G := Finset.univ.erase (0 : G)
  let A : Matrix G G K := (SimpleGraph.addCayley (S : Set G)).adjMatrix K
  let J : Matrix G G K := Matrix.of fun _ _ ↦ (1 : K)
  have hS : IsSymmetricConnectionSet (S : Set G) := isSymmetricConnectionSet_univ_erase_zero
  have hA : A = J - 1 := by
    ext h h'
    change (SimpleGraph.addCayley (S : Set G)).adjMatrix K h h' = (J - 1) h h'
    rw [adjMatrix_addCayley_apply hS]
    by_cases heq : h' = h
    · subst heq
      simp [J, S]
    · have hsub : h' - h ∈ (S : Set G) := by
        simp [S, sub_ne_zero.mpr heq]
      simp [J, hsub, Ne.symm heq]
  have hJ2 : J * J = (Fintype.card G : K) • J := by
    ext h h'
    simp [J, Matrix.mul_apply]
  set p : K[X] := (X - Polynomial.C ((Fintype.card G : K) - 1)) * (X + 1)
  have hp_monic : p.Monic := by
    have h1 : (X + (1 : K[X])).Monic := by
      simpa using monic_X_add_C (1 : K)
    exact (monic_X_sub_C _).mul h1
  have hp_aeval : Polynomial.aeval A p = 0 := by
    simp only [p, map_mul, map_sub, map_add, map_one, Polynomial.aeval_X,
      Polynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    have h1 : A - (((Fintype.card G : K) • (1 : Matrix G G K)) - 1) =
        J - (Fintype.card G : K) • 1 := by
      rw [hA]
      abel
    have h2 : A + 1 = J := by
      rw [hA, sub_add_cancel]
    rw [h1, h2, sub_mul, hJ2, smul_mul_assoc, one_mul, sub_self]
  have hdvd : minpoly K A ∣ p := minpoly.dvd K A hp_aeval
  obtain ⟨g₀, g₁, hgne⟩ := Fintype.one_lt_card_iff.mp (by omega : 1 < Fintype.card G)
  have hA_not_scalar : ∀ c : K, A ≠ c • (1 : Matrix G G K) := by
    intro c hc
    have h01 := congr_fun (congr_fun hc g₀) g₁
    rw [hA] at h01
    simp [J, hgne] at h01
  have hdeg_ge : 2 ≤ (minpoly K A).natDegree := by
    by_contra! hlt
    have hint : IsIntegral K A := Algebra.IsIntegral.isIntegral A
    have hm_monic : (minpoly K A).Monic := minpoly.monic hint
    have hm_pos : 0 < (minpoly K A).natDegree := minpoly.natDegree_pos hint
    have hm_deg1 : (minpoly K A).natDegree = 1 := by omega
    have hm_eq : minpoly K A = X + Polynomial.C ((minpoly K A).coeff 0) :=
      hm_monic.as_sum.trans (by simp [hm_deg1])
    have haev := minpoly.aeval K A
    rw [hm_eq, map_add, Polynomial.aeval_X, Polynomial.aeval_C,
      Algebra.algebraMap_eq_smul_one] at haev
    exact hA_not_scalar (-(minpoly K A).coeff 0) (by
      rw [neg_smul]
      exact eq_neg_of_add_eq_zero_left haev)
  have hp_deg : p.natDegree = 2 := by
    have h1 : (X + (1 : K[X])).Monic := by simpa using monic_X_add_C (1 : K)
    rw [Polynomial.Monic.natDegree_mul (monic_X_sub_C _) h1, natDegree_X_sub_C]
    have h1_deg : (X + (1 : K[X])).natDegree = 1 := by simp
    rw [h1_deg]
  exact (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
    (minpoly.monic (Algebra.IsIntegral.isIntegral A)) hp_monic hdvd (by omega)).symm

/-- Proposition 12.1: for $|G| \ge 3$, the spectral algebra of the complete
Cayley graph has $K$-dimension $2$. -/
theorem finrank_spectralAlgebra_completeCayley (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (hcard : 3 ≤ Fintype.card G)
    [DecidableRel (SimpleGraph.addCayley
      ((Finset.univ.erase (0 : G) : Finset G) : Set G)).Adj] :
    Module.finrank K (spectralAlgebra K (SimpleGraph.addCayley
      ((Finset.univ.erase (0 : G) : Finset G) : Set G))) = 2 := by
  rw [finrank_spectralAlgebra_eq_natDegree_minpoly, minpoly_adjMatrix_completeCayley K hcard]
  have h1 : (X + (1 : K[X])).Monic := by simpa using monic_X_add_C (1 : K)
  rw [Polynomial.Monic.natDegree_mul (monic_X_sub_C _) h1, natDegree_X_sub_C]
  have h1_deg : (X + (1 : K[X])).natDegree = 1 := by simp
  rw [h1_deg]

/-- Proposition 12.1: for $|G| \ge 3$, the spectral algebra of the complete
Cayley graph is strictly contained in the Bose–Mesner algebra. -/
theorem spectralAlgebra_lt_boseMesnerAlgebra_completeCayley (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (hcard : 3 ≤ Fintype.card G)
    [DecidableRel (SimpleGraph.addCayley
      ((Finset.univ.erase (0 : G) : Finset G) : Set G)).Adj] :
    spectralAlgebra K (SimpleGraph.addCayley
      ((Finset.univ.erase (0 : G) : Finset G) : Set G)) < boseMesnerAlgebra K G := by
  refine lt_of_le_of_ne
    (spectralAlgebra_le_boseMesnerAlgebra K _ isSymmetricConnectionSet_univ_erase_zero) ?_
  intro heq
  have hdim := congrArg (fun S : Subalgebra K (Matrix G G K) ↦ Module.finrank K S) heq
  rw [finrank_spectralAlgebra_completeCayley K hcard, finrank_boseMesnerAlgebra] at hdim
  omega

end BoseMesner

/-! ### Integral Minimal Polynomial Helper -/

section IntegralMinpoly

private lemma adjMatrix_eq_map_int {R V : Type*} [Ring R]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Γ.adjMatrix R = (Γ.adjMatrix ℤ).map (algebraMap ℤ R) := by
  ext i j
  simp [SimpleGraph.adjMatrix_apply]

private lemma matrix_map_pow_int {R V : Type*} [CommRing R] [Fintype V] [DecidableEq V]
    (M : Matrix V V ℤ) (n : ℕ) :
    (M.map (algebraMap ℤ R)) ^ n = (M ^ n).map (algebraMap ℤ R) := by
  induction n with
  | zero =>
    ext i j
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    ext i j
    simp [Matrix.mul_apply]

private lemma aeval_map_matrix_eq_map_aeval {R V : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (M : Matrix V V ℤ) (p : ℤ[X]) :
    Polynomial.aeval (M.map (algebraMap ℤ R)) (p.map (algebraMap ℤ R)) =
      (Polynomial.aeval M p).map (algebraMap ℤ R) := by
  induction p using Polynomial.induction_on' with
  | add f g ihf ihg =>
    rw [Polynomial.map_add, map_add, map_add, ihf, ihg]
    ext i j
    simp
  | monomial n c =>
    simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, matrix_map_pow_int]
    ext i j
    simp [Matrix.mul_apply, Matrix.intCast_apply]

private lemma aeval_map_matrix_of_aeval_zero {R V : Type*} [CommRing R] [Fintype V]
    [DecidableEq V] (M : Matrix V V ℤ) (p : ℤ[X]) (hp : Polynomial.aeval M p = 0) :
    Polynomial.aeval (M.map (algebraMap ℤ R)) (p.map (algebraMap ℤ R)) = 0 := by
  rw [aeval_map_matrix_eq_map_aeval, hp]
  ext i j
  simp

private noncomputable def intMinpoly {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] : ℤ[X] :=
  Classical.choose (IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ
    (Matrix.charpoly_monic (Γ.adjMatrix ℤ))
    (minpoly.dvd ℚ (Γ.adjMatrix ℚ) (by
      rw [adjMatrix_eq_map_int Γ]
      exact aeval_map_matrix_of_aeval_zero (Γ.adjMatrix ℤ) (Γ.adjMatrix ℤ).charpoly
        (Matrix.aeval_self_charpoly (Γ.adjMatrix ℤ)))))

private lemma intMinpoly_map_rat {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    (intMinpoly Γ).map (algebraMap ℤ ℚ) = minpoly ℚ (Γ.adjMatrix ℚ) := by
  have h := Classical.choose_spec (IsIntegrallyClosed.eq_map_mul_C_of_dvd ℚ
    (Matrix.charpoly_monic (Γ.adjMatrix ℤ))
    (minpoly.dvd ℚ (Γ.adjMatrix ℚ) (by
      rw [adjMatrix_eq_map_int Γ]
      exact aeval_map_matrix_of_aeval_zero (Γ.adjMatrix ℤ) (Γ.adjMatrix ℤ).charpoly
        (Matrix.aeval_self_charpoly (Γ.adjMatrix ℤ)))))
  have hmon : (minpoly ℚ (Γ.adjMatrix ℚ)).Monic :=
    minpoly.monic (Algebra.IsIntegral.isIntegral _)
  simpa [intMinpoly, hmon.leadingCoeff] using h

private lemma intMinpoly_monic {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    (intMinpoly Γ).Monic := by
  rw [Polynomial.Monic]
  apply FaithfulSMul.algebraMap_injective ℤ ℚ
  rw [← Polynomial.leadingCoeff_map_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ),
    intMinpoly_map_rat, map_one]
  exact (minpoly.monic (Algebra.IsIntegral.isIntegral _)).leadingCoeff

private lemma intMinpoly_natDegree {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    (intMinpoly Γ).natDegree = Module.finrank ℚ (spectralAlgebra ℚ Γ) := by
  rw [finrank_spectralAlgebra_eq_natDegree_minpoly, ← intMinpoly_map_rat,
    Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)]

private lemma aeval_intMinpoly {V : Type*} [Fintype V] [DecidableEq V]
    (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Polynomial.aeval (Γ.adjMatrix ℤ) (intMinpoly Γ) = 0 := by
  ext i j
  apply FaithfulSMul.algebraMap_injective ℤ ℚ
  have hq : Polynomial.aeval (Γ.adjMatrix ℚ) ((intMinpoly Γ).map (algebraMap ℤ ℚ)) = 0 := by
    rw [intMinpoly_map_rat]
    exact minpoly.aeval ℚ (Γ.adjMatrix ℚ)
  rw [adjMatrix_eq_map_int Γ, aeval_map_matrix_eq_map_aeval] at hq
  have hqij := congr_fun (congr_fun hq i) j
  simpa using hqij

end IntegralMinpoly

/-! ### Section 19: Group Algebra Connection and Proper Subalgebra Bound -/

section GroupAlgebra

private def translationMonoidHom (K : Type*) [Field K] (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] : Multiplicative G →* boseMesnerAlgebra K G where
  toFun x := ⟨translationMatrix K x.toAdd, translationMatrix_mem_boseMesnerAlgebra K x.toAdd⟩
  map_one' := Subtype.ext (translationMatrix_zero K G)
  map_mul' x y := Subtype.ext (translationMatrix_add K x.toAdd y.toAdd)

private noncomputable def groupAlgebraToBoseMesnerAlgHom (K : Type*) [Field K] (G : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] :
    AddMonoidAlgebra K G →ₐ[K] boseMesnerAlgebra K G :=
  AddMonoidAlgebra.lift K (boseMesnerAlgebra K G) G (translationMonoidHom K G)

private lemma groupAlgebraToBoseMesnerAlgHom_single (K : Type*) [Field K] (G : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] (g : G) :
    groupAlgebraToBoseMesnerAlgHom K G (AddMonoidAlgebra.single g 1) =
      ⟨translationMatrix K g, translationMatrix_mem_boseMesnerAlgebra K g⟩ := by
  rw [groupAlgebraToBoseMesnerAlgHom, AddMonoidAlgebra.lift_single, one_smul]
  rfl

/-- Proposition 19.1: the group algebra $K[G]$ is $K$-algebra isomorphic
to the Bose–Mesner algebra $\mathcal{M}$ via $[g] \mapsto P_g$. -/
noncomputable def groupAlgebraToBoseMesnerAlgEquiv (K : Type*) [Field K] (G : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] :
    AddMonoidAlgebra K G ≃ₐ[K] boseMesnerAlgebra K G :=
  AlgEquiv.ofBijective (groupAlgebraToBoseMesnerAlgHom K G)
    ⟨by
      rw [injective_iff_map_eq_zero]
      intro f hf
      have hf' : (groupAlgebraToBoseMesnerAlgHom K G f : Matrix G G K) = 0 :=
        congrArg Subtype.val hf
      rw [groupAlgebraToBoseMesnerAlgHom, AddMonoidAlgebra.lift_apply, Finsupp.sum] at hf'
      have hcoe : (↑(∑ a ∈ f.coeff.support, f.coeff a • translationMonoidHom K G (.ofAdd a)) :
          Matrix G G K) = ∑ a ∈ f.coeff.support, f.coeff a • translationMatrix K a := by
        simp [translationMonoidHom]
      rw [hcoe] at hf'
      have hli := linearIndependent_iff'.mp (linearIndependent_translationMatrix K G)
        f.coeff.support (fun g ↦ f.coeff g) hf'
      ext g
      by_cases hg : g ∈ f.coeff.support
      · exact hli g hg
      · exact Finsupp.notMem_support_iff.mp hg,
     by
      let R : Subalgebra K (Matrix G G K) :=
        (AlgHom.range (groupAlgebraToBoseMesnerAlgHom K G)).map (boseMesnerAlgebra K G).val
      have hle : boseMesnerAlgebra K G ≤ R := by
        rw [boseMesnerAlgebra_def, Algebra.adjoin_le_iff]
        rintro _ ⟨g, rfl⟩
        exact ⟨⟨translationMatrix K g, translationMatrix_mem_boseMesnerAlgebra K g⟩,
          ⟨AddMonoidAlgebra.single g 1, groupAlgebraToBoseMesnerAlgHom_single K G g⟩, rfl⟩
      intro y
      obtain ⟨z, hz, hzy⟩ := hle y.2
      obtain ⟨f, rfl⟩ := hz
      exact ⟨f, Subtype.ext hzy⟩⟩

/-- Evaluation of `groupAlgebraToBoseMesnerAlgEquiv` on a basis element $[g]$. -/
@[simp]
theorem groupAlgebraToBoseMesnerAlgEquiv_single (K : Type*) [Field K] (G : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] (g : G) :
    groupAlgebraToBoseMesnerAlgEquiv K G (AddMonoidAlgebra.single g 1) =
      ⟨translationMatrix K g, translationMatrix_mem_boseMesnerAlgebra K g⟩ :=
  groupAlgebraToBoseMesnerAlgHom_single K G g

/-- Proposition 19.1 (Maschke's theorem): when
$\mathrm{char}(K) \nmid |G|$, the group algebra $K[G]$ is a semisimple ring. -/
theorem isSemisimpleRing_addMonoidAlgebra (K : Type*) [Field K] (G : Type*) [AddCommGroup G]
    [Fintype G] (hchar : ¬ (ringChar K ∣ Fintype.card G)) :
    IsSemisimpleRing (AddMonoidAlgebra K G) := by
  have hne : NeZero (Nat.card G : K) := by
    refine ⟨?_⟩
    rw [Nat.card_eq_fintype_card]
    exact mt (CharP.cast_eq_zero_iff K (ringChar K) (Fintype.card G)).mp hchar
  infer_instance

/-- Remark 19.2: under the group algebra isomorphism $K[G] \simeq_a[K] \mathcal{M}$, the adjacency
matrix $A$ is the image of the connection-set element $\sum_{s \in S} [s] \in K[G]$. -/
theorem adjMatrix_eq_groupAlgebra_image (K : Type*) [Field K] {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (S : Finset G) (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    (SimpleGraph.addCayley (S : Set G)).adjMatrix K =
      (groupAlgebraToBoseMesnerAlgEquiv K G (∑ s ∈ S, AddMonoidAlgebra.single s (1 : K)) :
        Matrix G G K) := by
  rw [adjMatrix_addCayley_eq_sum_translationMatrix K S hS, map_sum]
  push_cast
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [groupAlgebraToBoseMesnerAlgEquiv_single]

private def symmFunSubmodule (K : Type*) [Field K] (G : Type*) [AddCommGroup G] :
    Submodule K (G → K) where
  carrier := { f : G → K | ∀ g : G, f (-g) = f g }
  zero_mem' _ := rfl
  add_mem' hf hg g := by simp [hf g, hg g]
  smul_mem' c f hf g := by simp [hf g]

private lemma adjMatrix_addCayley_translate {R G : Type*} [Semiring R] [AddCommGroup G]
    {S : Set G} (hS : IsSymmetricConnectionSet S)
    [DecidableRel (SimpleGraph.addCayley S).Adj] (h h' x : G) :
    (SimpleGraph.addCayley S).adjMatrix R (h + x) (h' + x) =
      (SimpleGraph.addCayley S).adjMatrix R h h' := by
  classical
  rw [adjMatrix_addCayley_apply hS, adjMatrix_addCayley_apply hS]
  have hsub : (h' + x) - (h + x) = h' - h := by abel
  rw [hsub]

private lemma adjMatrix_addCayley_pow_translate {R G : Type*} [Semiring R] [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Set G} (hS : IsSymmetricConnectionSet S)
    [DecidableRel (SimpleGraph.addCayley S).Adj] (n : ℕ) (h h' x : G) :
    ((SimpleGraph.addCayley S).adjMatrix R ^ n) (h + x) (h' + x) =
      ((SimpleGraph.addCayley S).adjMatrix R ^ n) h h' := by
  induction n generalizing h h' with
  | zero =>
    simp [Matrix.one_apply]
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply, Matrix.mul_apply]
    refine (Equiv.sum_comp (Equiv.addRight x) (fun y ↦ _)).symm.trans ?_
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Equiv.coe_addRight, ih h y, adjMatrix_addCayley_translate hS y h' x]

private lemma adjMatrix_addCayley_pow_neg_eq {R G : Type*} [CommSemiring R] [AddCommGroup G]
    [Fintype G] [DecidableEq G] {S : Set G} (hS : IsSymmetricConnectionSet S)
    [DecidableRel (SimpleGraph.addCayley S).Adj] (n : ℕ) (g : G) :
    ((SimpleGraph.addCayley S).adjMatrix R ^ n) 0 (-g) =
      ((SimpleGraph.addCayley S).adjMatrix R ^ n) 0 g := by
  have hsymm : (((SimpleGraph.addCayley S).adjMatrix R) ^ n)ᵀ =
      ((SimpleGraph.addCayley S).adjMatrix R) ^ n := by
    rw [Matrix.transpose_pow, SimpleGraph.transpose_adjMatrix]
  have h1 : ((SimpleGraph.addCayley S).adjMatrix R ^ n) 0 (-g) =
      ((SimpleGraph.addCayley S).adjMatrix R ^ n) (-g) 0 := by
    simpa using congr_fun (congr_fun hsymm (-g)) 0
  have h2 := adjMatrix_addCayley_pow_translate (R := R) hS n (-g) 0 g
  simpa [neg_add_cancel, zero_add] using h1.trans h2.symm

private lemma spectralAlgebra_mem_rowZero_symm {K G : Type*} [Field K] [AddCommGroup G]
    [Fintype G] [DecidableEq G] (S : Finset G) (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj]
    (M : spectralAlgebra K (SimpleGraph.addCayley (S : Set G))) (g : G) :
    (M : Matrix G G K) 0 (-g) = (M : Matrix G G K) 0 g := by
  have hmem : (M : Matrix G G K) ∈
      Algebra.adjoin K ({(SimpleGraph.addCayley (S : Set G)).adjMatrix K} : Set (Matrix G G K)) :=
    M.2
  rw [Algebra.adjoin_singleton_eq_range_aeval K
    ((SimpleGraph.addCayley (S : Set G)).adjMatrix K)] at hmem
  obtain ⟨p, hp⟩ := hmem
  change Polynomial.aeval ((SimpleGraph.addCayley (S : Set G)).adjMatrix K) p =
    (M : Matrix G G K) at hp
  rw [← hp]
  clear hp M
  induction p using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, Matrix.add_apply, Matrix.add_apply, ihp, ihq]
  | monomial n c =>
    simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, smul_mul_assoc,
      one_mul, Matrix.smul_apply, smul_eq_mul]
    rw [adjMatrix_addCayley_pow_neg_eq (R := K) hS n g]

private lemma finrank_spectralAlgebra_le_finrank_symmFunSubmodule (K : Type*) [Field K]
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G)
    (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    Module.finrank K (spectralAlgebra K (SimpleGraph.addCayley (S : Set G))) ≤
      Module.finrank K (symmFunSubmodule K G) := by
  let φ : spectralAlgebra K (SimpleGraph.addCayley (S : Set G)) →ₗ[K] symmFunSubmodule K G :=
    { toFun := fun M ↦ ⟨fun g ↦ (M : Matrix G G K) 0 g, spectralAlgebra_mem_rowZero_symm S hS M⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine LinearMap.finrank_le_finrank_of_injective (f := φ) ?_
  rw [injective_iff_map_eq_zero]
  intro M hM
  have hrow : ∀ g : G, (M : Matrix G G K) 0 g = 0 := fun g ↦ congr_fun (congrArg Subtype.val hM) g
  have hmem : (M : Matrix G G K) ∈ (boseMesnerAlgebra K G).toSubmodule :=
    spectralAlgebra_le_boseMesnerAlgebra K S hS M.2
  rw [boseMesnerAlgebra_toSubmodule_eq_span, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hzero : (M : Matrix G G K) = 0 := by
    rw [← hc, Finsupp.sum]
    refine Finset.sum_eq_zero fun g hg ↦ ?_
    have hg0 := hrow g
    rw [← hc, Finsupp.sum, Matrix.sum_apply, Finset.sum_eq_single g] at hg0
    · simp only [Matrix.smul_apply, translationMatrix_apply, zero_add, ↓reduceIte,
        smul_eq_mul, mul_one] at hg0
      simp [hg0]
    · intro x _ hx
      simp [Ne.symm hx]
    · intro hnot
      exact (hnot hg).elim
  exact Subtype.ext hzero

private lemma finrank_symmFunSubmodule_lt_of_exists_ne_neg (K : Type*) [Field K] (G : Type*)
    [AddCommGroup G] [Fintype G] (hex : ∃ g : G, g ≠ -g) :
    Module.finrank K (symmFunSubmodule K G) < Fintype.card G := by
  classical
  let diffMap : (G → K) →ₗ[K] (G → K) :=
    { toFun := fun f g ↦ f (-g) - f g
      map_add' := fun f₁ f₂ ↦ by ext g; simp; ring
      map_smul' := fun c f ↦ by ext g; simp; ring }
  have hker : LinearMap.ker diffMap = symmFunSubmodule K G := by
    ext f
    simp only [LinearMap.mem_ker, diffMap, LinearMap.coe_mk, AddHom.coe_mk, symmFunSubmodule,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      funext_iff, Pi.zero_apply, sub_eq_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker diffMap
  rw [hker, Module.finrank_fintype_fun_eq_card] at hrk
  obtain ⟨g₀, hg₀⟩ := hex
  have hpos : 0 < Module.finrank K (LinearMap.range diffMap) := by
    rw [Module.finrank_pos_iff]
    refine ⟨⟨diffMap (Pi.single g₀ 1), LinearMap.mem_range_self diffMap _⟩, 0, ?_⟩
    intro hzero
    have hev := congr_fun (congrArg Subtype.val hzero) (-g₀)
    simp [diffMap, hg₀] at hev
  omega

private lemma two_mul_finrank_symmFunSubmodule_le (K : Type*) [Field K] (G : Type*)
    [AddCommGroup G] [Fintype G] [DecidableEq G] :
    2 * Module.finrank K (symmFunSubmodule K G) ≤
      Fintype.card G + (Finset.univ.filter (fun g : G ↦ g = -g)).card := by
  let diffMap : (G → K) →ₗ[K] (G → K) :=
    { toFun := fun f g ↦ f (-g) - f g
      map_add' := fun f₁ f₂ ↦ by ext g; simp; ring
      map_smul' := fun c f ↦ by ext g; simp; ring }
  have hker : LinearMap.ker diffMap = symmFunSubmodule K G := by
    ext f
    simp only [LinearMap.mem_ker, diffMap, LinearMap.coe_mk, AddHom.coe_mk, symmFunSubmodule,
      Submodule.mem_mk, AddSubmonoid.mem_mk, AddSubsemigroup.mem_mk, Set.mem_ofPred_eq,
      funext_iff, Pi.zero_apply, sub_eq_zero]
  have hrk := LinearMap.finrank_range_add_finrank_ker diffMap
  rw [hker, Module.finrank_fintype_fun_eq_card] at hrk
  let e := Fintype.equivFin G
  let T : Finset G := Finset.univ.filter (fun g : G ↦ e g < e (-g))
  have hdisj : Disjoint T (T.image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hximg
    rcases Finset.mem_image.mp hximg with ⟨y, hy, rfl⟩
    simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hx hy
    rw [neg_neg] at hx
    exact lt_irrefl (e (-y)) (lt_trans hx hy)
  have hunion : T ∪ T.image Neg.neg = Finset.univ.filter (fun g : G ↦ ¬ g = -g) := by
    ext x
    simp only [T, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro (hlt | ⟨y, hy, rfl⟩)
      · intro heq
        rw [← heq] at hlt
        exact lt_irrefl (e x) hlt
      · intro heq
        rw [neg_neg] at heq
        rw [heq] at hy
        exact lt_irrefl (e y) hy
    · intro hne
      rcases lt_trichotomy (e x) (e (-x)) with hlt | heq | hgt
      · exact Or.inl hlt
      · exact (hne (e.injective heq)).elim
      · exact Or.inr ⟨-x, by simpa using hgt, neg_neg x⟩
  have hpart : (Finset.univ.filter (fun g : G ↦ g = -g)).card +
      (Finset.univ.filter (fun g : G ↦ ¬ g = -g)).card = Fintype.card G := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset G))
      (fun g : G ↦ g = -g)
    simpa [Finset.card_univ] using h
  have hT_card : 2 * T.card + (Finset.univ.filter (fun g : G ↦ g = -g)).card = Fintype.card G := by
    have h1 : (T ∪ T.image Neg.neg).card = T.card + (T.image Neg.neg).card :=
      Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.card_image_of_injective _ neg_injective] at h1
    omega
  have hli : LinearIndependent K (fun g : T ↦ diffMap (Pi.single (g : G) 1)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc g₀
    have hev := congr_fun hc (-(g₀ : G))
    simp only [Finset.sum_apply, Pi.smul_apply, diffMap, LinearMap.coe_mk, AddHom.coe_mk,
      neg_neg, Pi.single_apply, smul_eq_mul, Pi.zero_apply] at hev
    rw [Finset.sum_eq_single g₀] at hev
    · have hne0 : ¬ (-(g₀ : G) = (g₀ : G)) := by
        intro heq
        have hg := g₀.2
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hg
        rw [heq] at hg
        exact lt_irrefl (e g₀) hg
      simpa [hne0] using hev
    · intro g _ hg
      have h2 : ¬ (-(g₀ : G) = (g : G)) := by
        intro h
        have hg1 := g.2
        have hg0 := g₀.2
        simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hg1 hg0
        rw [← h, neg_neg] at hg1
        exact lt_irrefl (e g₀) (lt_trans hg0 hg1)
      simp [h2, hg.symm]
    · intro hnot
      exact (hnot (Finset.mem_univ _)).elim
  have hli' : LinearIndependent K (fun g : T ↦
      (⟨diffMap (Pi.single (g : G) 1), LinearMap.mem_range_self diffMap _⟩ :
        LinearMap.range diffMap)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc g₀
    have hc' : ∑ i : T, c i • diffMap (Pi.single (i : G) 1) = 0 := by
      have hval := congrArg Subtype.val hc
      simpa using hval
    exact Fintype.linearIndependent_iff.mp hli c hc' g₀
  have hrange_ge : T.card ≤ Module.finrank K (LinearMap.range diffMap) := by
    simpa [Fintype.card_coe] using hli'.fintype_card_le_finrank
  omega

/-- Remark 19.4 (orbit bound): for any symmetric connection set $S$ on a finite abelian group $G$
and any field $K$, the dimension of the spectral algebra is bounded by the number of
$\langle -1 \rangle$-orbits in $G$, i.e.
$2 \dim_K \mathcal{A}_K(\mathrm{Cay}(G, S)) \le |G| + |\{g \in G : g = -g\}|$. -/
theorem finrank_spectralAlgebra_le_half_card_add_twoTorsion (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G)
    (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    2 * Module.finrank K (spectralAlgebra K (SimpleGraph.addCayley (S : Set G))) ≤
      Fintype.card G + (Finset.univ.filter (fun g : G ↦ g = -g)).card :=
  (Nat.mul_le_mul_left 2 (finrank_spectralAlgebra_le_finrank_symmFunSubmodule K S hS)).trans
    (two_mul_finrank_symmFunSubmodule_le K G)

/-- Remark 19.4 (repaired): whenever $G$ has at most two $2$-torsion elements (in particular, for
every cyclic group $\mathbb{Z}/N\mathbb{Z}$),
$\dim_K \mathcal{A}_K(\mathrm{Cay}(G, S)) \le \lfloor |G|/2 \rfloor + 1$. See
`Papers.arxiv_2609_09222.erratum_remark_19_4_false` in `BoseMesnerCounterexample.lean` for a
counterexample when $G$ has four $2$-torsion elements. -/
theorem finrank_spectralAlgebra_le_half_add_one_of_twoTorsion_le_two (K : Type*) [Field K]
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G)
    (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj]
    (htwo : (Finset.univ.filter (fun g : G ↦ g = -g)).card ≤ 2) :
    Module.finrank K (spectralAlgebra K (SimpleGraph.addCayley (S : Set G))) ≤
      Fintype.card G / 2 + 1 := by
  have h := finrank_spectralAlgebra_le_half_card_add_twoTorsion K S hS
  omega

private lemma finrank_spectralAlgebra_le_complex {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (K : Type*) [Field K] (Γ : SimpleGraph V) [DecidableRel Γ.Adj] :
    Module.finrank K (spectralAlgebra K Γ) ≤ Module.finrank ℂ (spectralAlgebra ℂ Γ) := by
  have haev_K : Polynomial.aeval (Γ.adjMatrix K) ((intMinpoly Γ).map (algebraMap ℤ K)) = 0 := by
    rw [adjMatrix_eq_map_int Γ]
    exact aeval_map_matrix_of_aeval_zero (Γ.adjMatrix ℤ) (intMinpoly Γ) (aeval_intMinpoly Γ)
  have hdvd_K : minpoly K (Γ.adjMatrix K) ∣ (intMinpoly Γ).map (algebraMap ℤ K) :=
    minpoly.dvd K (Γ.adjMatrix K) haev_K
  have hmon_K : ((intMinpoly Γ).map (algebraMap ℤ K)).Monic :=
    (intMinpoly_monic Γ).map (algebraMap ℤ K)
  have hle_K : (minpoly K (Γ.adjMatrix K)).natDegree ≤ (intMinpoly Γ).natDegree := by
    calc
      (minpoly K (Γ.adjMatrix K)).natDegree ≤
          ((intMinpoly Γ).map (algebraMap ℤ K)).natDegree :=
        Polynomial.natDegree_le_of_dvd hdvd_K hmon_K.ne_zero
      _ = (intMinpoly Γ).natDegree := (intMinpoly_monic Γ).natDegree_map _
  set r := (intMinpoly Γ).natDegree
  have hr_pos : 0 < r := by
    have hpos_rat : 0 < Module.finrank ℚ (spectralAlgebra ℚ Γ) := Module.finrank_pos
    rw [finrank_spectralAlgebra_eq_natDegree_minpoly, ← intMinpoly_map_rat,
      Polynomial.natDegree_map_eq_of_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)] at hpos_rat
    exact hpos_rat
  have hli_Q : LinearIndependent ℚ (fun i : Fin r ↦ (Γ.adjMatrix ℚ) ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    let p : ℚ[X] := ∑ j : Fin r, Polynomial.monomial (j : ℕ) (c j)
    have hp_aeval : Polynomial.aeval (Γ.adjMatrix ℚ) p = 0 := by
      simp only [p, map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
      exact hc
    have hdvd_p : minpoly ℚ (Γ.adjMatrix ℚ) ∣ p := minpoly.dvd ℚ (Γ.adjMatrix ℚ) hp_aeval
    have hp_zero : p = 0 := by
      by_contra hp_ne
      have hdeg_lt : p.natDegree < (minpoly ℚ (Γ.adjMatrix ℚ)).natDegree := by
        rw [← finrank_spectralAlgebra_eq_natDegree_minpoly, ← intMinpoly_natDegree Γ]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨hr_pos, fun j _ ↦ lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) j.2⟩
      exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd_p hp_ne) hdeg_lt
    have hcoeff : p.coeff (i : ℕ) = c i := by
      have hsum : p.coeff (i : ℕ) =
          ∑ j : Fin r, (Polynomial.monomial (j : ℕ) (c j)).coeff (i : ℕ) := by
        dsimp [p]
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha]
      rw [hsum, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Polynomial.coeff_monomial, Fin.val_ne_of_ne hj]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [← hcoeff, hp_zero, Polynomial.coeff_zero]
  obtain ⟨π, hπ⟩ := LinearMap.exists_leftInverse_of_injective (Algebra.linearMap ℚ ℂ)
    (LinearMap.ker_eq_bot.mpr (FaithfulSMul.algebraMap_injective ℚ ℂ))
  have hπ_one : π 1 = 1 := by
    have h1 := DFunLike.congr_fun hπ (1 : ℚ)
    simpa using h1
  have hli_C : LinearIndependent ℂ (fun i : Fin r ↦ (Γ.adjMatrix ℂ) ^ (i : ℕ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    by_contra hci
    have hc' : ∑ j : Fin r, (c j * (c i)⁻¹) • (Γ.adjMatrix ℂ) ^ (j : ℕ) = 0 := by
      have hmul := congrArg (fun M : Matrix V V ℂ ↦ (c i)⁻¹ • M) hc
      simp only [Finset.smul_sum, smul_smul, smul_zero] at hmul
      simpa [mul_comm] using hmul
    have hq_sum : ∑ j : Fin r, π (c j * (c i)⁻¹) • (Γ.adjMatrix ℚ) ^ (j : ℕ) = 0 := by
      ext a b
      have hab := congr_fun (congr_fun hc' a) b
      have hmap := congrArg π hab
      simp only [Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul, map_zero,
        Matrix.zero_apply] at hmap ⊢
      have hpow_map : ∀ (k : ℕ) (x y : V),
          ((Γ.adjMatrix ℂ) ^ k) x y = algebraMap ℚ ℂ (((Γ.adjMatrix ℚ) ^ k) x y) := by
        intro k x y
        have hC : (Γ.adjMatrix ℂ) ^ k = ((Γ.adjMatrix ℤ) ^ k).map (algebraMap ℤ ℂ) := by
          rw [adjMatrix_eq_map_int Γ, matrix_map_pow_int]
        have hQ : (Γ.adjMatrix ℚ) ^ k = ((Γ.adjMatrix ℤ) ^ k).map (algebraMap ℤ ℚ) := by
          rw [adjMatrix_eq_map_int Γ, matrix_map_pow_int]
        rw [hC, hQ]
        simp only [Matrix.map_apply]
        exact DFunLike.congr_fun (Subsingleton.elim (algebraMap ℤ ℂ)
          ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ))) _
      refine Eq.trans ?_ hmap
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hpow_map (j : ℕ) a b, mul_comm (c j * (c i)⁻¹), ← Algebra.smul_def, map_smul,
        smul_eq_mul, mul_comm]
    have hi0 := Fintype.linearIndependent_iff.mp hli_Q _ hq_sum i
    rw [mul_inv_cancel₀ hci, hπ_one] at hi0
    exact one_ne_zero hi0
  have haev_C : Polynomial.aeval (Γ.adjMatrix ℂ) ((intMinpoly Γ).map (algebraMap ℤ ℂ)) = 0 := by
    rw [adjMatrix_eq_map_int Γ]
    exact aeval_map_matrix_of_aeval_zero (Γ.adjMatrix ℤ) (intMinpoly Γ) (aeval_intMinpoly Γ)
  have hdvd_C : minpoly ℂ (Γ.adjMatrix ℂ) ∣ (intMinpoly Γ).map (algebraMap ℤ ℂ) :=
    minpoly.dvd ℂ (Γ.adjMatrix ℂ) haev_C
  have hdeg_ge : r ≤ (minpoly ℂ (Γ.adjMatrix ℂ)).natDegree := by
    by_contra! hlt
    have hm_mon := minpoly.monic (Algebra.IsIntegral.isIntegral (R := ℂ) (Γ.adjMatrix ℂ))
    have haev_m := minpoly.aeval ℂ (Γ.adjMatrix ℂ)
    rw [Polynomial.aeval_eq_sum_range] at haev_m
    set d := (minpoly ℂ (Γ.adjMatrix ℂ)).natDegree
    let c : Fin r → ℂ := fun j ↦
      if h : (j : ℕ) < d + 1 then (minpoly ℂ (Γ.adjMatrix ℂ)).coeff (j : ℕ) else 0
    have hsum_c : ∑ j : Fin r, c j • (Γ.adjMatrix ℂ) ^ (j : ℕ) = 0 := by
      have hsub : Finset.range (d + 1) ⊆ Finset.image (Fin.val : Fin r → ℕ) Finset.univ := by
        intro k hk
        rw [Finset.mem_range] at hk
        exact Finset.mem_image.mpr ⟨⟨k, by omega⟩, Finset.mem_univ _, rfl⟩
      rw [Finset.sum_subset hsub] at haev_m
      · rw [Finset.sum_image (fun (_ : Fin r) _ (_ : Fin r) _ h ↦ Fin.ext h)] at haev_m
        refine Eq.trans ?_ haev_m
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [c]
        split_ifs with hj
        · rfl
        · have hcoeff0 : (minpoly ℂ (Γ.adjMatrix ℂ)).coeff (j : ℕ) = 0 :=
            Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [hcoeff0]
      · intro k hk hk_not
        rw [Finset.mem_range] at hk_not
        have hcoeff0 : (minpoly ℂ (Γ.adjMatrix ℂ)).coeff k = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        simp [hcoeff0]
    have hd_lt : d < r := hlt
    have hd_eq0 := Fintype.linearIndependent_iff.mp hli_C c hsum_c ⟨d, hd_lt⟩
    simp only [c] at hd_eq0
    split_ifs at hd_eq0
    · have hlead : (minpoly ℂ (Γ.adjMatrix ℂ)).coeff d = 1 := hm_mon.coeff_natDegree
      rw [hlead] at hd_eq0
      exact one_ne_zero hd_eq0
    · omega
  have hmin_C : minpoly ℂ (Γ.adjMatrix ℂ) = (intMinpoly Γ).map (algebraMap ℤ ℂ) :=
    (Polynomial.eq_of_monic_of_dvd_of_natDegree_le
      (minpoly.monic (Algebra.IsIntegral.isIntegral _))
      ((intMinpoly_monic Γ).map (algebraMap ℤ ℂ)) hdvd_C (by
        rw [(intMinpoly_monic Γ).natDegree_map]
        exact hdeg_ge)).symm
  rw [finrank_spectralAlgebra_eq_natDegree_minpoly, finrank_spectralAlgebra_eq_natDegree_minpoly,
    hmin_C, (intMinpoly_monic Γ).natDegree_map]
  exact hle_K

private lemma adjMatrix_mulVec_addChar {G : Type*} [AddCommGroup G] [Fintype G]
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

private lemma finrank_spectralAlgebra_complex_eq_card_image_charSum {G : Type*} [AddCommGroup G]
    [Fintype G] [DecidableEq G] (S : Finset G) (hS : IsSymmetricConnectionSet (S : Set G))
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    Module.finrank ℂ (spectralAlgebra ℂ (SimpleGraph.addCayley (S : Set G))) =
      (Finset.univ.image (charSum S : AddChar G ℂ → ℂ)).card := by
  classical
  set A : Matrix G G ℂ := (SimpleGraph.addCayley (S : Set G)).adjMatrix ℂ
  set Λ : Finset ℂ := Finset.univ.image (charSum S : AddChar G ℂ → ℂ)
  set P : ℂ[X] := ∏ lam ∈ Λ, (X - Polynomial.C lam)
  have hP_monic : P.Monic := Polynomial.monic_prod_of_monic _ _ fun lam _ ↦ monic_X_sub_C lam
  have hP_deg : P.natDegree = Λ.card := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun lam _ ↦ monic_X_sub_C lam]
    simp
  have haeval_mulVec : ∀ (f : ℂ[X]) (ψ : AddChar G ℂ),
      Polynomial.aeval A f *ᵥ (ψ : G → ℂ) = f.eval (charSum S ψ) • (ψ : G → ℂ) := by
    intro f ψ
    induction f using Polynomial.induction_on' with
    | add p q ihp ihq =>
      simp [Matrix.add_mulVec, ihp, ihq, add_smul]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        Polynomial.eval_monomial, mul_smul]
      have hpow : (A ^ n) *ᵥ (ψ : G → ℂ) = (charSum S ψ ^ n) • (ψ : G → ℂ) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ, ← Matrix.mulVec_mulVec, adjMatrix_mulVec_addChar S hS ψ,
            Matrix.mulVec_smul, ih, smul_smul, ← pow_succ']
      rw [smul_mul_assoc, one_mul, Matrix.smul_mulVec, hpow]
  have hP_aeval : Polynomial.aeval A P = 0 := by
    ext h h'
    let hbasis := AddChar.complexBasis G
    have hvec : ∀ ψ : AddChar G ℂ, (Polynomial.aeval A P *ᵥ (ψ : G → ℂ)) h = 0 := by
      intro ψ
      rw [haeval_mulVec P ψ]
      have hmem : charSum S ψ ∈ Λ := Finset.mem_image_of_mem _ (Finset.mem_univ ψ)
      have hev : P.eval (charSum S ψ) = 0 := by
        simp only [P, Polynomial.eval_prod, Polynomial.eval_sub, Polynomial.eval_X,
          Polynomial.eval_C]
        exact Finset.prod_eq_zero hmem (sub_self _)
      simp [hev]
    have hcoe : ∀ ψ : AddChar G ℂ, (hbasis ψ : G → ℂ) = (ψ : G → ℂ) := fun ψ ↦
      AddChar.complexBasis_apply ψ
    have hsing : (Pi.single h' (1 : ℂ) : G → ℂ) =
        ∑ ψ : AddChar G ℂ, hbasis.repr (Pi.single h' 1) ψ • (ψ : G → ℂ) := by
      have hr : ∑ ψ : AddChar G ℂ, hbasis.repr (Pi.single h' 1) ψ • hbasis ψ =
          Pi.single h' (1 : ℂ) := hbasis.sum_repr (Pi.single h' (1 : ℂ))
      simp_rw [hcoe] at hr
      exact hr.symm
    have hcol : (Polynomial.aeval A P *ᵥ Pi.single h' (1 : ℂ)) h = 0 := by
      rw [hsing, Matrix.mulVec_sum, Finset.sum_apply]
      refine Finset.sum_eq_zero fun ψ _ ↦ ?_
      rw [Matrix.mulVec_smul, Pi.smul_apply, hvec ψ, smul_zero]
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using hcol
  have hdvd1 : minpoly ℂ A ∣ P := minpoly.dvd ℂ A hP_aeval
  have hdvd2 : P ∣ minpoly ℂ A := by
    refine Finset.prod_dvd_of_coprime ?_ ?_
    · intro a _ b _ hab
      exact Polynomial.pairwise_coprime_X_sub_C (fun _ _ h ↦ h) hab
    · intro lam hlam
      rcases Finset.mem_image.mp hlam with ⟨ψ, _, rfl⟩
      rw [Polynomial.dvd_iff_isRoot, Polynomial.IsRoot]
      have h0 := congr_fun (haeval_mulVec (minpoly ℂ A) ψ) 0
      rw [minpoly.aeval ℂ A, Matrix.zero_mulVec, Pi.zero_apply, Pi.smul_apply,
        AddChar.map_zero_eq_one, smul_eq_mul, mul_one] at h0
      exact h0.symm
  have hmin_eq : minpoly ℂ A = P :=
    Polynomial.eq_of_monic_of_associated (minpoly.monic (Algebra.IsIntegral.isIntegral A))
      hP_monic (associated_of_dvd_dvd hdvd1 hdvd2)
  rw [finrank_spectralAlgebra_eq_natDegree_minpoly, hmin_eq, hP_deg]

private lemma card_image_charSum_le_of_forall_neg_eq_self {G : Type*} [AddCommGroup G]
    [Fintype G] (S : Finset G) (hS : IsSymmetricConnectionSet (S : Set G))
    (hall : ∀ χ : AddChar G ℂ, χ = -χ) :
    (Finset.univ.image (charSum S : AddChar G ℂ → ℂ)).card ≤ Fintype.card G / 2 + 1 := by
  classical
  have hformula : ∀ (T : Finset G) (χ : AddChar G ℂ),
      charSum T χ = (T.card : ℂ) - 2 * ((T.filter (fun s ↦ χ s = -1)).card : ℂ) := by
    intro T χ
    have hval : ∀ s ∈ T, χ s = if χ s = -1 then -1 else 1 := by
      intro s _
      have hsq : χ s * χ s = 1 := by
        have h0 : (χ + (-χ)) s = (0 : AddChar G ℂ) s := by simp
        rw [← hall χ, AddChar.add_apply, AddChar.zero_apply] at h0
        exact h0
      rcases mul_self_eq_one_iff.mp hsq with h1 | hm1
      · simp [h1]
      · simp [hm1]
    rw [charSum_def, Finset.sum_congr rfl hval]
    simp only [Finset.sum_ite, Finset.sum_const, nsmul_eq_mul, mul_neg, mul_one]
    have hpart : (T.filter (fun s ↦ χ s = -1)).card +
        (T.filter (fun s ↦ ¬ χ s = -1)).card = T.card :=
      Finset.card_filter_add_card_filter_not (fun s ↦ χ s = -1)
    have hpart' : ((T.filter (fun s ↦ χ s = -1)).card : ℂ) +
        ((T.filter (fun s ↦ ¬ χ s = -1)).card : ℂ) = (T.card : ℂ) := by
      exact_mod_cast hpart
    linear_combination hpart'
  by_cases hScard : S.card ≤ Fintype.card G / 2
  · have hsub : Finset.univ.image (charSum S : AddChar G ℂ → ℂ) ⊆
        (Finset.range (S.card + 1)).image (fun k : ℕ ↦ (S.card : ℂ) - 2 * (k : ℂ)) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨χ, _, rfl⟩
      rw [hformula S χ]
      refine Finset.mem_image.mpr ⟨(S.filter (fun s ↦ χ s = -1)).card, ?_, rfl⟩
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_image_le).trans (by rw [Finset.card_range]; omega))
  · set S' : Finset G := (Finset.univ.erase (0 : G)) \ S
    have hS_sub : S ⊆ Finset.univ.erase (0 : G) := by
      intro s hs
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ s⟩
      rintro rfl
      exact hS.1 hs
    have hS_le : S.card ≤ Fintype.card G - 1 := by
      have h := Finset.card_le_card hS_sub
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at h
      exact h
    have hS'_card : S'.card = Fintype.card G - 1 - S.card := by
      rw [Finset.card_sdiff_of_subset hS_sub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ]
    have hS'_le : S'.card ≤ Fintype.card G / 2 := by omega
    have hsub : Finset.univ.image (charSum S : AddChar G ℂ → ℂ) ⊆
        insert (S.card : ℂ) ((Finset.range (S'.card + 1)).image
          (fun k : ℕ ↦ -1 - ((S'.card : ℂ) - 2 * (k : ℂ)))) := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨χ, _, rfl⟩
      by_cases hχ0 : χ = 0
      · subst hχ0
        simp
      · refine Finset.mem_insert_of_mem ?_
        have hsum_all : ∑ g : G, χ g = 0 := AddChar.sum_eq_zero_iff_ne_zero.mpr hχ0
        have hunion : S ∪ S' = Finset.univ.erase (0 : G) := Finset.union_sdiff_of_subset hS_sub
        have hdisj : Disjoint S S' := Finset.disjoint_sdiff
        have hsplit : ∑ g ∈ Finset.univ.erase (0 : G), χ g = charSum S χ + charSum S' χ := by
          rw [← hunion, Finset.sum_union hdisj, charSum_def, charSum_def]
        have herase : ∑ g ∈ Finset.univ.erase (0 : G), χ g = -1 := by
          have h0 := Finset.add_sum_erase Finset.univ (fun g ↦ χ g) (Finset.mem_univ (0 : G))
          rw [AddChar.map_zero_eq_one, hsum_all] at h0
          linear_combination h0
        have hrel : charSum S χ = -1 - charSum S' χ := by
          linear_combination herase - hsplit
        rw [hrel, hformula S' χ]
        refine Finset.mem_image.mpr ⟨(S'.filter (fun s ↦ χ s = -1)).card, ?_, rfl⟩
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_filter_le _ _))
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_insert_le _ _).trans
        (Nat.add_le_add_right ((Finset.card_image_le).trans (by rw [Finset.card_range]; omega)) 1))

/-- Proposition 19.3: for every symmetric connection set $S$ on a finite
abelian group $G$ of order $|G| \ge 3$, the spectral algebra is strictly smaller than the
Bose–Mesner algebra. -/
theorem spectralAlgebra_lt_boseMesnerAlgebra_of_three_le_card (K : Type*) [Field K] {G : Type*}
    [AddCommGroup G] [Fintype G] [DecidableEq G] (S : Finset G)
    (hS : IsSymmetricConnectionSet (S : Set G)) (hcard : 3 ≤ Fintype.card G)
    [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    Module.finrank K (spectralAlgebra K (SimpleGraph.addCayley (S : Set G))) <
      Module.finrank K (boseMesnerAlgebra K G) ∧
      spectralAlgebra K (SimpleGraph.addCayley (S : Set G)) < boseMesnerAlgebra K G := by
  have hlt_dim : Module.finrank K (spectralAlgebra K (SimpleGraph.addCayley (S : Set G))) <
      Module.finrank K (boseMesnerAlgebra K G) := by
    rw [finrank_boseMesnerAlgebra]
    by_cases hex : ∃ g : G, g ≠ -g
    · exact (finrank_spectralAlgebra_le_finrank_symmFunSubmodule K S hS).trans_lt
        (finrank_symmFunSubmodule_lt_of_exists_ne_neg K G hex)
    · push Not at hex
      have hall : ∀ χ : AddChar G ℂ, χ = -χ := by
        intro χ
        ext g
        have hg := hex g
        rw [AddChar.neg_apply, ← hg]
      have hle_C : Module.finrank K (spectralAlgebra K (SimpleGraph.addCayley (S : Set G))) ≤
          Fintype.card G / 2 + 1 := by
        refine (finrank_spectralAlgebra_le_complex K _).trans ?_
        rw [finrank_spectralAlgebra_complex_eq_card_image_charSum S hS]
        exact card_image_charSum_le_of_forall_neg_eq_self S hS hall
      omega
  refine ⟨hlt_dim, lt_of_le_of_ne (spectralAlgebra_le_boseMesnerAlgebra K S hS) ?_⟩
  intro heq
  rw [heq] at hlt_dim
  exact lt_irrefl _ hlt_dim

end GroupAlgebra

/-! ### Section 22: The Integral Spectral Algebra -/

section IntegralSpectralAlgebra

/-- Definition 22.1: the **integral spectral algebra** $\mathcal{A}_{\mathbb{Z}}(\mathrm{Cay}(G, S))
= \mathbb{Z}[A] \subseteq M_G(\mathbb{Z})$ is the $\mathbb{Z}$-subalgebra generated by the
adjacency matrix $A$. -/
@[expose] def integralSpectralAlgebra {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    Subalgebra ℤ (Matrix G G ℤ) :=
  Algebra.adjoin ℤ ({(SimpleGraph.addCayley (S : Set G)).adjMatrix ℤ} : Set (Matrix G G ℤ))

/-- Definitional unfolding of `integralSpectralAlgebra`. -/
lemma integralSpectralAlgebra_def {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    integralSpectralAlgebra S =
      Algebra.adjoin ℤ ({(SimpleGraph.addCayley (S : Set G)).adjMatrix ℤ} : Set (Matrix G G ℤ)) :=
  rfl

/-- The adjacency matrix lies in `integralSpectralAlgebra S`. -/
lemma adjMatrix_mem_integralSpectralAlgebra {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    (SimpleGraph.addCayley (S : Set G)).adjMatrix ℤ ∈ integralSpectralAlgebra S :=
  Algebra.subset_adjoin (Set.mem_singleton _)

/-- Proposition 22.1: $\{I, A, A^2, \ldots, A^{r-1}\}$, where
$r = \dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(G, S))$, is a $\mathbb{Z}$-basis of
the integral spectral algebra $\mathbb{Z}[A]$. -/
noncomputable def integralSpectralAlgebraBasis {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    Module.Basis (Fin (Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G)))))
      ℤ (integralSpectralAlgebra S) := by
  let A : Matrix G G ℤ := (SimpleGraph.addCayley (S : Set G)).adjMatrix ℤ
  set r := Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G)))
  let v : Fin r → integralSpectralAlgebra S := fun i ↦
    ⟨A ^ (i : ℕ), Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) _⟩
  have hr_pos : 0 < r := Module.finrank_pos
  have hli : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have hc_mat : ∑ j : Fin r, c j • A ^ (j : ℕ) = 0 := by
      have h := congrArg Subtype.val hc
      simpa [v] using h
    have hc_rat : ∑ j : Fin r,
        (c j : ℚ) • ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ) ^ (j : ℕ) = 0 := by
      ext a b
      have hab := congrArg (algebraMap ℤ ℚ) (congr_fun (congr_fun hc_mat a) b)
      have hpow : ∀ (k : ℕ) (x y : G),
          (((SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ) ^ k) x y =
            algebraMap ℤ ℚ ((A ^ k) x y) := by
        intro k x y
        have hm : ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ) ^ k =
            (A ^ k).map (algebraMap ℤ ℚ) := by
          rw [adjMatrix_eq_map_int (SimpleGraph.addCayley (S : Set G)), matrix_map_pow_int]
        rw [hm, Matrix.map_apply]
      simp only [Matrix.sum_apply, Matrix.smul_apply, map_sum, smul_eq_mul, map_mul,
        map_zero, Matrix.zero_apply] at hab ⊢
      simp_rw [hpow]
      exact hab
    let p : ℚ[X] := ∑ j : Fin r, Polynomial.monomial (j : ℕ) (c j : ℚ)
    have hp_aeval : Polynomial.aeval ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ) p = 0 := by
      simp only [p, map_sum, Polynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one,
        smul_mul_assoc, one_mul]
      exact hc_rat
    have hdvd_p : minpoly ℚ ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ) ∣ p :=
      minpoly.dvd ℚ _ hp_aeval
    have hp_zero : p = 0 := by
      by_contra hp_ne
      have hdeg_lt : p.natDegree <
          (minpoly ℚ ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℚ)).natDegree := by
        rw [← finrank_spectralAlgebra_eq_natDegree_minpoly]
        refine lt_of_le_of_lt (Polynomial.natDegree_sum_le _ _) ?_
        rw [Finset.fold_max_lt]
        exact ⟨hr_pos, fun j _ ↦ lt_of_le_of_lt (Polynomial.natDegree_monomial_le _) j.2⟩
      exact not_lt_of_ge (Polynomial.natDegree_le_of_dvd hdvd_p hp_ne) hdeg_lt
    have hcoeff : p.coeff (i : ℕ) = (c i : ℚ) := by
      have hsum : p.coeff (i : ℕ) =
          ∑ j : Fin r, (Polynomial.monomial (j : ℕ) (c j : ℚ)).coeff (i : ℕ) := by
        dsimp [p]
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp [Finset.sum_insert ha]
      rw [hsum, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Fin.val_ne_of_ne hj]
      · intro hnot
        exact (hnot (Finset.mem_univ _)).elim
    rw [hp_zero, Polynomial.coeff_zero] at hcoeff
    exact Int.cast_eq_zero.mp hcoeff.symm
  have hspan : ⊤ ≤ Submodule.span ℤ (Set.range v) := by
    set M := Submodule.span ℤ (Set.range v)
    have hpow_mem : ∀ n : ℕ,
        (⟨A ^ n, Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) n⟩ :
          integralSpectralAlgebra S) ∈ M := by
      intro n
      induction n using Nat.strong_induction_on with
      | ind n ih =>
        by_cases hlt : n < r
        · exact Submodule.subset_span ⟨⟨n, hlt⟩, rfl⟩
        · have hm_mon : (intMinpoly (SimpleGraph.addCayley (S : Set G))).Monic :=
            intMinpoly_monic _
          have hm_deg : (intMinpoly (SimpleGraph.addCayley (S : Set G))).natDegree = r :=
            intMinpoly_natDegree _
          have hm_aeval : Polynomial.aeval A (intMinpoly (SimpleGraph.addCayley (S : Set G))) = 0 :=
            aeval_intMinpoly _
          have hAr : A ^ r = - ∑ j ∈ Finset.range r,
              (intMinpoly (SimpleGraph.addCayley (S : Set G))).coeff j • A ^ j := by
            rw [hm_mon.as_sum, hm_deg, map_add, Polynomial.aeval_X_pow, map_sum] at hm_aeval
            simp only [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow,
              Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hm_aeval
            exact eq_neg_of_add_eq_zero_left hm_aeval
          have hAn : (⟨A ^ n, Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) n⟩ :
              integralSpectralAlgebra S) =
              - ∑ j ∈ Finset.range r, (intMinpoly (SimpleGraph.addCayley (S : Set G))).coeff j •
                (⟨A ^ (n - r + j),
                  Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) _⟩ :
                  integralSpectralAlgebra S) := by
            apply Subtype.ext
            have hsplit : n = (n - r) + r := (Nat.sub_add_cancel (Nat.le_of_not_lt hlt)).symm
            calc
              A ^ n = A ^ (n - r) * A ^ r := by rw [← pow_add, ← hsplit]
              _ = A ^ (n - r) * (- ∑ j ∈ Finset.range r,
                  (intMinpoly (SimpleGraph.addCayley (S : Set G))).coeff j • A ^ j) := by
                rw [hAr]
              _ = - ∑ j ∈ Finset.range r,
                  (intMinpoly (SimpleGraph.addCayley (S : Set G))).coeff j •
                    (A ^ (n - r) * A ^ j) := by
                rw [mul_neg, Finset.mul_sum]
                refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ ?_)
                rw [mul_smul_comm]
              _ = - ∑ j ∈ Finset.range r,
                  (intMinpoly (SimpleGraph.addCayley (S : Set G))).coeff j • A ^ (n - r + j) := by
                simp only [pow_add]
              _ = ↑(- ∑ j ∈ Finset.range r,
                  (intMinpoly (SimpleGraph.addCayley (S : Set G))).coeff j •
                    (⟨A ^ (n - r + j),
                      Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) _⟩ :
                      integralSpectralAlgebra S)) := by
                simp
          rw [hAn]
          refine neg_mem (sum_mem fun j hj ↦ Submodule.smul_mem M _ (ih (n - r + j) ?_))
          have hj_lt : j < r := Finset.mem_range.mp hj
          omega
    intro y _
    have hy_mem : (y : Matrix G G ℤ) ∈ Algebra.adjoin ℤ ({A} : Set (Matrix G G ℤ)) := y.2
    rw [Algebra.adjoin_singleton_eq_range_aeval ℤ A] at hy_mem
    obtain ⟨p, hp⟩ := hy_mem
    change Polynomial.aeval A p = (y : Matrix G G ℤ) at hp
    have hy_eq : y = ∑ k ∈ p.support, p.coeff k •
        (⟨A ^ k, Subalgebra.pow_mem _ (adjMatrix_mem_integralSpectralAlgebra S) k⟩ :
          integralSpectralAlgebra S) := by
      apply Subtype.ext
      have hsub : p.support ⊆ Finset.range (p.natDegree + 1) := fun k hk ↦
        Finset.mem_range.mpr (Nat.lt_succ_of_le (Polynomial.le_natDegree_of_mem_supp k hk))
      rw [← hp, Polynomial.aeval_eq_sum_range, ← Finset.sum_subset hsub]
      · simp
      · intro k _ hk
        simp [Polynomial.notMem_support_iff.mp hk]
    rw [hy_eq]
    exact sum_mem fun k _ ↦ Submodule.smul_mem M _ (hpow_mem k)
  exact Module.Basis.mk hli hspan

/-- Entry evaluation of `integralSpectralAlgebraBasis`: the $i$-th basis element is $A^i$. -/
@[simp]
theorem integralSpectralAlgebraBasis_apply {G : Type*} [AddCommGroup G] [Fintype G]
    [DecidableEq G] (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj]
    (i : Fin (Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))))) :
    (integralSpectralAlgebraBasis S i : Matrix G G ℤ) =
      ((SimpleGraph.addCayley (S : Set G)).adjMatrix ℤ) ^ (i : ℕ) := by
  simp [integralSpectralAlgebraBasis]

/-- Proposition 22.1: the integral spectral algebra $\mathbb{Z}[A]$ is a
free $\mathbb{Z}$-module of rank equal to
$\dim_{\mathbb{Q}} \mathcal{A}_{\mathbb{Q}}(\mathrm{Cay}(G, S))$. -/
theorem finrank_integralSpectralAlgebra {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    (S : Finset G) [DecidableRel (SimpleGraph.addCayley (S : Set G)).Adj] :
    Module.finrank ℤ (integralSpectralAlgebra S) =
      Module.finrank ℚ (spectralAlgebra ℚ (SimpleGraph.addCayley (S : Set G))) := by
  rw [Module.finrank_eq_card_basis (integralSpectralAlgebraBasis S), Fintype.card_fin]

/-- Example 22.2: the minimal polynomial $X^3 - 4X = X(X-2)(X+2)$ of the $2$-cube $Q_2$ has
discriminant $256$. -/
theorem discr_minpoly_Q2 :
    Polynomial.discr (X ^ 3 - 4 * X : ℚ[X]) = 256 := by
  have hdeg : (X ^ 3 - 4 * X : ℚ[X]).degree = 3 := by
    compute_degree!
  rw [Polynomial.discr_of_degree_eq_three hdeg]
  simp only [coeff_sub, coeff_X_pow, coeff_mul_X, coeff_ofNat_zero]
  norm_num

end IntegralSpectralAlgebra

end Papers.arxiv_2609_09222

