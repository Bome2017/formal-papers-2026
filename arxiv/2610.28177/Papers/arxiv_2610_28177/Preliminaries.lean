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

public import PaperLib.Combinatorics.Hypergraph.PartiteMatching
public import PaperLib.Combinatorics.Hypergraph.TreeLike
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Papers.arxiv_2610_28177.Defs

import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.MvPolynomial.Funext

/-!
# Preliminaries on $k$-Partite Cayley Hypergraphs, Tensor Spectra, and Symmetric Forms

This module formalizes Section 2 of Bao–Fan–Liao, *Fourier Decomposition and E-Eigenvalues of
Hypergraph Polynomials over Finite Abelian Groups* (`arXiv:2610.28177v1`), developing:

1. **Basic invariants of Cayley and Fourier-dual hypergraphs**: $k$-partiteness, $k$-uniformity,
   homogeneity of hypergraph polynomials, pairwise disjointness and cardinality of
   `Hypergraph.kCayFourier`, and the explicit hypergraph polynomial `Hypergraph.poly_kCayFourier`.
2. **Basic properties of $\mathrm{k\text{-}Cay}(G, S)$**: vertex and edge counts, the canonical
   graph isomorphism between `Hypergraph.kCay G S 2` and `(SimpleGraph.biCay G S).toHypergraph`,
   linearity at $S = \bot, k = 3$, and non-linearity for $k \ge 4$ when $|G| > 1$.
3. **All-mode matrix products and Qi's orthogonal invariance theorem**: functoriality under matrix
   multiplication and identity, symmetry preservation, homogeneous evaluation and contraction laws
   under isometries, complexification compatibility, E- and Z-eigenpair and spectrum invariance,
   and orthogonal similarity equivalence.
4. **Polynomial forms, gradients, and symmetric tensor uniqueness**: the tensor polynomial map
   `Hypermatrix.polyOfTensor`, partial-derivative gradient identity for symmetric tensors,
   uniqueness of symmetric tensors over characteristic-zero fields, and the complex Cooper–Dutle
   gradient characterization of hypergraph E-eigenpairs.

## Main declarations

- `Hypergraph.kCay_isPartite`, `Hypergraph.kCay_isUniform`,
  `Hypergraph.IsUniform.poly_isHomogeneous`, `Hypergraph.kCayFourier_isPartite`,
  `Hypergraph.kCayFourier_isUniform`, `Hypergraph.kCayFourier_edgeSet_pairwise_disjoint`,
  `Hypergraph.kCayFourier_edgeSet_ncard`, `Hypergraph.poly_kCayFourier`.
- `Hypergraph.kCay_vertexSet_ncard`, `Hypergraph.kCay_edgeSet_ncard_of_pos`,
  `Hypergraph.kCay_edgeSet_ncard`, `Hypergraph.kCayTwoIsoBiCay`, `Hypergraph.kCay_two_iso_biCay`,
  `Hypergraph.kCay_bot_three_isLinear`, `Hypergraph.not_kCay_isLinear_of_four_le`.
- `Hypermatrix.IsSymmetric.allModeMatrixProd`, `Hypermatrix.allModeMatrixProd_one`,
  `Hypermatrix.allModeMatrixProd_mul`, `Hypermatrix.eval_allModeMatrixProd`,
  `Hypermatrix.eval_allModeMatrixProd_map_star`, `Hypermatrix.sum_sq_mulVec_of_orthogonal`,
  `Hypermatrix.contract_allModeMatrixProd_of_orthogonal`, `Hypermatrix.toComplex_allModeMatrixProd`,
  `Hypermatrix.isEEigenpair_allModeMatrixProd_iff`,
  `Hypermatrix.specE_allModeMatrixProd_of_orthogonal`,
  `Hypermatrix.specZ_allModeMatrixProd_of_orthogonal`,
  `Hypermatrix.AreOrthogonallySimilar`, `Hypermatrix.areOrthogonallySimilar_equivalence`,
  `Hypermatrix.qi_orthogonal_invariance_eEigenpair`,
  `Hypermatrix.qi_orthogonal_invariance_specE`,
  `Hypermatrix.qi_orthogonal_invariance_zEigenpair`,
  `Hypermatrix.qi_orthogonal_invariance_specZ`.
- `Hypermatrix.polyOfTensor`, `Hypermatrix.eval_polyOfTensor`,
  `Hypermatrix.pderiv_polyOfTensor_of_isSymmetric`,
  `Hypermatrix.eval_pderiv_polyOfTensor_of_isSymmetric`,
  `Hypermatrix.eq_of_isSymmetric_of_eval_eq`,
  `Hypergraph.eval_adjTensor_toComplex`, `Hypergraph.contract_adjTensor_toComplex`,
  `Hypergraph.isEEigenpair_adjTensor_iff_pderiv`.

## Source correspondence

- `arXiv:2610.28177v1` (Section 2):
  - Equations (2.1)–(2.2):
    `Hypergraph.IsUniform.poly_isHomogeneous`, `Hypergraph.poly_kCayFourier`.
  - Proposition 2.1: `Hypergraph.kCay_vertexSet_ncard`, `Hypergraph.kCay_edgeSet_ncard`,
    `Hypergraph.kCayTwoIsoBiCay`, `Hypergraph.kCay_two_iso_biCay`,
    `Hypergraph.kCay_bot_three_isLinear`, `Hypergraph.not_kCay_isLinear_of_four_le`.
  - Equation (2.3) and Theorem 2.2:
    `Hypermatrix.AreOrthogonallySimilar`, `Hypermatrix.qi_orthogonal_invariance_eEigenpair`,
    `Hypermatrix.qi_orthogonal_invariance_specE`,
    `Hypermatrix.qi_orthogonal_invariance_zEigenpair`,
    `Hypermatrix.qi_orthogonal_invariance_specZ`.
  - Equations (2.5)–(2.7):
    `Hypermatrix.polyOfTensor`, `Hypermatrix.pderiv_polyOfTensor_of_isSymmetric`,
    `Hypermatrix.eq_of_isSymmetric_of_eval_eq`, `Hypergraph.eval_adjTensor_toComplex`,
    `Hypergraph.contract_adjTensor_toComplex`, `Hypergraph.isEEigenpair_adjTensor_iff_pderiv`.
-/

@[expose] public section

open scoped BigOperators Matrix Hypergraph

namespace Papers.arxiv_2610_28177

/-! ### Section 1: Basic Properties of `kCay`, `kCayFourier`, and Hypergraph Polynomials -/

namespace Hypergraph

section BasicCayleyProperties

private lemma isPartite_of_edges_range_fst {α : Type*} {k : ℕ} {H : Hypergraph (Fin k × α)}
    (hV : V(H) = Set.univ)
    (hE : ∀ e ∈ E(H), ∃ f : Fin k → α, e = Set.range fun i : Fin k ↦ (i, f i)) :
    H.IsPartite k := by
  rw [Hypergraph.isPartite_def]
  refine ⟨fun i ↦ {x : Fin k × α | x.1 = i}, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro x hxi hxj
    exact hij (hxi.symm.trans hxj)
  · ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, hV, Set.mem_univ, iff_true]
    exact ⟨x.1, rfl⟩
  · intro e he i
    obtain ⟨f, rfl⟩ := hE e he
    refine ⟨(i, f i), ⟨⟨i, rfl⟩, rfl⟩, ?_⟩
    rintro v ⟨⟨j, rfl⟩, hvi⟩
    have hj : j = i := hvi
    subst hj
    rfl

private lemma disjoint_kCayFourier_edge_iff {G : Type*} [AddCommGroup G] {k : ℕ} (hk : 1 ≤ k)
    (χ₁ χ₂ : AddChar G ℂ) :
    Disjoint (Set.range fun i : Fin k ↦ (i, χ₁))
        (Set.range fun i : Fin k ↦ (i, χ₂)) ↔ χ₁ ≠ χ₂ := by
  constructor
  · intro hdisj heq
    subst heq
    have hmem : ((⟨0, hk⟩ : Fin k), χ₁) ∈ Set.range fun i : Fin k ↦ (i, χ₁) :=
      ⟨⟨0, hk⟩, rfl⟩
    exact Set.disjoint_left.mp hdisj hmem hmem
  · intro hne
    rw [Set.disjoint_left]
    rintro x ⟨i₁, rfl⟩ ⟨i₂, h2⟩
    exact hne (congrArg Prod.snd h2).symm

/-- The $k$-partite Cayley hypergraph `kCay G S k` is $k$-partite. -/
theorem kCay_isPartite (G : Type*) [AddCommGroup G] (S : AddSubgroup G) (k : ℕ) :
    (kCay G S k).IsPartite k :=
  isPartite_of_edges_range_fst (kCay_vertexSet G S k) fun _ he ↦ by
    obtain ⟨g, _, rfl⟩ := mem_kCay_edgeSet_iff.mp he
    exact ⟨g, rfl⟩

/-- The $k$-partite Cayley hypergraph `kCay G S k` is $k$-uniform. -/
theorem kCay_isUniform (G : Type*) [AddCommGroup G] (S : AddSubgroup G) (k : ℕ) :
    (kCay G S k).IsUniform k :=
  (kCay_isPartite G S k).isUniform

/-- The hypergraph polynomial of a $k$-uniform hypergraph is homogeneous of degree $k$. -/
theorem IsUniform.poly_isHomogeneous {V : Type*} [Fintype V] (R : Type*) [CommSemiring R]
    {H : Hypergraph V} {k : ℕ} (hU : H.IsUniform k) :
    (poly R H).IsHomogeneous k := by
  rw [poly_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun e he ↦ ?_
  have hprod :
      (∏ v ∈ e, MvPolynomial.X (R := R) v).IsHomogeneous (∑ _v ∈ e, 1) :=
    MvPolynomial.IsHomogeneous.prod e (fun v ↦ MvPolynomial.X (R := R) v) (fun _ ↦ 1)
      fun _ _ ↦ MvPolynomial.isHomogeneous_X R _
  simpa [Finset.sum_const, nsmul_eq_mul, hU.card_eq_of_mem_edgeFinset he] using hprod

/-- The Fourier-dual hypergraph `kCayFourier G S k` is $k$-partite. -/
theorem kCayFourier_isPartite (G : Type*) [AddCommGroup G] (S : AddSubgroup G) (k : ℕ) :
    (kCayFourier G S k).IsPartite k :=
  isPartite_of_edges_range_fst (kCayFourier_vertexSet G S k) fun _ he ↦ by
    obtain ⟨χ, _, rfl⟩ := mem_kCayFourier_edgeSet_iff.mp he
    exact ⟨fun _ ↦ χ, rfl⟩

/-- The Fourier-dual hypergraph `kCayFourier G S k` is $k$-uniform. -/
theorem kCayFourier_isUniform (G : Type*) [AddCommGroup G] (S : AddSubgroup G) (k : ℕ) :
    (kCayFourier G S k).IsUniform k :=
  (kCayFourier_isPartite G S k).isUniform

/-- Distinct hyperedges of `kCayFourier G S k` (`1 ≤ k`) are pairwise disjoint. -/
theorem kCayFourier_edgeSet_pairwise_disjoint {G : Type*} [AddCommGroup G]
    (S : AddSubgroup G) {k : ℕ} (hk : 1 ≤ k) :
    E(kCayFourier G S k).Pairwise Disjoint := by
  intro e₁ he₁ e₂ he₂ hne
  obtain ⟨χ₁, _, rfl⟩ := mem_kCayFourier_edgeSet_iff.mp he₁
  obtain ⟨χ₂, _, rfl⟩ := mem_kCayFourier_edgeSet_iff.mp he₂
  have hχ : χ₁ ≠ χ₂ := fun h ↦ hne (by rw [h])
  exact (disjoint_kCayFourier_edge_iff hk χ₁ χ₂).mpr hχ

/-- For `1 ≤ k`, the number of hyperedges of `kCayFourier G S k` equals the cardinality of the
orthogonal annihilator $S^\perp$. -/
theorem kCayFourier_edgeSet_ncard (G : Type*) [AddCommGroup G]
    (S : AddSubgroup G) {k : ℕ} (hk : 1 ≤ k) :
    E(kCayFourier G S k).ncard = Nat.card S.orthogonalAnnihilator := by
  let edgeOf : AddChar G ℂ → Set (Fin k × AddChar G ℂ) :=
    fun χ ↦ Set.range fun i : Fin k ↦ (i, χ)
  have hinj : Function.Injective edgeOf := fun χ₁ χ₂ h ↦ by
    have hmem : ((⟨0, hk⟩ : Fin k), χ₁) ∈ edgeOf χ₂ := h ▸ ⟨⟨0, hk⟩, rfl⟩
    obtain ⟨_, hi⟩ := hmem
    exact (congrArg Prod.snd hi).symm
  have himg : E(kCayFourier G S k) = edgeOf '' (S.orthogonalAnnihilator : Set (AddChar G ℂ)) := by
    ext e
    rw [mem_kCayFourier_edgeSet_iff, Set.mem_image]
    exact ⟨fun ⟨χ, hχ, he⟩ ↦ ⟨χ, hχ, he.symm⟩, fun ⟨χ, hχ, he⟩ ↦ ⟨χ, hχ, he.symm⟩⟩
  rw [himg, Set.ncard_image_of_injective _ hinj, ← Nat.card_coe_set_eq]
  rfl

/-- Explicit hypergraph polynomial of `kCayFourier G S k` (`1 ≤ k`) as a sum of monomials indexed
by characters in $S^\perp$. -/
theorem poly_kCayFourier (G : Type*) [AddCommGroup G] [Finite G] (S : AddSubgroup G)
    {k : ℕ} (hk : 1 ≤ k) (R : Type*) [CommSemiring R] :
    poly R (kCayFourier G S k) =
      ∑ χ ∈ (by classical exact Finset.univ.filter (· ∈ S.orthogonalAnnihilator)),
        ∏ i : Fin k, MvPolynomial.X (i, χ) := by
  classical
  rw [poly_def]
  let edgeFinsetOf : AddChar G ℂ → Finset (Fin k × AddChar G ℂ) :=
    fun χ ↦ Finset.univ.image fun i : Fin k ↦ (i, χ)
  have hcoe (χ : AddChar G ℂ) :
      (edgeFinsetOf χ : Set (Fin k × AddChar G ℂ)) = Set.range fun i : Fin k ↦ (i, χ) := by
    ext x
    simp [edgeFinsetOf]
  refine Finset.sum_bij (fun e _ ↦ (Classical.choose (mem_kCayFourier_edgeSet_iff.mp
      (Hypergraph.mem_edgeFinset.mp ‹_›)))) ?_ ?_ ?_ ?_
  · intro e he
    have hspec :=
      Classical.choose_spec (mem_kCayFourier_edgeSet_iff.mp (Hypergraph.mem_edgeFinset.mp he))
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hspec.1⟩
  · intro e₁ he₁ e₂ he₂ hχ
    have hs₁ :=
      Classical.choose_spec (mem_kCayFourier_edgeSet_iff.mp (Hypergraph.mem_edgeFinset.mp he₁))
    have hs₂ :=
      Classical.choose_spec (mem_kCayFourier_edgeSet_iff.mp (Hypergraph.mem_edgeFinset.mp he₂))
    exact Finset.coe_injective (hs₁.2.trans (hχ ▸ hs₂.2.symm))
  · intro χ hχ
    have hχS : χ ∈ S.orthogonalAnnihilator := (Finset.mem_filter.mp hχ).2
    have hmem : edgeFinsetOf χ ∈ (kCayFourier G S k).edgeFinset :=
      Hypergraph.mem_edgeFinset.mpr (mem_kCayFourier_edgeSet_iff.mpr ⟨χ, hχS, hcoe χ⟩)
    refine ⟨edgeFinsetOf χ, hmem, ?_⟩
    set χ' := Classical.choose (mem_kCayFourier_edgeSet_iff.mp (Hypergraph.mem_edgeFinset.mp hmem))
    have hs' :=
      Classical.choose_spec (mem_kCayFourier_edgeSet_iff.mp (Hypergraph.mem_edgeFinset.mp hmem))
    have hset : Set.range (fun i : Fin k ↦ (i, χ')) = Set.range (fun i : Fin k ↦ (i, χ)) :=
      hs'.2.symm.trans (hcoe χ)
    have hpt : ((⟨0, hk⟩ : Fin k), χ') ∈ Set.range fun i : Fin k ↦ (i, χ) :=
      hset ▸ ⟨⟨0, hk⟩, rfl⟩
    obtain ⟨_, hi⟩ := hpt
    exact (congrArg Prod.snd hi).symm
  · intro e he
    have hs :=
      Classical.choose_spec (mem_kCayFourier_edgeSet_iff.mp (Hypergraph.mem_edgeFinset.mp he))
    set χ := Classical.choose (mem_kCayFourier_edgeSet_iff.mp (Hypergraph.mem_edgeFinset.mp he))
    have he_eq : e = edgeFinsetOf χ := Finset.coe_injective (hs.2.trans (hcoe χ).symm)
    rw [he_eq]
    refine Finset.prod_image fun i _ j _ hij ↦ congrArg Prod.fst hij

end BasicCayleyProperties

/-! ### Section 2: Basic Structural Properties of `kCay` -/

section PropositionBasic

/-- Vertex cardinality of `kCay G S k`: $|V(\mathrm{k\text{-}Cay}(G, S))| = k|G|$. -/
theorem kCay_vertexSet_ncard (G : Type*) [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) (k : ℕ) :
    V(kCay G S k).ncard = k * Fintype.card G := by
  rw [kCay_vertexSet, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_prod,
    Fintype.card_fin]

private lemma range_kCay_eq_iff {α : Type*} {k : ℕ} {g₁ g₂ : Fin k → α} :
    (Set.range fun i : Fin k ↦ (i, g₁ i)) = (Set.range fun i : Fin k ↦ (i, g₂ i)) ↔
      g₁ = g₂ := by
  refine ⟨fun h ↦ funext fun i ↦ ?_, fun h ↦ by rw [h]⟩
  have hmem : (i, g₁ i) ∈ Set.range fun j : Fin k ↦ (j, g₂ j) := h ▸ Set.mem_range_self i
  obtain ⟨j, hj⟩ := hmem
  have hij : j = i := congrArg Prod.fst hj
  subst hij
  exact (congrArg Prod.snd hj).symm

/-- Hyperedge cardinality of `kCay G S k` for `1 ≤ k`:
$|E(\mathrm{k\text{-}Cay}(G, S))| = |S|\,|G|^{k-1}$. -/
theorem kCay_edgeSet_ncard_of_pos (G : Type*) [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 1 ≤ k) :
    E(kCay G S k).ncard = Nat.card S * Fintype.card G ^ (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel]
  let mkFun : S × (Fin m → G) → Fin (m + 1) → G :=
    fun st ↦ Fin.cons ((st.1 : G) - ∑ j : Fin m, st.2 j) st.2
  have hmkFun_mem (st : S × (Fin m → G)) :
      (Set.range fun i : Fin (m + 1) ↦ (i, mkFun st i)) ∈ E(kCay G S (m + 1)) :=
    range_mem_kCay_edgeSet (by
      rw [Fin.sum_univ_succ]
      change ((st.1 : G) - ∑ j : Fin m, st.2 j) + ∑ j : Fin m, st.2 j ∈ S
      rw [sub_add_cancel]
      exact st.1.2)
  let tupleEquiv : E(kCay G S (m + 1)) ≃ (S × (Fin m → G)) :=
    { toFun := fun e ↦ by
        have hmem := mem_kCay_edgeSet_iff.mp e.2
        exact (⟨∑ i : Fin (m + 1), Classical.choose hmem i, (Classical.choose_spec hmem).1⟩,
          Fin.tail (Classical.choose hmem))
      invFun := fun st ↦
        ⟨Set.range fun i : Fin (m + 1) ↦ (i, mkFun st i), hmkFun_mem st⟩
      left_inv := fun e ↦ by
        apply Subtype.ext
        have hmem := mem_kCay_edgeSet_iff.mp e.2
        set g := Classical.choose hmem
        have hg := Classical.choose_spec hmem
        have hcons :
            Fin.cons ((∑ i : Fin (m + 1), g i) - ∑ j : Fin m, Fin.tail g j) (Fin.tail g) = g := by
          rw [Fin.sum_univ_succ]
          change Fin.cons ((g 0 + ∑ j : Fin m, g j.succ) - ∑ j : Fin m, g j.succ)
            (Fin.tail g) = g
          rw [add_sub_cancel_right]
          exact Fin.cons_self_tail g
        change (Set.range fun i : Fin (m + 1) ↦ (i, mkFun _ i)) = e.1
        dsimp only [mkFun]
        rw [hcons]
        exact hg.2.symm
      right_inv := fun ⟨s, t⟩ ↦ by
        let g : Fin (m + 1) → G := Fin.cons ((s : G) - ∑ j : Fin m, t j) t
        have hmem : (Set.range fun i : Fin (m + 1) ↦ (i, g i)) ∈ E(kCay G S (m + 1)) :=
          range_mem_kCay_edgeSet (by
            rw [Fin.sum_univ_succ]
            simp only [g, Fin.cons_zero, Fin.cons_succ, sub_add_cancel]
            exact s.2)
        have hg_eq : Classical.choose (mem_kCay_edgeSet_iff.mp hmem) = g :=
          range_kCay_eq_iff.mp (Classical.choose_spec (mem_kCay_edgeSet_iff.mp hmem)).2.symm
        ext1
        · apply Subtype.ext
          change ∑ i : Fin (m + 1), Classical.choose (mem_kCay_edgeSet_iff.mp hmem) i = (s : G)
          rw [hg_eq, Fin.sum_univ_succ]
          simp [g]
        · funext j
          change Fin.tail (Classical.choose (mem_kCay_edgeSet_iff.mp hmem)) j = t j
          rw [hg_eq]
          rfl }
  rw [← Nat.card_coe_set_eq, Nat.card_congr tupleEquiv, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fin m → G), Fintype.card_fun, Fintype.card_fin]

/-- Hyperedge cardinality of `kCay G S k` for `2 ≤ k`:
$|E(\mathrm{k\text{-}Cay}(G, S))| = |S|\,|G|^{k-1}$. -/
theorem kCay_edgeSet_ncard (G : Type*) [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 2 ≤ k) :
    E(kCay G S k).ncard = Nat.card S * Fintype.card G ^ (k - 1) :=
  kCay_edgeSet_ncard_of_pos G S (by omega)

/-- Explicit hypergraph isomorphism between `kCay G S 2` and `(SimpleGraph.biCay G S).toHypergraph`,
mapping `(0, g₁) ↦ (g₁, 0)` and `(1, g₂) ↦ (-g₂, 1)`. -/
def kCayTwoIsoBiCay (G : Type*) [AddCommGroup G] (S : AddSubgroup G) :
    (kCay G S 2).Iso (SimpleGraph.biCay G (S : Set G)).toHypergraph :=
  let toEquiv : V(kCay G S 2) ≃ V((SimpleGraph.biCay G (S : Set G)).toHypergraph) :=
    { toFun := fun v ↦
        ⟨if v.1.1 = 0 then (v.1.2, 0) else (-v.1.2, 1),
          by rw [SimpleGraph.toHypergraph_vertexSet]; exact Set.mem_univ _⟩
      invFun := fun w ↦
        ⟨if w.1.2 = 0 then (0, w.1.1) else (1, -w.1.1),
          by rw [kCay_vertexSet]; exact Set.mem_univ _⟩
      left_inv := fun ⟨⟨i, g⟩, _⟩ ↦ Subtype.ext (by fin_cases i <;> simp)
      right_inv := fun ⟨⟨g, i⟩, _⟩ ↦ Subtype.ext (by fin_cases i <;> simp) }
  have hto1 (g : G) (hv : ((1 : Fin 2), g) ∈ V(kCay G S 2)) :
      (toEquiv ⟨(1, g), hv⟩ : G × Fin 2) = (-g, 1) := by
    change (if (1 : Fin 2) = 0 then (g, 0) else (-g, 1)) = (-g, 1)
    simp
  have hinv0 (g : G) (hw : (g, (0 : Fin 2)) ∈ V((SimpleGraph.biCay G (S : Set G)).toHypergraph)) :
      (toEquiv.symm ⟨(g, 0), hw⟩ : Fin 2 × G) = (0, g) := by
    change (if (0 : Fin 2) = 0 then (0, g) else (1, -g)) = (0, g)
    simp
  have hinv1 (g : G) (hw : (g, (1 : Fin 2)) ∈ V((SimpleGraph.biCay G (S : Set G)).toHypergraph)) :
      (toEquiv.symm ⟨(g, 1), hw⟩ : Fin 2 × G) = (1, -g) := by
    change (if (1 : Fin 2) = 0 then (0, g) else (1, -g)) = (1, -g)
    simp
  Hypergraph.Iso.ofBijectiveEdges toEquiv
    (fun e he ↦ by
      obtain ⟨g, hgS, rfl⟩ := mem_kCay_edgeSet_iff.mp he
      have himg : Hypergraph.mapSet toEquiv
          (Set.range fun i : Fin 2 ↦ (i, g i)) = {(g 0, 0), (-g 1, 1)} := by
        ext w
        rw [Hypergraph.mem_mapSet_iff]
        constructor
        · rintro ⟨⟨⟨i, x⟩, _⟩, ⟨j, hj⟩, rfl⟩
          have hij : j = i := congrArg Prod.fst hj
          have hgx : g j = x := congrArg Prod.snd hj
          rw [← hij, ← hgx]
          fin_cases j
          · exact Set.mem_insert _ _
          · exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
        · rintro (rfl | h)
          · refine ⟨⟨(0, g 0), kCay_vertexSet G S 2 ▸ Set.mem_univ _⟩, ⟨0, rfl⟩, rfl⟩
          · rw [Set.mem_singleton_iff] at h
            subst h
            exact ⟨⟨(1, g 1), kCay_vertexSet G S 2 ▸ Set.mem_univ _⟩, ⟨1, rfl⟩, hto1 (g 1) _⟩
      rw [himg, SimpleGraph.pair_mem_toHypergraph_edgeSet_iff, SimpleGraph.biCay_adj_zero_one]
      have hneg : -g 1 - g 0 = -(g 0 + g 1) := by abel
      rw [hneg, SetLike.mem_coe, S.neg_mem_iff]
      simpa [Fin.sum_univ_two] using hgS)
    (fun f hf ↦ by
      rw [SimpleGraph.toHypergraph_edgeSet] at hf
      obtain ⟨⟨u₁, u₂⟩, ⟨v₁, v₂⟩, huv, rfl⟩ := hf
      have hcase : ∃ g₁ g₂ : G, g₁ + g₂ ∈ S ∧
          {(u₁, u₂), (v₁, v₂)} = ({(g₁, 0), (-g₂, 1)} : Set (G × Fin 2)) := by
        rcases SimpleGraph.biCay_adj.mp huv with ⟨hu0, hv1, hs⟩ | ⟨hu1, hv0, hs⟩
        · dsimp only at hu0 hv1 hs
          subst hu0 hv1
          refine ⟨u₁, -v₁, ?_, by simp⟩
          have hsum : u₁ + -v₁ = -(v₁ - u₁) := by abel
          rw [hsum]; exact S.neg_mem hs
        · dsimp only at hu1 hv0 hs
          subst hu1 hv0
          refine ⟨v₁, -u₁, ?_, by rw [Set.pair_comm]; simp⟩
          have hsum : v₁ + -u₁ = -(u₁ - v₁) := by abel
          rw [hsum]; exact S.neg_mem hs
      obtain ⟨g₁, g₂, hsum, hp⟩ := hcase
      rw [hp]
      have himg : Hypergraph.mapSet toEquiv.symm
          ({(g₁, 0), (-g₂, 1)} : Set (G × Fin 2)) = Set.range fun i : Fin 2 ↦ (i, ![g₁, g₂] i) := by
        ext x
        rw [Hypergraph.mem_mapSet_iff]
        constructor
        · rintro ⟨⟨⟨a, b⟩, hw⟩, (h1 | h2), rfl⟩
          · have ha : a = g₁ := congrArg Prod.fst h1
            have hb : b = 0 := congrArg Prod.snd h1
            rw [ha, hb]
            exact ⟨0, by simpa using (hinv0 g₁ (by rw [← ha, ← hb]; exact hw)).symm⟩
          · rw [Set.mem_singleton_iff] at h2
            have ha : a = -g₂ := congrArg Prod.fst h2
            have hb : b = 1 := congrArg Prod.snd h2
            rw [ha, hb]
            exact ⟨1, by simpa using (hinv1 (-g₂) (by rw [← ha, ← hb]; exact hw)).symm⟩
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact ⟨⟨(g₁, 0), SimpleGraph.toHypergraph_vertexSet _ ▸ Set.mem_univ _⟩,
              Set.mem_insert _ _, hinv0 g₁ _⟩
          · exact ⟨⟨(-g₂, 1), SimpleGraph.toHypergraph_vertexSet _ ▸ Set.mem_univ _⟩,
              Set.mem_insert_of_mem _ (Set.mem_singleton _), by simpa using hinv1 (-g₂) _⟩
      rw [himg]
      exact range_mem_kCay_edgeSet (by simpa [Fin.sum_univ_two] using hsum))

/-- When `k = 2`, `kCay G S 2` is isomorphic to `(SimpleGraph.biCay G S).toHypergraph`. -/
theorem kCay_two_iso_biCay (G : Type*) [AddCommGroup G] (S : AddSubgroup G) :
    Nonempty ((kCay G S 2).Iso (SimpleGraph.biCay G (S : Set G)).toHypergraph) :=
  ⟨kCayTwoIsoBiCay G S⟩

private lemma eq_of_sum_three_eq {G : Type*} [AddCommGroup G] {g₁ g₂ : Fin 3 → G}
    (h1 : g₁ 0 + g₁ 1 + g₁ 2 = 0) (h2 : g₂ 0 + g₂ 1 + g₂ 2 = 0) {i j : Fin 3} (hij : i ≠ j)
    (hi : g₁ i = g₂ i) (hj : g₁ j = g₂ j) : g₁ = g₂ := by
  have h012 : g₁ 0 + g₁ 1 + g₁ 2 = g₂ 0 + g₂ 1 + g₂ 2 := h1.trans h2.symm
  have h01 (a : g₁ 0 = g₂ 0) (b : g₁ 1 = g₂ 1) : g₁ 2 = g₂ 2 := by simpa [a, b] using h012
  have h02 (a : g₁ 0 = g₂ 0) (b : g₁ 2 = g₂ 2) : g₁ 1 = g₂ 1 := by simpa [a, b] using h012
  have h12 (a : g₁ 1 = g₂ 1) (b : g₁ 2 = g₂ 2) : g₁ 0 = g₂ 0 := by simpa [a, b] using h012
  revert hi hj
  fin_cases i <;> fin_cases j <;> try exact (hij rfl).elim
  all_goals
    intro hi hj; funext t; fin_cases t <;>
      first | exact hi | exact hj | exact h01 hi hj | exact h01 hj hi |
        exact h02 hi hj | exact h02 hj hi | exact h12 hi hj | exact h12 hj hi

/-- When `S = ⊥` and `k = 3`, `kCay G ⊥ 3` is linear. -/
theorem kCay_bot_three_isLinear (G : Type*) [AddCommGroup G] :
    (kCay G ⊥ 3).IsLinear := by
  rw [Hypergraph.isLinear_def]
  intro e₁ he₁ e₂ he₂ hne x hx y hy
  obtain ⟨g₁, hg₁, rfl⟩ := mem_kCay_edgeSet_iff.mp he₁
  obtain ⟨g₂, hg₂, rfl⟩ := mem_kCay_edgeSet_iff.mp he₂
  rw [AddSubgroup.mem_bot, Fin.sum_univ_three] at hg₁ hg₂
  obtain ⟨⟨i₁, hi₁⟩, ⟨i₂, hi₂⟩⟩ := hx
  obtain ⟨⟨j₁, hj₁⟩, ⟨j₂, hj₂⟩⟩ := hy
  have hij_i : i₁ = i₂ := congrArg Prod.fst (hi₁.trans hi₂.symm)
  have hij_j : j₁ = j₂ := congrArg Prod.fst (hj₁.trans hj₂.symm)
  subst hij_i hij_j
  have hgi : g₁ i₁ = g₂ i₁ := congrArg Prod.snd (hi₁.trans hi₂.symm)
  have hgj : g₁ j₁ = g₂ j₁ := congrArg Prod.snd (hj₁.trans hj₂.symm)
  by_cases hij : i₁ = j₁
  · subst hij; exact hi₁.symm.trans hj₁
  · exact absurd (range_kCay_eq_iff.mpr (eq_of_sum_three_eq hg₁ hg₂ hij hgi hgj)) hne

/-- If `4 ≤ k` and `1 < Fintype.card G`, then `kCay G S k` is not linear. -/
theorem not_kCay_isLinear_of_four_le (G : Type*) [AddCommGroup G] [Fintype G]
    (S : AddSubgroup G) {k : ℕ} (hk : 4 ≤ k) (hG : 1 < Fintype.card G) :
    ¬ (kCay G S k).IsLinear := by
  intro hlin
  obtain ⟨h, hh⟩ : ∃ h : G, h ≠ 0 := by
    have hnt : Nontrivial G := Fintype.one_lt_card_iff_nontrivial.mp hG
    exact exists_ne 0
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  let i₂ : Fin k := ⟨2, by omega⟩
  let i₃ : Fin k := ⟨3, by omega⟩
  have hi₀₁ : i₀ ≠ i₁ := by intro heq; have := congrArg Fin.val heq; simp [i₀, i₁] at this
  have hi₂₃ : i₂ ≠ i₃ := by intro heq; have := congrArg Fin.val heq; simp [i₂, i₃] at this
  let g₁ : Fin k → G := fun _ ↦ 0
  let g₂ : Fin k → G := fun i ↦ if i = i₀ then h else if i = i₁ then -h else 0
  have hg₁ : (∑ i : Fin k, g₁ i) ∈ S := by simp [g₁, S.zero_mem]
  have hg₂ : (∑ i : Fin k, g₂ i) ∈ S := by
    have hsum : ∑ i : Fin k, g₂ i = 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀),
        ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hi₀₁.symm, Finset.mem_univ i₁⟩)]
      have hrest : ∑ i ∈ (Finset.univ.erase i₀).erase i₁, g₂ i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          have hi₁ : i ≠ i₁ := (Finset.mem_erase.mp hi).1
          have hi₀ : i ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
          simp [g₂, hi₀, hi₁]
      simp [g₂, hi₀₁.symm, hrest]
    rw [hsum]
    exact S.zero_mem
  let e₁ : Set (Fin k × G) := Set.range fun i : Fin k ↦ (i, g₁ i)
  let e₂ : Set (Fin k × G) := Set.range fun i : Fin k ↦ (i, g₂ i)
  have hne : e₁ ≠ e₂ := by
    intro heq
    have hmem : (i₀, (0 : G)) ∈ e₂ := heq ▸ ⟨i₀, rfl⟩
    obtain ⟨j, hj⟩ := hmem
    have hij : j = i₀ := congrArg Prod.fst hj
    subst hij
    have h0 : h = 0 := by simpa [g₂] using congrArg Prod.snd hj
    exact hh h0
  have hsub := hlin.inter_subsingleton (range_mem_kCay_edgeSet hg₁)
    (range_mem_kCay_edgeSet hg₂) hne
  have hi₂₀ : i₂ ≠ i₀ := by intro heq; have := congrArg Fin.val heq; simp [i₂, i₀] at this
  have hi₂₁ : i₂ ≠ i₁ := by intro heq; have := congrArg Fin.val heq; simp [i₂, i₁] at this
  have hi₃₀ : i₃ ≠ i₀ := by intro heq; have := congrArg Fin.val heq; simp [i₃, i₀] at this
  have hi₃₁ : i₃ ≠ i₁ := by intro heq; have := congrArg Fin.val heq; simp [i₃, i₁] at this
  have hm₂ : (i₂, (0 : G)) ∈ e₁ ∩ e₂ :=
    ⟨⟨i₂, rfl⟩, ⟨i₂, by simp [g₂, hi₂₀, hi₂₁]⟩⟩
  have hm₃ : (i₃, (0 : G)) ∈ e₁ ∩ e₂ :=
    ⟨⟨i₃, rfl⟩, ⟨i₃, by simp [g₂, hi₃₀, hi₃₁]⟩⟩
  exact hi₂₃ (congrArg Prod.fst (hsub hm₂ hm₃))

end PropositionBasic

end Hypergraph

/-! ### Section 3: All-Mode Matrix Products and Qi's Orthogonal Invariance -/

namespace Hypermatrix

section ModeProductProperties

/-- All-mode matrix multiplication preserves tensor symmetry. -/
theorem IsSymmetric.allModeMatrixProd {r : ℕ} {V W R : Type*} [Fintype V] [CommSemiring R]
    (P : Matrix W V R) {A : Hypermatrix r V R} (hA : A.IsSymmetric) :
    (allModeMatrixProd P A).IsSymmetric := by
  intro σ i
  rw [allModeMatrixProd_apply, allModeMatrixProd_apply]
  let e : (Fin r → V) ≃ (Fin r → V) :=
    { toFun := fun j ↦ j ∘ σ
      invFun := fun j ↦ j ∘ σ.symm
      left_inv := fun j ↦ funext fun l ↦ by simp
      right_inv := fun j ↦ funext fun l ↦ by simp }
  rw [← Equiv.sum_comp e]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hprod : (∏ l : Fin r, P ((i ∘ σ) l) (e j l)) = ∏ l : Fin r, P (i l) (j l) :=
    Fintype.prod_equiv σ _ _ fun _ ↦ rfl
  have hsymm : A (e j) = A j := hA σ j
  rw [hprod, hsymm]

/-- All-mode multiplication by the identity matrix fixes every hypermatrix. -/
theorem allModeMatrixProd_one {r : ℕ} {V R : Type*} [Fintype V] [DecidableEq V] [CommSemiring R]
    (A : Hypermatrix r V R) :
    allModeMatrixProd (1 : Matrix V V R) A = A := by
  funext i
  rw [allModeMatrixProd_apply, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : ∃ l : Fin r, i l ≠ j l := by
      by_contra hall
      push Not at hall
      exact hji (funext hall).symm
    obtain ⟨l, hl⟩ := hne
    have hprod : (∏ t : Fin r, (1 : Matrix V V R) (i t) (j t)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ l) (by simp [hl])
    rw [hprod, zero_mul]
  · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- All-mode matrix multiplication is compatible with matrix multiplication. -/
theorem allModeMatrixProd_mul {r : ℕ} {U V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (Q : Matrix U V R) (P : Matrix V W R) (A : Hypermatrix r W R) :
    allModeMatrixProd (Q * P) A = allModeMatrixProd Q (allModeMatrixProd P A) := by
  funext i
  rw [allModeMatrixProd_apply, allModeMatrixProd_apply]
  have hexp : ∀ k : Fin r → W,
      (∏ l : Fin r, (Q * P) (i l) (k l)) * A k =
        ∑ j : Fin r → V, ((∏ l : Fin r, Q (i l) (j l)) * (∏ l : Fin r, P (j l) (k l))) * A k :=
    fun k ↦ by
      simp_rw [Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.prod_mul_distrib]
  simp_rw [hexp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [allModeMatrixProd_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- Homogeneous evaluation of `allModeMatrixProd P A` at `y` equals `eval A (Pᵀ *ᵥ y)`. -/
theorem eval_allModeMatrixProd {r : ℕ} {V W R : Type*} [Fintype V] [Fintype W] [CommSemiring R]
    (P : Matrix W V R) (A : Hypermatrix r V R) (y : W → R) :
    Hypermatrix.eval (allModeMatrixProd P A) y = Hypermatrix.eval A (Pᵀ *ᵥ y) := by
  rw [Hypermatrix.eval_def, Hypermatrix.eval_def]
  simp_rw [allModeMatrixProd_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hterm : ∀ i : Fin r → W,
      (∏ l : Fin r, P (i l) (j l)) * A j * ∏ l : Fin r, y (i l) =
        A j * ∏ l : Fin r, P (i l) (j l) * y (i l) := fun i ↦ by
    rw [Finset.prod_mul_distrib]; ring
  simp_rw [hterm, ← Finset.mul_sum]
  congr 1
  simp_rw [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
  exact (Fintype.prod_sum fun l (i : W) ↦ P i (j l) * y i).symm

/-- Homogeneous evaluation of `allModeMatrixProd (P.map star) A` at `y` equals
`eval A (Pᴴ *ᵥ y)`. -/
theorem eval_allModeMatrixProd_map_star {r : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] [Star R] (P : Matrix W V R) (A : Hypermatrix r V R) (y : W → R) :
    Hypermatrix.eval (allModeMatrixProd (P.map star) A) y = Hypermatrix.eval A (Pᴴ *ᵥ y) := by
  rw [eval_allModeMatrixProd]
  rfl

/-- An isometric matrix `P` (`Pᵀ * P = 1`) preserves the bilinear sum of squares. -/
theorem sum_sq_mulVec_of_orthogonal {V W R : Type*} [Fintype V] [Fintype W] [CommSemiring R]
    [DecidableEq V] {P : Matrix W V R} (hP : Pᵀ * P = 1) (x : V → R) :
    ∑ w : W, (P *ᵥ x) w ^ 2 = ∑ v : V, x v ^ 2 := by
  have h1 : ∑ w : W, (P *ᵥ x) w ^ 2 = (P *ᵥ x) ⬝ᵥ (P *ᵥ x) := by
    simp only [dotProduct, sq]
  have h2 : ∑ v : V, x v ^ 2 = x ⬝ᵥ x := by
    simp only [dotProduct, sq]
  rw [h1, h2, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hP,
    Matrix.one_mulVec]

/-- Contraction commutes with left-isometric all-mode matrix multiplication (`1 ≤ r`,
`Pᵀ * P = 1`). -/
theorem contract_allModeMatrixProd_of_orthogonal {r : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [CommSemiring R] (hr : 1 ≤ r) {P : Matrix W V R} (hP : Pᵀ * P = 1)
    (A : Hypermatrix r V R) (x : V → R) :
    Hypermatrix.contract (allModeMatrixProd P A) (P *ᵥ x) = P *ᵥ Hypermatrix.contract A x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  funext w
  rw [Hypermatrix.contract_apply_succ, Matrix.mulVec, dotProduct]
  have hterm : ∀ m : Fin k → W,
      allModeMatrixProd P A (Fin.cons w m) * ∏ l : Fin k, (P *ᵥ x) (m l) =
        ∑ v : V, ∑ m' : Fin k → V,
          (P w v * A (Fin.cons v m')) * ∏ l : Fin k, P (m l) (m' l) * (P *ᵥ x) (m l) :=
    fun m ↦ by
      rw [allModeMatrixProd_apply, ← Equiv.sum_comp Hypermatrix.equivCons, Fintype.sum_prod_type,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m' _ ↦ ?_
      have heq : Hypermatrix.equivCons (v, m') = Fin.cons v m' := rfl
      rw [heq, Fin.prod_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, Finset.prod_mul_distrib]
      ring
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [Finset.sum_comm]
  simp_rw [Hypermatrix.contract_apply_succ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m' _ ↦ ?_
  have hpull : (∑ m : Fin k → W,
      P w v * A (Fin.cons v m') * ∏ l : Fin k, P (m l) (m' l) * (P *ᵥ x) (m l)) =
      P w v * A (Fin.cons v m') *
        ∑ m : Fin k → W, ∏ l : Fin k, P (m l) (m' l) * (P *ᵥ x) (m l) := by
    rw [Finset.mul_sum]
  rw [hpull, ← Fintype.prod_sum fun l (m : W) ↦ P m (m' l) * (P *ᵥ x) m]
  have hcol : ∀ l : Fin k, ∑ m : W, P m (m' l) * (P *ᵥ x) m = x (m' l) := fun l ↦ by
    have hmul : ∑ m : W, P m (m' l) * (P *ᵥ x) m = (Pᵀ *ᵥ (P *ᵥ x)) (m' l) := rfl
    rw [hmul, Matrix.mulVec_mulVec, hP, Matrix.one_mulVec]
  simp_rw [hcol]
  ring

/-- Complexification commutes with all-mode matrix multiplication. -/
theorem toComplex_allModeMatrixProd {r : ℕ} {V W : Type*} [Fintype V] (P : Matrix W V ℝ)
    (A : Hypermatrix r V ℝ) :
    (allModeMatrixProd P A).toComplex =
      allModeMatrixProd (P.map ((↑) : ℝ → ℂ)) A.toComplex := by
  funext i
  simp [Hypermatrix.toComplex_apply, allModeMatrixProd_apply]

private lemma isEEigenpair_allModeMatrixProd_mp {r : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [CommRing R] [Nontrivial R] (hr : 1 ≤ r) {P : Matrix W V R}
    (hPtP : Pᵀ * P = 1) {A : Hypermatrix r V R} {lam : R} {x : V → R}
    (hx : IsEEigenpair A lam x) :
    IsEEigenpair (allModeMatrixProd P A) lam (P *ᵥ x) := by
  rw [isEEigenpair_iff] at hx ⊢
  have hnorm : ∑ w : W, (P *ᵥ x) w ^ 2 = 1 :=
    (sum_sq_mulVec_of_orthogonal hPtP x).trans hx.2.2
  have hne : P *ᵥ x ≠ 0 := fun h0 ↦ by
    have hsum0 : ∑ w : W, (P *ᵥ x) w ^ 2 = 0 := by simp [h0]
    exact zero_ne_one (hsum0.symm.trans hnorm)
  refine ⟨hne, ?_, hnorm⟩
  rw [contract_allModeMatrixProd_of_orthogonal hr hPtP, hx.2.1, Matrix.mulVec_smul]

/-- An orthogonal change of variables (`P * Pᵀ = 1`, `Pᵀ * P = 1`) preserves and reflects
E-eigenpairs (`1 ≤ r`). -/
theorem isEEigenpair_allModeMatrixProd_iff {r : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [CommRing R] [Nontrivial R] (hr : 1 ≤ r)
    {P : Matrix W V R} (hPPt : P * Pᵀ = 1) (hPtP : Pᵀ * P = 1)
    (A : Hypermatrix r V R) (lam : R) (x : V → R) :
    IsEEigenpair (allModeMatrixProd P A) lam (P *ᵥ x) ↔ IsEEigenpair A lam x := by
  refine ⟨fun hy ↦ ?_, isEEigenpair_allModeMatrixProd_mp hr hPtP⟩
  have hPtP' : (Pᵀ)ᵀ * Pᵀ = 1 := by simpa using hPPt
  have hy' := isEEigenpair_allModeMatrixProd_mp hr hPtP' hy
  have hA : allModeMatrixProd Pᵀ (allModeMatrixProd P A) = A := by
    rw [← allModeMatrixProd_mul, hPtP, allModeMatrixProd_one]
  have hx : Pᵀ *ᵥ (P *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, hPtP, Matrix.one_mulVec]
  rwa [hA, hx] at hy'

/-- Two hypermatrices related by an orthogonal coordinate transformation (`P * Pᵀ = 1`,
`Pᵀ * P = 1`, `1 ≤ r`) have the same E-spectrum. -/
theorem specE_allModeMatrixProd_of_orthogonal {r : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] [CommRing R] [Nontrivial R] (hr : 1 ≤ r)
    {P : Matrix W V R} (hPPt : P * Pᵀ = 1) (hPtP : Pᵀ * P = 1) (A : Hypermatrix r V R) :
    specE (allModeMatrixProd P A) = specE A := by
  ext lam
  simp only [mem_specE_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Pᵀ *ᵥ y, ?_⟩
    have hy' : IsEEigenpair (allModeMatrixProd P A) lam (P *ᵥ (Pᵀ *ᵥ y)) := by
      rwa [Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec]
    exact (isEEigenpair_allModeMatrixProd_iff hr hPPt hPtP A lam (Pᵀ *ᵥ y)).mp hy'
  · rintro ⟨x, hx⟩
    exact ⟨P *ᵥ x, (isEEigenpair_allModeMatrixProd_iff hr hPPt hPtP A lam x).mpr hx⟩

/-- Two real hypermatrices related by a real orthogonal coordinate transformation (`P * Pᵀ = 1`,
`Pᵀ * P = 1`, `1 ≤ r`) have the same Z-spectrum. -/
theorem specZ_allModeMatrixProd_of_orthogonal {r : ℕ} {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] (hr : 1 ≤ r) {P : Matrix W V ℝ} (hPPt : P * Pᵀ = 1)
    (hPtP : Pᵀ * P = 1) (A : Hypermatrix r V ℝ) :
    specZ (allModeMatrixProd P A) = specZ A := by
  ext lam
  simp only [mem_specZ_iff, isZEigenpair_def]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Pᵀ *ᵥ y, ?_⟩
    have hy' : IsEEigenpair (allModeMatrixProd P A) lam (P *ᵥ (Pᵀ *ᵥ y)) := by
      rwa [Matrix.mulVec_mulVec, hPPt, Matrix.one_mulVec]
    exact (isEEigenpair_allModeMatrixProd_iff hr hPPt hPtP A lam (Pᵀ *ᵥ y)).mp hy'
  · rintro ⟨x, hx⟩
    exact ⟨P *ᵥ x, (isEEigenpair_allModeMatrixProd_iff hr hPPt hPtP A lam x).mpr hx⟩

end ModeProductProperties

end Hypermatrix

/-! ### Section 4: Tensor Polynomials, Gradients, and Symmetric-Tensor Uniqueness -/

namespace Hypermatrix

section TensorPolynomials

/-- The homogeneous polynomial $f_{\mathcal{A}}(\bm{x}) = \sum_{j_1,\dots,j_r}
\mathcal{A}_{j_1\dots j_r} x_{j_1}\cdots x_{j_r}$ attached to a hypermatrix `A`. -/
noncomputable def polyOfTensor {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) : MvPolynomial V R :=
  ∑ m : Fin r → V, MvPolynomial.C (A m) * ∏ j : Fin r, MvPolynomial.X (m j)

/-- Definitional formula for `Hypermatrix.polyOfTensor`. -/
theorem polyOfTensor_def {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) :
    polyOfTensor A =
      ∑ m : Fin r → V, MvPolynomial.C (A m) * ∏ j : Fin r, MvPolynomial.X (m j) := rfl

/-- Evaluating `Hypermatrix.polyOfTensor A` at `x` equals `Hypermatrix.eval A x`. -/
@[simp, grind =]
theorem eval_polyOfTensor {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) (x : V → R) :
    MvPolynomial.eval x (polyOfTensor A) = Hypermatrix.eval A x := by
  simp [polyOfTensor_def, Hypermatrix.eval_def]

/-- `Hypermatrix.polyOfTensor A` is homogeneous of degree `r`. -/
theorem isHomogeneous_polyOfTensor {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    (A : Hypermatrix r V R) :
    (polyOfTensor A).IsHomogeneous r := by
  rw [polyOfTensor_def]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ ↦ ?_
  have hprod :
      (∏ j : Fin r, MvPolynomial.X (R := R) (m j)).IsHomogeneous (∑ _j : Fin r, 1) :=
    MvPolynomial.IsHomogeneous.prod Finset.univ (fun j ↦ MvPolynomial.X (R := R) (m j))
      (fun _ ↦ 1) fun _ _ ↦ MvPolynomial.isHomogeneous_X R _
  have hcard : ∑ _j : Fin r, 1 = r := by simp
  rw [hcard] at hprod
  exact hprod.C_mul (A m)

private lemma pderiv_prod {ι V R : Type*} [DecidableEq ι] [CommSemiring R] (i : V)
    (s : Finset ι) (f : ι → MvPolynomial V R) :
    MvPolynomial.pderiv i (∏ j ∈ s, f j) =
      ∑ j ∈ s, MvPolynomial.pderiv i (f j) * ∏ k ∈ s.erase j, f k := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, MvPolynomial.pderiv_mul, ih, Finset.sum_insert ha,
      Finset.erase_insert ha, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have haj : a ≠ j := fun h ↦ ha (h ▸ hj)
    rw [Finset.erase_insert_of_ne haj,
      Finset.prod_insert (fun hm ↦ ha (Finset.mem_of_mem_erase hm))]
    ring

private lemma pderiv_prod_erase_zero {r : ℕ} {V R : Type*} [CommSemiring R]
    (i : V) (m' : Fin r → V) :
    ∏ j ∈ Finset.univ.erase (0 : Fin (r + 1)),
        MvPolynomial.X (R := R) (Fin.cons i m' j) =
      ∏ t : Fin r, MvPolynomial.X (R := R) (m' t) :=
  Finset.prod_bij (fun j hj ↦ j.pred (Finset.mem_erase.mp hj).1)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun j₁ hj₁ j₂ hj₂ h ↦ by
      rw [← Fin.succ_pred j₁ (Finset.mem_erase.mp hj₁).1,
        ← Fin.succ_pred j₂ (Finset.mem_erase.mp hj₂).1, h])
    (fun t _ ↦ ⟨t.succ, Finset.mem_erase.mpr ⟨Fin.succ_ne_zero t, Finset.mem_univ _⟩,
      Fin.pred_succ t⟩)
    (fun j hj ↦ by
      conv_lhs => rw [← Fin.succ_pred j (Finset.mem_erase.mp hj).1, Fin.cons_succ])

/-- Partial derivative identity for the polynomial of a symmetric hypermatrix of order `r + 1`:
$\partial_{x_i} f_{\mathcal{A}} = (r + 1) \cdot f_{\mathcal{A}(i, \cdot)}$. -/
theorem pderiv_polyOfTensor_of_isSymmetric {r : ℕ} {V R : Type*} [Fintype V] [CommSemiring R]
    {A : Hypermatrix (r + 1) V R} (hA : A.IsSymmetric) (i : V) :
    MvPolynomial.pderiv i (polyOfTensor A) =
      ((r + 1 : ℕ) : MvPolynomial V R) *
        polyOfTensor (fun m : Fin r → V ↦ A (Fin.cons i m)) := by
  classical
  rw [polyOfTensor_def, map_sum]
  have hterm : ∀ m : Fin (r + 1) → V,
      MvPolynomial.pderiv i (MvPolynomial.C (A m) * ∏ j : Fin (r + 1), MvPolynomial.X (m j)) =
        ∑ l : Fin (r + 1), MvPolynomial.C (A m) *
          (MvPolynomial.pderiv i (MvPolynomial.X (m l)) *
            ∏ j ∈ Finset.univ.erase l, MvPolynomial.X (m j)) := fun m ↦ by
    rw [MvPolynomial.pderiv_C_mul, pderiv_prod, Finset.mul_sum]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  have hslice : ∀ l : Fin (r + 1),
      (∑ m : Fin (r + 1) → V, MvPolynomial.C (A m) *
          (MvPolynomial.pderiv i (MvPolynomial.X (m l)) *
            ∏ j ∈ Finset.univ.erase l, MvPolynomial.X (m j))) =
        polyOfTensor (fun m' : Fin r → V ↦ A (Fin.cons i m')) := fun l ↦ by
    let σ : Equiv.Perm (Fin (r + 1)) := Equiv.swap 0 l
    let e : (Fin (r + 1) → V) ≃ (Fin (r + 1) → V) :=
      { toFun := fun m ↦ m ∘ σ
        invFun := fun m ↦ m ∘ σ.symm
        left_inv := fun m ↦ funext fun t ↦ by simp
        right_inv := fun m ↦ funext fun t ↦ by simp }
    rw [← Equiv.sum_comp e]
    have hreidx : ∀ m : Fin (r + 1) → V,
        MvPolynomial.C (A (e m)) *
            (MvPolynomial.pderiv i (MvPolynomial.X (e m l)) *
              ∏ j ∈ Finset.univ.erase l, MvPolynomial.X (e m j)) =
          MvPolynomial.C (A m) *
            (MvPolynomial.pderiv i (MvPolynomial.X (m 0)) *
              ∏ j ∈ Finset.univ.erase 0, MvPolynomial.X (m j)) := fun m ↦ by
      have hm0 : e m l = m 0 := by simp [e, σ]
      have hprod :
          ∏ j ∈ Finset.univ.erase l, MvPolynomial.X (R := R) (e m j) =
            ∏ j ∈ Finset.univ.erase 0, MvPolynomial.X (R := R) (m j) :=
        Finset.prod_bij (fun j _ ↦ σ j)
          (fun j hj ↦ Finset.mem_erase.mpr
            ⟨fun h0 ↦ (Finset.mem_erase.mp hj).1
              (σ.injective (h0.trans (Equiv.swap_apply_right 0 l).symm)),
              Finset.mem_univ _⟩)
          (fun _ _ _ _ h ↦ σ.injective h)
          (fun t ht ↦ ⟨σ t, Finset.mem_erase.mpr
            ⟨fun hl ↦ (Finset.mem_erase.mp ht).1
              (σ.injective (hl.trans (Equiv.swap_apply_left 0 l).symm)),
              Finset.mem_univ _⟩,
            by simp [σ]⟩)
          (fun _ _ ↦ rfl)
      have hAe : A (e m) = A m := hA σ m
      rw [hAe, hm0, hprod]
    simp_rw [hreidx]
    rw [← Equiv.sum_comp Hypermatrix.equivCons, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [Hypermatrix.equivCons_apply, Hypermatrix.consIdx_def, Fin.cons_zero,
        MvPolynomial.pderiv_X_self, one_mul, pderiv_prod_erase_zero, polyOfTensor_def]
    · intro v _ hvi
      refine Finset.sum_eq_zero fun m' _ ↦ ?_
      simp [Hypermatrix.equivCons_apply, Hypermatrix.consIdx_def, MvPolynomial.pderiv_X_of_ne hvi]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  simp_rw [hslice, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- Evaluation form of `pderiv_polyOfTensor_of_isSymmetric` (`1 ≤ r`):
$\mathrm{eval}\;x\;(\partial_{x_i} f_{\mathcal{A}}) = r \cdot (\mathcal{A} x^{r-1})_i$. -/
theorem eval_pderiv_polyOfTensor_of_isSymmetric {r : ℕ} {V R : Type*} [Fintype V]
    [CommSemiring R] (hr : 1 ≤ r) {A : Hypermatrix r V R} (hA : A.IsSymmetric)
    (x : V → R) (i : V) :
    MvPolynomial.eval x (MvPolynomial.pderiv i (polyOfTensor A)) =
      (r : R) * Hypermatrix.contract A x i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr
  rw [pderiv_polyOfTensor_of_isSymmetric hA i, map_mul, map_natCast, eval_polyOfTensor,
    Hypermatrix.eval_def, Hypermatrix.contract_apply_succ]

private lemma rectLinearSubst_polyOfTensor {r : ℕ} {V W R : Type*} [Fintype V] [Fintype W]
    [CommSemiring R] (P : Matrix W V R) (A : Hypermatrix r V R) :
    MvPolynomial.rectLinearSubst Pᵀ (polyOfTensor A) = polyOfTensor (allModeMatrixProd P A) := by
  rw [polyOfTensor_def, map_sum, polyOfTensor_def]
  have hterm : ∀ m : Fin r → V,
      MvPolynomial.rectLinearSubst Pᵀ (MvPolynomial.C (A m) * ∏ j : Fin r, MvPolynomial.X (m j)) =
        ∑ i : Fin r → W,
          MvPolynomial.C ((∏ l : Fin r, P (i l) (m l)) * A m) *
            ∏ l : Fin r, MvPolynomial.X (i l) := fun m ↦ by
    rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, map_prod]
    simp_rw [MvPolynomial.rectLinearSubst_X, Matrix.transpose_apply, Fintype.prod_sum,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib, ← map_prod]
    rw [← mul_assoc, ← map_mul, mul_comm (A m)]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp_rw [allModeMatrixProd_apply, map_sum, Finset.sum_mul]

/-- Qi's gradient-based contraction commutation for symmetric tensors under all-mode matrix
multiplication over a characteristic-zero commutative ring (`1 ≤ r`):
`(allModeMatrixProd P A) * y^{r - 1} = P *ᵥ (A * (Pᵀ *ᵥ y)^{r - 1})`. -/
private lemma contract_allModeMatrixProd_of_isSymmetric {r : ℕ} {V W R : Type*} [Fintype V]
    [Fintype W] [CommRing R] [CharZero R] [IsDomain R] (hr : 1 ≤ r) (P : Matrix W V R)
    {A : Hypermatrix r V R} (hA : A.IsSymmetric) (y : W → R) :
    Hypermatrix.contract (allModeMatrixProd P A) y = P *ᵥ Hypermatrix.contract A (Pᵀ *ᵥ y) := by
  have hr_ne : (r : R) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hpderiv_subst : ∀ (f : MvPolynomial V R) (w : W),
      MvPolynomial.pderiv w (MvPolynomial.rectLinearSubst Pᵀ f) =
        ∑ v : V,
          MvPolynomial.C (P w v) * MvPolynomial.rectLinearSubst Pᵀ (MvPolynomial.pderiv v f) := by
    intro f w
    induction f using MvPolynomial.induction_on with
    | C c => simp
    | add p q hp hq => simp [map_add, hp, hq, mul_add, Finset.sum_add_distrib]
    | mul_X p j hp =>
      classical
      rw [map_mul, MvPolynomial.rectLinearSubst_X, MvPolynomial.pderiv_mul, hp]
      have hder_sum :
          MvPolynomial.pderiv w (∑ k : W, MvPolynomial.C (Pᵀ j k) * MvPolynomial.X k) =
            MvPolynomial.C (P w j) := by
        rw [map_sum]
        simp_rw [MvPolynomial.pderiv_C_mul, MvPolynomial.pderiv_X, Pi.single_apply]
        rw [Finset.sum_eq_single w]
        · simp [Matrix.transpose_apply]
        · intro k _ hkw; simp [hkw]
        · intro hw; exact (hw (Finset.mem_univ w)).elim
      rw [hder_sum]
      have hstep : ∀ v : V,
          MvPolynomial.C (P w v) *
              MvPolynomial.rectLinearSubst Pᵀ (MvPolynomial.pderiv v (p * MvPolynomial.X j)) =
            MvPolynomial.C (P w v) * MvPolynomial.rectLinearSubst Pᵀ (MvPolynomial.pderiv v p) *
                (∑ k : W, MvPolynomial.C (Pᵀ j k) * MvPolynomial.X k) +
              if v = j then MvPolynomial.rectLinearSubst Pᵀ p * MvPolynomial.C (P w j) else 0 := by
        intro v
        rw [MvPolynomial.pderiv_mul, map_add, map_mul, map_mul, MvPolynomial.rectLinearSubst_X,
          MvPolynomial.pderiv_X]
        by_cases hvj : v = j
        · subst hvj; simp; ring
        · rw [Pi.single_eq_of_ne (Ne.symm hvj)]; simp [hvj, mul_assoc]
      simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
        Finset.sum_mul]
  funext w
  have h1 := eval_pderiv_polyOfTensor_of_isSymmetric hr (IsSymmetric.allModeMatrixProd P hA) y w
  rw [← rectLinearSubst_polyOfTensor, hpderiv_subst] at h1
  simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_rectLinearSubst,
    eval_pderiv_polyOfTensor_of_isSymmetric hr hA] at h1
  have h2 : (r : R) * Hypermatrix.contract (allModeMatrixProd P A) y w =
      (r : R) * (P *ᵥ Hypermatrix.contract A (Pᵀ *ᵥ y)) w := by
    rw [← h1]
    simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ by ring
  exact mul_left_cancel₀ hr_ne h2

private lemma perm_of_sum_single_eq {r : ℕ} {V : Type*} {n m : Fin r → V}
    (h : ∑ j : Fin r, Finsupp.single (n j) 1 = ∑ j : Fin r, Finsupp.single (m j) 1) :
    ∃ σ : Equiv.Perm (Fin r), n = m ∘ σ := by
  classical
  have hcard : ∀ v : V, Fintype.card {j : Fin r // n j = v} = Fintype.card {j : Fin r // m j = v} :=
    fun v ↦ by
      have hv := DFunLike.congr_fun h v
      simp only [Finsupp.finsetSum_apply, Finsupp.single_apply] at hv
      have hcount : ∀ f : Fin r → V,
          (∑ j : Fin r, if f j = v then (1 : ℕ) else 0) =
            Fintype.card {j : Fin r // f j = v} := fun f ↦ by
        rw [← Finset.card_filter, Fintype.card_subtype]
      rwa [hcount n, hcount m] at hv
  let e : ∀ v : V, {j : Fin r // n j = v} ≃ {j : Fin r // m j = v} :=
    fun v ↦ Fintype.equivOfCardEq (hcard v)
  let σ : Equiv.Perm (Fin r) :=
    (Equiv.sigmaFiberEquiv n).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv m))
  refine ⟨σ, funext fun j ↦ ?_⟩
  symm
  change m ((e (n j) ⟨j, rfl⟩).1) = n j
  exact (e (n j) ⟨j, rfl⟩).2

private lemma prod_X_eq_monomial {r : ℕ} {V K : Type*} [CommSemiring K] (n : Fin r → V) :
    (∏ j : Fin r, MvPolynomial.X (R := K) (n j)) =
      MvPolynomial.monomial (∑ j : Fin r, Finsupp.single (n j) 1) (1 : K) := by
  have h : ∀ s : Finset (Fin r), (∏ j ∈ s, MvPolynomial.X (R := K) (n j)) =
      MvPolynomial.monomial (∑ j ∈ s, Finsupp.single (n j) 1) (1 : K) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp [MvPolynomial.monomial_zero']
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, MvPolynomial.X,
        MvPolynomial.monomial_mul_monomial, mul_one]
  exact h Finset.univ

/-- **Uniqueness of symmetric tensors**: two symmetric hypermatrices over a field of
characteristic zero that define the same homogeneous form are equal. -/
theorem eq_of_isSymmetric_of_eval_eq {r : ℕ} {V K : Type*} [Fintype V] [Field K] [CharZero K]
    {A B : Hypermatrix r V K} (hA : A.IsSymmetric) (hB : B.IsSymmetric)
    (heval : ∀ x : V → K, A.eval x = B.eval x) :
    A = B := by
  classical
  have : Infinite K := CharZero.infinite K
  have hpoly : polyOfTensor A = polyOfTensor B := by
    refine MvPolynomial.funext fun x ↦ ?_
    rw [eval_polyOfTensor, eval_polyOfTensor, heval x]
  have hcoeff : ∀ (T : Hypermatrix r V K) (hT : T.IsSymmetric) (m : Fin r → V),
      (polyOfTensor T).coeff (∑ j : Fin r, Finsupp.single (m j) 1) =
        ((Finset.univ.filter fun n : Fin r → V ↦
          (∑ j : Fin r, Finsupp.single (n j) 1) = ∑ j : Fin r, Finsupp.single (m j) 1).card : K) *
            T m := by
    intro T hT m
    let d : V →₀ ℕ := ∑ j : Fin r, Finsupp.single (m j) 1
    rw [polyOfTensor_def, MvPolynomial.coeff_sum]
    have hmon : ∀ n : Fin r → V,
        MvPolynomial.C (T n) * (∏ j : Fin r, MvPolynomial.X (R := K) (n j)) =
          MvPolynomial.monomial (∑ j : Fin r, Finsupp.single (n j) 1) (T n) := fun n ↦ by
      rw [prod_X_eq_monomial, MvPolynomial.C_mul_monomial, mul_one]
    simp_rw [hmon, MvPolynomial.coeff_monomial, ← Finset.sum_filter]
    have hconst : ∀ n ∈ Finset.univ.filter (fun n : Fin r → V ↦
        (∑ j : Fin r, Finsupp.single (n j) 1) = d), T n = T m := fun n hn ↦ by
      obtain ⟨σ, hσ⟩ := perm_of_sum_single_eq (Finset.mem_filter.mp hn).2
      rw [hσ, hT σ m]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  funext m
  have hm_mem : m ∈ Finset.univ.filter (fun n : Fin r → V ↦
      (∑ j : Fin r, Finsupp.single (n j) 1) = ∑ j : Fin r, Finsupp.single (m j) 1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ m, rfl⟩
  have hcard_ne : ((Finset.univ.filter fun n : Fin r → V ↦
      (∑ j : Fin r, Finsupp.single (n j) 1) =
        ∑ j : Fin r, Finsupp.single (m j) 1).card : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨m, hm_mem⟩).ne'
  have heq := congrArg (fun p : MvPolynomial V K ↦
    p.coeff (∑ j : Fin r, Finsupp.single (m j) 1)) hpoly
  rw [hcoeff A hA m, hcoeff B hB m] at heq
  exact mul_left_cancel₀ hcard_ne heq

end TensorPolynomials

section QiTheorem

/-- **Qi's orthogonal invariance (E-eigenpairs)**: if `A` is a symmetric real hypermatrix of order
`m ≥ 1` and `P ∈ Matrix.orthogonalGroup V ℝ`, then any complex E-eigenpair `(lam, x)` of
`A.toComplex` transforms to the E-eigenpair `(lam, P.map (↑) *ᵥ x)` of
`(allModeMatrixProd P A).toComplex`. -/
theorem qi_orthogonal_invariance_eEigenpair {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsSymmetric) {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.orthogonalGroup V ℝ) {lam : ℂ} {x : V → ℂ}
    (hx : IsEEigenpair A.toComplex lam x) :
    IsEEigenpair (allModeMatrixProd P A).toComplex lam ((P.map ((↑) : ℝ → ℂ)) *ᵥ x) := by
  let Pℂ : Matrix V V ℂ := P.map ((↑) : ℝ → ℂ)
  have hPtP : Pᵀ * P = 1 := (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hP
  have hPtPℂ : Pℂᵀ * Pℂ = 1 := by
    have h : Pℂᵀ * Pℂ = (Pᵀ * P).map ((↑) : ℝ → ℂ) := by
      ext i j; simp [Pℂ, Matrix.mul_apply]
    rw [h, hPtP]
    ext i j
    by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hAℂ : A.toComplex.IsSymmetric := fun σ k ↦ congrArg ((↑) : ℝ → ℂ) (hA σ k)
  rw [toComplex_allModeMatrixProd, isEEigenpair_iff]
  rw [isEEigenpair_iff] at hx
  have hnorm : ∑ w : V, (Pℂ *ᵥ x) w ^ 2 = 1 :=
    (sum_sq_mulVec_of_orthogonal hPtPℂ x).trans hx.2.2
  have hne : Pℂ *ᵥ x ≠ 0 := fun h0 ↦ by
    have hsum0 : ∑ w : V, (Pℂ *ᵥ x) w ^ 2 = 0 := by simp [h0]
    exact zero_ne_one (hsum0.symm.trans hnorm)
  have hcon :
      Hypermatrix.contract (allModeMatrixProd Pℂ A.toComplex) (Pℂ *ᵥ x) = lam • (Pℂ *ᵥ x) := by
    rw [contract_allModeMatrixProd_of_isSymmetric hm Pℂ hAℂ, Matrix.mulVec_mulVec, hPtPℂ,
      Matrix.one_mulVec, hx.2.1, Matrix.mulVec_smul]
  exact ⟨hne, hcon, hnorm⟩

/-- Orthogonal similarity of real hypermatrices: `B = P^r A` for some real orthogonal matrix
`P ∈ Matrix.orthogonalGroup V ℝ`. -/
def AreOrthogonallySimilar {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Hypermatrix r V ℝ) : Prop :=
  ∃ P ∈ Matrix.orthogonalGroup V ℝ, B = allModeMatrixProd P A

/-- Definitional formula for `Hypermatrix.AreOrthogonallySimilar`. -/
theorem areOrthogonallySimilar_def {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (A B : Hypermatrix r V ℝ) :
    AreOrthogonallySimilar A B =
      (∃ P ∈ Matrix.orthogonalGroup V ℝ, B = allModeMatrixProd P A) := rfl

/-- Characterization of `Hypermatrix.AreOrthogonallySimilar`. -/
@[simp, grind =]
theorem areOrthogonallySimilar_iff {r : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {A B : Hypermatrix r V ℝ} :
    AreOrthogonallySimilar A B ↔
      ∃ P ∈ Matrix.orthogonalGroup V ℝ, B = allModeMatrixProd P A := Iff.rfl

/-- Orthogonal similarity is an equivalence relation on `Hypermatrix r V ℝ`. -/
theorem areOrthogonallySimilar_equivalence (r : ℕ) (V : Type*) [Fintype V] [DecidableEq V] :
    Equivalence (AreOrthogonallySimilar (r := r) (V := V)) where
  refl A := ⟨1, (Matrix.orthogonalGroup V ℝ).one_mem, (allModeMatrixProd_one A).symm⟩
  symm := by
    rintro A B ⟨P, hP, rfl⟩
    refine ⟨Pᵀ, (Matrix.mem_orthogonalGroup_iff V ℝ).mpr ?_, ?_⟩
    · simpa using (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hP
    · rw [← allModeMatrixProd_mul, (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hP,
        allModeMatrixProd_one]
  trans := by
    rintro A B C ⟨P, hP, rfl⟩ ⟨Q, hQ, rfl⟩
    exact ⟨Q * P, (Matrix.orthogonalGroup V ℝ).mul_mem hQ hP, (allModeMatrixProd_mul Q P A).symm⟩

/-- **Qi's orthogonal invariance (complex E-spectrum)**: orthogonally similar symmetric real
hypermatrices of order `m ≥ 1` have the same complex E-spectrum. -/
theorem qi_orthogonal_invariance_specE {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 1 ≤ m) {A B : Hypermatrix m V ℝ} (hA : A.IsSymmetric)
    (hAB : AreOrthogonallySimilar A B) :
    specE B.toComplex = specE A.toComplex := by
  obtain ⟨P, hP, rfl⟩ := hAB
  have hPt : Pᵀ ∈ Matrix.orthogonalGroup V ℝ :=
    (Matrix.mem_orthogonalGroup_iff V ℝ).mpr
      (by simpa using (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hP)
  have hA' : allModeMatrixProd Pᵀ (allModeMatrixProd P A) = A := by
    rw [← allModeMatrixProd_mul, (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hP, allModeMatrixProd_one]
  ext lam
  simp only [mem_specE_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨(Pᵀ.map ((↑) : ℝ → ℂ)) *ᵥ y, ?_⟩
    simpa [hA'] using
      qi_orthogonal_invariance_eEigenpair hm (IsSymmetric.allModeMatrixProd P hA) hPt hy
  · rintro ⟨x, hx⟩
    exact ⟨(P.map ((↑) : ℝ → ℂ)) *ᵥ x, qi_orthogonal_invariance_eEigenpair hm hA hP hx⟩

/-- **Qi's orthogonal invariance (Z-eigenpairs)**: if `A` is a symmetric real hypermatrix of order
`m ≥ 1` and `P ∈ Matrix.orthogonalGroup V ℝ`, then any Z-eigenpair `(lam, x)` of `A` transforms to
the Z-eigenpair `(lam, P *ᵥ x)` of `allModeMatrixProd P A`. -/
theorem qi_orthogonal_invariance_zEigenpair {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 1 ≤ m) {A : Hypermatrix m V ℝ} (hA : A.IsSymmetric) {P : Matrix V V ℝ}
    (hP : P ∈ Matrix.orthogonalGroup V ℝ) {lam : ℝ} {x : V → ℝ} (hx : IsZEigenpair A lam x) :
    IsZEigenpair (allModeMatrixProd P A) lam (P *ᵥ x) := by
  rw [isZEigenpair_iff_toComplex] at hx ⊢
  have hvec : (fun i : V ↦ ((P *ᵥ x) i : ℂ)) =
      (P.map ((↑) : ℝ → ℂ)) *ᵥ (fun i : V ↦ (x i : ℂ)) := by
    funext i; simp [Matrix.mulVec, dotProduct]
  rw [hvec]
  exact qi_orthogonal_invariance_eEigenpair hm hA hP hx

/-- **Qi's orthogonal invariance (real Z-spectrum)**: orthogonally similar symmetric real
hypermatrices of order `m ≥ 1` have the same Z-spectrum. -/
theorem qi_orthogonal_invariance_specZ {m : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (hm : 1 ≤ m) {A B : Hypermatrix m V ℝ} (hA : A.IsSymmetric)
    (hAB : AreOrthogonallySimilar A B) :
    specZ B = specZ A := by
  obtain ⟨P, hP, rfl⟩ := hAB
  have hPt : Pᵀ ∈ Matrix.orthogonalGroup V ℝ :=
    (Matrix.mem_orthogonalGroup_iff V ℝ).mpr
      (by simpa using (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hP)
  have hA' : allModeMatrixProd Pᵀ (allModeMatrixProd P A) = A := by
    rw [← allModeMatrixProd_mul, (Matrix.mem_orthogonalGroup_iff' V ℝ).mp hP, allModeMatrixProd_one]
  ext lam
  simp only [mem_specZ_iff]
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨Pᵀ *ᵥ y, ?_⟩
    simpa [hA'] using
      qi_orthogonal_invariance_zEigenpair hm (IsSymmetric.allModeMatrixProd P hA) hPt hy
  · rintro ⟨x, hx⟩
    exact ⟨P *ᵥ x, qi_orthogonal_invariance_zEigenpair hm hA hP hx⟩

end QiTheorem

end Hypermatrix

namespace Hypergraph

section AdjacencyTensorGradient

private lemma polyOfTensor_adjTensor_toComplex {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) :
    Hypermatrix.polyOfTensor (H.adjTensor k).toComplex =
      MvPolynomial.C (k : ℂ) * poly ℂ H := by
  refine MvPolynomial.funext_set (fun _ ↦ Set.range ((↑) : ℝ → ℂ))
    (fun _ ↦ by simpa using Set.infinite_univ.image Complex.ofReal_injective.injOn) fun y hy ↦ ?_
  choose x hx using fun v : V ↦ hy v (Set.mem_univ v)
  have hy_eq : y = fun v ↦ (x v : ℂ) := funext fun v ↦ (hx v).symm
  rw [hy_eq, Hypermatrix.eval_polyOfTensor, MvPolynomial.eval_mul, MvPolynomial.eval_C,
    eval_poly]
  have heval_real : Hypermatrix.eval (H.adjTensor k).toComplex (fun v ↦ (x v : ℂ)) =
      ((Hypermatrix.eval (H.adjTensor k) x : ℝ) : ℂ) := by
    simp only [Hypermatrix.eval_def, Hypermatrix.toComplex_apply, Complex.ofReal_sum,
      Complex.ofReal_mul, Complex.ofReal_prod]
  rw [heval_real, H.eval_adjTensor hk hU x]
  simp

/-- Complex adjacency tensor form identity (`1 ≤ k`, `H.IsUniform k`):
$\mathcal{A}_H \bm{x}^k = k f_H(\bm{x})$. -/
theorem eval_adjTensor_toComplex {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) (x : V → ℂ) :
    Hypermatrix.eval (H.adjTensor k).toComplex x = (k : ℂ) * MvPolynomial.eval x (poly ℂ H) := by
  rw [← Hypermatrix.eval_polyOfTensor, polyOfTensor_adjTensor_toComplex hk hU,
    MvPolynomial.eval_mul, MvPolynomial.eval_C]

/-- Complex adjacency tensor gradient identity (`1 ≤ k`, `H.IsUniform k`):
$(\mathcal{A}_H \bm{x}^{k-1})_i = (\partial_{x_i} f_H)(\bm{x})$. -/
theorem contract_adjTensor_toComplex {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) (x : V → ℂ) (i : V) :
    Hypermatrix.contract (H.adjTensor k).toComplex x i =
      MvPolynomial.eval x (MvPolynomial.pderiv i (poly ℂ H)) := by
  have hsymm : (H.adjTensor k).toComplex.IsSymmetric := fun σ m ↦
    congrArg ((↑) : ℝ → ℂ) (H.isSymmetric_adjTensor k σ m)
  have heq := Hypermatrix.eval_pderiv_polyOfTensor_of_isSymmetric hk hsymm x i
  rw [polyOfTensor_adjTensor_toComplex hk hU, MvPolynomial.pderiv_C_mul,
    MvPolynomial.eval_mul, MvPolynomial.eval_C] at heq
  have hk_ne : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  exact mul_left_cancel₀ hk_ne heq.symm

/-- Gradient characterization of E-eigenpairs of a $k$-uniform hypergraph (`1 ≤ k`):
$(\lambda, \bm{x})$ is an E-eigenpair of $\mathcal{A}_H$ iff $\bm{x} \neq 0$,
$\nabla f_H(\bm{x}) = \lambda \bm{x}$, and $\sum_i x_i^2 = 1$. -/
theorem isEEigenpair_adjTensor_iff_pderiv {V : Type*} [Fintype V] {k : ℕ} (hk : 1 ≤ k)
    {H : Hypergraph V} (hU : H.IsUniform k) (lam : ℂ) (x : V → ℂ) :
    Hypermatrix.IsEEigenpair (H.adjTensor k).toComplex lam x ↔
      x ≠ 0 ∧ (∀ i : V, MvPolynomial.eval x (MvPolynomial.pderiv i (poly ℂ H)) = lam * x i) ∧
        ∑ i : V, x i ^ 2 = 1 := by
  rw [Hypermatrix.isEEigenpair_iff]
  refine and_congr_right fun _ ↦ and_congr_left fun _ ↦ ?_
  rw [funext_iff]
  refine forall_congr' fun i ↦ ?_
  rw [contract_adjTensor_toComplex hk hU x i, Pi.smul_apply, smul_eq_mul]

end AdjacencyTensorGradient

end Hypergraph

end Papers.arxiv_2610_28177
