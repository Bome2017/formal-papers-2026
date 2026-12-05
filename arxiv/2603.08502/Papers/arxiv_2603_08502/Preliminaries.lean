module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takayuki Hibi, Selvi Kara, Dalena Vien,
   "Pseudo-Gorenstein$^{*}$ Graphs", arXiv:2603.08502 (v1), https://arxiv.org/abs/2603.08502v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.FaceVector.Basic
public import PaperLib.Combinatorics.SimpleGraph.RegularIndependentSet.PartitionFunction
public import PaperLib.Combinatorics.SimpleGraph.Kneser
public import Papers.arxiv_2603_08502.Defs

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FinCases
import TauCeti.RingTheory.PowerSeries.ProdOneSubXPow

/-!
# Preliminaries on Edge Rings, $h$-Polynomials, and Pseudo-Gorenstein$^{*}$ Graphs

Formalizes the Introduction and Section 1 (`Preliminaries`, lines 159–325) of Hibi, Kara, and
Vien, *"Pseudo-Gorenstein$^{*}$ Graphs"* (`arXiv:2603.08502v1`), using `Defs.lean`:

- **Hilbert series & $h$-polynomial**: `graphHPoly_eq_indepComplex_hPolynomial`,
  `graphHPoly_eq_sum_indepFinsets`, `eval_zero_graphHPoly`, `eval_one_graphHPoly`,
  `edgeRingHilbertSeries_mul_one_sub_X_pow`, `eq_graphHPoly_of_hilbertSeries_mul_eq`,
  `coeff_zero_edgeRingHilbertSeries`, `hCoeff_zero`, `hCoeff_hPolyDegree`,
  `hCoeff_eq_zero_of_lt`.
- **Section 1 criteria & recursions**: `hCoeff_indepNum_eq` (`prop:h-from-independence`),
  `graphHPoly_ne_zero`, `degree_graphHPoly`, `rootMultiplicityNegOne_le_indepNum`, `hPolyDegree_eq`
  (`thm:deg-via-ord`), `hPolyDegree_add_rootMultiplicityNegOne`, `hPolyDegree_le_indepNum`,
  `aInvariant_eq_neg_rootMultiplicityNegOne` & `aInvariant_eq_zero_iff` (`cor:a-via-M`),
  `aInvariant_nonpos`, `rootMultiplicityNegOne_eq_zero_iff`, `isPseudoGorensteinStar_iff`
  (`cor:PGstar-criterion`), `isPseudoGorensteinStar_iff_hilbertSeries`,
  `independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighbor`,
  `eval_neg_one_independencePolynomial_eq_sub` &
  `indepNum_eq_max_deleteVertex_succ_deleteClosedNeighbor` (`lem:delete_contract`).
- **Invariance & witnesses**: `*_of_iso`, `K₂` (`ℚ` Hilbert series), `K₃`, `singleEdgeFinFour`,
  and `SimpleGraph.cycleFour` witnesses.
-/

public section

namespace Papers.arxiv_2603_08502

/-! ### 1. The $h$-Polynomial and Hilbert Series Identity -/

section HPolynomial

variable {V : Type*}

private lemma augFaceCount_indepComplex_eq_indepSetCount (G : SimpleGraph V) (i : ℕ) :
    G.indepComplex.toPreAbstractSimplicialComplex.augFaceCount i = G.indepSetCount i := by
  cases i with
  | zero =>
    rw [PreAbstractSimplicialComplex.augFaceCount_zero, SimpleGraph.indepSetCount_zero]
  | succ k =>
    rw [PreAbstractSimplicialComplex.augFaceCount_succ, PreAbstractSimplicialComplex.faceCount_def,
      SimpleGraph.indepSetCount_def, ← Nat.card_coe_set_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun σ ↦ ?_)
    simp only [Set.mem_ofPred_eq, AbstractSimplicialComplex.mem_toPreAbstractSimplicialComplex,
      SimpleGraph.mem_indepComplex_iff, SimpleGraph.isNIndepSet_iff]
    exact ⟨fun ⟨⟨_, hI⟩, hc⟩ ↦ ⟨hI, hc⟩,
      fun ⟨hI, hc⟩ ↦ ⟨⟨Finset.card_pos.mp (by omega), hI⟩, hc⟩⟩

/-- `graphHPoly G` coincides with the canonical simplicial `h`-polynomial
`G.indepComplex.toPreAbstractSimplicialComplex.hPolynomial G.indepNum`. -/
theorem graphHPoly_eq_indepComplex_hPolynomial (G : SimpleGraph V) :
    graphHPoly G = G.indepComplex.toPreAbstractSimplicialComplex.hPolynomial G.indepNum := by
  rw [graphHPoly_def, PreAbstractSimplicialComplex.hPolynomial_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [augFaceCount_indepComplex_eq_indepSetCount]

private lemma card_filter_indepFinsets_eq_indepSetCount [Fintype V]
    (G : SimpleGraph V) (i : ℕ) :
    (G.indepFinsets.filter fun I ↦ I.card = i).card = G.indepSetCount i := by
  classical
  rw [SimpleGraph.indepSetCount_eq_card_indepSetFinset]; congr 1; ext I
  simp [SimpleGraph.mem_indepSetFinset_iff, SimpleGraph.isNIndepSet_iff]

/-- Expresses `graphHPoly G` directly as a sum over all independent finsets `I ∈ G.indepFinsets`. -/
theorem graphHPoly_eq_sum_indepFinsets [Fintype V] (G : SimpleGraph V) :
    graphHPoly G =
      ∑ I ∈ G.indepFinsets,
        Polynomial.X ^ I.card * (1 - Polynomial.X) ^ (G.indepNum - I.card) := by
  classical
  have hfib := Finset.sum_fiberwise_of_maps_to (s := G.indepFinsets)
    (t := Finset.range (G.indepNum + 1)) (g := Finset.card)
    (fun I hI ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((SimpleGraph.mem_indepFinsets G I).mp hI).card_le_indepNum))
    (fun I ↦ (Polynomial.X : Polynomial ℤ) ^ I.card * (1 - Polynomial.X) ^ (G.indepNum - I.card))
  rw [graphHPoly_def, ← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hconst : ∑ I ∈ G.indepFinsets with I.card = i,
      (Polynomial.X : Polynomial ℤ) ^ I.card * (1 - Polynomial.X) ^ (G.indepNum - I.card) =
      ∑ _I ∈ G.indepFinsets with _I.card = i,
        (Polynomial.X : Polynomial ℤ) ^ i * (1 - Polynomial.X) ^ (G.indepNum - i) :=
    Finset.sum_congr rfl fun I hI ↦ by rw [(Finset.mem_filter.mp hI).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul, card_filter_indepFinsets_eq_indepSetCount,
    ← Polynomial.C_eq_natCast, mul_assoc]

/-- Evaluating `graphHPoly G` at `0` always yields `1`. -/
@[simp, grind =]
theorem eval_zero_graphHPoly (G : SimpleGraph V) : (graphHPoly G).eval 0 = 1 := by
  rw [graphHPoly_def, Polynomial.eval_finsetSum, Finset.sum_range_succ']
  have hzero : ∑ i ∈ Finset.range G.indepNum, (Polynomial.C (G.indepSetCount (i + 1) : ℤ) *
      Polynomial.X ^ (i + 1) * (1 - Polynomial.X) ^ (G.indepNum - (i + 1))).eval 0 = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by simp [Polynomial.eval_mul, Polynomial.eval_pow]
  rw [hzero, zero_add]; simp [Polynomial.eval_pow, Polynomial.eval_sub]

/-- Evaluating `graphHPoly G` at `1` yields the number of maximum independent sets of `G`. -/
theorem eval_one_graphHPoly (G : SimpleGraph V) :
    (graphHPoly G).eval 1 = (G.indepSetCount G.indepNum : ℤ) := by
  rw [graphHPoly_def, Polynomial.eval_finsetSum, Finset.sum_range_succ]
  have hzero : ∑ i ∈ Finset.range G.indepNum, (Polynomial.C (G.indepSetCount i : ℤ) *
      Polynomial.X ^ i * (1 - Polynomial.X) ^ (G.indepNum - i)).eval 1 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by
      have hne : G.indepNum - i ≠ 0 := by have := Finset.mem_range.mp hi; omega
      simp [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, zero_pow hne]
  rw [hzero, zero_add]; simp [Polynomial.eval_mul, Polynomial.eval_pow]

private noncomputable def edgeRingToStanleyReisner (K : Type*) [Field K] (G : SimpleGraph V) :
    G.EdgeRing K ≃ₐ[K] MvPolynomial.StanleyReisnerRing K G.indepLowerSet :=
  Ideal.quotientEquivAlgOfEq K (G.edgeIdeal_eq_stanleyReisnerIdeal_indepLowerSet K)

private lemma edgeRingToStanleyReisner_mk (K : Type*) [Field K] (G : SimpleGraph V)
    (f : MvPolynomial V K) :
    edgeRingToStanleyReisner K G (G.edgeRingMk K f) =
      MvPolynomial.stanleyReisnerMk K G.indepLowerSet f := by
  rw [edgeRingToStanleyReisner, SimpleGraph.edgeRingMk_def, MvPolynomial.stanleyReisnerMk_def,
    Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.mkₐ_eq_mk, Ideal.quotientEquivAlgOfEq_mk]

private noncomputable def monomialCoset (K : Type*) [Field K] (G : SimpleGraph V) (n : ℕ)
    (m : {m : V →₀ ℕ // (m.support : Set V) ∈ G.indepLowerSet ∧ m.degree = n}) :
    edgeRingGrade K G n :=
  ⟨G.edgeRingMk K (MvPolynomial.monomial m.1 1), (mem_edgeRingGrade_iff K G n _).mpr
    ⟨MvPolynomial.monomial m.1 1, MvPolynomial.isHomogeneous_monomial 1 m.2.2, rfl⟩⟩

private noncomputable def basisEdgeRingGrade (K : Type*) [Field K] (G : SimpleGraph V) (n : ℕ) :
    Module.Basis {m : V →₀ ℕ // (m.support : Set V) ∈ G.indepLowerSet ∧ m.degree = n} K
      (edgeRingGrade K G n) := by
  refine Module.Basis.mk (v := monomialCoset K G n) ?_ ?_
  · let b := MvPolynomial.stanleyReisnerMonomialBasis K G.indepLowerSet
    let f : {m : V →₀ ℕ // (m.support : Set V) ∈ G.indepLowerSet ∧ m.degree = n} →
        {m : V →₀ ℕ // (m.support : Set V) ∈ G.indepLowerSet} := fun m ↦ ⟨m.1, m.2.1⟩
    have hli : LinearIndependent K (b ∘ f) := b.linearIndependent.comp f fun _ _ h ↦
      Subtype.ext (congrArg (fun x : {m : V →₀ ℕ // (m.support : Set V) ∈ G.indepLowerSet} ↦ x.1) h)
    rw [linearIndependent_iff] at hli ⊢; intro l hl; refine hli l ?_
    have hl' := congrArg (fun x : edgeRingGrade K G n ↦ edgeRingToStanleyReisner K G x.1) hl
    rw [Submodule.coe_zero, map_zero] at hl'
    have hsum :
        edgeRingToStanleyReisner K G (Finsupp.linearCombination K (monomialCoset K G n) l).1 =
        Finsupp.linearCombination K (b ∘ f) l := by
      simp only [Finsupp.linearCombination_apply, Finsupp.sum]
      rw [show (∑ x ∈ l.support, l x • monomialCoset K G n x : edgeRingGrade K G n).1 =
        ∑ x ∈ l.support, l x • (monomialCoset K G n x).1 from by simp, map_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [map_smul]; dsimp only [Function.comp_apply]
      change _ • edgeRingToStanleyReisner K G (G.edgeRingMk K (MvPolynomial.monomial m.1 1)) = _
      rw [edgeRingToStanleyReisner_mk, MvPolynomial.stanleyReisnerMonomialBasis_apply]
    exact hsum.symm.trans hl'
  · intro x _; obtain ⟨f, hf_hom, hf_eq⟩ := (mem_edgeRingGrade_iff K G n x.1).mp x.2
    let b := MvPolynomial.stanleyReisnerMonomialBasis K G.indepLowerSet
    let y := MvPolynomial.stanleyReisnerMk K G.indepLowerSet f
    have hdeg : ∀ m ∈ (b.repr y).support, m.1.degree = n := fun m hm ↦ by
      have hne := Finsupp.mem_support_iff.mp hm
      rw [MvPolynomial.stanleyReisnerMonomialBasis_repr_mk_apply] at hne
      have hw : (Finsupp.weight 1) m.1 = n := hf_hom hne
      rw [Finsupp.weight_apply] at hw; simp only [Pi.one_apply, smul_eq_mul, mul_one] at hw
      exact hw
    let s : edgeRingGrade K G n := ∑ m ∈ (b.repr y).support.attach,
      (b.repr y m.1) • monomialCoset K G n ⟨m.1.1, m.1.2, hdeg m.1 m.2⟩
    have hs_eq : s = x := by
      apply Subtype.ext; apply (edgeRingToStanleyReisner K G).injective
      rw [← hf_eq, edgeRingToStanleyReisner_mk, show (s : G.EdgeRing K) =
        ∑ m ∈ (b.repr y).support.attach, (b.repr y m.1) •
          G.edgeRingMk K (MvPolynomial.monomial m.1.1 1) by simp [s, monomialCoset], map_sum]
      simp_rw [map_smul, edgeRingToStanleyReisner_mk,
        ← MvPolynomial.stanleyReisnerMonomialBasis_apply K G.indepLowerSet]
      rw [Finset.sum_attach (b.repr y).support (fun m ↦ (b.repr y m) • b m)]
      simpa [Finsupp.linearCombination_apply, Finsupp.sum] using b.linearCombination_repr y
    exact hs_eq ▸ Submodule.sum_mem _ fun m _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, rfl⟩)

private noncomputable def indepFinsuppOfSupport (I : Finset V) (e : I →₀ ℕ) : V →₀ ℕ := by
  classical
  exact Finsupp.onFinset I (fun v ↦ if hv : v ∈ I then e ⟨v, hv⟩ + 1 else 0)
    (fun _ hv ↦ by by_contra h; simp [h] at hv)

private lemma support_indepFinsuppOfSupport (I : Finset V) (e : I →₀ ℕ) :
    (indepFinsuppOfSupport I e).support = I := by
  classical
  ext v; simp only [indepFinsuppOfSupport, Finsupp.mem_support_iff, Finsupp.onFinset_apply]
  split_ifs with hv <;> simp [hv]

private noncomputable def monomialSupportEquiv [Fintype V] (G : SimpleGraph V) (n : ℕ) :
    {m : V →₀ ℕ // (m.support : Set V) ∈ G.indepLowerSet ∧ m.degree = n} ≃
      Σ I : G.indepFinsets,
        {e : I.1 →₀ ℕ // Finsupp.weight (fun _ : I.1 ↦ (1 : ℕ)) e + I.1.card = n} := by
  classical
  refine
    { toFun := fun ⟨m, hm_ind, hm_deg⟩ ↦
        ⟨⟨m.support, (SimpleGraph.mem_indepFinsets G m.support).mpr
          ((SimpleGraph.mem_indepLowerSet_iff).mp hm_ind)⟩,
          ⟨Finsupp.onFinset Finset.univ (fun v : m.support ↦ m v.1 - 1) fun _ _ ↦ Finset.mem_univ _,
            by
            rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
            simp only [Finsupp.onFinset_apply, smul_eq_mul, mul_one]
            rw [Finset.sum_coe_sort m.support (fun v ↦ m v - 1), Finset.card_eq_sum_ones,
              ← Finset.sum_add_distrib]
            exact (Finset.sum_congr rfl fun v hv ↦ by
              have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv); omega).trans hm_deg⟩⟩
      invFun := fun ⟨⟨I, hI⟩, ⟨e, he⟩⟩ ↦ ⟨indepFinsuppOfSupport I e, by
        have hsupp := support_indepFinsuppOfSupport I e
        refine ⟨(SimpleGraph.mem_indepLowerSet_iff).mpr
          (by rw [hsupp]; exact (SimpleGraph.mem_indepFinsets G I).mp hI), ?_⟩
        change (∑ v ∈ _, _) = n
        rw [hsupp, ← he, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
        simp only [smul_eq_mul, mul_one, ← Finset.sum_coe_sort I, indepFinsuppOfSupport,
          Finsupp.onFinset_apply]
        have hterm : ∀ v : I, (if hv : v.1 ∈ I then e ⟨v.1, hv⟩ + 1 else 0) = e v + 1 :=
          fun v ↦ by split_ifs with h <;> first | rfl | exact absurd v.2 h
        simp only [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
          Fintype.card_coe, smul_eq_mul, mul_one]⟩
      left_inv := fun ⟨m, _, _⟩ ↦ by
        apply Subtype.ext; ext v; dsimp only [indepFinsuppOfSupport]; rw [Finsupp.onFinset_apply]
        split_ifs with hv
        · have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hv)
          rw [Finsupp.onFinset_apply]; change m v - 1 + 1 = m v; omega
        · exact (Finsupp.notMem_support_iff.mp hv).symm
      right_inv := fun ⟨⟨I, hI⟩, ⟨e, he⟩⟩ ↦ by
        dsimp only; have hsupp := support_indepFinsuppOfSupport I e
        have hpair : ∀ {I₁ I₂ : Finset V} (hI : I₁ = I₂) {h₁ h₂ e₁ e₂},
            (∀ v hv₁ hv₂, e₁.1 ⟨v, hv₁⟩ = e₂.1 ⟨v, hv₂⟩) →
            (⟨⟨I₁, h₁⟩, e₁⟩ : Σ I : G.indepFinsets,
              {e : I.1 →₀ ℕ // Finsupp.weight (fun _ : I.1 ↦ (1 : ℕ)) e + I.1.card = n}) =
            ⟨⟨I₂, h₂⟩, e₂⟩ := fun hI _ _ _ _ heq ↦ by
          subst hI; congr 1; exact Subtype.ext (Finsupp.ext fun ⟨v, hv⟩ ↦ heq v hv hv)
        refine hpair hsupp fun v _ hv₂ ↦ ?_
        rw [Finsupp.onFinset_apply]; dsimp only [indepFinsuppOfSupport]
        rw [Finsupp.onFinset_apply]; simp [hv₂] }

private lemma finite_weight_add_eq {ι : Type*} [Finite ι] (c n : ℕ) :
    Finite {e : ι →₀ ℕ // Finsupp.weight (fun _ : ι ↦ (1 : ℕ)) e + c = n} := by
  cases nonempty_fintype ι
  refine Finite.of_injective (fun e i ↦ (⟨e.1 i, by
    have hle : e.1 i ≤ Finsupp.weight (fun _ : ι ↦ (1 : ℕ)) e.1 := by
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
      simpa using Finset.single_le_sum (f := fun j : ι ↦ e.1 j)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
    omega⟩ : Fin (n + 1))) fun _ _ h ↦ Subtype.ext (Finsupp.ext fun i ↦ Fin.mk.inj (congrFun h i))

private lemma coeff_finset_sum {ι R : Type*} [Semiring R] (s : Finset ι)
    (f : ι → Polynomial R) (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

/-- The Hilbert series of `G.EdgeRing K` satisfies
$H_{S/I(G)}(t) \cdot (1 - t)^{\alpha(G)} = h_G(t)$. -/
theorem edgeRingHilbertSeries_mul_one_sub_X_pow (K : Type*) [Field K] [Finite V]
    (G : SimpleGraph V) :
    edgeRingHilbertSeries K G * (1 - PowerSeries.X) ^ G.indepNum =
      (graphHPoly G : PowerSeries ℤ) := by
  cases nonempty_fintype V
  let S : Finset V → PowerSeries ℤ := fun I ↦ PowerSeries.mk fun k ↦
    (Nat.card {e : I →₀ ℕ // Finsupp.weight (fun _ : I ↦ (1 : ℕ)) e = k} : ℤ)
  have hhilb : edgeRingHilbertSeries K G = ∑ I ∈ G.indepFinsets, PowerSeries.X ^ I.card * S I := by
    ext n; rw [edgeRingHilbertSeries_def, GradedAlgebra.coeff_hilbertSeries, map_sum]
    have hfin_fiber : ∀ I : G.indepFinsets, Finite
        {e : I.1 →₀ ℕ // Finsupp.weight (fun _ : I.1 ↦ (1 : ℕ)) e + I.1.card = n} :=
      fun I ↦ finite_weight_add_eq I.1.card n
    have := Finite.of_equiv _ (monomialSupportEquiv G n).symm
    cases nonempty_fintype {m : V →₀ ℕ // (m.support : Set V) ∈ G.indepLowerSet ∧ m.degree = n}
    rw [Module.finrank_eq_card_basis (basisEdgeRingGrade K G n), ← Nat.card_eq_fintype_card,
      Nat.card_congr (monomialSupportEquiv G n), Nat.card_sigma, Nat.cast_sum,
      ← Finset.sum_coe_sort G.indepFinsets]
    refine Finset.sum_congr rfl fun I _ ↦ ?_; rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with hcn
    · simp only [S, PowerSeries.coeff_mk, Nat.cast_inj]
      exact Nat.card_congr (Equiv.subtypeEquivRight fun e ↦ by omega)
    · have : IsEmpty {e : I.1 →₀ ℕ // Finsupp.weight (fun _ : I.1 ↦ (1 : ℕ)) e + I.1.card = n} :=
        ⟨fun ⟨_, he⟩ ↦ by omega⟩; simp
  rw [hhilb, Finset.sum_mul]
  have hpoly_coe : (graphHPoly G : PowerSeries ℤ) = ∑ I ∈ G.indepFinsets,
      (PowerSeries.X : PowerSeries ℤ) ^ I.card * (1 - PowerSeries.X) ^ (G.indepNum - I.card) := by
    rw [graphHPoly_eq_sum_indepFinsets, show ∀ (s : Finset (Finset V)) (f : Finset V →
      Polynomial ℤ),
        ((∑ I ∈ s, f I : Polynomial ℤ) : PowerSeries ℤ) = ∑ I ∈ s, (f I : PowerSeries ℤ) from
      fun s f ↦ by ext m; rw [Polynomial.coeff_coe, coeff_finset_sum]; simp [Polynomial.coeff_coe]]
    exact Finset.sum_congr rfl fun I _ ↦ by
      rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_pow, Polynomial.coe_sub,
        Polynomial.coe_one, Polynomial.coe_X]
  rw [hpoly_coe]; refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hSI : S I * (1 - (PowerSeries.X : PowerSeries ℤ)) ^ I.card = 1 := by
    simpa [S, Finset.prod_const] using PowerSeries.mk_natCard_weight_mul_prod_one_sub_X_pow
      (R := ℤ) (ι := I) (d := fun _ : I ↦ (1 : ℕ)) (fun _ ↦ Nat.one_ne_zero)
  have hexp : (1 - (PowerSeries.X : PowerSeries ℤ)) ^ G.indepNum =
      (1 - PowerSeries.X) ^ I.card * (1 - PowerSeries.X) ^ (G.indepNum - I.card) := by
    rw [← pow_add, Nat.add_sub_of_le ((SimpleGraph.mem_indepFinsets G I).mp hI).card_le_indepNum]
  calc (PowerSeries.X : PowerSeries ℤ) ^ I.card * S I * (1 - PowerSeries.X) ^ G.indepNum
      = (PowerSeries.X : PowerSeries ℤ) ^ I.card * (S I * (1 - PowerSeries.X) ^ I.card) *
          (1 - PowerSeries.X) ^ (G.indepNum - I.card) := by rw [hexp]; ring
    _ = (PowerSeries.X : PowerSeries ℤ) ^ I.card *
          (1 - PowerSeries.X) ^ (G.indepNum - I.card) := by rw [hSI, mul_one]

/-- Uniqueness of the $h$-polynomial numerator in `edgeRingHilbertSeries_mul_one_sub_X_pow`. -/
theorem eq_graphHPoly_of_hilbertSeries_mul_eq (K : Type*) [Field K] [Finite V]
    (G : SimpleGraph V) (h : Polynomial ℤ)
    (hh : edgeRingHilbertSeries K G * (1 - PowerSeries.X) ^ G.indepNum = (h : PowerSeries ℤ)) :
    h = graphHPoly G := by
  ext n
  simpa only [Polynomial.coeff_coe] using
    congrArg (PowerSeries.coeff n) (hh.symm.trans (edgeRingHilbertSeries_mul_one_sub_X_pow K G))

/-- The constant coefficient of `edgeRingHilbertSeries K G` is `1`. -/
@[simp, grind =]
theorem coeff_zero_edgeRingHilbertSeries (K : Type*) [Field K] [Finite V] (G : SimpleGraph V) :
    PowerSeries.coeff 0 (edgeRingHilbertSeries K G) = 1 := by
  cases nonempty_fintype V
  have hc := congrArg PowerSeries.constantCoeff (edgeRingHilbertSeries_mul_one_sub_X_pow K G)
  have hpoly : PowerSeries.constantCoeff (graphHPoly G : PowerSeries ℤ) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, Polynomial.coeff_coe,
      Polynomial.coeff_zero_eq_eval_zero, eval_zero_graphHPoly]
  rw [map_mul, show PowerSeries.constantCoeff ((1 - (PowerSeries.X : PowerSeries ℤ)) ^ G.indepNum) =
    1 from by simp, mul_one, hpoly, ← PowerSeries.coeff_zero_eq_constantCoeff] at hc
  exact hc

end HPolynomial

/-! ### 2. Section 1 Results: $h$-Polynomial Degree, $\mathfrak{a}$-Invariant, and Criteria -/

section SectionOneResults

variable {V : Type*}

/-- The constant term $h_0(G)$ of the $h$-polynomial equals `1`. -/
@[simp, grind =]
theorem hCoeff_zero (G : SimpleGraph V) : hCoeff G 0 = 1 := by
  rw [hCoeff_def, Polynomial.coeff_zero_eq_eval_zero, eval_zero_graphHPoly]

/-- The top coefficient $h_{\deg h_G}(G)$ equals the leading coefficient of `graphHPoly G`. -/
theorem hCoeff_hPolyDegree (G : SimpleGraph V) :
    hCoeff G (hPolyDegree G) = (graphHPoly G).leadingCoeff := Polynomial.coeff_natDegree

/-- Coefficients of `graphHPoly G` strictly above `hPolyDegree G` vanish. -/
theorem hCoeff_eq_zero_of_lt (G : SimpleGraph V) {i : ℕ} (hi : hPolyDegree G < i) :
    hCoeff G i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt hi

private noncomputable def homogPoly (d : ℕ) (p u v : Polynomial ℤ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range (d + 1), Polynomial.C (p.coeff j) * u ^ j * v ^ (d - j)

private lemma homogPoly_independencePolynomial [Fintype V] (G : SimpleGraph V) :
    homogPoly G.indepNum G.independencePolynomial Polynomial.X (1 - Polynomial.X) =
      graphHPoly G := by
  simp only [homogPoly, PaperLib.SimpleGraph.coeff_independencePolynomial, graphHPoly_def]

private lemma homogPoly_mul {d₁ d₂ : ℕ} {p q : Polynomial ℤ}
    (hp : p.natDegree ≤ d₁) (hq : q.natDegree ≤ d₂) (u v : Polynomial ℤ) :
    homogPoly (d₁ + d₂) (p * q) u v = homogPoly d₁ p u v * homogPoly d₂ q u v := by
  rw [homogPoly, homogPoly, homogPoly, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1),
      x.1 + x.2 ∈ Finset.range (d₁ + d₂ + 1) := fun x hx ↦ by
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hx; rw [Finset.mem_range]; omega
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : ℕ × ℕ ↦ x.1 + x.2) hmaps]
  refine Finset.sum_congr rfl fun s _ ↦ ?_; rw [Polynomial.coeff_mul]
  have hsub : (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun x ↦ x.1 + x.2 = s) ⊆
      Finset.antidiagonal s := fun _ hx ↦ Finset.mem_antidiagonal.mpr (Finset.mem_filter.mp hx).2
  have hzero : ∀ x ∈ Finset.antidiagonal s,
      x ∉ (Finset.range (d₁ + 1) ×ˢ Finset.range (d₂ + 1)).filter (fun x ↦ x.1 + x.2 = s) →
      p.coeff x.1 * q.coeff x.2 = 0 := fun x hx hnot ↦ by
    have hsum : x.1 + x.2 = s := Finset.mem_antidiagonal.mp hx
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, not_and] at hnot
    by_cases h1 : x.1 < d₁ + 1
    · by_cases h2 : x.2 < d₂ + 1
      · exact (hnot ⟨h1, h2⟩ hsum).elim
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := q) (by omega), mul_zero]
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (p := p) (by omega), zero_mul]
  rw [(Finset.sum_subset hsub hzero).symm, map_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  obtain ⟨hmem, hsum⟩ := Finset.mem_filter.mp hx
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hmem
  rw [map_mul, ← show (d₁ - x.1) + (d₂ - x.2) = d₁ + d₂ - s by omega, ← hsum]
  simp only [pow_add]; ring

private lemma natDegree_X_add_one_pow (k : ℕ) :
    ((Polynomial.X + 1 : Polynomial ℤ) ^ k).natDegree = k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 : (Polynomial.X + 1 : Polynomial ℤ) ≠ 0 := Polynomial.X_add_C_ne_zero 1
    rw [pow_succ, Polynomial.natDegree_mul (pow_ne_zero k h1) h1, ih,
      show (Polynomial.X + 1 : Polynomial ℤ).natDegree = 1 by compute_degree!]

private lemma homogPoly_X_add_one_pow (k : ℕ) (u v : Polynomial ℤ) :
    homogPoly k ((Polynomial.X + 1) ^ k) u v = (u + v) ^ k := by
  induction k with
  | zero => simp [homogPoly]
  | succ k ih =>
    rw [pow_succ, homogPoly_mul (natDegree_X_add_one_pow k).le
      (show (Polynomial.X + 1 : Polynomial ℤ).natDegree ≤ 1 by compute_degree!), ih, pow_succ]
    congr 1; rw [homogPoly, Finset.sum_range_succ, Finset.sum_range_one]
    simp [Polynomial.coeff_one, add_comm]

private lemma natDegree_homogPoly_le {d : ℕ} (q : Polynomial ℤ) :
    (homogPoly d q Polynomial.X (1 - Polynomial.X)).natDegree ≤ d := by
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦ ?_
  have hjle : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlin : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
  have h2 : ((1 - Polynomial.X : Polynomial ℤ) ^ (d - j)).natDegree ≤ d - j :=
    (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (d - j) hlin)
  exact (Polynomial.natDegree_mul_le).trans
    ((add_le_add (Polynomial.natDegree_C_mul_X_pow_le (q.coeff j) j) h2).trans (by omega))

private lemma coeff_one_sub_X_pow (m : ℕ) :
    ((1 - Polynomial.X : Polynomial ℤ) ^ m).coeff m = (-1 : ℤ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlin : (1 - Polynomial.X : Polynomial ℤ).natDegree ≤ 1 := by compute_degree!
    have hdeg : ((1 - Polynomial.X : Polynomial ℤ) ^ m).natDegree ≤ m :=
      (Polynomial.natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left m hlin)
    rw [pow_succ, mul_sub, mul_one, Polynomial.coeff_sub,
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_succ_of_le hdeg), zero_sub,
      Polynomial.coeff_mul_X, ih, pow_succ']; ring

private lemma coeff_homogPoly_top {d : ℕ} {q : Polynomial ℤ} (hq : q.natDegree ≤ d) :
    (homogPoly d q Polynomial.X (1 - Polynomial.X)).coeff d = (-1 : ℤ) ^ d * q.eval (-1) := by
  rw [homogPoly, coeff_finset_sum]
  have hterm : ∀ j ∈ Finset.range (d + 1), (Polynomial.C (q.coeff j) * Polynomial.X ^ j *
      (1 - Polynomial.X) ^ (d - j)).coeff d = (-1 : ℤ) ^ d * (q.coeff j * (-1 : ℤ) ^ j) := by
    intro j hj
    have hd : d = (d - j) + j :=
      (Nat.sub_add_cancel (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).symm
    conv_lhs => rw [hd, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.coeff_monomial_mul]
    rw [show d - j + j - j = d - j by omega, coeff_one_sub_X_pow, ← show (-1 : ℤ) ^ d *
      (-1 : ℤ) ^ j = (-1 : ℤ) ^ (d - j) by
        conv_lhs => rw [hd, pow_add]; rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hq)]

/-- The coefficient of $t^{\alpha(G)}$ in `graphHPoly G` equals $(-1)^{\alpha(G)} P_G(-1)$. -/
theorem hCoeff_indepNum_eq [Fintype V] (G : SimpleGraph V) :
    hCoeff G G.indepNum = (-1 : ℤ) ^ G.indepNum * G.independencePolynomial.eval (-1) := by
  rw [hCoeff_def, ← homogPoly_independencePolynomial]
  exact coeff_homogPoly_top
    (PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum G).le

private lemma exists_homogPoly_rootMultiplicity [Fintype V] (G : SimpleGraph V) :
    ∃ Q : Polynomial ℤ,
      G.independencePolynomial = (Polynomial.X + 1) ^ rootMultiplicityNegOne G * Q ∧
      Q.eval (-1) ≠ 0 ∧ rootMultiplicityNegOne G ≤ G.indepNum ∧
      Q.natDegree ≤ G.indepNum - rootMultiplicityNegOne G ∧
      graphHPoly G =
        homogPoly (G.indepNum - rootMultiplicityNegOne G) Q Polynomial.X (1 - Polynomial.X) := by
  obtain ⟨Q, hmul, hndvd⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd
    G.independencePolynomial (PaperLib.SimpleGraph.independencePolynomial_ne_zero G) (-1 : ℤ)
  have hmul' : G.independencePolynomial = (Polynomial.X + 1) ^ rootMultiplicityNegOne G * Q := by
    simpa [rootMultiplicityNegOne_def, sub_neg_eq_add] using hmul
  have hQ_ne : Q ≠ 0 := fun h0 ↦
    PaperLib.SimpleGraph.independencePolynomial_ne_zero G (by simpa [h0] using hmul')
  have hpow_ne : (Polynomial.X + 1 : Polynomial ℤ) ^ rootMultiplicityNegOne G ≠ 0 :=
    pow_ne_zero _ (by simpa using Polynomial.X_add_C_ne_zero (1 : ℤ))
  have hdeg_mul : G.independencePolynomial.natDegree = rootMultiplicityNegOne G + Q.natDegree := by
    rw [hmul', Polynomial.natDegree_mul hpow_ne hQ_ne, natDegree_X_add_one_pow]
  have hdeg_le := (PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum G).le
  have hk_le : rootMultiplicityNegOne G ≤ G.indepNum := by omega
  have hQ_deg : Q.natDegree ≤ G.indepNum - rootMultiplicityNegOne G := by omega
  have hH_eq : graphHPoly G =
      homogPoly (G.indepNum - rootMultiplicityNegOne G) Q Polynomial.X (1 - Polynomial.X) := by
    rw [← homogPoly_independencePolynomial]; conv_lhs => rw [← Nat.add_sub_of_le hk_le, hmul']
    rw [homogPoly_mul (natDegree_X_add_one_pow _).le hQ_deg, homogPoly_X_add_one_pow,
      show (Polynomial.X + (1 - Polynomial.X) : Polynomial ℤ) = 1 by ring, one_pow, one_mul]
  exact ⟨Q, hmul', fun hev ↦ hndvd (Polynomial.dvd_iff_isRoot.mpr hev), hk_le, hQ_deg, hH_eq⟩

/-- The $h$-polynomial `graphHPoly G` is nonzero for every finite simple graph `G`. -/
theorem graphHPoly_ne_zero [Finite V] (G : SimpleGraph V) : graphHPoly G ≠ 0 := by
  cases nonempty_fintype V
  obtain ⟨Q, _, hQ_eval, _, hQ_deg, hH_eq⟩ := exists_homogPoly_rootMultiplicity G
  intro hzero
  have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff (G.indepNum - rootMultiplicityNegOne G)) hH_eq
  rw [hzero, Polynomial.coeff_zero, coeff_homogPoly_top hQ_deg] at hc
  exact mul_ne_zero (pow_ne_zero _ (by decide)) hQ_eval hc.symm

/-- The degree of `graphHPoly G` as a `WithBot ℕ` equals `(hPolyDegree G : WithBot ℕ)`. -/
@[simp, grind =]
theorem degree_graphHPoly [Finite V] (G : SimpleGraph V) :
    (graphHPoly G).degree = (hPolyDegree G : WithBot ℕ) :=
  Polynomial.degree_eq_natDegree (graphHPoly_ne_zero G)

/-- The multiplicity of `-1` as a root of `G.independencePolynomial` is at most `G.indepNum`. -/
theorem rootMultiplicityNegOne_le_indepNum [Fintype V] (G : SimpleGraph V) :
    rootMultiplicityNegOne G ≤ G.indepNum :=
  (exists_homogPoly_rootMultiplicity G).choose_spec.2.2.1

/-- For every finite simple graph `G`, $\deg h_G(t) = \alpha(G) - M(G)$. -/
theorem hPolyDegree_eq [Fintype V] (G : SimpleGraph V) :
    hPolyDegree G = G.indepNum - rootMultiplicityNegOne G := by
  obtain ⟨Q, _, hQ_eval, _, hQ_deg, hH_eq⟩ := exists_homogPoly_rootMultiplicity G
  rw [hPolyDegree_def, hH_eq]
  refine le_antisymm (natDegree_homogPoly_le Q) (Polynomial.le_natDegree_of_ne_zero ?_)
  rw [coeff_homogPoly_top hQ_deg]; exact mul_ne_zero (pow_ne_zero _ (by decide)) hQ_eval

/-- Additive form of `hPolyDegree_eq`: `hPolyDegree G + rootMultiplicityNegOne G = G.indepNum`. -/
theorem hPolyDegree_add_rootMultiplicityNegOne [Fintype V] (G : SimpleGraph V) :
    hPolyDegree G + rootMultiplicityNegOne G = G.indepNum := by
  rw [hPolyDegree_eq]; exact Nat.sub_add_cancel (rootMultiplicityNegOne_le_indepNum G)

/-- The degree of the $h$-polynomial is at most `G.indepNum`. -/
theorem hPolyDegree_le_indepNum [Finite V] (G : SimpleGraph V) : hPolyDegree G ≤ G.indepNum := by
  cases nonempty_fintype V; rw [hPolyDegree_eq]; exact Nat.sub_le _ _

/-- For every finite simple graph `G`, $\mathfrak{a}(G) = -M(G)$. -/
theorem aInvariant_eq_neg_rootMultiplicityNegOne [Fintype V] (G : SimpleGraph V) :
    aInvariant G = -(rootMultiplicityNegOne G : ℤ) := by
  rw [aInvariant_def, hPolyDegree_eq, Nat.cast_sub (rootMultiplicityNegOne_le_indepNum G)]; ring

/-- The $\mathfrak{a}$-invariant of a finite simple graph is always nonpositive. -/
theorem aInvariant_nonpos [Finite V] (G : SimpleGraph V) : aInvariant G ≤ 0 := by
  cases nonempty_fintype V; rw [aInvariant_eq_neg_rootMultiplicityNegOne]
  exact Int.neg_nonpos_of_nonneg (Nat.cast_nonneg _)

/-- `rootMultiplicityNegOne G = 0` if and only if `G.independencePolynomial.eval (-1) ≠ 0`. -/
@[simp, grind =]
theorem rootMultiplicityNegOne_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    rootMultiplicityNegOne G = 0 ↔ G.independencePolynomial.eval (-1) ≠ 0 := by
  rw [rootMultiplicityNegOne_def, Polynomial.rootMultiplicity_eq_zero_iff]
  simp [PaperLib.SimpleGraph.independencePolynomial_ne_zero G, Polynomial.IsRoot]

/-- For every finite simple graph `G`, $\mathfrak{a}(G) = 0 \iff P_G(-1) \neq 0$. -/
@[simp, grind =]
theorem aInvariant_eq_zero_iff [Fintype V] (G : SimpleGraph V) :
    aInvariant G = 0 ↔ G.independencePolynomial.eval (-1) ≠ 0 := by
  rw [aInvariant_eq_neg_rootMultiplicityNegOne, neg_eq_zero, Nat.cast_eq_zero,
    rootMultiplicityNegOne_eq_zero_iff]

/-- A finite simple graph `G` is pseudo-Gorenstein$^{*}$ iff $P_G(-1) = (-1)^{\alpha(G)}$. -/
@[simp, grind =]
theorem isPseudoGorensteinStar_iff [Fintype V] (G : SimpleGraph V) :
    IsPseudoGorensteinStar G ↔ G.independencePolynomial.eval (-1) = (-1 : ℤ) ^ G.indepNum := by
  rw [isPseudoGorensteinStar_def, isPseudoGorenstein_iff, aInvariant_eq_zero_iff]
  refine ⟨fun ⟨hlead, heval⟩ ↦ ?_, fun heval ↦ ?_⟩
  · have hdeg : hPolyDegree G = G.indepNum := by
      rw [hPolyDegree_eq, (rootMultiplicityNegOne_eq_zero_iff G).mpr heval, Nat.sub_zero]
    have hc : hCoeff G G.indepNum = 1 := by rw [← hdeg, hCoeff_hPolyDegree, hlead]
    rw [hCoeff_indepNum_eq] at hc
    have hmul := congrArg (fun z : ℤ ↦ (-1 : ℤ) ^ G.indepNum * z) hc
    have hsq : (-1 : ℤ) ^ G.indepNum * (-1 : ℤ) ^ G.indepNum = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    rwa [← mul_assoc, hsq, one_mul, mul_one] at hmul
  · have hne : G.independencePolynomial.eval (-1) ≠ 0 := heval ▸ pow_ne_zero _ (by decide)
    have hdeg : hPolyDegree G = G.indepNum := by
      rw [hPolyDegree_eq, (rootMultiplicityNegOne_eq_zero_iff G).mpr hne, Nat.sub_zero]
    refine ⟨?_, hne⟩
    rw [← hCoeff_hPolyDegree, hdeg, hCoeff_indepNum_eq, heval, ← pow_add, ← two_mul, pow_mul]
    norm_num

/-- Hilbert-series characterization of `IsPseudoGorensteinStar`. -/
theorem isPseudoGorensteinStar_iff_hilbertSeries (K : Type*) [Field K] [Finite V]
    (G : SimpleGraph V) :
    IsPseudoGorensteinStar G ↔
      (hPolyDegree G : WithBot ℕ∞) = ringKrullDim (G.EdgeRing K) ∧
      ∃ h : Polynomial ℤ, edgeRingHilbertSeries K G * (1 - PowerSeries.X) ^ G.indepNum =
        (h : PowerSeries ℤ) ∧ h.leadingCoeff = 1 := by
  rw [isPseudoGorensteinStar_def, isPseudoGorenstein_iff, aInvariant_def,
    ringKrullDim_edgeRing_eq_indepNum]
  have ha : ((hPolyDegree G : ℤ) - (G.indepNum : ℤ) = 0) ↔
      ((hPolyDegree G : WithBot ℕ∞) = (G.indepNum : WithBot ℕ∞)) :=
    ⟨fun h ↦ by simp [show hPolyDegree G = G.indepNum by omega], fun h ↦ by
      have hnat : hPolyDegree G = G.indepNum := by exact_mod_cast (WithBot.coe_injective h)
      omega⟩
  rw [ha, and_comm]
  exact and_congr_right fun _ ↦ ⟨fun hlead ↦ ⟨graphHPoly G,
    edgeRingHilbertSeries_mul_one_sub_X_pow K G, hlead⟩, fun ⟨h, hh, hlead⟩ ↦ by
      rwa [eq_graphHPoly_of_hilbertSeries_mul_eq K G h hh] at hlead⟩

end SectionOneResults

/-! ### 3. Vertex-Deletion and Closed-Neighborhood Deletion Recursion -/

section DeletionRecursion

variable {V : Type*}

/-- Vertex-deletion recursion for the independence polynomial of a finite simple graph:
$P_G(x) = P_{G - v}(x) + x\,P_{G - N[v]}(x)$. -/
theorem independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighbor [Fintype V]
    (G : SimpleGraph V) (v : V) [Fintype {x : V // x ≠ v}]
    [Fintype {x : V // x ∉ G.closedNeighborSet v}] :
    G.independencePolynomial =
      (G.deleteVertex v).independencePolynomial +
        Polynomial.X * (G.deleteClosedNeighborhood v).independencePolynomial :=
  PaperLib.SimpleGraph.independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighborhood
    G v

/-- Evaluating the vertex-deletion recursion at `x = -1` gives
$P_G(-1) = P_{G - v}(-1) - P_{G - N[v]}(-1)$. -/
theorem eval_neg_one_independencePolynomial_eq_sub [Fintype V] (G : SimpleGraph V) (v : V)
    [Fintype {x : V // x ≠ v}] [Fintype {x : V // x ∉ G.closedNeighborSet v}] :
    G.independencePolynomial.eval (-1) =
      (G.deleteVertex v).independencePolynomial.eval (-1) -
        (G.deleteClosedNeighborhood v).independencePolynomial.eval (-1) := by
  rw [independencePolynomial_eq_deleteVertex_add_X_mul_deleteClosedNeighbor G v,
    Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X]; ring

/-- Vertex-deletion recursion for the independence number:
$\alpha(G) = \max(\alpha(G - v), 1 + \alpha(G - N[v]))$. -/
theorem indepNum_eq_max_deleteVertex_succ_deleteClosedNeighbor [Finite V]
    (G : SimpleGraph V) (v : V) :
    G.indepNum =
      max (G.deleteVertex v).indepNum (1 + (G.deleteClosedNeighborhood v).indepNum) := by
  have hiff : ∀ k : ℕ, k + 1 ≤ G.indepNum ↔
      k + 1 ≤ max (G.deleteVertex v).indepNum (1 + (G.deleteClosedNeighborhood v).indepNum) :=
    fun k ↦ by
      rw [← PaperLib.SimpleGraph.indepSetCount_pos_iff_le_indepNum,
        PaperLib.SimpleGraph.indepSetCount_succ_eq_deleteVertex_add_deleteClosedNeighborhood
          G v k,
        Nat.add_pos_iff_pos_or_pos, PaperLib.SimpleGraph.indepSetCount_pos_iff_le_indepNum,
        PaperLib.SimpleGraph.indepSetCount_pos_iff_le_indepNum]; omega
  have ha : 1 ≤ G.indepNum := PaperLib.SimpleGraph.indepSetCount_pos_iff_le_indepNum.mp (by
    have : Nonempty V := ⟨v⟩; rw [PaperLib.SimpleGraph.indepSetCount_one]; exact Nat.card_pos)
  have hb : 1 ≤ max (G.deleteVertex v).indepNum (1 + (G.deleteClosedNeighborhood v).indepNum) := by
    omega
  exact le_antisymm
    (by simpa [Nat.sub_add_cancel ha] using (hiff (G.indepNum - 1)).mp (Nat.sub_add_cancel ha).le)
    (by simpa [Nat.sub_add_cancel hb] using (hiff _).mpr (Nat.sub_add_cancel hb).le)

end DeletionRecursion

/-! ### 4. Isomorphism Invariance -/

section IsoInvariance

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- Graph isomorphisms preserve `graphHPoly`. -/
theorem graphHPoly_eq_of_iso (e : G ≃g H) : graphHPoly G = graphHPoly H := by
  rw [graphHPoly_def, graphHPoly_def, SimpleGraph.indepNum_eq_of_iso e]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [e.indepSetCount_eq i]

/-- Graph isomorphisms preserve `hCoeff`. -/
theorem hCoeff_eq_of_iso (e : G ≃g H) (i : ℕ) : hCoeff G i = hCoeff H i := by rw [hCoeff_def,
  hCoeff_def, graphHPoly_eq_of_iso e]

/-- Graph isomorphisms preserve `rootMultiplicityNegOne`. -/
theorem rootMultiplicityNegOne_eq_of_iso [Fintype V] [Fintype W] (e : G ≃g H) :
    rootMultiplicityNegOne G = rootMultiplicityNegOne H := by rw [rootMultiplicityNegOne_def,
  rootMultiplicityNegOne_def, e.independencePolynomial_eq]

/-- Graph isomorphisms preserve `hPolyDegree`. -/
theorem hPolyDegree_eq_of_iso (e : G ≃g H) : hPolyDegree G = hPolyDegree H := by
  rw [hPolyDegree_def,
  hPolyDegree_def, graphHPoly_eq_of_iso e]

/-- Graph isomorphisms preserve `aInvariant`. -/
theorem aInvariant_eq_of_iso (e : G ≃g H) : aInvariant G = aInvariant H := by rw [aInvariant_def,
  aInvariant_def, hPolyDegree_eq_of_iso e, SimpleGraph.indepNum_eq_of_iso e]

/-- Graph isomorphisms preserve `IsPseudoGorenstein`. -/
theorem isPseudoGorenstein_iff_of_iso (e : G ≃g H) : IsPseudoGorenstein G ↔ IsPseudoGorenstein H :=
  by rw [isPseudoGorenstein_iff, isPseudoGorenstein_iff, graphHPoly_eq_of_iso e]

/-- Graph isomorphisms preserve `IsPseudoGorensteinStar`. -/
theorem isPseudoGorensteinStar_iff_of_iso [Finite V] [Finite W] (e : G ≃g H) :
    IsPseudoGorensteinStar G ↔ IsPseudoGorensteinStar H := by
  cases nonempty_fintype V; cases nonempty_fintype W
  rw [isPseudoGorensteinStar_iff, isPseudoGorensteinStar_iff, e.independencePolynomial_eq,
    SimpleGraph.indepNum_eq_of_iso e]

end IsoInvariance

/-! ### 5. Concrete Witnesses on Finite Graphs -/

section Witnesses

private lemma indepFinsets_eq_filter_decidable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.indepFinsets = Finset.univ.filter (fun I : Finset V ↦ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v) := by
  ext I; rw [SimpleGraph.mem_indepFinsets, SimpleGraph.isIndepSet_iff, Finset.mem_filter]
  exact ⟨fun h ↦ ⟨Finset.mem_univ I, fun u hu v hv hadj ↦
      if huv : u = v then G.loopless.irrefl u (huv ▸ hadj) else h hu hv huv hadj⟩,
    fun ⟨_, h⟩ u hu v hv _ hadj ↦ h u hu v hv hadj⟩

private lemma eval_neg_one_independencePolynomial_eq_sum {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.independencePolynomial.eval (-1) =
      ∑ I ∈ Finset.univ.filter (fun I : Finset V ↦ ∀ u ∈ I, ∀ v ∈ I, ¬ G.Adj u v),
        (-1 : ℤ) ^ I.card := by
  rw [SimpleGraph.independencePolynomial_def, indepFinsets_eq_filter_decidable,
    Polynomial.eval_finsetSum]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [Polynomial.eval_pow, Polynomial.eval_X]

/-- Witness 1: The complete graph $K_2$ on `Fin 2` is pseudo-Gorenstein$^{*}$. -/
theorem isPseudoGorensteinStar_top_fin_two :
    IsPseudoGorensteinStar (⊤ : SimpleGraph (Fin 2)) := by
  rw [isPseudoGorensteinStar_iff, SimpleGraph.indepNum_top_of_nonempty,
    eval_neg_one_independencePolynomial_eq_sum]; decide

/-- Concrete Hilbert-series witness over `ℚ`: $H_{S/I(K_2)}(t) \cdot (1 - t) = 1 + t$. -/
theorem edgeRingHilbertSeries_top_fin_two_mul_one_sub_X :
    edgeRingHilbertSeries ℚ (⊤ : SimpleGraph (Fin 2)) * (1 - PowerSeries.X) =
      ((Polynomial.X + 1 : Polynomial ℤ) : PowerSeries ℤ) := by
  have hH : graphHPoly (⊤ : SimpleGraph (Fin 2)) = Polynomial.X + 1 := by
    rw [graphHPoly_def, SimpleGraph.indepNum_top_of_nonempty, Finset.sum_range_succ,
      Finset.sum_range_one, SimpleGraph.indepSetCount_zero,
      PaperLib.SimpleGraph.indepSetCount_one,
      Nat.card_fin]; simp; ring
  have h := edgeRingHilbertSeries_mul_one_sub_X_pow ℚ (⊤ : SimpleGraph (Fin 2))
  rwa [SimpleGraph.indepNum_top_of_nonempty, pow_one, hH] at h

/-- Explicit `ℚ`-field witness for `isPseudoGorensteinStar_iff_hilbertSeries` on $K_2$. -/
theorem isPseudoGorensteinStar_top_fin_two_hilbertSeries :
    (hPolyDegree (⊤ : SimpleGraph (Fin 2)) : WithBot ℕ∞) =
      ringKrullDim ((⊤ : SimpleGraph (Fin 2)).EdgeRing ℚ) ∧
    ∃ h : Polynomial ℤ, edgeRingHilbertSeries ℚ (⊤ : SimpleGraph (Fin 2)) *
      (1 - PowerSeries.X) ^ 1 = (h : PowerSeries ℤ) ∧ h.leadingCoeff = 1 := by
  simpa [SimpleGraph.indepNum_top_of_nonempty] using (isPseudoGorensteinStar_iff_hilbertSeries
    ℚ (⊤ : SimpleGraph (Fin 2))).mp isPseudoGorensteinStar_top_fin_two

/-- Witness 2: $K_3$ on `Fin 3` has $\mathfrak{a}(K_3) = 0$ yet is not pseudo-Gorenstein$^{*}$. -/
theorem aInvariant_top_fin_three_eq_zero : aInvariant (⊤ : SimpleGraph (Fin 3)) = 0 := by
  rw [aInvariant_eq_zero_iff, eval_neg_one_independencePolynomial_eq_sum]; decide

/-- $K_3$ on `Fin 3` is not pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_top_fin_three :
    ¬ IsPseudoGorensteinStar (⊤ : SimpleGraph (Fin 3)) := by
  rw [isPseudoGorensteinStar_iff, SimpleGraph.indepNum_top_of_nonempty,
    eval_neg_one_independencePolynomial_eq_sum]; decide

/-- The 4-vertex graph $K_2 \sqcup \overline{K_2}$ with a single edge `{0, 1}` on `Fin 4`. -/
@[expose] def singleEdgeFinFour : SimpleGraph (Fin 4) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
  symm := ⟨fun _ _ h ↦ h.elim (fun ⟨h0, h1⟩ ↦ Or.inr ⟨h1, h0⟩)
    (fun ⟨h1, h0⟩ ↦ Or.inl ⟨h0, h1⟩)⟩
  loopless := ⟨fun u h ↦ by fin_cases u <;> simp at h⟩

/-- Adjacency characterization for `singleEdgeFinFour`. -/
@[simp, grind =]
lemma singleEdgeFinFour_adj (u v : Fin 4) :
    singleEdgeFinFour.Adj u v ↔ (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := Iff.rfl

private instance decidableRel_singleEdgeFinFour : DecidableRel singleEdgeFinFour.Adj :=
  fun u v ↦ inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)))

private lemma indepNum_singleEdgeFinFour : singleEdgeFinFour.indepNum = 3 := by
  refine le_antisymm ?_ ((show singleEdgeFinFour.IsIndepSet
      (({0, 2, 3} : Finset (Fin 4)) : Set (Fin 4)) from
      fun u _ v _ _ ↦ by revert u v; decide).card_le_indepNum)
  obtain ⟨I, hI⟩ := singleEdgeFinFour.exists_isNIndepSet_indepNum; rw [← hI.card_eq]
  refine (by decide : ∀ J : Finset (Fin 4), (∀ u ∈ J, ∀ v ∈ J, ¬ singleEdgeFinFour.Adj u v) →
    J.card ≤ 3) I fun u hu v hv hadj ↦ if huv : u = v then
      singleEdgeFinFour.loopless.irrefl u (huv ▸ hadj) else hI.isIndepSet hu hv huv hadj

private lemma independencePolynomial_singleEdgeFinFour :
    singleEdgeFinFour.independencePolynomial = (Polynomial.X + 1) ^ 2 * (2 * Polynomial.X + 1) := by
  let P : Polynomial ℤ := 1 + 4 * Polynomial.X + 5 * Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3
  rw [show (Polynomial.X + 1 : Polynomial ℤ) ^ 2 * (2 * Polynomial.X + 1) = P by ring]; ext i
  by_cases hi : i < 5
  · have hcoeff : ∀ j : Fin 5, (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin 4) ↦ ∀ u ∈ I,
        ∀ v ∈ I, ¬ singleEdgeFinFour.Adj u v), if I.card = j.1 then (1 : ℤ) else 0) =
        P.coeff j.1 := fun j ↦ by
      rw [show (∑ I ∈ Finset.univ.filter (fun I : Finset (Fin 4) ↦ ∀ u ∈ I, ∀ v ∈ I,
          ¬ singleEdgeFinFour.Adj u v), if I.card = j.1 then (1 : ℤ) else 0) =
          ![1, 4, 5, 2, 0] j by revert j; decide]
      fin_cases j <;> simp [P, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow]
    rw [← hcoeff ⟨i, hi⟩, SimpleGraph.independencePolynomial_def,
      indepFinsets_eq_filter_decidable, coeff_finset_sum]
    refine Finset.sum_congr (by congr 1) fun I _ ↦ ?_; rw [Polynomial.coeff_X_pow]
    split_ifs with h1 h2 h2 <;> first | rfl | exact (h2 h1.symm).elim | exact (h1 h2.symm).elim
  · have hdegP : P.natDegree ≤ 4 := by dsimp only [P]; compute_degree!
    have hdegG : singleEdgeFinFour.independencePolynomial.natDegree ≤ 4 := by
      rw [PaperLib.SimpleGraph.natDegree_independencePolynomial_eq_indepNum,
        indepNum_singleEdgeFinFour]; decide
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),
      Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Witness 3: `singleEdgeFinFour` ($K_2 \sqcup \overline{K_2}$) has $\mathfrak{a}(G) = -2$. -/
theorem aInvariant_singleEdgeFinFour_eq_neg_two : aInvariant singleEdgeFinFour = -2 := by
  rw [aInvariant_eq_neg_rootMultiplicityNegOne, rootMultiplicityNegOne_def,
    independencePolynomial_singleEdgeFinFour]
  have hpow_ne : (Polynomial.X + 1 : Polynomial ℤ) ^ 2 ≠ 0 :=
    pow_ne_zero 2 (by simpa using Polynomial.X_add_C_ne_zero (1 : ℤ))
  have hlin_ne : (2 * Polynomial.X + 1 : Polynomial ℤ) ≠ 0 := fun h ↦ by
    simpa using congrArg (fun p : Polynomial ℤ ↦ p.coeff 0) h
  rw [Polynomial.rootMultiplicity_mul (mul_ne_zero hpow_ne hlin_ne),
    show (Polynomial.X + 1 : Polynomial ℤ) = Polynomial.X - Polynomial.C (-1) by simp,
    Polynomial.rootMultiplicity_X_sub_C_pow (-1 : ℤ) 2,
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot])]; norm_num

/-- `singleEdgeFinFour` is pseudo-Gorenstein ($h_G(t) = 1 + t$) with $\mathfrak{a}(G) = -2$. -/
theorem isPseudoGorenstein_singleEdgeFinFour : IsPseudoGorenstein singleEdgeFinFour := by
  rw [isPseudoGorenstein_iff]
  have hmult : rootMultiplicityNegOne singleEdgeFinFour = 2 := by
    have ha := aInvariant_singleEdgeFinFour_eq_neg_two
    rw [aInvariant_eq_neg_rootMultiplicityNegOne] at ha; omega
  obtain ⟨Q, hmul, _, _, _, hH_eq⟩ := exists_homogPoly_rootMultiplicity singleEdgeFinFour
  rw [hmult] at hH_eq hmul; rw [indepNum_singleEdgeFinFour] at hH_eq
  rw [independencePolynomial_singleEdgeFinFour] at hmul
  have hQ : Q = 2 * Polynomial.X + 1 := mul_left_cancel₀
    (pow_ne_zero 2 (by simpa using Polynomial.X_add_C_ne_zero (1 : ℤ))) hmul.symm
  have hH : graphHPoly singleEdgeFinFour = Polynomial.X + 1 := by
    rw [hH_eq, hQ, show (3 : ℕ) - 2 = 1 from rfl, homogPoly, Finset.sum_range_succ,
      Finset.sum_range_one]; simp [Polynomial.coeff_one, Polynomial.coeff_X]; ring
  rw [hH]; exact Polynomial.leadingCoeff_X_add_C 1

/-- `singleEdgeFinFour` is not pseudo-Gorenstein$^{*}$ since $\mathfrak{a}(G) = -2 \neq 0$. -/
theorem not_isPseudoGorensteinStar_singleEdgeFinFour :
    ¬ IsPseudoGorensteinStar singleEdgeFinFour := by
  rw [isPseudoGorensteinStar_def]
  intro ⟨_, ha⟩; rw [aInvariant_singleEdgeFinFour_eq_neg_two] at ha; norm_num at ha

private instance decidableRel_cycleFour : DecidableRel SimpleGraph.cycleFour.Adj :=
  fun u v ↦ decidable_of_iff (u + 1 = v ∨ v + 1 = u) (SimpleGraph.cycleFour_adj u v).symm

/-- Witness 4: $C_4$ (`SimpleGraph.cycleFour`) has $\mathfrak{a}(C_4) = 0$. -/
theorem aInvariant_cycleFour_eq_zero : aInvariant SimpleGraph.cycleFour = 0 := by
  rw [aInvariant_eq_zero_iff, eval_neg_one_independencePolynomial_eq_sum]; decide

/-- $C_4$ (`SimpleGraph.cycleFour`) is not pseudo-Gorenstein$^{*}$. -/
theorem not_isPseudoGorensteinStar_cycleFour : ¬ IsPseudoGorensteinStar SimpleGraph.cycleFour := by
  rw [isPseudoGorensteinStar_iff, SimpleGraph.indepNum_cycleFour,
    eval_neg_one_independencePolynomial_eq_sum]; decide

end Witnesses

end Papers.arxiv_2603_08502
