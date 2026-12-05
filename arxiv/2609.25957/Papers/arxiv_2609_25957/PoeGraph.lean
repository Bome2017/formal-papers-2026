module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tapa Manna, Supriyo Dutta, Baby
   Bhattacharya, "Structural Characterizations and Algebraic Realizations of a Family of Regular
   Integral Graphs", arXiv:2609.25957, https://arxiv.org/abs/2609.25957. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.GroupTheory.Exponent
public import Mathlib.GroupTheory.PGroup

/-!
# The Proper POE Complement Graph and Degree Criteria in Finite 2-Groups

Formalization of Section 3 of `arXiv:2609.25957`: the Proper Prime-Order Element Graph, its
complement (the Proper POE Complement Graph), group realizations, involution counts, adjacency and
vertex-degree formulas in finite 2-groups, and the regularity criterion on the exponent.

## Main declarations

- **Proper prime-order element graph and its complement**:
  - `Papers.arxiv_2609_25957.properPrimeOrderGraph`, `properPrimeOrderGraph_def`,
    `properPrimeOrderGraph_adj`, `instDecidableRelProperPrimeOrderGraphAdj`,
    `instFintypeNonidentity`.
  - `Papers.arxiv_2609_25957.properPoeComplGraph`, `properPoeComplGraph_def`,
    `properPoeComplGraph_adj`, `compl_properPoeComplGraph`,
    `instDecidableRelProperPoeComplGraphAdj`.
  - `Papers.arxiv_2609_25957.properPrimeOrderGraphIsoOfMulEquiv`,
    `properPrimeOrderGraphIsoOfMulEquiv_apply`, `properPrimeOrderGraphIsoOfMulEquiv_symm_apply`,
    `properPoeComplGraphIsoOfMulEquiv`, `properPoeComplGraphIsoOfMulEquiv_apply`,
    `properPoeComplGraphIsoOfMulEquiv_symm_apply`, `card_nonidentity`.
- **Group realizations**:
  - `Papers.arxiv_2609_25957.IsPoeComplRealization`, `isPoeComplRealization_def`,
    `IsPoeComplRealization.of_mulEquiv`.
  - `Papers.arxiv_2609_25957.IsPoeComplRealizable`, `isPoeComplRealizable_def`,
    `isPoeComplRealizable_iff_exists`.
- **Involution counts**:
  - `Papers.arxiv_2609_25957.involutionCount`, `involutionCount_def`, `involutionCount_congr`,
    `card_sq_eq_one_eq_succ_involutionCount`, `involutionCount_eq_card_filter`.
- **Adjacency and degrees in finite 2-groups**:
  - `Papers.arxiv_2609_25957.properPoeComplGraph_adj_iff_of_isPGroup_two`,
    `properPrimeOrderGraph_adj_iff_of_isPGroup_two`.
  - `Papers.arxiv_2609_25957.degree_properPrimeOrderGraph_add_indicators`,
    `degree_properPoeComplGraph_add_card_primeOrder`, `degree_properPoeComplGraph`.
  - `Papers.arxiv_2609_25957.isPGroup_two_of_even_card_of_isRegularOfDegree_properPoeComplGraph`,
    `isPGroup_two_of_forall_pow_four_eq_one`, `isPGroup_two_of_exponent_eq_four`.
  - `Papers.arxiv_2609_25957.orderOf_nonidentity_dichotomy_of_isPGroup_two`,
    `degree_properPoeComplGraph_of_orderOf_eq_two_or_four`,
    `degree_properPoeComplGraph_of_eight_le_orderOf`, `degree_properPoeComplGraph_of_isPGroup_two`.
- **Regularity criterion and concrete witnesses**:
  - `Papers.arxiv_2609_25957.exists_isRegularOfDegree_properPoeComplGraph_iff_exponent_le_four`,
    `not_exists_isRegularOfDegree_properPoeComplGraph_zmod_eight`,
    `isRegularOfDegree_properPoeComplGraph_quaternionGroup_two`.

## Source correspondence

`Integral_graph.tex`, Section 3 (lines 170–235):
- Proper Prime Order Element Graph (lines 174–176): `properPrimeOrderGraph`.
- `\label{complement_POE}` (lines 178–182): `properPoeComplGraph`.
- `\label{realizable_graph}` (lines 186–189): `IsPoeComplRealization`, `IsPoeComplRealizable`.
- `\label{adjacent_lemma}` (lines 191–194): `properPoeComplGraph_adj_iff_of_isPGroup_two`,
  `properPrimeOrderGraph_adj_iff_of_isPGroup_two`.
- `\label{degree_theorem}` (lines 202–211):
  `degree_properPoeComplGraph_of_orderOf_eq_two_or_four`,
  `degree_properPoeComplGraph_of_eight_le_orderOf`,
  `degree_properPoeComplGraph_of_isPGroup_two`.
- `\label{exponent_corollary}` (lines 227–229):
  `exists_isRegularOfDegree_properPoeComplGraph_iff_exponent_le_four`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_25957

open SimpleGraph Finset

/-! ### 1. Proper Prime-Order Element Graph and Complement -/

section ProperPrimeOrder

/-- The proper prime-order element graph on the non-identity elements of a group `G`:
two distinct non-identity elements `x` and `y` are adjacent if and only if `orderOf (x * y)`
is prime. -/
def properPrimeOrderGraph (G : Type*) [Group G] : SimpleGraph {x : G // x ≠ 1} where
  Adj x y := x ≠ y ∧ (orderOf (x.1 * y.1)).Prime
  symm := ⟨fun x y ⟨hne, hp⟩ ↦ by
    refine ⟨hne.symm, ?_⟩
    have hconj : (MulAut.conj x.1⁻¹) (x.1 * y.1) = y.1 * x.1 := by simp
    rwa [← MulEquiv.orderOf_eq (MulAut.conj x.1⁻¹) (x.1 * y.1), hconj] at hp⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional expansion of `properPrimeOrderGraph`. -/
theorem properPrimeOrderGraph_def (G : Type*) [Group G] :
    properPrimeOrderGraph G =
      { Adj := fun x y ↦ x ≠ y ∧ (orderOf (x.1 * y.1)).Prime
        symm := ⟨fun x y ⟨hne, hp⟩ ↦ by
          refine ⟨hne.symm, ?_⟩
          have hconj : (MulAut.conj x.1⁻¹) (x.1 * y.1) = y.1 * x.1 := by simp
          rwa [← MulEquiv.orderOf_eq (MulAut.conj x.1⁻¹) (x.1 * y.1), hconj] at hp⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
theorem properPrimeOrderGraph_adj {G : Type*} [Group G] {x y : {g : G // g ≠ 1}} :
    (properPrimeOrderGraph G).Adj x y ↔ x ≠ y ∧ (orderOf (x.1 * y.1)).Prime :=
  Iff.rfl

/-- Classical decidability of adjacency in `properPrimeOrderGraph`. -/
noncomputable instance instDecidableRelProperPrimeOrderGraphAdj (G : Type*) [Group G] :
    DecidableRel (properPrimeOrderGraph G).Adj :=
  Classical.decRel _

/-- Classical finiteness of the subtype `{x : G // x ≠ 1}` for any `Fintype` group `G`. -/
noncomputable scoped instance instFintypeNonidentity (G : Type*) [Group G] [Fintype G] :
    Fintype {x : G // x ≠ 1} :=
  let _ := Classical.decEq G
  inferInstance

/-- The proper POE complement graph of a group `G`, defined as the graph complement of
`properPrimeOrderGraph G`. -/
def properPoeComplGraph (G : Type*) [Group G] : SimpleGraph {x : G // x ≠ 1} :=
  (properPrimeOrderGraph G)ᶜ

/-- Definitional expansion of `properPoeComplGraph`. -/
theorem properPoeComplGraph_def (G : Type*) [Group G] :
    properPoeComplGraph G = (properPrimeOrderGraph G)ᶜ :=
  rfl

@[simp, grind =]
theorem properPoeComplGraph_adj {G : Type*} [Group G] {x y : {g : G // g ≠ 1}} :
    (properPoeComplGraph G).Adj x y ↔ x ≠ y ∧ ¬ (orderOf (x.1 * y.1)).Prime := by
  rw [properPoeComplGraph_def, compl_adj, properPrimeOrderGraph_adj]
  exact and_congr_right fun hne ↦ by simp [hne]

/-- Taking the complement of `properPoeComplGraph G` recovers `properPrimeOrderGraph G`. -/
theorem compl_properPoeComplGraph (G : Type*) [Group G] :
    (properPoeComplGraph G)ᶜ = properPrimeOrderGraph G :=
  compl_compl _

/-- Classical decidability of adjacency in `properPoeComplGraph`. -/
noncomputable instance instDecidableRelProperPoeComplGraphAdj (G : Type*) [Group G] :
    DecidableRel (properPoeComplGraph G).Adj :=
  Classical.decRel _

/-- A group isomorphism `e : G ≃* K` induces a graph isomorphism between
`properPrimeOrderGraph G` and `properPrimeOrderGraph K`. -/
def properPrimeOrderGraphIsoOfMulEquiv {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    properPrimeOrderGraph G ≃g properPrimeOrderGraph K where
  toFun x := ⟨e x.1, (map_ne_one_iff e e.injective).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (map_ne_one_iff e.symm e.symm.injective).mpr y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_rel_iff' {x y} := by
    simp only [properPrimeOrderGraph_adj, Equiv.coe_fn_mk, ne_eq, Subtype.ext_iff,
      EmbeddingLike.apply_eq_iff_eq, ← map_mul, e.orderOf_eq]

@[simp, grind =]
theorem properPrimeOrderGraphIsoOfMulEquiv_apply {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) (x : {g : G // g ≠ 1}) :
    properPrimeOrderGraphIsoOfMulEquiv e x = ⟨e x.1, (map_ne_one_iff e e.injective).mpr x.2⟩ :=
  rfl

@[simp, grind =]
theorem properPrimeOrderGraphIsoOfMulEquiv_symm_apply {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) (y : {k : K // k ≠ 1}) :
    (properPrimeOrderGraphIsoOfMulEquiv e).symm y =
      ⟨e.symm y.1, (map_ne_one_iff e.symm e.symm.injective).mpr y.2⟩ :=
  rfl

/-- A group isomorphism `e : G ≃* K` induces a graph isomorphism between
`properPoeComplGraph G` and `properPoeComplGraph K`. -/
def properPoeComplGraphIsoOfMulEquiv {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    properPoeComplGraph G ≃g properPoeComplGraph K where
  toFun x := ⟨e x.1, (map_ne_one_iff e e.injective).mpr x.2⟩
  invFun y := ⟨e.symm y.1, (map_ne_one_iff e.symm e.symm.injective).mpr y.2⟩
  left_inv x := by ext; simp
  right_inv y := by ext; simp
  map_rel_iff' {x y} := by
    simp only [properPoeComplGraph_adj, Equiv.coe_fn_mk, ne_eq, Subtype.ext_iff,
      EmbeddingLike.apply_eq_iff_eq, ← map_mul, e.orderOf_eq]

@[simp, grind =]
theorem properPoeComplGraphIsoOfMulEquiv_apply {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) (x : {g : G // g ≠ 1}) :
    properPoeComplGraphIsoOfMulEquiv e x = ⟨e x.1, (map_ne_one_iff e e.injective).mpr x.2⟩ :=
  rfl

@[simp, grind =]
theorem properPoeComplGraphIsoOfMulEquiv_symm_apply {G K : Type*} [Group G] [Group K]
    (e : G ≃* K) (y : {k : K // k ≠ 1}) :
    (properPoeComplGraphIsoOfMulEquiv e).symm y =
      ⟨e.symm y.1, (map_ne_one_iff e.symm e.symm.injective).mpr y.2⟩ :=
  rfl

/-- The vertex set `{x : G // x ≠ 1}` of `properPrimeOrderGraph G` and `properPoeComplGraph G` has
cardinality `Fintype.card G - 1`. -/
theorem card_nonidentity (G : Type*) [Group G] [Fintype G] :
    Fintype.card {x : G // x ≠ 1} = Fintype.card G - 1 := by
  classical
  simp

end ProperPrimeOrder

/-! ### 2. Group Realizations -/

section Realization

/-- A group `G` realizes a simple graph `Γ` if `properPoeComplGraph G` is graph-isomorphic to
`Γ`. -/
def IsPoeComplRealization (G : Type*) [Group G] {V : Type*} (Γ : SimpleGraph V) : Prop :=
  Nonempty (properPoeComplGraph G ≃g Γ)

/-- Definitional expansion of `IsPoeComplRealization`. -/
theorem isPoeComplRealization_def (G : Type*) [Group G] {V : Type*} (Γ : SimpleGraph V) :
    IsPoeComplRealization G Γ ↔ Nonempty (properPoeComplGraph G ≃g Γ) :=
  Iff.rfl

/-- Graph realization is invariant under group isomorphism. -/
theorem IsPoeComplRealization.of_mulEquiv {G K : Type*} [Group G] [Group K]
    {V : Type*} {Γ : SimpleGraph V} (h : IsPoeComplRealization G Γ) (e : G ≃* K) :
    IsPoeComplRealization K Γ :=
  let ⟨φ⟩ := h
  ⟨(properPoeComplGraphIsoOfMulEquiv e.symm).trans φ⟩

/-- A simple graph `Γ` is realizable as a proper POE complement graph if there exists a finite
group `G` realizing `Γ`. -/
def IsPoeComplRealizable {V : Type*} (Γ : SimpleGraph V) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G), IsPoeComplRealization G Γ

/-- Definitional expansion of `IsPoeComplRealizable`. -/
theorem isPoeComplRealizable_def {V : Type*} (Γ : SimpleGraph V) :
    IsPoeComplRealizable Γ ↔
      ∃ (G : Type) (_ : Group G) (_ : Fintype G), IsPoeComplRealization G Γ :=
  Iff.rfl

/-- Realizability is independent of the universe `u` of the realizing finite group. -/
theorem isPoeComplRealizable_iff_exists.{u, v} {V : Type v} (Γ : SimpleGraph V) :
    IsPoeComplRealizable Γ ↔
      ∃ (G : Type u) (_ : Group G) (_ : Fintype G), IsPoeComplRealization G Γ := by
  constructor
  · rintro ⟨G, _, _, hG⟩
    obtain ⟨G', hGrp, hFin, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{0, u} G
    exact ⟨G', hGrp, hFin, hG.of_mulEquiv e⟩
  · rintro ⟨G, _, _, hG⟩
    obtain ⟨G', hGrp, hFin, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{u, 0} G
    exact ⟨G', hGrp, hFin, hG.of_mulEquiv e⟩

end Realization

/-! ### 3. Involution Count and Order Helpers -/

section InvolutionCount

/-- The number of involutions (elements of order `2`) in a group `G`. -/
noncomputable def involutionCount (G : Type*) [Group G] : ℕ :=
  Nat.card {z : G // orderOf z = 2}

/-- Definitional expansion of `involutionCount`. -/
theorem involutionCount_def (G : Type*) [Group G] :
    involutionCount G = Nat.card {z : G // orderOf z = 2} :=
  rfl

/-- Isomorphic groups have the same number of involutions. -/
theorem involutionCount_congr {G K : Type*} [Group G] [Group K] (e : G ≃* K) :
    involutionCount G = involutionCount K := by
  refine Nat.card_congr
    { toFun := fun z ↦ ⟨e z.1, by rw [e.orderOf_eq, z.2]⟩
      invFun := fun w ↦ ⟨e.symm w.1, by rw [e.symm.orderOf_eq, w.2]⟩
      left_inv := fun z ↦ by ext; simp
      right_inv := fun w ↦ by ext; simp }

/-- In a finite group `G`, the number of elements satisfying `x ^ 2 = 1` equals
`involutionCount G + 1`. -/
theorem card_sq_eq_one_eq_succ_involutionCount (G : Type*) [Group G] [Finite G] :
    Nat.card {x : G // x ^ 2 = 1} = involutionCount G + 1 := by
  classical
  let _ : Fintype {x : G // x ^ 2 = 1} := Fintype.ofFinite _
  let _ : Fintype {z : G // orderOf z = 2} := Fintype.ofFinite _
  let e : {x : G // x ^ 2 = 1} ≃ {z : G // orderOf z = 2} ⊕ Unit :=
    { toFun := fun x ↦
        if hx : x.1 = 1 then Sum.inr ()
        else Sum.inl ⟨x.1, orderOf_eq_prime x.2 hx⟩
      invFun := Sum.elim
        (fun z ↦ ⟨z.1, orderOf_dvd_iff_pow_eq_one.mp (by rw [z.2])⟩)
        (fun _ ↦ ⟨1, one_pow 2⟩)
      left_inv := fun x ↦ by
        by_cases hx : x.1 = 1
        · simp [hx, Subtype.ext_iff]
        · simp [hx]
      right_inv := by
        rintro (z | ⟨⟩)
        · have hz1 : z.1 ≠ 1 := by
            intro h1
            have h := z.2
            rw [h1, orderOf_one] at h
            omega
          simp [hz1]
        · simp }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum,
    Fintype.card_unique (α := Unit), ← @Nat.card_eq_fintype_card _ _, involutionCount_def]

/-- For a finite group `G` with a decidable `orderOf z = 2` predicate,
`involutionCount G` equals the cardinality of `{z : G | orderOf z = 2}`. -/
theorem involutionCount_eq_card_filter (G : Type*) [Group G] [Fintype G]
    [DecidablePred fun z : G ↦ orderOf z = 2] :
    involutionCount G = #{z : G | orderOf z = 2} := by
  rw [involutionCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

end InvolutionCount

/-! ### 4. Adjacency and Degrees in Finite 2-Groups -/

section TwoGroupAdj

private lemma prime_orderOf_iff_eq_two_of_isPGroup_two {G : Type*} [Group G]
    (hG : IsPGroup 2 G) (w : G) :
    (orderOf w).Prime ↔ orderOf w = 2 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine ⟨fun hp ↦ ?_, fun h2 ↦ h2 ▸ Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow w
  have hdvd : orderOf w ∣ 2 := hp.dvd_of_dvd_pow (by rw [hk])
  exact ((Nat.dvd_prime Nat.prime_two).mp hdvd).resolve_left hp.ne_one

/-- In a `2`-group `G`, two distinct non-identity elements `x` and `y` are adjacent in
`properPoeComplGraph G` if and only if `orderOf (x * y) ≠ 2`. -/
theorem properPoeComplGraph_adj_iff_of_isPGroup_two {G : Type*} [Group G] (hG : IsPGroup 2 G)
    (x y : {g : G // g ≠ 1}) :
    (properPoeComplGraph G).Adj x y ↔ x ≠ y ∧ orderOf (x.1 * y.1) ≠ 2 := by
  rw [properPoeComplGraph_adj, prime_orderOf_iff_eq_two_of_isPGroup_two hG]

/-- In a `2`-group `G`, two distinct non-identity elements `x` and `y` are adjacent in
`properPrimeOrderGraph G` if and only if `orderOf (x * y) = 2`. -/
theorem properPrimeOrderGraph_adj_iff_of_isPGroup_two {G : Type*} [Group G] (hG : IsPGroup 2 G)
    (x y : {g : G // g ≠ 1}) :
    (properPrimeOrderGraph G).Adj x y ↔ x ≠ y ∧ orderOf (x.1 * y.1) = 2 := by
  rw [properPrimeOrderGraph_adj, prime_orderOf_iff_eq_two_of_isPGroup_two hG]

end TwoGroupAdj

section GeneralDegree

/-- In any finite group `G`, the degree of a non-identity element `x` in
`properPrimeOrderGraph G` plus the indicators of whether `orderOf x` and `orderOf (x ^ 2)` are
prime equals the total number of prime-order elements of `G`. -/
theorem degree_properPrimeOrderGraph_add_indicators {G : Type*} [Group G] [Fintype G]
    (x : {g : G // g ≠ 1}) :
    (properPrimeOrderGraph G).degree x +
      (if (orderOf x.1).Prime then 1 else 0) +
      (if (orderOf (x.1 ^ 2)).Prime then 1 else 0) =
      Nat.card {w : G // (orderOf w).Prime} := by
  classical
  let S : Finset G := Finset.univ.filter fun w : G ↦ (orderOf w).Prime
  let S₁ : Finset G := S.erase (x.1 ^ 2)
  let T : Finset G := S₁.erase x.1
  have hne_sq : x.1 ≠ x.1 ^ 2 := by
    intro h
    apply x.2
    have hmul : x.1 * 1 = x.1 * x.1 := by simpa [sq] using h
    exact (mul_left_cancel hmul).symm
  have hS_card : Nat.card {w : G // (orderOf w).Prime} = S.card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e : ((properPrimeOrderGraph G).neighborSet x) ≃ T :=
    { toFun := fun y ↦ ⟨x.1 * y.1.1, by
        have hy := y.2
        rw [mem_neighborSet, properPrimeOrderGraph_adj] at hy
        have h1 : x.1 * y.1.1 ≠ x.1 := by
          intro h
          apply y.1.2
          exact mul_left_cancel (h.trans (mul_one x.1).symm)
        have h2 : x.1 * y.1.1 ≠ x.1 ^ 2 := by
          intro h
          apply hy.1.symm
          ext
          rw [sq] at h
          exact mul_left_cancel h
        have h3 : x.1 * y.1.1 ∈ S := by
          simpa [S] using hy.2
        exact Finset.mem_erase.mpr ⟨h1, Finset.mem_erase.mpr ⟨h2, h3⟩⟩⟩
      invFun := fun w ↦ ⟨⟨x.1⁻¹ * w.1, by
        intro h1
        have hw := (Finset.mem_erase.mp w.2).1
        apply hw
        calc w.1 = x.1 * (x.1⁻¹ * w.1) := by simp
          _ = x.1 * 1 := by rw [h1]
          _ = x.1 := mul_one x.1⟩, by
        have hwS1 := (Finset.mem_erase.mp w.2).2
        have hw2 : w.1 ≠ x.1 ^ 2 := (Finset.mem_erase.mp hwS1).1
        have hwS : w.1 ∈ S := (Finset.mem_erase.mp hwS1).2
        rw [mem_neighborSet, properPrimeOrderGraph_adj]
        refine ⟨?_, ?_⟩
        · intro hxy
          apply hw2
          have hval : x.1⁻¹ * w.1 = x.1 := congrArg Subtype.val hxy.symm
          calc w.1 = x.1 * (x.1⁻¹ * w.1) := by simp
            _ = x.1 * x.1 := by rw [hval]
            _ = x.1 ^ 2 := (sq x.1).symm
        · simpa [S] using (Finset.mem_filter.mp hwS).2⟩
      left_inv := fun y ↦ by ext; simp
      right_inv := fun w ↦ by ext; simp }
  have hdeg_T : (properPrimeOrderGraph G).degree x = T.card := by
    rw [← card_neighborSet_eq_degree, Fintype.card_congr e, Fintype.card_coe]
  have hS₁ : S₁.card + (if (orderOf (x.1 ^ 2)).Prime then 1 else 0) = S.card := by
    by_cases hp : (orderOf (x.1 ^ 2)).Prime
    · have hmem : x.1 ^ 2 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩
      simp only [hp, ite_true]
      exact Finset.card_erase_add_one hmem
    · have hnot : x.1 ^ 2 ∉ S := fun h ↦ hp (Finset.mem_filter.mp h).2
      simp only [hp, ite_false, add_zero]
      exact congrArg Finset.card (Finset.erase_eq_of_notMem hnot)
  have hT : T.card + (if (orderOf x.1).Prime then 1 else 0) = S₁.card := by
    by_cases hp : (orderOf x.1).Prime
    · have hmem : x.1 ∈ S₁ :=
        Finset.mem_erase.mpr ⟨hne_sq, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩⟩
      simp only [hp, ite_true]
      exact Finset.card_erase_add_one hmem
    · have hnot : x.1 ∉ S₁ := fun h ↦ hp (Finset.mem_filter.mp (Finset.mem_erase.mp h).2).2
      simp only [hp, ite_false, add_zero]
      exact congrArg Finset.card (Finset.erase_eq_of_notMem hnot)
  omega

/-- Additive form of the general degree formula in `properPoeComplGraph G` for any finite
group `G`. -/
theorem degree_properPoeComplGraph_add_card_primeOrder {G : Type*} [Group G] [Fintype G]
    (x : {g : G // g ≠ 1}) :
    (properPoeComplGraph G).degree x + Nat.card {w : G // (orderOf w).Prime} =
      Fintype.card G - 2 +
        (if (orderOf x.1).Prime then 1 else 0) +
        (if (orderOf (x.1 ^ 2)).Prime then 1 else 0) := by
  have hcompl :
      (properPoeComplGraph G).degree x =
        Fintype.card {g : G // g ≠ 1} - 1 - (properPrimeOrderGraph G).degree x := by
    let _ : DecidableRel (properPrimeOrderGraph G)ᶜ.Adj := Classical.decRel _
    convert (properPrimeOrderGraph G).degree_compl (v := x)
    rfl
  have hcard2 : 2 ≤ Fintype.card G :=
    Fintype.one_lt_card_iff.mpr ⟨x.1, 1, x.2⟩
  have hlt : (properPrimeOrderGraph G).degree x < Fintype.card {g : G // g ≠ 1} :=
    degree_lt_card_verts _
  have hcard_sub : Fintype.card {g : G // g ≠ 1} = Fintype.card G - 1 := card_nonidentity G
  have hind := degree_properPrimeOrderGraph_add_indicators x
  omega

/-- General degree formula in `properPoeComplGraph G` for any finite group `G`. -/
theorem degree_properPoeComplGraph {G : Type*} [Group G] [Fintype G]
    (x : {g : G // g ≠ 1}) :
    (properPoeComplGraph G).degree x =
      Fintype.card G - 2 +
        (if (orderOf x.1).Prime then 1 else 0) +
        (if (orderOf (x.1 ^ 2)).Prime then 1 else 0) -
      Nat.card {w : G // (orderOf w).Prime} :=
  Nat.eq_sub_of_add_eq (degree_properPoeComplGraph_add_card_primeOrder x)

/-- If a finite group `G` has even cardinality and a regular proper POE complement graph, then
`G` is necessarily a `2`-group. -/
theorem isPGroup_two_of_even_card_of_isRegularOfDegree_properPoeComplGraph
    {G : Type*} [Group G] [Fintype G] (heven : Even (Fintype.card G)) {k : ℕ}
    (hreg : (properPoeComplGraph G).IsRegularOfDegree k) :
    IsPGroup 2 G := by
  obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card 2 (even_iff_two_dvd.mp heven)
  have hz1 : z ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hz
    omega
  have hzdeg := degree_properPoeComplGraph_add_card_primeOrder (⟨z, hz1⟩ : {g : G // g ≠ 1})
  have hzp : (orderOf z).Prime := hz ▸ Nat.prime_two
  have hz2p : ¬ (orderOf (z ^ 2)).Prime := by
    have hzsq : z ^ 2 = 1 := hz ▸ pow_orderOf_eq_one z
    rw [hzsq, orderOf_one]
    exact Nat.not_prime_one
  simp only [hzp, ite_true, hz2p, ite_false, hreg ⟨z, hz1⟩] at hzdeg
  rw [isPGroup_iff_primeFactors_card_subset (by decide : (2 : ℕ) ≠ 0), Nat.card_eq_fintype_card]
  intro p hp
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp
  have hp_dvd : p ∣ Fintype.card G := Nat.dvd_of_mem_primeFactors hp
  by_contra hp_not_mem
  have hp_ne_two : p ≠ 2 := by
    intro h2
    subst h2
    exact hp_not_mem (Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_rfl, by decide⟩)
  have : Fact p.Prime := ⟨hp_prime⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p hp_dvd
  have hx1 : x ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hx
    exact hp_prime.ne_one hx.symm
  have hxdeg := degree_properPoeComplGraph_add_card_primeOrder (⟨x, hx1⟩ : {g : G // g ≠ 1})
  have hxp : (orderOf x).Prime := hx ▸ hp_prime
  have hx2 : orderOf (x ^ 2) = p := by
    rw [orderOf_pow, hx]
    have hcop : Nat.Coprime p 2 := (hp_prime.coprime_iff_not_dvd).mpr fun hd ↦
      hp_ne_two ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_left hp_prime.ne_one)
    rw [hcop.gcd_eq_one, Nat.div_one]
  have hx2p : (orderOf (x ^ 2)).Prime := hx2 ▸ hp_prime
  simp only [hxp, hx2p, ite_true, hreg ⟨x, hx1⟩] at hxdeg
  omega

/-- Every group in which `g ^ 4 = 1` for all elements is a `2`-group. -/
theorem isPGroup_two_of_forall_pow_four_eq_one {G : Type*} [Group G] (h : ∀ g : G, g ^ 4 = 1) :
    IsPGroup 2 G :=
  fun g ↦ ⟨2, by simpa using h g⟩

/-- Every group of exponent `4` is a `2`-group. -/
theorem isPGroup_two_of_exponent_eq_four {G : Type*} [Group G] (h : Monoid.exponent G = 4) :
    IsPGroup 2 G :=
  isPGroup_two_of_forall_pow_four_eq_one fun g ↦ h ▸ Monoid.pow_exponent_eq_one g

end GeneralDegree

section TwoGroupDegree

private lemma nat_card_primeOrder_eq_involutionCount_of_isPGroup_two {G : Type*} [Group G]
    (hG : IsPGroup 2 G) :
    Nat.card {w : G // (orderOf w).Prime} = involutionCount G := by
  rw [involutionCount_def]
  refine Nat.card_congr
    { toFun := fun w ↦ ⟨w.1, (prime_orderOf_iff_eq_two_of_isPGroup_two hG w.1).mp w.2⟩
      invFun := fun w ↦ ⟨w.1, (prime_orderOf_iff_eq_two_of_isPGroup_two hG w.1).mpr w.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Every non-identity element of a `2`-group has order `2`, `4`, or at least `8`. -/
theorem orderOf_nonidentity_dichotomy_of_isPGroup_two {G : Type*} [Group G]
    (hG : IsPGroup 2 G) (x : {g : G // g ≠ 1}) :
    (orderOf x.1 = 2 ∨ orderOf x.1 = 4) ∨ 8 ≤ orderOf x.1 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨k, hk⟩ := hG.exists_orderOf_eq_pow x.1
  rcases k with _ | _ | _ | k
  · exfalso
    rw [pow_zero, orderOf_eq_one_iff] at hk
    exact x.2 hk
  · exact Or.inl (Or.inl (by omega))
  · exact Or.inl (Or.inr (by omega))
  · refine Or.inr ?_
    rw [hk]
    exact (show 8 = 2 ^ 3 by decide) ▸ Nat.pow_le_pow_right (by decide) (by omega)

/-- Degree formula in `properPoeComplGraph G` for a non-identity element of order `2` or `4` in a
finite `2`-group `G`. -/
theorem degree_properPoeComplGraph_of_orderOf_eq_two_or_four {G : Type*} [Group G] [Fintype G]
    (hG : IsPGroup 2 G) (x : {g : G // g ≠ 1}) (hx : orderOf x.1 = 2 ∨ orderOf x.1 = 4) :
    (properPoeComplGraph G).degree x = Fintype.card G - 1 - involutionCount G := by
  have hgen := degree_properPoeComplGraph_add_card_primeOrder x
  rw [nat_card_primeOrder_eq_involutionCount_of_isPGroup_two hG] at hgen
  have hcard2 : 2 ≤ Fintype.card G :=
    Fintype.one_lt_card_iff.mpr ⟨x.1, 1, x.2⟩
  rcases hx with h2 | h4
  · have hp : (orderOf x.1).Prime := h2 ▸ Nat.prime_two
    have h2p : ¬ (orderOf (x.1 ^ 2)).Prime := by
      have hsq : x.1 ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one x.1
      rw [hsq, orderOf_one]
      exact Nat.not_prime_one
    simp only [hp, ite_true, h2p, ite_false] at hgen
    omega
  · have hnp : ¬ (orderOf x.1).Prime := by
      rw [h4]
      decide
    have h2p : (orderOf (x.1 ^ 2)).Prime := by
      have hord : orderOf (x.1 ^ 2) = 2 := by
        rw [orderOf_pow, h4]
        decide
      rw [hord]
      exact Nat.prime_two
    simp only [hnp, ite_false, h2p, ite_true] at hgen
    omega

/-- Degree formula in `properPoeComplGraph G` for a non-identity element of order at least `8` in
a finite `2`-group `G`. -/
theorem degree_properPoeComplGraph_of_eight_le_orderOf {G : Type*} [Group G] [Fintype G]
    (hG : IsPGroup 2 G) (x : {g : G // g ≠ 1}) (hx : 8 ≤ orderOf x.1) :
    (properPoeComplGraph G).degree x = Fintype.card G - 2 - involutionCount G := by
  have hgen := degree_properPoeComplGraph_add_card_primeOrder x
  rw [nat_card_primeOrder_eq_involutionCount_of_isPGroup_two hG] at hgen
  have hnp : ¬ (orderOf x.1).Prime := by
    rw [prime_orderOf_iff_eq_two_of_isPGroup_two hG]
    omega
  have h2p : ¬ (orderOf (x.1 ^ 2)).Prime := by
    rw [prime_orderOf_iff_eq_two_of_isPGroup_two hG]
    have hdvd : orderOf x.1 ∣ 2 * orderOf (x.1 ^ 2) :=
      orderOf_dvd_of_pow_eq_one (by rw [pow_mul, pow_orderOf_eq_one])
    have hpos : 0 < orderOf (x.1 ^ 2) := (hG.isOfFinOrder (by decide) (x.1 ^ 2)).orderOf_pos
    have hle : orderOf x.1 ≤ 2 * orderOf (x.1 ^ 2) := Nat.le_of_dvd (by positivity) hdvd
    omega
  simp only [hnp, h2p, ite_false] at hgen
  omega

/-- Unified degree formula in `properPoeComplGraph G` for any non-identity element `x` of a
finite `2`-group `G`. -/
theorem degree_properPoeComplGraph_of_isPGroup_two {G : Type*} [Group G] [Fintype G]
    (hG : IsPGroup 2 G) (x : {g : G // g ≠ 1}) :
    (properPoeComplGraph G).degree x =
      if orderOf x.1 ≤ 4 then Fintype.card G - 1 - involutionCount G
      else Fintype.card G - 2 - involutionCount G := by
  rcases orderOf_nonidentity_dichotomy_of_isPGroup_two hG x with h24 | h8
  · have hle : orderOf x.1 ≤ 4 := by rcases h24 with h | h <;> omega
    simp only [hle, ite_true]
    exact degree_properPoeComplGraph_of_orderOf_eq_two_or_four hG x h24
  · have hnot : ¬ orderOf x.1 ≤ 4 := by omega
    simp only [hnot, ite_false]
    exact degree_properPoeComplGraph_of_eight_le_orderOf hG x h8

end TwoGroupDegree

/-! ### 5. Regularity Criterion and Concrete Witnesses -/

section RegularityCriterion

/-- For a finite `2`-group `G`, `properPoeComplGraph G` is regular if and only if
`Monoid.exponent G ≤ 4`. -/
theorem exists_isRegularOfDegree_properPoeComplGraph_iff_exponent_le_four
    {G : Type*} [Group G] [Fintype G] (hG : IsPGroup 2 G) :
    (∃ k : ℕ, (properPoeComplGraph G).IsRegularOfDegree k) ↔ Monoid.exponent G ≤ 4 := by
  constructor
  · rintro ⟨k, hreg⟩
    by_contra hgt
    have hnot : ¬ ∀ g : G, g ^ 4 = 1 := fun h4 ↦
      hgt (Monoid.exponent_min' 4 (by decide) h4)
    push Not at hnot
    obtain ⟨x, hxpow⟩ := hnot
    have hx1 : x ≠ 1 := by
      intro h1
      apply hxpow
      simp [h1]
    have hx8 : 8 ≤ orderOf x := by
      rcases orderOf_nonidentity_dichotomy_of_isPGroup_two hG ⟨x, hx1⟩ with h24 | h8
      · exfalso
        apply hxpow
        rcases h24 with h2 | h4
        · have : x ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one x
          calc x ^ 4 = (x ^ 2) ^ 2 := by rw [← pow_mul]
            _ = 1 := by rw [this, one_pow]
        · exact h4 ▸ pow_orderOf_eq_one x
      · exact h8
    have : Nontrivial G := ⟨⟨x, 1, hx1⟩⟩
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    obtain ⟨n, hn0, hncard⟩ := hG.nontrivial_iff_card.mp inferInstance
    have hdvd2 : 2 ∣ Fintype.card G := by
      rw [← Nat.card_eq_fintype_card, hncard]
      exact dvd_pow_self 2 hn0.ne'
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card 2 hdvd2
    have hz1 : z ≠ 1 := by
      intro h1
      rw [h1, orderOf_one] at hz
      omega
    have hdeg_x := degree_properPoeComplGraph_of_eight_le_orderOf hG ⟨x, hx1⟩ hx8
    have hdeg_z := degree_properPoeComplGraph_of_orderOf_eq_two_or_four hG ⟨z, hz1⟩ (Or.inl hz)
    have heq_deg :
        Fintype.card G - 2 - involutionCount G =
          Fintype.card G - 1 - involutionCount G := by
      rw [← hdeg_x, ← hdeg_z, hreg ⟨x, hx1⟩, hreg ⟨z, hz1⟩]
    have hbound : involutionCount G + 2 ≤ Fintype.card G := by
      classical
      rw [involutionCount_eq_card_filter]
      let I : Finset G := Finset.univ.filter fun w : G ↦ orderOf w = 2
      have h1_not : (1 : G) ∉ I := by
        simp [I, orderOf_one]
      have hx_not : x ∉ I := by
        intro hmem
        have hx2 := (Finset.mem_filter.mp hmem).2
        omega
      have hdisj : Disjoint I ({1, x} : Finset G) := by
        rw [Finset.disjoint_right]
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      have hcard_union : (I ∪ {1, x}).card ≤ Fintype.card G := Finset.card_le_univ _
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair hx1.symm] at hcard_union
      exact hcard_union
    omega
  · intro hexp
    refine ⟨Fintype.card G - 1 - involutionCount G, fun x ↦ ?_⟩
    have hord_le : orderOf x.1 ≤ 4 :=
      (Monoid.orderOf_le_exponent Monoid.ExponentExists.of_finite x.1).trans hexp
    simp only [degree_properPoeComplGraph_of_isPGroup_two hG x, hord_le, ite_true]

/-- The cyclic group of order `8` (`Multiplicative (ZMod 8)`) has exponent `8 > 4`, so its
proper POE complement graph is not regular. -/
theorem not_exists_isRegularOfDegree_properPoeComplGraph_zmod_eight :
    ¬ ∃ k : ℕ, (properPoeComplGraph (Multiplicative (ZMod 8))).IsRegularOfDegree k := by
  have hcard : Fintype.card (Multiplicative (ZMod 8)) = 2 ^ 3 := by simp
  have h2 : IsPGroup 2 (Multiplicative (ZMod 8)) :=
    IsPGroup.of_card (Nat.card_eq_fintype_card.trans hcard)
  rw [exists_isRegularOfDegree_properPoeComplGraph_iff_exponent_le_four h2]
  intro hle
  have hord : orderOf (Multiplicative.ofAdd (1 : ZMod 8)) = 8 := by
    rw [orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]
  have hle_ord : orderOf (Multiplicative.ofAdd (1 : ZMod 8)) ≤
      Monoid.exponent (Multiplicative (ZMod 8)) :=
    Monoid.orderOf_le_exponent Monoid.ExponentExists.of_finite _
  omega

/-- The quaternion group `QuaternionGroup 2` (of order `8`) has a `6`-regular proper POE
complement graph. -/
theorem isRegularOfDegree_properPoeComplGraph_quaternionGroup_two :
    (properPoeComplGraph (QuaternionGroup 2)).IsRegularOfDegree 6 := by
  have hcard : Fintype.card (QuaternionGroup 2) = 2 ^ 3 := by
    rw [QuaternionGroup.card]
    decide
  have h2 : IsPGroup 2 (QuaternionGroup 2) :=
    IsPGroup.of_card (Nat.card_eq_fintype_card.trans hcard)
  have hexp : Monoid.exponent (QuaternionGroup 2) = 4 := by
    rw [QuaternionGroup.exponent]
    decide
  have hinv : involutionCount (QuaternionGroup 2) = 1 := by
    rw [involutionCount_def]
    have hcard_eq :
        Nat.card {z : QuaternionGroup 2 // orderOf z = 2} = Nat.card Unit :=
      Nat.card_congr
        { toFun := fun _ ↦ ()
          invFun := fun _ ↦
            ⟨QuaternionGroup.a 2, (QuaternionGroup.orderOf_eq_two_iff (by decide)).mpr rfl⟩
          left_inv := fun z ↦
            Subtype.ext ((QuaternionGroup.orderOf_eq_two_iff (by decide)).mp z.2).symm
          right_inv := fun _ ↦ rfl }
    rw [hcard_eq, Nat.card_unique]
  intro x
  have hord_le : orderOf x.1 ≤ 4 :=
    hexp ▸ Monoid.orderOf_le_exponent Monoid.ExponentExists.of_finite x.1
  simp only [degree_properPoeComplGraph_of_isPGroup_two h2 x, hord_le, ite_true,
    QuaternionGroup.card, hinv]

end RegularityCriterion

end Papers.arxiv_2609_25957
