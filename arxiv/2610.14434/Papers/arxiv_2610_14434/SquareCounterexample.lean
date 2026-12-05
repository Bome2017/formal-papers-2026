module

/- Source paper attribution (adapted work):
   Authors: Xiaoquan Xu, Wei Ji.
   Title: "Products of co-sober spaces need not be co-sober", arXiv:2610.14434v1,
   https://arxiv.org/abs/2610.14434v1.
   Copyright (c) 2026 Xiaoquan Xu, Wei Ji; retained under CC BY 4.0.
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/ and
   https://creativecommons.org/licenses/by/4.0/legalcode (provided without warranties per
   Section 5 of CC BY 4.0).
   Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. -/

public import Papers.arxiv_2610_14434.CofiniteModification
public import Papers.arxiv_2610_14434.KovarVanDouwen

/-!
# Binary, Square, and Power Counterexamples to Product Co-Sobriety and Non-Reflectivity

This module completes the negative resolution of product stability for Escardó–Lawson–Simpson
co-sober spaces in `arXiv:2610.14434v1`. Starting from the Kovář–van Douwen space
`KovarVanDouwenSpace` and two distinct singleton co-finite modifications `KovarFactorLeft` and
`KovarFactorRight`, we obtain two countable compact Fréchet–Urysohn $T_1$ anti-Hausdorff co-sober
spaces whose binary product fails to be co-sober. We then introduce the three-summand co-finite
core construction `CofiniteCoreSum P Q R` ($P \sqcup Q \sqcup R$) and prove that adjoining a
countable co-finite core `ℕ` merges the two factors into a single countable compact
Fréchet–Urysohn $T_1$ anti-Hausdorff co-sober space `KovarCoreSpace` whose square (and every power
over an index type with at least two elements) fails to be co-sober. Finally, we deduce directly
from the failure of closure under squares that `KovarCoreSpace × KovarCoreSpace` admits no
$\mathbf{CoSob}$-reflection, yielding a product-based proof that $\mathbf{CoSob}$ (`CoSobTopCat`)
is not reflective in $\mathbf{Top}_0$ (`T0TopCat`).

## Main declarations

- `TopologicalSpace.kovarPointLeft`, `TopologicalSpace.kovarPointRight`,
  `TopologicalSpace.KovarFactorLeft`, `TopologicalSpace.KovarFactorRight`,
  `TopologicalSpace.not_coSoberSpace_kovarFactor_prod`,
  `TopologicalSpace.exists_binary_prod_not_coSoberSpace`: two distinct points of
  `KovarVanDouwenSpace`, their singleton co-finite modifications, and the binary product
  counterexample.
- `TopologicalSpace.CofiniteCoreSum`, `TopologicalSpace.instTopologicalSpaceCofiniteCoreSum`,
  `TopologicalSpace.CofiniteCoreSum.isOpen_iff_exists`,
  `TopologicalSpace.CofiniteCoreSum.isClosedEmbedding_inl`,
  `TopologicalSpace.CofiniteCoreSum.isClosedEmbedding_inr`,
  `TopologicalSpace.CofiniteCoreSum.isCompact_iff`,
  `TopologicalSpace.instCompactSpaceCofiniteCoreSum`,
  `TopologicalSpace.instFrechetUrysohnSpaceCofiniteCoreSum`,
  `TopologicalSpace.instCoSoberSpaceCofiniteCoreSum`,
  `TopologicalSpace.CofiniteCoreSum.tendsto_core_of_injective`,
  `TopologicalSpace.CofiniteCoreSum.not_usSpace`: the co-finite core sum $P \sqcup Q \sqcup R$,
  its open-set and compact-set characterizations, closed embeddings of $P$ and $Q$, preservation of
  $T_1$, anti-Hausdorffness, compactness, the Fréchet–Urysohn property, and co-sobriety, and
  failure of the $\mathrm{US}$ property when $R$ is infinite.
- `TopologicalSpace.KovarCoreSpace`, `TopologicalSpace.kovarSquareWitness`,
  `TopologicalSpace.isKIrreducible_kovarSquareWitness`,
  `TopologicalSpace.not_coSoberSpace_kovarCoreSpace_sq`,
  `TopologicalSpace.exists_square_not_coSoberSpace`,
  `TopologicalSpace.not_coSoberSpace_pi_of_not_coSoberSpace_prod`,
  `TopologicalSpace.not_coSoberSpace_pi_kovarCoreSpace`: the single space $Z$ whose square and
  higher powers are not co-sober, together with its explicit non-singleton $k$-irreducible diagonal
  witness $\Gamma \subseteq Z \times Z$.
- `TopologicalSpace.IsCoSoberReflection`,
  `TopologicalSpace.coSoberSpace_prod_self_of_isCoSoberReflection`,
  `TopologicalSpace.not_exists_isCoSoberReflection_kovarCoreSpace_sq`,
  `TopologicalSpace.isCoSoberReflection_of_reflective_coSobTopCat`,
  `TopologicalSpace.not_reflective_coSobTopCat`,
  `TopologicalSpace.isEmpty_reflective_coSobTopCat`,
  `TopologicalSpace.not_nonempty_reflective_coSobTopCat`: the universal property of a
  $\mathbf{CoSob}$-reflection, the coordinate-projection homeomorphism argument for squares, and
  non-reflectivity of `CoSobTopCat.{u}` in `T0TopCat.{u}`.

## Source correspondence

Cites `Products_of_co-sober_spaces_need_not_be_co-sober.tex`
(`arXiv:2610.14434v1`):

- `\label{thm:binary}`: `kovarPointLeft`, `kovarPointRight`,
  `kovarPointLeft_ne_kovarPointRight`, `KovarFactorLeft`, `KovarFactorRight`,
  `instFrechetUrysohnSpaceKovarFactorLeft`, `instFrechetUrysohnSpaceKovarFactorRight`,
  `coSoberSpace_kovarFactorLeft`, `instCoSoberSpaceKovarFactorLeft`,
  `coSoberSpace_kovarFactorRight`, `instCoSoberSpaceKovarFactorRight`,
  `not_coSoberSpace_kovarFactor_prod`, `exists_binary_prod_not_coSoberSpace`.
- `\label{lem:core}` (Equation (6.1)): `CofiniteCoreSum`, `CofiniteCoreSum.inl_injective`,
  `CofiniteCoreSum.inr_injective`, `CofiniteCoreSum.core_injective`,
  `CofiniteCoreSum.disjoint_range_inl_range_inr`, `CofiniteCoreSum.disjoint_range_inl_range_core`,
  `CofiniteCoreSum.disjoint_range_inr_range_core`, `CofiniteCoreSum.equivSum`,
  `instTopologicalSpaceCofiniteCoreSum`, `CofiniteCoreSum.isOpen_def`,
  `CofiniteCoreSum.isOpen_iff`, `CofiniteCoreSum.isOpen_iff_exists`,
  `instT1SpaceCofiniteCoreSum`, `instAntiHausdorffSpaceCofiniteCoreSum`,
  `CofiniteCoreSum.isClosed_range_inl`, `CofiniteCoreSum.isClosed_range_inr`,
  `CofiniteCoreSum.isClosedEmbedding_inl`, `CofiniteCoreSum.isClosedEmbedding_inr`,
  `CofiniteCoreSum.isCompact_iff`, `instCompactSpaceCofiniteCoreSum`,
  `instFrechetUrysohnSpaceCofiniteCoreSum`,
  `CofiniteCoreSum.compactSpace_and_frechetUrysohnSpace`, `CofiniteCoreSum.coSoberSpace`,
  `instCoSoberSpaceCofiniteCoreSum`.
- `\label{thm:square}`: `KovarCoreSpace`, `kovarSquareWitness`,
  `isKIrreducible_kovarSquareWitness`, `kovarSquareWitness_ne_nhdsKer_singleton`,
  `not_coSoberSpace_kovarCoreSpace_sq`, `exists_square_not_coSoberSpace`.
- `\label{rem:powers}`: `CofiniteCoreSum.tendsto_core_of_injective`,
  `CofiniteCoreSum.not_usSpace`, `not_usSpace_kovarCoreSpace`,
  `not_coSoberSpace_pi_of_not_coSoberSpace_prod`, `not_coSoberSpace_pi_kovarCoreSpace`.
- `\label{cor:nonreflective}`: `IsCoSoberReflection`, `isCoSoberReflection_def`,
  `isCoSoberReflection_iff`, `isCoSoberReflection_id`,
  `coSoberSpace_prod_self_of_isCoSoberReflection`,
  `not_exists_isCoSoberReflection_kovarCoreSpace_sq`,
  `not_coSoberSpace_ulift_kovarCoreSpace_sq`,
  `not_exists_isCoSoberReflection_ulift_kovarCoreSpace_sq`,
  `isCoSoberReflection_of_reflective_coSobTopCat`, `not_reflective_coSobTopCat`,
  `isEmpty_reflective_coSobTopCat`, `not_nonempty_reflective_coSobTopCat`.
-/

@[expose] public section

open CategoryTheory Filter Function Set Topology TopologicalSpace

universe u v w

namespace Papers.«arxiv_2610_14434»

namespace TopologicalSpace

/-! ### 1. Binary Product Counterexample -/

/-- First distinguished point of `KovarVanDouwenSpace`, corresponding to coordinate `0 : ℕ`. -/
def kovarPointLeft : KovarVanDouwenSpace := KovarVanDouwenSpace.toEquiv 0

/-- Explicit formula for `TopologicalSpace.kovarPointLeft`. -/
theorem kovarPointLeft_def : kovarPointLeft = KovarVanDouwenSpace.toEquiv 0 := rfl

/-- Second distinguished point of `KovarVanDouwenSpace`, corresponding to coordinate `1 : ℕ`. -/
def kovarPointRight : KovarVanDouwenSpace := KovarVanDouwenSpace.toEquiv 1

/-- Explicit formula for `TopologicalSpace.kovarPointRight`. -/
theorem kovarPointRight_def : kovarPointRight = KovarVanDouwenSpace.toEquiv 1 := rfl

/-- The two distinguished points `kovarPointLeft` and `kovarPointRight` in `KovarVanDouwenSpace`
are distinct. -/
theorem kovarPointLeft_ne_kovarPointRight : kovarPointLeft ≠ kovarPointRight :=
  fun h ↦ Nat.zero_ne_one (KovarVanDouwenSpace.toEquiv.injective h)

/-- Left co-finite modification factor $(M, \tau_{\{a\}})$ attached to `{kovarPointLeft}` in
`KovarVanDouwenSpace`. -/
abbrev KovarFactorLeft : Type := CofiniteMod ({kovarPointLeft} : Set KovarVanDouwenSpace)

/-- Right co-finite modification factor $(M, \tau_{\{b\}})$ attached to `{kovarPointRight}` in
`KovarVanDouwenSpace`. -/
abbrev KovarFactorRight : Type := CofiniteMod ({kovarPointRight} : Set KovarVanDouwenSpace)

/-- `KovarFactorLeft` is Fréchet–Urysohn because `KovarVanDouwenSpace` is Fréchet–Urysohn and
`{kovarPointLeft}` is closed. -/
instance instFrechetUrysohnSpaceKovarFactorLeft : FrechetUrysohnSpace KovarFactorLeft :=
  CofiniteMod.frechetUrysohnSpace isClosed_singleton

/-- `KovarFactorRight` is Fréchet–Urysohn because `KovarVanDouwenSpace` is Fréchet–Urysohn and
`{kovarPointRight}` is closed. -/
instance instFrechetUrysohnSpaceKovarFactorRight : FrechetUrysohnSpace KovarFactorRight :=
  CofiniteMod.frechetUrysohnSpace isClosed_singleton

private lemma kovarFactors_coSoberSpace_and_not_prod :
    CoSoberSpace KovarFactorLeft ∧ CoSoberSpace KovarFactorRight ∧
      ¬ CoSoberSpace (KovarFactorLeft × KovarFactorRight) := by
  have huniv : (univ : Set KovarVanDouwenSpace) ∈ kIrreducibles KovarVanDouwenSpace := by
    rw [kIrreducibles_kovarVanDouwenSpace]
    exact Or.inr rfl
  have hns : ¬ (univ : Set KovarVanDouwenSpace).Subsingleton :=
    not_subsingleton_iff.mpr ⟨kovarPointLeft, trivial, kovarPointRight, trivial,
      kovarPointLeft_ne_kovarPointRight⟩
  have hcrit := coSoberSpace_and_not_coSoberSpace_prod_cofiniteMod
    ⟨univ, huniv, hns⟩
    (disjoint_singleton.mpr kovarPointLeft_ne_kovarPointRight)
    (singleton_nonempty kovarPointLeft)
    (singleton_nonempty kovarPointRight)
    isClosed_singleton
    isClosed_singleton
    (fun K hK hKns ↦ by
      rw [kIrreducibles_kovarVanDouwenSpace] at hK
      rcases hK with ⟨x, -, rfl⟩ | hKuniv
      · exact False.elim (hKns subsingleton_singleton)
      · rw [mem_singleton_iff.mp hKuniv]
        exact ⟨⟨kovarPointLeft, trivial, rfl⟩, ⟨kovarPointRight, trivial, rfl⟩⟩)
  exact ⟨hcrit.2.2.1, hcrit.2.2.2.2.2.1, hcrit.2.2.2.2.2.2⟩

/-- `KovarFactorLeft` is a co-sober space. -/
theorem coSoberSpace_kovarFactorLeft : CoSoberSpace KovarFactorLeft :=
  kovarFactors_coSoberSpace_and_not_prod.1

/-- Canonical `CoSoberSpace` instance on `KovarFactorLeft`. -/
instance instCoSoberSpaceKovarFactorLeft : CoSoberSpace KovarFactorLeft :=
  coSoberSpace_kovarFactorLeft

/-- `KovarFactorRight` is a co-sober space. -/
theorem coSoberSpace_kovarFactorRight : CoSoberSpace KovarFactorRight :=
  kovarFactors_coSoberSpace_and_not_prod.2.1

/-- Canonical `CoSoberSpace` instance on `KovarFactorRight`. -/
instance instCoSoberSpaceKovarFactorRight : CoSoberSpace KovarFactorRight :=
  coSoberSpace_kovarFactorRight

/-- The binary product `KovarFactorLeft × KovarFactorRight` of the two co-sober modifications is
not co-sober. -/
theorem not_coSoberSpace_kovarFactor_prod :
    ¬ CoSoberSpace (KovarFactorLeft × KovarFactorRight) :=
  kovarFactors_coSoberSpace_and_not_prod.2.2

/-- **Binary product counterexample**: there exist two countable, compact, Fréchet–Urysohn, $T_1$,
anti-Hausdorff, co-sober spaces `P` and `Q` whose product `P × Q` is not co-sober. -/
theorem exists_binary_prod_not_coSoberSpace :
    ∃ (P Q : Type) (_ : TopologicalSpace P) (_ : TopologicalSpace Q),
      Countable P ∧ CompactSpace P ∧ FrechetUrysohnSpace P ∧ T1Space P ∧
      AntiHausdorffSpace P ∧ CoSoberSpace P ∧
      Countable Q ∧ CompactSpace Q ∧ FrechetUrysohnSpace Q ∧ T1Space Q ∧
      AntiHausdorffSpace Q ∧ CoSoberSpace Q ∧
      ¬ CoSoberSpace (P × Q) :=
  ⟨KovarFactorLeft, KovarFactorRight, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance,
    not_coSoberSpace_kovarFactor_prod⟩

/-! ### 2. Co-Finite Core Sum $Z = P \sqcup Q \sqcup R$ -/

/-- Three-summand disjoint union $P \sqcup Q \sqcup R$ used to combine two spaces `P` and `Q` by
adjoining a co-finite core `R`. -/
inductive CofiniteCoreSum (P : Type u) (Q : Type v) (R : Type w) : Type (max u v w)
  /-- Left factor inclusion $P \hookrightarrow P \sqcup Q \sqcup R$. -/
  | inl : P → CofiniteCoreSum P Q R
  /-- Right factor inclusion $Q \hookrightarrow P \sqcup Q \sqcup R$. -/
  | inr : Q → CofiniteCoreSum P Q R
  /-- Co-finite core inclusion $R \hookrightarrow P \sqcup Q \sqcup R$. -/
  | core : R → CofiniteCoreSum P Q R

namespace CofiniteCoreSum

section Carrier

variable {P : Type u} {Q : Type v} {R : Type w}

/-- `CofiniteCoreSum.inl` is injective. -/
theorem inl_injective : Injective (@inl P Q R) := fun _ _ h ↦ inl.inj h

/-- `CofiniteCoreSum.inr` is injective. -/
theorem inr_injective : Injective (@inr P Q R) := fun _ _ h ↦ inr.inj h

/-- `CofiniteCoreSum.core` is injective. -/
theorem core_injective : Injective (@core P Q R) := fun _ _ h ↦ core.inj h

/-- Left and right summand constructors have disjoint images. -/
theorem inl_ne_inr (p : P) (q : Q) : (inl p : CofiniteCoreSum P Q R) ≠ inr q := by simp

/-- Left and core summand constructors have disjoint images. -/
theorem inl_ne_core (p : P) (r : R) : (inl p : CofiniteCoreSum P Q R) ≠ core r := by simp

/-- Right and core summand constructors have disjoint images. -/
theorem inr_ne_core (q : Q) (r : R) : (inr q : CofiniteCoreSum P Q R) ≠ core r := by simp

@[simp] theorem range_inl_inter_range_inr :
    range (@inl P Q R) ∩ range inr = ∅ := by ext z; cases z <;> simp
@[simp] theorem range_inl_inter_range_core :
    range (@inl P Q R) ∩ range core = ∅ := by ext z; cases z <;> simp
@[simp] theorem range_inr_inter_range_core :
    range (@inr P Q R) ∩ range core = ∅ := by ext z; cases z <;> simp

/-- `range inl` and `range inr` are disjoint in `CofiniteCoreSum P Q R`. -/
theorem disjoint_range_inl_range_inr : Disjoint (range (@inl P Q R)) (range inr) :=
  disjoint_iff_inter_eq_empty.mpr range_inl_inter_range_inr
/-- `range inl` and `range core` are disjoint in `CofiniteCoreSum P Q R`. -/
theorem disjoint_range_inl_range_core : Disjoint (range (@inl P Q R)) (range core) :=
  disjoint_iff_inter_eq_empty.mpr range_inl_inter_range_core
/-- `range inr` and `range core` are disjoint in `CofiniteCoreSum P Q R`. -/
theorem disjoint_range_inr_range_core : Disjoint (range (@inr P Q R)) (range core) :=
  disjoint_iff_inter_eq_empty.mpr range_inr_inter_range_core

@[simp] theorem preimage_inl_image_inl (s : Set P) :
    inl ⁻¹' (inl '' s : Set (CofiniteCoreSum P Q R)) = s := preimage_image_eq s inl_injective
@[simp] theorem preimage_inl_image_inr (s : Set Q) :
    inl ⁻¹' (inr '' s : Set (CofiniteCoreSum P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_inl_image_core (s : Set R) :
    inl ⁻¹' (core '' s : Set (CofiniteCoreSum P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_inr_image_inl (s : Set P) :
    inr ⁻¹' (inl '' s : Set (CofiniteCoreSum P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_inr_image_inr (s : Set Q) :
    inr ⁻¹' (inr '' s : Set (CofiniteCoreSum P Q R)) = s := preimage_image_eq s inr_injective
@[simp] theorem preimage_inr_image_core (s : Set R) :
    inr ⁻¹' (core '' s : Set (CofiniteCoreSum P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_core_image_inl (s : Set P) :
    core ⁻¹' (inl '' s : Set (CofiniteCoreSum P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_core_image_inr (s : Set Q) :
    core ⁻¹' (inr '' s : Set (CofiniteCoreSum P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_core_image_core (s : Set R) :
    core ⁻¹' (core '' s : Set (CofiniteCoreSum P Q R)) = s := preimage_image_eq s core_injective

@[simp] theorem preimage_inl_range_inr : inl ⁻¹' (range (@inr P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_inl_range_core : inl ⁻¹' (range (@core P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_inr_range_inl : inr ⁻¹' (range (@inl P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_inr_range_core : inr ⁻¹' (range (@core P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_core_range_inl : core ⁻¹' (range (@inl P Q R)) = ∅ := by ext; simp
@[simp] theorem preimage_core_range_inr : core ⁻¹' (range (@inr P Q R)) = ∅ := by ext; simp

/-- Every subset of `CofiniteCoreSum P Q R` decomposes into the images of its preimages along
`inl`, `inr`, and `core`. -/
theorem eq_image_preimage_union (V : Set (CofiniteCoreSum P Q R)) :
    V = inl '' (inl ⁻¹' V) ∪ inr '' (inr ⁻¹' V) ∪ core '' (core ⁻¹' V) := by
  ext z; cases z <;> simp

/-- Canonical equivalence between `CofiniteCoreSum P Q R` and `(P ⊕ Q) ⊕ R`. -/
def equivSum : CofiniteCoreSum P Q R ≃ (P ⊕ Q) ⊕ R where
  toFun
    | inl p => Sum.inl (Sum.inl p)
    | inr q => Sum.inl (Sum.inr q)
    | core r => Sum.inr r
  invFun
    | Sum.inl (Sum.inl p) => inl p
    | Sum.inl (Sum.inr q) => inr q
    | Sum.inr r => core r
  left_inv z := by cases z <;> rfl
  right_inv s := by rcases s with (p | q) | r <;> rfl

@[simp, grind =] theorem equivSum_inl (p : P) :
    equivSum (inl p : CofiniteCoreSum P Q R) = Sum.inl (Sum.inl p) := rfl
@[simp, grind =] theorem equivSum_inr (q : Q) :
    equivSum (inr q : CofiniteCoreSum P Q R) = Sum.inl (Sum.inr q) := rfl
@[simp, grind =] theorem equivSum_core (r : R) :
    equivSum (core r : CofiniteCoreSum P Q R) = Sum.inr r := rfl
@[simp, grind =] theorem equivSum_symm_inl_inl (p : P) :
    (equivSum : CofiniteCoreSum P Q R ≃ (P ⊕ Q) ⊕ R).symm (Sum.inl (Sum.inl p)) = inl p := rfl
@[simp, grind =] theorem equivSum_symm_inl_inr (q : Q) :
    (equivSum : CofiniteCoreSum P Q R ≃ (P ⊕ Q) ⊕ R).symm (Sum.inl (Sum.inr q)) = inr q := rfl
@[simp, grind =] theorem equivSum_symm_inr (r : R) :
    (equivSum : CofiniteCoreSum P Q R ≃ (P ⊕ Q) ⊕ R).symm (Sum.inr r) = core r := rfl

/-- `CofiniteCoreSum P Q R` is countable when `P`, `Q`, and `R` are countable. -/
instance instCountable [Countable P] [Countable Q] [Countable R] :
    Countable (CofiniteCoreSum P Q R) :=
  equivSum.injective.countable

/-- `CofiniteCoreSum P Q R` is infinite whenever the core `R` is infinite. -/
instance instInfinite [Infinite R] : Infinite (CofiniteCoreSum P Q R) :=
  Infinite.of_injective core core_injective

/-- `CofiniteCoreSum P Q R` is nonempty when `P` is nonempty. -/
instance instNonemptyOfLeft [Nonempty P] : Nonempty (CofiniteCoreSum P Q R) :=
  Nonempty.map inl ‹_›

/-- `CofiniteCoreSum P Q R` is nonempty when `Q` is nonempty. -/
instance instNonemptyOfRight [Nonempty Q] : Nonempty (CofiniteCoreSum P Q R) :=
  Nonempty.map inr ‹_›

/-- `CofiniteCoreSum P Q R` is nonempty when `R` is nonempty. -/
instance instNonemptyOfCore [Nonempty R] : Nonempty (CofiniteCoreSum P Q R) :=
  Nonempty.map core ‹_›

/-- `CofiniteCoreSum P Q R` is nontrivial when `P` is nontrivial. -/
instance instNontrivialOfLeft [Nontrivial P] : Nontrivial (CofiniteCoreSum P Q R) :=
  inl_injective.nontrivial

/-- `CofiniteCoreSum P Q R` is nontrivial when `Q` is nontrivial. -/
instance instNontrivialOfRight [Nontrivial Q] : Nontrivial (CofiniteCoreSum P Q R) :=
  inr_injective.nontrivial

/-- `CofiniteCoreSum P Q R` is nontrivial when `R` is nontrivial. -/
instance instNontrivialOfCore [Nontrivial R] : Nontrivial (CofiniteCoreSum P Q R) :=
  core_injective.nontrivial

/-- `CofiniteCoreSum P Q R` is nontrivial when both `P` and `Q` are nonempty. -/
instance instNontrivialOfNonemptyLeftRight [Nonempty P] [Nonempty Q] :
    Nontrivial (CofiniteCoreSum P Q R) :=
  ⟨⟨inl (Classical.arbitrary P), inr (Classical.arbitrary Q), by simp⟩⟩

end Carrier

section Topology

variable {P : Type u} {Q : Type v} {R : Type w} [TopologicalSpace P] [TopologicalSpace Q]

/-- Co-finite core sum topology $\lambda$ on `CofiniteCoreSum P Q R`: a subset $V$ is open if and
only if either $V = \varnothing$ or its traces on `P` and `Q` are open and its trace on `R` has
finite complement in `R`. -/
instance instTopologicalSpaceCofiniteCoreSum :
    TopologicalSpace (CofiniteCoreSum P Q R) where
  IsOpen V :=
    V = ∅ ∨ (IsOpen (inl ⁻¹' V) ∧ IsOpen (inr ⁻¹' V) ∧ (core ⁻¹' V)ᶜ.Finite)
  isOpen_univ := Or.inr ⟨isOpen_univ, isOpen_univ, by simp⟩
  isOpen_inter V₁ V₂ h₁ h₂ := by
    rcases h₁ with rfl | ⟨hp₁, hq₁, hr₁⟩
    · exact Or.inl (empty_inter V₂)
    · rcases h₂ with rfl | ⟨hp₂, hq₂, hr₂⟩
      · exact Or.inl (inter_empty V₁)
      · refine Or.inr ⟨hp₁.inter hp₂, hq₁.inter hq₂, ?_⟩
        rw [preimage_inter, compl_inter]
        exact hr₁.union hr₂
  isOpen_sUnion S hS := by
    by_cases hemp : ⋃₀ S = ∅
    · exact Or.inl hemp
    · obtain ⟨z, V₀, hV₀S, hzV₀⟩ := nonempty_iff_ne_empty.mpr hemp
      have hV₀ne : V₀ ≠ ∅ := nonempty_iff_ne_empty.mp ⟨z, hzV₀⟩
      obtain ⟨_, _, hr₀⟩ := (hS V₀ hV₀S).resolve_left hV₀ne
      refine Or.inr ⟨?_, ?_, ?_⟩
      · rw [preimage_sUnion]
        refine isOpen_biUnion fun V hVS ↦ ?_
        rcases hS V hVS with rfl | ⟨hp, _, _⟩
        · exact isOpen_empty
        · exact hp
      · rw [preimage_sUnion]
        refine isOpen_biUnion fun V hVS ↦ ?_
        rcases hS V hVS with rfl | ⟨_, hq, _⟩
        · exact isOpen_empty
        · exact hq
      · refine hr₀.subset (compl_subset_compl.mpr ?_)
        exact preimage_mono (subset_sUnion_of_mem hV₀S)

/-- Explicit openness formula for `CofiniteCoreSum P Q R`. -/
theorem isOpen_def (V : Set (CofiniteCoreSum P Q R)) :
    IsOpen V =
      (V = ∅ ∨ (IsOpen (inl ⁻¹' V) ∧ IsOpen (inr ⁻¹' V) ∧ (core ⁻¹' V)ᶜ.Finite)) :=
  rfl

/-- Openness characterization on `CofiniteCoreSum P Q R` in terms of traces on `P`, `Q`, and `R`. -/
@[simp]
theorem isOpen_iff {V : Set (CofiniteCoreSum P Q R)} :
    IsOpen V ↔
      V = ∅ ∨ (IsOpen (inl ⁻¹' V) ∧ IsOpen (inr ⁻¹' V) ∧ (core ⁻¹' V)ᶜ.Finite) :=
  Iff.rfl

/-- Explicit union-of-pieces openness characterization for `CofiniteCoreSum P Q R`: a set $V$ is
open if and only if $V = \varnothing$ or $V = U \cup W \cup (R \setminus F)$ for open subsets
$U \subseteq P$, $W \subseteq Q$, and a finite subset $F \subseteq R$. -/
theorem isOpen_iff_exists {V : Set (CofiniteCoreSum P Q R)} :
    IsOpen V ↔
      V = ∅ ∨ ∃ (U : Set P) (W : Set Q) (F : Set R),
        IsOpen U ∧ IsOpen W ∧ F.Finite ∧
          V = inl '' U ∪ inr '' W ∪ core '' (univ \ F) := by
  rw [isOpen_iff]
  refine or_congr_right ⟨fun ⟨hU, hW, hF⟩ ↦ ?_, ?_⟩
  · refine ⟨inl ⁻¹' V, inr ⁻¹' V, (core ⁻¹' V)ᶜ, hU, hW, hF, ?_⟩
    have hcore : (univ \ (core ⁻¹' V)ᶜ : Set R) = core ⁻¹' V := by ext r; simp
    rw [hcore]
    exact eq_image_preimage_union V
  · rintro ⟨U, W, F, hU, hW, hF, rfl⟩
    have hcore : (univ \ F : Set R)ᶜ = F := by ext r; simp
    simp only [preimage_union, preimage_inl_image_inl, preimage_inl_image_inr, union_empty,
      preimage_inl_image_core, preimage_inr_image_inl, preimage_inr_image_inr, empty_union,
      preimage_inr_image_core, preimage_core_image_inl, preimage_core_image_inr,
      preimage_core_image_core, hcore]
    exact ⟨hU, hW, hF⟩

/-- If `P` and `Q` are $T_1$ spaces, then `CofiniteCoreSum P Q R` is a $T_1$ space. -/
instance instT1SpaceCofiniteCoreSum [T1Space P] [T1Space Q] :
    T1Space (CofiniteCoreSum P Q R) where
  t1 z := by
    rw [← isOpen_compl_iff, isOpen_iff]
    right
    cases z with
    | inl p =>
      refine ⟨?_, ?_, ?_⟩
      · convert (isClosed_singleton (x := p)).isOpen_compl; ext; simp
      · convert isOpen_univ (X := Q); ext; simp
      · convert finite_empty (α := R); ext; simp
    | inr q =>
      refine ⟨?_, ?_, ?_⟩
      · convert isOpen_univ (X := P); ext; simp
      · convert (isClosed_singleton (x := q)).isOpen_compl; ext; simp
      · convert finite_empty (α := R); ext; simp
    | core r =>
      refine ⟨?_, ?_, ?_⟩
      · convert isOpen_univ (X := P); ext; simp
      · convert isOpen_univ (X := Q); ext; simp
      · convert finite_singleton r; ext; simp

/-- Whenever the core `R` is infinite, `CofiniteCoreSum P Q R` is anti-Hausdorff. -/
instance instAntiHausdorffSpaceCofiniteCoreSum [Infinite R] :
    AntiHausdorffSpace (CofiniteCoreSum P Q R) where
  inter_nonempty V₁ V₂ hV₁ hV₂ hne₁ hne₂ := by
    obtain ⟨_, _, hfin₁⟩ := (isOpen_iff.mp hV₁).resolve_left hne₁.ne_empty
    obtain ⟨_, _, hfin₂⟩ := (isOpen_iff.mp hV₂).resolve_left hne₂.ne_empty
    have hinf : (univ \ ((core ⁻¹' V₁)ᶜ ∪ (core ⁻¹' V₂)ᶜ) : Set R).Infinite :=
      infinite_univ.sdiff (hfin₁.union hfin₂)
    obtain ⟨r, -, hr⟩ := hinf.nonempty
    simp only [mem_union, mem_compl_iff, not_or, not_not] at hr
    exact ⟨core r, hr.1, hr.2⟩

/-- The image `range CofiniteCoreSum.inl` of `P` is closed in `CofiniteCoreSum P Q R`. -/
theorem isClosed_range_inl : IsClosed (range (@inl P Q R)) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  exact Or.inr ⟨by simp, by simp, by simp⟩

/-- The image `range CofiniteCoreSum.inr` of `Q` is closed in `CofiniteCoreSum P Q R`. -/
theorem isClosed_range_inr : IsClosed (range (@inr P Q R)) := by
  rw [← isOpen_compl_iff, isOpen_iff]
  exact Or.inr ⟨by simp, by simp, by simp⟩

/-- The inclusion `CofiniteCoreSum.inl : P → CofiniteCoreSum P Q R` is a closed topological
embedding, realizing `P` as a closed subspace with its original topology. -/
theorem isClosedEmbedding_inl : IsClosedEmbedding (@inl P Q R) := by
  refine ⟨⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩, inl_injective⟩, isClosed_range_inl⟩
  rw [isOpen_induced_iff]
  refine ⟨fun hU ↦ ⟨inl '' U ∪ range core,
    isOpen_iff.mpr (Or.inr ⟨by simpa using hU, by simp, by simp⟩), by simp⟩,
    fun ⟨V, hV, hpre⟩ ↦ ?_⟩
  rw [← hpre]
  exact (isOpen_iff.mp hV).elim (fun h ↦ h ▸ isOpen_empty) fun h ↦ h.1

/-- The inclusion `CofiniteCoreSum.inr : Q → CofiniteCoreSum P Q R` is a closed topological
embedding, realizing `Q` as a closed subspace with its original topology. -/
theorem isClosedEmbedding_inr : IsClosedEmbedding (@inr P Q R) := by
  refine ⟨⟨⟨TopologicalSpace.ext_iff.mpr fun W ↦ ?_⟩, inr_injective⟩, isClosed_range_inr⟩
  rw [isOpen_induced_iff]
  refine ⟨fun hW ↦ ⟨inr '' W ∪ range core,
    isOpen_iff.mpr (Or.inr ⟨by simp, by simpa using hW, by simp⟩), by simp⟩,
    fun ⟨V, hV, hpre⟩ ↦ ?_⟩
  rw [← hpre]
  exact (isOpen_iff.mp hV).elim (fun h ↦ h ▸ isOpen_empty) fun h ↦ h.2.1

/-- **Compactness characterization on `CofiniteCoreSum P Q R`**: a subset `K` is compact in
`CofiniteCoreSum P Q R` if and only if its preimage `inl ⁻¹' K` is compact in `P` and its preimage
`inr ⁻¹' K` is compact in `Q`. -/
theorem isCompact_iff {K : Set (CofiniteCoreSum P Q R)} :
    IsCompact K ↔ IsCompact (inl ⁻¹' K) ∧ IsCompact (inr ⁻¹' K) := by
  refine ⟨fun hK ↦ ⟨isClosedEmbedding_inl.isCompact_preimage hK,
    isClosedEmbedding_inr.isCompact_preimage hK⟩, fun ⟨hKP, hKQ⟩ ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | ⟨z₀, hz₀⟩
  · exact isCompact_empty
  · refine isCompact_of_finite_subcover fun {ι} V hVopen hcov ↦ ?_
    obtain ⟨i₀, hi₀⟩ := mem_iUnion.mp (hcov hz₀)
    have hV₀ne : V i₀ ≠ ∅ := nonempty_iff_ne_empty.mp ⟨z₀, hi₀⟩
    obtain ⟨_, _, hfin₀⟩ := (isOpen_iff.mp (hVopen i₀)).resolve_left hV₀ne
    classical
    obtain ⟨tP, htP⟩ := hKP.elim_finite_subcover (fun i ↦ inl ⁻¹' V i)
      (fun i ↦ isClosedEmbedding_inl.continuous.isOpen_preimage _ (hVopen i))
      (fun p hp ↦ by rw [← preimage_iUnion]; exact hcov hp)
    obtain ⟨tQ, htQ⟩ := hKQ.elim_finite_subcover (fun i ↦ inr ⁻¹' V i)
      (fun i ↦ isClosedEmbedding_inr.continuous.isOpen_preimage _ (hVopen i))
      (fun q hq ↦ by rw [← preimage_iUnion]; exact hcov hq)
    have hRsub : (core ⁻¹' K) \ (core ⁻¹' V i₀) ⊆ (core ⁻¹' V i₀)ᶜ := fun _ ⟨_, hnot⟩ ↦ hnot
    have hRfin : (core '' ((core ⁻¹' K) \ (core ⁻¹' V i₀)) : Set (CofiniteCoreSum P Q R)).Finite :=
      (hfin₀.subset hRsub).image core
    obtain ⟨tR, htR⟩ := hRfin.isCompact.elim_finite_subcover V hVopen fun z hz ↦ by
      obtain ⟨r, ⟨hrK, _⟩, rfl⟩ := hz
      exact hcov hrK
    refine ⟨insert i₀ (tP ∪ tQ ∪ tR), fun z hzK ↦ ?_⟩
    cases z with
    | inl p =>
      obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp (htP hzK)
      exact mem_biUnion (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_left _ hi))) hp
    | inr q =>
      obtain ⟨i, hi, hq⟩ := mem_iUnion₂.mp (htQ hzK)
      exact mem_biUnion (Finset.mem_insert_of_mem
        (Finset.mem_union_left _ (Finset.mem_union_right _ hi))) hq
    | core r =>
      by_cases hri₀ : core r ∈ V i₀
      · exact mem_biUnion (Finset.mem_insert_self _ _) hri₀
      · obtain ⟨i, hi, hr⟩ := mem_iUnion₂.mp (htR ⟨r, ⟨hzK, hri₀⟩, rfl⟩)
        exact mem_biUnion (Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)) hr

/-- If `P` and `Q` are compact spaces, then `CofiniteCoreSum P Q R` is compact. -/
instance instCompactSpaceCofiniteCoreSum
    [CompactSpace P] [CompactSpace Q] :
    CompactSpace (CofiniteCoreSum P Q R) where
  isCompact_univ := isCompact_iff.mpr ⟨isCompact_univ, isCompact_univ⟩

/-- Every injective sequence in the core `R` converges to every point of `CofiniteCoreSum P Q R`. -/
theorem tendsto_core_of_injective {u : ℕ → R} (hu : Injective u) (z : CofiniteCoreSum P Q R) :
    Tendsto (fun n ↦ core (u n) : ℕ → CofiniteCoreSum P Q R) atTop (𝓝 z) := by
  refine (nhds_basis_opens z).tendsto_right_iff.mpr fun V ⟨hzV, hVopen⟩ ↦ ?_
  have hVne : V ≠ ∅ := nonempty_iff_ne_empty.mp ⟨z, hzV⟩
  obtain ⟨_, _, hfin⟩ := (isOpen_iff.mp hVopen).resolve_left hVne
  rw [← Nat.cofinite_eq_atTop]
  exact hfin.preimage hu.injOn

/-- When the core `R` is infinite, `CofiniteCoreSum P Q R` fails to be a $\mathrm{US}$-space
because injective sequences in `R` converge to every point. -/
theorem not_usSpace [Infinite R] : ¬ USSpace (CofiniteCoreSum P Q R) := by
  intro hUS
  let u : ℕ ↪ R := Infinite.natEmbedding R
  have h01 : (core (u 0) : CofiniteCoreSum P Q R) = core (u 1) :=
    hUS.eq_of_tendsto (tendsto_core_of_injective u.injective (core (u 0)))
      (tendsto_core_of_injective u.injective (core (u 1)))
  exact Nat.zero_ne_one (u.injective (core_injective h01))

/-- If `P` and `Q` are Fréchet–Urysohn spaces, then `CofiniteCoreSum P Q R` is Fréchet–Urysohn. -/
instance instFrechetUrysohnSpaceCofiniteCoreSum
    [FrechetUrysohnSpace P] [FrechetUrysohnSpace Q] :
    FrechetUrysohnSpace (CofiniteCoreSum P Q R) where
  closure_subset_seqClosure C z hzcl := by
    by_cases hRinf : (core ⁻¹' C).Infinite
    · let f : ℕ ↪ (core ⁻¹' C : Set R) := hRinf.natEmbedding
      exact ⟨fun n ↦ core (f n).1, fun n ↦ (f n).2,
        tendsto_core_of_injective (Subtype.val_injective.comp f.injective) z⟩
    · have hRfin : (core ⁻¹' C).Finite := Set.not_infinite.mp hRinf
      have hopen : ∀ {U : Set P} {W : Set Q}, IsOpen U → IsOpen W →
          IsOpen (inl '' U ∪ inr '' W ∪ core '' (univ \ core ⁻¹' C)) :=
        fun hU hW ↦ isOpen_iff_exists.mpr (Or.inr ⟨_, _, core ⁻¹' C, hU, hW, hRfin, rfl⟩)
      cases z with
      | inl p =>
        have hpcl : p ∈ closure (inl ⁻¹' C) := mem_closure_iff.mpr fun U hU hpU ↦ by
          obtain ⟨w, hwV, hwC⟩ := mem_closure_iff.mp hzcl _ (hopen hU isOpen_empty)
            (Or.inl (Or.inl ⟨p, hpU, rfl⟩))
          rcases hwV with (⟨p', hp'U, rfl⟩ | ⟨_, hq', -⟩) | ⟨_, ⟨-, hr'⟩, rfl⟩
          · exact ⟨p', hp'U, hwC⟩
          · exact False.elim hq'
          · exact False.elim (hr' hwC)
        obtain ⟨u, huC, hup⟩ := FrechetUrysohnSpace.closure_subset_seqClosure _ hpcl
        exact ⟨fun n ↦ inl (u n), huC, (isClosedEmbedding_inl.continuous.tendsto p).comp hup⟩
      | inr q =>
        have hqcl : q ∈ closure (inr ⁻¹' C) := mem_closure_iff.mpr fun W hW hqW ↦ by
          obtain ⟨w, hwV, hwC⟩ := mem_closure_iff.mp hzcl _ (hopen isOpen_empty hW)
            (Or.inl (Or.inr ⟨q, hqW, rfl⟩))
          rcases hwV with (⟨_, hp', -⟩ | ⟨q', hq'W, rfl⟩) | ⟨_, ⟨-, hr'⟩, rfl⟩
          · exact False.elim hp'
          · exact ⟨q', hq'W, hwC⟩
          · exact False.elim (hr' hwC)
        obtain ⟨u, huC, huq⟩ := FrechetUrysohnSpace.closure_subset_seqClosure _ hqcl
        exact ⟨fun n ↦ inr (u n), huC, (isClosedEmbedding_inr.continuous.tendsto q).comp huq⟩
      | core r =>
        by_cases hrC : core r ∈ C
        · exact subset_seqClosure hrC
        · obtain ⟨w, hwV, hwC⟩ := mem_closure_iff.mp hzcl _ (hopen isOpen_empty isOpen_empty)
            (Or.inr ⟨r, ⟨trivial, hrC⟩, rfl⟩)
          rcases hwV with (⟨_, hp', -⟩ | ⟨_, hq', -⟩) | ⟨_, ⟨-, hr'⟩, rfl⟩
          · exact False.elim hp'
          · exact False.elim hq'
          · exact False.elim (hr' hwC)

/-- Combined compactness and Fréchet–Urysohn theorem for `CofiniteCoreSum P Q R`. -/
theorem compactSpace_and_frechetUrysohnSpace
    [CompactSpace P] [CompactSpace Q] [FrechetUrysohnSpace P] [FrechetUrysohnSpace Q] :
    CompactSpace (CofiniteCoreSum P Q R) ∧ FrechetUrysohnSpace (CofiniteCoreSum P Q R) :=
  ⟨inferInstance, inferInstance⟩

private lemma subset_or_inter_eq_empty_of_isKIrreducible [T1Space P] [T1Space Q]
    {K S : Set (CofiniteCoreSum P Q R)} (hK : IsKIrreducible K)
    (hc₁ : IsCompact (K ∩ S)) (hc₂ : IsCompact (K \ S)) :
    K ⊆ S ∨ K ∩ S = ∅ := by
  by_contra! hboth
  obtain ⟨z₁, hz₁K, hz₁not⟩ := not_subset.mp hboth.1
  obtain ⟨z₂, hz₂K, hz₂S⟩ := hboth.2
  have hm₁ : K ∩ S ∈ nonemptyCompactSaturateds (CofiniteCoreSum P Q R) :=
    mem_nonemptyCompactSaturateds_iff_isCompact.mpr ⟨⟨z₂, hz₂K, hz₂S⟩, hc₁⟩
  have hm₂ : K \ S ∈ nonemptyCompactSaturateds (CofiniteCoreSum P Q R) :=
    mem_nonemptyCompactSaturateds_iff_isCompact.mpr ⟨⟨z₁, hz₁K, hz₁not⟩, hc₂⟩
  rcases hK.2 hm₁ hm₂ (inter_union_sdiff K S).symm with heq₁ | heq₂
  · exact hz₁not (heq₁ ▸ hz₁K).2
  · exact (heq₂ ▸ hz₂K).2 hz₂S

/-- If `P` and `Q` are $T_1$ co-sober spaces, then `CofiniteCoreSum P Q R` is co-sober. -/
theorem coSoberSpace [T1Space P] [T1Space Q] [CoSoberSpace P] [CoSoberSpace Q] :
    CoSoberSpace (CofiniteCoreSum P Q R) := by
  refine coSoberSpace_iff_forall_isKIrreducible_eq_singleton.mpr fun K hK ↦ ?_
  obtain ⟨hKP, hKQ⟩ := isCompact_iff.mp hK.isCompact
  have hsplit_inl : K ⊆ range inl ∨ K ∩ range inl = ∅ :=
    subset_or_inter_eq_empty_of_isKIrreducible hK
      (isCompact_iff.mpr ⟨by simpa using hKP, by simp⟩)
      (isCompact_iff.mpr
        ⟨by simp [Set.sdiff_eq], by simpa [Set.sdiff_eq] using hKQ⟩)
  rcases hsplit_inl with hsub_inl | hdisj_inl
  · have himg : inl '' (inl ⁻¹' K) = K := image_preimage_eq_of_subset hsub_inl
    have hKirrP : IsKIrreducible (inl ⁻¹' K) :=
      isClosedEmbedding_inl.isEmbedding.isKIrreducible_image_iff.mp (himg.symm ▸ hK)
    obtain ⟨p, hp⟩ := coSoberSpace_iff_forall_isKIrreducible_eq_singleton.mp ‹_› hKirrP
    exact ⟨inl p, by rw [← himg, hp, image_singleton]⟩
  · have hKP_empty : inl ⁻¹' K = ∅ := eq_empty_iff_forall_notMem.mpr fun p hpK ↦ by
      have hmem : inl p ∈ K ∩ range inl := ⟨hpK, p, rfl⟩
      rw [hdisj_inl] at hmem; exact hmem
    have hsplit_inr : K ⊆ range inr ∨ K ∩ range inr = ∅ :=
      subset_or_inter_eq_empty_of_isKIrreducible hK
        (isCompact_iff.mpr ⟨by simp, by simpa using hKQ⟩)
        (isCompact_iff.mpr
          ⟨subset_empty_iff.mp ((preimage_mono sdiff_subset).trans hKP_empty.subset) ▸
              isCompact_empty,
            by simp [Set.sdiff_eq]⟩)
    rcases hsplit_inr with hsub_inr | hdisj_inr
    · have himg : inr '' (inr ⁻¹' K) = K := image_preimage_eq_of_subset hsub_inr
      have hKirrQ : IsKIrreducible (inr ⁻¹' K) :=
        isClosedEmbedding_inr.isEmbedding.isKIrreducible_image_iff.mp (himg.symm ▸ hK)
      obtain ⟨q, hq⟩ := coSoberSpace_iff_forall_isKIrreducible_eq_singleton.mp ‹_› hKirrQ
      exact ⟨inr q, by rw [← himg, hq, image_singleton]⟩
    · have hKQ_empty : inr ⁻¹' K = ∅ := eq_empty_iff_forall_notMem.mpr fun q hqK ↦ by
        have hmem : inr q ∈ K ∩ range inr := ⟨hqK, q, rfl⟩
        rw [hdisj_inr] at hmem; exact hmem
      obtain ⟨z₀, hz₀⟩ := hK.nonempty
      have hc_pt : IsCompact (K ∩ {z₀}) :=
        ((finite_singleton z₀).subset inter_subset_right).isCompact
      have hsplit_pt : K ⊆ {z₀} ∨ K ∩ {z₀} = ∅ :=
        subset_or_inter_eq_empty_of_isKIrreducible hK hc_pt
          (isCompact_iff.mpr
            ⟨subset_empty_iff.mp ((preimage_mono sdiff_subset).trans hKP_empty.subset) ▸
                isCompact_empty,
              subset_empty_iff.mp ((preimage_mono sdiff_subset).trans hKQ_empty.subset) ▸
                isCompact_empty⟩)
      have hnot_empty : K ∩ {z₀} ≠ ∅ := nonempty_iff_ne_empty.mp ⟨z₀, hz₀, rfl⟩
      exact ⟨z₀, Subset.antisymm (hsplit_pt.resolve_right hnot_empty)
        (singleton_subset_iff.mpr hz₀)⟩

/-- Canonical `CoSoberSpace` instance on `CofiniteCoreSum P Q R` when `P` and `Q` are $T_1$
co-sober spaces. -/
instance instCoSoberSpaceCofiniteCoreSum
    [T1Space P] [T1Space Q] [CoSoberSpace P] [CoSoberSpace Q] :
    CoSoberSpace (CofiniteCoreSum P Q R) :=
  coSoberSpace

end Topology

end CofiniteCoreSum

/-! ### 3. Square and Arbitrary Power Counterexamples -/

/-- The countable, compact, Fréchet–Urysohn, $T_1$, anti-Hausdorff, co-sober space
$Z = P \sqcup Q \sqcup \mathbb{N}$ whose square `KovarCoreSpace × KovarCoreSpace` fails to be
co-sober. -/
abbrev KovarCoreSpace : Type :=
  CofiniteCoreSum KovarFactorLeft KovarFactorRight ℕ

/-- Explicit twisted-diagonal subset $\Gamma = \{(\mathrm{inl}(x), \mathrm{inr}(x)) : x \in M\}$
inside `KovarCoreSpace × KovarCoreSpace` witnessing the failure of co-sobriety of the square. -/
def kovarSquareWitness : Set (KovarCoreSpace × KovarCoreSpace) :=
  range fun x : KovarVanDouwenSpace ↦
    (CofiniteCoreSum.inl (CofiniteMod.toEquiv _ x),
      CofiniteCoreSum.inr (CofiniteMod.toEquiv _ x))

/-- Explicit formula for `TopologicalSpace.kovarSquareWitness`. -/
theorem kovarSquareWitness_def :
    kovarSquareWitness =
      range fun x : KovarVanDouwenSpace ↦
        (CofiniteCoreSum.inl (CofiniteMod.toEquiv _ x),
          CofiniteCoreSum.inr (CofiniteMod.toEquiv _ x)) :=
  rfl

private lemma isEmbedding_kovarSquareMap :
    IsEmbedding (fun x : KovarVanDouwenSpace ↦
      ((CofiniteCoreSum.inl (CofiniteMod.toEquiv _ x) : KovarCoreSpace),
        (CofiniteCoreSum.inr (CofiniteMod.toEquiv _ x) : KovarCoreSpace))) := by
  have hdiag : IsEmbedding
      (CofiniteMod.prodDiag ({kovarPointLeft} : Set KovarVanDouwenSpace) {kovarPointRight}) :=
    CofiniteMod.isEmbedding_prodDiag
      (disjoint_singleton.mpr kovarPointLeft_ne_kovarPointRight)
      isClosed_singleton isClosed_singleton
  have hprod : IsEmbedding
      (Prod.map
        (@CofiniteCoreSum.inl KovarFactorLeft KovarFactorRight ℕ)
        (@CofiniteCoreSum.inr KovarFactorLeft KovarFactorRight ℕ)) :=
    CofiniteCoreSum.isClosedEmbedding_inl.isEmbedding.prodMap
      CofiniteCoreSum.isClosedEmbedding_inr.isEmbedding
  exact hprod.comp hdiag

/-- The subset `kovarSquareWitness` ($\Gamma$) is $k$-irreducible in
`KovarCoreSpace × KovarCoreSpace`. -/
theorem isKIrreducible_kovarSquareWitness : IsKIrreducible kovarSquareWitness := by
  have huniv : IsKIrreducible (univ : Set KovarVanDouwenSpace) := by
    rw [← mem_kIrreducibles_iff, kIrreducibles_kovarVanDouwenSpace]
    exact Or.inr rfl
  have heq : kovarSquareWitness =
      (fun x : KovarVanDouwenSpace ↦
        (CofiniteCoreSum.inl (CofiniteMod.toEquiv _ x),
          CofiniteCoreSum.inr (CofiniteMod.toEquiv _ x))) '' univ := by
    rw [kovarSquareWitness_def, image_univ]
  rw [heq]
  exact isEmbedding_kovarSquareMap.isKIrreducible_image_iff.mpr huniv

/-- `kovarSquareWitness` ($\Gamma$) is not the upward saturation `nhdsKer {p}` of any point
`p : KovarCoreSpace × KovarCoreSpace`. -/
theorem kovarSquareWitness_ne_nhdsKer_singleton (p : KovarCoreSpace × KovarCoreSpace) :
    kovarSquareWitness ≠ nhdsKer {p} := by
  intro heq
  let f : KovarVanDouwenSpace → KovarCoreSpace × KovarCoreSpace := fun x ↦
    (CofiniteCoreSum.inl (CofiniteMod.toEquiv _ x),
      CofiniteCoreSum.inr (CofiniteMod.toEquiv _ x))
  have h₁ : f kovarPointLeft = p := by
    have hmem : f kovarPointLeft ∈ nhdsKer ({p} : Set _) := heq ▸ ⟨kovarPointLeft, rfl⟩
    exact specializes_iff_eq.mp (mem_nhdsKer_singleton.mp hmem)
  have h₂ : f kovarPointRight = p := by
    have hmem : f kovarPointRight ∈ nhdsKer ({p} : Set _) := heq ▸ ⟨kovarPointRight, rfl⟩
    exact specializes_iff_eq.mp (mem_nhdsKer_singleton.mp hmem)
  exact kovarPointLeft_ne_kovarPointRight (isEmbedding_kovarSquareMap.injective (h₁.trans h₂.symm))

/-- The square `KovarCoreSpace × KovarCoreSpace` is not co-sober. -/
theorem not_coSoberSpace_kovarCoreSpace_sq :
    ¬ CoSoberSpace (KovarCoreSpace × KovarCoreSpace) := by
  intro hcosob
  obtain ⟨p, hp⟩ := hcosob.exists_eq_nhdsKer_singleton isKIrreducible_kovarSquareWitness
  exact kovarSquareWitness_ne_nhdsKer_singleton p hp

/-- `KovarCoreSpace` is not a $\mathrm{US}$-space because its countably infinite core destroys
uniqueness of sequential limits. -/
theorem not_usSpace_kovarCoreSpace : ¬ USSpace KovarCoreSpace :=
  CofiniteCoreSum.not_usSpace

/-- **Square counterexample**: there exists a countable, compact, Fréchet–Urysohn, $T_1$,
anti-Hausdorff, co-sober space `Z` whose square `Z × Z` is not co-sober. -/
theorem exists_square_not_coSoberSpace :
    ∃ (Z : Type) (_ : TopologicalSpace Z),
      Countable Z ∧ CompactSpace Z ∧ FrechetUrysohnSpace Z ∧ T1Space Z ∧
      AntiHausdorffSpace Z ∧ CoSoberSpace Z ∧
      ¬ CoSoberSpace (Z × Z) :=
  ⟨KovarCoreSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, not_coSoberSpace_kovarCoreSpace_sq⟩

/-- If `X` is a $T_1$ space whose square `X × X` is not co-sober, then for every nontrivial index
type `I`, the power space `I → X` is not co-sober. -/
theorem not_coSoberSpace_pi_of_not_coSoberSpace_prod {X : Type*} [TopologicalSpace X] [T1Space X]
    (hnot : ¬ CoSoberSpace (X × X)) {I : Type*} [Nontrivial I] :
    ¬ CoSoberSpace (I → X) := by
  intro hpi
  have hXne : Nonempty X := by
    by_contra hemp
    rw [not_nonempty_iff] at hemp
    exact hnot CoSoberSpace.of_finite
  obtain ⟨x₀⟩ := hXne
  obtain ⟨i₀, i₁, hi⟩ := exists_pair_ne I
  classical
  let f : X × X → (I → X) := fun p i ↦
    if i = i₀ then p.1 else if i = i₁ then p.2 else x₀
  let g : (I → X) → X × X := fun φ ↦ (φ i₀, φ i₁)
  have hf_cont : Continuous f := by
    refine continuous_pi fun i ↦ ?_
    dsimp only [f]; split_ifs
    · exact continuous_fst
    · exact continuous_snd
    · exact continuous_const
  have hg_cont : Continuous g := (continuous_apply i₀).prodMk (continuous_apply i₁)
  have hgf : LeftInverse g f := fun ⟨_, _⟩ ↦ by simp [f, g, hi.symm]
  have hemb : IsEmbedding f := hgf.isEmbedding hg_cont hf_cont
  have hrange : range f =
      ⋂ (i : I) (_ : i ≠ i₀) (_ : i ≠ i₁), (fun φ : I → X ↦ φ i) ⁻¹' {x₀} := by
    ext φ
    simp only [mem_range, mem_iInter, mem_preimage, mem_singleton_iff]
    refine ⟨fun ⟨_, hφ⟩ i hi₀ hi₁ ↦ by subst hφ; simp [f, hi₀, hi₁],
      fun hconst ↦ ⟨(φ i₀, φ i₁), funext fun i ↦ ?_⟩⟩
    by_cases hi₀ : i = i₀
    · subst hi₀; simp [f]
    · by_cases hi₁ : i = i₁
      · subst hi₁; simp [f, hi₀]
      · simp [f, hi₀, hi₁, hconst i hi₀ hi₁]
  have hcl : IsClosed (range f) := by
    rw [hrange]
    exact isClosed_iInter fun i ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_singleton.preimage (continuous_apply i)
  exact hnot (IsClosedEmbedding.coSoberSpace ⟨hemb, hcl⟩)

/-- For every nontrivial index type `I` (`|I| ≥ 2`), the power space `I → KovarCoreSpace` is not
co-sober. -/
theorem not_coSoberSpace_pi_kovarCoreSpace {I : Type*} [Nontrivial I] :
    ¬ CoSoberSpace (I → KovarCoreSpace) :=
  not_coSoberSpace_pi_of_not_coSoberSpace_prod not_coSoberSpace_kovarCoreSpace_sq

/-! ### 4. Non-Reflectivity of $\mathbf{CoSob}$ in $\mathbf{Top}_0$ -/

/-- A continuous map `η : C(X, C)` is a *$\mathbf{CoSob}$-reflection* of `X` if `C` is co-sober and
every continuous map `f : C(X, Y)` into a co-sober space `Y` in the same universe factors uniquely
through `η`. -/
def IsCoSoberReflection {X : Type u} [TopologicalSpace X]
    {C : Type u} [TopologicalSpace C] (η : C(X, C)) : Prop :=
  CoSoberSpace C ∧
    ∀ ⦃Y : Type u⦄ [TopologicalSpace Y] [CoSoberSpace Y] (f : C(X, Y)),
      ∃! g : C(C, Y), g.comp η = f

/-- Explicit formula for `TopologicalSpace.IsCoSoberReflection`. -/
theorem isCoSoberReflection_def {X : Type u} [TopologicalSpace X]
    {C : Type u} [TopologicalSpace C] (η : C(X, C)) :
    IsCoSoberReflection η =
      (CoSoberSpace C ∧
        ∀ ⦃Y : Type u⦄ [TopologicalSpace Y] [CoSoberSpace Y] (f : C(X, Y)),
          ∃! g : C(C, Y), g.comp η = f) :=
  rfl

/-- Unfolding characterization of `TopologicalSpace.IsCoSoberReflection`. -/
@[simp, grind =]
theorem isCoSoberReflection_iff {X : Type u} [TopologicalSpace X]
    {C : Type u} [TopologicalSpace C] {η : C(X, C)} :
    IsCoSoberReflection η ↔
      CoSoberSpace C ∧
        ∀ ⦃Y : Type u⦄ [TopologicalSpace Y] [CoSoberSpace Y] (f : C(X, Y)),
          ∃! g : C(C, Y), g.comp η = f :=
  Iff.rfl

/-- Positive benchmark: for any co-sober space `C`, the identity continuous map
`ContinuousMap.id C` is a $\mathbf{CoSob}$-reflection of `C`. -/
theorem isCoSoberReflection_id (C : Type u) [TopologicalSpace C] [CoSoberSpace C] :
    IsCoSoberReflection (ContinuousMap.id C) :=
  ⟨‹_›, fun _ _ _ f ↦ ⟨f, f.comp_id, fun g hg ↦ by simpa only [g.comp_id] using hg⟩⟩

/-- **Coordinate-projection reflection lemma**: if `Z` is co-sober and its square `Z × Z` admits a
$\mathbf{CoSob}$-reflection `η : C(Z × Z, C)`, then `η` is a homeomorphism and `Z × Z` is
co-sober. -/
theorem coSoberSpace_prod_self_of_isCoSoberReflection
    {Z : Type u} [TopologicalSpace Z] [CoSoberSpace Z]
    {C : Type u} [TopologicalSpace C]
    {η : C(Z × Z, C)} (hη : IsCoSoberReflection η) :
    CoSoberSpace (Z × Z) := by
  have : CoSoberSpace C := hη.1
  obtain ⟨p₁, hp₁, -⟩ := hη.2 ContinuousMap.fst
  obtain ⟨p₂, hp₂, -⟩ := hη.2 ContinuousMap.snd
  let r : C(C, Z × Z) := ContinuousMap.prodMk p₁ p₂
  have hrη : ∀ x : Z × Z, r (η x) = x := fun x ↦ by
    have h₁ : p₁ (η x) = x.1 := DFunLike.congr_fun hp₁ x
    have h₂ : p₂ (η x) = x.2 := DFunLike.congr_fun hp₂ x
    exact Prod.ext h₁ h₂
  have hcomp_eq : (η.comp r).comp η = η :=
    ContinuousMap.ext fun x ↦ congrArg η (hrη x)
  have hid_eq : (ContinuousMap.id C).comp η = η :=
    ContinuousMap.id_comp η
  obtain ⟨_, _, huniq⟩ := hη.2 η
  have hηr : η.comp r = ContinuousMap.id C :=
    (huniq (η.comp r) hcomp_eq).trans (huniq (ContinuousMap.id C) hid_eq).symm
  let e : (Z × Z) ≃ₜ C :=
    { toFun := η
      invFun := r
      left_inv := hrη
      right_inv := fun c ↦ DFunLike.congr_fun hηr c
      continuous_toFun := η.continuous
      continuous_invFun := r.continuous }
  exact e.symm.coSoberSpace

/-- The square `KovarCoreSpace × KovarCoreSpace` admits no $\mathbf{CoSob}$-reflection. -/
theorem not_exists_isCoSoberReflection_kovarCoreSpace_sq :
    ¬ ∃ (C : Type) (_ : TopologicalSpace C)
      (η : C(KovarCoreSpace × KovarCoreSpace, C)),
      IsCoSoberReflection η := by
  rintro ⟨C, _, η, hη⟩
  exact not_coSoberSpace_kovarCoreSpace_sq (coSoberSpace_prod_self_of_isCoSoberReflection hη)

/-- Universe-polymorphic square counterexample: `(ULift.{u} KovarCoreSpace) × (ULift.{u}
KovarCoreSpace)` is not co-sober in any universe `u`. -/
theorem not_coSoberSpace_ulift_kovarCoreSpace_sq :
    ¬ CoSoberSpace (ULift.{u} KovarCoreSpace × ULift.{u} KovarCoreSpace) := by
  intro hcosob
  let e : ULift.{u} KovarCoreSpace × ULift.{u} KovarCoreSpace ≃ₜ
      KovarCoreSpace × KovarCoreSpace :=
    Homeomorph.prodCongr Homeomorph.ulift Homeomorph.ulift
  exact not_coSoberSpace_kovarCoreSpace_sq e.coSoberSpace

/-- In every universe `u`, `(ULift.{u} KovarCoreSpace) × (ULift.{u} KovarCoreSpace)` admits no
$\mathbf{CoSob}$-reflection. -/
theorem not_exists_isCoSoberReflection_ulift_kovarCoreSpace_sq :
    ¬ ∃ (C : Type u) (_ : TopologicalSpace C)
      (η : C(ULift.{u} KovarCoreSpace × ULift.{u} KovarCoreSpace, C)),
      IsCoSoberReflection η := by
  rintro ⟨C, _, η, hη⟩
  exact not_coSoberSpace_ulift_kovarCoreSpace_sq
    (coSoberSpace_prod_self_of_isCoSoberReflection hη)

/-- Any categorical reflection `R : CategoryTheory.Reflective (coSoberProperty.{u}).ι` induces an
`IsCoSoberReflection` on the unit map `(R.adj.unit.app X).hom.hom` for every $T_0$ space
`X : T0TopCat.{u}`. -/
theorem isCoSoberReflection_of_reflective_coSobTopCat
    (R : CategoryTheory.Reflective (coSoberProperty.{u}).ι) (X : T0TopCat.{u}) :
    IsCoSoberReflection (C := (R.L.obj X).obj.obj) (R.adj.unit.app X).hom.hom := by
  refine ⟨inferInstance, fun Y _ _ f ↦ ?_⟩
  let Y_t0 : T0TopCat.{u} := ⟨TopCat.of Y, (t0Property_apply _).mpr inferInstance⟩
  let Y_cosob : CoSobTopCat.{u} := ⟨Y_t0, (coSoberProperty_apply _).mpr inferInstance⟩
  let f_cat : X ⟶ (coSoberProperty.{u}).ι.obj Y_cosob :=
    ObjectProperty.homMk (TopCat.ofHom f)
  let eqv := R.adj.homEquiv X Y_cosob
  let g_cat : R.L.obj X ⟶ Y_cosob := eqv.symm f_cat
  refine ⟨g_cat.hom.hom.hom, ?_, fun g' hg' ↦ ?_⟩
  · have hunit : R.adj.unit.app X ≫ (coSoberProperty.{u}).ι.map g_cat = f_cat :=
      (R.adj.homEquiv_unit X Y_cosob g_cat).symm.trans (eqv.apply_symm_apply f_cat)
    exact ContinuousMap.ext fun x ↦
      ConcreteCategory.congr_hom (congrArg InducedCategory.Hom.hom hunit) x
  · let g'_cat : R.L.obj X ⟶ Y_cosob :=
      ObjectProperty.homMk (ObjectProperty.homMk (TopCat.ofHom g'))
    have hcomp : eqv g'_cat = f_cat := by
      refine (R.adj.homEquiv_unit X Y_cosob g'_cat).trans ?_
      apply ObjectProperty.hom_ext
      apply ConcreteCategory.hom_ext
      intro x
      exact DFunLike.congr_fun hg' x
    have hcat_eq : g'_cat = g_cat := eqv.injective (hcomp.trans (eqv.apply_symm_apply f_cat).symm)
    exact ContinuousMap.ext fun c ↦
      ConcreteCategory.congr_hom
        (congrArg InducedCategory.Hom.hom (congrArg InducedCategory.Hom.hom hcat_eq)) c

/-- **Shen–Xi–Zhao non-reflectivity theorem (via failure of square closure)**: the full
subcategory `CoSobTopCat.{u}` of co-sober spaces is not reflective in `T0TopCat.{u}`. -/
theorem not_reflective_coSobTopCat
    (R : CategoryTheory.Reflective (coSoberProperty.{u}).ι) : False := by
  let Z₂ : T0TopCat.{u} :=
    ⟨TopCat.of (ULift.{u} KovarCoreSpace × ULift.{u} KovarCoreSpace),
      (t0Property_apply _).mpr inferInstance⟩
  exact not_exists_isCoSoberReflection_ulift_kovarCoreSpace_sq
    ⟨(R.L.obj Z₂).obj.obj, inferInstance,
      (R.adj.unit.app Z₂).hom.hom, isCoSoberReflection_of_reflective_coSobTopCat R Z₂⟩

/-- `CategoryTheory.Reflective (coSoberProperty.{u}).ι` is empty in every universe `u`. -/
theorem isEmpty_reflective_coSobTopCat :
    IsEmpty (CategoryTheory.Reflective (coSoberProperty.{u}).ι) :=
  ⟨not_reflective_coSobTopCat⟩

/-- `CoSobTopCat.{u}` does not admit a reflection adjunction into `T0TopCat.{u}`. -/
theorem not_nonempty_reflective_coSobTopCat :
    ¬ Nonempty (CategoryTheory.Reflective (coSoberProperty.{u}).ι) :=
  fun ⟨R⟩ ↦ not_reflective_coSobTopCat R

end TopologicalSpace

end Papers.«arxiv_2610_14434»
