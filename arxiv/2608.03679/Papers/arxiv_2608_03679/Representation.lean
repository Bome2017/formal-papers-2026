module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph McDonald, Filip Jankovec, "The
   pairwise Stone space of an S4 De Morgan algebra", arXiv:2608.03679,
   https://arxiv.org/abs/2608.03679. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_03679.Bitopological
public import Papers.arxiv_2608_03679.Algebras

/-!
# Bitopological Representation of De Morgan and $\mathbf{S4}$ De Morgan Algebras

This module formalizes the prime filter spectrum, dual biclopen algebras, Kalman's subdirect
embedding into powers of $\mathrm{DM}_4$, and the bitopological representation theorems from
Joseph McDonald and Filip Jankovec, *The pairwise Stone space of an S4 De Morgan algebra*
(`arXiv:2608.03679v1`), strictly inside `namespace Papers.«arxiv-2608.03679»`:

- **Prime filter spectrum and bitopology**:
  - `Spectrum A` of prime filters on a bounded distributive lattice $A$, together with the
    subbasic families `phiPlus a = {x | a ∈ x}` and `phiMinus a = {x | a ∉ x}` and the generated
    bitopology `spectrumBitop A = ⟨spectrumTopPlus A, spectrumTopMinus A⟩`.
  - Pairwise Stone space structure `spectrumBitop_isPairwiseStoneSpace` and exact biclopen
    characterizations `isBiclopen₁₂_spectrumBitop_iff` and `isBiclopen₂₁_spectrumBitop_iff`.
- **De Morgan involution, modal accessibility, and Kalman embedding**:
  - Twist-continuous involution `spectrumInv` ($g_A(x) = \{a \mid -a \notin x\}$), pairwise
    De Morgan Stone space theorem `spectrum_isPairwiseDeMorganStoneSpace`, and injective De Morgan
    homomorphism `kalmanHom : DeMorganHom A (Spectrum A → DeMorganDiamond)` witnessing
    $A \hookrightarrow \mathrm{DM}_4^{\mathfrak{P}(A)}$.
  - Canonical accessibility relation `spectrumRel`
    ($x R_A y \iff \forall a \in x,\, \nabla a \in y$), relational image identity
    `phiPlus_nabla_eq_relImage`, and $\mathbf{PS4D}$-space theorem `spectrum_isPS4DSpace`.
  - Concrete `[0, 1]` prime filter counterexample
    `unitInterval_spectrum_not_isStrongPairwiseHausdorff` separating Salbany–Bezhanishvili
    `IsPairwiseHausdorff` from asymmetric `IsStrongPairwiseHausdorff`.
- **Dual biclopen algebras and representation isomorphisms**:
  - `DualDMAlgebra` and `DualS4Algebra` on $(\tau_1, \delta_2)$-biclopen subsets, and the
    representation isomorphisms `dmRepresentationEquiv` and `s4RepresentationEquiv`.

## Main declarations

- `Papers.«arxiv-2608.03679».Spectrum`, `phiPlus`, `phiMinus`, `spectrumTopPlus`,
  `spectrumTopMinus`, `spectrumBitop`: prime filter spectrum and its bitopology.
- `Papers.«arxiv-2608.03679».spectrumBitop_isPairwiseStoneSpace`,
  `isBiclopen₁₂_spectrumBitop_iff`: pairwise Stone theorem and $(\tau_1, \delta_2)$-biclopen
  characterization for `spectrumBitop A`.
- `Papers.«arxiv-2608.03679».spectrumInv`, `spectrum_isPairwiseDeMorganStoneSpace`,
  `kalmanHom`, `kalmanHom_injective`: De Morgan spectrum and Kalman subdirect embedding.
- `Papers.«arxiv-2608.03679».spectrumRel`, `phiPlus_nabla_eq_relImage`,
  `spectrum_isPS4DSpace`: $\mathbf{PS4D}$-space structure on the spectrum of an $\mathbf{S4}$
  De Morgan algebra.
- `Papers.«arxiv-2608.03679».gtHalfFilter`, `geHalfFilter`,
  `unitInterval_spectrum_not_isStrongPairwiseHausdorff`: comparable prime filters on $[0, 1]$
  refuting `IsStrongPairwiseHausdorff`.
- `Papers.«arxiv-2608.03679».DualDMAlgebra`, `DualS4Algebra`, `dmRepresentationEquiv`,
  `s4RepresentationEquiv`: dual biclopen algebras and bitopological representation isomorphisms.
- `Papers.«arxiv-2608.03679».isEmpty_spectrum_punit`, `not_nonempty_spectrum_punit`,
  `punit_spectrum_isPairwiseDeMorganStoneSpace`, `punit_spectrum_isPS4DSpace`: empty prime filter
  spectrum witness for the trivial one-element algebra `PUnit`.

## Source correspondence

Formalizes Section 2 (`main.tex:98`), Section 3.2 (Definition 3.12, Lemma 3.13, Lemma 3.14,
Lemma 3.15, and Theorem 3.16), and Section 4.2 (Theorem 4.13) of `main.tex`
(`arXiv:2608.03679v1`).
-/

public section

namespace Papers.arxiv_2608_03679

open BitopologicalSpace InvolutionLattice

/-! ### Prime filter spectrum and basic open families -/

section PrimeSpectrum

/-- Prime filter spectrum $\mathfrak{P}(A)$ of a bounded distributive lattice $A$, consisting of
all prime order filters on $A$. -/
@[ext]
structure Spectrum (A : Type*) [DistribLattice A] [BoundedOrder A] where
  /-- Underlying order filter on $A$. -/
  toPFilter : Order.PFilter A
  /-- Primality of the underlying order filter. -/
  isPrime' : toPFilter.IsPrime

namespace Spectrum

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

/-- `SetLike` instance viewing a prime filter in `Spectrum A` as a subset of `A`. -/
instance instSetLike : SetLike (Spectrum A) A where
  coe x := (x.toPFilter : Set A)
  coe_injective x y h := by
    cases x
    cases y
    congr
    exact SetLike.coe_injective h

/-- Partial order on `Spectrum A` given by set-theoretic filter inclusion
(`x ≤ y ↔ ∀ ⦃a⦄, a ∈ x → a ∈ y`). -/
instance instPartialOrder : PartialOrder (Spectrum A) :=
  .ofSetLike (Spectrum A)

/-- Primality typeclass instance for the underlying `Order.PFilter A` of `x : Spectrum A`. -/
instance instIsPrime (x : Spectrum A) : x.toPFilter.IsPrime :=
  x.isPrime'

/-- Inclusion characterization of the partial order on `Spectrum A`. -/
lemma le_iff {x y : Spectrum A} : x ≤ y ↔ ∀ ⦃a : A⦄, a ∈ x → a ∈ y :=
  Iff.rfl

/-- Membership in `x.toPFilter` agrees with `SetLike` membership in `x`. -/
@[simp]
lemma mem_toPFilter {x : Spectrum A} {a : A} : a ∈ x.toPFilter ↔ a ∈ x :=
  Iff.rfl

/-- Membership in a constructed `Spectrum.mk` prime filter. -/
@[simp]
lemma mem_mk {F : Order.PFilter A} {hF : F.IsPrime} {a : A} :
    a ∈ (⟨F, hF⟩ : Spectrum A) ↔ a ∈ F :=
  Iff.rfl

/-- Every prime filter in `Spectrum A` contains the top element `⊤`. -/
@[simp]
lemma top_mem (x : Spectrum A) : (⊤ : A) ∈ x :=
  x.toPFilter.top_mem

/-- No prime filter in `Spectrum A` contains the bottom element `⊥`. -/
@[simp]
lemma bot_notMem (x : Spectrum A) : (⊥ : A) ∉ x :=
  Order.PFilter.isProper_iff_bot_notMem.mp x.isPrime'.isProper

/-- Upward closure of prime filters in `Spectrum A`. -/
lemma mem_of_le {x : Spectrum A} {a b : A} (hab : a ≤ b) (ha : a ∈ x) : b ∈ x :=
  x.toPFilter.mem_of_le hab ha

/-- A binary meet belongs to a prime filter `x` if and only if both factors belong to `x`. -/
@[simp]
lemma inf_mem_iff {x : Spectrum A} {a b : A} : a ⊓ b ∈ x ↔ a ∈ x ∧ b ∈ x :=
  x.toPFilter.inf_mem_iff

/-- A binary join belongs to a prime filter `x` if and only if at least one summand belongs to
`x`. -/
@[simp]
lemma sup_mem_iff {x : Spectrum A} {a b : A} : a ⊔ b ∈ x ↔ a ∈ x ∨ b ∈ x := by
  refine ⟨fun hab ↦ ?_, fun h ↦ h.elim (mem_of_le le_sup_left) (mem_of_le le_sup_right)⟩
  by_contra! hnot
  obtain ⟨ha, hb⟩ := hnot
  obtain ⟨c, hc, hac, hbc⟩ := x.isPrime'.compl_ideal.Directed a ha b hb
  exact hc (x.toPFilter.mem_of_le (sup_le hac hbc) hab)

/-- A `Finset` infimum belongs to `x : Spectrum A` if and only if every indexed factor belongs to
`x`. -/
@[simp]
lemma finsetInf_mem_iff {ι : Type*} {x : Spectrum A} {s : Finset ι} {f : ι → A} :
    s.inf f ∈ x ↔ ∀ i ∈ s, f i ∈ x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [ih]

/-- A `Finset` supremum belongs to `x : Spectrum A` if and only if at least one indexed summand
belongs to `x`. -/
@[simp]
lemma finsetSup_mem_iff {ι : Type*} {x : Spectrum A} {s : Finset ι} {f : ι → A} :
    s.sup f ∈ x ↔ ∃ i ∈ s, f i ∈ x := by
  classical
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih => simp [ih]

end Spectrum

section BasicSetsAndBitopology

variable {A : Type*} [DistribLattice A] [BoundedOrder A]

/-- Positive basic set $\phi_+(a) := \{x \in \mathfrak{P}(A) \mid a \in x\}$ on `Spectrum A`. -/
@[expose] def phiPlus (a : A) : Set (Spectrum A) :=
  {x | a ∈ x}

/-- Negative basic set $\phi_-(a) := \{x \in \mathfrak{P}(A) \mid a \notin x\}$ on
`Spectrum A`. -/
@[expose] def phiMinus (a : A) : Set (Spectrum A) :=
  {x | a ∉ x}

/-- Definitional unfolding of `phiPlus`. -/
lemma phiPlus_def (a : A) : phiPlus a = {x : Spectrum A | a ∈ x} := rfl

/-- Definitional unfolding of `phiMinus`. -/
lemma phiMinus_def (a : A) : phiMinus a = {x : Spectrum A | a ∉ x} := rfl

/-- Membership characterization for `phiPlus`. -/
@[simp, grind =]
lemma mem_phiPlus_iff {a : A} {x : Spectrum A} : x ∈ phiPlus a ↔ a ∈ x :=
  Iff.rfl

/-- Membership characterization for `phiMinus`. -/
@[simp, grind =]
lemma mem_phiMinus_iff {a : A} {x : Spectrum A} : x ∈ phiMinus a ↔ a ∉ x :=
  Iff.rfl

/-- `phiMinus a` is the set-theoretic complement of `phiPlus a`. -/
lemma phiMinus_eq_compl_phiPlus (a : A) : phiMinus a = (phiPlus a)ᶜ :=
  rfl

/-- `phiPlus a` is the set-theoretic complement of `phiMinus a`. -/
lemma phiPlus_eq_compl_phiMinus (a : A) : phiPlus a = (phiMinus a)ᶜ := by
  ext x
  simp

/-- `phiPlus` maps binary meets to intersections:
$\phi_+(a \wedge b) = \phi_+(a) \cap \phi_+(b)$. -/
@[simp]
theorem phiPlus_inf (a b : A) : phiPlus (a ⊓ b) = phiPlus a ∩ phiPlus b := by
  ext x
  simp

/-- `phiPlus` maps binary joins to unions: $\phi_+(a \vee b) = \phi_+(a) \cup \phi_+(b)$. -/
@[simp]
theorem phiPlus_sup (a b : A) : phiPlus (a ⊔ b) = phiPlus a ∪ phiPlus b := by
  ext x
  simp

/-- `phiPlus` maps `⊥` to the empty set: $\phi_+(0) = \emptyset$. -/
@[simp]
theorem phiPlus_bot : phiPlus (⊥ : A) = ∅ := by
  ext x
  simp

/-- `phiPlus` maps `⊤` to the whole spectrum: $\phi_+(1) = \mathfrak{P}(A)$. -/
@[simp]
theorem phiPlus_top : phiPlus (⊤ : A) = Set.univ := by
  ext x
  simp

/-- `phiMinus` turns binary meets into unions: $\phi_-(a \wedge b) = \phi_-(a) \cup \phi_-(b)$. -/
@[simp]
theorem phiMinus_inf (a b : A) : phiMinus (a ⊓ b) = phiMinus a ∪ phiMinus b := by
  ext x
  simp only [mem_phiMinus_iff, Spectrum.inf_mem_iff, Set.mem_union]
  exact not_and_or

/-- `phiMinus` turns binary joins into intersections:
$\phi_-(a \vee b) = \phi_-(a) \cap \phi_-(b)$. -/
@[simp]
theorem phiMinus_sup (a b : A) : phiMinus (a ⊔ b) = phiMinus a ∩ phiMinus b := by
  ext x
  simp [not_or]

/-- `phiMinus` maps `⊥` to the whole spectrum: $\phi_-(0) = \mathfrak{P}(A)$. -/
@[simp]
theorem phiMinus_bot : phiMinus (⊥ : A) = Set.univ := by
  ext x
  simp

/-- `phiMinus` maps `⊤` to the empty set: $\phi_-(1) = \emptyset$. -/
@[simp]
theorem phiMinus_top : phiMinus (⊤ : A) = ∅ := by
  ext x
  simp

/-- If every prime filter containing $a$ also contains $b$, then $a \le b$. -/
theorem le_of_forall_mem_spectrum {a b : A} (h : ∀ x : Spectrum A, a ∈ x → b ∈ x) : a ≤ b := by
  by_contra hab
  have hdisj :
      Disjoint (Order.PFilter.principal a : Set A) (Order.Ideal.principal b : Set A) := by
    rw [Set.disjoint_left]
    intro c hca hcb
    exact hab ((Order.PFilter.mem_principal.mp hca).trans (Order.Ideal.mem_principal.mp hcb))
  obtain ⟨P, hP, haP, hPb⟩ := prime_filter_theorem hdisj
  have ha : a ∈ (⟨P, hP⟩ : Spectrum A) := haP (Order.PFilter.mem_principal.mpr le_rfl)
  have hb : b ∈ P := h ⟨P, hP⟩ ha
  exact Set.disjoint_left.mp hPb hb Order.Ideal.mem_principal_self

/-- The positive Stone map `phiPlus` is injective on any bounded distributive lattice. -/
theorem phiPlus_injective : Function.Injective (phiPlus (A := A)) := by
  intro a b hab
  have hmem : ∀ x : Spectrum A, a ∈ x ↔ b ∈ x := fun x ↦ by
    simpa using Set.ext_iff.mp hab x
  exact le_antisymm (le_of_forall_mem_spectrum fun x hx ↦ (hmem x).mp hx)
    (le_of_forall_mem_spectrum fun x hx ↦ (hmem x).mpr hx)

variable (A) in
/-- First topology $\tau_+(\beta_+)$ on `Spectrum A`, generated by `Set.range phiPlus`. -/
@[expose, instance_reducible]
def spectrumTopPlus : TopologicalSpace (Spectrum A) :=
  TopologicalSpace.generateFrom (Set.range (phiPlus (A := A)))

variable (A) in
/-- Second topology $\tau_-(\beta_-)$ on `Spectrum A`, generated by `Set.range phiMinus`. -/
@[expose, instance_reducible]
def spectrumTopMinus : TopologicalSpace (Spectrum A) :=
  TopologicalSpace.generateFrom (Set.range (phiMinus (A := A)))

variable (A) in
/-- Canonical bitopology $\langle \mathfrak{P}(A); \tau_+(\beta_+), \tau_-(\beta_-) \rangle$ on
the prime filter spectrum of $A$. -/
@[expose] def spectrumBitop : BitopologicalSpace (Spectrum A) :=
  ⟨spectrumTopPlus A, spectrumTopMinus A⟩

variable (A) in
/-- The family $\beta_+ = \{\phi_+(a) \mid a \in A\}$ is a topological basis for
`spectrumTopPlus A`. -/
theorem isTopologicalBasis_phiPlus :
    @TopologicalSpace.IsTopologicalBasis (Spectrum A) (spectrumTopPlus A)
      (Set.range (phiPlus (A := A))) := by
  let _ := spectrumTopPlus A
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x ⟨hxa, hxb⟩
    exact ⟨phiPlus (a ⊓ b), ⟨a ⊓ b, rfl⟩, by simp [hxa, hxb], by simp⟩
  · exact Set.sUnion_eq_univ_iff.mpr fun x ↦ ⟨phiPlus ⊤, ⟨⊤, rfl⟩, by simp⟩

variable (A) in
/-- The family $\beta_- = \{\phi_-(a) \mid a \in A\}$ is a topological basis for
`spectrumTopMinus A`. -/
theorem isTopologicalBasis_phiMinus :
    @TopologicalSpace.IsTopologicalBasis (Spectrum A) (spectrumTopMinus A)
      (Set.range (phiMinus (A := A))) := by
  let _ := spectrumTopMinus A
  refine ⟨?_, ?_, rfl⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ x ⟨hxa, hxb⟩
    exact ⟨phiMinus (a ⊔ b), ⟨a ⊔ b, rfl⟩, by simp [hxa, hxb], by simp⟩
  · exact Set.sUnion_eq_univ_iff.mpr fun x ↦ ⟨phiMinus ⊥, ⟨⊥, rfl⟩, by simp⟩

/-- Every `phiPlus a` is $\tau_+$-open in `spectrumBitop A`. -/
lemma isOpen₁_phiPlus (a : A) : (spectrumBitop A).IsOpen₁ (phiPlus a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- Every `phiMinus a` is $\tau_-$-open in `spectrumBitop A`. -/
lemma isOpen₂_phiMinus (a : A) : (spectrumBitop A).IsOpen₂ (phiMinus a) :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨a, rfl⟩

/-- Every `phiPlus a` is $\tau_-$-closed in `spectrumBitop A`. -/
lemma isClosed₂_phiPlus (a : A) : (spectrumBitop A).IsClosed₂ (phiPlus a) := by
  rw [← isOpen₂_compl_iff, ← phiMinus_eq_compl_phiPlus]
  exact isOpen₂_phiMinus a

/-- Every `phiMinus a` is $\tau_+$-closed in `spectrumBitop A`. -/
lemma isClosed₁_phiMinus (a : A) : (spectrumBitop A).IsClosed₁ (phiMinus a) := by
  rw [← isOpen₁_compl_iff, ← phiPlus_eq_compl_phiMinus]
  exact isOpen₁_phiPlus a

/-- Every `phiPlus a` is $(\tau_+, \delta_-)$-biclopen in `spectrumBitop A`. -/
lemma isBiclopen₁₂_phiPlus (a : A) : (spectrumBitop A).IsBiclopen₁₂ (phiPlus a) :=
  ⟨isOpen₁_phiPlus a, isClosed₂_phiPlus a⟩

/-- Every `phiMinus a` is $(\delta_+, \tau_-)$-biclopen in `spectrumBitop A`. -/
lemma isBiclopen₂₁_phiMinus (a : A) : (spectrumBitop A).IsBiclopen₂₁ (phiMinus a) :=
  ⟨isClosed₁_phiMinus a, isOpen₂_phiMinus a⟩

/-- Specialization order in `spectrumTopPlus A` coincides with prime filter inclusion `x ≤ y`. -/
theorem specLe_spectrumTopPlus_iff {x y : Spectrum A} :
    specLe (spectrumTopPlus A) x y ↔ x ≤ y := by
  rw [specLe_iff_forall_isOpen]
  refine ⟨fun h a hax ↦ h (phiPlus a) (isOpen₁_phiPlus a) hax, fun hxy U hU hxU ↦ ?_⟩
  let _ := spectrumTopPlus A
  obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ := (isTopologicalBasis_phiPlus A).isOpen_iff.mp hU x hxU
  exact haU (hxy hxa)

/-- Specialization order in `spectrumTopMinus A` coincides with dual prime filter inclusion
`y ≤ x`. -/
theorem specLe_spectrumTopMinus_iff {x y : Spectrum A} :
    specLe (spectrumTopMinus A) x y ↔ y ≤ x := by
  rw [specLe_iff_forall_isOpen]
  refine ⟨fun h a hay ↦ ?_, fun hyx V hV hxV ↦ ?_⟩
  · by_contra hax
    exact h (phiMinus a) (isOpen₂_phiMinus a) hax hay
  · let _ := spectrumTopMinus A
    obtain ⟨_, ⟨a, rfl⟩, hxa, haV⟩ := (isTopologicalBasis_phiMinus A).isOpen_iff.mp hV x hxV
    exact haV fun hay ↦ hxa (hyx hay)

variable (A) in
/-- The prime filter bitopology `spectrumBitop A` is pairwise Hausdorff. -/
theorem spectrumBitop_isPairwiseHausdorff : (spectrumBitop A).IsPairwiseHausdorff := by
  intro x y hne
  by_cases hxy : x ≤ y
  · have hyx : ¬ y ≤ x := fun hyx ↦ hne (le_antisymm hxy hyx)
    rw [Spectrum.le_iff] at hyx
    push Not at hyx
    obtain ⟨a, hay, hax⟩ := hyx
    refine ⟨phiPlus a, phiMinus a, isOpen₁_phiPlus a, isOpen₂_phiMinus a, ?_, Or.inr ⟨hay, hax⟩⟩
    rw [phiMinus_eq_compl_phiPlus]
    exact disjoint_compl_right
  · rw [Spectrum.le_iff] at hxy
    push Not at hxy
    obtain ⟨a, hax, hay⟩ := hxy
    refine ⟨phiPlus a, phiMinus a, isOpen₁_phiPlus a, isOpen₂_phiMinus a, ?_, Or.inl ⟨hax, hay⟩⟩
    rw [phiMinus_eq_compl_phiPlus]
    exact disjoint_compl_right

private lemma spectrumBitop_subbasis_compact (P M : Set A)
    (hcov : Set.univ ⊆ (⋃ a ∈ P, phiPlus a) ∪ (⋃ b ∈ M, phiMinus b)) :
    ∃ sP sM : Finset A, (↑sP : Set A) ⊆ P ∧ (↑sM : Set A) ⊆ M ∧
      Set.univ ⊆ (⋃ a ∈ sP, phiPlus a) ∪ (⋃ b ∈ sM, phiMinus b) := by
  have hnot_disj : ¬ Disjoint (pfilterSpan M : Set A) (idealSpan P : Set A) := by
    intro hdisj
    obtain ⟨x₀, hx₀, hMx₀, hPx₀⟩ := prime_filter_theorem hdisj
    let x : Spectrum A := ⟨x₀, hx₀⟩
    rcases hcov (Set.mem_univ x) with hxP | hxM
    · obtain ⟨a, haP, hax⟩ := Set.mem_iUnion₂.mp hxP
      exact Set.disjoint_left.mp hPx₀ hax (subset_idealSpan haP)
    · obtain ⟨b, hbM, hbx⟩ := Set.mem_iUnion₂.mp hxM
      exact hbx (hMx₀ (subset_pfilterSpan hbM))
  obtain ⟨c, hcM, hcP⟩ := Set.not_disjoint_iff.mp hnot_disj
  obtain ⟨sM, hsM, hle_c⟩ := mem_pfilterSpan_iff.mp hcM
  obtain ⟨sP, hsP, hc_le⟩ := mem_idealSpan_iff.mp hcP
  have hle : sM.inf id ≤ sP.sup id := hle_c.trans hc_le
  refine ⟨sP, sM, hsP, hsM, fun x _ ↦ ?_⟩
  by_cases hx : sM.inf id ∈ x
  · obtain ⟨a, ha, hax⟩ := Spectrum.finsetSup_mem_iff.mp (x.mem_of_le hle hx)
    exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, ha, hax⟩)
  · rw [Spectrum.finsetInf_mem_iff] at hx
    push Not at hx
    obtain ⟨b, hb, hbx⟩ := hx
    exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, hb, hbx⟩)

variable (A) in
/-- The prime filter bitopology `spectrumBitop A` is pairwise compact. -/
theorem spectrumBitop_isPairwiseCompact : (spectrumBitop A).IsPairwiseCompact := by
  classical
  intro S hS hScov
  let P : Set A := {a : A | ∃ U ∈ S, (spectrumBitop A).IsOpen₁ U ∧ phiPlus a ⊆ U}
  let M : Set A := {b : A | ∃ V ∈ S, (spectrumBitop A).IsOpen₂ V ∧ phiMinus b ⊆ V}
  have hPMcov : Set.univ ⊆ (⋃ a ∈ P, phiPlus a) ∪ (⋃ b ∈ M, phiMinus b) := by
    intro x _
    obtain ⟨U, hUS, hxU⟩ := hScov (Set.mem_univ x)
    rcases hS U hUS with hU₁ | hU₂
    · let _ := spectrumTopPlus A
      obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ := (isTopologicalBasis_phiPlus A).isOpen_iff.mp hU₁ x hxU
      exact Or.inl (Set.mem_iUnion₂.mpr ⟨a, ⟨U, hUS, hU₁, haU⟩, hxa⟩)
    · let _ := spectrumTopMinus A
      obtain ⟨_, ⟨b, rfl⟩, hxb, hbU⟩ := (isTopologicalBasis_phiMinus A).isOpen_iff.mp hU₂ x hxU
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨b, ⟨U, hUS, hU₂, hbU⟩, hxb⟩)
  obtain ⟨sP, sM, hsP, hsM, hfin_cov⟩ := spectrumBitop_subbasis_compact P M hPMcov
  have hU : ∀ a : sP, ∃ U ∈ S, phiPlus a.1 ⊆ U := fun a ↦
    let ⟨U, hUS, _, haU⟩ := hsP a.2
    ⟨U, hUS, haU⟩
  have hV : ∀ b : sM, ∃ V ∈ S, phiMinus b.1 ⊆ V := fun b ↦
    let ⟨V, hVS, _, hbV⟩ := hsM b.2
    ⟨V, hVS, hbV⟩
  choose fU hfUS hfUsub using hU
  choose fV hfVS hfVsub using hV
  let TP : Set (Set (Spectrum A)) := Set.range fU
  let TM : Set (Set (Spectrum A)) := Set.range fV
  refine ⟨TP ∪ TM, Set.union_subset ?_ ?_, (Set.finite_range fU).union (Set.finite_range fV),
    fun x hx ↦ ?_⟩
  · rintro _ ⟨a, rfl⟩; exact hfUS a
  · rintro _ ⟨b, rfl⟩; exact hfVS b
  · rcases hfin_cov hx with hxP | hxM
    · obtain ⟨a, ha, hxa⟩ := Set.mem_iUnion₂.mp hxP
      exact Set.mem_sUnion.mpr ⟨fU ⟨a, ha⟩, Or.inl ⟨⟨a, ha⟩, rfl⟩, hfUsub ⟨a, ha⟩ hxa⟩
    · obtain ⟨b, hb, hxb⟩ := Set.mem_iUnion₂.mp hxM
      exact Set.mem_sUnion.mpr ⟨fV ⟨b, hb⟩, Or.inr ⟨⟨b, hb⟩, rfl⟩, hfVsub ⟨b, hb⟩ hxb⟩

/-- A subset of `Spectrum A` is $(\tau_+, \delta_-)$-biclopen in `spectrumBitop A` if and only if
it is of the form `phiPlus a` for some `a : A`. -/
theorem isBiclopen₁₂_spectrumBitop_iff {U : Set (Spectrum A)} :
    (spectrumBitop A).IsBiclopen₁₂ U ↔ ∃ a : A, U = phiPlus a := by
  refine ⟨fun hU ↦ ?_, ?_⟩
  · classical
    have hK : (spectrumBitop A).IsCompact₁ U :=
      isCompact₁_of_isClosed₂ (spectrumBitop_isPairwiseCompact A) hU.2
    have hbas : ∀ x : U, ∃ a : A, x.1 ∈ phiPlus a ∧ phiPlus a ⊆ U := fun x ↦ by
      let _ := spectrumTopPlus A
      obtain ⟨_, ⟨a, rfl⟩, hxa, haU⟩ := (isTopologicalBasis_phiPlus A).isOpen_iff.mp hU.1 x.1 x.2
      exact ⟨a, hxa, haU⟩
    choose f hf_mem hf_sub using hbas
    have hcov : U ⊆ ⋃ x : U, phiPlus (f x) := fun y hy ↦
      Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hf_mem ⟨y, hy⟩⟩
    have hfin : ∃ s : Finset U, U ⊆ ⋃ x ∈ s, phiPlus (f x) := by
      let _ := spectrumTopPlus A
      have hK' : IsCompact U := hK
      exact hK'.elim_finite_subcover (fun x : U ↦ phiPlus (f x))
        (fun x ↦ isOpen₁_phiPlus (f x)) hcov
    obtain ⟨s, hs⟩ := hfin
    refine ⟨s.sup f, Set.Subset.antisymm ?_ ?_⟩
    · intro y hy
      obtain ⟨x, hxs, hyx⟩ := Set.mem_iUnion₂.mp (hs hy)
      exact Spectrum.finsetSup_mem_iff.mpr ⟨x, hxs, hyx⟩
    · intro y hy
      obtain ⟨x, _, hyx⟩ := Spectrum.finsetSup_mem_iff.mp hy
      exact hf_sub x hyx
  · rintro ⟨a, rfl⟩
    exact isBiclopen₁₂_phiPlus a

/-- A subset of `Spectrum A` is $(\delta_+, \tau_-)$-biclopen in `spectrumBitop A` if and only if
it is of the form `phiMinus a` for some `a : A`. -/
theorem isBiclopen₂₁_spectrumBitop_iff {V : Set (Spectrum A)} :
    (spectrumBitop A).IsBiclopen₂₁ V ↔ ∃ a : A, V = phiMinus a := by
  rw [← isBiclopen₁₂_compl_iff, isBiclopen₁₂_spectrumBitop_iff]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨a, ?_⟩⟩
  · rw [phiMinus_eq_compl_phiPlus, ← ha, compl_compl]
  · rw [ha, phiMinus_eq_compl_phiPlus, compl_compl]

variable (A) in
/-- The prime filter bitopology `spectrumBitop A` is pairwise zero-dimensional. -/
theorem spectrumBitop_isPairwiseZeroDimensional :
    (spectrumBitop A).IsPairwiseZeroDimensional := by
  have h₁ : {U : Set (Spectrum A) | (spectrumBitop A).IsBiclopen₁₂ U} =
      Set.range (phiPlus (A := A)) := by
    ext U
    simpa [eq_comm] using isBiclopen₁₂_spectrumBitop_iff (A := A) (U := U)
  have h₂ : {V : Set (Spectrum A) | (spectrumBitop A).IsBiclopen₂₁ V} =
      Set.range (phiMinus (A := A)) := by
    ext V
    simpa [eq_comm] using isBiclopen₂₁_spectrumBitop_iff (A := A) (V := V)
  refine ⟨?_, ?_⟩
  · rw [h₁]; exact isTopologicalBasis_phiPlus A
  · rw [h₂]; exact isTopologicalBasis_phiMinus A

variable (A) in
/-- For every bounded distributive lattice $A$, the prime filter spectrum `spectrumBitop A` is a
pairwise Stone space. -/
theorem spectrumBitop_isPairwiseStoneSpace : (spectrumBitop A).IsPairwiseStoneSpace :=
  ⟨spectrumBitop_isPairwiseCompact A, spectrumBitop_isPairwiseZeroDimensional A,
    spectrumBitop_isPairwiseHausdorff A⟩

end BasicSetsAndBitopology

end PrimeSpectrum

/-! ### Involution $g_A$, accessibility $R_A$, Kalman embedding, and $[0, 1]$ counterexample -/

section DeMorganAndModalSpectrum

section DeMorganSpectrum

variable {A : Type*} [InvolutionLattice.DeMorganAlgebra A]

private def spectrumInvPFilter (x : Spectrum A) : Order.PFilter A :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {a : A | InvolutionLattice.inv a ∉ x})
      ⟨⊤, fun h ↦ x.bot_notMem (InvolutionLattice.inv_top (L := A) ▸ h)⟩
      (fun a ha b hb ↦
        ⟨a ⊓ b, fun h ↦ by
          rw [InvolutionLattice.inv_inf, Spectrum.sup_mem_iff] at h
          exact h.elim ha hb, inf_le_left, inf_le_right⟩)
      (fun hab ha hinv ↦ ha (x.mem_of_le (InvolutionLattice.inv_antitone hab) hinv))

private lemma mem_spectrumInvPFilter_iff {x : Spectrum A} {a : A} :
    a ∈ spectrumInvPFilter x ↔ InvolutionLattice.inv a ∉ x :=
  Iff.rfl

private lemma spectrumInvPFilter_isPrime (x : Spectrum A) :
    (spectrumInvPFilter x).IsPrime := by
  rw [Order.PFilter.isPrime_iff]
  refine ⟨fun a b hba ha ↦ ?_, ⟨⊥, ?_⟩, fun a ha b hb ↦ ?_⟩
  · simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_spectrumInvPFilter_iff,
      Classical.not_not] at ha ⊢
    exact x.mem_of_le (InvolutionLattice.inv_antitone hba) ha
  · simp [mem_spectrumInvPFilter_iff, InvolutionLattice.inv_bot]
  · simp only [Set.mem_compl_iff, SetLike.mem_coe, mem_spectrumInvPFilter_iff,
      Classical.not_not] at ha hb
    refine ⟨a ⊔ b, ?_, le_sup_left, le_sup_right⟩
    simp [mem_spectrumInvPFilter_iff, InvolutionLattice.inv_sup, ha, hb]

/-- Canonical involution $g_A : \mathfrak{P}(A) \to \mathfrak{P}(A)$ on the prime filter spectrum
of a De Morgan algebra, given by $g_A(x) = \{a \in A \mid -a \notin x\}$. -/
def spectrumInv (x : Spectrum A) : Spectrum A :=
  ⟨spectrumInvPFilter x, spectrumInvPFilter_isPrime x⟩

/-- Membership characterization for `spectrumInv`: $a \in g_A(x) \iff -a \notin x$. -/
@[simp, grind =]
lemma mem_spectrumInv_iff {x : Spectrum A} {a : A} :
    a ∈ spectrumInv x ↔ InvolutionLattice.inv a ∉ x :=
  Iff.rfl

/-- Applying `spectrumInv` twice returns the original prime filter: $g_A(g_A(x)) = x$. -/
@[simp, grind =]
theorem spectrumInv_spectrumInv (x : Spectrum A) : spectrumInv (spectrumInv x) = x := by
  ext a
  change a ∈ spectrumInv (spectrumInv x) ↔ a ∈ x
  simp [InvolutionLattice.inv_inv]

/-- `spectrumInv` is an involution on `Spectrum A`. -/
theorem spectrumInv_involutive : Function.Involutive (spectrumInv (A := A)) :=
  spectrumInv_spectrumInv

/-- Preimage of `phiPlus a` under `spectrumInv` is `phiMinus (-a)`. -/
@[simp]
theorem preimage_spectrumInv_phiPlus (a : A) :
    spectrumInv ⁻¹' phiPlus a = phiMinus (InvolutionLattice.inv a) := by
  ext x
  simp

/-- Preimage of `phiMinus a` under `spectrumInv` is `phiPlus (-a)`. -/
@[simp]
theorem preimage_spectrumInv_phiMinus (a : A) :
    spectrumInv ⁻¹' phiMinus a = phiPlus (InvolutionLattice.inv a) := by
  ext x
  simp

/-- `spectrumInv` is twist continuous on `spectrumBitop A`. -/
theorem spectrumBitop_twistContinuous_spectrumInv :
    (spectrumBitop A).TwistContinuous (spectrumInv (A := A)) := by
  refine ⟨?_, ?_⟩
  · refine (@continuous_generateFrom_iff (Spectrum A) (Spectrum A) spectrumInv
      (spectrumTopMinus A) (Set.range (phiPlus (A := A)))).mpr ?_
    rintro _ ⟨a, rfl⟩
    rw [preimage_spectrumInv_phiPlus]
    exact isOpen₂_phiMinus (InvolutionLattice.inv a)
  · refine (@continuous_generateFrom_iff (Spectrum A) (Spectrum A) spectrumInv
      (spectrumTopPlus A) (Set.range (phiMinus (A := A)))).mpr ?_
    rintro _ ⟨a, rfl⟩
    rw [preimage_spectrumInv_phiMinus]
    exact isOpen₁_phiPlus (InvolutionLattice.inv a)

variable (A) in
/-- For every De Morgan algebra $A$, `(spectrumBitop A, spectrumInv)` is a pairwise De Morgan
Stone space. -/
theorem spectrum_isPairwiseDeMorganStoneSpace :
    PairwiseDeMorganStoneSpace (spectrumBitop A) spectrumInv where
  isPairwiseStone := spectrumBitop_isPairwiseStoneSpace A
  twistContinuous_g := spectrumBitop_twistContinuous_spectrumInv
  involutive_g := spectrumInv_involutive

/-- Pointwise De Morgan algebra structure on function spaces `I → B` (in particular powers
`I → DeMorganDiamond` of $\mathrm{DM}_4$). -/
scoped instance instPiDeMorganAlgebra {I B : Type*} [InvolutionLattice.DeMorganAlgebra B] :
    InvolutionLattice.DeMorganAlgebra (I → B) where
  __ := (inferInstance : DistribLattice (I → B))
  __ := (inferInstance : BoundedOrder (I → B))
  inv f i := InvolutionLattice.inv (f i)
  inv_antitone _ _ h i := InvolutionLattice.inv_antitone (h i)
  inv_inv f := funext fun i ↦ InvolutionLattice.inv_inv (f i)

/-- Pointwise evaluation of De Morgan involution on `I → B`. -/
private lemma pi_inv_apply {I B : Type*} [InvolutionLattice.DeMorganAlgebra B] (f : I → B) (i : I) :
    InvolutionLattice.inv f i = InvolutionLattice.inv (f i) :=
  rfl

variable (A) in
/-- Kalman's subdirect De Morgan homomorphism from a De Morgan algebra $A$ into the direct power
`Spectrum A → DeMorganDiamond` ($\mathrm{DM}_4^{\mathfrak{P}(A)}$), sending $a \in A$ and
$x \in \mathfrak{P}(A)$ to
$(\llbracket a \in x \rrbracket, \llbracket -a \notin x \rrbracket)$. -/
noncomputable def kalmanHom : DeMorganHom A (Spectrum A → DeMorganDiamond) where
  toFun a x := by
    classical
    exact ⟨decide (a ∈ x), decide (InvolutionLattice.inv a ∉ x)⟩
  map_sup' a b := by
    classical
    funext x
    change (⟨decide (a ⊔ b ∈ x), decide (InvolutionLattice.inv (a ⊔ b) ∉ x)⟩ : DeMorganDiamond) =
      ⟨decide (a ∈ x) || decide (b ∈ x),
        decide (InvolutionLattice.inv a ∉ x) || decide (InvolutionLattice.inv b ∉ x)⟩
    ext
    · simp [Spectrum.sup_mem_iff]
    · rw [InvolutionLattice.inv_sup]
      simp [Spectrum.inf_mem_iff]
  map_inf' a b := by
    classical
    funext x
    change (⟨decide (a ⊓ b ∈ x), decide (InvolutionLattice.inv (a ⊓ b) ∉ x)⟩ : DeMorganDiamond) =
      ⟨decide (a ∈ x) && decide (b ∈ x),
        decide (InvolutionLattice.inv a ∉ x) && decide (InvolutionLattice.inv b ∉ x)⟩
    ext
    · simp [Spectrum.inf_mem_iff]
    · rw [InvolutionLattice.inv_inf]
      simp [Spectrum.sup_mem_iff]
  map_top' := by
    classical
    funext x
    change (⟨decide ((⊤ : A) ∈ x),
        decide (InvolutionLattice.inv (⊤ : A) ∉ x)⟩ : DeMorganDiamond) = ⟨true, true⟩
    simp [InvolutionLattice.inv_top]
  map_bot' := by
    classical
    funext x
    change (⟨decide ((⊥ : A) ∈ x),
        decide (InvolutionLattice.inv (⊥ : A) ∉ x)⟩ : DeMorganDiamond) = ⟨false, false⟩
    simp [InvolutionLattice.inv_bot]
  map_inv' a := by
    classical
    funext x
    change (⟨decide (InvolutionLattice.inv a ∈ x),
        decide (InvolutionLattice.inv (InvolutionLattice.inv a) ∉ x)⟩ : DeMorganDiamond) =
      ⟨!decide (InvolutionLattice.inv a ∉ x), !decide (a ∈ x)⟩
    simp [InvolutionLattice.inv_inv]

/-- First coordinate characterization of `kalmanHom`: `(kalmanHom A a x).fst = true ↔ a ∈ x`. -/
@[simp]
lemma fst_kalmanHom_apply (a : A) (x : Spectrum A) :
    (kalmanHom A a x).fst = true ↔ a ∈ x := by
  classical
  change decide (a ∈ x) = true ↔ a ∈ x
  simp

/-- Second coordinate characterization of `kalmanHom`:
`(kalmanHom A a x).snd = true ↔ InvolutionLattice.inv a ∉ x`. -/
@[simp]
lemma snd_kalmanHom_apply (a : A) (x : Spectrum A) :
    (kalmanHom A a x).snd = true ↔ InvolutionLattice.inv a ∉ x := by
  classical
  change decide (InvolutionLattice.inv a ∉ x) = true ↔ InvolutionLattice.inv a ∉ x
  simp

variable (A) in
/-- Kalman's subdirect representation theorem: every De Morgan algebra $A$ embeds injectively into
a direct power `Spectrum A → DeMorganDiamond` of the four-element algebra $\mathrm{DM}_4$. -/
theorem kalmanHom_injective : Function.Injective (kalmanHom A) := by
  intro a b hab
  refine phiPlus_injective ?_
  ext x
  have hx := congrArg DeMorganDiamond.fst (congrFun hab x)
  simpa [← fst_kalmanHom_apply] using hx

end DeMorganSpectrum

section ModalAndS4Spectrum

/-- Canonical accessibility relation $R_A$ on `Spectrum A` for a modal De Morgan algebra:
$x R_A y \iff \forall a \in x,\, \nabla a \in y$. -/
@[expose] def spectrumRel {A : Type*} [ModalDeMorganAlgebra A] (x y : Spectrum A) : Prop :=
  ∀ ⦃a : A⦄, a ∈ x → ModalDeMorganAlgebra.nabla a ∈ y

/-- Definitional unfolding of `spectrumRel`. -/
lemma spectrumRel_def {A : Type*} [ModalDeMorganAlgebra A] (x y : Spectrum A) :
    spectrumRel x y = (∀ ⦃a : A⦄, a ∈ x → ModalDeMorganAlgebra.nabla a ∈ y) :=
  rfl

/-- Characterization of `spectrumRel x y`. -/
@[simp, grind =]
lemma spectrumRel_iff {A : Type*} [ModalDeMorganAlgebra A] {x y : Spectrum A} :
    spectrumRel x y ↔ ∀ ⦃a : A⦄, a ∈ x → ModalDeMorganAlgebra.nabla a ∈ y :=
  Iff.rfl

private def nablaComplIdeal {A : Type*} [ModalDeMorganAlgebra A] (x : Spectrum A) :
    Order.Ideal A where
  toLowerSet :=
    { carrier := {b : A | ModalDeMorganAlgebra.nabla b ∉ x}
      lower' := fun _ _ hcb hb hc ↦
        hb (x.mem_of_le (ModalDeMorganAlgebra.nabla_mono hcb) hc) }
  nonempty' := ⟨⊥, fun h ↦ x.bot_notMem (ModalDeMorganAlgebra.nabla_bot (A := A) ▸ h)⟩
  directed' b₁ hb₁ b₂ hb₂ :=
    ⟨b₁ ⊔ b₂, fun h ↦ by
      rw [ModalDeMorganAlgebra.nabla_sup, Spectrum.sup_mem_iff] at h
      exact h.elim hb₁ hb₂, le_sup_left, le_sup_right⟩

private lemma phiPlus_nabla_eq_relImage_modal {A : Type*} [ModalDeMorganAlgebra A] (a : A) :
    phiPlus (ModalDeMorganAlgebra.nabla a) = relImage spectrumRel (phiPlus a) := by
  ext x
  simp only [mem_phiPlus_iff, mem_relImage_iff]
  refine ⟨fun hna ↦ ?_, fun ⟨y, hay, hyx⟩ ↦ hyx hay⟩
  have hdisj : Disjoint (Order.PFilter.principal a : Set A) (nablaComplIdeal x : Set A) := by
    rw [Set.disjoint_left]
    intro b hab hbI
    exact hbI (x.mem_of_le (ModalDeMorganAlgebra.nabla_mono (Order.PFilter.mem_principal.mp hab))
      hna)
  obtain ⟨y₀, hy₀, hay₀, hy₀I⟩ := prime_filter_theorem hdisj
  refine ⟨⟨y₀, hy₀⟩, hay₀ (Order.PFilter.mem_principal.mpr le_rfl), fun b hby ↦ ?_⟩
  by_contra hnbx
  exact Set.disjoint_left.mp hy₀I hby hnbx

/-- Relational image identity on the prime filter spectrum of an $\mathbf{S4}$ De Morgan algebra:
$\phi_+(\nabla a) = R_A[\phi_+(a)]$. -/
theorem phiPlus_nabla_eq_relImage {A : Type*} [S4DeMorganAlgebra A] (a : A) :
    phiPlus (ModalDeMorganAlgebra.nabla a) = relImage spectrumRel (phiPlus a) :=
  phiPlus_nabla_eq_relImage_modal a

/-- Reflexivity of `spectrumRel` on the prime filter spectrum of an $\mathbf{S4}$ De Morgan
algebra. -/
theorem spectrumRel_refl {A : Type*} [S4DeMorganAlgebra A] (x : Spectrum A) :
    spectrumRel x x :=
  fun _ ha ↦ x.mem_of_le (S4DeMorganAlgebra.le_nabla _) ha

/-- Transitivity of `spectrumRel` on the prime filter spectrum of an $\mathbf{S4}$ De Morgan
algebra. -/
theorem spectrumRel_trans {A : Type*} [S4DeMorganAlgebra A] {x y z : Spectrum A}
    (hxy : spectrumRel x y) (hyz : spectrumRel y z) : spectrumRel x z := by
  intro a ha
  simpa [S4DeMorganAlgebra.nabla_nabla] using hyz (hxy ha)

/-- For every $\mathbf{S4}$ De Morgan algebra $A$, the bitopological spectrum
`(spectrumBitop A, spectrumInv, spectrumRel)` is a $\mathbf{PS4D}$-space. -/
theorem spectrum_isPS4DSpace (A : Type*) [S4DeMorganAlgebra A] :
    PS4DSpace (spectrumBitop A) spectrumInv spectrumRel where
  toPairwiseDeMorganStoneSpace := spectrum_isPairwiseDeMorganStoneSpace A
  refl_R := ⟨spectrumRel_refl⟩
  trans_R := ⟨fun _ _ _ ↦ spectrumRel_trans⟩
  relImage_biclopen := by
    intro U hU
    obtain ⟨a, rfl⟩ := isBiclopen₁₂_spectrumBitop_iff.mp hU
    rw [← phiPlus_nabla_eq_relImage]
    exact isBiclopen₁₂_phiPlus (ModalDeMorganAlgebra.nabla a)
  sep_not_rel := by
    intro x y hnot
    rw [spectrumRel_iff] at hnot
    push Not at hnot
    obtain ⟨a, hax, hnay⟩ := hnot
    refine ⟨phiPlus a, isBiclopen₁₂_phiPlus a, hax, ?_⟩
    rwa [← phiPlus_nabla_eq_relImage]

end ModalAndS4Spectrum

section UnitIntervalCounterexample

open scoped Papers.arxiv_2608_03679.UnitInterval

private noncomputable def gtHalfPFilter : Order.PFilter unitInterval :=
  Order.IsPFilter.toPFilter <|
    Order.IsPFilter.of_def (F := {a : unitInterval | UnitInterval.half < a})
      ⟨1, show UnitInterval.half < 1 by
        rw [← Subtype.coe_lt_coe, UnitInterval.coe_half]; norm_num⟩
      (fun a (ha : UnitInterval.half < a) b (hb : UnitInterval.half < b) ↦
        ⟨a ⊓ b, show UnitInterval.half < a ⊓ b from lt_inf_iff.mpr ⟨ha, hb⟩,
          inf_le_left, inf_le_right⟩)
      (fun hab (ha : UnitInterval.half < _) ↦
        show UnitInterval.half < _ from lt_of_lt_of_le ha hab)

private lemma mem_gtHalfPFilter_iff {a : unitInterval} :
    a ∈ gtHalfPFilter ↔ UnitInterval.half < a :=
  Iff.rfl

private lemma gtHalfPFilter_isPrime : gtHalfPFilter.IsPrime :=
  Order.PFilter.IsProper.isPrime <|
    Order.PFilter.isProper_iff_bot_notMem.mpr fun h ↦
      not_lt_bot (mem_gtHalfPFilter_iff.mp h)

private noncomputable def geHalfPFilter : Order.PFilter unitInterval :=
  Order.PFilter.principal UnitInterval.half

private lemma mem_geHalfPFilter_iff {a : unitInterval} :
    a ∈ geHalfPFilter ↔ UnitInterval.half ≤ a :=
  Order.PFilter.mem_principal

private lemma geHalfPFilter_isPrime : geHalfPFilter.IsPrime :=
  Order.PFilter.IsProper.isPrime <|
    Order.PFilter.isProper_iff_bot_notMem.mpr fun h ↦
      UnitInterval.half_ne_zero (le_bot_iff.mp (mem_geHalfPFilter_iff.mp h))

/-- Open upper-ray prime filter $\{a \in [0, 1] \mid 1/2 < a\}$ in `Spectrum unitInterval`. -/
noncomputable def gtHalfFilter : Spectrum unitInterval :=
  ⟨gtHalfPFilter, gtHalfPFilter_isPrime⟩

/-- Closed upper-ray prime filter $\{a \in [0, 1] \mid 1/2 \le a\}$ in `Spectrum unitInterval`. -/
noncomputable def geHalfFilter : Spectrum unitInterval :=
  ⟨geHalfPFilter, geHalfPFilter_isPrime⟩

/-- Membership characterization for `gtHalfFilter`. -/
@[simp, grind =]
lemma mem_gtHalfFilter_iff {a : unitInterval} :
    a ∈ gtHalfFilter ↔ (1 / 2 : ℝ) < (a : ℝ) := by
  change a ∈ gtHalfPFilter ↔ (1 / 2 : ℝ) < (a : ℝ)
  rw [mem_gtHalfPFilter_iff, ← Subtype.coe_lt_coe, UnitInterval.coe_half]

/-- Membership characterization for `geHalfFilter`. -/
@[simp, grind =]
lemma mem_geHalfFilter_iff {a : unitInterval} :
    a ∈ geHalfFilter ↔ (1 / 2 : ℝ) ≤ (a : ℝ) := by
  change a ∈ geHalfPFilter ↔ (1 / 2 : ℝ) ≤ (a : ℝ)
  rw [mem_geHalfPFilter_iff, ← Subtype.coe_le_coe, UnitInterval.coe_half]

/-- `gtHalfFilter` is strictly distinct from `geHalfFilter`, witnessed at `UnitInterval.half`. -/
theorem gtHalfFilter_ne_geHalfFilter : gtHalfFilter ≠ geHalfFilter := by
  intro h
  have hmem : UnitInterval.half ∈ gtHalfFilter ↔ UnitInterval.half ∈ geHalfFilter := by
    rw [h]
  simp only [mem_gtHalfFilter_iff, mem_geHalfFilter_iff, UnitInterval.coe_half] at hmem
  linarith [hmem.mpr le_rfl]

/-- `gtHalfFilter` is included in `geHalfFilter` (`gtHalfFilter ≤ geHalfFilter`). -/
theorem gtHalfFilter_le_geHalfFilter : gtHalfFilter ≤ geHalfFilter :=
  fun _ ha ↦ mem_geHalfFilter_iff.mpr (le_of_lt (mem_gtHalfFilter_iff.mp ha))

/-- The prime filter spectrum `spectrumBitop unitInterval` of the $[0, 1]$ $\mathbf{S4}$ De Morgan
algebra is a $\mathbf{PS4D}$-space (in particular Salbany–Bezhanishvili `IsPairwiseHausdorff`),
yet fails the asymmetric `IsStrongPairwiseHausdorff` separation condition. -/
theorem unitInterval_spectrum_not_isStrongPairwiseHausdorff :
    ¬ (spectrumBitop unitInterval).IsStrongPairwiseHausdorff := by
  intro hh
  obtain ⟨U, V, hU, _, hdisj, hxU, hyV⟩ := hh gtHalfFilter_ne_geHalfFilter
  have hspec : specLe (spectrumTopPlus unitInterval) gtHalfFilter geHalfFilter :=
    specLe_spectrumTopPlus_iff.mpr gtHalfFilter_le_geHalfFilter
  have hyU : geHalfFilter ∈ U :=
    (specLe_iff_forall_isOpen (spectrumTopPlus unitInterval) gtHalfFilter geHalfFilter).mp
      hspec U hU hxU
  exact Set.disjoint_left.mp hdisj hyU hyV

/-- On `unitInterval` at $a = 1/2$, `gtHalfFilter` belongs to `phiPlus (nabla half)` while not
belonging to `phiPlus half`. -/
theorem gtHalfFilter_mem_phiPlus_nabla_half_and_notMem_phiPlus_half :
    gtHalfFilter ∈ phiPlus (ModalDeMorganAlgebra.nabla UnitInterval.half) ∧
      gtHalfFilter ∉ phiPlus UnitInterval.half := by
  refine ⟨by rw [mem_phiPlus_iff, UnitInterval.nabla_half]; exact gtHalfFilter.top_mem, ?_⟩
  rw [mem_phiPlus_iff, mem_gtHalfFilter_iff, UnitInterval.coe_half]
  norm_num

end UnitIntervalCounterexample

end DeMorganAndModalSpectrum

/-! ### Dual biclopen algebras and bitopological representation theorems -/

section DualAlgebrasAndRepresentation

/-- Dual De Morgan algebra $\mathcal{A}_0(X) = \tau_1 \cap \delta_2$ of
$(\tau_1, \delta_2)$-biclopen subsets of a pairwise De Morgan Stone space
$(X; g, \tau_1, \tau_2)$, with involution $U^* = \{x \in X \mid g(x) \notin U\}$. -/
@[ext]
structure DualDMAlgebra {X : Type*} (B : BitopologicalSpace X) (g : X → X)
    (hX : PairwiseDeMorganStoneSpace B g) where
  /-- Underlying $(\tau_1, \delta_2)$-biclopen subset of $X$. -/
  toBiclopen : Biclopen₁₂ B

namespace DualDMAlgebra

variable {X : Type*} {B : BitopologicalSpace X} {g : X → X}
  {hX : PairwiseDeMorganStoneSpace B g}

/-- `SetLike` instance viewing an element of `DualDMAlgebra B g hX` as a subset of `X`. -/
instance instSetLike : SetLike (DualDMAlgebra B g hX) X where
  coe U := (U.toBiclopen : Set X)
  coe_injective U V h := by
    cases U
    cases V
    congr
    exact SetLike.coe_injective h

/-- Partial order on `DualDMAlgebra B g hX` ordered by subset inclusion. -/
instance instPartialOrder : PartialOrder (DualDMAlgebra B g hX) :=
  .ofSetLike (DualDMAlgebra B g hX)

/-- Coercion of `U.toBiclopen` agrees with `SetLike` coercion of `U`. -/
@[simp]
lemma coe_toBiclopen (U : DualDMAlgebra B g hX) : (U.toBiclopen : Set X) = (U : Set X) :=
  rfl

/-- Membership in `U.toBiclopen` agrees with membership in `U`. -/
@[simp]
lemma mem_toBiclopen {U : DualDMAlgebra B g hX} {x : X} : x ∈ U.toBiclopen ↔ x ∈ U :=
  Iff.rfl

/-- Coercion of `DualDMAlgebra.mk U` equals `(U : Set X)`. -/
@[simp]
lemma coe_mk (U : Biclopen₁₂ B) : ((⟨U⟩ : DualDMAlgebra B g hX) : Set X) = (U : Set X) :=
  rfl

/-- Membership in `DualDMAlgebra.mk U` agrees with membership in `U`. -/
@[simp]
lemma mem_mk {U : Biclopen₁₂ B} {x : X} : x ∈ (⟨U⟩ : DualDMAlgebra B g hX) ↔ x ∈ U :=
  Iff.rfl

/-- Every element of `DualDMAlgebra B g hX` is $\tau_1$-open. -/
lemma isOpen₁ (U : DualDMAlgebra B g hX) : B.IsOpen₁ (U : Set X) :=
  U.toBiclopen.isOpen₁

/-- Every element of `DualDMAlgebra B g hX` is $\tau_2$-closed. -/
lemma isClosed₂ (U : DualDMAlgebra B g hX) : B.IsClosed₂ (U : Set X) :=
  U.toBiclopen.isClosed₂

/-- Every element of `DualDMAlgebra B g hX` is $(\tau_1, \delta_2)$-biclopen. -/
lemma isBiclopen₁₂ (U : DualDMAlgebra B g hX) : B.IsBiclopen₁₂ (U : Set X) :=
  U.toBiclopen.isBiclopen₁₂

/-- Binary join (`∪`) on `DualDMAlgebra B g hX`. -/
instance instMax : Max (DualDMAlgebra B g hX) where
  max U V := ⟨U.toBiclopen ⊔ V.toBiclopen⟩

/-- Binary meet (`∩`) on `DualDMAlgebra B g hX`. -/
instance instMin : Min (DualDMAlgebra B g hX) where
  min U V := ⟨U.toBiclopen ⊓ V.toBiclopen⟩

/-- Top element (`Set.univ`) of `DualDMAlgebra B g hX`. -/
instance instTop : Top (DualDMAlgebra B g hX) where
  top := ⟨⊤⟩

/-- Bottom element (`∅`) of `DualDMAlgebra B g hX`. -/
instance instBot : Bot (DualDMAlgebra B g hX) where
  bot := ⟨⊥⟩

/-- Distributive lattice structure on `DualDMAlgebra B g hX`. -/
instance instDistribLattice : DistribLattice (DualDMAlgebra B g hX) :=
  SetLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Bounded order structure on `DualDMAlgebra B g hX`. -/
instance instBoundedOrder : BoundedOrder (DualDMAlgebra B g hX) :=
  BoundedOrder.lift ((↑) : _ → Set X) (fun _ _ ↦ id) rfl rfl

/-- `DualDMAlgebra B g hX` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (DualDMAlgebra B g hX) := ⟨⊥⟩

@[simp]
lemma coe_sup (U V : DualDMAlgebra B g hX) :
    ((U ⊔ V : DualDMAlgebra B g hX) : Set X) = ↑U ∪ ↑V := rfl

@[simp]
lemma coe_inf (U V : DualDMAlgebra B g hX) :
    ((U ⊓ V : DualDMAlgebra B g hX) : Set X) = ↑U ∩ ↑V := rfl

@[simp]
lemma coe_top : ((⊤ : DualDMAlgebra B g hX) : Set X) = Set.univ := rfl

@[simp]
lemma coe_bot : ((⊥ : DualDMAlgebra B g hX) : Set X) = ∅ := rfl

@[simp]
lemma mem_sup_iff {U V : DualDMAlgebra B g hX} {x : X} : x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl

@[simp]
lemma mem_inf_iff {U V : DualDMAlgebra B g hX} {x : X} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

@[simp]
lemma mem_top {x : X} : x ∈ (⊤ : DualDMAlgebra B g hX) := trivial

@[simp]
lemma notMem_bot {x : X} : x ∉ (⊥ : DualDMAlgebra B g hX) := False.elim

/-- De Morgan algebra structure on `DualDMAlgebra B g hX` with involution
$U^* = (g^{-1}[U])^c = \{x \in X \mid g(x) \notin U\}$. -/
instance instDeMorganAlgebra : InvolutionLattice.DeMorganAlgebra (DualDMAlgebra B g hX) where
  inv U :=
    let hbic := hX.twistContinuous_g.isBiclopen₁₂_preimage_compl U.isBiclopen₁₂
    ⟨⟨(g ⁻¹' (U : Set X))ᶜ, hbic.1, hbic.2⟩⟩
  inv_antitone _ _ hUV _ hx gxU := hx (hUV gxU)
  inv_inv U := SetLike.ext fun x ↦ by
    change ¬ ¬ g (g x) ∈ U ↔ x ∈ U
    rw [Classical.not_not, hX.involutive_g x]

/-- Carrier set of `InvolutionLattice.inv U` in `DualDMAlgebra B g hX`. -/
@[simp]
lemma coe_inv (U : DualDMAlgebra B g hX) :
    ((InvolutionLattice.inv U : DualDMAlgebra B g hX) : Set X) = (g ⁻¹' (U : Set X))ᶜ :=
  rfl

/-- Membership characterization of `InvolutionLattice.inv U` in `DualDMAlgebra B g hX`. -/
@[simp, grind =]
lemma mem_inv_iff {U : DualDMAlgebra B g hX} {x : X} :
    x ∈ InvolutionLattice.inv U ↔ g x ∉ U :=
  Iff.rfl

end DualDMAlgebra

/-- Dual $\mathbf{S4}$ De Morgan algebra $\mathcal{A}_0(X) = \tau_1 \cap \delta_2$ of
$(\tau_1, \delta_2)$-biclopen subsets of a $\mathbf{PS4D}$-space $(X; g, R, \tau_1, \tau_2)$, with
involution $U^* = \{x \in X \mid g(x) \notin U\}$ and modal closure $\nabla_R U = R[U]$. -/
@[ext]
structure DualS4Algebra {X : Type*} (B : BitopologicalSpace X) (g : X → X) (R : X → X → Prop)
    (hX : PS4DSpace B g R) where
  /-- Underlying $(\tau_1, \delta_2)$-biclopen subset of $X$. -/
  toBiclopen : Biclopen₁₂ B

namespace DualS4Algebra

variable {X : Type*} {B : BitopologicalSpace X} {g : X → X} {R : X → X → Prop}
  {hX : PS4DSpace B g R}

/-- `SetLike` instance viewing an element of `DualS4Algebra B g R hX` as a subset of `X`. -/
instance instSetLike : SetLike (DualS4Algebra B g R hX) X where
  coe U := (U.toBiclopen : Set X)
  coe_injective U V h := by
    cases U
    cases V
    congr
    exact SetLike.coe_injective h

/-- Partial order on `DualS4Algebra B g R hX` ordered by subset inclusion. -/
instance instPartialOrder : PartialOrder (DualS4Algebra B g R hX) :=
  .ofSetLike (DualS4Algebra B g R hX)

/-- Coercion of `U.toBiclopen` agrees with `SetLike` coercion of `U`. -/
@[simp]
lemma coe_toBiclopen (U : DualS4Algebra B g R hX) : (U.toBiclopen : Set X) = (U : Set X) :=
  rfl

/-- Membership in `U.toBiclopen` agrees with membership in `U`. -/
@[simp]
lemma mem_toBiclopen {U : DualS4Algebra B g R hX} {x : X} : x ∈ U.toBiclopen ↔ x ∈ U :=
  Iff.rfl

/-- Coercion of `DualS4Algebra.mk U` equals `(U : Set X)`. -/
@[simp]
lemma coe_mk (U : Biclopen₁₂ B) : ((⟨U⟩ : DualS4Algebra B g R hX) : Set X) = (U : Set X) :=
  rfl

/-- Membership in `DualS4Algebra.mk U` agrees with membership in `U`. -/
@[simp]
lemma mem_mk {U : Biclopen₁₂ B} {x : X} : x ∈ (⟨U⟩ : DualS4Algebra B g R hX) ↔ x ∈ U :=
  Iff.rfl

/-- Every element of `DualS4Algebra B g R hX` is $\tau_1$-open. -/
lemma isOpen₁ (U : DualS4Algebra B g R hX) : B.IsOpen₁ (U : Set X) :=
  U.toBiclopen.isOpen₁

/-- Every element of `DualS4Algebra B g R hX` is $\tau_2$-closed. -/
lemma isClosed₂ (U : DualS4Algebra B g R hX) : B.IsClosed₂ (U : Set X) :=
  U.toBiclopen.isClosed₂

/-- Every element of `DualS4Algebra B g R hX` is $(\tau_1, \delta_2)$-biclopen. -/
lemma isBiclopen₁₂ (U : DualS4Algebra B g R hX) : B.IsBiclopen₁₂ (U : Set X) :=
  U.toBiclopen.isBiclopen₁₂

/-- Binary join (`∪`) on `DualS4Algebra B g R hX`. -/
instance instMax : Max (DualS4Algebra B g R hX) where
  max U V := ⟨U.toBiclopen ⊔ V.toBiclopen⟩

/-- Binary meet (`∩`) on `DualS4Algebra B g R hX`. -/
instance instMin : Min (DualS4Algebra B g R hX) where
  min U V := ⟨U.toBiclopen ⊓ V.toBiclopen⟩

/-- Top element (`Set.univ`) of `DualS4Algebra B g R hX`. -/
instance instTop : Top (DualS4Algebra B g R hX) where
  top := ⟨⊤⟩

/-- Bottom element (`∅`) of `DualS4Algebra B g R hX`. -/
instance instBot : Bot (DualS4Algebra B g R hX) where
  bot := ⟨⊥⟩

/-- Distributive lattice structure on `DualS4Algebra B g R hX`. -/
instance instDistribLattice : DistribLattice (DualS4Algebra B g R hX) :=
  SetLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-- Bounded order structure on `DualS4Algebra B g R hX`. -/
instance instBoundedOrder : BoundedOrder (DualS4Algebra B g R hX) :=
  BoundedOrder.lift ((↑) : _ → Set X) (fun _ _ ↦ id) rfl rfl

/-- `DualS4Algebra B g R hX` is inhabited by `⊥`. -/
instance instInhabited : Inhabited (DualS4Algebra B g R hX) := ⟨⊥⟩

@[simp]
lemma coe_sup (U V : DualS4Algebra B g R hX) :
    ((U ⊔ V : DualS4Algebra B g R hX) : Set X) = ↑U ∪ ↑V := rfl

@[simp]
lemma coe_inf (U V : DualS4Algebra B g R hX) :
    ((U ⊓ V : DualS4Algebra B g R hX) : Set X) = ↑U ∩ ↑V := rfl

@[simp]
lemma coe_top : ((⊤ : DualS4Algebra B g R hX) : Set X) = Set.univ := rfl

@[simp]
lemma coe_bot : ((⊥ : DualS4Algebra B g R hX) : Set X) = ∅ := rfl

@[simp]
lemma mem_sup_iff {U V : DualS4Algebra B g R hX} {x : X} : x ∈ U ⊔ V ↔ x ∈ U ∨ x ∈ V := Iff.rfl

@[simp]
lemma mem_inf_iff {U V : DualS4Algebra B g R hX} {x : X} : x ∈ U ⊓ V ↔ x ∈ U ∧ x ∈ V := Iff.rfl

@[simp]
lemma mem_top {x : X} : x ∈ (⊤ : DualS4Algebra B g R hX) := trivial

@[simp]
lemma notMem_bot {x : X} : x ∉ (⊥ : DualS4Algebra B g R hX) := False.elim

/-- $\mathbf{S4}$ De Morgan algebra structure on `DualS4Algebra B g R hX` with involution
$U^* = \{x \in X \mid g(x) \notin U\}$ and modal closure operator $\nabla_R U = R[U]$. -/
instance instS4DeMorganAlgebra : S4DeMorganAlgebra (DualS4Algebra B g R hX) where
  inv U :=
    let hbic := hX.twistContinuous_g.isBiclopen₁₂_preimage_compl U.isBiclopen₁₂
    ⟨⟨(g ⁻¹' (U : Set X))ᶜ, hbic.1, hbic.2⟩⟩
  inv_antitone _ _ hUV _ hx gxU := hx (hUV gxU)
  inv_inv U := SetLike.ext fun x ↦ by
    change ¬ ¬ g (g x) ∈ U ↔ x ∈ U
    rw [Classical.not_not, hX.involutive_g x]
  nabla U :=
    let hbic := hX.relImage_biclopen U.isBiclopen₁₂
    ⟨⟨relImage R (U : Set X), hbic.1, hbic.2⟩⟩
  nabla_sup U V := SetLike.coe_injective (relImage_union R (U : Set X) (V : Set X))
  nabla_bot := SetLike.coe_injective (relImage_empty R)
  le_nabla U := subset_relImage_of_refl hX.refl_R (U : Set X)
  nabla_nabla U :=
    le_antisymm (relImage_relImage_subset_of_trans hX.trans_R (U : Set X))
      (subset_relImage_of_refl hX.refl_R (relImage R (U : Set X)))

/-- Carrier set of `InvolutionLattice.inv U` in `DualS4Algebra B g R hX`. -/
@[simp]
lemma coe_inv (U : DualS4Algebra B g R hX) :
    ((InvolutionLattice.inv U : DualS4Algebra B g R hX) : Set X) = (g ⁻¹' (U : Set X))ᶜ :=
  rfl

/-- Membership characterization of `InvolutionLattice.inv U` in `DualS4Algebra B g R hX`. -/
@[simp, grind =]
lemma mem_inv_iff {U : DualS4Algebra B g R hX} {x : X} :
    x ∈ InvolutionLattice.inv U ↔ g x ∉ U :=
  Iff.rfl

/-- Carrier set of `ModalDeMorganAlgebra.nabla U` in `DualS4Algebra B g R hX` equals
`relImage R U`. -/
@[simp]
lemma coe_nabla (U : DualS4Algebra B g R hX) :
    ((ModalDeMorganAlgebra.nabla U : DualS4Algebra B g R hX) : Set X) = relImage R (U : Set X) :=
  rfl

/-- Membership characterization of `ModalDeMorganAlgebra.nabla U` in `DualS4Algebra B g R hX`. -/
@[simp, grind =]
lemma mem_nabla_iff {U : DualS4Algebra B g R hX} {x : X} :
    x ∈ ModalDeMorganAlgebra.nabla U ↔ ∃ y ∈ U, R y x :=
  Iff.rfl

end DualS4Algebra

section RepresentationTheorems

/-- Bitopological representation homomorphism $\phi_+ : A \to \mathcal{A}_0(\mathcal{S}_0(A))$
for a De Morgan algebra $A$, sending $a \in A$ to the $(\tau_+, \delta_-)$-biclopen set
`phiPlus a`. -/
def dmRepresentationHom (A : Type*) [InvolutionLattice.DeMorganAlgebra A] :
    DeMorganHom A
      (DualDMAlgebra (spectrumBitop A) spectrumInv
        (spectrum_isPairwiseDeMorganStoneSpace A)) where
  toFun a := ⟨⟨phiPlus a, isOpen₁_phiPlus a, isClosed₂_phiPlus a⟩⟩
  map_sup' a b := SetLike.coe_injective (phiPlus_sup a b)
  map_inf' a b := SetLike.coe_injective (phiPlus_inf a b)
  map_top' := SetLike.coe_injective phiPlus_top
  map_bot' := SetLike.coe_injective phiPlus_bot
  map_inv' a := SetLike.ext fun x ↦ by
    simp [DualDMAlgebra.mem_inv_iff]

/-- Underlying set of `dmRepresentationHom A a` is `phiPlus a`. -/
@[simp]
lemma coe_dmRepresentationHom_apply {A : Type*} [InvolutionLattice.DeMorganAlgebra A] (a : A) :
    ((dmRepresentationHom A a :
        DualDMAlgebra (spectrumBitop A) spectrumInv (spectrum_isPairwiseDeMorganStoneSpace A)) :
      Set (Spectrum A)) = phiPlus a := by
  rfl

/-- Membership characterization for `dmRepresentationHom A a`. -/
@[simp, grind =]
lemma mem_dmRepresentationHom_iff {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    {a : A} {x : Spectrum A} :
    x ∈ dmRepresentationHom A a ↔ a ∈ x := by
  rfl

/-- `dmRepresentationHom A` is a bijection between $A$ and the dual De Morgan algebra
$\mathcal{A}_0(\mathcal{S}_0(A))$. -/
theorem dmRepresentationHom_bijective (A : Type*) [InvolutionLattice.DeMorganAlgebra A] :
    Function.Bijective (dmRepresentationHom A) := by
  refine ⟨fun a b hab ↦ phiPlus_injective (congrArg SetLike.coe hab), fun U ↦ ?_⟩
  obtain ⟨a, ha⟩ := isBiclopen₁₂_spectrumBitop_iff.mp U.isBiclopen₁₂
  exact ⟨a, SetLike.coe_injective ha.symm⟩

/-- Bitopological representation isomorphism $A \simeq \mathcal{A}_0(\mathcal{S}_0(A))$ for any
De Morgan algebra $A$. -/
noncomputable def dmRepresentationEquiv (A : Type*)
    [InvolutionLattice.DeMorganAlgebra A] :
    DeMorganEquiv A
      (DualDMAlgebra (spectrumBitop A) spectrumInv (spectrum_isPairwiseDeMorganStoneSpace A)) :=
  DeMorganEquiv.ofBijective (dmRepresentationHom A) (dmRepresentationHom_bijective A)

/-- Underlying set of `dmRepresentationEquiv A a` is `phiPlus a`. -/
@[simp]
lemma coe_dmRepresentationEquiv_apply {A : Type*} [InvolutionLattice.DeMorganAlgebra A] (a : A) :
    ((dmRepresentationEquiv A a :
        DualDMAlgebra (spectrumBitop A) spectrumInv (spectrum_isPairwiseDeMorganStoneSpace A)) :
      Set (Spectrum A)) = phiPlus a := by
  rfl

/-- Membership characterization for `dmRepresentationEquiv A a`. -/
@[simp, grind =]
lemma mem_dmRepresentationEquiv_iff {A : Type*} [InvolutionLattice.DeMorganAlgebra A]
    {a : A} {x : Spectrum A} :
    x ∈ dmRepresentationEquiv A a ↔ a ∈ x := by
  rfl

/-- Bitopological representation homomorphism $\phi_+ : A \to \mathcal{A}_0(\mathcal{S}_0(A))$
for an $\mathbf{S4}$ De Morgan algebra $A$, sending $a \in A$ to the
$(\tau_+, \delta_-)$-biclopen set `phiPlus a`. -/
def s4RepresentationHom (A : Type*) [S4DeMorganAlgebra A] :
    S4DeMorganHom A
      (DualS4Algebra (spectrumBitop A) spectrumInv spectrumRel (spectrum_isPS4DSpace A)) where
  toDeMorganHom :=
    { toFun := fun a ↦ ⟨⟨phiPlus a, isOpen₁_phiPlus a, isClosed₂_phiPlus a⟩⟩
      map_sup' := fun a b ↦ SetLike.coe_injective (phiPlus_sup a b)
      map_inf' := fun a b ↦ SetLike.coe_injective (phiPlus_inf a b)
      map_top' := SetLike.coe_injective phiPlus_top
      map_bot' := SetLike.coe_injective phiPlus_bot
      map_inv' := fun a ↦ SetLike.ext fun x ↦ by
        simp [DualS4Algebra.mem_inv_iff] }
  map_nabla' a := SetLike.coe_injective (phiPlus_nabla_eq_relImage a)

/-- Underlying set of `s4RepresentationHom A a` is `phiPlus a`. -/
@[simp]
lemma coe_s4RepresentationHom_apply {A : Type*} [S4DeMorganAlgebra A] (a : A) :
    ((s4RepresentationHom A a :
        DualS4Algebra (spectrumBitop A) spectrumInv spectrumRel (spectrum_isPS4DSpace A)) :
      Set (Spectrum A)) = phiPlus a := by
  rfl

/-- Membership characterization for `s4RepresentationHom A a`. -/
@[simp, grind =]
lemma mem_s4RepresentationHom_iff {A : Type*} [S4DeMorganAlgebra A]
    {a : A} {x : Spectrum A} :
    x ∈ s4RepresentationHom A a ↔ a ∈ x := by
  rfl

/-- `s4RepresentationHom A` is a bijection between $A$ and the dual $\mathbf{S4}$ De Morgan
algebra $\mathcal{A}_0(\mathcal{S}_0(A))$. -/
theorem s4RepresentationHom_bijective (A : Type*) [S4DeMorganAlgebra A] :
    Function.Bijective (s4RepresentationHom A) := by
  refine ⟨fun a b hab ↦ phiPlus_injective (congrArg SetLike.coe hab), fun U ↦ ?_⟩
  obtain ⟨a, ha⟩ := isBiclopen₁₂_spectrumBitop_iff.mp U.isBiclopen₁₂
  exact ⟨a, SetLike.coe_injective ha.symm⟩

/-- Bitopological representation isomorphism $A \simeq \mathcal{A}_0(\mathcal{S}_0(A))$ for any
$\mathbf{S4}$ De Morgan algebra $A$. -/
noncomputable def s4RepresentationEquiv (A : Type*) [S4DeMorganAlgebra A] :
    S4DeMorganEquiv A
      (DualS4Algebra (spectrumBitop A) spectrumInv spectrumRel (spectrum_isPS4DSpace A)) :=
  S4DeMorganEquiv.ofBijective (s4RepresentationHom A) (s4RepresentationHom_bijective A)

/-- Underlying set of `s4RepresentationEquiv A a` is `phiPlus a`. -/
@[simp]
lemma coe_s4RepresentationEquiv_apply {A : Type*} [S4DeMorganAlgebra A] (a : A) :
    ((s4RepresentationEquiv A a :
        DualS4Algebra (spectrumBitop A) spectrumInv spectrumRel (spectrum_isPS4DSpace A)) :
      Set (Spectrum A)) = phiPlus a := by
  rfl

/-- Membership characterization for `s4RepresentationEquiv A a`. -/
@[simp, grind =]
lemma mem_s4RepresentationEquiv_iff {A : Type*} [S4DeMorganAlgebra A]
    {a : A} {x : Spectrum A} :
    x ∈ s4RepresentationEquiv A a ↔ a ∈ x := by
  rfl

end RepresentationTheorems

end DualAlgebrasAndRepresentation

/-! ### Empty spectrum of the trivial one-element algebra (`PUnit`) -/

section TrivialOneElementSpectrum

/-- The trivial one-element bounded distributive lattice `PUnit` ($\bot = \top$) has an empty
prime filter spectrum (`IsEmpty (Spectrum PUnit)`), because every prime filter contains $\top$ and
omits $\bot$. -/
theorem isEmpty_spectrum_punit : IsEmpty (Spectrum PUnit) :=
  ⟨fun x ↦ x.bot_notMem (Subsingleton.elim (⊤ : PUnit) (⊥ : PUnit) ▸ x.top_mem)⟩

/-- Consequently, `Spectrum PUnit` is not nonempty, witnessing why `BitopologicalSpace` omits the
informal non-emptiness clause of `main.tex:169` so that Lemma 3.14, Theorem 4.13, and
Theorems 4.11 and 4.16 apply uniformly to the trivial one-element algebra. -/
theorem not_nonempty_spectrum_punit : ¬ Nonempty (Spectrum PUnit) :=
  not_nonempty_iff.mpr isEmpty_spectrum_punit

/-- The empty bitopological spectrum of `PUnit` forms a pairwise De Morgan Stone space. -/
theorem punit_spectrum_isPairwiseDeMorganStoneSpace :
    PairwiseDeMorganStoneSpace (spectrumBitop PUnit) spectrumInv :=
  spectrum_isPairwiseDeMorganStoneSpace PUnit

/-- The empty bitopological spectrum of the trivial one-element $\mathbf{S4}$ De Morgan algebra
`PUnit` forms a $\mathbf{PS4D}$-space. -/
theorem punit_spectrum_isPS4DSpace :
    let _ : S4DeMorganAlgebra PUnit := DeMorganAlgebra.toTrivialS4DeMorganAlgebra PUnit
    PS4DSpace (spectrumBitop PUnit) spectrumInv spectrumRel := by
  let _ : S4DeMorganAlgebra PUnit := DeMorganAlgebra.toTrivialS4DeMorganAlgebra PUnit
  exact spectrum_isPS4DSpace PUnit

end TrivialOneElementSpectrum

end Papers.arxiv_2608_03679
