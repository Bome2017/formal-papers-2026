module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4
formalization) from: David Ramirez, Elvis Cabrera, Jyrko Correa-Morris,
"Structural Redundancy in Subspace Network Coding via Atomic Decompositions",
arXiv:2603.21390, https://arxiv.org/abs/2603.21390. Original paper copyright
(c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See
Papers/arxiv_2603_21390/README.md. -/

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Papers.arxiv_2603_21390.Defs

import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card

/-!
# Characterization and Counting of Minimal Atomic Decompositions

Formalization of the characterization of minimal atomic decompositions and the exact counting theory
for the minimal atomic decomposition count $\mathfrak{N}(S)$:

1. **Characterization of minimal atomic decompositions (`Section 3.2`)**: a finite set of atoms
   $\mathfrak{a}$ is a minimal atomic decomposition of $S$ if and only if every choice of nonzero
   vectors $v_A \in A$ ($A \in \mathfrak{a}$) forms a basis of $S$
   (`isMinAtomicDecomposition_iff_forall_choice_basis`), with induced basis existence
   (`IsMinAtomicDecomposition.exists_choice_basis`), cardinality $\dim_F S$
   (`IsMinAtomicDecomposition.card_eq_finrank`), containment (`IsMinAtomicDecomposition.le_of_mem`),
   construction from unordered bases (`isMinAtomicDecomposition_atomSetOfFinset`,
   `IsUnorderedBasis.atomSetOfFinset_card`), and uniqueness for atoms
   (`isMinAtomicDecomposition_singleton_iff`).
2. **Equivalence with $\mathcal{B}/\!\sim$ and closed-form counting (`Section 3.3`)**: explicit
   bijection `minAtomicEquivQuotientBasis` between minimal atomic decompositions of $S$ and the
   quotient `Quotient (basisAtomSetoid S)`, the quotient cardinality formula
   `minAtomicCount_eq_card_quotient`, unordered-basis counting
   (`factorial_mul_card_unorderedBasis_eq`, `card_unorderedBasis_eq`,
   `card_unorderedBasis_eq_mul_minAtomicCount`), and exact closed-form formulas for
   $\mathfrak{N}(S)$ in $\mathbb{N}$ and $\mathbb{R}$ (`minAtomicCount_eq_card_unorderedBasis_div`,
   `mul_minAtomicCount_eq_prod`, `minAtomicCount_eq_atomicDecompCount`,
   `minAtomicCount_cast_eq_formula`).
3. **Dimension dependence, step recurrence, and isotonicity (`Section 3.3`, `Section 8`,
   `Section 9`)**: dimension invariance (`minAtomicCount_eq_of_finrank_eq`), evaluation for
   dimensions $\le 1$ (`minAtomicCount_eq_one_of_finrank_le_one`), positivity
   (`minAtomicCount_pos`, `atomicDecompCount_pos_of_finiteField`), divisibility and step recurrence
   (`factorial_mul_pow_dvd_prod_of_finiteField`, `mul_atomicDecompCount_eq_prod_of_finiteField`,
   `atomicDecompCount_step_mul_of_finiteField`, `atomicDecompCount_step_mul_sum_of_finiteField`),
   monotonicity and strict monotonicity on $\ge 1$ (`atomicDecompCount_mono_of_finiteField`,
   `atomicDecompCount_lt_succ_of_one_le`, `atomicDecompCount_strictMonoOn_of_finiteField`),
   constructive extension (`exists_injective_minAtomicDecomposition_of_le`), isotonicity
   (`minAtomicCount_mono`), and strict monotonicity for subspaces of dimension $\ge 1$
   (`minAtomicCount_lt_of_lt_of_one_le`).

## Main declarations

- `Papers.arxiv_2603_21390.isMinAtomicDecomposition_iff_forall_choice_basis`,
  `Papers.arxiv_2603_21390.IsMinAtomicDecomposition.exists_choice_basis`,
  `Papers.arxiv_2603_21390.IsMinAtomicDecomposition.card_eq_finrank`,
  `Papers.arxiv_2603_21390.IsMinAtomicDecomposition.le_of_mem`,
  `Papers.arxiv_2603_21390.isMinAtomicDecomposition_atomSetOfFinset`,
  `Papers.arxiv_2603_21390.IsUnorderedBasis.atomSetOfFinset_card`,
  `Papers.arxiv_2603_21390.isMinAtomicDecomposition_singleton_iff`: minimal atomic decomposition
  characterization and basic properties.
- `Papers.arxiv_2603_21390.minAtomicEquivQuotientBasis`,
  `Papers.arxiv_2603_21390.minAtomicEquivQuotientBasis_apply`,
  `Papers.arxiv_2603_21390.minAtomicEquivQuotientBasis_symm_apply`,
  `Papers.arxiv_2603_21390.minAtomicEquivQuotientBasis_apply_eq_iff`,
  `Papers.arxiv_2603_21390.minAtomicCount_eq_card_quotient`,
  `Papers.arxiv_2603_21390.factorial_mul_card_unorderedBasis_eq`,
  `Papers.arxiv_2603_21390.card_unorderedBasis_eq`,
  `Papers.arxiv_2603_21390.card_unorderedBasis_eq_mul_minAtomicCount`,
  `Papers.arxiv_2603_21390.minAtomicCount_eq_card_unorderedBasis_div`,
  `Papers.arxiv_2603_21390.mul_minAtomicCount_eq_prod`,
  `Papers.arxiv_2603_21390.minAtomicCount_eq_atomicDecompCount`,
  `Papers.arxiv_2603_21390.minAtomicCount_cast_eq_formula`:
  quotient bijection and closed-form counting formulas for $\mathfrak{N}(S)$.
- `Papers.arxiv_2603_21390.minAtomicCount_eq_of_finrank_eq`,
  `Papers.arxiv_2603_21390.minAtomicCount_pos`,
  `Papers.arxiv_2603_21390.minAtomicCount_eq_one_of_finrank_le_one`,
  `Papers.arxiv_2603_21390.factorial_mul_pow_dvd_prod_of_finiteField`,
  `Papers.arxiv_2603_21390.mul_atomicDecompCount_eq_prod_of_finiteField`,
  `Papers.arxiv_2603_21390.atomicDecompCount_pos_of_finiteField`,
  `Papers.arxiv_2603_21390.atomicDecompCount_step_mul_of_finiteField`,
  `Papers.arxiv_2603_21390.atomicDecompCount_step_mul_sum_of_finiteField`,
  `Papers.arxiv_2603_21390.atomicDecompCount_mono_of_finiteField`,
  `Papers.arxiv_2603_21390.atomicDecompCount_lt_succ_of_one_le`,
  `Papers.arxiv_2603_21390.atomicDecompCount_strictMonoOn_of_finiteField`,
  `Papers.arxiv_2603_21390.exists_injective_minAtomicDecomposition_of_le`,
  `Papers.arxiv_2603_21390.minAtomicCount_mono`,
  `Papers.arxiv_2603_21390.minAtomicCount_lt_of_lt_of_one_le`: dimension invariance,
  step recurrence,
  positivity, and isotonicity.

## Source correspondence

- `arXiv:2603.21390`:
  - Section 3.2 (lines 212–238): `isMinAtomicDecomposition_iff_forall_choice_basis`,
    `IsMinAtomicDecomposition.exists_choice_basis`, `IsMinAtomicDecomposition.card_eq_finrank`,
    `IsMinAtomicDecomposition.le_of_mem`, `isMinAtomicDecomposition_atomSetOfFinset`,
    `IsUnorderedBasis.atomSetOfFinset_card`, `isMinAtomicDecomposition_singleton_iff`.
  - Section 3.3, Lemma `\label{lem:N-count}` & Counting Theorem (lines 240–287):
    `minAtomicEquivQuotientBasis`, `minAtomicCount_eq_card_quotient`,
    `factorial_mul_card_unorderedBasis_eq`, `card_unorderedBasis_eq`,
    `card_unorderedBasis_eq_mul_minAtomicCount`, `minAtomicCount_eq_card_unorderedBasis_div`,
    `mul_minAtomicCount_eq_prod`, `minAtomicCount_eq_atomicDecompCount`,
    `minAtomicCount_cast_eq_formula`.
  - Section 3.3, Corollary `\label{Isotonic}` (lines 288–293) and Section 8–9 monotonicity:
    `minAtomicCount_eq_of_finrank_eq`, `minAtomicCount_pos`,
    `minAtomicCount_eq_one_of_finrank_le_one`, `factorial_mul_pow_dvd_prod_of_finiteField`,
    `mul_atomicDecompCount_eq_prod_of_finiteField`, `atomicDecompCount_pos_of_finiteField`,
    `atomicDecompCount_step_mul_of_finiteField`, `atomicDecompCount_step_mul_sum_of_finiteField`,
    `atomicDecompCount_mono_of_finiteField`, `atomicDecompCount_lt_succ_of_one_le`,
    `atomicDecompCount_strictMonoOn_of_finiteField`,
    `exists_injective_minAtomicDecomposition_of_le`, `minAtomicCount_mono`,
    `minAtomicCount_lt_of_lt_of_one_le`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_21390

open SubspaceCode

section Characterization

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

private lemma span_singleton_eq_of_isAtom {A : Submodule F V} (hA : IsAtom A) {v : V}
    (hv0 : v ≠ 0) (hvA : v ∈ A) : Submodule.span F {v} = A :=
  (hA.le_iff.mp (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvA))).resolve_left
    (Submodule.span_singleton_eq_bot.not.mpr hv0)

private lemma span_range_choice_eq_sup {𝔞 : Finset (Submodule F V)} (hAtoms : ∀ A ∈ 𝔞, IsAtom A)
    {v : 𝔞 → V} (hv : ∀ A : 𝔞, v A ≠ 0 ∧ v A ∈ A.1) :
    Submodule.span F (Set.range v) = 𝔞.sup id := by
  refine le_antisymm (Submodule.span_le.mpr ?_) (Finset.sup_le fun A hA ↦ ?_)
  · rintro _ ⟨A, rfl⟩
    exact Finset.le_sup (f := id) A.2 (hv A).2
  · let a : 𝔞 := ⟨A, hA⟩
    have hspan : Submodule.span F {v a} = A :=
      span_singleton_eq_of_isAtom (hAtoms A hA) (hv a).1 (hv a).2
    rw [id_eq, ← hspan]
    exact Submodule.span_mono (Set.singleton_subset_iff.mpr (Set.mem_range_self a))

private lemma exists_choice_of_isAtom {𝔞 : Finset (Submodule F V)} (hAtoms : ∀ A ∈ 𝔞, IsAtom A) :
    ∃ v : 𝔞 → V, ∀ A : 𝔞, v A ≠ 0 ∧ v A ∈ A.1 := by
  have hex : ∀ A : 𝔞, ∃ x : V, x ≠ 0 ∧ x ∈ A.1 := fun A ↦ by
    obtain ⟨x, hxA, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (hAtoms A.1 A.2).1
    exact ⟨x, hx0, hxA⟩
  exact ⟨fun A ↦ Classical.choose (hex A), fun A ↦ Classical.choose_spec (hex A)⟩

private lemma injOn_span_singleton_of_linearIndepOn {B : Finset V}
    (hli : LinearIndepOn F id (B : Set V)) :
    Set.InjOn (fun v : V ↦ Submodule.span F {v}) (B : Set V) := by
  intro v₁ hv₁ v₂ hv₂ heq
  by_contra hne
  have hv₁_mem : v₁ ∈ Submodule.span F ((B : Set V) \ {v₁}) := by
    dsimp only at heq
    have hv₁_span : v₁ ∈ Submodule.span F {v₂} := by
      rw [← heq]
      exact Submodule.mem_span_singleton_self v₁
    have hsub : ({v₂} : Set V) ⊆ (B : Set V) \ {v₁} :=
      Set.singleton_subset_iff.mpr ⟨hv₂, fun h ↦ hne (Set.mem_singleton_iff.mp h).symm⟩
    exact Submodule.span_mono hsub hv₁_span
  have hnot := hli.notMem_span hv₁
  simp only [id_eq, Set.image_id'] at hnot
  exact hnot hv₁_mem

private lemma linearIndepOn_image_of_linearIndependent {ι : Type*} [Fintype ι]
    {f : ι → V} (hf : LinearIndependent F f) [DecidableEq V] :
    LinearIndepOn F id ((Finset.univ.image f : Finset V) : Set V) := by
  have hcoe : ((Finset.univ.image f : Finset V) : Set V) = Set.range f := by
    simp [Set.range]
  rw [LinearIndepOn, hcoe]
  have hinj := hf.injective
  let heqv := Equiv.ofBijective (fun i : ι ↦ (⟨f i, Set.mem_range_self i⟩ : Set.range f))
    ⟨fun i₁ i₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, i, hi⟩ ↦ ⟨i, Subtype.ext hi⟩⟩
  have hcomp : ((fun x : Set.range f ↦ id x.1) ∘ heqv) = f := funext fun _ ↦ rfl
  exact (linearIndependent_equiv heqv).mp (by rwa [hcomp])

/-- A finite collection $\mathfrak{a}$ of atoms is a minimal atomic decomposition of a subspace
$S$ if and only if every selection of nonzero vectors $v_A \in A$ ($A \in \mathfrak{a}$) is
linearly independent over $F$ and spans $S$. -/
theorem isMinAtomicDecomposition_iff_forall_choice_basis
    {𝔞 : Finset (Submodule F V)} {S : Submodule F V} (hAtoms : ∀ A ∈ 𝔞, IsAtom A) :
    IsMinAtomicDecomposition 𝔞 S ↔
      ∀ (v : 𝔞 → V), (∀ A : 𝔞, v A ≠ 0 ∧ v A ∈ A.1) →
        LinearIndependent F v ∧ Submodule.span F (Set.range v) = S := by
  classical
  rw [isMinAtomicDecomposition_iff]
  constructor
  · rintro ⟨hdec, hmin⟩ v hv
    have hdec_prop := isAtomicDecomposition_iff.mp hdec
    refine ⟨?_, (span_range_choice_eq_sup hAtoms hv).trans hdec_prop.2⟩
    rw [linearIndependent_iff_notMem_span]
    intro A₀ hmem
    have hsub_span : Submodule.span F (v '' (Set.univ \ {A₀})) ≤ (𝔞.erase A₀.1).sup id := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨B, hB, rfl⟩
      have hBne : B ≠ A₀ := fun h ↦ hB.2 (Set.mem_singleton_iff.mpr h)
      have hBmem : B.1 ∈ 𝔞.erase A₀.1 := Finset.mem_erase.mpr ⟨Subtype.coe_ne_coe.mpr hBne, B.2⟩
      exact Finset.le_sup (f := id) hBmem (hv B).2
    have hvA₀_mem : v A₀ ∈ (𝔞.erase A₀.1).sup id := hsub_span hmem
    have hA₀_le : A₀.1 ≤ (𝔞.erase A₀.1).sup id := by
      nth_rw 1 [← span_singleton_eq_of_isAtom (hAtoms A₀.1 A₀.2) (hv A₀).1 (hv A₀).2]
      exact Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hvA₀_mem)
    have hsup_eq : (𝔞.erase A₀.1).sup id = S := by
      rw [← hdec_prop.2]
      conv_rhs => rw [← Finset.insert_erase A₀.2]
      rw [Finset.sup_insert, id_eq, sup_eq_right.mpr hA₀_le]
    have hsub_dec : IsAtomicDecomposition (𝔞.erase A₀.1) S :=
      isAtomicDecomposition_iff.mpr
        ⟨fun B hB ↦ hAtoms B (Finset.erase_subset _ _ hB), hsup_eq⟩
    exact hmin (𝔞.erase A₀.1) (Finset.erase_ssubset A₀.2) hsub_dec
  · intro hall
    obtain ⟨v₀, hv₀⟩ := exists_choice_of_isAtom hAtoms
    obtain ⟨hv₀_li, hv₀_span⟩ := hall v₀ hv₀
    have hsup : 𝔞.sup id = S := (span_range_choice_eq_sup hAtoms hv₀).symm.trans hv₀_span
    refine ⟨isAtomicDecomposition_iff.mpr ⟨hAtoms, hsup⟩, fun 𝔟 h𝔟 h𝔟dec ↦ ?_⟩
    obtain ⟨A₀, hA₀_mem, hA₀_not⟩ := Finset.exists_of_ssubset h𝔟
    let a₀ : 𝔞 := ⟨A₀, hA₀_mem⟩
    have h𝔟_sup : 𝔟.sup id = S := (isAtomicDecomposition_iff.mp h𝔟dec).2
    have hle_span : 𝔟.sup id ≤ Submodule.span F (v₀ '' (Set.univ \ {a₀})) := by
      refine Finset.sup_le fun B hB ↦ ?_
      have hBa : B ∈ 𝔞 := h𝔟.subset hB
      let b : 𝔞 := ⟨B, hBa⟩
      have hba₀ : b ≠ a₀ := fun h ↦ by
        have heq : B = A₀ := congrArg Subtype.val h
        exact hA₀_not (heq ▸ hB)
      have hb_mem : v₀ b ∈ v₀ '' (Set.univ \ {a₀}) :=
        ⟨b, ⟨Set.mem_univ b, Set.mem_singleton_iff.not.mpr hba₀⟩, rfl⟩
      rw [id_eq, ← span_singleton_eq_of_isAtom (hAtoms B hBa) (hv₀ b).1 (hv₀ b).2,
        Submodule.span_le]
      exact Set.singleton_subset_iff.mpr (Submodule.subset_span hb_mem)
    have hv₀_mem : v₀ a₀ ∈ Submodule.span F (v₀ '' (Set.univ \ {a₀})) := by
      apply hle_span
      rw [h𝔟_sup, ← hsup]
      exact Finset.le_sup (f := id) hA₀_mem (hv₀ a₀).2
    exact (linearIndependent_iff_notMem_span.mp hv₀_li a₀) hv₀_mem

/-- Every minimal atomic decomposition of $S$ admits a choice of nonzero vectors from its atoms
forming an $F$-basis of $S$. -/
theorem IsMinAtomicDecomposition.exists_choice_basis
    {𝔞 : Finset (Submodule F V)} {S : Submodule F V} (h : IsMinAtomicDecomposition 𝔞 S) :
    ∃ v : 𝔞 → V, (∀ A : 𝔞, v A ≠ 0 ∧ v A ∈ A.1) ∧
      LinearIndependent F v ∧ Submodule.span F (Set.range v) = S := by
  have hAtoms : ∀ A ∈ 𝔞, IsAtom A := h.isAtomicDecomposition.1
  obtain ⟨v, hv⟩ := exists_choice_of_isAtom hAtoms
  exact ⟨v, hv, (isMinAtomicDecomposition_iff_forall_choice_basis hAtoms).mp h v hv⟩

/-- The cardinality of any minimal atomic decomposition of $S$ equals $\dim_F S$. -/
theorem IsMinAtomicDecomposition.card_eq_finrank
    {𝔞 : Finset (Submodule F V)} {S : Submodule F V} (h : IsMinAtomicDecomposition 𝔞 S) :
    𝔞.card = Module.finrank F S := by
  obtain ⟨v, _, hli, hspan⟩ := h.exists_choice_basis
  rw [← hspan, finrank_span_eq_card hli, Fintype.card_coe]

/-- Every atom in a minimal atomic decomposition of $S$ is a subspace of $S$. -/
theorem IsMinAtomicDecomposition.le_of_mem
    {𝔞 : Finset (Submodule F V)} {S A : Submodule F V}
    (h : IsMinAtomicDecomposition 𝔞 S) (hA : A ∈ 𝔞) : A ≤ S :=
  h.isAtomicDecomposition.le_of_mem hA

/-- The atom set `atomSetOfFinset B` associated with an unordered basis `B` of `S` is a minimal
atomic decomposition of `S`. -/
theorem isMinAtomicDecomposition_atomSetOfFinset {B : Finset V} {S : Submodule F V}
    (hB : IsUnorderedBasis B S) :
    IsMinAtomicDecomposition (atomSetOfFinset (F := F) B) S := by
  have hAtoms : ∀ A ∈ atomSetOfFinset (F := F) B, IsAtom A := by
    intro A hA
    obtain ⟨v, hvB, rfl⟩ := mem_atomSetOfFinset.mp hA
    exact isAtom_submodule_iff_finrank_eq_one.mpr
      (finrank_span_singleton (hB.ne_zero_of_mem hvB))
  rw [isMinAtomicDecomposition_iff_forall_choice_basis hAtoms]
  intro w hw
  let φ : B → atomSetOfFinset (F := F) B :=
    fun v ↦ ⟨Submodule.span F {v.1}, mem_atomSetOfFinset.mpr ⟨v.1, v.2, rfl⟩⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun v₁ v₂ h ↦ ?_, fun A ↦ ?_⟩
    · have heq : Submodule.span F {v₁.1} = Submodule.span F {v₂.1} := congrArg Subtype.val h
      exact Subtype.ext (injOn_span_singleton_of_linearIndepOn hB.1 v₁.2 v₂.2 heq)
    · obtain ⟨v, hvB, hvspan⟩ := mem_atomSetOfFinset.mp A.2
      exact ⟨⟨v, hvB⟩, Subtype.ext hvspan⟩
  let e : B ≃ atomSetOfFinset (F := F) B := Equiv.ofBijective φ hφ_bij
  have hcoef : ∀ v : B, ∃ u : Fˣ, (u : F) • v.1 = w (φ v) := by
    intro v
    have hw_mem : w (φ v) ∈ Submodule.span F {v.1} := (hw (φ v)).2
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hw_mem
    have hc0 : c ≠ 0 := by
      rintro rfl
      rw [zero_smul] at hc
      exact (hw (φ v)).1 hc.symm
    exact ⟨Units.mk0 c hc0, hc⟩
  let u : B → Fˣ := fun v ↦ Classical.choose (hcoef v)
  have hu : ∀ v : B, (u v : F) • v.1 = w (φ v) := fun v ↦ Classical.choose_spec (hcoef v)
  have hli_B : LinearIndependent F (fun v : B ↦ v.1) := (isUnorderedBasis_iff.mp hB).1
  have hli_smul : LinearIndependent F (fun v : B ↦ w (φ v)) := by
    have heq_fn : (fun v : B ↦ w (φ v)) = (u • fun v : B ↦ v.1) := funext fun v ↦ (hu v).symm
    rw [heq_fn]
    exact hli_B.units_smul u
  have hli_w : LinearIndependent F w := by
    have hcomp := (linearIndependent_equiv e).mp hli_smul
    simpa [Function.comp_def, e] using hcomp
  have hspan_w : Submodule.span F (Set.range w) = S := by
    rw [← (isUnorderedBasis_iff.mp hB).2]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨A, rfl⟩
      obtain ⟨v, hv⟩ := e.surjective A
      have hv' : w (φ v) = w A := congrArg w hv
      rw [← hv', ← hu v]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_coe.mpr v.2))
    · intro x hx
      let v : B := ⟨x, Finset.mem_coe.mp hx⟩
      have hx_eq : x = (u v : F)⁻¹ • w (φ v) := by
        rw [← hu v, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul]
      rw [hx_eq]
      exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self (φ v)))
  exact ⟨hli_w, hspan_w⟩

/-- The atom set `atomSetOfFinset B` of an unordered basis `B` has the same cardinality as `B`. -/
theorem IsUnorderedBasis.atomSetOfFinset_card {B : Finset V} {S : Submodule F V}
    (hB : IsUnorderedBasis B S) :
    (atomSetOfFinset (F := F) B).card = B.card := by
  rw [atomSetOfFinset_def]
  exact Finset.card_image_of_injOn (injOn_span_singleton_of_linearIndepOn hB.1)

/-- For an atom `S`, the singleton `{S}` is its unique minimal atomic decomposition. -/
theorem isMinAtomicDecomposition_singleton_iff {𝔞 : Finset (Submodule F V)} {S : Submodule F V}
    (hS : IsAtom S) :
    IsMinAtomicDecomposition 𝔞 S ↔ 𝔞 = {S} := by
  classical
  constructor
  · intro hmin
    have hcard : 𝔞.card = 1 :=
      hmin.card_eq_finrank.trans (isAtom_submodule_iff_finrank_eq_one.mp hS)
    obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp hcard
    have hsup : ({A} : Finset (Submodule F V)).sup id = S :=
      (isAtomicDecomposition_iff.mp hmin.isAtomicDecomposition).2
    rw [Finset.sup_singleton, id_eq] at hsup
    rw [hsup]
  · rintro rfl
    rw [isMinAtomicDecomposition_iff]
    refine ⟨isAtomicDecomposition_iff.mpr ⟨fun A hA ↦ ?_, by simp⟩, fun 𝔟 h𝔟 hdec ↦ ?_⟩
    · rwa [Finset.mem_singleton.mp hA]
    · have h𝔟_empty : 𝔟 = ∅ := Finset.ssubset_singleton_iff.mp h𝔟
      rw [h𝔟_empty, isAtomicDecomposition_empty_iff] at hdec
      exact hS.1 hdec

end Characterization

section QuotientEquivalence

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V]

private lemma isUnorderedBasis_image_of_choice {𝔞 : Finset (Submodule F V)} {S : Submodule F V}
    (hAtoms : ∀ A ∈ 𝔞, IsAtom A) {v : 𝔞 → V} (hv : ∀ A : 𝔞, v A ≠ 0 ∧ v A ∈ A.1)
    (hli : LinearIndependent F v) (hspan : Submodule.span F (Set.range v) = S)
    [DecidableEq V] :
    IsUnorderedBasis (Finset.univ.image v) S ∧
      atomSetOfFinset (F := F) (Finset.univ.image v) = 𝔞 := by
  have hcoe : ((Finset.univ.image v : Finset V) : Set V) = Set.range v := by
    simp [Set.range]
  have hB : IsUnorderedBasis (Finset.univ.image v) S :=
    isUnorderedBasis_iff.mpr ⟨linearIndepOn_image_of_linearIndependent hli, by rw [hcoe, hspan]⟩
  have hatom : atomSetOfFinset (F := F) (Finset.univ.image v) = 𝔞 := by
    ext A
    rw [mem_atomSetOfFinset]
    constructor
    · rintro ⟨x, hx, rfl⟩
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hx
      rw [span_singleton_eq_of_isAtom (hAtoms a.1 a.2) (hv a).1 (hv a).2]
      exact a.2
    · intro hA
      let a : 𝔞 := ⟨A, hA⟩
      refine ⟨v a, Finset.mem_image_of_mem v (Finset.mem_univ a), ?_⟩
      exact span_singleton_eq_of_isAtom (hAtoms A hA) (hv a).1 (hv a).2
  exact ⟨hB, hatom⟩

/-- Canonical equivalence between the minimal atomic decompositions of a subspace `S` and the
quotient `Quotient (basisAtomSetoid S)` of unordered bases modulo atom-set equivalence. -/
noncomputable def minAtomicEquivQuotientBasis (S : Submodule F V) :
    {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S} ≃
      Quotient (basisAtomSetoid (F := F) S) where
  toFun 𝔞 :=
    let hex := 𝔞.2.exists_choice_basis
    let v := Classical.choose hex
    have hv := Classical.choose_spec hex
    let B : Finset V := @Finset.image _ _ (Classical.decEq V) v Finset.univ
    have hcoe : (B : Set V) = Set.range v := by
      ext x
      simp [B]
    have hli_on : LinearIndepOn F id (B : Set V) := by
      rw [LinearIndepOn, hcoe]
      have hinj := hv.2.1.injective
      let heqv := Equiv.ofBijective (fun A : 𝔞.1 ↦ (⟨v A, Set.mem_range_self A⟩ : Set.range v))
        ⟨fun a₁ a₂ h ↦ hinj (congrArg Subtype.val h), fun ⟨y, A, hy⟩ ↦ ⟨A, Subtype.ext hy⟩⟩
      have hcomp : ((fun x : Set.range v ↦ id x.1) ∘ heqv) = v := funext fun _ ↦ rfl
      exact (linearIndependent_equiv heqv).mp (by rw [hcomp]; exact hv.2.1)
    have hB : IsUnorderedBasis B S := isUnorderedBasis_iff.mpr ⟨hli_on, by rw [hcoe, hv.2.2]⟩
    Quotient.mk (basisAtomSetoid S) ⟨B, hB⟩
  invFun := Quotient.lift
    (fun B ↦ ⟨atomSetOfFinset (F := F) B.1, isMinAtomicDecomposition_atomSetOfFinset B.2⟩)
    (fun _ _ h ↦ Subtype.ext (basisAtomSetoid_iff.mp h))
  left_inv 𝔞 := by
    classical
    apply Subtype.ext
    dsimp only
    rw [Quotient.lift_mk]
    let v := Classical.choose 𝔞.2.exists_choice_basis
    have hv := Classical.choose_spec 𝔞.2.exists_choice_basis
    have heq : @Finset.image _ _ (Classical.decEq V) v Finset.univ = Finset.univ.image v := by
      ext x
      simp
    change atomSetOfFinset (F := F) (@Finset.image _ _ (Classical.decEq V) v Finset.univ) = 𝔞.1
    rw [heq]
    exact (isUnorderedBasis_image_of_choice 𝔞.2.isAtomicDecomposition.1 hv.1 hv.2.1 hv.2.2).2
  right_inv q := by
    classical
    refine Quotient.inductionOn q fun B ↦ ?_
    apply Quotient.sound
    change (basisAtomSetoid (F := F) S).r _ B
    rw [basisAtomSetoid_iff]
    dsimp only
    rw [Quotient.lift_mk]
    let 𝔞 : {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S} :=
      ⟨atomSetOfFinset (F := F) B.1, isMinAtomicDecomposition_atomSetOfFinset B.2⟩
    let v := Classical.choose 𝔞.2.exists_choice_basis
    have hv := Classical.choose_spec 𝔞.2.exists_choice_basis
    have heq : @Finset.image _ _ (Classical.decEq V) v Finset.univ = Finset.univ.image v := by
      ext x
      simp
    change atomSetOfFinset (F := F) (@Finset.image _ _ (Classical.decEq V) v Finset.univ) = _
    rw [heq]
    exact (isUnorderedBasis_image_of_choice 𝔞.2.isAtomicDecomposition.1 hv.1 hv.2.1 hv.2.2).2

/-- Applying `(minAtomicEquivQuotientBasis S).symm` to an equivalence class `⟦B⟧` yields the atom
set `atomSetOfFinset B.1`. -/
@[simp, grind =]
theorem minAtomicEquivQuotientBasis_symm_apply (S : Submodule F V)
    (B : {B : Finset V // IsUnorderedBasis B S}) :
    (minAtomicEquivQuotientBasis (F := F) S).symm (Quotient.mk (basisAtomSetoid S) B) =
      ⟨atomSetOfFinset (F := F) B.1, isMinAtomicDecomposition_atomSetOfFinset B.2⟩ := rfl

/-- Applying `minAtomicEquivQuotientBasis S` to the atom set of an unordered basis `B` returns its
quotient class `⟦B⟧`. -/
@[simp, grind =]
theorem minAtomicEquivQuotientBasis_apply (S : Submodule F V)
    (B : {B : Finset V // IsUnorderedBasis B S}) :
    minAtomicEquivQuotientBasis (F := F) S
        ⟨atomSetOfFinset (F := F) B.1, isMinAtomicDecomposition_atomSetOfFinset B.2⟩ =
      Quotient.mk (basisAtomSetoid S) B :=
  (minAtomicEquivQuotientBasis (F := F) S).apply_symm_apply
    (Quotient.mk (basisAtomSetoid S) B)

/-- Equivalence criterion for `minAtomicEquivQuotientBasis S 𝔞 = Quotient.mk (basisAtomSetoid S) B`
in terms of `atomSetOfFinset B.1 = 𝔞.1`. -/
theorem minAtomicEquivQuotientBasis_apply_eq_iff (S : Submodule F V)
    (𝔞 : {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S})
    (B : {B : Finset V // IsUnorderedBasis B S}) :
    minAtomicEquivQuotientBasis (F := F) S 𝔞 = Quotient.mk (basisAtomSetoid S) B ↔
      atomSetOfFinset (F := F) B.1 = 𝔞.1 := by
  constructor
  · intro h
    have h' := congrArg (minAtomicEquivQuotientBasis (F := F) S).symm h
    rw [Equiv.symm_apply_apply, minAtomicEquivQuotientBasis_symm_apply] at h'
    exact congrArg Subtype.val h'.symm
  · intro h
    have h' : 𝔞 = ⟨atomSetOfFinset (F := F) B.1, isMinAtomicDecomposition_atomSetOfFinset B.2⟩ :=
      Subtype.ext h.symm
    rw [h', minAtomicEquivQuotientBasis_apply]

/-- The minimal atomic decomposition count $\mathfrak{N}(S)$ equals the cardinality of the
quotient $\mathcal{B}/\!\sim$ of unordered bases of $S$. -/
theorem minAtomicCount_eq_card_quotient (S : Submodule F V) :
    minAtomicCount S = Nat.card (Quotient (basisAtomSetoid (F := F) S)) := by
  rw [minAtomicCount_def, Nat.card_congr (minAtomicEquivQuotientBasis (F := F) S)]

end QuotientEquivalence

section CountingFormulas

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

omit [Finite F] [FiniteDimensional F V] in
private lemma sigma_unorderedBasis_perm_ext {S : Submodule F V} {n : ℕ}
    {B₁ B₂ : {B : Finset V // IsUnorderedBasis B S}}
    (e₁ : Fin n ≃ B₁.1) (e₂ : Fin n ≃ B₂.1)
    (hB : B₁ = B₂) (hval : ∀ i : Fin n, (e₁ i).1 = (e₂ i).1) :
    (⟨B₁, e₁⟩ : Σ B : {B : Finset V // IsUnorderedBasis B S}, (Fin n ≃ B.1)) = ⟨B₂, e₂⟩ := by
  subst hB
  congr 1
  ext i
  exact hval i

private noncomputable def linearIndependentEquivSigmaUnorderedBasis (S : Submodule F V)
    [DecidableEq V] :
    {f : Fin (Module.finrank F S) → S // LinearIndependent F f} ≃
      Σ B : {B : Finset V // IsUnorderedBasis B S}, (Fin (Module.finrank F S) ≃ B.1) where
  toFun f :=
    let g : Fin (Module.finrank F S) → V := fun i ↦ (f.1 i).1
    have hg : LinearIndependent F g :=
      f.2.map' S.subtype (LinearMap.ker_eq_bot.mpr S.injective_subtype)
    let B : Finset V := Finset.univ.image g
    have hcoe : (B : Set V) = Set.range g := by simp [B, Set.range]
    have hspan_S : Submodule.span F (Set.range f.1) = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      rw [finrank_span_eq_card f.2, Fintype.card_fin]
    have hspan_V : Submodule.span F (B : Set V) = S := by
      rw [hcoe]
      change Submodule.span F (Set.range (S.subtype ∘ f.1)) = S
      rw [Set.range_comp, ← Submodule.map_span, hspan_S, Submodule.map_top, Submodule.range_subtype]
    have hB : IsUnorderedBasis B S :=
      isUnorderedBasis_iff.mpr ⟨linearIndepOn_image_of_linearIndependent hg, hspan_V⟩
    let φ : Fin (Module.finrank F S) → B :=
      fun i ↦ ⟨g i, Finset.mem_image_of_mem g (Finset.mem_univ i)⟩
    have hφ_bij : Function.Bijective φ :=
      ⟨fun i₁ i₂ h ↦ hg.injective (by simpa [φ, g] using congrArg Subtype.val h),
        fun ⟨_, hy⟩ ↦ by
          obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
          exact ⟨i, Subtype.ext hi⟩⟩
    ⟨⟨B, hB⟩, Equiv.ofBijective φ hφ_bij⟩
  invFun := fun ⟨⟨B, hB⟩, e⟩ ↦
    let f : Fin (Module.finrank F S) → S := fun i ↦
      ⟨(e i).1, hB.2.le (Submodule.subset_span (Finset.mem_coe.mpr (e i).2))⟩
    have hf : LinearIndependent F f := by
      have hli_B : LinearIndependent F (fun b : B ↦ b.1) := (isUnorderedBasis_iff.mp hB).1
      have hcomp : LinearIndependent F (S.subtype ∘ f) := by
        simpa [Function.comp_def, f] using (linearIndependent_equiv e).mpr hli_B
      exact LinearIndependent.of_comp S.subtype hcomp
    ⟨f, hf⟩
  left_inv f := by
    ext i
    rfl
  right_inv p := by
    rcases p with ⟨⟨B, hB⟩, e⟩
    have himg : Finset.univ.image (fun i : Fin (Module.finrank F S) ↦ (e i).1) = B := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (e i).2
      · intro hx
        obtain ⟨i, hi⟩ := e.surjective ⟨x, hx⟩
        exact ⟨i, congrArg Subtype.val hi⟩
    exact sigma_unorderedBasis_perm_ext _ e (Subtype.ext himg) fun _ ↦ rfl

/-- The number of ordered bases of $S$ equals $(\dim_F S)! \cdot |\mathcal{B}|$, so
$n!\,|\mathcal{B}| = \prod_{i=0}^{n-1}(q^n - q^i)$ where $q = |F|$ and $n = \dim_F S$. -/
theorem factorial_mul_card_unorderedBasis_eq (S : Submodule F V) :
    let q := Nat.card F
    let n := Module.finrank F S
    n.factorial * Nat.card {B : Finset V // IsUnorderedBasis B S} =
      ∏ i ∈ Finset.range n, (q ^ n - q ^ i) := by
  classical
  have hfin_S : Finite S := Module.finite_of_finite F
  have hfin_V : Finite V := Module.finite_of_finite F
  cases nonempty_fintype F
  cases nonempty_fintype V
  let n := Module.finrank F S
  have hcard_li : Nat.card {f : Fin n → S // LinearIndependent F f} =
      ∏ i ∈ Finset.range n, (Nat.card F ^ n - Nat.card F ^ i) := by
    rw [card_linearIndependent (K := F) (V := S) (le_refl n)]
    change ∏ i : Fin n, (Fintype.card F ^ n - Fintype.card F ^ (i : ℕ)) = _
    rw [Fin.prod_univ_eq_prod_range (fun i ↦ Fintype.card F ^ n - Fintype.card F ^ i) n]
    simp_rw [Nat.card_eq_fintype_card]
  have hcard_sig : Nat.card {f : Fin n → S // LinearIndependent F f} =
      n.factorial * Nat.card {B : Finset V // IsUnorderedBasis B S} := by
    rw [Nat.card_congr (linearIndependentEquivSigmaUnorderedBasis S), Nat.card_eq_fintype_card,
      Fintype.card_sigma]
    have hfiber : ∀ B : {B : Finset V // IsUnorderedBasis B S},
        Nat.card (Fin n ≃ B.1) = n.factorial := fun B ↦ by
      have hcard_B : Fintype.card B.1 = Fintype.card (Fin n) := by
        rw [Fintype.card_coe, B.2.card_eq_finrank, Fintype.card_fin]
      let eB : Fin n ≃ B.1 := (Fintype.equivOfCardEq hcard_B).symm
      rw [Nat.card_congr ((Equiv.refl (Fin n)).equivCongr eB.symm), Nat.card_eq_fintype_card,
        Fintype.card_perm, Fintype.card_fin]
    have hsum :
        (∑ B : {B : Finset V // IsUnorderedBasis B S}, Fintype.card (Fin n ≃ B.1)) =
          ∑ _B : {B : Finset V // IsUnorderedBasis B S}, n.factorial :=
      Finset.sum_congr rfl fun B _ ↦ by
        rw [← Nat.card_eq_fintype_card]
        exact hfiber B
    rw [hsum, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    congr 1
    exact Nat.card_eq_fintype_card.symm
  exact hcard_sig.symm.trans hcard_li

/-- The number of unordered bases of a subspace $S$ of dimension $n$ over a finite division ring
of order $q$ is $\frac{\prod_{i=0}^{n-1}(q^n - q^i)}{n!}$. -/
theorem card_unorderedBasis_eq (S : Submodule F V) :
    Nat.card {B : Finset V // IsUnorderedBasis B S} =
      (∏ i ∈ Finset.range (Module.finrank F S),
        (Nat.card F ^ Module.finrank F S - Nat.card F ^ i)) /
        (Module.finrank F S).factorial := by
  rw [← factorial_mul_card_unorderedBasis_eq S]
  exact (Nat.mul_div_cancel_left _ (Nat.factorial_pos (Module.finrank F S))).symm

omit [Finite F] [FiniteDimensional F V] in
private lemma sigma_minAtomic_choice_ext {S : Submodule F V}
    {𝔞₁ 𝔞₂ : {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S}}
    (w₁ : ∀ A : 𝔞₁.1, {v : A.1 // v ≠ 0}) (w₂ : ∀ A : 𝔞₂.1, {v : A.1 // v ≠ 0})
    (h𝔞 : 𝔞₁ = 𝔞₂)
    (hval : ∀ (A₁ : 𝔞₁.1) (A₂ : 𝔞₂.1), A₁.1 = A₂.1 → (w₁ A₁).1.1 = (w₂ A₂).1.1) :
    (⟨𝔞₁, w₁⟩ : Σ 𝔞 : {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S},
      (∀ A : 𝔞.1, {v : A.1 // v ≠ 0})) = ⟨𝔞₂, w₂⟩ := by
  subst h𝔞
  congr 1
  funext A
  exact Subtype.ext (Subtype.ext (hval A A rfl))

omit [Finite F] [FiniteDimensional F V] in
private noncomputable def unorderedBasisAtomChoice {B : Finset V} {S : Submodule F V}
    (hB : IsUnorderedBasis B S) (A : atomSetOfFinset (F := F) B) : {v : A.1 // v ≠ 0} :=
  let hmem := mem_atomSetOfFinset.mp A.2
  let v := Classical.choose hmem
  have hv := Classical.choose_spec hmem
  ⟨⟨v, hv.2 ▸ Submodule.subset_span (Set.mem_singleton v)⟩,
    fun h0 ↦ hB.ne_zero_of_mem hv.1 (congrArg Subtype.val h0)⟩

omit [Finite F] [FiniteDimensional F V] in
private lemma unorderedBasisAtomChoice_mem {B : Finset V} {S : Submodule F V}
    (hB : IsUnorderedBasis B S) (A : atomSetOfFinset (F := F) B) :
    (unorderedBasisAtomChoice hB A).1.1 ∈ B :=
  (Classical.choose_spec (mem_atomSetOfFinset.mp A.2)).1

omit [Finite F] [FiniteDimensional F V] in
private lemma unorderedBasisAtomChoice_span {B : Finset V} {S : Submodule F V}
    (hB : IsUnorderedBasis B S) (A : atomSetOfFinset (F := F) B) :
    Submodule.span F {(unorderedBasisAtomChoice hB A).1.1} = A.1 :=
  (Classical.choose_spec (mem_atomSetOfFinset.mp A.2)).2

private noncomputable def unorderedBasisEquivSigmaChoice (S : Submodule F V) [DecidableEq V] :
    {B : Finset V // IsUnorderedBasis B S} ≃
      Σ 𝔞 : {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S},
        (∀ A : 𝔞.1, {v : A.1 // v ≠ 0}) where
  toFun B :=
    ⟨⟨atomSetOfFinset (F := F) B.1, isMinAtomicDecomposition_atomSetOfFinset B.2⟩,
      fun A ↦ unorderedBasisAtomChoice B.2 A⟩
  invFun p :=
    let 𝔞 := p.1
    let w := p.2
    let v : 𝔞.1 → V := fun A ↦ (w A).1.1
    have hv : ∀ A : 𝔞.1, v A ≠ 0 ∧ v A ∈ A.1 :=
      fun A ↦ ⟨fun h0 ↦ (w A).2 (Subtype.ext h0), (w A).1.2⟩
    have hbas := (isMinAtomicDecomposition_iff_forall_choice_basis
      𝔞.2.isAtomicDecomposition.1).mp 𝔞.2 v hv
    let hB := (isUnorderedBasis_image_of_choice 𝔞.2.isAtomicDecomposition.1 hv hbas.1 hbas.2).1
    ⟨Finset.univ.image v, hB⟩
  left_inv B := by
    rcases B with ⟨B, hB⟩
    apply Subtype.ext
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨A, rfl⟩
      exact unorderedBasisAtomChoice_mem hB A
    · intro hxB
      let A : atomSetOfFinset (F := F) B :=
        ⟨Submodule.span F {x}, mem_atomSetOfFinset.mpr ⟨x, hxB, rfl⟩⟩
      refine ⟨A, ?_⟩
      exact injOn_span_singleton_of_linearIndepOn hB.1
        (unorderedBasisAtomChoice_mem hB A) hxB (unorderedBasisAtomChoice_span hB A)
  right_inv p := by
    rcases p with ⟨⟨𝔞, h𝔞⟩, w⟩
    let v : 𝔞 → V := fun A ↦ (w A).1.1
    have hv : ∀ A : 𝔞, v A ≠ 0 ∧ v A ∈ A.1 :=
      fun A ↦ ⟨fun h0 ↦ (w A).2 (Subtype.ext h0), (w A).1.2⟩
    have hbas := (isMinAtomicDecomposition_iff_forall_choice_basis
      h𝔞.isAtomicDecomposition.1).mp h𝔞 v hv
    have himg := isUnorderedBasis_image_of_choice h𝔞.isAtomicDecomposition.1 hv hbas.1 hbas.2
    refine sigma_minAtomic_choice_ext _ w (Subtype.ext himg.2) fun A₁ A₂ hA ↦ ?_
    obtain ⟨A', _, hA'⟩ := Finset.mem_image.mp (unorderedBasisAtomChoice_mem himg.1 A₁)
    have hspan_A' : Submodule.span F {v A'} = A'.1 :=
      span_singleton_eq_of_isAtom (h𝔞.isAtomicDecomposition.1 A'.1 A'.2) (hv A').1 (hv A').2
    have hA'_eq : A' = A₂ := by
      apply Subtype.ext
      rw [← hspan_A', hA', unorderedBasisAtomChoice_span himg.1 A₁, hA]
    exact hA'.symm.trans (congrArg v hA'_eq)

/-- Each minimal atomic decomposition of an $n$-dimensional subspace $S$ corresponds to $(q-1)^n$
unordered bases, yielding $|\mathcal{B}| = (q - 1)^n \, \mathfrak{N}(S)$. -/
theorem card_unorderedBasis_eq_mul_minAtomicCount (S : Submodule F V) :
    Nat.card {B : Finset V // IsUnorderedBasis B S} =
      (Nat.card F - 1) ^ Module.finrank F S * minAtomicCount S := by
  classical
  have hfin_V : Finite V := Module.finite_of_finite F
  have hfin_Sub : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  cases nonempty_fintype F
  cases nonempty_fintype V
  cases nonempty_fintype (Submodule F V)
  rw [Nat.card_congr (unorderedBasisEquivSigmaChoice S), Nat.card_eq_fintype_card,
    Fintype.card_sigma]
  have hfiber : ∀ 𝔞 : {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S},
      Fintype.card (∀ A : 𝔞.1, {v : A.1 // v ≠ 0}) = (Nat.card F - 1) ^ Module.finrank F S := by
    intro 𝔞
    have hcard_atom : ∀ A : 𝔞.1, Nat.card {v : A.1 // v ≠ 0} = Nat.card F - 1 := fun A ↦ by
      have hdim : Module.finrank F A.1 = Module.finrank F F := by
        rw [𝔞.2.isAtomicDecomposition.finrank_eq_one_of_mem A.2, Module.finrank_self]
      let eA : A.1 ≃ₗ[F] F := LinearEquiv.ofFinrankEq A.1 F hdim
      let eNz : {v : A.1 // v ≠ 0} ≃ {c : F // c ≠ 0} :=
        { toFun := fun v ↦ ⟨eA v.1, fun h ↦ v.2 (eA.injective (h.trans (map_zero eA).symm))⟩
          invFun := fun c ↦
            ⟨eA.symm c.1, fun h ↦ c.2 (eA.symm.injective (h.trans (map_zero eA.symm).symm))⟩
          left_inv := fun v ↦ Subtype.ext (eA.symm_apply_apply v.1)
          right_inv := fun c ↦ Subtype.ext (eA.apply_symm_apply c.1) }
      have hcard_zero : Fintype.card {c : F // c = 0} = 1 := Fintype.card_unique
      rw [Nat.card_congr eNz, Nat.card_eq_fintype_card,
        Fintype.card_subtype_compl (fun c : F ↦ c = 0), hcard_zero, Nat.card_eq_fintype_card]
    rw [← Nat.card_eq_fintype_card, Nat.card_pi]
    simp_rw [hcard_atom, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      𝔞.2.card_eq_finrank]
  simp_rw [hfiber, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
    minAtomicCount_def, mul_comm]

/-- The minimal atomic decomposition count equals the unordered-basis count divided by
$(q - 1)^{\dim_F S}$. -/
theorem minAtomicCount_eq_card_unorderedBasis_div (S : Submodule F V) :
    minAtomicCount S =
      Nat.card {B : Finset V // IsUnorderedBasis B S} / (Nat.card F - 1) ^ Module.finrank F S := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hpos : 0 < (Nat.card F - 1) ^ Module.finrank F S := pow_pos (Nat.sub_pos_of_lt hq) _
  rw [card_unorderedBasis_eq_mul_minAtomicCount S]
  exact (Nat.mul_div_cancel_left _ hpos).symm

/-- Multiplicative counting identity
$n!\,(q - 1)^n\,\mathfrak{N}(S) = \prod_{i=0}^{n-1}(q^n - q^i)$ for $n = \dim_F S$ and $q = |F|$.
-/
theorem mul_minAtomicCount_eq_prod (S : Submodule F V) :
    (Module.finrank F S).factorial * (Nat.card F - 1) ^ Module.finrank F S * minAtomicCount S =
      ∏ i ∈ Finset.range (Module.finrank F S),
        (Nat.card F ^ Module.finrank F S - Nat.card F ^ i) := by
  rw [mul_assoc, ← card_unorderedBasis_eq_mul_minAtomicCount S]
  exact factorial_mul_card_unorderedBasis_eq S

/-- Closed-form natural-number formula
$\mathfrak{N}(S) = \mathrm{atomicDecompCount}\,|F|\,(\dim_F S)$. -/
theorem minAtomicCount_eq_atomicDecompCount (S : Submodule F V) :
    minAtomicCount S = atomicDecompCount (Nat.card F) (Module.finrank F S) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hpos : 0 < (Module.finrank F S).factorial * (Nat.card F - 1) ^ Module.finrank F S :=
    Nat.mul_pos (Nat.factorial_pos _) (pow_pos (Nat.sub_pos_of_lt hq) _)
  rw [atomicDecompCount_def, ← mul_minAtomicCount_eq_prod S]
  exact (Nat.mul_div_cancel_left _ hpos).symm

/-- Real-valued closed-form formula
$\mathfrak{N}(S) = \frac{\prod_{i=0}^{n-1}(q^n - q^i)}{n!\,(q - 1)^n}$ over $\mathbb{R}$. -/
theorem minAtomicCount_cast_eq_formula (S : Submodule F V) :
    let q := (Nat.card F : ℝ)
    let n := Module.finrank F S
    (minAtomicCount S : ℝ) =
      (∏ i ∈ Finset.range n, (q ^ n - q ^ i)) / ((n.factorial : ℝ) * (q - 1) ^ n) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hq_real : (1 : ℝ) < (Nat.card F : ℝ) := by exact_mod_cast hq
  have hden_ne : ((Module.finrank F S).factorial : ℝ) * ((Nat.card F : ℝ) - 1) ^
      Module.finrank F S ≠ 0 := by
    positivity
  rw [eq_div_iff hden_ne]
  have hmul := congrArg (Nat.cast : ℕ → ℝ) (mul_minAtomicCount_eq_prod S)
  push_cast [Nat.cast_sub hq.le] at hmul
  have hprod_cast :
      (∏ i ∈ Finset.range (Module.finrank F S),
          ((Nat.card F ^ Module.finrank F S - Nat.card F ^ i : ℕ) : ℝ)) =
        ∏ i ∈ Finset.range (Module.finrank F S),
          ((Nat.card F : ℝ) ^ Module.finrank F S - (Nat.card F : ℝ) ^ i) := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hi_le : i ≤ Module.finrank F S := (Finset.mem_range.mp hi).le
    have hpow_le : Nat.card F ^ i ≤ Nat.card F ^ Module.finrank F S :=
      Nat.pow_le_pow_right (by omega) hi_le
    rw [Nat.cast_sub hpow_le, Nat.cast_pow, Nat.cast_pow]
  rw [hprod_cast] at hmul
  linarith [hmul]

end CountingFormulas

section DimensionDependenceAndIsotonicity

section GeneralDivisionRing

variable {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]

private def mapSubmoduleViaEquiv {W : Type*} [AddCommGroup W] [Module F W]
    {S : Submodule F V} {T : Submodule F W} (e : S ≃ₗ[F] T)
    (A : Submodule F V) : Submodule F W :=
  ((A.comap S.subtype).map e.toLinearMap).map T.subtype

omit [FiniteDimensional F V] in
private lemma mapSubmoduleViaEquiv_symm {W : Type*} [AddCommGroup W] [Module F W]
    {S : Submodule F V} {T : Submodule F W} (e : S ≃ₗ[F] T)
    {A : Submodule F V} (hA : A ≤ S) :
    mapSubmoduleViaEquiv e.symm (mapSubmoduleViaEquiv e A) = A := by
  simp only [mapSubmoduleViaEquiv]
  rw [Submodule.comap_map_eq_of_injective T.injective_subtype]
  conv_lhs =>
    arg 2
    rw [← Submodule.map_comp]
  have hcomp : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := e.symm_comp
  rw [hcomp, Submodule.map_id, Submodule.map_comap_subtype, inf_eq_right.mpr hA]

omit [FiniteDimensional F V] in
private lemma isAtom_mapSubmoduleViaEquiv {W : Type*} [AddCommGroup W] [Module F W]
    {S : Submodule F V} {T : Submodule F W} (e : S ≃ₗ[F] T)
    {A : Submodule F V} (hA : IsAtom A) (hAS : A ≤ S) :
    IsAtom (mapSubmoduleViaEquiv e A) := by
  obtain ⟨v, hvA, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hA.1
  have hA_span : A = Submodule.span F {v} := (span_singleton_eq_of_isAtom hA hv0 hvA).symm
  let vS : S := ⟨v, hAS hvA⟩
  have hvS_ne : vS ≠ 0 := fun h ↦ hv0 (congrArg Subtype.val h)
  have hcomap : A.comap S.subtype = Submodule.span F {vS} := by
    ext x
    simp only [Submodule.mem_comap, Submodule.subtype_apply, hA_span, Submodule.mem_span_singleton,
      Subtype.ext_iff, SetLike.val_smul, vS]
  have hmap_span : mapSubmoduleViaEquiv e A = Submodule.span F {(e vS).1} := by
    simp only [mapSubmoduleViaEquiv, hcomap, Submodule.map_span, Set.image_singleton,
      LinearEquiv.coe_coe, Submodule.subtype_apply]
  have hw0 : (e vS).1 ≠ 0 := fun h ↦ hvS_ne (e.injective (Subtype.ext (by simpa using h)))
  rw [hmap_span]
  exact isAtom_submodule_iff_finrank_eq_one.mpr (finrank_span_singleton hw0)

private lemma isMinAtomicDecomposition_mapSubmoduleViaEquiv {W : Type*} [AddCommGroup W]
    [Module F W] {S : Submodule F V} {T : Submodule F W} (e : S ≃ₗ[F] T)
    {𝔞 : Finset (Submodule F V)} (hmin : IsMinAtomicDecomposition 𝔞 S) :
    IsMinAtomicDecomposition (by classical exact 𝔞.image (mapSubmoduleViaEquiv e)) T := by
  classical
  have hAtoms_img : ∀ B ∈ 𝔞.image (mapSubmoduleViaEquiv e), IsAtom B := by
    intro B hB
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hB
    exact isAtom_mapSubmoduleViaEquiv e (hmin.isAtomicDecomposition.1 A hA) (hmin.le_of_mem hA)
  rw [isMinAtomicDecomposition_iff_forall_choice_basis hAtoms_img]
  intro w hw
  let φ : 𝔞 → ↥(𝔞.image (mapSubmoduleViaEquiv e)) :=
    fun A ↦ ⟨mapSubmoduleViaEquiv e A.1, Finset.mem_image_of_mem _ A.2⟩
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun A₁ A₂ h ↦ ?_, fun B ↦ ?_⟩
    · have heq : mapSubmoduleViaEquiv e A₁.1 = mapSubmoduleViaEquiv e A₂.1 :=
        congrArg Subtype.val h
      have h1 := mapSubmoduleViaEquiv_symm e (hmin.le_of_mem A₁.2)
      have h2 := mapSubmoduleViaEquiv_symm e (hmin.le_of_mem A₂.2)
      exact Subtype.ext (h1.symm.trans ((congrArg (mapSubmoduleViaEquiv e.symm) heq).trans h2))
    · obtain ⟨A, hA, hAB⟩ := Finset.mem_image.mp B.2
      exact ⟨⟨A, hA⟩, Subtype.ext hAB⟩
  let eφ : 𝔞 ≃ ↥(𝔞.image (mapSubmoduleViaEquiv e)) := Equiv.ofBijective φ hφ_bij
  have hpre : ∀ A : 𝔞, ∃ v : V, v ≠ 0 ∧ v ∈ A.1 ∧ (∀ hmem : v ∈ S, e ⟨v, hmem⟩ =
      ⟨w (φ A), Submodule.map_subtype_le T _ (hw (φ A)).2⟩) := by
    intro A
    have hw_mem : w (φ A) ∈ ((A.1.comap S.subtype).map e.toLinearMap).map T.subtype :=
      (hw (φ A)).2
    obtain ⟨y, hy, hyw⟩ := Submodule.mem_map.mp hw_mem
    obtain ⟨x, hx, hxy⟩ := Submodule.mem_map.mp hy
    refine ⟨x.1, ?_, hx, fun _ ↦ Subtype.ext ?_⟩
    · intro hx0
      apply (hw (φ A)).1
      have hx_zero : x = 0 := Subtype.ext hx0
      rw [← hyw, ← hxy, hx_zero, LinearEquiv.coe_coe, map_zero, map_zero]
    · simp only [← hyw, ← hxy, LinearEquiv.coe_coe, Submodule.subtype_apply]
  let v : 𝔞 → V := fun A ↦ Classical.choose (hpre A)
  have hv : ∀ A : 𝔞, v A ≠ 0 ∧ v A ∈ A.1 := fun A ↦
    ⟨(Classical.choose_spec (hpre A)).1, (Classical.choose_spec (hpre A)).2.1⟩
  have hbas := (isMinAtomicDecomposition_iff_forall_choice_basis
    hmin.isAtomicDecomposition.1).mp hmin v hv
  let vS : 𝔞 → S := fun A ↦ ⟨v A, hmin.le_of_mem A.2 (hv A).2⟩
  have hvS_li : LinearIndependent F vS := LinearIndependent.of_comp S.subtype hbas.1
  have hcomp_eq : (fun A : 𝔞 ↦ w (φ A)) = T.subtype ∘ e.toLinearMap ∘ vS := by
    funext A
    have hspec := (Classical.choose_spec (hpre A)).2.2 (hmin.le_of_mem A.2 (hv A).2)
    exact (congrArg Subtype.val hspec).symm
  have hli_φ : LinearIndependent F (fun A : 𝔞 ↦ w (φ A)) := by
    rw [hcomp_eq]
    exact (e.toLinearMap.linearIndependent_iff (LinearMap.ker_eq_bot.mpr e.injective)).mpr hvS_li
      |>.map' T.subtype (LinearMap.ker_eq_bot.mpr T.injective_subtype)
  have hli_w : LinearIndependent F w := (linearIndependent_equiv eφ).mp hli_φ
  have hspan_vS : Submodule.span F (Set.range vS) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hvS_li, Fintype.card_coe, hmin.card_eq_finrank]
  have hspan_w : Submodule.span F (Set.range w) = T := by
    have hrange : Set.range w = Set.range (fun A : 𝔞 ↦ w (φ A)) := by
      ext y
      simp only [Set.mem_range]
      refine ⟨fun ⟨B, hB⟩ ↦ ⟨eφ.symm B, ?_⟩, fun ⟨A, hA⟩ ↦ ⟨φ A, hA⟩⟩
      change w (eφ (eφ.symm B)) = y
      rw [eφ.apply_symm_apply, hB]
    rw [hrange, hcomp_eq, Set.range_comp, Set.range_comp, ← Submodule.map_span,
      ← Submodule.map_span, hspan_vS, Submodule.map_top, LinearEquiv.range e,
      Submodule.map_top, Submodule.range_subtype]
  exact ⟨hli_w, hspan_w⟩

/-- Two finite-dimensional subspaces of equal dimension admit the same number of minimal atomic
decompositions: $\dim_F S = \dim_F T \implies \mathfrak{N}(S) = \mathfrak{N}(T)$. -/
theorem minAtomicCount_eq_of_finrank_eq {W : Type*} [AddCommGroup W] [Module F W]
    [FiniteDimensional F W] {S : Submodule F V} {T : Submodule F W}
    (hdim : Module.finrank F S = Module.finrank F T) :
    minAtomicCount S = minAtomicCount T := by
  classical
  let e : S ≃ₗ[F] T := LinearEquiv.ofFinrankEq S T hdim
  let eqv : {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S} ≃
      {𝔟 : Finset (Submodule F W) // IsMinAtomicDecomposition 𝔟 T} :=
    { toFun := fun 𝔞 ↦ ⟨𝔞.1.image (mapSubmoduleViaEquiv e),
        isMinAtomicDecomposition_mapSubmoduleViaEquiv e 𝔞.2⟩
      invFun := fun 𝔟 ↦ ⟨𝔟.1.image (mapSubmoduleViaEquiv e.symm),
        isMinAtomicDecomposition_mapSubmoduleViaEquiv e.symm 𝔟.2⟩
      left_inv := fun 𝔞 ↦ by
        apply Subtype.ext
        ext A
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨B, ⟨A', hA', rfl⟩, rfl⟩
          rwa [mapSubmoduleViaEquiv_symm e (𝔞.2.le_of_mem hA')]
        · intro hA
          refine ⟨mapSubmoduleViaEquiv e A, ⟨A, hA, rfl⟩,
            mapSubmoduleViaEquiv_symm e (𝔞.2.le_of_mem hA)⟩
      right_inv := fun 𝔟 ↦ by
        apply Subtype.ext
        ext B
        simp only [Finset.mem_image]
        constructor
        · rintro ⟨A, ⟨B', hB', rfl⟩, rfl⟩
          have h := mapSubmoduleViaEquiv_symm e.symm (𝔟.2.le_of_mem hB')
          simp only [LinearEquiv.symm_symm] at h
          rwa [h]
        · intro hB
          have h := mapSubmoduleViaEquiv_symm e.symm (𝔟.2.le_of_mem hB)
          simp only [LinearEquiv.symm_symm] at h
          exact ⟨mapSubmoduleViaEquiv e.symm B, ⟨B, hB, rfl⟩, h⟩ }
  rw [minAtomicCount_def, minAtomicCount_def, Nat.card_congr eqv]

/-- Any subspace of dimension at most `1` has a unique minimal atomic decomposition
($\mathfrak{N}(S) = 1$). -/
theorem minAtomicCount_eq_one_of_finrank_le_one {S : Submodule F V}
    (h : Module.finrank F S ≤ 1) : minAtomicCount S = 1 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h with h0 | h1
  · rw [Submodule.finrank_eq_zero.mp h0, minAtomicCount_bot]
  · have hS : IsAtom S := isAtom_submodule_iff_finrank_eq_one.mpr h1
    rw [minAtomicCount_def]
    exact @Nat.card_unique _ ⟨⟨{S}, (isMinAtomicDecomposition_singleton_iff hS).mpr rfl⟩⟩
      ⟨fun a b ↦ Subtype.ext
        (((isMinAtomicDecomposition_singleton_iff hS).mp a.2).trans
          ((isMinAtomicDecomposition_singleton_iff hS).mp b.2).symm)⟩

private lemma exists_isMinAtomicDecomposition_of_finiteDimensional (C : Submodule F V) :
    ∃ 𝔠 : Finset (Submodule F V), IsMinAtomicDecomposition 𝔠 C := by
  classical
  let bC := Module.finBasis F C
  let f : Fin (Module.finrank F C) → V := fun i ↦ (bC i).1
  have hf_li : LinearIndependent F f :=
    bC.linearIndependent.map' C.subtype (LinearMap.ker_eq_bot.mpr C.injective_subtype)
  have hf_span : Submodule.span F (Set.range f) = C := by
    change Submodule.span F (Set.range (C.subtype ∘ bC)) = C
    rw [Set.range_comp, ← Submodule.map_span, bC.span_eq, Submodule.map_top,
      Submodule.range_subtype]
  let B : Finset V := Finset.univ.image f
  have hcoe : (B : Set V) = Set.range f := by simp [B, Set.range]
  have hB : IsUnorderedBasis B C :=
    isUnorderedBasis_iff.mpr ⟨linearIndepOn_image_of_linearIndependent hf_li, by rw [hcoe, hf_span]⟩
  exact ⟨atomSetOfFinset (F := F) B, isMinAtomicDecomposition_atomSetOfFinset hB⟩

/-- Constructive extension proof of isotonicity: whenever $S \le T$, extending by a minimal atomic
decomposition of a complement of $S$ in $T$ defines an injection from minimal atomic decompositions
of $S$ to minimal atomic decompositions of $T$. -/
theorem exists_injective_minAtomicDecomposition_of_le {S T : Submodule F V} (hST : S ≤ T) :
    ∃ f : {𝔞 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔞 S} →
      {𝔟 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔟 T},
      Function.Injective f := by
  classical
  obtain ⟨C', hC'⟩ := Submodule.exists_isCompl (S.comap T.subtype)
  let C : Submodule F V := C'.map T.subtype
  have hSC_sup : S ⊔ C = T := by
    have hmap : ((S.comap T.subtype) ⊔ C').map T.subtype = (⊤ : Submodule F T).map T.subtype :=
      congrArg (Submodule.map T.subtype) hC'.sup_eq_top
    rw [Submodule.map_sup, Submodule.map_comap_subtype, inf_comm, inf_eq_left.mpr hST,
      Submodule.map_top, Submodule.range_subtype] at hmap
    exact hmap
  have hSC_disj : Disjoint S C := by
    rw [Submodule.disjoint_def]
    intro x hxS hxC
    obtain ⟨y, hyC', rfl⟩ := Submodule.mem_map.mp hxC
    have hy0 : y = 0 := Submodule.disjoint_def.mp hC'.disjoint y hxS hyC'
    simp [hy0]
  obtain ⟨𝔠, h𝔠⟩ := exists_isMinAtomicDecomposition_of_finiteDimensional C
  have hdisj_sets : ∀ 𝔞 : Finset (Submodule F V),
      IsMinAtomicDecomposition 𝔞 S → Disjoint 𝔞 𝔠 := by
    intro 𝔞 h𝔞
    rw [Finset.disjoint_left]
    intro A hA𝔞 hA𝔠
    have hbot : A = ⊥ :=
      eq_bot_iff.mpr (le_inf (h𝔞.le_of_mem hA𝔞) (h𝔠.le_of_mem hA𝔠) |>.trans hSC_disj.le_bot)
    exact (h𝔞.isAtomicDecomposition.1 A hA𝔞).1 hbot
  have hunion_min : ∀ 𝔞 : Finset (Submodule F V),
      IsMinAtomicDecomposition 𝔞 S → IsMinAtomicDecomposition (𝔞 ∪ 𝔠) T := by
    intro 𝔞 h𝔞
    have hAtoms : ∀ A ∈ 𝔞 ∪ 𝔠, IsAtom A := fun A hA ↦ by
      rcases Finset.mem_union.mp hA with hA' | hA'
      · exact h𝔞.isAtomicDecomposition.1 A hA'
      · exact h𝔠.isAtomicDecomposition.1 A hA'
    rw [isMinAtomicDecomposition_iff_forall_choice_basis hAtoms]
    intro w hw
    have hdj := hdisj_sets 𝔞 h𝔞
    let w₁ : 𝔞 → V := fun A ↦ w ⟨A.1, Finset.mem_union_left 𝔠 A.2⟩
    let w₂ : 𝔠 → V := fun B ↦ w ⟨B.1, Finset.mem_union_right 𝔞 B.2⟩
    have hw₁ : ∀ A : 𝔞, w₁ A ≠ 0 ∧ w₁ A ∈ A.1 :=
      fun A ↦ hw ⟨A.1, Finset.mem_union_left 𝔠 A.2⟩
    have hw₂ : ∀ B : 𝔠, w₂ B ≠ 0 ∧ w₂ B ∈ B.1 :=
      fun B ↦ hw ⟨B.1, Finset.mem_union_right 𝔞 B.2⟩
    have hbas₁ := (isMinAtomicDecomposition_iff_forall_choice_basis
      h𝔞.isAtomicDecomposition.1).mp h𝔞 w₁ hw₁
    have hbas₂ := (isMinAtomicDecomposition_iff_forall_choice_basis
      h𝔠.isAtomicDecomposition.1).mp h𝔠 w₂ hw₂
    have hli_sum : LinearIndependent F (Sum.elim w₁ w₂) := by
      refine hbas₁.1.sum_type hbas₂.1 ?_
      rw [hbas₁.2, hbas₂.2]
      exact hSC_disj
    let eSum : 𝔞 ⊕ 𝔠 ≃ ↥(𝔞 ∪ 𝔠) :=
      { toFun := fun x ↦ match x with
          | Sum.inl A => ⟨A.1, Finset.mem_union_left 𝔠 A.2⟩
          | Sum.inr B => ⟨B.1, Finset.mem_union_right 𝔞 B.2⟩
        invFun := fun X ↦ if hX : X.1 ∈ 𝔞 then Sum.inl ⟨X.1, hX⟩ else
          Sum.inr ⟨X.1, (Finset.mem_union.mp X.2).resolve_left hX⟩
        left_inv := fun x ↦ by
          rcases x with A | B
          · simp
          · have hnot : B.1 ∉ 𝔞 := fun hB ↦ Finset.disjoint_left.mp hdj hB B.2
            simp [hnot]
        right_inv := fun X ↦ by
          by_cases hX : X.1 ∈ 𝔞 <;> simp [hX] }
    have hw_eq : Sum.elim w₁ w₂ = w ∘ eSum := by
      funext x
      rcases x with A | B <;> rfl
    have hli_w : LinearIndependent F w := by
      rw [hw_eq] at hli_sum
      exact (linearIndependent_equiv eSum).mp hli_sum
    have hspan_w : Submodule.span F (Set.range w) = T := by
      have hrange : Set.range w = Set.range (Sum.elim w₁ w₂) := by
        rw [hw_eq, Set.range_comp, eSum.surjective.range_eq, Set.image_univ]
      rw [hrange, Set.Sum.elim_range, Submodule.span_union, hbas₁.2, hbas₂.2, hSC_sup]
    exact ⟨hli_w, hspan_w⟩
  have hsdiff : ∀ 𝔞 : Finset (Submodule F V), Disjoint 𝔞 𝔠 → (𝔞 ∪ 𝔠) \ 𝔠 = 𝔞 := by
    intro 𝔞 hdj
    ext A
    simp only [Finset.mem_sdiff, Finset.mem_union]
    exact ⟨fun ⟨h1, h2⟩ ↦ h1.resolve_right h2, fun h ↦ ⟨Or.inl h, Finset.disjoint_left.mp hdj h⟩⟩
  refine ⟨fun 𝔞 ↦ ⟨𝔞.1 ∪ 𝔠, hunion_min 𝔞.1 𝔞.2⟩, fun 𝔞₁ 𝔞₂ h ↦ ?_⟩
  have heq : 𝔞₁.1 ∪ 𝔠 = 𝔞₂.1 ∪ 𝔠 := congrArg Subtype.val h
  exact Subtype.ext ((hsdiff 𝔞₁.1 (hdisj_sets 𝔞₁.1 𝔞₁.2)).symm.trans
    ((congrArg (· \ 𝔠) heq).trans (hsdiff 𝔞₂.1 (hdisj_sets 𝔞₂.1 𝔞₂.2))))

end GeneralDivisionRing

section FiniteFieldResults

private lemma succ_le_qBinom_one_right {q : ℕ} (hq : 0 < q) (n : ℕ) :
    n + 1 ≤ qBinom q (n + 1) 1 := by
  rw [qBinom_one_right]
  calc n + 1 = ∑ _i ∈ Finset.range (n + 1), 1 := by simp
    _ ≤ ∑ i ∈ Finset.range (n + 1), q ^ i :=
      Finset.sum_le_sum fun i _ ↦ Nat.one_le_pow i _ hq

/-- Over a finite division ring, every finite-dimensional subspace has strictly positive minimal
atomic decomposition count ($\mathfrak{N}(S) > 0$). -/
theorem minAtomicCount_pos {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V]
    [Module F V] [FiniteDimensional F V] (S : Submodule F V) :
    0 < minAtomicCount S := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hprod_pos : 0 < ∏ i ∈ Finset.range (Module.finrank F S),
      (Nat.card F ^ Module.finrank F S - Nat.card F ^ i) :=
    Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (Finset.mem_range.mp hi))
  rw [← mul_minAtomicCount_eq_prod S] at hprod_pos
  exact Nat.pos_of_mul_pos_left hprod_pos

/-- Divisibility of the $\mathrm{GL}_n(F)$ order product by $n!\,(q - 1)^n$ for any finite
division ring $F$ of cardinality $q$. -/
theorem factorial_mul_pow_dvd_prod_of_finiteField (F : Type*) [DivisionRing F] [Finite F]
    (n : ℕ) :
    n.factorial * (Nat.card F - 1) ^ n ∣
      ∏ i ∈ Finset.range n, (Nat.card F ^ n - Nat.card F ^ i) := by
  have hmul := mul_minAtomicCount_eq_prod (F := F) (⊤ : Submodule F (Fin n → F))
  rw [finrank_top, Module.finrank_fin_fun] at hmul
  exact ⟨minAtomicCount (⊤ : Submodule F (Fin n → F)), hmul.symm⟩

/-- Exact multiplicative form of the closed-form formula for `atomicDecompCount (Nat.card F) n` over
a finite division ring $F$. -/
theorem mul_atomicDecompCount_eq_prod_of_finiteField (F : Type*) [DivisionRing F] [Finite F]
    (n : ℕ) :
    n.factorial * (Nat.card F - 1) ^ n * atomicDecompCount (Nat.card F) n =
      ∏ i ∈ Finset.range n, (Nat.card F ^ n - Nat.card F ^ i) := by
  rw [atomicDecompCount_def]
  exact Nat.mul_div_cancel' (factorial_mul_pow_dvd_prod_of_finiteField F n)

/-- For every finite division ring $F$ and $n \in \mathbb{N}$, `atomicDecompCount (Nat.card F) n`
is strictly positive. -/
theorem atomicDecompCount_pos_of_finiteField (F : Type*) [DivisionRing F] [Finite F] (n : ℕ) :
    0 < atomicDecompCount (Nat.card F) n := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hprod_pos : 0 < ∏ i ∈ Finset.range n, (Nat.card F ^ n - Nat.card F ^ i) :=
    Finset.prod_pos fun i hi ↦ Nat.sub_pos_of_lt (Nat.pow_lt_pow_right hq (Finset.mem_range.mp hi))
  rw [← mul_atomicDecompCount_eq_prod_of_finiteField F n] at hprod_pos
  exact Nat.pos_of_mul_pos_left hprod_pos

/-- Step recurrence for `atomicDecompCount`: for any finite division ring $F$ of order $q$ and any
$n \in \mathbb{N}$, $(n + 1) f(n + 1) = q^n \binom{n + 1}{1}_q f(n)$ where
$\binom{n + 1}{1}_q = \sum_{i=0}^n q^i$. -/
theorem atomicDecompCount_step_mul_of_finiteField (F : Type*) [DivisionRing F] [Finite F]
    (n : ℕ) :
    (n + 1) * atomicDecompCount (Nat.card F) (n + 1) =
      Nat.card F ^ n * qBinom (Nat.card F) (n + 1) 1 * atomicDecompCount (Nat.card F) n := by
  let q := Nat.card F
  have hq : 1 < q := Finite.one_lt_card
  have hden_pos : 0 < n.factorial * (q - 1) ^ (n + 1) :=
    Nat.mul_pos (Nat.factorial_pos n) (pow_pos (Nat.sub_pos_of_lt hq) _)
  refine Nat.eq_of_mul_eq_mul_right hden_pos ?_
  have h1 := mul_atomicDecompCount_eq_prod_of_finiteField F (n + 1)
  have h2 := mul_atomicDecompCount_eq_prod_of_finiteField F n
  have hprod_split :
      ∏ i ∈ Finset.range (n + 1), (q ^ (n + 1) - q ^ i) =
        (∏ i ∈ Finset.range n, (q ^ (n + 1) - q ^ (i + 1))) * (q ^ (n + 1) - 1) := by
    rw [Finset.prod_range_succ', pow_zero]
  have hprod_shift :
      ∏ i ∈ Finset.range n, (q ^ (n + 1) - q ^ (i + 1)) =
        q ^ n * ∏ i ∈ Finset.range n, (q ^ n - q ^ i) := by
    have hterm : ∀ i ∈ Finset.range n, q ^ (n + 1) - q ^ (i + 1) = q * (q ^ n - q ^ i) :=
      fun i _ ↦ by rw [pow_succ', pow_succ', Nat.mul_sub_left_distrib]
    rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
  calc (n + 1) * atomicDecompCount q (n + 1) * (n.factorial * (q - 1) ^ (n + 1))
      = (n + 1).factorial * (q - 1) ^ (n + 1) * atomicDecompCount q (n + 1) := by
        rw [Nat.factorial_succ]
        ring
    _ = ∏ i ∈ Finset.range (n + 1), (q ^ (n + 1) - q ^ i) := h1
    _ = q ^ n * (∏ i ∈ Finset.range n, (q ^ n - q ^ i)) * (q ^ (n + 1) - 1) := by
        rw [hprod_split, hprod_shift]
    _ = q ^ n * (n.factorial * (q - 1) ^ n * atomicDecompCount q n) *
          (qBinom q (n + 1) 1 * (q - 1)) := by
        rw [h2, qBinom_one_right_mul_sub_one]
    _ = q ^ n * qBinom q (n + 1) 1 * atomicDecompCount q n * (n.factorial * (q - 1) ^ (n + 1)) := by
        rw [pow_succ (q - 1) n]
        ring

/-- Geometric-sum variant of the step recurrence for `atomicDecompCount`:
$(n + 1) f(n + 1) = q^n \bigl(\sum_{i=0}^n q^i\bigr) f(n)$. -/
theorem atomicDecompCount_step_mul_sum_of_finiteField (F : Type*) [DivisionRing F] [Finite F]
    (n : ℕ) :
    (n + 1) * atomicDecompCount (Nat.card F) (n + 1) =
      Nat.card F ^ n * (∑ i ∈ Finset.range (n + 1), Nat.card F ^ i) *
        atomicDecompCount (Nat.card F) n := by
  rw [atomicDecompCount_step_mul_of_finiteField, qBinom_one_right]

/-- Monotonicity of `atomicDecompCount (Nat.card F)` as a function of dimension. -/
theorem atomicDecompCount_mono_of_finiteField (F : Type*) [DivisionRing F] [Finite F] :
    Monotone (atomicDecompCount (Nat.card F)) := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  have hq_pos : 0 < Nat.card F := zero_lt_one.trans Finite.one_lt_card
  have hmul_le : (n + 1) * atomicDecompCount (Nat.card F) n ≤
      (n + 1) * atomicDecompCount (Nat.card F) (n + 1) := by
    rw [atomicDecompCount_step_mul_of_finiteField]
    refine Nat.mul_le_mul_right _ ?_
    calc n + 1 = 1 * (n + 1) := (one_mul _).symm
      _ ≤ Nat.card F ^ n * qBinom (Nat.card F) (n + 1) 1 :=
        Nat.mul_le_mul (Nat.one_le_pow n _ hq_pos) (succ_le_qBinom_one_right hq_pos n)
  exact Nat.le_of_mul_le_mul_left hmul_le (Nat.succ_pos n)

/-- Strict step growth of `atomicDecompCount (Nat.card F)` for all dimensions $n \ge 1$. -/
theorem atomicDecompCount_lt_succ_of_one_le (F : Type*) [DivisionRing F] [Finite F]
    {n : ℕ} (hn : 1 ≤ n) :
    atomicDecompCount (Nat.card F) n < atomicDecompCount (Nat.card F) (n + 1) := by
  have hq : 1 < Nat.card F := Finite.one_lt_card
  have hcoeff_lt : n + 1 < Nat.card F ^ n * qBinom (Nat.card F) (n + 1) 1 := by
    calc n + 1 = 1 * (n + 1) := (one_mul _).symm
      _ < Nat.card F ^ n * (n + 1) :=
        Nat.mul_lt_mul_of_pos_right (one_lt_pow₀ hq (Nat.ne_of_gt hn)) (Nat.succ_pos n)
      _ ≤ Nat.card F ^ n * qBinom (Nat.card F) (n + 1) 1 :=
        Nat.mul_le_mul_left _ (succ_le_qBinom_one_right (zero_lt_one.trans hq) n)
  have hmul_lt : (n + 1) * atomicDecompCount (Nat.card F) n <
      (n + 1) * atomicDecompCount (Nat.card F) (n + 1) := by
    rw [atomicDecompCount_step_mul_of_finiteField]
    exact Nat.mul_lt_mul_of_pos_right hcoeff_lt (atomicDecompCount_pos_of_finiteField F n)
  exact Nat.lt_of_mul_lt_mul_left hmul_lt

/-- Strict monotonicity of `atomicDecompCount (Nat.card F)` on dimensions $\ge 1$. -/
theorem atomicDecompCount_strictMonoOn_of_finiteField (F : Type*) [DivisionRing F] [Finite F] :
    StrictMonoOn (atomicDecompCount (Nat.card F)) (Set.Ici 1) := by
  intro m hm n _ hmn
  exact lt_of_lt_of_le (atomicDecompCount_lt_succ_of_one_le F hm)
    (atomicDecompCount_mono_of_finiteField F (Nat.succ_le_of_lt hmn))

/-- Isotonicity of $\mathfrak{N}$: if $S \le T$ are subspaces of a finite-dimensional vector space
over a finite division ring, then $\mathfrak{N}(S) \le \mathfrak{N}(T)$. -/
theorem minAtomicCount_mono {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] {S T : Submodule F V} (hST : S ≤ T) :
    minAtomicCount S ≤ minAtomicCount T := by
  have hfin_V : Finite V := Module.finite_of_finite F
  have hfin_Sub : Finite (Submodule F V) :=
    Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective
  have hfin_dom : Finite {𝔟 : Finset (Submodule F V) // IsMinAtomicDecomposition 𝔟 T} :=
    Subtype.finite
  obtain ⟨f, hf⟩ := exists_injective_minAtomicDecomposition_of_le hST
  rw [minAtomicCount_def, minAtomicCount_def]
  exact Nat.card_le_card_of_injective f hf

/-- Strict monotonicity of $\mathfrak{N}$ on subspaces of dimension at least `1`: if
$1 \le \dim_F S$ and $S < T$, then $\mathfrak{N}(S) < \mathfrak{N}(T)$. -/
theorem minAtomicCount_lt_of_lt_of_one_le {F V : Type*} [DivisionRing F] [Finite F]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] {S T : Submodule F V}
    (h1 : 1 ≤ Module.finrank F S) (hST : S < T) :
    minAtomicCount S < minAtomicCount T := by
  have hlt : Module.finrank F S < Module.finrank F T := Submodule.finrank_lt_finrank_of_lt hST
  rw [minAtomicCount_eq_atomicDecompCount S, minAtomicCount_eq_atomicDecompCount T]
  exact atomicDecompCount_strictMonoOn_of_finiteField F h1 (le_trans h1 hlt.le) hlt

end FiniteFieldResults

end DimensionDependenceAndIsotonicity

end Papers.arxiv_2603_21390
