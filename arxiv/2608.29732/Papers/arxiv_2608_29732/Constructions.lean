module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michal Botur, Ivan Chajda, Helmut Länger,
   "Orthogonal adjointness in posets with $0$", arXiv:2608.29732,
   https://arxiv.org/abs/2608.29732. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29732.Basic

/-!
# Piecewise Constructions, ACC Maximal Operator, and Bounded Posets

Piecewise constructions and converse characterizations of orthogonally adjoint operators on
posets with bottom, the maximal-element double orthogonal complement identity under the ascending
chain condition, and bottom-value properties on bounded posets, proven under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2608_29732.piecewiseOrthOp`,
  `Papers.arxiv_2608_29732.orthCompl_piecewiseOrthOp_of_notMem`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_of_piecewise`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_piecewiseOrthOp`.
- `Papers.arxiv_2608_29732.orthogonallyAdjoint_and_isOrthClosed_of_conditions`,
  `Papers.arxiv_2608_29732.piecewise_satisfies_conditions_of_ne_univ`,
  `Papers.arxiv_2608_29732.piecewiseOrthOp_satisfies_conditions`.
- `Papers.arxiv_2608_29732.orthCompl_opImage_doubleOrthCompl`,
  `Papers.arxiv_2608_29732.maxOp_orthCompl_opImage_doubleOrthCompl_eq`,
  `Papers.arxiv_2608_29732.orthogonallyAdjoint_doubleOrthCompl_maxOp`.
- `Papers.arxiv_2608_29732.orthCompl_singleton_top`,
  `Papers.arxiv_2608_29732.bounded_orthogonallyAdjoint_bot`,
  `Papers.arxiv_2608_29732.bounded_orthogonallyAdjoint_subset_bot_iff`,
  `Papers.arxiv_2608_29732.bounded_orthogonallyAdjoint_anti_subset_bot`.

## Source correspondence

`Bot_Cha_Lae_Orthogonal_adjointness.tex` (`arXiv:2608.29732`),
lines 213–374:

- Lines 215–231: `piecewiseOrthOp`, `orthogonallyAdjoint_of_piecewise`, and
  `orthogonallyAdjoint_piecewiseOrthOp`.
- Lines 303–320: `orthogonallyAdjoint_and_isOrthClosed_of_conditions`.
- Lines 322–328 (lemma after `\label{th4}`): `piecewise_satisfies_conditions_of_ne_univ` and
  `piecewiseOrthOp_satisfies_conditions`.
- Lines 334–354 (identity `(4)` and corollary): `orthCompl_opImage_doubleOrthCompl`,
  `maxOp_orthCompl_opImage_doubleOrthCompl_eq`, and `orthogonallyAdjoint_doubleOrthCompl_maxOp`.
- Lines 358–373 (bounded poset lemma): `bounded_orthogonallyAdjoint_bot`,
  `bounded_orthogonallyAdjoint_subset_bot_iff`, and `bounded_orthogonallyAdjoint_anti_subset_bot`.

## Formalization notes

In the bounded poset lemma (lines 358–365), the statement omits the hypothesis that `f` and `g`
are orthogonally adjoint, whereas the proof (lines 368–372) uses orthogonal adjointness in all
three parts; the formalized statements make `(hadj : OrthogonallyAdjoint f g)` explicit.
-/

public section

namespace Papers.arxiv_2608_29732

open Set

/-! ### Piecewise orthogonal adjoint constructions -/

section Piecewise

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- The canonical piecewise operator sending elements of `A` to `{⊥}` and elements outside `A`
to `orthCompl B`. -/
noncomputable def piecewiseOrthOp (A B : Set P) : PosetOp P :=
  fun a ↦ by classical exact if a ∈ A then {⊥} else orthCompl B

theorem piecewiseOrthOp_def (A B : Set P) :
    piecewiseOrthOp A B =
      fun a ↦ by classical exact if a ∈ A then {⊥} else orthCompl B := by
  rfl

theorem piecewiseOrthOp_apply (A B : Set P) (a : P) :
    piecewiseOrthOp A B a = by classical exact if a ∈ A then {⊥} else orthCompl B := by
  rfl

@[simp, grind =] lemma piecewiseOrthOp_of_mem {A B : Set P} {a : P} (ha : a ∈ A) :
    piecewiseOrthOp A B a = {⊥} := by
  simp [piecewiseOrthOp_apply, ha]

@[simp, grind =] lemma piecewiseOrthOp_of_notMem {A B : Set P} {a : P} (ha : a ∉ A) :
    piecewiseOrthOp A B a = orthCompl B := by
  simp [piecewiseOrthOp_apply, ha]

/-- Outside `A`, the orthogonal complement of `piecewiseOrthOp A B a` equals `B` whenever `B` is
`⊥`-closed. -/
theorem orthCompl_piecewiseOrthOp_of_notMem {A B : Set P} (hB : IsOrthClosed B) {a : P}
    (ha : a ∉ A) : orthCompl (piecewiseOrthOp A B a) = B := by
  rw [piecewiseOrthOp_of_notMem ha, (isOrthClosed_def B).mp hB]

/-- Piecewise construction of orthogonally adjoint operators: if `f` equals `{⊥}` on `A` and has
orthogonal complement `B` off `A`, while `g` equals `{⊥}` on `B` and has orthogonal complement
`A` off `B`, then `f` and `g` are orthogonally adjoint. -/
theorem orthogonallyAdjoint_of_piecewise {A B : Set P} {f g : PosetOp P}
    (hf_mem : ∀ a ∈ A, f a = {⊥}) (hf_notMem : ∀ a ∉ A, orthCompl (f a) = B)
    (hg_mem : ∀ b ∈ B, g b = {⊥}) (hg_notMem : ∀ b ∉ B, orthCompl (g b) = A) :
    OrthogonallyAdjoint f g := by
  rw [orthogonallyAdjoint_iff_mem_orthCompl]
  intro a b
  have hfa : b ∈ orthCompl (f a) ↔ a ∈ A ∨ b ∈ B := by
    by_cases ha : a ∈ A
    · simp [ha, hf_mem a ha]
    · simp [ha, hf_notMem a ha]
  have hgb : a ∈ orthCompl (g b) ↔ b ∈ B ∨ a ∈ A := by
    by_cases hb : b ∈ B
    · simp [hb, hg_mem b hb]
    · simp [hb, hg_notMem b hb]
  rw [hfa, hgb, or_comm]

/-- For `⊥`-closed subsets `A` and `B`, `piecewiseOrthOp A B` and `piecewiseOrthOp B A` are
orthogonally adjoint. -/
theorem orthogonallyAdjoint_piecewiseOrthOp {A B : Set P}
    (hA : IsOrthClosed A) (hB : IsOrthClosed B) :
    OrthogonallyAdjoint (piecewiseOrthOp A B) (piecewiseOrthOp B A) :=
  orthogonallyAdjoint_of_piecewise
    (fun _ ha ↦ piecewiseOrthOp_of_mem ha)
    (fun _ ha ↦ orthCompl_piecewiseOrthOp_of_notMem hB ha)
    (fun _ hb ↦ piecewiseOrthOp_of_mem hb)
    (fun _ hb ↦ orthCompl_piecewiseOrthOp_of_notMem hA hb)

/-- Converse of the piecewise construction: nonzero operators `f` and `g` satisfying the mutual
orthogonality equivalences outside `{⊥}` are orthogonally adjoint, their zero-value sets `A` and
`B` are `⊥`-closed, and `f` and `g` have orthogonal complements `B` off `A` and `A` off `B`. -/
theorem orthogonallyAdjoint_and_isOrthClosed_of_conditions {f g : PosetOp P}
    (hf0 : f ≠ zeroOp P) (hg0 : g ≠ zeroOp P)
    (h2 : ∀ x : P, f x ≠ {⊥} → ∀ y : P, SetOrth (f x) {y} ↔ g y = {⊥})
    (h3 : ∀ y : P, g y ≠ {⊥} → ∀ x : P, SetOrth {x} (g y) ↔ f x = {⊥}) :
    let A : Set P := {x | f x = {⊥}}
    let B : Set P := {y | g y = {⊥}}
    OrthogonallyAdjoint f g ∧ IsOrthClosed A ∧ IsOrthClosed B ∧
      (∀ a ∉ A, orthCompl (f a) = B) ∧ (∀ b ∉ B, orthCompl (g b) = A) := by
  intro A B
  have hadj : OrthogonallyAdjoint f g := by
    rw [orthogonallyAdjoint_def]
    intro a b
    by_cases ha : f a = {⊥} <;> by_cases hb : g b = {⊥}
    · simp [ha, hb]
    · simp only [ha, setOrth_bot_left, true_iff]
      exact (h3 b hb a).mpr ha
    · simp only [hb, setOrth_bot_right, iff_true]
      exact (h2 a ha b).mpr hb
    · exact ⟨fun h ↦ (hb ((h2 a ha b).mp h)).elim, fun h ↦ (ha ((h3 b hb a).mp h)).elim⟩
  have hfA : ∀ a ∉ A, orthCompl (f a) = B := by
    intro a ha
    ext y
    rw [mem_orthCompl_iff_setOrth, setOrth_comm]
    exact h2 a ha y
  have hgB : ∀ b ∉ B, orthCompl (g b) = A := by
    intro b hb
    ext x
    rw [mem_orthCompl_iff_setOrth]
    exact h3 b hb x
  have hx : ∃ x : P, x ∉ A := by
    by_contra! hall
    apply hf0
    funext x
    rw [zeroOp_apply]
    exact hall x
  obtain ⟨x, hx⟩ := hx
  have hy : ∃ y : P, y ∉ B := by
    by_contra! hall
    apply hg0
    funext y
    rw [zeroOp_apply]
    exact hall y
  obtain ⟨y, hy⟩ := hy
  exact ⟨hadj, (isOrthClosed_iff_exists_orthCompl A).mpr ⟨g y, hgB y hy⟩,
    (isOrthClosed_iff_exists_orthCompl B).mpr ⟨f x, hfA x hx⟩, hfA, hgB⟩

/-- For proper subsets `A` and `B`, any operators `f` and `g` constructed piecewise from `A` and
`B` are nonzero, satisfy the mutual orthogonality equivalences outside `{⊥}`, and have zero-value
sets equal to `A` and `B`. -/
theorem piecewise_satisfies_conditions_of_ne_univ {A B : Set P} {f g : PosetOp P}
    (hA : A ≠ Set.univ) (hB : B ≠ Set.univ)
    (hf_mem : ∀ a ∈ A, f a = {⊥}) (hf_notMem : ∀ a ∉ A, orthCompl (f a) = B)
    (hg_mem : ∀ b ∈ B, g b = {⊥}) (hg_notMem : ∀ b ∉ B, orthCompl (g b) = A) :
    f ≠ zeroOp P ∧ g ≠ zeroOp P ∧
      (∀ x : P, f x ≠ {⊥} → ∀ y : P, SetOrth (f x) {y} ↔ g y = {⊥}) ∧
      (∀ y : P, g y ≠ {⊥} → ∀ x : P, SetOrth {x} (g y) ↔ f x = {⊥}) ∧
      {x | f x = {⊥}} = A ∧ {y | g y = {⊥}} = B := by
  have hzeroA : {x : P | f x = {⊥}} = A := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ hf_mem x hx⟩
    by_contra hxA
    apply hB
    calc B = orthCompl (f x) := (hf_notMem x hxA).symm
      _ = orthCompl ({⊥} : Set P) := by rw [hx]
      _ = Set.univ := orthCompl_singleton_bot
  have hzeroB : {y : P | g y = {⊥}} = B := by
    ext y
    refine ⟨fun hy ↦ ?_, fun hy ↦ hg_mem y hy⟩
    by_contra hyB
    apply hA
    calc A = orthCompl (g y) := (hg_notMem y hyB).symm
      _ = orthCompl ({⊥} : Set P) := by rw [hy]
      _ = Set.univ := orthCompl_singleton_bot
  have hf0 : f ≠ zeroOp P := by
    intro hf
    apply hA
    rw [← hzeroA]
    ext x
    simp [hf]
  have hg0 : g ≠ zeroOp P := by
    intro hg
    apply hB
    rw [← hzeroB]
    ext y
    simp [hg]
  have h2 : ∀ x : P, f x ≠ {⊥} → ∀ y : P, SetOrth (f x) {y} ↔ g y = {⊥} := by
    intro x hx y
    have hxA : x ∉ A := fun hxA ↦ hx (hf_mem x hxA)
    rw [setOrth_comm, ← mem_orthCompl_iff_setOrth, hf_notMem x hxA]
    change y ∈ B ↔ y ∈ {z : P | g z = {⊥}}
    rw [hzeroB]
  have h3 : ∀ y : P, g y ≠ {⊥} → ∀ x : P, SetOrth {x} (g y) ↔ f x = {⊥} := by
    intro y hy x
    have hyB : y ∉ B := fun hyB ↦ hy (hg_mem y hyB)
    rw [← mem_orthCompl_iff_setOrth, hg_notMem y hyB]
    change x ∈ A ↔ x ∈ {z : P | f z = {⊥}}
    rw [hzeroA]
  exact ⟨hf0, hg0, h2, h3, hzeroA, hzeroB⟩

/-- Specialization of `piecewise_satisfies_conditions_of_ne_univ` to `piecewiseOrthOp A B` and
`piecewiseOrthOp B A` for proper `⊥`-closed subsets `A` and `B`. -/
theorem piecewiseOrthOp_satisfies_conditions {A B : Set P}
    (hA_closed : IsOrthClosed A) (hB_closed : IsOrthClosed B)
    (hA_univ : A ≠ Set.univ) (hB_univ : B ≠ Set.univ) :
    piecewiseOrthOp A B ≠ zeroOp P ∧ piecewiseOrthOp B A ≠ zeroOp P ∧
      (∀ x : P, piecewiseOrthOp A B x ≠ {⊥} →
        ∀ y : P, SetOrth (piecewiseOrthOp A B x) {y} ↔ piecewiseOrthOp B A y = {⊥}) ∧
      (∀ y : P, piecewiseOrthOp B A y ≠ {⊥} →
        ∀ x : P, SetOrth {x} (piecewiseOrthOp B A y) ↔ piecewiseOrthOp A B x = {⊥}) ∧
      {x | piecewiseOrthOp A B x = {⊥}} = A ∧ {y | piecewiseOrthOp B A y = {⊥}} = B :=
  piecewise_satisfies_conditions_of_ne_univ hA_univ hB_univ
    (fun _ ha ↦ piecewiseOrthOp_of_mem ha)
    (fun _ ha ↦ orthCompl_piecewiseOrthOp_of_notMem hB_closed ha)
    (fun _ hb ↦ piecewiseOrthOp_of_mem hb)
    (fun _ hb ↦ orthCompl_piecewiseOrthOp_of_notMem hA_closed hb)

end Piecewise

/-! ### Double orthogonal complement and maximal elements under ACC -/

section DoubleOrthComplMax

variable {P : Type*} [PartialOrder P] [OrderBot P]

/-- For the operator `y ↦ orthCompl (orthCompl {y})`, the orthogonal complement of its image on a
subset `S` equals `orthCompl S`. -/
theorem orthCompl_opImage_doubleOrthCompl (S : Set P) :
    orthCompl (opImage (fun y : P ↦ orthCompl (orthCompl {y})) S) = orthCompl S := by
  ext z
  rw [mem_orthCompl_iff, mem_orthCompl_iff]
  simp only [mem_opImage_iff, forall_exists_index, and_imp]
  refine ⟨fun h y hy ↦ h y y hy (subset_orthCompl_orthCompl {y} (mem_singleton y)),
    fun h w y hy hw ↦ ?_⟩
  have hz : z ∈ orthCompl {y} := mem_orthCompl_iff.mpr fun u hu ↦ by
    rw [mem_singleton_iff.mp hu]
    exact h y hy
  exact (mem_orthCompl_iff.mp hw z hz).symm

/-- Under the ascending chain condition, iterating maximal elements and orthogonal complements via
`f y = orthCompl (orthCompl {y})` yields `Order.maximalElements (orthCompl (orthCompl {x}))`. -/
theorem maxOp_orthCompl_opImage_doubleOrthCompl_eq [WellFoundedGT P] (x : P) :
    Order.maximalElements
        (orthCompl
          (opImage (fun y : P ↦ orthCompl (orthCompl {y}))
            (Order.maximalElements (orthCompl {x})))) =
      Order.maximalElements (orthCompl (orthCompl {x})) := by
  rw [orthCompl_opImage_doubleOrthCompl, orthCompl_maximalElements_eq]

/-- Under the ascending chain condition, `f x = orthCompl (orthCompl {x})` is orthogonally
adjoint to `x ↦ Order.maximalElements (orthCompl (opImage f ...))` obtained by taking maximal
elements of `orthCompl {x}`. -/
theorem orthogonallyAdjoint_doubleOrthCompl_maxOp [WellFoundedGT P] :
    let f : PosetOp P := fun x ↦ orthCompl (orthCompl {x})
    let g : PosetOp P :=
      fun x ↦
        Order.maximalElements (orthCompl (opImage f (Order.maximalElements (orthCompl {x}))))
    OrthogonallyAdjoint f g := by
  intro f g
  have hg : g = maxOp f := by
    funext x
    rw [maxOp_apply]
    exact maxOp_orthCompl_opImage_doubleOrthCompl_eq x
  rw [hg, orthogonallyAdjoint_comm, ← orthogonallyAdjoint_maxOp_iff]
  exact orthogonallyAdjoint_doubleOrthCompl

end DoubleOrthComplMax

/-! ### Bounded posets -/

section BoundedOrder

variable {P : Type*} [PartialOrder P] [BoundedOrder P]

/-- In a bounded poset, the orthogonal complement of `{⊤}` is `{⊥}`. -/
@[simp, grind =] lemma orthCompl_singleton_top : orthCompl ({⊤} : Set P) = {⊥} := by
  ext x
  simp only [mem_orthCompl_iff, mem_singleton_iff, forall_eq, disjoint_top]

/-- On a bounded poset, orthogonally adjoint operators map `⊥` inside `{⊥}`. -/
theorem bounded_orthogonallyAdjoint_bot {f g : PosetOp P} (hadj : OrthogonallyAdjoint f g) :
    f ⊥ ⊆ {⊥} ∧ g ⊥ ⊆ {⊥} := by
  rw [orthogonallyAdjoint_iff_subset_orthCompl] at hadj
  refine ⟨?_, ?_⟩
  · have h : f ⊥ ⊆ orthCompl ({⊤} : Set P) := (hadj ⊥ ⊤).mpr (by simp)
    simpa using h
  · have h : g ⊥ ⊆ orthCompl ({⊤} : Set P) := (hadj ⊤ ⊥).mp (by simp)
    simpa using h

/-- On a bounded poset, for orthogonally adjoint operators `f` and `g`, `f a ⊆ {⊥}` if and only
if `g ⊤ ⊆ orthCompl {a}`. -/
theorem bounded_orthogonallyAdjoint_subset_bot_iff {f g : PosetOp P}
    (hadj : OrthogonallyAdjoint f g) (a : P) :
    f a ⊆ {⊥} ↔ g ⊤ ⊆ orthCompl {a} := by
  rw [← orthCompl_singleton_top, (orthogonallyAdjoint_iff_subset_orthCompl f g).mp hadj a ⊤]

/-- On a bounded poset, for orthogonally adjoint operators `f` and `g`, the condition `f a ⊆ {⊥}`
is antitone in `a`. -/
theorem bounded_orthogonallyAdjoint_anti_subset_bot {f g : PosetOp P}
    (hadj : OrthogonallyAdjoint f g) {a b : P} (hab : a ≤ b) (hb : f b ⊆ {⊥}) :
    f a ⊆ {⊥} := by
  rw [bounded_orthogonallyAdjoint_subset_bot_iff hadj] at hb ⊢
  refine hb.trans (fun x hx ↦ mem_orthCompl_iff.mpr fun y hy ↦ ?_)
  rw [mem_singleton_iff.mp hy]
  exact (mem_orthCompl_iff.mp hx b (mem_singleton b)).mono_right hab

end BoundedOrder

end Papers.arxiv_2608_29732
