module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Callum Barber, Nik Ruškuc, "Comparing
   Numbers of Diagonal Subsemigroups and Congruences for Semigroups", arXiv:2602.17286,
   https://arxiv.org/abs/2602.17286. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Semigroup.ReesMatrixCongruence
public import Papers.arxiv_2602_17286.Basic

import Mathlib.Basic.Finite.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# Diagonal Subsemigroups on Rees Matrix Semigroups

Classification of diagonal subsemigroups on a Rees matrix semigroup
$\mathcal{M}[G; I, \Lambda; P]$ over a DSC group $G$ in terms of linked reflexive triples,
following Section 2 of Barber and Ruškuc (`arXiv:2602.17286`).

Preston's congruence classification (`Semigroup.ReesMatrix.conEquivLinkedEquivTriple`) is imported
directly from `PaperLib.GroupTheory.Semigroup.ReesMatrixCongruence` and connected here to the
diagonal subsemigroup classification via `LinkedReflTriple.ofLinkedEquivTriple`. All results are
proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_17286.LinkedReflTriple`: linked reflexive triples `(N, S, T)` for a Rees
  matrix semigroup, together with `LinkedReflTriple.instFinite` and
  `LinkedReflTriple.ofLinkedEquivTriple`.
- `Papers.arxiv_2602_17286.reesMatrix_inv_rel_of_diagSubsemigroup`: closure of an
  $\mathcal{H}$-class restriction under inversion when `G` is DSC.
- `Papers.arxiv_2602_17286.linkedReflTripleOfDiag`: the linked reflexive triple
  `(N_ρ, ρ_I, ρ_Λ)` extracted from a diagonal subsemigroup `ρ`.
- `Papers.arxiv_2602_17286.diagSubsemigroupOfLinkedReflTriple`: the diagonal subsemigroup
  `ρ_{N, S, T}` induced by a linked reflexive triple `(N, S, T)`.
- `Papers.arxiv_2602_17286.linkedReflTripleOfDiag_diagSubsemigroupOfLinkedReflTriple`,
  `Papers.arxiv_2602_17286.diagSubsemigroupOfLinkedReflTriple_linkedReflTripleOfDiag`,
  `Papers.arxiv_2602_17286.diagSubsemigroupEquivLinkedReflTriple`: mutual inverse bijection
  between diagonal subsemigroups on `ReesMatrix G I Λ P` and linked reflexive triples.

## Source correspondence

- `Ratio.tex` (`arXiv:2602.17286`), Section 2:
  - Theorem `\label{Cong Classification}`: `Semigroup.ReesMatrix.conEquivLinkedEquivTriple`,
    compatibility in `diagSubsemigroupOfLinkedReflTriple_ofLinkedEquivTriple` and
    `linkedReflTripleOfDiag_ofCon`.
  - Linked reflexive triples: `LinkedReflTriple`.
  - Lemma `\label{Use of DSC}`: `reesMatrix_inv_rel_of_diagSubsemigroup`.
  - Lemma extracting `(N_ρ, ρ_I, ρ_Λ)`: `linkedReflTripleOfDiag`.
  - Lemma `\label{linked gives diagsubsemi}`: `diagSubsemigroupOfLinkedReflTriple`.
  - Roundtrip lemmas: `linkedReflTripleOfDiag_diagSubsemigroupOfLinkedReflTriple` and
    `diagSubsemigroupOfLinkedReflTriple_linkedReflTripleOfDiag`.
  - Theorem `\label{diag classification}`: `diagSubsemigroupEquivLinkedReflTriple`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_17286

open Semigroup

/-! ### 1. Linked Reflexive Triples -/

/-- A linked reflexive triple `(N, S, T)` for a Rees matrix semigroup
$\mathcal{M}[G; I, \Lambda; P]$: a normal subgroup `N` of `G` together with reflexive relations
`S` on `I` and `T` on `Λ` satisfying the linking condition with respect to `P`. -/
@[ext]
structure LinkedReflTriple {G I Λ : Type*} [Group G] (P : Λ → I → G) where
  /-- The normal subgroup `N ⊴ G`. -/
  normal : Subgroup G
  /-- Proof that `normal` is normal in `G`. -/
  isNormal : normal.Normal
  /-- The reflexive row relation `S` on `I`. -/
  rowRel : I → I → Prop
  /-- Reflexivity of `rowRel`. -/
  rowRefl : ∀ i : I, rowRel i i
  /-- The reflexive column relation `T` on `Λ`. -/
  colRel : Λ → Λ → Prop
  /-- Reflexivity of `colRel`. -/
  colRefl : ∀ l : Λ, colRel l l
  /-- Compatibility of `(normal, rowRel, colRel)` with the sandwich matrix `P`. -/
  linked : ReesMatrix.IsLinked P normal rowRel colRel

namespace LinkedReflTriple

variable {G I Λ : Type*} [Group G] {P : Λ → I → G}

/-- Finiteness of the set of linked reflexive triples for a finite Rees matrix semigroup. -/
instance instFinite [Finite G] [Finite I] [Finite Λ] : Finite (LinkedReflTriple P) := by
  let f : LinkedReflTriple P → Set G × (I → I → Prop) × (Λ → Λ → Prop) :=
    fun t ↦ ((t.normal : Set G), t.rowRel, t.colRel)
  refine Finite.of_injective f fun t₁ t₂ h ↦ ?_
  have h₁ : (t₁.normal : Set G) = (t₂.normal : Set G) := congrArg Prod.fst h
  have h₂ : t₁.rowRel = t₂.rowRel := congrArg (fun p ↦ p.2.1) h
  have h₃ : t₁.colRel = t₂.colRel := congrArg (fun p ↦ p.2.2) h
  exact LinkedReflTriple.ext (SetLike.coe_injective h₁) h₂ h₃

/-- Every linked equivalence triple is in particular a linked reflexive triple. -/
def ofLinkedEquivTriple (t : ReesMatrix.LinkedEquivTriple P) : LinkedReflTriple P where
  normal := t.normal
  isNormal := t.isNormal
  rowRel := t.rowRel
  rowRefl := t.rowRel.iseqv.refl
  colRel := t.colRel
  colRefl := t.colRel.iseqv.refl
  linked := t.linked

@[simp]
theorem ofLinkedEquivTriple_normal (t : ReesMatrix.LinkedEquivTriple P) :
    (ofLinkedEquivTriple t).normal = t.normal := by rfl

@[simp]
theorem ofLinkedEquivTriple_rowRel (t : ReesMatrix.LinkedEquivTriple P) (i j : I) :
    (ofLinkedEquivTriple t).rowRel i j ↔ t.rowRel i j := by rfl

@[simp]
theorem ofLinkedEquivTriple_colRel (t : ReesMatrix.LinkedEquivTriple P) (l m : Λ) :
    (ofLinkedEquivTriple t).colRel l m ↔ t.colRel l m := by rfl

/-- The embedding of linked equivalence triples into linked reflexive triples is injective. -/
theorem ofLinkedEquivTriple_injective :
    Function.Injective (ofLinkedEquivTriple (P := P)) := by
  intro t₁ t₂ h
  apply ReesMatrix.LinkedEquivTriple.ext
  · exact congrArg LinkedReflTriple.normal h
  · ext i j
    exact iff_of_eq (congrFun (congrFun (congrArg LinkedReflTriple.rowRel h) i) j)
  · ext l m
    exact iff_of_eq (congrFun (congrFun (congrArg LinkedReflTriple.colRel h) l) m)

end LinkedReflTriple

/-! ### 2. Inversion Within an $\mathcal{H}$-Class Over a DSC Group -/

private theorem reesMatrix_symm_hClass {G I Λ : Type*} [Group G] {P : Λ → I → G}
    (hG : IsDSC G) (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) {i : I} {g h : G} {l : Λ}
    (hrel : ρ ⟨i, g, l⟩ ⟨i, h, l⟩) : ρ ⟨i, h, l⟩ ⟨i, g, l⟩ := by
  have hH : IsDSC (ReesMatrix.hClassSubsemigroup P i l) :=
    isDSC_of_mulEquiv (ReesMatrix.hClassMulEquiv P i l) hG
  have hmemg : (⟨i, g, l⟩ : ReesMatrix G I Λ P) ∈ ReesMatrix.hClassSubsemigroup P i l :=
    ReesMatrix.mem_hClassSubsemigroup_iff.mpr ⟨rfl, rfl⟩
  have hmemh : (⟨i, h, l⟩ : ReesMatrix G I Λ P) ∈ ReesMatrix.hClassSubsemigroup P i l :=
    ReesMatrix.mem_hClassSubsemigroup_iff.mpr ⟨rfl, rfl⟩
  have hsymm := (isDSC_iff.mp hH (ρ.restrict (ReesMatrix.hClassSubsemigroup P i l))).symm
    (x := ⟨⟨i, g, l⟩, hmemg⟩) (y := ⟨⟨i, h, l⟩, hmemh⟩)
    ((DiagSubsemigroup.restrict_apply _ _ _ _).mpr hrel)
  exact (DiagSubsemigroup.restrict_apply _ _ _ _).mp hsymm

/-- If `G` is a DSC group and `ρ` is a diagonal subsemigroup of `ReesMatrix G I Λ P`, then
`(i, g, l) ρ (i, h, l)` implies `(i, g⁻¹, l) ρ (i, h⁻¹, l)`. -/
theorem reesMatrix_inv_rel_of_diagSubsemigroup {G I Λ : Type*} [Group G] {P : Λ → I → G}
    (hG : IsDSC G) (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) {i : I} {g h : G} {l : Λ}
    (hrel : ρ ⟨i, g, l⟩ ⟨i, h, l⟩) : ρ ⟨i, g⁻¹, l⟩ ⟨i, h⁻¹, l⟩ := by
  have hsymm : ρ ⟨i, h, l⟩ ⟨i, g, l⟩ := reesMatrix_symm_hClass hG ρ hrel
  have h1 := ρ.mul (ρ.refl (⟨i, g⁻¹ * (P l i)⁻¹, l⟩ : ReesMatrix G I Λ P)) hsymm
  have h2 := ρ.mul h1 (ρ.refl (⟨i, (P l i)⁻¹ * h⁻¹, l⟩ : ReesMatrix G I Λ P))
  simpa [mul_assoc] using h2

/-! ### 3. The Triple Extracted from a Diagonal Subsemigroup -/

private def normalSubgroupOfDiag {G I Λ : Type*} [Group G] (hG : IsDSC G) (P : Λ → I → G)
    (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) : Subgroup G where
  carrier := ReesMatrix.normalSetOfRel P ρ
  one_mem' := (ReesMatrix.mem_normalSetOfRel_iff P ρ 1).mpr fun _ _ ↦ ρ.refl _
  mul_mem' {g h} hg hh := by
    rw [ReesMatrix.mem_normalSetOfRel_iff] at hg hh ⊢
    intro i l
    have h1 := ρ.mul (hg i l) (ρ.refl (⟨i, (P l i)⁻¹ * (P l i)⁻¹, l⟩ : ReesMatrix G I Λ P))
    have h2 := ρ.mul h1 (hh i l)
    simpa [mul_assoc] using h2
  inv_mem' {g} hg := by
    rw [ReesMatrix.mem_normalSetOfRel_iff] at hg ⊢
    intro i l
    simpa using reesMatrix_inv_rel_of_diagSubsemigroup hG ρ (hg i l)

private theorem normalSubgroupOfDiag_normal {G I Λ : Type*} [Group G] (hG : IsDSC G)
    (P : Λ → I → G) (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) :
    (normalSubgroupOfDiag hG P ρ).Normal where
  conj_mem g hg x := by
    change g ∈ ReesMatrix.normalSetOfRel P ρ at hg
    change x * g * x⁻¹ ∈ ReesMatrix.normalSetOfRel P ρ
    rw [ReesMatrix.mem_normalSetOfRel_iff] at hg ⊢
    intro i l
    have h1 := ρ.mul (ρ.refl (⟨i, x * (P l i)⁻¹, l⟩ : ReesMatrix G I Λ P)) (hg i l)
    have h2 := ρ.mul h1 (ρ.refl (⟨i, (P l i)⁻¹ * x⁻¹, l⟩ : ReesMatrix G I Λ P))
    simpa [mul_assoc] using h2

/-- The linked reflexive triple `(N_ρ, ρ_I, ρ_Λ)` extracted from a diagonal subsemigroup `ρ` on
`ReesMatrix G I Λ P` when `G` is DSC. -/
def linkedReflTripleOfDiag {G I Λ : Type*} [Group G] (hG : IsDSC G) (P : Λ → I → G)
    (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) : LinkedReflTriple P where
  normal := normalSubgroupOfDiag hG P ρ
  isNormal := normalSubgroupOfDiag_normal hG P ρ
  rowRel := ReesMatrix.rowRelOfRel P ρ
  rowRefl i := (ReesMatrix.rowRelOfRel_iff P ρ i i).mpr fun _ ↦ ρ.refl _
  colRel := ReesMatrix.colRelOfRel P ρ
  colRefl l := (ReesMatrix.colRelOfRel_iff P ρ l l).mpr fun _ ↦ ρ.refl _
  linked := by
    rw [ReesMatrix.isLinked_iff]
    constructor
    · intro i j l m hS
      change ReesMatrix.extract P l m i j ∈ ReesMatrix.normalSetOfRel P ρ
      rw [ReesMatrix.mem_normalSetOfRel_iff]
      intro k ν
      have h1 := ρ.mul (ρ.refl (⟨k, 1, l⟩ : ReesMatrix G I Λ P))
        ((ReesMatrix.rowRelOfRel_iff P ρ i j).mp hS m)
      have h2 := ρ.mul h1 (ρ.refl (⟨j, (P l j)⁻¹, ν⟩ : ReesMatrix G I Λ P))
      simpa [ReesMatrix.extract_def, mul_assoc] using h2
    · intro i j l m hT
      change ReesMatrix.extract P l m i j ∈ ReesMatrix.normalSetOfRel P ρ
      rw [ReesMatrix.mem_normalSetOfRel_iff]
      intro k ν
      have h1 := ρ.mul (ρ.refl (⟨k, 1, l⟩ : ReesMatrix G I Λ P))
        ((ReesMatrix.colRelOfRel_iff P ρ l m).mp hT i)
      have h2 := ρ.mul h1 (ρ.refl (⟨j, (P l j)⁻¹, ν⟩ : ReesMatrix G I Λ P))
      have h3 : ρ ⟨k, 1, ν⟩ ⟨k, ReesMatrix.extract P l m i j, ν⟩ := by
        simpa [ReesMatrix.extract_def, mul_assoc] using h2
      exact reesMatrix_symm_hClass hG ρ h3

@[simp]
theorem mem_linkedReflTripleOfDiag_normal_iff {G I Λ : Type*} [Group G] (hG : IsDSC G)
    (P : Λ → I → G) (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) (g : G) :
    g ∈ (linkedReflTripleOfDiag hG P ρ).normal ↔ ∀ i l, ρ ⟨i, g, l⟩ ⟨i, 1, l⟩ := by
  exact ReesMatrix.mem_normalSetOfRel_iff P ρ g

@[simp]
theorem linkedReflTripleOfDiag_rowRel_iff {G I Λ : Type*} [Group G] (hG : IsDSC G)
    (P : Λ → I → G) (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) (i j : I) :
    (linkedReflTripleOfDiag hG P ρ).rowRel i j ↔
      ∀ l, ρ ⟨i, (P l i)⁻¹, l⟩ ⟨j, (P l j)⁻¹, l⟩ := by
  exact ReesMatrix.rowRelOfRel_iff P ρ i j

@[simp]
theorem linkedReflTripleOfDiag_colRel_iff {G I Λ : Type*} [Group G] (hG : IsDSC G)
    (P : Λ → I → G) (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) (l m : Λ) :
    (linkedReflTripleOfDiag hG P ρ).colRel l m ↔
      ∀ i, ρ ⟨i, (P l i)⁻¹, l⟩ ⟨i, (P m i)⁻¹, m⟩ := by
  exact ReesMatrix.colRelOfRel_iff P ρ l m

/-- Compatibility of `linkedReflTripleOfDiag` with Preston's congruence triple extraction. -/
theorem linkedReflTripleOfDiag_ofCon {G I Λ : Type*} [Group G] (hG : IsDSC G) (P : Λ → I → G)
    (c : Con (ReesMatrix G I Λ P)) :
    linkedReflTripleOfDiag hG P (DiagSubsemigroup.ofCon c) =
      LinkedReflTriple.ofLinkedEquivTriple (ReesMatrix.linkedEquivTripleOfCon P c) := by
  apply LinkedReflTriple.ext
  · ext g
    simp [ReesMatrix.mem_linkedEquivTripleOfCon_normal_iff]
  · funext i j
    exact propext (by
      simp [LinkedReflTriple.ofLinkedEquivTriple_rowRel,
        ReesMatrix.linkedEquivTripleOfCon_rowRel_r, ReesMatrix.rowRelOfRel_iff])
  · funext l m
    exact propext (by
      simp [LinkedReflTriple.ofLinkedEquivTriple_colRel,
        ReesMatrix.linkedEquivTripleOfCon_colRel_r, ReesMatrix.colRelOfRel_iff])

/-! ### 4. The Diagonal Subsemigroup Induced by a Linked Reflexive Triple -/

/-- The diagonal subsemigroup `ρ_{N, S, T}` on `ReesMatrix G I Λ P` induced by a linked reflexive
triple `t = (N, S, T)`. -/
def diagSubsemigroupOfLinkedReflTriple {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (t : LinkedReflTriple P) : DiagSubsemigroup (ReesMatrix G I Λ P) where
  r := ReesMatrix.relOfTriple P t.normal t.rowRel t.colRel
  refl' := ReesMatrix.relOfTriple_refl t.rowRefl t.colRefl
  mul' := have := t.isNormal; fun _ _ _ _ h₁ h₂ ↦ ReesMatrix.relOfTriple_mul h₁ h₂

@[simp]
theorem diagSubsemigroupOfLinkedReflTriple_apply {G I Λ : Type*} [Group G] (P : Λ → I → G)
    (t : LinkedReflTriple P) (x y : ReesMatrix G I Λ P) :
    diagSubsemigroupOfLinkedReflTriple P t x y ↔
      ReesMatrix.relOfTriple P t.normal t.rowRel t.colRel x y := by rfl

/-- Compatibility between the diagonal subsemigroup induced by a linked equivalence triple and
the congruence given by Preston's construction. -/
theorem diagSubsemigroupOfLinkedReflTriple_ofLinkedEquivTriple {G I Λ : Type*} [Group G]
    (P : Λ → I → G) (t : ReesMatrix.LinkedEquivTriple P) :
    diagSubsemigroupOfLinkedReflTriple P (LinkedReflTriple.ofLinkedEquivTriple t) =
      DiagSubsemigroup.ofCon (ReesMatrix.conOfLinkedEquivTriple P t) := by
  ext x y
  simp [ReesMatrix.conOfLinkedEquivTriple_apply]

/-! ### 5. Mutual Inverse Bijection -/

/-- Recovering a linked reflexive triple from its induced diagonal subsemigroup. -/
theorem linkedReflTripleOfDiag_diagSubsemigroupOfLinkedReflTriple {G I Λ : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (hG : IsDSC G) (P : Λ → I → G) (t : LinkedReflTriple P) :
    linkedReflTripleOfDiag hG P (diagSubsemigroupOfLinkedReflTriple P t) = t := by
  have := t.isNormal
  have hrel : ⇑(diagSubsemigroupOfLinkedReflTriple P t) =
      ReesMatrix.relOfTriple P t.normal t.rowRel t.colRel := by
    funext x y
    exact propext (diagSubsemigroupOfLinkedReflTriple_apply P t x y)
  apply LinkedReflTriple.ext
  · ext g
    have h := Set.ext_iff.mp
      (ReesMatrix.normalSetOfRel_relOfTriple (P := P) (N := t.normal) t.rowRefl t.colRefl) g
    simpa [ReesMatrix.mem_normalSetOfRel_iff, hrel] using h
  · funext i j
    have h := congrFun (congrFun
      (ReesMatrix.rowRelOfRel_relOfTriple (P := P) (N := t.normal) t.colRefl t.linked) i) j
    exact propext (by simpa [ReesMatrix.rowRelOfRel_iff, hrel] using iff_of_eq h)
  · funext l m
    have h := congrFun (congrFun
      (ReesMatrix.colRelOfRel_relOfTriple (P := P) (N := t.normal) t.rowRefl t.linked) l) m
    exact propext (by simpa [ReesMatrix.colRelOfRel_iff, hrel] using iff_of_eq h)

/-- Recovering a diagonal subsemigroup on `ReesMatrix G I Λ P` (over a DSC group `G`) from its
extracted linked reflexive triple. -/
theorem diagSubsemigroupOfLinkedReflTriple_linkedReflTripleOfDiag {G I Λ : Type*} [Group G]
    (hG : IsDSC G) (P : Λ → I → G) (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) :
    diagSubsemigroupOfLinkedReflTriple P (linkedReflTripleOfDiag hG P ρ) = ρ := by
  ext ⟨i, g, l⟩ ⟨j, h, m⟩
  rw [diagSubsemigroupOfLinkedReflTriple_apply, ReesMatrix.relOfTriple_iff]
  simp only [linkedReflTripleOfDiag_rowRel_iff, linkedReflTripleOfDiag_colRel_iff,
    mem_linkedReflTripleOfDiag_normal_iff]
  constructor
  · rintro ⟨hS, hT, hN⟩
    have h1 := ρ.mul (hS l) (ρ.refl (⟨i, (P l i)⁻¹ * (P l i)⁻¹, l⟩ : ReesMatrix G I Λ P))
    have h2 := ρ.mul h1 (hN i l i l)
    have h3 := ρ.mul h2 (ρ.refl (⟨j, h, m⟩ : ReesMatrix G I Λ P))
    have h4 := ρ.mul h3 (hT i)
    simpa [mul_assoc] using h4
  · intro hrel
    refine ⟨fun ν ↦ ?_, fun k ↦ ?_, fun k ν r ω ↦ ?_⟩
    · have h1 := ρ.mul (ρ.refl (⟨i, 1, ν⟩ : ReesMatrix G I Λ P)) hrel
      have h2 := ρ.mul h1 (ρ.refl (⟨i, P l i, l⟩ : ReesMatrix G I Λ P))
      have h3 : ρ ⟨i, P ν i * g * P l i * P l i, l⟩
          ⟨i, P ν j * h * P m i * P l i, l⟩ := by
        simpa [mul_assoc] using h2
      have hinv := reesMatrix_inv_rel_of_diagSubsemigroup hG ρ h3
      have h4 := ρ.mul hrel (ρ.refl (⟨i, 1, l⟩ : ReesMatrix G I Λ P))
      have h5 := ρ.mul h4 hinv
      have h6 := ρ.mul h5 (ρ.refl (⟨i, (P l i)⁻¹, ν⟩ : ReesMatrix G I Λ P))
      simpa [mul_inv_rev, mul_assoc] using h6
    · have h1 := ρ.mul (ρ.refl (⟨i, P l i, l⟩ : ReesMatrix G I Λ P)) hrel
      have h2 := ρ.mul h1 (ρ.refl (⟨k, 1, l⟩ : ReesMatrix G I Λ P))
      have h3 : ρ ⟨i, P l i * P l i * g * P l k, l⟩
          ⟨i, P l i * P l j * h * P m k, l⟩ := by
        simpa [mul_assoc] using h2
      have hinv := reesMatrix_inv_rel_of_diagSubsemigroup hG ρ h3
      have h4 := ρ.mul (ρ.refl (⟨k, (P l i)⁻¹, l⟩ : ReesMatrix G I Λ P)) hinv
      have h5 := ρ.mul h4 (ρ.refl (⟨i, 1, l⟩ : ReesMatrix G I Λ P))
      have h6 := ρ.mul h5 hrel
      simpa [mul_inv_rev, mul_assoc] using h6
    · have h1 := ρ.mul (ρ.refl (⟨r, 1, ν⟩ : ReesMatrix G I Λ P)) hrel
      have h2 := ρ.mul h1 (ρ.refl (⟨k, (P m k)⁻¹ * h⁻¹ * (P ν j)⁻¹, ω⟩ : ReesMatrix G I Λ P))
      simpa [mul_assoc] using h2

/-- Classification of diagonal subsemigroups on a Rees matrix semigroup over a DSC group:
for nonempty index sets `I` and `Λ`, diagonal subsemigroups on `ReesMatrix G I Λ P` are in
canonical bijection with linked reflexive triples. -/
def diagSubsemigroupEquivLinkedReflTriple {G I Λ : Type*} [Group G] [Nonempty I] [Nonempty Λ]
    (hG : IsDSC G) (P : Λ → I → G) :
    DiagSubsemigroup (ReesMatrix G I Λ P) ≃ LinkedReflTriple P where
  toFun := linkedReflTripleOfDiag hG P
  invFun := diagSubsemigroupOfLinkedReflTriple P
  left_inv := diagSubsemigroupOfLinkedReflTriple_linkedReflTripleOfDiag hG P
  right_inv := linkedReflTripleOfDiag_diagSubsemigroupOfLinkedReflTriple hG P

@[simp]
theorem diagSubsemigroupEquivLinkedReflTriple_apply {G I Λ : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (hG : IsDSC G) (P : Λ → I → G)
    (ρ : DiagSubsemigroup (ReesMatrix G I Λ P)) :
    diagSubsemigroupEquivLinkedReflTriple hG P ρ = linkedReflTripleOfDiag hG P ρ := by rfl

@[simp]
theorem diagSubsemigroupEquivLinkedReflTriple_symm_apply {G I Λ : Type*} [Group G]
    [Nonempty I] [Nonempty Λ] (hG : IsDSC G) (P : Λ → I → G) (t : LinkedReflTriple P) :
    (diagSubsemigroupEquivLinkedReflTriple hG P).symm t =
      diagSubsemigroupOfLinkedReflTriple P t := by rfl

end Papers.arxiv_2602_17286
