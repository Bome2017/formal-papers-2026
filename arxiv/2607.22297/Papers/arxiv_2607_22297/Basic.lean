module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Alderson, "On the Maximality of
   Additive Codes", arXiv:2607.22297 (v1), https://arxiv.org/abs/2607.22297. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.Subspace
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# General Codes, Additive Codes, and Projective/Dual Systems

This module formalizes Section 1 and the first part of Section 2 ("The Geometry") of Alderson
(`arXiv:2607.22297v1`), under standard Lean axioms:

1. General $(n, k, d)_q$-codes (`IsGeneralCode`, guarding `Set.hammingMinDist` with
   `C.Nontrivial`), coordinate puncturing, extensions, maximal codes, and isometric code
   equivalence (`AreCodesEquivalent`) via coordinate permutations and per-coordinate alphabet
   bijections (`rem:equiv`).
2. Additive $(n, k, d)_{q^m/q}$-codes (`IsAdditiveCode`) modeled as $F$-submodules of `Fin n → E`
   (whose underlying `AddSubgroup` is a `TauCeti.AdditiveCode E (Fin n)`), additive extensions,
   additive maximality, nondegeneracy, and faithfulness.
3. Coordinate linear maps `coordMap`, null flats `nullFlat`, dual systems `dualSystem`, coordinate
   matrices `coordMatrix`, coordinate flats `coordFlat`, projective systems `projSystem`, basis
   independence and collineation equivariance (`rem:welldef`), the coordinate-agreement lemma
   (`lem:agree`), point fold numbers (`foldNumber`), and polarity between coordinate flats and
   null flats (`rem:duality`).

## Main declarations

* `IsGeneralCode`, `punctureAtCoord`, `punctureLast`, `IsExtensionOf`, `IsExtendable`, `IsMaximal`
* `AreCodesEquivalent`, `AreCodesEquivalent.hammingMinDist_eq`,
  `AreCodesEquivalent.isExtendable_iff`, `AreCodesEquivalent.isMaximal_iff`
* `IsAdditiveCode`, `toTauCetiAdditiveCode`, `IsAdditivelyExtendable`, `IsAdditivelyMaximal`,
  `IsNondegenerateCode`, `IsFaithfulCode`, `IsFaithfulCode.isNondegenerateCode`
* `coordMap`, `nullFlat`, `dualSystem`, `coordMatrix`, `coordFlat`, `projSystem`
* `coordFlat_eq_of_basis`, `nullFlat_comp_linearEquiv`, `agree_coord_iff_mem_nullFlat`
* `foldNumber`, `hammingDist_encode_add_foldNumber`, `foldNumber_le_sub_dist`,
  `exists_foldNumber_eq_sub_dist`, `coordFlat_le_orthHyperplane_iff_mem_nullFlat`,
  `hammingNorm_encode_add_card_coordFlat_eq`

## Source correspondence

Citing `Additive-Extensions-Arxiv.tex` (`arXiv:2607.22297v1`):

* Section `\label{sec:intro}`, Remark `\label{rem:equiv}`: `IsGeneralCode`, `punctureAtCoord`,
  `punctureLast`, `IsExtensionOf`, `IsExtendable`, `IsMaximal`, `AreCodesEquivalent`,
  `AreCodesEquivalent.hammingMinDist_eq`, `AreCodesEquivalent.isExtendable_iff`,
  `AreCodesEquivalent.isMaximal_iff`, `IsAdditiveCode`, `IsAdditivelyExtendable`,
  `IsAdditivelyMaximal`, `IsMaximal.isAdditivelyMaximal`.
* Section `\label{sec:ABS}`, Remarks `\label{rem:BLPdict}`, `\label{rem:welldef}`,
  Lemma `\label{lem:agree}`, Remark `\label{rem:duality}`: `IsNondegenerateCode`,
  `IsFaithfulCode`, `coordMap`, `nullFlat`, `dualSystem`, `coordMatrix`, `coordFlat`,
  `projSystem`, `coordFlat_eq_of_basis`, `nullFlat_comp_linearEquiv`,
  `agree_coord_iff_mem_nullFlat`, `foldNumber`, `foldNumber_le_sub_dist`,
  `exists_foldNumber_eq_sub_dist`, `coordFlat_le_orthHyperplane_iff_mem_nullFlat`,
  `hammingNorm_encode_add_card_coordFlat_eq`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2607_22297

open scoped LinearAlgebra.Projectivization

/-! ### 1. General Codes, Extensions, and Equivalence -/

section GeneralCodes

/-- An $(n, k, d)_q$-code $C$ over an alphabet $\alpha$ of size $q$ with $k \le n$, $|C| = q^k$,
at least two distinct codewords (`C.Nontrivial`), and minimum Hamming distance $d$. -/
def IsGeneralCode (q n k d : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) : Prop :=
  Fintype.card α = q ∧ k ≤ n ∧ C.ncard = q ^ k ∧ C.Nontrivial ∧ Set.hammingMinDist C = d

/-- Definitional unfolding of `IsGeneralCode`. -/
theorem isGeneralCode_def (q n k d : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) :
    IsGeneralCode q n k d C =
      (Fintype.card α = q ∧ k ≤ n ∧ C.ncard = q ^ k ∧ C.Nontrivial ∧
        Set.hammingMinDist C = d) := by rfl

/-- Characterization of `IsGeneralCode`. -/
@[simp, grind =]
theorem isGeneralCode_iff {q n k d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} :
    IsGeneralCode q n k d C ↔
      Fintype.card α = q ∧ k ≤ n ∧ C.ncard = q ^ k ∧ C.Nontrivial ∧
        Set.hammingMinDist C = d := by rfl

/-- Every $(n, k, d)_q$-code satisfies $1 \le d$, $d \le n$, $1 \le k$, and $2 \le q$. -/
theorem IsGeneralCode.bounds {q n k d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} (hC : IsGeneralCode q n k d C) :
    1 ≤ d ∧ d ≤ n ∧ 1 ≤ k ∧ 2 ≤ q := by
  rw [isGeneralCode_iff] at hC
  rcases hC with ⟨_, _, hcard, hnt, hd⟩
  have hd_pos : 0 < d := by rw [← hd, Set.hammingMinDist_pos_iff]; exact hnt
  have hd_le : d ≤ n := by rw [← hd]; simpa using Set.hammingMinDist_le_card (C := C)
  have hcard_gt : 1 < q ^ k := by rwa [← hcard, Set.one_lt_ncard_iff_nontrivial]
  have hk_pos : 1 ≤ k := by
    by_contra hk0
    have hk_eq : k = 0 := by omega
    rw [hk_eq, pow_zero] at hcard_gt
    omega
  have hq_ge : 2 ≤ q := by
    by_contra hq1
    have hle : q ^ k ≤ 1 ^ k := Nat.pow_le_pow_left (by omega) k
    rw [one_pow] at hle
    omega
  exact ⟨hd_pos, hd_le, hk_pos, hq_ge⟩

/-- Deleting coordinate `j` from every codeword of `C : Set (Fin (n + 1) → α)`. -/
def punctureAtCoord {n : ℕ} {α : Type*} (j : Fin (n + 1))
    (C : Set (Fin (n + 1) → α)) : Set (Fin n → α) :=
  (fun w (i : Fin n) ↦ w (j.succAbove i)) '' C

/-- Definitional unfolding of `punctureAtCoord`. -/
theorem punctureAtCoord_def {n : ℕ} {α : Type*} (j : Fin (n + 1))
    (C : Set (Fin (n + 1) → α)) :
    punctureAtCoord j C = (fun w (i : Fin n) ↦ w (j.succAbove i)) '' C := by rfl

/-- Membership criterion for `punctureAtCoord`. -/
@[simp, grind =]
theorem mem_punctureAtCoord_iff {n : ℕ} {α : Type*} {j : Fin (n + 1)}
    {C : Set (Fin (n + 1) → α)} {y : Fin n → α} :
    y ∈ punctureAtCoord j C ↔ ∃ w ∈ C, ∀ i : Fin n, w (j.succAbove i) = y i := by
  simp only [punctureAtCoord_def, Set.mem_image, funext_iff]

/-- Deleting the last coordinate `Fin.last n` from every codeword. -/
def punctureLast {n : ℕ} {α : Type*} (C : Set (Fin (n + 1) → α)) : Set (Fin n → α) :=
  punctureAtCoord (Fin.last n) C

/-- Definitional unfolding of `punctureLast`. -/
theorem punctureLast_def {n : ℕ} {α : Type*} (C : Set (Fin (n + 1) → α)) :
    punctureLast C = punctureAtCoord (Fin.last n) C := by rfl

/-- Membership criterion for `punctureLast`. -/
@[simp, grind =]
theorem mem_punctureLast_iff {n : ℕ} {α : Type*} {C : Set (Fin (n + 1) → α)}
    {y : Fin n → α} :
    y ∈ punctureLast C ↔ ∃ w ∈ C, ∀ i : Fin n, w i.castSucc = y i := by
  simp [punctureLast_def, mem_punctureAtCoord_iff]

/-- A code `C'` of length `n + 1` is an extension of `C` of length `n` if `C` is a punctured
code of `C'` at some coordinate. -/
def IsExtensionOf {n : ℕ} {α : Type*} (C' : Set (Fin (n + 1) → α))
    (C : Set (Fin n → α)) : Prop :=
  ∃ j : Fin (n + 1), punctureAtCoord j C' = C

/-- Definitional unfolding of `IsExtensionOf`. -/
theorem isExtensionOf_def {n : ℕ} {α : Type*} (C' : Set (Fin (n + 1) → α))
    (C : Set (Fin n → α)) :
    IsExtensionOf C' C = ∃ j : Fin (n + 1), punctureAtCoord j C' = C := by rfl

/-- Characterization of `IsExtensionOf`. -/
@[simp, grind =]
theorem isExtensionOf_iff {n : ℕ} {α : Type*} {C' : Set (Fin (n + 1) → α)}
    {C : Set (Fin n → α)} :
    IsExtensionOf C' C ↔ ∃ j : Fin (n + 1), punctureAtCoord j C' = C := by rfl

/-- An $(n, k, d)_q$-code `C` is extendable if it admits an $(n + 1, k, d + 1)_q$-extension. -/
def IsExtendable (q n k d : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) : Prop :=
  ∃ C' : Set (Fin (n + 1) → α), IsGeneralCode q (n + 1) k (d + 1) C' ∧ IsExtensionOf C' C

/-- Definitional unfolding of `IsExtendable`. -/
theorem isExtendable_def (q n k d : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) :
    IsExtendable q n k d C =
      ∃ C' : Set (Fin (n + 1) → α),
        IsGeneralCode q (n + 1) k (d + 1) C' ∧ IsExtensionOf C' C := by rfl

/-- Characterization of `IsExtendable`. -/
@[simp, grind =]
theorem isExtendable_iff {q n k d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} :
    IsExtendable q n k d C ↔
      ∃ C' : Set (Fin (n + 1) → α),
        IsGeneralCode q (n + 1) k (d + 1) C' ∧ IsExtensionOf C' C := by rfl

/-- A code `C` is maximal if it is an $(n, k, d)_q$-code admitting no extension. -/
def IsMaximal (q n k d : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) : Prop :=
  IsGeneralCode q n k d C ∧ ¬ IsExtendable q n k d C

/-- Definitional unfolding of `IsMaximal`. -/
theorem isMaximal_def (q n k d : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (C : Set (Fin n → α)) :
    IsMaximal q n k d C = (IsGeneralCode q n k d C ∧ ¬ IsExtendable q n k d C) := by rfl

/-- Characterization of `IsMaximal`. -/
@[simp, grind =]
theorem isMaximal_iff {q n k d : ℕ} {α : Type*} [Fintype α] [DecidableEq α]
    {C : Set (Fin n → α)} :
    IsMaximal q n k d C ↔ IsGeneralCode q n k d C ∧ ¬ IsExtendable q n k d C := by rfl

/-- Two codes `C` and `C'` of length `n` over alphabets `α` and `α'` of equal size (`Nonempty
(α ≃ α')`) are equivalent if there exist a coordinate permutation `π` and bijections
`f j : α ≃ α'` carrying `C` onto `C'`. -/
def AreCodesEquivalent {n : ℕ} {α α' : Type*}
    (C : Set (Fin n → α)) (C' : Set (Fin n → α')) : Prop :=
  Nonempty (α ≃ α') ∧ ∃ (π : Equiv.Perm (Fin n)) (f : Fin n → α ≃ α'),
    (fun w (i : Fin n) ↦ f i (w (π i))) '' C = C'

/-- Definitional unfolding of `AreCodesEquivalent`. -/
theorem areCodesEquivalent_def {n : ℕ} {α α' : Type*}
    (C : Set (Fin n → α)) (C' : Set (Fin n → α')) :
    AreCodesEquivalent C C' =
      (Nonempty (α ≃ α') ∧ ∃ (π : Equiv.Perm (Fin n)) (f : Fin n → α ≃ α'),
        (fun w (i : Fin n) ↦ f i (w (π i))) '' C = C') := by rfl

/-- Characterization of `AreCodesEquivalent`. -/
@[simp, grind =]
theorem areCodesEquivalent_iff {n : ℕ} {α α' : Type*}
    {C : Set (Fin n → α)} {C' : Set (Fin n → α')} :
    AreCodesEquivalent C C' ↔
      Nonempty (α ≃ α') ∧ ∃ (π : Equiv.Perm (Fin n)) (f : Fin n → α ≃ α'),
        (fun w (i : Fin n) ↦ f i (w (π i))) '' C = C' := by rfl

/-- Code equivalence is reflexive. -/
theorem AreCodesEquivalent.refl {n : ℕ} {α : Type*} (C : Set (Fin n → α)) :
    AreCodesEquivalent C C := by
  rw [areCodesEquivalent_iff]
  exact ⟨⟨Equiv.refl _⟩, Equiv.refl _, fun _ ↦ Equiv.refl _, by simp⟩

/-- Code equivalence is symmetric. -/
theorem AreCodesEquivalent.symm {n : ℕ} {α α' : Type*}
    {C : Set (Fin n → α)} {C' : Set (Fin n → α')} (h : AreCodesEquivalent C C') :
    AreCodesEquivalent C' C := by
  rw [areCodesEquivalent_iff] at h ⊢
  obtain ⟨⟨e0⟩, π, f, hmap⟩ := h
  refine ⟨⟨e0.symm⟩, π.symm, fun i ↦ (f (π.symm i)).symm, ?_⟩
  rw [← hmap, Set.image_image]
  convert Set.image_id C using 2 with w
  ext i
  simp

/-- Code equivalence is transitive. -/
theorem AreCodesEquivalent.trans {n : ℕ} {α α' α'' : Type*}
    {C : Set (Fin n → α)} {C' : Set (Fin n → α')} {C'' : Set (Fin n → α'')}
    (h1 : AreCodesEquivalent C C') (h2 : AreCodesEquivalent C' C'') :
    AreCodesEquivalent C C'' := by
  rw [areCodesEquivalent_iff] at h1 h2 ⊢
  obtain ⟨⟨e1⟩, π1, f1, hmap1⟩ := h1
  obtain ⟨⟨e2⟩, π2, f2, hmap2⟩ := h2
  refine ⟨⟨e1.trans e2⟩, π2.trans π1, fun i ↦ (f1 (π2 i)).trans (f2 i), ?_⟩
  rw [← hmap2, ← hmap1, Set.image_image]
  rfl

private theorem map_equiv_injective {n : ℕ} {α α' : Type*}
    (π : Equiv.Perm (Fin n)) (f : Fin n → α ≃ α') :
    Function.Injective (fun (w : Fin n → α) (i : Fin n) ↦ f i (w (π i))) := by
  intro w1 w2 hw
  funext i
  have h1 := congrFun hw (π.symm i)
  simp only [Equiv.apply_symm_apply] at h1
  exact (f (π.symm i)).injective h1

/-- Equivalent codes have the same cardinality. -/
theorem AreCodesEquivalent.ncard_eq {n : ℕ} {α α' : Type*}
    {C : Set (Fin n → α)} {C' : Set (Fin n → α')} (h : AreCodesEquivalent C C') :
    C.ncard = C'.ncard := by
  rw [areCodesEquivalent_iff] at h
  obtain ⟨_, π, f, rfl⟩ := h
  exact (Set.ncard_image_of_injective C (map_equiv_injective π f)).symm

/-- Equivalent codes are simultaneously nontrivial. -/
theorem AreCodesEquivalent.nontrivial_iff {n : ℕ} {α α' : Type*}
    {C : Set (Fin n → α)} {C' : Set (Fin n → α')} (h : AreCodesEquivalent C C') :
    C.Nontrivial ↔ C'.Nontrivial := by
  rw [areCodesEquivalent_iff] at h
  obtain ⟨_, π, f, rfl⟩ := h
  exact ⟨fun hnt ↦ hnt.image (map_equiv_injective π f),
    fun ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, hne⟩ ↦ ⟨x, hx, y, hy, fun hxy ↦ hne (by rw [hxy])⟩⟩

/-- Code equivalence is an isometry for Hamming distance. -/
theorem AreCodesEquivalent.hammingDist_map {n : ℕ} {α α' : Type*}
    [DecidableEq α] [DecidableEq α'] (π : Equiv.Perm (Fin n)) (f : Fin n → α ≃ α')
    (w1 w2 : Fin n → α) :
    hammingDist (fun i ↦ f i (w1 (π i))) (fun i ↦ f i (w2 (π i))) = hammingDist w1 w2 := by
  have hcomp : hammingDist (fun i ↦ f i (w1 (π i))) (fun i ↦ f i (w2 (π i))) =
      hammingDist (fun i ↦ w1 (π i)) (fun i ↦ w2 (π i)) :=
    hammingDist_comp (fun i ↦ f i) fun i ↦ (f i).injective
  rw [hcomp]
  unfold hammingDist
  refine Finset.card_bij (fun i _ ↦ π i) (fun i hi ↦ by simpa using hi)
    (fun _ _ _ _ h ↦ π.injective h)
    (fun j hj ↦ ⟨π.symm j, by simpa using hj, π.apply_symm_apply j⟩)

/-- Equivalent codes have the same minimum Hamming distance. -/
theorem AreCodesEquivalent.hammingMinDist_eq {n : ℕ} {α α' : Type*}
    [DecidableEq α] [DecidableEq α'] {C : Set (Fin n → α)} {C' : Set (Fin n → α')}
    (h : AreCodesEquivalent C C') :
    Set.hammingMinDist C = Set.hammingMinDist C' := by
  rw [areCodesEquivalent_iff] at h
  obtain ⟨_, π, f, rfl⟩ := h
  exact (Set.hammingMinDist_image (fun w i ↦ f i (w (π i)))
    fun x _ y _ _ ↦ AreCodesEquivalent.hammingDist_map π f x y).symm

/-- Being an $(n, k, d)_q$-code is invariant under code equivalence. -/
theorem AreCodesEquivalent.isGeneralCode_iff {q n k d : ℕ} {α α' : Type*}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    {C : Set (Fin n → α)} {C' : Set (Fin n → α')} (h : AreCodesEquivalent C C') :
    IsGeneralCode q n k d C ↔ IsGeneralCode q n k d C' := by
  have hcard : Fintype.card α = Fintype.card α' := by
    have h1 := h
    rw [areCodesEquivalent_iff] at h1
    exact Fintype.card_congr h1.1.some
  rw [Papers.arxiv_2607_22297.isGeneralCode_iff,
    Papers.arxiv_2607_22297.isGeneralCode_iff, hcard, h.ncard_eq, h.nontrivial_iff,
    h.hammingMinDist_eq]

private theorem isExtendable_of_equiv {q n k d : ℕ} {β β' : Type*}
    [Fintype β] [DecidableEq β] [Fintype β'] [DecidableEq β']
    {D : Set (Fin n → β)} {D' : Set (Fin n → β')}
    (h : AreCodesEquivalent D D') (hex : IsExtendable q n k d D) :
    IsExtendable q n k d D' := by
  rw [areCodesEquivalent_iff] at h
  rw [isExtendable_iff] at hex ⊢
  obtain ⟨⟨g0⟩, π, f, hmap⟩ := h
  obtain ⟨E, hEcode, hext⟩ := hex
  rw [isExtensionOf_iff] at hext
  obtain ⟨j, hj⟩ := hext
  let toF : Fin (n + 1) → Fin (n + 1) :=
    fun i ↦ if hi : i = Fin.last n then j else j.succAbove (π (i.castPred hi))
  have htoF_inj : Function.Injective toF := by
    intro a b hab
    by_cases ha : a = Fin.last n <;> by_cases hb : b = Fin.last n
    · exact ha.trans hb.symm
    · simp only [toF, ha, hb, ↓reduceDIte] at hab
      exact absurd hab.symm (Fin.succAbove_ne j _)
    · simp only [toF, ha, hb, ↓reduceDIte] at hab
      exact absurd hab (Fin.succAbove_ne j _)
    · simp only [toF, ha, hb, ↓reduceDIte] at hab
      have h1 := π.injective (j.succAbove_right_injective hab)
      exact Fin.ext (by simpa [Fin.coe_castPred] using congrArg Fin.val h1)
  let π' : Equiv.Perm (Fin (n + 1)) :=
    Equiv.ofBijective toF (Finite.injective_iff_bijective.mp htoF_inj)
  let f' : Fin (n + 1) → β ≃ β' := fun i ↦
    if hi : i = Fin.last n then g0 else f (i.castPred hi)
  let E' : Set (Fin (n + 1) → β') := (fun w i ↦ f' i (w (π' i))) '' E
  have hEE' : AreCodesEquivalent E E' := by
    rw [areCodesEquivalent_iff]; exact ⟨⟨g0⟩, π', f', rfl⟩
  refine ⟨E', (hEE'.isGeneralCode_iff).mp hEcode, ?_⟩
  rw [isExtensionOf_iff]
  refine ⟨Fin.last n, ?_⟩
  rw [← hmap, ← hj]
  ext y
  simp only [mem_punctureAtCoord_iff, Set.mem_image, E']
  constructor
  · rintro ⟨w', ⟨w, hwE, rfl⟩, hw'⟩
    refine ⟨fun i ↦ w (j.succAbove i), ⟨w, hwE, fun _ ↦ rfl⟩, funext fun i ↦ ?_⟩
    have h1 := hw' i
    have hi : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
    simp only [Fin.succAbove_last, π', f', Equiv.ofBijective_apply, toF, hi, ↓reduceDIte,
      Fin.castPred_castSucc] at h1
    exact h1
  · rintro ⟨y0, ⟨w, hwE, hy0⟩, hy⟩
    refine ⟨fun i ↦ f' i (w (π' i)), ⟨w, hwE, rfl⟩, fun i ↦ ?_⟩
    have hi : i.castSucc ≠ Fin.last n := Fin.castSucc_ne_last i
    rw [← hy]
    simp only [Fin.succAbove_last, π', f', Equiv.ofBijective_apply, toF, hi, ↓reduceDIte,
      Fin.castPred_castSucc]
    exact congrArg (f i) (hy0 (π i))

/-- Extendability is invariant under code equivalence (`rem:equiv`). -/
theorem AreCodesEquivalent.isExtendable_iff {q n k d : ℕ} {α α' : Type*}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    {C : Set (Fin n → α)} {C' : Set (Fin n → α')} (h : AreCodesEquivalent C C') :
    IsExtendable q n k d C ↔ IsExtendable q n k d C' :=
  ⟨isExtendable_of_equiv h, isExtendable_of_equiv h.symm⟩

/-- Maximality is invariant under code equivalence. -/
theorem AreCodesEquivalent.isMaximal_iff {q n k d : ℕ} {α α' : Type*}
    [Fintype α] [DecidableEq α] [Fintype α'] [DecidableEq α']
    {C : Set (Fin n → α)} {C' : Set (Fin n → α')} (h : AreCodesEquivalent C C') :
    IsMaximal q n k d C ↔ IsMaximal q n k d C' := by
  rw [Papers.arxiv_2607_22297.isMaximal_iff, Papers.arxiv_2607_22297.isMaximal_iff,
    h.isGeneralCode_iff, h.isExtendable_iff]

end GeneralCodes

/-! ### 2. Additive Codes, Coordinate Maps, and Projective/Dual Systems -/

section AdditiveCodes

/-- An additive $(n, k, d)_{q^m/q}$-code over `E / F` is an `F`-submodule `C ≤ (Fin n → E)`
(whose underlying `AddSubgroup` is a `TauCeti.AdditiveCode E (Fin n)`) with `1 ≤ k`, `k ≤ n`,
`dim_F C = k * [E : F]`, and minimum Hamming distance `d`. -/
def IsAdditiveCode (F E : Type*) [Field F] [Field E]
    [Algebra F E] [DecidableEq E] (n k d : ℕ) (C : Submodule F (Fin n → E)) : Prop :=
  Finite F ∧ Finite E ∧ 1 ≤ k ∧ k ≤ n ∧ Module.finrank F C = k * Module.finrank F E ∧
    Set.hammingMinDist (C : Set (Fin n → E)) = d

/-- Definitional unfolding of `IsAdditiveCode`. -/
theorem isAdditiveCode_def (F E : Type*) [Field F] [Field E]
    [Algebra F E] [DecidableEq E] (n k d : ℕ) (C : Submodule F (Fin n → E)) :
    IsAdditiveCode F E n k d C =
      (Finite F ∧ Finite E ∧ 1 ≤ k ∧ k ≤ n ∧ Module.finrank F C = k * Module.finrank F E ∧
        Set.hammingMinDist (C : Set (Fin n → E)) = d) := by rfl

/-- Characterization of `IsAdditiveCode`. -/
@[simp, grind =]
theorem isAdditiveCode_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)} :
    IsAdditiveCode F E n k d C ↔
      Finite F ∧ Finite E ∧ 1 ≤ k ∧ k ≤ n ∧ Module.finrank F C = k * Module.finrank F E ∧
        Set.hammingMinDist (C : Set (Fin n → E)) = d := by rfl

theorem IsAdditiveCode.finite_left {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) : Finite F := hC.1

theorem IsAdditiveCode.finite_right {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) : Finite E := hC.2.1

theorem IsAdditiveCode.one_le_k {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) : 1 ≤ k := hC.2.2.1

theorem IsAdditiveCode.k_le_n {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) : k ≤ n := hC.2.2.2.1

theorem IsAdditiveCode.finrank_eq {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) :
    Module.finrank F C = k * Module.finrank F E := hC.2.2.2.2.1

theorem IsAdditiveCode.hammingMinDist_eq {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) :
    Set.hammingMinDist (C : Set (Fin n → E)) = d := hC.2.2.2.2.2

/-- The underlying `TauCeti.AdditiveCode E (Fin n)` of an additive code `C`. -/
def toTauCetiAdditiveCode {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule F (Fin n → E)) : TauCeti.AdditiveCode E (Fin n) :=
  C.toAddSubgroup

/-- Definitional unfolding of `toTauCetiAdditiveCode`. -/
theorem toTauCetiAdditiveCode_def {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule F (Fin n → E)) :
    toTauCetiAdditiveCode C = C.toAddSubgroup := by rfl

/-- Every additive $(n, k, d)_{q^m/q}$-code is an $(n, k, d)_{q^m}$-code. -/
theorem IsAdditiveCode.isGeneralCode {F E : Type*} [Field F] [Field E] [Fintype E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) :
    IsGeneralCode (Fintype.card E) n k d (C : Set (Fin n → E)) := by
  rw [isAdditiveCode_iff] at hC
  rcases hC with ⟨hFinF, hFinE, hk, hkn, hdim, hd⟩
  let _ : Fintype F := Fintype.ofFinite F
  have hcardE : Fintype.card E = Fintype.card F ^ Module.finrank F E := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card,
      Module.natCard_eq_pow_finrank (K := F) (V := E)]
  have hcardC : (C : Set (Fin n → E)).ncard = Fintype.card E ^ k := by
    rw [← Nat.card_coe_set_eq (C : Set (Fin n → E)),
      show Nat.card ↥(C : Set (Fin n → E)) = Nat.card C from rfl,
      Module.natCard_eq_pow_finrank (K := F) (V := C),
      hdim, Nat.card_eq_fintype_card, hcardE, pow_mul']
  have hnt : (C : Set (Fin n → E)).Nontrivial := by
    rw [← Set.one_lt_ncard_iff_nontrivial, hcardC]
    exact one_lt_pow₀ Fintype.one_lt_card (Nat.ne_of_gt hk)
  rw [isGeneralCode_iff]
  exact ⟨rfl, hkn, hcardC, hnt, hd⟩

/-- Linear encoding isomorphism `(Fin (k * [E : F]) → F) ≃ₗ[F] C` of an additive code `C`. -/
noncomputable def IsAdditiveCode.encodingEquiv {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ}
    {C : Submodule F (Fin n → E)} (hC : IsAdditiveCode F E n k d C) :
    (Fin (k * Module.finrank F E) → F) ≃ₗ[F] C :=
  let _ : Finite F := hC.finite_left
  let _ : Finite E := hC.finite_right
  let b : Module.Basis (Fin (k * Module.finrank F E)) F C :=
    (Module.finBasis F C).reindex (finCongr hC.finrank_eq)
  b.equivFun.symm

/-- An additive code `C` is additively extendable if it admits an additive
$(n + 1, k, d + 1)_{q^m/q}$-extension. -/
def IsAdditivelyExtendable (F E : Type*) [Field F] [Field E]
    [Algebra F E] [DecidableEq E] (n k d : ℕ) (C : Submodule F (Fin n → E)) : Prop :=
  ∃ C' : Submodule F (Fin (n + 1) → E),
    IsAdditiveCode F E (n + 1) k (d + 1) C' ∧
      IsExtensionOf (C' : Set (Fin (n + 1) → E)) (C : Set (Fin n → E))

/-- Definitional unfolding of `IsAdditivelyExtendable`. -/
theorem isAdditivelyExtendable_def (F E : Type*) [Field F] [Field E]
    [Algebra F E] [DecidableEq E] (n k d : ℕ) (C : Submodule F (Fin n → E)) :
    IsAdditivelyExtendable F E n k d C =
      ∃ C' : Submodule F (Fin (n + 1) → E),
        IsAdditiveCode F E (n + 1) k (d + 1) C' ∧
          IsExtensionOf (C' : Set (Fin (n + 1) → E)) (C : Set (Fin n → E)) := by rfl

/-- Characterization of `IsAdditivelyExtendable`. -/
@[simp, grind =]
theorem isAdditivelyExtendable_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)} :
    IsAdditivelyExtendable F E n k d C ↔
      ∃ C' : Submodule F (Fin (n + 1) → E),
        IsAdditiveCode F E (n + 1) k (d + 1) C' ∧
          IsExtensionOf (C' : Set (Fin (n + 1) → E)) (C : Set (Fin n → E)) := by rfl

/-- Every additive extension is in particular an extension. -/
theorem IsAdditivelyExtendable.isExtendable {F E : Type*} [Field F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq E] {n k d : ℕ}
    {C : Submodule F (Fin n → E)} (h : IsAdditivelyExtendable F E n k d C) :
    IsExtendable (Fintype.card E) n k d (C : Set (Fin n → E)) := by
  rw [isAdditivelyExtendable_iff] at h
  obtain ⟨C', hC', hext⟩ := h
  rw [isExtendable_iff]
  exact ⟨(C' : Set (Fin (n + 1) → E)), hC'.isGeneralCode, hext⟩

/-- An additive code `C` is additively maximal if it admits no additive extension. -/
def IsAdditivelyMaximal (F E : Type*) [Field F] [Field E]
    [Algebra F E] [DecidableEq E] (n k d : ℕ) (C : Submodule F (Fin n → E)) : Prop :=
  IsAdditiveCode F E n k d C ∧ ¬ IsAdditivelyExtendable F E n k d C

/-- Definitional unfolding of `IsAdditivelyMaximal`. -/
theorem isAdditivelyMaximal_def (F E : Type*) [Field F] [Field E]
    [Algebra F E] [DecidableEq E] (n k d : ℕ) (C : Submodule F (Fin n → E)) :
    IsAdditivelyMaximal F E n k d C =
      (IsAdditiveCode F E n k d C ∧ ¬ IsAdditivelyExtendable F E n k d C) := by rfl

/-- Characterization of `IsAdditivelyMaximal`. -/
@[simp, grind =]
theorem isAdditivelyMaximal_iff {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)} :
    IsAdditivelyMaximal F E n k d C ↔
      IsAdditiveCode F E n k d C ∧ ¬ IsAdditivelyExtendable F E n k d C := by rfl

/-- Every maximal additive code is additively maximal. -/
theorem IsMaximal.isAdditivelyMaximal {F E : Type*} [Field F]
    [Field E] [Fintype E] [Algebra F E] [DecidableEq E] {n k d : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C)
    (hmax : IsMaximal (Fintype.card E) n k d (C : Set (Fin n → E))) :
    IsAdditivelyMaximal F E n k d C := by
  rw [isMaximal_iff] at hmax
  rw [isAdditivelyMaximal_iff]
  exact ⟨hC, fun hext ↦ hmax.2 hext.isExtendable⟩

/-- An additive code `C` is nondegenerate if no coordinate is identically zero. -/
def IsNondegenerateCode {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule F (Fin n → E)) : Prop :=
  ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0

/-- Definitional unfolding of `IsNondegenerateCode`. -/
theorem isNondegenerateCode_def {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule F (Fin n → E)) :
    IsNondegenerateCode C = ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0 := by rfl

/-- Characterization of `IsNondegenerateCode`. -/
@[simp, grind =]
theorem isNondegenerateCode_iff {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {C : Submodule F (Fin n → E)} :
    IsNondegenerateCode C ↔ ∀ j : Fin n, ∃ c ∈ C, c j ≠ 0 := by rfl

/-- An additive code `C` is faithful if every coordinate evaluation `C → E` is surjective. -/
def IsFaithfulCode {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule F (Fin n → E)) : Prop :=
  ∀ j : Fin n, Function.Surjective (fun c : C ↦ (c : Fin n → E) j)

/-- Definitional unfolding of `IsFaithfulCode`. -/
theorem isFaithfulCode_def {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    (C : Submodule F (Fin n → E)) :
    IsFaithfulCode C = ∀ j : Fin n, Function.Surjective (fun c : C ↦ (c : Fin n → E) j) := by rfl

/-- Characterization of `IsFaithfulCode`. -/
@[simp, grind =]
theorem isFaithfulCode_iff {F E : Type*} [Field F] [Field E] [Algebra F E] {n : ℕ}
    {C : Submodule F (Fin n → E)} :
    IsFaithfulCode C ↔ ∀ j : Fin n, Function.Surjective (fun c : C ↦ (c : Fin n → E) j) := by rfl

/-- Every faithful additive code is nondegenerate. -/
theorem IsFaithfulCode.isNondegenerateCode {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n : ℕ} {C : Submodule F (Fin n → E)} (hf : IsFaithfulCode C) :
    IsNondegenerateCode C := by
  rw [isFaithfulCode_iff] at hf
  rw [isNondegenerateCode_iff]
  intro j
  obtain ⟨c, hc⟩ := hf j 1
  exact ⟨c.1, c.2, by dsimp only at hc; rw [hc]; exact one_ne_zero⟩

/-- Given an $F$-linear encoding equivalence `ε : (Fin r → F) ≃ₗ[F] C`, the `j`-th coordinate
linear map `ε_j : (Fin r → F) →ₗ[F] E`. -/
def coordMap {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    (Fin r → F) →ₗ[F] E :=
  (LinearMap.proj j).comp (C.subtype.comp ε.toLinearMap)

/-- Definitional unfolding of `coordMap`. -/
theorem coordMap_def {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    coordMap ε j = (LinearMap.proj j).comp (C.subtype.comp ε.toLinearMap) := by rfl

/-- Evaluation of `coordMap ε j` on `lam : Fin r → F`. -/
@[simp, grind =]
theorem coordMap_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) (lam : Fin r → F) :
    coordMap ε j lam = (ε lam : Fin n → E) j := by rfl

/-- The `j`-th null flat $\Lambda_j = \mathbb{P}_F(\ker \varepsilon_j)$ of an encoded additive
code. -/
noncomputable def nullFlat {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    Projectivization.Subspace F (Fin r → F) :=
  (LinearMap.ker (coordMap ε j)).projectivization

/-- Definitional unfolding of `nullFlat`. -/
theorem nullFlat_def {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    nullFlat ε j = (LinearMap.ker (coordMap ε j)).projectivization := by rfl

/-- The underlying submodule of `nullFlat ε j` is `LinearMap.ker (coordMap ε j)`. -/
@[simp, grind =]
theorem submodule_nullFlat {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    (nullFlat ε j).submodule = LinearMap.ker (coordMap ε j) := by
  rw [nullFlat_def, Projectivization.Subspace.submodule.apply_symm_apply]

/-- The dual system $\Gamma = (\Lambda_1, \dots, \Lambda_n)$ of null flats of an encoded additive
code. -/
noncomputable def dualSystem {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) :
    Fin n → Projectivization.Subspace F (Fin r → F) :=
  fun j ↦ nullFlat ε j

/-- Definitional unfolding of `dualSystem`. -/
theorem dualSystem_def {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) :
    dualSystem ε = fun j ↦ nullFlat ε j := by rfl

/-- Evaluation of `dualSystem ε` at `j`. -/
@[simp, grind =]
theorem dualSystem_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    dualSystem ε j = nullFlat ε j := by rfl

/-- The `m × r` matrix $M_j$ representing `coordMap ε j` in an $F$-basis `b` of `E`. -/
noncomputable def coordMatrix {F E : Type*} [Field F] [Field E] [Algebra F E] {n r m : ℕ}
    (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    Matrix (Fin m) (Fin r) F :=
  LinearMap.toMatrix (Pi.basisFun F (Fin r)) b (coordMap ε j)

/-- Definitional unfolding of `coordMatrix`. -/
theorem coordMatrix_def {F E : Type*} [Field F] [Field E] [Algebra F E] {n r m : ℕ}
    (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    coordMatrix b ε j = LinearMap.toMatrix (Pi.basisFun F (Fin r)) b (coordMap ε j) := by rfl

/-- Entry `(i, s)` of `coordMatrix b ε j`. -/
@[simp]
theorem coordMatrix_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {n r m : ℕ}
    (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) (i : Fin m) (s : Fin r) :
    coordMatrix b ε j i s = b.repr (coordMap ε j (Pi.basisFun F (Fin r) s)) i := by
  rw [coordMatrix_def, LinearMap.toMatrix_apply]

/-- The `j`-th coordinate flat $\sigma_j = \mathbb{P}_F(\mathrm{rowspace}(M_j))$ with respect to
an $F$-basis `b` of `E`. -/
noncomputable def coordFlat {F E : Type*} [Field F] [Field E] [Algebra F E] {n r m : ℕ}
    (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    Projectivization.Subspace F (Fin r → F) :=
  (Submodule.span F (Set.range (coordMatrix b ε j).row)).projectivization

/-- Definitional unfolding of `coordFlat`. -/
theorem coordFlat_def {F E : Type*} [Field F] [Field E] [Algebra F E] {n r m : ℕ}
    (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    coordFlat b ε j = (Submodule.span F (Set.range (coordMatrix b ε j).row)).projectivization :=
  by rfl

/-- Underlying submodule of `coordFlat b ε j`. -/
@[simp, grind =]
theorem submodule_coordFlat {F E : Type*} [Field F] [Field E] [Algebra F E] {n r m : ℕ}
    (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    (coordFlat b ε j).submodule = Submodule.span F (Set.range (coordMatrix b ε j).row) := by
  rw [coordFlat_def, Projectivization.Subspace.submodule.apply_symm_apply]

/-- The projective system $\mathcal{G} = (\sigma_1, \dots, \sigma_n)$ of coordinate flats. -/
noncomputable def projSystem {F E : Type*} [Field F] [Field E] [Algebra F E] {n r m : ℕ}
    (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) :
    Fin n → Projectivization.Subspace F (Fin r → F) :=
  fun j ↦ coordFlat b ε j

/-- Evaluation of `projSystem b ε` at `j`. -/
@[simp, grind =]
theorem projSystem_apply {F E : Type*} [Field F] [Field E] [Algebra F E] {n r m : ℕ}
    (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    projSystem b ε j = coordFlat b ε j := by rfl

/-- A vector `v` lies in `ker (coordMap ε j)` iff `v` is orthogonal to every row of `coordMatrix`
under the standard dot product. -/
theorem mem_ker_coordMap_iff_dotProduct {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n r m : ℕ} (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) (v : Fin r → F) :
    v ∈ LinearMap.ker (coordMap ε j) ↔ ∀ i : Fin m, (coordMatrix b ε j).row i ⬝ᵥ v = 0 := by
  rw [LinearMap.mem_ker, ← b.repr.injective.eq_iff, map_zero]
  simp only [Finsupp.ext_iff, Finsupp.coe_zero, Pi.zero_apply]
  refine forall_congr' fun i ↦ ?_
  have hv : v = ∑ s : Fin r, v s • Pi.basisFun F (Fin r) s := by
    ext s; simp [Pi.single_apply]
  conv_lhs => rw [hv]
  simp only [map_sum, map_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul,
    coordMatrix_apply, Matrix.row_apply, dotProduct, mul_comm]

/-- Dual-orthogonality characterization: `v ∈ ker (coordMap ε j)` iff `w ⬝ᵥ v = 0` for all
`w ∈ (coordFlat b ε j).submodule`. -/
theorem mem_ker_coordMap_iff_forall_coordFlat_dotProduct {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n r m : ℕ} (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) (v : Fin r → F) :
    v ∈ LinearMap.ker (coordMap ε j) ↔
      ∀ w ∈ (coordFlat b ε j).submodule, w ⬝ᵥ v = 0 := by
  rw [mem_ker_coordMap_iff_dotProduct b ε j v, submodule_coordFlat]
  refine ⟨fun h w hw ↦ ?_, fun h i ↦ h _ (Submodule.subset_span ⟨i, rfl⟩)⟩
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hw
  · rintro _ ⟨i, rfl⟩; exact h i
  · simp
  · intro x y _ _ hx hy; rw [add_dotProduct, hx, hy, add_zero]
  · intro c x _ hx; rw [smul_dotProduct, hx, smul_zero]

/-- Basis independence of `coordFlat` (`rem:welldef`): changing the $F$-basis of `E` leaves every
coordinate flat unchanged. -/
theorem coordFlat_eq_of_basis {F E : Type*} [Field F] [Field E] [Algebra F E] {n r m : ℕ}
    (b b' : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) :
    coordFlat b ε j = coordFlat b' ε j := by
  apply Projectivization.Subspace.submodule.injective
  have horth : ∀ (U W : Submodule F (Fin r → F)),
      (∀ v, (∀ u ∈ U, u ⬝ᵥ v = 0) ↔ (∀ w ∈ W, w ⬝ᵥ v = 0)) → U = W := by
    intro U W hUW
    let B : LinearMap.BilinForm F (Fin r → F) := dotProductBilin F F
    have hsepL : B.SeparatingLeft := fun x hx ↦ by
      ext s
      have h0 : x ⬝ᵥ Pi.single s (1 : F) = 0 := by simpa [B] using hx (Pi.single s 1)
      simpa [dotProduct, Pi.single_apply] using h0
    have hsepR : B.SeparatingRight := fun y hy ↦ by
      ext s
      have h0 : Pi.single s (1 : F) ⬝ᵥ y = 0 := by simpa [B] using hy (Pi.single s 1)
      simpa [dotProduct, Pi.single_apply] using h0
    have hnd : B.Nondegenerate := ⟨hsepL, hsepR⟩
    have hperp : B.orthogonal U = B.orthogonal W := by
      ext v
      simp only [LinearMap.BilinForm.mem_orthogonal_iff, B]
      change (∀ u ∈ U, u ⬝ᵥ v = 0) ↔ ∀ w ∈ W, w ⬝ᵥ v = 0
      exact hUW v
    have hrefl : B.IsRefl := fun x y hxy ↦ by
      change x ⬝ᵥ y = 0 at hxy
      change y ⬝ᵥ x = 0
      rwa [dotProduct_comm]
    rw [← LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl U,
      ← LinearMap.BilinForm.orthogonal_orthogonal hnd hrefl W, hperp]
  refine horth _ _ fun v ↦ ?_
  rw [← mem_ker_coordMap_iff_forall_coordFlat_dotProduct b ε j v,
    ← mem_ker_coordMap_iff_forall_coordFlat_dotProduct b' ε j v]

/-- Collineation equivariance of `nullFlat` under re-encoding `A.trans ε` (`rem:welldef`). -/
theorem nullFlat_comp_linearEquiv {F E : Type*} [Field F] [Field E] [Algebra F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C)
    (A : (Fin r → F) ≃ₗ[F] (Fin r → F)) (j : Fin n) :
    nullFlat (A.trans ε) j =
      Projectivization.Subspace.map A.symm.toLinearMap A.symm.injective (nullFlat ε j) := by
  apply Projectivization.Subspace.submodule.injective
  rw [submodule_nullFlat, Projectivization.Subspace.submodule_map, submodule_nullFlat]
  ext v
  simp only [LinearMap.mem_ker, coordMap_apply, LinearEquiv.trans_apply, Submodule.mem_map,
    LinearEquiv.coe_coe]
  exact ⟨fun hv ↦ ⟨A v, hv, A.symm_apply_apply v⟩,
    fun ⟨w, hw, hwv⟩ ↦ by rw [← hwv, A.apply_symm_apply]; exact hw⟩

/-- Nondegeneracy is equivalent to every null flat being proper (`≠ ⊤`). -/
theorem isNondegenerateCode_iff_nullFlat_ne_top {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n r : ℕ} {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) :
    IsNondegenerateCode C ↔ ∀ j : Fin n, nullFlat ε j ≠ ⊤ := by
  rw [isNondegenerateCode_iff]
  refine forall_congr' fun j ↦ ?_
  rw [ne_eq, ← Projectivization.Subspace.submodule.injective.eq_iff, submodule_nullFlat,
    Projectivization.Subspace.submodule.map_top, Submodule.eq_top_iff']
  push Not
  simp only [LinearMap.mem_ker, coordMap_apply]
  exact ⟨fun ⟨c, hcC, hcj⟩ ↦ ⟨ε.symm ⟨c, hcC⟩, by simpa using hcj⟩,
    fun ⟨v, hv⟩ ↦ ⟨(ε v : Fin n → E), (ε v).2, hv⟩⟩

/-- Faithfulness is equivalent to every null flat having vector dimension `r - [E : F]`. -/
theorem isFaithfulCode_iff_finrank_nullFlat {F E : Type*} [Field F] [Field E]
    [Algebra F E] [FiniteDimensional F E] {n r : ℕ}
    {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C) :
    IsFaithfulCode C ↔
      ∀ j : Fin n, Module.finrank F E ≤ r ∧
        Module.finrank F (nullFlat ε j).submodule = r - Module.finrank F E := by
  rw [isFaithfulCode_iff]
  refine forall_congr' fun j ↦ ?_
  have hsurj : Function.Surjective (fun c : C ↦ (c : Fin n → E) j) ↔
      LinearMap.range (coordMap ε j) = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact ⟨fun h y ↦ let ⟨c, hc⟩ := h y; ⟨ε.symm c, by simpa using hc⟩,
      fun h y ↦ let ⟨v, hv⟩ := h y; ⟨ε v, hv⟩⟩
  rw [hsurj, submodule_nullFlat]
  have hrk := LinearMap.finrank_range_add_finrank_ker (coordMap ε j)
  rw [Module.finrank_pi, Fintype.card_fin] at hrk
  refine ⟨fun htop ↦ ?_, fun ⟨_, hker⟩ ↦ ?_⟩
  · rw [htop, finrank_top] at hrk
    exact ⟨by omega, by omega⟩
  · apply Submodule.eq_top_of_finrank_eq
    omega

/-- Two codewords `ε lam` and `ε μ` with `lam ≠ μ` agree in coordinate `j` if and only if the
direction `[lam - μ]` lies in the `j`-th null flat (`lem:agree`). -/
theorem agree_coord_iff_mem_nullFlat {F E : Type*} [Field F] [Field E] [Algebra F E]
    {n r : ℕ} {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C)
    {lam μ : Fin r → F} (h : lam ≠ μ) (j : Fin n) :
    (ε lam : Fin n → E) j = (ε μ : Fin n → E) j ↔
      Projectivization.mk F (lam - μ) (sub_ne_zero.mpr h) ∈ nullFlat ε j := by
  rw [← Projectivization.Subspace.mem_submodule_iff _ (sub_ne_zero.mpr h), submodule_nullFlat,
    LinearMap.mem_ker, coordMap_apply, map_sub, Submodule.coe_sub, Pi.sub_apply, sub_eq_zero]

/-- The fold number (multiplicity) of a projective point `P` in a family `Γ` of flats. -/
noncomputable def foldNumber {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (Γ : Fin n → Projectivization.Subspace F V) (P : ℙ F V) : ℕ :=
  ({j : Fin n | P ∈ Γ j}).ncard

/-- Definitional unfolding of `foldNumber`. -/
theorem foldNumber_def {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (Γ : Fin n → Projectivization.Subspace F V) (P : ℙ F V) :
    foldNumber Γ P = ({j : Fin n | P ∈ Γ j}).ncard := by
  rfl

/-- Evaluation of `foldNumber` under a `DecidablePred` instance. -/
theorem foldNumber_eq_card_filter {F V : Type*} [Field F] [AddCommGroup V] [Module F V] {n : ℕ}
    (Γ : Fin n → Projectivization.Subspace F V) (P : ℙ F V) [DecidablePred fun j ↦ P ∈ Γ j] :
    foldNumber Γ P = (Finset.univ.filter fun j : Fin n ↦ P ∈ Γ j).card := by
  rw [foldNumber_def, ← Set.ncard_coe_finset]
  congr 1
  ext j
  simp

/-- The Hamming distance between `ε lam` and `ε μ` (`lam ≠ μ`) plus the fold number of
`[lam - μ]` equals `n`. -/
theorem hammingDist_encode_add_foldNumber {F E : Type*} [Field F] [Field E] [Algebra F E]
    [DecidableEq E] {n r : ℕ} {C : Submodule F (Fin n → E)} (ε : (Fin r → F) ≃ₗ[F] C)
    {lam μ : Fin r → F} (h : lam ≠ μ) :
    hammingDist (ε lam : Fin n → E) (ε μ : Fin n → E) +
      foldNumber (dualSystem ε) (Projectivization.mk F (lam - μ) (sub_ne_zero.mpr h)) = n := by
  classical
  rw [foldNumber_eq_card_filter]
  have hagree : (Finset.univ.filter fun j : Fin n ↦
      Projectivization.mk F (lam - μ) (sub_ne_zero.mpr h) ∈ dualSystem ε j) =
      Finset.univ.filter fun j : Fin n ↦ (ε lam : Fin n → E) j = (ε μ : Fin n → E) j := by
    ext j
    simp [agree_coord_iff_mem_nullFlat ε h j]
  unfold hammingDist
  rw [hagree, add_comm]
  simpa using Finset.card_filter_add_card_filter_not
    (p := fun j : Fin n ↦ (ε lam : Fin n → E) j = (ε μ : Fin n → E) j) (s := Finset.univ)

/-- For an additive $(n, k, d)_{q^m/q}$-code, every projective point has fold number at most
`n - d`. -/
theorem foldNumber_le_sub_dist {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d r : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) (ε : (Fin r → F) ≃ₗ[F] C)
    (P : ℙ F (Fin r → F)) :
    foldNumber (dualSystem ε) P ≤ n - d := by
  induction P using Projectivization.ind with | h v hv =>
  have hdist_add := hammingDist_encode_add_foldNumber ε (lam := v) (μ := 0) (by simpa using hv)
  have hsub0 : v - 0 = v := sub_zero v
  simp only [hsub0, map_zero, ZeroMemClass.coe_zero] at hdist_add
  have hne : (ε v : Fin n → E) ≠ 0 := by
    intro h0
    have hzero : ε v = ε 0 := Subtype.ext (by simpa using h0)
    exact hv (ε.injective hzero)
  have hd_le : d ≤ hammingDist (ε v : Fin n → E) 0 := by
    rw [← hC.hammingMinDist_eq]
    exact Set.hammingMinDist_le (ε v).2 C.zero_mem hne
  omega

/-- For an additive $(n, k, d)_{q^m/q}$-code, there exists a projective point of fold number
exactly `n - d`. -/
theorem exists_foldNumber_eq_sub_dist {F E : Type*} [Field F] [Field E]
    [Algebra F E] [DecidableEq E] {n k d r : ℕ} {C : Submodule F (Fin n → E)}
    (hC : IsAdditiveCode F E n k d C) (ε : (Fin r → F) ≃ₗ[F] C) :
    ∃ P : ℙ F (Fin r → F), foldNumber (dualSystem ε) P = n - d := by
  have _ : Finite E := hC.finite_right
  let _ : Fintype E := Fintype.ofFinite E
  have hnt := (isGeneralCode_iff.mp hC.isGeneralCode).2.2.2.1
  obtain ⟨x, hxC, y, hyC, hxy, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hnt
  rw [hC.hammingMinDist_eq] at hdist
  let lam := ε.symm ⟨x, hxC⟩
  let μ := ε.symm ⟨y, hyC⟩
  have hlm : lam ≠ μ := fun h ↦ hxy (congrArg Subtype.val (ε.symm.injective h))
  refine ⟨Projectivization.mk F (lam - μ) (sub_ne_zero.mpr hlm), ?_⟩
  have hadd := hammingDist_encode_add_foldNumber ε hlm
  have hxl : (ε lam : Fin n → E) = x := congrArg Subtype.val (ε.apply_symm_apply ⟨x, hxC⟩)
  have hym : (ε μ : Fin n → E) = y := congrArg Subtype.val (ε.apply_symm_apply ⟨y, hyC⟩)
  rw [hxl, hym, hdist] at hadd
  omega

/-- Polarity between coordinate flats and null flats (`rem:duality`): for any nonzero `h`, the
coordinate flat `coordFlat b ε j` lies in the orthogonal hyperplane `{v | v ⬝ᵥ h = 0}` if and only
if `[h] ∈ nullFlat ε j`. -/
theorem coordFlat_le_orthHyperplane_iff_mem_nullFlat {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n r m : ℕ} (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) (j : Fin n) {h : Fin r → F} (hh : h ≠ 0) :
    coordFlat b ε j ≤ (LinearMap.ker (dotProductBilin F F h)).projectivization ↔
      Projectivization.mk F h hh ∈ nullFlat ε j := by
  rw [← Projectivization.Subspace.submodule.map_rel_iff, submodule_coordFlat,
    Projectivization.Subspace.submodule.apply_symm_apply,
    ← Projectivization.Subspace.mem_submodule_iff _ hh, submodule_nullFlat,
    mem_ker_coordMap_iff_dotProduct b ε j h, Submodule.span_le]
  refine ⟨fun hsub i ↦ ?_, fun hrow w hw ↦ ?_⟩
  · have hmem := hsub ⟨i, rfl⟩
    change h ⬝ᵥ (coordMatrix b ε j).row i = 0 at hmem
    rwa [dotProduct_comm] at hmem
  · obtain ⟨i, rfl⟩ := hw
    change h ⬝ᵥ (coordMatrix b ε j).row i = 0
    rw [dotProduct_comm]
    exact hrow i

/-- Polar weight formula (`rem:duality`): for nonzero `h`, the Hamming weight of `ε h` plus the
number of coordinate flats contained in the hyperplane polar to `[h]` equals `n`. -/
theorem hammingNorm_encode_add_card_coordFlat_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    [DecidableEq E] {n r m : ℕ} (b : Module.Basis (Fin m) F E) {C : Submodule F (Fin n → E)}
    (ε : (Fin r → F) ≃ₗ[F] C) {h : Fin r → F} (hh : h ≠ 0) :
    ∀ [DecidablePred fun j : Fin n ↦
        coordFlat b ε j ≤ (LinearMap.ker (dotProductBilin F F h)).projectivization],
      hammingNorm (ε h : Fin n → E) +
        (Finset.univ.filter fun j : Fin n ↦
          coordFlat b ε j ≤ (LinearMap.ker (dotProductBilin F F h)).projectivization).card = n := by
  intro _
  have hadd := hammingDist_encode_add_foldNumber ε (lam := h) (μ := 0) (by simpa using hh)
  have hsub : h - 0 = h := sub_zero h
  simp only [hsub, map_zero, ZeroMemClass.coe_zero, hammingDist_zero_right] at hadd
  calc hammingNorm (ε h : Fin n → E) +
        (Finset.univ.filter fun j : Fin n ↦
          coordFlat b ε j ≤ (LinearMap.ker (dotProductBilin F F h)).projectivization).card
      = hammingNorm (ε h : Fin n → E) +
          foldNumber (dualSystem ε) (Projectivization.mk F h hh) := by
        congr 1
        classical
        rw [foldNumber_eq_card_filter]
        congr 1
        ext j
        simp [coordFlat_le_orthHyperplane_iff_mem_nullFlat b ε j hh]
    _ = n := by simpa using hadd

end AdditiveCodes

end Papers.arxiv_2607_22297
