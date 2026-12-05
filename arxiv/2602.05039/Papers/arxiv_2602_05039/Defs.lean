module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bachner, "Linear sofic
   representations of amenable algebras", arXiv:2602.05039 (v3),
   https://arxiv.org/abs/2602.05039. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.NormRank
public import PaperLib.LinearAlgebra.Matrix.RankUltraproduct
public import Mathlib.Algebra.Algebra.Operations
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.LinearAlgebra.Dimension.Finrank

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Core Definitions for Linear Sofic Representations of Amenable Algebras

This module formalizes the foundational definitions and basic API from Sections 2–3 of
Benjamin Bachner, *Linear sofic representations of amenable algebras* (`arXiv:2602.05039v3`):

1. **Word filtrations (`wordFinset`, `wordSubmodule`)**: finite generating sets `S : Finset A`,
   monomial sets `S^r` of length at most `r`, and finite-dimensional subspaces `A_{≤ r} = span(S^r)`
   with monotonicity, multiplicativity, and exhaustivity onto `Algebra.adjoin K S`.
2. **Subspace invariance and amenable algebras (`IsSubspaceInvariant`, `IsAmenableAlgebra`)**:
   `(V, ε)`-invariant subspaces and Følner subspace exhaustions using `W n ⊔ V * W n`, together
   with the exact equivalence to `dim(V * W n) / dim(W n) → 1` for nontrivial `V` over domains.
3. **Asymptotic homomorphisms, conjugacy, `d`-approximations, and linear sofic representations**:
   `IsAsymptoticHom`, `IsUnitalAsymptoticHom`, `AreUltraproductConjugate`,
   `AreUniformlyConjugate`, `IsDApprox`, and `IsLinearSoficApprox`.

## Main declarations

- `Papers.«arxiv-2602.05039».wordFinset`, `Papers.«arxiv-2602.05039».wordSubmodule`
- `Papers.«arxiv-2602.05039».IsSubspaceInvariant`, `Papers.«arxiv-2602.05039».IsAmenableAlgebra`,
  `Papers.«arxiv-2602.05039».isAmenableAlgebra_iff_forall_ne_bot`
- `Papers.«arxiv-2602.05039».IsAsymptoticHom`, `Papers.«arxiv-2602.05039».IsUnitalAsymptoticHom`,
  `Papers.«arxiv-2602.05039».AreUltraproductConjugate`,
  `Papers.«arxiv-2602.05039».AreUniformlyConjugate`
- `Papers.«arxiv-2602.05039».IsDApprox`, `Papers.«arxiv-2602.05039».IsLinearSoficApprox`,
  `Papers.«arxiv-2602.05039».IsLinearSoficApprox.isUnitalAsymptoticHom`

## Source correspondence

Anchored to
`Linear_sofic_representations_of_amenable_algebras_12.tex`:
- Section 2 (`Preliminaries`, lines 174–180): `wordFinset`, `wordSubmodule`.
- Subsection 2.1 (`\label{subsec:Amenable}`, lines 181–231): `IsAmenableAlgebra`,
  `IsSubspaceInvariant`, `isAmenableAlgebra_iff_forall_ne_bot`,
  `IsAmenableAlgebra.exists_invariant`.
- Subsection 2.2 (`\label{subsec:LS}`, lines 284–293): `AreUltraproductConjugate`,
  `AreUniformlyConjugate`.
- Section 3 (`\label{sec:LSA}`, lines 337–405): `IsAsymptoticHom`, `IsDApprox`,
  `IsLinearSoficApprox`.

## Formalization notes

- For `V = ⊥`, `dim(V * W n) / dim(W n) = 0 ≠ 1`, and for algebras with zero divisors (such as
  `K × K`), `dim(V * W n) / dim(W n)` need not tend to `1` on nonzero proper ideals `V`.
  Accordingly, `IsAmenableAlgebra` uses `W n ⊔ V * W n`, which is proved equivalent to
  `∀ V ≠ ⊥, dim(V * W n) / dim(W n) → 1` under `[IsDomain A]` in
  `isAmenableAlgebra_iff_forall_ne_bot`.
- `IsDApprox` includes `0 < d` so `d = 0` cannot vacuously trigger `1 - 1 / (0 : ℝ) = 1`.
-/

public section

namespace Papers.arxiv_2602_05039

open Matrix

/-! ### 1. Word Filtrations `S^r` and `A_{≤ r}` -/

section WordFiltration

/-- Monomials of length at most `r` in a finite subset `S : Finset A`, starting with `{1}` at
degree `0`. -/
noncomputable def wordFinset {A : Type*} [Mul A] [One A] (S : Finset A) : ℕ → Finset A
  | 0 => {1}
  | r + 1 => by
      classical
      exact wordFinset S r ∪ Finset.image₂ (· * ·) S (wordFinset S r)

/-- Degree-`0` word finset equals `{1}`. -/
@[simp]
theorem wordFinset_zero {A : Type*} [Mul A] [One A] (S : Finset A) :
    wordFinset S 0 = {1} :=
  (rfl)

/-- Membership in `wordFinset S 0`. -/
theorem mem_wordFinset_zero {A : Type*} [Mul A] [One A] (S : Finset A) {a : A} :
    a ∈ wordFinset S 0 ↔ a = 1 :=
  Finset.mem_singleton

/-- Membership characterization for `wordFinset S (r + 1)`. -/
@[simp]
theorem mem_wordFinset_succ {A : Type*} [Mul A] [One A] (S : Finset A) (r : ℕ) {a : A} :
    a ∈ wordFinset S (r + 1) ↔
      a ∈ wordFinset S r ∨ ∃ s ∈ S, ∃ w ∈ wordFinset S r, s * w = a := by
  classical
  change a ∈ wordFinset S r ∪ Finset.image₂ (· * ·) S (wordFinset S r) ↔ _
  simp only [Finset.mem_union, Finset.mem_image₂]

/-- `1` lies in `wordFinset S r` for every `r`. -/
@[simp]
theorem one_mem_wordFinset {A : Type*} [Mul A] [One A] (S : Finset A) :
    ∀ r : ℕ, (1 : A) ∈ wordFinset S r
  | 0 => (mem_wordFinset_zero S).mpr rfl
  | r + 1 => (mem_wordFinset_succ S r).mpr (Or.inl (one_mem_wordFinset S r))

/-- `wordFinset S r` is always nonempty. -/
theorem wordFinset_nonempty {A : Type*} [Mul A] [One A] (S : Finset A) (r : ℕ) :
    (wordFinset S r).Nonempty :=
  ⟨1, one_mem_wordFinset S r⟩

/-- `wordFinset S r` has strictly positive cardinality. -/
theorem wordFinset_card_pos {A : Type*} [Mul A] [One A] (S : Finset A) (r : ℕ) :
    0 < (wordFinset S r).card :=
  (wordFinset_nonempty S r).card_pos

/-- Monotonicity of `wordFinset S` in the degree `r`. -/
theorem wordFinset_mono {A : Type*} [Mul A] [One A] (S : Finset A) :
    Monotone (wordFinset S) := by
  intro m n hmn a ha
  induction n generalizing m with
  | zero =>
    obtain rfl : m = 0 := Nat.le_zero.mp hmn
    exact ha
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hmn with rfl | hlt
    · exact ha
    · exact (mem_wordFinset_succ S n).mpr (Or.inl (ih (Nat.le_of_lt_succ hlt) ha))

/-- Every element of `S` belongs to `wordFinset S 1`. -/
theorem subset_wordFinset_one {A : Type*} [MulOneClass A] (S : Finset A) :
    S ⊆ wordFinset S 1 := by
  intro s hs
  exact (mem_wordFinset_succ S 0).mpr (Or.inr ⟨s, hs, 1, one_mem_wordFinset S 0, mul_one s⟩)

/-- Every element of `S` belongs to `wordFinset S r` whenever `1 ≤ r`. -/
theorem mem_wordFinset_of_mem {A : Type*} [MulOneClass A] (S : Finset A) {s : A}
    (hs : s ∈ S) {r : ℕ} (hr : 1 ≤ r) : s ∈ wordFinset S r :=
  wordFinset_mono S hr (subset_wordFinset_one S hs)

/-- Multiplication adds word degrees in `wordFinset S`. -/
theorem mul_mem_wordFinset {A : Type*} [Monoid A] (S : Finset A) :
    ∀ {r₁ r₂ : ℕ} {a b : A},
      a ∈ wordFinset S r₁ → b ∈ wordFinset S r₂ → a * b ∈ wordFinset S (r₁ + r₂)
  | 0, r₂, a, b, ha, hb => by
    rw [mem_wordFinset_zero] at ha
    simpa [ha] using hb
  | r₁ + 1, r₂, a, b, ha, hb => by
    rcases (mem_wordFinset_succ S r₁).mp ha with ha' | ⟨s, hs, w, hw, rfl⟩
    · exact wordFinset_mono S (by omega) (mul_mem_wordFinset S ha' hb)
    · rw [mul_assoc, show r₁ + 1 + r₂ = r₁ + r₂ + 1 by omega]
      exact (mem_wordFinset_succ S (r₁ + r₂)).mpr
        (Or.inr ⟨s, hs, w * b, mul_mem_wordFinset S hw hb, rfl⟩)

/-- Characterization of `wordFinset S r` as products of lists of length at most `r` from `S`. -/
theorem mem_wordFinset_iff_exists_list {A : Type*} [Monoid A] (S : Finset A) {r : ℕ} {a : A} :
    a ∈ wordFinset S r ↔ ∃ l : List A, l.length ≤ r ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = a := by
  induction r generalizing a with
  | zero =>
    rw [mem_wordFinset_zero]
    constructor
    · rintro rfl
      exact ⟨[], le_rfl, fun _ h ↦ by simp at h, rfl⟩
    · rintro ⟨l, hl, _, rfl⟩
      rw [Nat.le_zero, List.length_eq_zero_iff] at hl
      subst hl; rfl
  | succ r ih =>
    rw [mem_wordFinset_succ]
    constructor
    · rintro (ha | ⟨s, hs, w, hw, rfl⟩)
      · obtain ⟨l, hl, hlS, hprod⟩ := (ih (a := a)).mp ha
        exact ⟨l, hl.trans (Nat.le_succ r), hlS, hprod⟩
      · obtain ⟨l, hl, hlS, rfl⟩ := (ih (a := w)).mp hw
        refine ⟨s :: l, Nat.succ_le_succ hl, ?_, rfl⟩
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hs
        · exact hlS x hx'
    · rintro ⟨l, hl, hlS, rfl⟩
      cases l with
      | nil =>
        exact Or.inl (one_mem_wordFinset S r)
      | cons s l =>
        refine Or.inr ⟨s, hlS s (List.mem_cons_self), l.prod, ?_, rfl⟩
        exact (ih (a := l.prod)).mpr ⟨l, Nat.le_of_succ_le_succ hl,
          fun x hx ↦ hlS x (List.mem_cons_of_mem s hx), rfl⟩

/-- Every element of the submonoid closure of `S` lies in `wordFinset S r` for some `r`. -/
theorem mem_submonoid_closure_iff_exists_wordFinset {A : Type*} [Monoid A] (S : Finset A)
    {a : A} : a ∈ Submonoid.closure (S : Set A) ↔ ∃ r : ℕ, a ∈ wordFinset S r := by
  constructor
  · intro ha
    induction ha using Submonoid.closure_induction with
    | mem x hx => exact ⟨1, subset_wordFinset_one S hx⟩
    | one => exact ⟨0, one_mem_wordFinset S 0⟩
    | mul x y _ _ hx hy =>
      obtain ⟨r₁, hr₁⟩ := hx
      obtain ⟨r₂, hr₂⟩ := hy
      exact ⟨r₁ + r₂, mul_mem_wordFinset S hr₁ hr₂⟩
  · rintro ⟨r, hr⟩
    obtain ⟨l, _, hlS, rfl⟩ := (mem_wordFinset_iff_exists_list S).mp hr
    exact Submonoid.list_prod_mem _ fun x hx ↦ Submonoid.subset_closure (hlS x hx)

/-- The `K`-linear subspace `A_{≤ r} = span_K(S^r)` spanned by words of length at most `r` in
`S`. -/
noncomputable def wordSubmodule (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) (r : ℕ) : Submodule K A :=
  Submodule.span K (wordFinset S r : Set A)

/-- Definitional unfolding of `wordSubmodule`. -/
theorem wordSubmodule_def (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) (r : ℕ) :
    wordSubmodule K S r = Submodule.span K (wordFinset S r : Set A) :=
  (rfl)

/-- `wordSubmodule K S r` is always finite-dimensional over `K`. -/
instance wordSubmodule.instModuleFinite (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) (r : ℕ) : Module.Finite K ↥(wordSubmodule K S r) :=
  FiniteDimensional.span_of_finite K (wordFinset S r).finite_toSet

/-- Upper bound `finrank K (wordSubmodule K S r) ≤ (wordFinset S r).card`. -/
theorem finrank_wordSubmodule_le_card (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) (r : ℕ) :
    Module.finrank K ↥(wordSubmodule K S r) ≤ (wordFinset S r).card := by
  rw [wordSubmodule_def]
  exact (finrank_span_le_card (wordFinset S r : Set A)).trans_eq (by simp)

/-- Elements of `wordFinset S r` belong to `wordSubmodule K S r`. -/
theorem mem_wordSubmodule_of_mem_wordFinset (K : Type*) [Field K] {A : Type*} [Ring A]
    [Algebra K A] (S : Finset A) {r : ℕ} {a : A} (ha : a ∈ wordFinset S r) :
    a ∈ wordSubmodule K S r :=
  Submodule.subset_span ha

/-- `1` lies in `wordSubmodule K S r` for every `r`. -/
@[simp]
theorem one_mem_wordSubmodule (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) (r : ℕ) : (1 : A) ∈ wordSubmodule K S r :=
  mem_wordSubmodule_of_mem_wordFinset K S (one_mem_wordFinset S r)

/-- Every generator `s ∈ S` lies in `wordSubmodule K S r` whenever `1 ≤ r`. -/
theorem mem_wordSubmodule_of_mem (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) {s : A} (hs : s ∈ S) {r : ℕ} (hr : 1 ≤ r) :
    s ∈ wordSubmodule K S r :=
  mem_wordSubmodule_of_mem_wordFinset K S (mem_wordFinset_of_mem S hs hr)

/-- Monotonicity of `wordSubmodule K S` in the degree `r`. -/
theorem wordSubmodule_mono (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) : Monotone (wordSubmodule K S) :=
  fun _ _ hmn ↦ Submodule.span_mono (Finset.coe_subset.mpr (wordFinset_mono S hmn))

/-- Submodule multiplication adds degrees in `wordSubmodule K S`. -/
theorem wordSubmodule_mul_le (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) (r₁ r₂ : ℕ) :
    wordSubmodule K S r₁ * wordSubmodule K S r₂ ≤ wordSubmodule K S (r₁ + r₂) := by
  rw [wordSubmodule_def, wordSubmodule_def, Submodule.span_mul_span]
  refine Submodule.span_le.mpr ?_
  rintro x ⟨a, ha, b, hb, rfl⟩
  exact mem_wordSubmodule_of_mem_wordFinset K S (mul_mem_wordFinset S ha hb)

/-- Elementwise multiplicativity of `wordSubmodule K S`. -/
theorem mul_mem_wordSubmodule (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    {S : Finset A} {r₁ r₂ : ℕ} {a b : A}
    (ha : a ∈ wordSubmodule K S r₁) (hb : b ∈ wordSubmodule K S r₂) :
    a * b ∈ wordSubmodule K S (r₁ + r₂) :=
  wordSubmodule_mul_le K S r₁ r₂ (Submodule.mul_mem_mul ha hb)

/-- The supremum of `wordSubmodule K S r` equals `Algebra.adjoin K (S : Set A)`. -/
theorem iSup_wordSubmodule_eq_adjoin (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) :
    ⨆ r : ℕ, wordSubmodule K S r = Subalgebra.toSubmodule (Algebra.adjoin K (S : Set A)) := by
  rw [Algebra.adjoin_eq_span]
  simp_rw [wordSubmodule_def]
  rw [Submodule.iSup_span]
  congr 1
  ext a
  simpa only [Set.mem_iUnion, Finset.mem_coe, SetLike.mem_coe] using
    (mem_submonoid_closure_iff_exists_wordFinset S (a := a)).symm

/-- If `S` generates `A` as a `K`-algebra, then `wordSubmodule K S r` exhausts `A`. -/
theorem iSup_wordSubmodule_eq_top (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) :
    ⨆ r : ℕ, wordSubmodule K S r = ⊤ := by
  rw [iSup_wordSubmodule_eq_adjoin, hS]; rfl

/-- Elementwise exhaustivity of `wordSubmodule K S` when `Algebra.adjoin K (S : Set A) = ⊤`. -/
theorem exists_mem_wordSubmodule (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) (a : A) :
    ∃ r : ℕ, a ∈ wordSubmodule K S r := by
  have ha : a ∈ ⨆ r : ℕ, wordSubmodule K S r := by rw [iSup_wordSubmodule_eq_top K hS]; trivial
  classical
  have hdir : Directed (· ≤ ·) (wordSubmodule K S) :=
    (wordSubmodule_mono K S).directed_le
  exact (Submodule.mem_iSup_of_directed (wordSubmodule K S) hdir).mp ha

/-- Every finite-dimensional subspace `V ≤ A` is contained in `wordSubmodule K S r` for some `r`
whenever `S` generates `A`. -/
theorem exists_le_wordSubmodule_of_finite (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤) (V : Submodule K A)
    [Module.Finite K V] :
    ∃ r : ℕ, V ≤ wordSubmodule K S r := by
  classical
  obtain ⟨B, hB⟩ := (Module.finite_def.mp ‹Module.Finite K V›)
  have hB' : ∀ v ∈ B, ∃ r : ℕ, (v : A) ∈ wordSubmodule K S r :=
    fun v _ ↦ exists_mem_wordSubmodule K hS (v : A)
  choose r hr using hB'
  let R : ℕ := B.attach.sup fun v ↦ r v.1 v.2
  refine ⟨R, ?_⟩
  intro x hx
  have hx' : (⟨x, hx⟩ : V) ∈ Submodule.span K (B : Set V) := by rw [hB]; trivial
  have himg : x ∈ Submodule.span K (Subtype.val '' (B : Set V)) := by
    simpa [Submodule.map_span] using Submodule.mem_map_of_mem (f := V.subtype) hx'
  refine Submodule.span_le.mpr ?_ himg
  rintro y ⟨v, hv, rfl⟩
  exact wordSubmodule_mono K S (Finset.le_sup (f := fun w : B ↦ r w.1 w.2)
    (Finset.mem_attach B ⟨v, hv⟩)) (hr v hv)

end WordFiltration

/-! ### 2. Subspace Invariance and Amenable Algebras -/

section AmenableAlgebra

/-- A finite-dimensional subspace `W ≤ A` is *(V, ε)-invariant* if `V * W` is finite-dimensional
and `dim_K(V * W) < (1 + ε) * dim_K(W)`. -/
def IsSubspaceInvariant (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (V : Submodule K A) (ε : ℝ) (W : Submodule K A) : Prop :=
  Module.Finite K W ∧ Module.Finite K ↥(V * W) ∧
    (Module.finrank K ↥(V * W) : ℝ) < (1 + ε) * (Module.finrank K ↥W : ℝ)

/-- Definitional unfolding of `IsSubspaceInvariant`. -/
theorem isSubspaceInvariant_def (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (V : Submodule K A) (ε : ℝ) (W : Submodule K A) :
    IsSubspaceInvariant K V ε W =
      (Module.Finite K W ∧ Module.Finite K ↥(V * W) ∧
        (Module.finrank K ↥(V * W) : ℝ) < (1 + ε) * (Module.finrank K ↥W : ℝ)) :=
  (rfl)

/-- Logical characterization of `IsSubspaceInvariant`. -/
@[simp]
theorem isSubspaceInvariant_iff (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (V : Submodule K A) (ε : ℝ) (W : Submodule K A) :
    IsSubspaceInvariant K V ε W ↔
      Module.Finite K W ∧ Module.Finite K ↥(V * W) ∧
        (Module.finrank K ↥(V * W) : ℝ) < (1 + ε) * (Module.finrank K ↥W : ℝ) :=
  Iff.rfl

/-- If `W` is `(V, ε)`-invariant, then `0 < finrank K W`. -/
theorem IsSubspaceInvariant.finrank_pos {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {V W : Submodule K A} {ε : ℝ} (hW : IsSubspaceInvariant K V ε W) :
    0 < Module.finrank K W := by
  by_contra h0
  have hle : Module.finrank K W = 0 := Nat.eq_zero_of_not_pos h0
  have hlt := hW.2.2
  rw [hle, Nat.cast_zero, mul_zero] at hlt
  have hnonneg : (0 : ℝ) ≤ (Module.finrank K ↥(V * W) : ℝ) := Nat.cast_nonneg _
  linarith

/-- If `W` is `(V, ε)`-invariant, then `W ≠ ⊥`. -/
theorem IsSubspaceInvariant.ne_bot {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {V W : Submodule K A} {ε : ℝ} (hW : IsSubspaceInvariant K V ε W) :
    W ≠ ⊥ := by
  have hfin := hW.1
  have hpos := hW.finrank_pos
  intro hbot
  rw [hbot, finrank_bot] at hpos
  exact Nat.lt_irrefl 0 hpos

/-- Product of two finite-dimensional submodules of a `K`-algebra is finite-dimensional. -/
theorem finite_mul_submodule {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (V W : Submodule K A) [Module.Finite K V] [Module.Finite K W] :
    Module.Finite K ↥(V * W) := by
  classical
  obtain ⟨sV, hsV⟩ := (Module.finite_def.mp ‹Module.Finite K V›)
  obtain ⟨sW, hsW⟩ := (Module.finite_def.mp ‹Module.Finite K W›)
  have hsV' : Submodule.span K (Subtype.val '' (sV : Set V)) = V := by
    have hmap := congrArg (Submodule.map V.subtype) hsV
    simpa [Submodule.map_span] using hmap
  have hsW' : Submodule.span K (Subtype.val '' (sW : Set W)) = W := by
    have hmap := congrArg (Submodule.map W.subtype) hsW
    simpa [Submodule.map_span] using hmap
  rw [← hsV', ← hsW', Submodule.span_mul_span]
  refine FiniteDimensional.span_of_finite K ?_
  exact Set.Finite.mul ((sV.finite_toSet).image Subtype.val)
    ((sW.finite_toSet).image Subtype.val)

private lemma finite_sup_submodule {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (P Q : Submodule K A) [Module.Finite K P] [Module.Finite K Q] :
    Module.Finite K ↥(P ⊔ Q) :=
  Module.Finite.iff_fg.mpr
    ((Module.Finite.iff_fg.mp ‹Module.Finite K P›).sup
      (Module.Finite.iff_fg.mp ‹Module.Finite K Q›))

/-- An associative `K`-algebra `A` is *amenable* if it admits an increasing, exhausting sequence
of finite-dimensional subspaces `W n` satisfying `dim(W n ⊔ V * W n) / dim(W n) → 1` for every
finite-dimensional subspace `V ≤ A`. -/
def IsAmenableAlgebra (K A : Type*) [Field K] [Ring A] [Algebra K A] : Prop :=
  ∃ W : ℕ → Submodule K A, Monotone W ∧ (∀ n, Module.Finite K ↥(W n)) ∧
    (⨆ n, W n = ⊤) ∧
      ∀ V : Submodule K A, Module.Finite K ↥V →
        Filter.Tendsto
          (fun n ↦ (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ))
          Filter.atTop (nhds 1)

/-- Definitional unfolding of `IsAmenableAlgebra`. -/
theorem isAmenableAlgebra_def (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    IsAmenableAlgebra K A =
      (∃ W : ℕ → Submodule K A, Monotone W ∧ (∀ n, Module.Finite K ↥(W n)) ∧
        (⨆ n, W n = ⊤) ∧
          ∀ V : Submodule K A, Module.Finite K ↥V →
            Filter.Tendsto
              (fun n ↦ (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ))
              Filter.atTop (nhds 1)) :=
  (rfl)

/-- Logical characterization of `IsAmenableAlgebra`. -/
@[simp]
theorem isAmenableAlgebra_iff (K A : Type*) [Field K] [Ring A] [Algebra K A] :
    IsAmenableAlgebra K A ↔
      ∃ W : ℕ → Submodule K A, Monotone W ∧ (∀ n, Module.Finite K ↥(W n)) ∧
        (⨆ n, W n = ⊤) ∧
          ∀ V : Submodule K A, Module.Finite K ↥V →
            Filter.Tendsto
              (fun n ↦ (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ))
              Filter.atTop (nhds 1) :=
  Iff.rfl

/-- In a `K`-algebra `A`, if `V ≤ A` is finite-dimensional and contains `1`, then `W ≤ V * W`
and `W ⊔ V * W = V * W`. -/
theorem sup_mul_eq_mul_of_one_mem {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {V W : Submodule K A} (h1 : (1 : A) ∈ V) : W ⊔ V * W = V * W := by
  refine sup_eq_right.mpr fun w hw ↦ ?_
  simpa only [one_mul] using Submodule.mul_mem_mul h1 hw

/-- An amenable algebra admits a `(V, ε)`-invariant subspace for every finite-dimensional
subspace `V ≤ A` and every `ε > 0`. -/
theorem IsAmenableAlgebra.exists_invariant {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (hA : IsAmenableAlgebra K A) (V : Submodule K A) [Module.Finite K V]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ W : Submodule K A, IsSubspaceInvariant K V ε W := by
  obtain ⟨W, _, hWfin, _, hlim⟩ := hA
  have htend := hlim V inferInstance
  have hEv1 : ∀ᶠ n in Filter.atTop,
      (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ) < 1 + ε :=
    htend.eventually (gt_mem_nhds (by linarith))
  have hEv2 : ∀ᶠ n in Filter.atTop,
      0 < (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ) :=
    htend.eventually (lt_mem_nhds zero_lt_one)
  obtain ⟨n, hlt, hpos⟩ := (hEv1.and hEv2).exists
  have hWpos : 0 < (Module.finrank K ↥(W n) : ℝ) := by
    by_contra hle
    have h0 : (Module.finrank K ↥(W n) : ℝ) = 0 :=
      le_antisymm (not_lt.mp hle) (Nat.cast_nonneg _)
    rw [h0, div_zero] at hpos
    exact lt_irrefl 0 hpos
  have _instWn := hWfin n
  have _instVWn := finite_mul_submodule V (W n)
  refine ⟨W n, _instWn, _instVWn, ?_⟩
  have hle : (Module.finrank K ↥(V * W n) : ℝ) ≤ (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) := by
    exact_mod_cast Submodule.finrank_mono le_sup_right
  exact hle.trans_lt ((div_lt_iff₀ hWpos).mp hlt)

/-- Over a domain `[IsDomain A]`, `IsAmenableAlgebra K A` is equivalent to the literal Følner
ratio `dim(V * W n) / dim(W n) → 1` over all nontrivial finite-dimensional subspaces `V ≠ ⊥`. -/
theorem isAmenableAlgebra_iff_forall_ne_bot (K A : Type*) [Field K] [Ring A] [IsDomain A]
    [Algebra K A] :
    IsAmenableAlgebra K A ↔
      ∃ W : ℕ → Submodule K A, Monotone W ∧ (∀ n, Module.Finite K ↥(W n)) ∧
        (⨆ n, W n = ⊤) ∧
          ∀ V : Submodule K A, Module.Finite K ↥V → V ≠ ⊥ →
            Filter.Tendsto
              (fun n ↦ (Module.finrank K ↥(V * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ))
              Filter.atTop (nhds 1) := by
  constructor
  · rintro ⟨W, hmono, hfin, hsup, hlim⟩
    refine ⟨W, hmono, hfin, hsup, fun V hV hVne ↦ ?_⟩
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hVne
    have hlim' := hlim V hV
    have hposW : ∀ᶠ n in Filter.atTop, 0 < Module.finrank K ↥(W n) := by
      filter_upwards [hlim'.eventually (lt_mem_nhds zero_lt_one)] with n hn
      by_contra h0
      have h0' : Module.finrank K ↥(W n) = 0 := Nat.eq_zero_of_not_pos h0
      rw [h0', Nat.cast_zero, div_zero] at hn
      exact lt_irrefl 0 hn
    have hmul_le : ∀ n, Module.finrank K ↥(W n) ≤ Module.finrank K ↥(V * W n) := by
      intro n
      have _instWn := hfin n
      have _instVWn := finite_mul_submodule V (W n)
      let f : W n →ₗ[K] ↥(V * W n) :=
        { toFun := fun w ↦ ⟨v * w.1, Submodule.mul_mem_mul hv w.2⟩
          map_add' := fun x y ↦ Subtype.ext (mul_add v x.1 y.1)
          map_smul' := fun c x ↦ Subtype.ext (mul_smul_comm c v x.1) }
      have hf : Function.Injective f := fun x y hxy ↦
        Subtype.ext (mul_left_cancel₀ hv0 (congrArg Subtype.val hxy))
      exact LinearMap.finrank_le_finrank_of_injective hf
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim' ?_ ?_
    · filter_upwards [hposW] with n hn
      have hn' : (0 : ℝ) < Module.finrank K ↥(W n) := Nat.cast_pos.mpr hn
      rw [le_div_iff₀ hn', one_mul]
      exact Nat.cast_le.mpr (hmul_le n)
    · filter_upwards with n
      have _instWn := hfin n
      have _instVWn := finite_mul_submodule V (W n)
      have _instSup := finite_sup_submodule (W n) (V * W n)
      refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
      exact Nat.cast_le.mpr (Submodule.finrank_mono le_sup_right)
  · rintro ⟨W, hmono, hfin, hsup, hlim⟩
    refine ⟨W, hmono, hfin, hsup, fun V hV ↦ ?_⟩
    let V' : Submodule K A := Submodule.span K {(1 : A)} ⊔ V
    have hV'fin : Module.Finite K ↥V' :=
      let _ := hV
      let _ : Module.Finite K ↥(Submodule.span K {(1 : A)}) :=
        FiniteDimensional.span_of_finite K (Set.finite_singleton 1)
      finite_sup_submodule _ _
    have hV'ne : V' ≠ ⊥ := by
      intro hbot
      have h1 : (1 : A) ∈ V' := Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton 1))
      rw [hbot, Submodule.mem_bot] at h1
      exact one_ne_zero h1
    have hlim' := hlim V' hV'fin hV'ne
    have heq : ∀ n, W n ⊔ V * W n = V' * W n := fun n ↦ by
      have hmul1 : Submodule.span K {(1 : A)} * W n = W n := by
        refine le_antisymm ?_ (fun w hw ↦ ?_)
        · rw [Submodule.mul_le]
          rintro x hx w hw
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          simpa [Algebra.smul_def] using (W n).smul_mem c hw
        · simpa [one_mul] using
            Submodule.mul_mem_mul (Submodule.subset_span (Set.mem_singleton 1)) hw
      calc W n ⊔ V * W n = Submodule.span K {(1 : A)} * W n ⊔ V * W n := by rw [hmul1]
        _ = V' * W n := (Submodule.sup_mul (Submodule.span K {(1 : A)}) V (W n)).symm
    have hfun : (fun n ↦ (Module.finrank K ↥(W n ⊔ V * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ)) =
        (fun n ↦ (Module.finrank K ↥(V' * W n) : ℝ) / (Module.finrank K ↥(W n) : ℝ)) := by
      ext n; rw [heq n]
    rw [hfun]
    exact hlim'

end AmenableAlgebra

/-! ### 3. Asymptotic Homomorphisms, Conjugacy, and Linear Sofic Approximations -/

section LinearSoficApprox

/-- A sequence of `K`-linear maps `φ k : A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` is an
*asymptotic homomorphism* if `(φ k (a * b) - φ k a * φ k b).normRank → 0` as `k → ∞` for all
`a, b ∈ A`. -/
def IsAsymptoticHom {K A : Type*} [Field K] [Ring A] [Algebra K A] (n : ℕ → ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) : Prop :=
  ∀ a b : A, Filter.Tendsto (fun k ↦ (φ k (a * b) - φ k a * φ k b).normRank) Filter.atTop (nhds 0)

/-- Definitional unfolding of `IsAsymptoticHom`. -/
theorem isAsymptoticHom_def {K A : Type*} [Field K] [Ring A] [Algebra K A] (n : ℕ → ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsAsymptoticHom n φ =
      (∀ a b : A, Filter.Tendsto (fun k ↦ (φ k (a * b) - φ k a * φ k b).normRank)
        Filter.atTop (nhds 0)) :=
  (rfl)

/-- Logical characterization of `IsAsymptoticHom`. -/
@[simp]
theorem isAsymptoticHom_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] (n : ℕ → ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsAsymptoticHom n φ ↔
      ∀ a b : A, Filter.Tendsto (fun k ↦ (φ k (a * b) - φ k a * φ k b).normRank)
        Filter.atTop (nhds 0) :=
  Iff.rfl

/-- An asymptotic homomorphism that is also asymptotically unital: `(φ k 1 - 1).normRank → 0`. -/
def IsUnitalAsymptoticHom {K A : Type*} [Field K] [Ring A] [Algebra K A] (n : ℕ → ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) : Prop :=
  Filter.Tendsto (fun k ↦ (φ k 1 - 1).normRank) Filter.atTop (nhds 0) ∧ IsAsymptoticHom n φ

/-- Definitional unfolding of `IsUnitalAsymptoticHom`. -/
theorem isUnitalAsymptoticHom_def {K A : Type*} [Field K] [Ring A] [Algebra K A] (n : ℕ → ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsUnitalAsymptoticHom n φ =
      (Filter.Tendsto (fun k ↦ (φ k 1 - 1).normRank) Filter.atTop (nhds 0) ∧
        IsAsymptoticHom n φ) :=
  (rfl)

/-- Logical characterization of `IsUnitalAsymptoticHom`. -/
@[simp]
theorem isUnitalAsymptoticHom_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] (n : ℕ → ℕ)
    (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsUnitalAsymptoticHom n φ ↔
      Filter.Tendsto (fun k ↦ (φ k 1 - 1).normRank) Filter.atTop (nhds 0) ∧
        IsAsymptoticHom n φ :=
  Iff.rfl

/-- An asymptotic homomorphism induces a `Matrix.Ultraproduct.IsAsymptoticAlgHom` along any free
ultrafilter when asymptotically unital. -/
theorem IsUnitalAsymptoticHom.isAsymptoticAlgHom {K A : Type*} [Field K] [Ring A] [Algebra K A]
    {n : ℕ → ℕ} {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsUnitalAsymptoticHom n φ) {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    Matrix.Ultraproduct.IsAsymptoticAlgHom ω φ := by
  refine ⟨tendsto_nhds_unique (Matrix.Ultraproduct.tendsto_seqNormRank ω _)
    (hφ.1.mono_left hω.le_atTop), fun a b ↦ ?_⟩
  exact tendsto_nhds_unique (Matrix.Ultraproduct.tendsto_seqNormRank ω _)
    ((hφ.2 a b).mono_left hω.le_atTop)

/-- Two sequences `φ, ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` are conjugate in the
metric ultraproduct `Matrix.Ultraproduct ω n K`. -/
def AreUltraproductConjugate {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (ω : Ultrafilter ℕ) {n : ℕ → ℕ} (φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    Prop :=
  ∃ M : (Matrix.Ultraproduct ω n K)ˣ, ∀ a : A,
    (Matrix.Ultraproduct.mk (fun k ↦ φ k a) : Matrix.Ultraproduct ω n K) =
      M.1 * Matrix.Ultraproduct.mk (fun k ↦ ψ k a) * M⁻¹.1

/-- Definitional unfolding of `AreUltraproductConjugate`. -/
theorem areUltraproductConjugate_def {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (ω : Ultrafilter ℕ) {n : ℕ → ℕ} (φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    AreUltraproductConjugate ω φ ψ =
      (∃ M : (Matrix.Ultraproduct ω n K)ˣ, ∀ a : A,
        (Matrix.Ultraproduct.mk (fun k ↦ φ k a) : Matrix.Ultraproduct ω n K) =
          M.1 * Matrix.Ultraproduct.mk (fun k ↦ ψ k a) * M⁻¹.1) :=
  (rfl)

/-- Logical characterization of `AreUltraproductConjugate`. -/
@[simp]
theorem areUltraproductConjugate_iff {K A : Type*} [Field K] [Ring A] [Algebra K A]
    (ω : Ultrafilter ℕ) {n : ℕ → ℕ} (φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    AreUltraproductConjugate ω φ ψ ↔
      ∃ M : (Matrix.Ultraproduct ω n K)ˣ, ∀ a : A,
        (Matrix.Ultraproduct.mk (fun k ↦ φ k a) : Matrix.Ultraproduct ω n K) =
          M.1 * Matrix.Ultraproduct.mk (fun k ↦ ψ k a) * M⁻¹.1 :=
  Iff.rfl

/-- Two sequences `φ, ψ` are uniformly asymptotically conjugate on a finite generating set `S` if
for every `ε > 0`, for all sufficiently large `k` there exists `M_k ∈ GL (Fin (n k)) K` such that
`rk(φ_k(s) - M_k ψ_k(s) M_k⁻¹) < ε` for all `s ∈ S`. -/
def AreUniformlyConjugate {K A : Type*} [Field K] [Ring A] [Algebra K A] (n : ℕ → ℕ)
    (S : Finset A) (φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∃ M : GL (Fin (n k)) K,
    ∀ s ∈ S, (φ k s - M.1 * ψ k s * M⁻¹.1).normRank < ε

/-- Definitional unfolding of `AreUniformlyConjugate`. -/
theorem areUniformlyConjugate_def {K A : Type*} [Field K] [Ring A] [Algebra K A] (n : ℕ → ℕ)
    (S : Finset A) (φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    AreUniformlyConjugate n S φ ψ =
      (∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∃ M : GL (Fin (n k)) K,
        ∀ s ∈ S, (φ k s - M.1 * ψ k s * M⁻¹.1).normRank < ε) :=
  (rfl)

/-- Logical characterization of `AreUniformlyConjugate`. -/
@[simp]
theorem areUniformlyConjugate_iff {K A : Type*} [Field K] [Ring A] [Algebra K A] (n : ℕ → ℕ)
    (S : Finset A) (φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    AreUniformlyConjugate n S φ ψ ↔
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∃ M : GL (Fin (n k)) K,
        ∀ s ∈ S, (φ k s - M.1 * ψ k s * M⁻¹.1).normRank < ε :=
  Iff.rfl

/-- Symmetry of `AreUniformlyConjugate` via `M⁻¹` and conjugation invariance of `Matrix.normRank`.
-/
theorem AreUniformlyConjugate.symm {K A : Type*} [Field K] [Ring A] [Algebra K A] {n : ℕ → ℕ}
    {S : Finset A} {φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (h : AreUniformlyConjugate n S φ ψ) : AreUniformlyConjugate n S ψ φ := by
  intro ε hε
  filter_upwards [h ε hε] with k ⟨M, hM⟩
  refine ⟨M⁻¹, fun s hs ↦ ?_⟩
  have hL : M⁻¹.1 * M.1 = 1 := by rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  have hmid : M⁻¹.1 * (M.1 * ψ k s * M⁻¹.1) * M.1 = ψ k s := by
    calc M⁻¹.1 * (M.1 * ψ k s * M⁻¹.1) * M.1
      _ = (M⁻¹.1 * M.1) * ψ k s * (M⁻¹.1 * M.1) := by simp only [mul_assoc]
      _ = ψ k s := by rw [hL, one_mul, mul_one]
  have hconj : ψ k s - (M⁻¹).1 * φ k s * (M⁻¹)⁻¹.1 =
      -((M⁻¹).1 * (φ k s - M.1 * ψ k s * M⁻¹.1) * (M⁻¹)⁻¹.1) := by
    rw [inv_inv, mul_sub, sub_mul, hmid]
    abel
  rw [hconj, Matrix.normRank_neg, show (M⁻¹)⁻¹.1 = (M⁻¹.1)⁻¹ from Matrix.coe_units_inv (M⁻¹),
    Matrix.normRank_conj (M⁻¹)]
  exact hM s hs

/-- Uniform asymptotic conjugacy on a finite generating set `S` implies ultraproduct conjugacy
along every free ultrafilter `ω`. -/
theorem AreUniformlyConjugate.areUltraproductConjugate {K A : Type*} [Field K] [Ring A]
    [Algebra K A] {n : ℕ → ℕ} {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    {φ ψ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (h : AreUniformlyConjugate n S φ ψ) {ω : Ultrafilter ℕ} (hω : ω.IsFree)
    (hφ : Matrix.Ultraproduct.IsAsymptoticAlgHom ω φ)
    (hψ : Matrix.Ultraproduct.IsAsymptoticAlgHom ω ψ) :
    AreUltraproductConjugate ω φ ψ :=
  (Matrix.Ultraproduct.exists_unit_conj_mk_eq_iff hω hφ hψ hS).mpr
    fun ε hε ↦ (h ε hε).filter_mono hω.le_atTop

/-- A `K`-linear map `φ : A →ₗ[K] Matrix (Fin n) (Fin n) K` is a *`d`-approximation* of
`(A, S)` (`0 < d`) if there exists a subspace `U ≤ K^n` of dimension at least `(1 - 1/d) n` on
which `φ` is `d`-multiplicative (`φ(xy)u = φ(x)φ(y)u` for `x, y ∈ A_{≤ d}`, `u ∈ U`), and every
nonzero `a ∈ A_{≤ d}` has `(φ a).normRank ≥ 1 - 1/d`. -/
def IsDApprox (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A] (S : Finset A) (d : ℕ)
    {n : ℕ} (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) : Prop :=
  0 < d ∧ ∃ U : Submodule K (Fin n → K),
    (∀ x ∈ wordSubmodule K S d, ∀ y ∈ wordSubmodule K S d, ∀ u ∈ U,
      φ (x * y) *ᵥ u = (φ x * φ y) *ᵥ u) ∧
    (1 - 1 / (d : ℝ)) * (n : ℝ) ≤ (Module.finrank K ↥U : ℝ) ∧
    ∀ a ∈ wordSubmodule K S d, a ≠ 0 → 1 - 1 / (d : ℝ) ≤ (φ a).normRank

/-- Definitional unfolding of `IsDApprox`. -/
theorem isDApprox_def (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A] (S : Finset A)
    (d : ℕ) {n : ℕ} (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) :
    IsDApprox K S d φ =
      (0 < d ∧ ∃ U : Submodule K (Fin n → K),
        (∀ x ∈ wordSubmodule K S d, ∀ y ∈ wordSubmodule K S d, ∀ u ∈ U,
          φ (x * y) *ᵥ u = (φ x * φ y) *ᵥ u) ∧
        (1 - 1 / (d : ℝ)) * (n : ℝ) ≤ (Module.finrank K ↥U : ℝ) ∧
        ∀ a ∈ wordSubmodule K S d, a ≠ 0 → 1 - 1 / (d : ℝ) ≤ (φ a).normRank) :=
  (rfl)

/-- Logical characterization of `IsDApprox`. -/
@[simp]
theorem isDApprox_iff (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A] (S : Finset A)
    (d : ℕ) {n : ℕ} (φ : A →ₗ[K] Matrix (Fin n) (Fin n) K) :
    IsDApprox K S d φ ↔
      0 < d ∧ ∃ U : Submodule K (Fin n → K),
        (∀ x ∈ wordSubmodule K S d, ∀ y ∈ wordSubmodule K S d, ∀ u ∈ U,
          φ (x * y) *ᵥ u = (φ x * φ y) *ᵥ u) ∧
        (1 - 1 / (d : ℝ)) * (n : ℝ) ≤ (Module.finrank K ↥U : ℝ) ∧
        ∀ a ∈ wordSubmodule K S d, a ≠ 0 → 1 - 1 / (d : ℝ) ≤ (φ a).normRank :=
  Iff.rfl

/-- Monotonicity of `IsDApprox`: any `d₂`-approximation with `0 < d₁ ≤ d₂` is a
`d₁`-approximation. -/
theorem IsDApprox.mono {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A] {S : Finset A}
    {d₁ d₂ n : ℕ} (hd₁ : 0 < d₁) (hle : d₁ ≤ d₂)
    {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K} (hφ : IsDApprox K S d₂ φ) :
    IsDApprox K S d₁ φ := by
  obtain ⟨_, U, hmul, hdim, hrank⟩ := hφ
  have hinv : 1 - 1 / (d₁ : ℝ) ≤ 1 - 1 / (d₂ : ℝ) := by
    have : 1 / (d₂ : ℝ) ≤ 1 / (d₁ : ℝ) :=
      one_div_le_one_div_of_le (Nat.cast_pos.mpr hd₁) (Nat.cast_le.mpr hle)
    linarith
  refine ⟨hd₁, U, ?_, ?_, ?_⟩
  · intro x hx y hy u hu
    exact hmul x (wordSubmodule_mono K S hle hx) y (wordSubmodule_mono K S hle hy) u hu
  · exact (mul_le_mul_of_nonneg_right hinv (Nat.cast_nonneg n)).trans hdim
  · intro a ha ha0
    exact hinv.trans (hrank a (wordSubmodule_mono K S hle ha) ha0)

/-- Any `d`-approximation of a nontrivial algebra satisfies `(φ 1 - 1).normRank ≤ 2 / d`. -/
theorem IsDApprox.normRank_apply_one_sub_one_le {K : Type*} [Field K] {A : Type*} [Ring A]
    [Nontrivial A] [Algebra K A] {S : Finset A} {d n : ℕ}
    {φ : A →ₗ[K] Matrix (Fin n) (Fin n) K} (hφ : IsDApprox K S d φ) :
    (φ 1 - 1).normRank ≤ 2 / (d : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Matrix.normRank_of_zero]; positivity
  obtain ⟨hd, U, hmul, hdim, hrank⟩ := hφ
  have h1 : (1 : A) ∈ wordSubmodule K S d := one_mem_wordSubmodule K S d
  have hrP : (1 - 1 / (d : ℝ)) * (n : ℝ) ≤ ((φ 1).rank : ℝ) := by
    have hP := hrank 1 h1 one_ne_zero
    rw [Matrix.normRank_def] at hP
    exact (le_div_iff₀ (Nat.cast_pos.mpr hn)).mp hP
  let T : (Fin n → K) →ₗ[K] (Fin n → K) := (φ 1 - 1).mulVecLin
  have him : LinearMap.range (T.comp U.subtype) ≤ LinearMap.ker (φ 1).mulVecLin := by
    rintro v ⟨⟨u, hu⟩, rfl⟩
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply,
      Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_sub, Matrix.mulVec_mulVec]
    have hidem := hmul 1 h1 1 h1 u hu
    rw [one_mul] at hidem
    change (φ 1 * φ 1) *ᵥ u - φ 1 *ᵥ u = 0
    rw [← hidem, sub_self]
  have hker_dim : (Module.finrank K ↥(LinearMap.ker (φ 1).mulVecLin) : ℝ) ≤ (n : ℝ) / (d : ℝ) := by
    have hrn := (φ 1).mulVecLin.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn
    have hrk : (φ 1).rank = Module.finrank K ↥(LinearMap.range (φ 1).mulVecLin) := rfl
    have hcast : ((Module.finrank K ↥(LinearMap.ker (φ 1).mulVecLin) : ℕ) : ℝ) =
        (n : ℝ) - ((φ 1).rank : ℝ) := by
      have hsub : Module.finrank K ↥(LinearMap.ker (φ 1).mulVecLin) + (φ 1).rank = n := by
        rw [hrk, add_comm]; exact hrn
      have hreal : (Module.finrank K ↥(LinearMap.ker (φ 1).mulVecLin) : ℝ) + ((φ 1).rank : ℝ) =
          (n : ℝ) := by exact_mod_cast hsub
      linarith
    rw [hcast]
    linarith [show (1 - 1 / (d : ℝ)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (d : ℝ) by ring]
  have hU_rank : (Module.finrank K ↥(LinearMap.range (T.comp U.subtype)) : ℝ) ≤
      (n : ℝ) / (d : ℝ) :=
    (Nat.cast_le.mpr (Submodule.finrank_mono him)).trans hker_dim
  have hkerT_comp : Module.finrank K ↥(LinearMap.ker (T.comp U.subtype)) ≤
      Module.finrank K ↥(LinearMap.ker T) := by
    let g : LinearMap.ker (T.comp U.subtype) →ₗ[K] LinearMap.ker T :=
      { toFun := fun v ↦ ⟨v.1.1, LinearMap.mem_ker.mp v.2⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    have hg : Function.Injective g := fun x y hxy ↦
      Subtype.ext (Subtype.ext (congrArg (fun z : LinearMap.ker T ↦ z.1) hxy))
    exact LinearMap.finrank_le_finrank_of_injective hg
  have hrn_U := (T.comp U.subtype).finrank_range_add_finrank_ker
  have hrn_T := T.finrank_range_add_finrank_ker
  rw [Module.finrank_fin_fun] at hrn_T
  have hT_le : (Module.finrank K ↥(LinearMap.range T) : ℝ) ≤ (2 / (d : ℝ)) * (n : ℝ) := by
    have h1eq : (Module.finrank K ↥(LinearMap.range (T.comp U.subtype)) : ℝ) +
        (Module.finrank K ↥(LinearMap.ker (T.comp U.subtype)) : ℝ) =
        (Module.finrank K ↥U : ℝ) := by exact_mod_cast hrn_U
    have h2eq : (Module.finrank K ↥(LinearMap.range T) : ℝ) +
        (Module.finrank K ↥(LinearMap.ker T) : ℝ) = (n : ℝ) := by exact_mod_cast hrn_T
    have h3 : (Module.finrank K ↥(LinearMap.ker (T.comp U.subtype)) : ℝ) ≤
        (Module.finrank K ↥(LinearMap.ker T) : ℝ) := Nat.cast_le.mpr hkerT_comp
    linarith [show (1 - 1 / (d : ℝ)) * (n : ℝ) = (n : ℝ) - (n : ℝ) / (d : ℝ) by ring,
      show (2 / (d : ℝ)) * (n : ℝ) = (n : ℝ) / (d : ℝ) + (n : ℝ) / (d : ℝ) by ring]
  rw [Matrix.normRank_def]
  have hTrank : ((φ 1 - 1).rank : ℝ) = (Module.finrank K ↥(LinearMap.range T) : ℝ) := rfl
  rw [hTrank]
  exact (div_le_iff₀ (Nat.cast_pos.mpr hn)).mpr hT_le

/-- A sequence of `K`-linear maps `φ k : A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K` is a *linear
sofic approximation* of `(A, S)` if for every `d > 0`, `φ k` is a `d`-approximation for all
sufficiently large `k`. -/
def IsLinearSoficApprox (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A] (S : Finset A)
    {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) : Prop :=
  ∀ d : ℕ, 0 < d → ∀ᶠ k in Filter.atTop, IsDApprox K S d (φ k)

/-- Definitional unfolding of `IsLinearSoficApprox`. -/
theorem isLinearSoficApprox_def (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsLinearSoficApprox K S φ =
      (∀ d : ℕ, 0 < d → ∀ᶠ k in Filter.atTop, IsDApprox K S d (φ k)) :=
  (rfl)

/-- Logical characterization of `IsLinearSoficApprox`. -/
@[simp]
theorem isLinearSoficApprox_iff (K : Type*) [Field K] {A : Type*} [Ring A] [Algebra K A]
    (S : Finset A) {n : ℕ → ℕ} (φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K) :
    IsLinearSoficApprox K S φ ↔
      ∀ d : ℕ, 0 < d → ∀ᶠ k in Filter.atTop, IsDApprox K S d (φ k) :=
  Iff.rfl

/-- Passing to a strictly increasing (or tending-to-top) subsequence preserves
`IsLinearSoficApprox`. -/
theorem IsLinearSoficApprox.comp_tendsto {K : Type*} [Field K] {A : Type*} [Ring A] [Algebra K A]
    {S : Finset A} {n : ℕ → ℕ} {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ) {m : ℕ → ℕ}
    (hm : Filter.Tendsto m Filter.atTop Filter.atTop) :
    IsLinearSoficApprox K S (fun j ↦ φ (m j)) :=
  fun d hd ↦ hm.eventually (hφ d hd)

/-- Every linear sofic approximation of a finitely generated nontrivial algebra is a unital
asymptotic homomorphism. -/
theorem IsLinearSoficApprox.isUnitalAsymptoticHom {K : Type*} [Field K] {A : Type*} [Ring A]
    [Nontrivial A] [Algebra K A] {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    {n : ℕ → ℕ} {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ) :
    IsUnitalAsymptoticHom n φ := by
  constructor
  · refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨d, hd⟩ := exists_nat_one_div_lt (half_pos hε)
    have hd_pos : 0 < d + 1 := Nat.succ_pos d
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hφ (d + 1) hd_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.normRank_nonneg _)]
    have hle := (hN k hk).normRank_apply_one_sub_one_le
    have h2 : 2 / ((d + 1 : ℕ) : ℝ) < ε := by
      have hd' : (1 : ℝ) / ((d : ℝ) + 1) < ε / 2 := by simpa using hd
      calc 2 / ((d + 1 : ℕ) : ℝ) = 2 * (1 / ((d : ℝ) + 1)) := by push_cast; ring
        _ < 2 * (ε / 2) := mul_lt_mul_of_pos_left hd' (by norm_num)
        _ = ε := by ring
    exact hle.trans_lt h2
  · intro a b
    obtain ⟨ra, ha⟩ := exists_mem_wordSubmodule K hS a
    obtain ⟨rb, hb⟩ := exists_mem_wordSubmodule K hS b
    refine Metric.tendsto_atTop.mpr fun ε hε ↦ ?_
    obtain ⟨d0, hd0⟩ := exists_nat_one_div_lt hε
    let d : ℕ := max (d0 + 1) (max ra rb)
    have hd_pos : 0 < d := lt_of_lt_of_le (Nat.succ_pos d0) (le_max_left _ _)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hφ d hd_pos)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Matrix.normRank_nonneg _)]
    rcases Nat.eq_zero_or_pos (n k) with hn0 | hnpos
    · rw [Matrix.normRank_def, show (n k : ℝ) = 0 by exact_mod_cast hn0, div_zero]; exact hε
    obtain ⟨_, U, hmul, hdim, _⟩ := hN k hk
    have ha' : a ∈ wordSubmodule K S d :=
      wordSubmodule_mono K S ((le_max_left ra rb).trans (le_max_right _ _)) ha
    have hb' : b ∈ wordSubmodule K S d :=
      wordSubmodule_mono K S ((le_max_right ra rb).trans (le_max_right _ _)) hb
    let T : (Fin (n k) → K) →ₗ[K] (Fin (n k) → K) := (φ k (a * b) - φ k a * φ k b).mulVecLin
    have hUker : U ≤ LinearMap.ker T := fun u hu ↦ by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.sub_mulVec, hmul a ha' b hb' u hu,
        sub_self]
    have hrn := T.finrank_range_add_finrank_ker
    rw [Module.finrank_fin_fun] at hrn
    have hker_ge : (Module.finrank K ↥U : ℝ) ≤ (Module.finrank K ↥(LinearMap.ker T) : ℝ) :=
      Nat.cast_le.mpr (Submodule.finrank_mono hUker)
    have hTrank : (Module.finrank K ↥(LinearMap.range T) : ℝ) +
        (Module.finrank K ↥(LinearMap.ker T) : ℝ) = (n k : ℝ) := by exact_mod_cast hrn
    have hrank_le : ((φ k (a * b) - φ k a * φ k b).rank : ℝ) ≤ (1 / (d : ℝ)) * (n k : ℝ) := by
      have hreq : ((φ k (a * b) - φ k a * φ k b).rank : ℝ) =
          (Module.finrank K ↥(LinearMap.range T) : ℝ) := rfl
      linarith [show (1 - 1 / (d : ℝ)) * (n k : ℝ) = (n k : ℝ) - (1 / (d : ℝ)) * (n k : ℝ) by
        ring]
    have hnorm_le : (φ k (a * b) - φ k a * φ k b).normRank ≤ 1 / (d : ℝ) := by
      rw [Matrix.normRank_def]
      exact (div_le_iff₀ (Nat.cast_pos.mpr hnpos)).mpr hrank_le
    have h1d : (1 : ℝ) / (d : ℝ) ≤ 1 / ((d0 : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity)
        (by exact_mod_cast le_max_left (d0 + 1) (max ra rb))
    exact hnorm_le.trans_lt (h1d.trans_lt (by simpa using hd0))

/-- Every linear sofic approximation induces a `Matrix.Ultraproduct.IsAsymptoticAlgHom` along any
free ultrafilter `ω`. -/
theorem IsLinearSoficApprox.isAsymptoticAlgHom {K : Type*} [Field K] {A : Type*} [Ring A]
    [Nontrivial A] [Algebra K A] {S : Finset A} (hS : Algebra.adjoin K (S : Set A) = ⊤)
    {n : ℕ → ℕ} {φ : ∀ k, A →ₗ[K] Matrix (Fin (n k)) (Fin (n k)) K}
    (hφ : IsLinearSoficApprox K S φ) {ω : Ultrafilter ℕ} (hω : ω.IsFree) :
    Matrix.Ultraproduct.IsAsymptoticAlgHom ω φ :=
  (hφ.isUnitalAsymptoticHom hS).isAsymptoticAlgHom hω

end LinearSoficApprox

end Papers.arxiv_2602_05039
