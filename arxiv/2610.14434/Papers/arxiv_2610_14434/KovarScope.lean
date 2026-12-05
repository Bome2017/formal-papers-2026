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

public import Papers.arxiv_2610_14434.KovarVanDouwen

/-!
# Independence of the $k$-Irreducible Classification from General Van Douwen Properties

In `KovarVanDouwenSpace`, the $k$-irreducible compact saturated subsets are exhausted by the
singletons together with `Set.univ`. As observed in Section 5 of Xu and Ji (`arXiv:2610.14434v1`),
this classification does not follow merely from countability, infinitude, compactness, the
Fréchet–Urysohn and $\mathrm{US}$ properties, and anti-Hausdorffness: it relies on Kovář's
description of proper closed subsets in the chosen $\omega$-MAD realization.

This module formalizes that sharpness observation under standard Lean axioms by constructing a
countably infinite space `KovarScopeSpace` (`KovarVanDouwenSpace ⊕ ℕ`) that is compact,
Fréchet–Urysohn, anti-Hausdorff, $\mathrm{US}$, and $\mathrm{KC}$, yet embeds `KovarVanDouwenSpace`
as a proper non-singleton closed subspace whose image `range inl` is an additional $k$-irreducible
subset distinct from every singleton and from `Set.univ`.

## Main declarations

- `TopologicalSpace.KovarScopeSpace`, `TopologicalSpace.KovarScopeSpace.equivSum`,
  `TopologicalSpace.KovarScopeSpace.equivNat`: carrier and explicit bijections.
- `TopologicalSpace.KovarScopeSpace.IsProperClosed`,
  `TopologicalSpace.instTopologicalSpaceKovarScopeSpace`,
  `TopologicalSpace.KovarScopeSpace.isClosedEmbedding_inl`: proper closed sets, topology, and closed
  embedding of `KovarVanDouwenSpace`.
- `TopologicalSpace.instCompactSpaceKovarScopeSpace`,
  `TopologicalSpace.instFrechetUrysohnSpaceKovarScopeSpace`,
  `TopologicalSpace.instUSSpaceKovarScopeSpace`, `TopologicalSpace.instKCSpaceKovarScopeSpace`,
  `TopologicalSpace.instAntiHausdorffSpaceKovarScopeSpace`: instances on `KovarScopeSpace`.
- `TopologicalSpace.KovarScopeSpace.isKIrreducible_range_inl`,
  `TopologicalSpace.kIrreducibles_kovarScopeSpace_ne`,
  `TopologicalSpace.exists_kovarScope_counterexample`,
  `TopologicalSpace.not_forall_kIrreducibles_eq_of_compact_frechet_us_antiHausdorff`: non-singleton
  proper $k$-irreducible witness and scope counterexamples.

## Source correspondence

Cites `Products_of_co-sober_spaces_need_not_be_co-sober.tex`
(`arXiv:2610.14434v1`, Section 5 `\label{sec:kv}`):

- `\label{rem:scope}`: `KovarScopeSpace`, `KovarScopeSpace.inl_injective`,
  `KovarScopeSpace.inr_injective`, `KovarScopeSpace.inl_ne_inr`, `KovarScopeSpace.equivSum`,
  `KovarScopeSpace.equivNat`, `KovarScopeSpace.IsProperClosed`,
  `KovarScopeSpace.isProperClosed_def`, `KovarScopeSpace.isProperClosed_iff`,
  `KovarScopeSpace.IsProperClosed.ne_univ`, `KovarScopeSpace.isOpen_iff`,
  `KovarScopeSpace.isClosed_iff`, `KovarScopeSpace.isClosed_and_ne_univ_iff`,
  `KovarScopeSpace.isClosed_range_inl`, `KovarScopeSpace.isClosedEmbedding_inl`,
  `instCountableKovarScopeSpace`, `instInfiniteKovarScopeSpace`,
  `instTopologicalSpaceKovarScopeSpace`, `instT1SpaceKovarScopeSpace`,
  `instAntiHausdorffSpaceKovarScopeSpace`, `instIrreducibleSpaceKovarScopeSpace`,
  `instCompactSpaceKovarScopeSpace`, `instFrechetUrysohnSpaceKovarScopeSpace`,
  `instUSSpaceKovarScopeSpace`, `instKCSpaceKovarScopeSpace`,
  `KovarScopeSpace.isKIrreducible_range_inl`, `KovarScopeSpace.range_inl_ne_univ`,
  `KovarScopeSpace.range_inl_ne_singleton`, `kIrreducibles_kovarScopeSpace_ne`,
  `not_coSoberSpace_kovarScopeSpace`, `exists_kovarScope_counterexample`,
  `not_forall_kIrreducibles_eq_of_compact_frechet_us_antiHausdorff`.
-/

@[expose] public section

open Filter Function Set Topology TopologicalSpace

namespace Papers.«arxiv_2610_14434»

namespace TopologicalSpace

/-! ### 1. Carrier and Explicit Enumerations of `KovarScopeSpace` -/

/-- Countably infinite disjoint union `KovarVanDouwenSpace ⊕ ℕ` equipped with a modified Kovář
topology witnessing that compactness, the Fréchet–Urysohn and $\mathrm{US}$ properties, and
anti-Hausdorffness do not force every non-singleton $k$-irreducible subset to equal `Set.univ`. -/
inductive KovarScopeSpace : Type
  /-- Left inclusion of `KovarVanDouwenSpace` into `KovarScopeSpace`. -/
  | inl : KovarVanDouwenSpace → KovarScopeSpace
  /-- Right inclusion of the countable tail `ℕ` into `KovarScopeSpace`. -/
  | inr : ℕ → KovarScopeSpace

/-- `KovarScopeSpace.inl` is injective. -/
theorem KovarScopeSpace.inl_injective : Injective KovarScopeSpace.inl :=
  fun _ _ h ↦ KovarScopeSpace.inl.inj h
/-- `KovarScopeSpace.inr` is injective. -/
theorem KovarScopeSpace.inr_injective : Injective KovarScopeSpace.inr :=
  fun _ _ h ↦ KovarScopeSpace.inr.inj h
/-- Left and right summand constructors of `KovarScopeSpace` have disjoint images. -/
theorem KovarScopeSpace.inl_ne_inr (x : KovarVanDouwenSpace) (n : ℕ) :
    KovarScopeSpace.inl x ≠ KovarScopeSpace.inr n := by simp

private lemma range_inl_union_range_inr :
    range KovarScopeSpace.inl ∪ range KovarScopeSpace.inr = (univ : Set KovarScopeSpace) := by
  ext z; cases z <;> simp
private lemma compl_range_inl_eq_range_inr :
    (range KovarScopeSpace.inl)ᶜ = range KovarScopeSpace.inr := by ext z; cases z <;> simp

/-- Canonical equivalence `KovarScopeSpace ≃ KovarVanDouwenSpace ⊕ ℕ`. -/
def KovarScopeSpace.equivSum : KovarScopeSpace ≃ KovarVanDouwenSpace ⊕ ℕ where
  toFun | .inl x => Sum.inl x | .inr n => Sum.inr n
  invFun | Sum.inl x => .inl x | Sum.inr n => .inr n
  left_inv z := by cases z <;> rfl
  right_inv s := by cases s <;> rfl
/-- Explicit definition of `KovarScopeSpace.equivSum`. -/
theorem KovarScopeSpace.equivSum_def :
    KovarScopeSpace.equivSum =
      { toFun := fun | .inl x => Sum.inl x | .inr n => Sum.inr n
        invFun := fun | Sum.inl x => .inl x | Sum.inr n => .inr n
        left_inv := fun z ↦ by cases z <;> rfl
        right_inv := fun s ↦ by cases s <;> rfl } := rfl
@[simp, grind =] theorem KovarScopeSpace.equivSum_inl (x : KovarVanDouwenSpace) :
    KovarScopeSpace.equivSum (.inl x) = Sum.inl x := rfl
@[simp, grind =] theorem KovarScopeSpace.equivSum_inr (n : ℕ) :
    KovarScopeSpace.equivSum (.inr n) = Sum.inr n := rfl
@[simp, grind =] theorem KovarScopeSpace.equivSum_symm_inl (x : KovarVanDouwenSpace) :
    KovarScopeSpace.equivSum.symm (Sum.inl x) = .inl x := rfl
@[simp, grind =] theorem KovarScopeSpace.equivSum_symm_inr (n : ℕ) :
    KovarScopeSpace.equivSum.symm (Sum.inr n) = .inr n := rfl

/-- Explicit parity bijection `KovarScopeSpace ≃ ℕ` sending `inl x` to `2 * x.val` and `inr n` to
`2 * n + 1`. -/
def KovarScopeSpace.equivNat : KovarScopeSpace ≃ ℕ where
  toFun | .inl x => 2 * x.val | .inr n => 2 * n + 1
  invFun m := if m % 2 = 0 then .inl ⟨m / 2⟩ else .inr (m / 2)
  left_inv z := by
    rcases z with ⟨⟨k⟩⟩ | n
    · have h1 : (2 * k) % 2 = 0 := by omega
      have h2 : (2 * k) / 2 = k := by omega
      simp [h1, h2]
    · have h1 : (2 * n + 1) % 2 = 1 := by omega
      have h2 : (2 * n + 1) / 2 = n := by omega
      simp [h1, h2]
  right_inv m := by by_cases hmod : m % 2 = 0 <;> simp only [hmod, ↓reduceIte] <;> omega
/-- Explicit definition of `KovarScopeSpace.equivNat`. -/
theorem KovarScopeSpace.equivNat_def :
    (KovarScopeSpace.equivNat : KovarScopeSpace → ℕ) =
      fun | .inl x => 2 * x.val | .inr n => 2 * n + 1 := rfl
@[simp, grind =] theorem KovarScopeSpace.equivNat_inl (x : KovarVanDouwenSpace) :
    KovarScopeSpace.equivNat (.inl x) = 2 * x.val := rfl
@[simp, grind =] theorem KovarScopeSpace.equivNat_inr (n : ℕ) :
    KovarScopeSpace.equivNat (.inr n) = 2 * n + 1 := rfl
@[simp, grind =] theorem KovarScopeSpace.equivNat_symm_mul_two (k : ℕ) :
    KovarScopeSpace.equivNat.symm (2 * k) = .inl ⟨k⟩ := KovarScopeSpace.equivNat.injective (by simp)
@[simp, grind =] theorem KovarScopeSpace.equivNat_symm_mul_two_add_one (n : ℕ) :
    KovarScopeSpace.equivNat.symm (2 * n + 1) = .inr n :=
  KovarScopeSpace.equivNat.injective (by simp)

/-- `KovarScopeSpace` is countable. -/
instance instCountableKovarScopeSpace : Countable KovarScopeSpace :=
  KovarScopeSpace.equivNat.injective.countable
/-- `KovarScopeSpace` is countably infinite. -/
instance instInfiniteKovarScopeSpace : Infinite KovarScopeSpace :=
  Infinite.of_injective KovarScopeSpace.inr KovarScopeSpace.inr_injective

/-! ### 2. Proper Closed Subsets, Topology, and Closed Embedding of `KovarVanDouwenSpace` -/

private lemma kovarIdeal_of_finite_aux {𝒜 : Set (Set ℕ)} {H : Set ℕ} (hH : H.Finite) :
    kovarIdeal 𝒜 H := kovarIdeal_iff.mpr ⟨∅, finite_empty, empty_subset _, by simpa using hH⟩
private lemma kovarIdeal_mono_aux {𝒜 : Set (Set ℕ)} {H₁ H₂ : Set ℕ} (hsub : H₁ ⊆ H₂)
    (hH₂ : kovarIdeal 𝒜 H₂) : kovarIdeal 𝒜 H₁ :=
  let ⟨ℱ, hfin, hℱsub, hrem⟩ := kovarIdeal_iff.mp hH₂
  kovarIdeal_iff.mpr ⟨ℱ, hfin, hℱsub, hrem.subset (sdiff_le_sdiff_right hsub)⟩
private lemma kovarIdeal_union_aux {𝒜 : Set (Set ℕ)} {H₁ H₂ : Set ℕ}
    (h₁ : kovarIdeal 𝒜 H₁) (h₂ : kovarIdeal 𝒜 H₂) : kovarIdeal 𝒜 (H₁ ∪ H₂) := by
  obtain ⟨ℱ₁, hfin₁, hsub₁, hrem₁⟩ := kovarIdeal_iff.mp h₁
  obtain ⟨ℱ₂, hfin₂, hsub₂, hrem₂⟩ := kovarIdeal_iff.mp h₂
  refine kovarIdeal_iff.mpr
    ⟨ℱ₁ ∪ ℱ₂, hfin₁.union hfin₂, union_subset hsub₁ hsub₂, (hrem₁.union hrem₂).subset ?_⟩
  intro x ⟨hx, hxnot⟩; rw [sUnion_union, mem_union, not_or] at hxnot
  exact hx.elim (fun hx₁ ↦ Or.inl ⟨hx₁, hxnot.1⟩) (fun hx₂ ↦ Or.inr ⟨hx₂, hxnot.2⟩)
private lemma kovarIdeal_mem_aux {𝒜 : Set (Set ℕ)} {A : Set ℕ} (hA : A ∈ 𝒜) : kovarIdeal 𝒜 A :=
  kovarIdeal_iff.mpr ⟨{A}, finite_singleton A, singleton_subset_iff.mpr hA, by simp⟩

/-- A subset `F : Set KovarScopeSpace` is a *proper closed candidate* if `inl ⁻¹' F` is closed in
`KovarVanDouwenSpace`, `inr ⁻¹' F` lies in `kovarIdeal kovarMadFamily`, and
`equivNat.symm (kovarLimitMap B) ∈ F` whenever `B ∈ kovarMadFamily` meets `inr ⁻¹' F` infinitely. -/
def KovarScopeSpace.IsProperClosed (F : Set KovarScopeSpace) : Prop :=
  IsClosed (KovarScopeSpace.inl ⁻¹' F) ∧ kovarIdeal kovarMadFamily (KovarScopeSpace.inr ⁻¹' F) ∧
    ∀ B ∈ kovarMadFamily, (KovarScopeSpace.inr ⁻¹' F ∩ B).Infinite →
      KovarScopeSpace.equivNat.symm (kovarLimitMap B) ∈ F
/-- Explicit formula for `TopologicalSpace.KovarScopeSpace.IsProperClosed`. -/
theorem KovarScopeSpace.isProperClosed_def (F : Set KovarScopeSpace) :
    KovarScopeSpace.IsProperClosed F = (IsClosed (KovarScopeSpace.inl ⁻¹' F) ∧
      kovarIdeal kovarMadFamily (KovarScopeSpace.inr ⁻¹' F) ∧
      ∀ B ∈ kovarMadFamily, (KovarScopeSpace.inr ⁻¹' F ∩ B).Infinite →
        KovarScopeSpace.equivNat.symm (kovarLimitMap B) ∈ F) := rfl
/-- Unfolding characterization of `TopologicalSpace.KovarScopeSpace.IsProperClosed`. -/
@[simp, grind =] theorem KovarScopeSpace.isProperClosed_iff {F : Set KovarScopeSpace} :
    KovarScopeSpace.IsProperClosed F ↔ IsClosed (KovarScopeSpace.inl ⁻¹' F) ∧
      kovarIdeal kovarMadFamily (KovarScopeSpace.inr ⁻¹' F) ∧
      ∀ B ∈ kovarMadFamily, (KovarScopeSpace.inr ⁻¹' F ∩ B).Infinite →
        KovarScopeSpace.equivNat.symm (kovarLimitMap B) ∈ F := Iff.rfl
/-- Every set satisfying `KovarScopeSpace.IsProperClosed` is a proper subset of `Set.univ`. -/
theorem KovarScopeSpace.IsProperClosed.ne_univ {F : Set KovarScopeSpace}
    (hF : KovarScopeSpace.IsProperClosed F) : F ≠ univ := by
  rintro rfl; exact not_kovarIdeal_univ_kovarMadFamily (by simpa using hF.2.1)
private lemma isProperClosed_of_finite {F : Set KovarScopeSpace} (hF : F.Finite) :
    KovarScopeSpace.IsProperClosed F :=
  let hinr := hF.preimage KovarScopeSpace.inr_injective.injOn
  ⟨(hF.preimage KovarScopeSpace.inl_injective.injOn).isClosed,
    kovarIdeal_of_finite_aux hinr, fun _ _ hinf ↦ False.elim (hinf (hinr.subset inter_subset_left))⟩
private lemma isProperClosed_union {F₁ F₂ : Set KovarScopeSpace}
    (h₁ : KovarScopeSpace.IsProperClosed F₁) (h₂ : KovarScopeSpace.IsProperClosed F₂) :
    KovarScopeSpace.IsProperClosed (F₁ ∪ F₂) := by
  refine ⟨h₁.1.union h₂.1, kovarIdeal_union_aux h₁.2.1 h₂.2.1, fun B hB hinf ↦ ?_⟩
  have hsub : (KovarScopeSpace.inr ⁻¹' (F₁ ∪ F₂)) ∩ B ⊆
      (KovarScopeSpace.inr ⁻¹' F₁ ∩ B) ∪ (KovarScopeSpace.inr ⁻¹' F₂ ∩ B) := by
    rintro n ⟨hn₁ | hn₂, hnB⟩; exacts [Or.inl ⟨hn₁, hnB⟩, Or.inr ⟨hn₂, hnB⟩]
  exact (infinite_union.mp (hinf.mono hsub)).elim
    (fun hinf₁ ↦ Or.inl (h₁.2.2 B hB hinf₁)) (fun hinf₂ ↦ Or.inr (h₂.2.2 B hB hinf₂))
private lemma isProperClosed_image_inr_union_of_finite {C : Set ℕ} {L : Set KovarScopeSpace}
    (hC : kovarIdeal kovarMadFamily C) (hL : L.Finite)
    (hlim : ∀ A ∈ kovarMadFamily, (C ∩ A).Infinite →
      KovarScopeSpace.equivNat.symm (kovarLimitMap A) ∈ L) :
    KovarScopeSpace.IsProperClosed (KovarScopeSpace.inr '' C ∪ L) := by
  have hinl_eq : KovarScopeSpace.inl ⁻¹' (KovarScopeSpace.inr '' C ∪ L) =
      KovarScopeSpace.inl ⁻¹' L := by ext x; simp
  have hinr_eq : KovarScopeSpace.inr ⁻¹' (KovarScopeSpace.inr '' C ∪ L) =
      C ∪ KovarScopeSpace.inr ⁻¹' L := by
    rw [preimage_union, preimage_image_eq C KovarScopeSpace.inr_injective]
  have hinr_L := hL.preimage KovarScopeSpace.inr_injective.injOn
  refine ⟨hinl_eq ▸ (hL.preimage KovarScopeSpace.inl_injective.injOn).isClosed,
    hinr_eq ▸ kovarIdeal_union_aux hC (kovarIdeal_of_finite_aux hinr_L), fun A hA hinf ↦ ?_⟩
  rw [hinr_eq] at hinf
  exact Or.inr (hlim A hA fun hfin ↦ hinf ((hfin.union hinr_L).subset fun n ⟨hn, hnA⟩ ↦
    hn.elim (fun hnC ↦ Or.inl ⟨hnC, hnA⟩) Or.inr))

/-- Topology on `KovarScopeSpace` whose open sets are `∅` together with complements of subsets
satisfying `KovarScopeSpace.IsProperClosed`. -/
instance instTopologicalSpaceKovarScopeSpace : TopologicalSpace KovarScopeSpace where
  IsOpen U := U = ∅ ∨ KovarScopeSpace.IsProperClosed Uᶜ
  isOpen_univ := Or.inr <| by simpa using isProperClosed_of_finite finite_empty
  isOpen_inter U V hU hV := by
    rcases hU with rfl | hU'
    · exact Or.inl (empty_inter V)
    · rcases hV with rfl | hV'
      · exact Or.inl (inter_empty U)
      · exact Or.inr (compl_inter U V ▸ isProperClosed_union hU' hV')
  isOpen_sUnion 𝒰 h𝒰 := by
    by_cases he : ⋃₀ 𝒰 = ∅
    · exact Or.inl he
    · right; obtain ⟨z₀, U₀, hU₀𝒰, hz₀⟩ := nonempty_iff_ne_empty.mpr he
      have hU₀cl := (h𝒰 U₀ hU₀𝒰).resolve_left (nonempty_iff_ne_empty.mp ⟨z₀, hz₀⟩)
      have hinl_compl : IsClosed (KovarScopeSpace.inl ⁻¹' (⋃₀ 𝒰)ᶜ) := by
        rw [preimage_compl, isClosed_compl_iff, preimage_sUnion]
        exact isOpen_biUnion fun U hU ↦ (h𝒰 U hU).elim
          (fun h ↦ h ▸ isOpen_empty) (fun h ↦ isClosed_compl_iff.mp h.1)
      have hsub₀ : KovarScopeSpace.inr ⁻¹' (⋃₀ 𝒰)ᶜ ⊆ KovarScopeSpace.inr ⁻¹' U₀ᶜ :=
        preimage_mono (compl_subset_compl.mpr (subset_sUnion_of_mem hU₀𝒰))
      refine ⟨hinl_compl, kovarIdeal_mono_aux hsub₀ hU₀cl.2.1, fun B hB hinf hmem ↦ ?_⟩
      obtain ⟨U, hU𝒰, hxU⟩ := hmem
      have hUcl := (h𝒰 U hU𝒰).resolve_left (nonempty_iff_ne_empty.mp ⟨_, hxU⟩)
      have hsubU : KovarScopeSpace.inr ⁻¹' (⋃₀ 𝒰)ᶜ ⊆ KovarScopeSpace.inr ⁻¹' Uᶜ :=
        preimage_mono (compl_subset_compl.mpr (subset_sUnion_of_mem hU𝒰))
      exact hUcl.2.2 B hB (hinf.mono (inter_subset_inter_left B hsubU)) hxU
/-- Open-set characterization on `KovarScopeSpace`. -/
theorem KovarScopeSpace.isOpen_iff {U : Set KovarScopeSpace} :
    IsOpen U ↔ U = ∅ ∨ KovarScopeSpace.IsProperClosed Uᶜ := Iff.rfl
/-- Closed-set characterization on `KovarScopeSpace`: closed subsets are `Set.univ` together with
subsets satisfying `KovarScopeSpace.IsProperClosed`. -/
theorem KovarScopeSpace.isClosed_iff {F : Set KovarScopeSpace} :
    IsClosed F ↔ F = univ ∨ KovarScopeSpace.IsProperClosed F := by
  rw [← isOpen_compl_iff, KovarScopeSpace.isOpen_iff, compl_empty_iff, compl_compl]
/-- Proper closed subsets of `KovarScopeSpace` are precisely those subsets satisfying
`KovarScopeSpace.IsProperClosed`. -/
theorem KovarScopeSpace.isClosed_and_ne_univ_iff {F : Set KovarScopeSpace} :
    IsClosed F ∧ F ≠ univ ↔ KovarScopeSpace.IsProperClosed F := by
  rw [KovarScopeSpace.isClosed_iff]
  exact ⟨fun ⟨hcl, hne⟩ ↦ hcl.resolve_left hne, fun hprop ↦ ⟨Or.inr hprop, hprop.ne_univ⟩⟩
/-- `KovarScopeSpace` is a $T_1$ space. -/
instance instT1SpaceKovarScopeSpace : T1Space KovarScopeSpace where
  t1 z := KovarScopeSpace.isClosed_iff.mpr (Or.inr (isProperClosed_of_finite (finite_singleton z)))
/-- `KovarScopeSpace` is anti-Hausdorff: every pair of nonempty open subsets intersects. -/
instance instAntiHausdorffSpaceKovarScopeSpace : AntiHausdorffSpace KovarScopeSpace where
  inter_nonempty U V hU hV hUne hVne := by
    by_contra hnot
    have hunion := isProperClosed_union
      ((KovarScopeSpace.isOpen_iff.mp hU).resolve_left hUne.ne_empty)
      ((KovarScopeSpace.isOpen_iff.mp hV).resolve_left hVne.ne_empty)
    rw [← compl_inter, not_nonempty_iff_eq_empty.mp hnot, compl_empty] at hunion
    exact hunion.ne_univ rfl
/-- `KovarScopeSpace` is an irreducible topological space. -/
instance instIrreducibleSpaceKovarScopeSpace : IrreducibleSpace KovarScopeSpace :=
  AntiHausdorffSpace.irreducibleSpace
private lemma isProperClosed_image_inl_of_isClosed {C : Set KovarVanDouwenSpace}
    (hC : IsClosed C) : KovarScopeSpace.IsProperClosed (KovarScopeSpace.inl '' C) := by
  have hinr_eq : KovarScopeSpace.inr ⁻¹' (KovarScopeSpace.inl '' C) = ∅ := by ext; simp
  refine ⟨by rwa [preimage_image_eq C KovarScopeSpace.inl_injective],
    hinr_eq ▸ kovarIdeal_of_finite_aux finite_empty, fun B _ hinf ↦ ?_⟩
  rw [hinr_eq, empty_inter] at hinf; exact False.elim (hinf finite_empty)
/-- The image `range KovarScopeSpace.inl` of `KovarVanDouwenSpace` is closed in
`KovarScopeSpace`. -/
theorem KovarScopeSpace.isClosed_range_inl : IsClosed (range KovarScopeSpace.inl) := by
  rw [← image_univ]
  exact KovarScopeSpace.isClosed_iff.mpr
    (Or.inr (isProperClosed_image_inl_of_isClosed isClosed_univ))
/-- The left inclusion `KovarScopeSpace.inl : KovarVanDouwenSpace → KovarScopeSpace` is a closed
topological embedding. -/
theorem KovarScopeSpace.isClosedEmbedding_inl : IsClosedEmbedding KovarScopeSpace.inl := by
  refine ⟨⟨⟨TopologicalSpace.ext_iff.mpr fun U ↦ ?_⟩, KovarScopeSpace.inl_injective⟩,
    KovarScopeSpace.isClosed_range_inl⟩
  rw [isOpen_induced_iff]
  refine ⟨fun hU ↦ ⟨(KovarScopeSpace.inl '' Uᶜ)ᶜ, ?_, ?_⟩, fun ⟨V, hV, hpre⟩ ↦ ?_⟩
  · exact KovarScopeSpace.isOpen_iff.mpr
      (Or.inr (by rw [compl_compl]; exact isProperClosed_image_inl_of_isClosed hU.isClosed_compl))
  · rw [preimage_compl, preimage_image_eq Uᶜ KovarScopeSpace.inl_injective, compl_compl]
  · rw [← hpre]
    exact (KovarScopeSpace.isOpen_iff.mp hV).elim
      (fun h ↦ h ▸ isOpen_empty) (fun h ↦ isClosed_compl_iff.mp h.1)

/-! ### 3. Compactness, Fréchet–Urysohn Property, and $\mathrm{US}$ / $\mathrm{KC}$ Separation -/

/-- `KovarScopeSpace` is compact. -/
instance instCompactSpaceKovarScopeSpace : CompactSpace KovarScopeSpace :=
  ⟨isCompact_of_finite_subcover fun {ι} U hUopen hcov ↦ by
    by_contra! hnocov
    let F : ι → Set KovarScopeSpace := fun i ↦ (U i)ᶜ
    have hFcl : ∀ i : ι, IsClosed (F i) := fun i ↦ (hUopen i).isClosed_compl
    obtain ⟨t₀, ht₀⟩ := (isCompact_range KovarScopeSpace.isClosedEmbedding_inl.continuous
      ).elim_finite_subcover U hUopen fun z _ ↦ hcov (mem_univ z)
    let F₀ : Set KovarScopeSpace := ⋂ i ∈ t₀, F i
    have hF₀cl : IsClosed F₀ := isClosed_biInter fun i _ ↦ hFcl i
    have hF₀_inr : F₀ ⊆ range KovarScopeSpace.inr := by
      rw [← compl_range_inl_eq_range_inr]
      exact fun z hzF₀ hzinl ↦ let ⟨i, hit₀, hzi⟩ := mem_iUnion₂.mp (ht₀ hzinl)
        (mem_iInter₂.mp hzF₀ i hit₀) hzi
    have hex : ∀ k : ℕ, ∃ i : ι, KovarScopeSpace.equivNat.symm k ∉ F i := fun k ↦
      let ⟨i, hi⟩ := mem_iUnion.mp (hcov (mem_univ (KovarScopeSpace.equivNat.symm k)))
      ⟨i, fun hnot ↦ hnot hi⟩
    choose idx hidx using hex
    let G : ℕ → Set KovarScopeSpace := fun n ↦ F₀ ∩ ⋂ k ∈ Finset.range (n + 1), F (idx k)
    have hGcl : ∀ n : ℕ, IsClosed (G n) := fun n ↦
      hF₀cl.inter (isClosed_biInter fun k _ ↦ hFcl (idx k))
    have hGnot : ∀ {n k : ℕ}, k ≤ n → KovarScopeSpace.equivNat.symm k ∉ G n := fun hkn hmem ↦
      hidx _ ((mem_iInter₂.mp hmem.2) _ (Finset.mem_range.mpr (Nat.lt_succ_of_le hkn)))
    have hGne : ∀ n : ℕ, (G n).Nonempty := fun n ↦ by
      classical
      by_contra hnot
      refine hnocov (t₀ ∪ (Finset.range (n + 1)).image idx) fun z _ ↦ by_contra fun hznot ↦
        hnot ⟨z, mem_iInter₂.mpr fun i hit₀ hzi ↦
          hznot (mem_biUnion (Finset.mem_union_left _ hit₀) hzi),
          mem_iInter₂.mpr fun k hk hzk ↦ hznot
            (mem_biUnion (Finset.mem_union_right _ (Finset.mem_image_of_mem idx hk)) hzk)⟩
    have hGanti : Antitone G := fun m n hmn z hz ↦
      ⟨hz.1, mem_iInter₂.mpr fun k hk ↦ (mem_iInter₂.mp hz.2) k
        (Finset.mem_range.mpr
          (Nat.lt_of_lt_of_le (Finset.mem_range.mp hk) (Nat.add_le_add_right hmn 1)))⟩
    have hGprop : ∀ n : ℕ, KovarScopeSpace.IsProperClosed (G n) := fun n ↦
      KovarScopeSpace.isClosed_and_ne_univ_iff.mp
        ⟨hGcl n, fun heq ↦ hGnot (Nat.zero_le n) (heq ▸ mem_univ _)⟩
    have hex_y : ∀ n : ℕ, ∃ y : ℕ, KovarScopeSpace.inr y ∈ G n := fun n ↦
      let ⟨z, hz⟩ := hGne n; let ⟨y, hy⟩ := hF₀_inr hz.1; ⟨y, hy ▸ hz⟩
    choose y hy using hex_y
    have hygt : ∀ n : ℕ, n < 2 * y n + 1 := fun n ↦ by
      by_contra! hle; exact hGnot hle (by simpa using hy n)
    let R : Set ℕ := range y
    have hRinf : R.Infinite := infinite_of_not_bddAbove fun ⟨b, hb⟩ ↦ by
      have := hygt (2 * b + 1); have := hb ⟨2 * b + 1, rfl⟩; omega
    have hRsub₀ : R ⊆ KovarScopeSpace.inr ⁻¹' G 0 := by
      rintro _ ⟨n, rfl⟩; exact hGanti (Nat.zero_le n) (hy n)
    obtain ⟨ℱ, hℱfin, hℱsub, hrem⟩ := kovarIdeal_iff.mp (hGprop 0).2.1
    have hRcov_inf : (R ∩ ⋃₀ ℱ).Infinite := fun hfin ↦
      hRinf ((hrem.union hfin).subset fun r hrR ↦ by
        classical exact if hrU : r ∈ ⋃₀ ℱ then Or.inr ⟨hrR, hrU⟩ else Or.inl ⟨hRsub₀ hrR, hrU⟩)
    have hex_A : ∃ A ∈ ℱ, (R ∩ A).Infinite := by
      by_contra! hall_fin; have heq : R ∩ ⋃₀ ℱ = ⋃ A ∈ ℱ, R ∩ A := by ext; simp
      exact hRcov_inf (heq ▸ hℱfin.biUnion hall_fin)
    obtain ⟨A, hAℱ, hRA_inf⟩ := hex_A
    let m : ℕ := kovarLimitMap A
    let R_m : Set ℕ := y '' Ici m
    have hR_diff : (R \ R_m).Finite := by
      refine ((finite_Iio m).image y).subset ?_; rintro _ ⟨⟨n, rfl⟩, hnnot⟩
      exact ⟨n, Nat.lt_of_not_ge (fun hle ↦ hnnot ⟨n, hle, rfl⟩), rfl⟩
    have hRmA_inf : (R_m ∩ A).Infinite := fun hfin ↦
      hRA_inf ((hR_diff.union hfin).subset fun r ⟨hrR, hrA⟩ ↦ by
        classical exact if hrRm : r ∈ R_m then Or.inr ⟨hrRm, hrA⟩ else Or.inl ⟨hrR, hrRm⟩)
    have hRm_sub : R_m ⊆ KovarScopeSpace.inr ⁻¹' G m := by
      rintro _ ⟨n, hnm, rfl⟩; exact hGanti hnm (hy n)
    exact hGnot le_rfl
      ((hGprop m).2.2 A (hℱsub hAℱ) (hRmA_inf.mono (inter_subset_inter_left A hRm_sub)))⟩
private lemma tendsto_inr_of_injective_mem_kovarMadFamily {B : Set ℕ} (hB : B ∈ kovarMadFamily)
    {v : ℕ → ℕ} (hvinj : Injective v) (hvB : ∀ n : ℕ, v n ∈ B) :
    Tendsto (fun n ↦ KovarScopeSpace.inr (v n)) atTop
      (𝓝 (KovarScopeSpace.equivNat.symm (kovarLimitMap B))) := by
  refine tendsto_nhds.mpr fun U hUopen hzU ↦ ?_
  have hUcl :=
    (KovarScopeSpace.isOpen_iff.mp hUopen).resolve_left (nonempty_iff_ne_empty.mp ⟨_, hzU⟩)
  have hHB_fin : ((KovarScopeSpace.inr ⁻¹' Uᶜ) ∩ B).Finite := by
    by_contra hHB_inf; exact hUcl.2.2 B hB hHB_inf hzU
  rw [← Nat.cofinite_eq_atTop]
  exact (hHB_fin.preimage hvinj.injOn).subset fun n hnnot ↦ ⟨hnnot, hvB n⟩
private lemma exists_mem_kovarMadFamily_of_mem_closure_range_inr {s : Set KovarScopeSpace}
    {z : KovarScopeSpace} (hzs : z ∉ s) (hzcl : z ∈ closure (s ∩ range KovarScopeSpace.inr)) :
    ∃ B ∈ kovarMadFamily, kovarLimitMap B = KovarScopeSpace.equivNat z ∧
      ((KovarScopeSpace.inr ⁻¹' s) ∩ B).Infinite := by
  let C : Set ℕ := KovarScopeSpace.inr ⁻¹' s
  by_cases hCid : kovarIdeal kovarMadFamily C
  · have hmad := isNatMadFamily_iff.mp isNatMadFamily_kovarMadFamily
    obtain ⟨ℱ, hℱfin, hℱsub, hrem⟩ := kovarIdeal_iff.mp hCid
    let L_C : Set KovarScopeSpace :=
      (fun A ↦ KovarScopeSpace.equivNat.symm (kovarLimitMap A)) '' {A ∈ ℱ | (C ∩ A).Infinite}
    have hF₁_prop : KovarScopeSpace.IsProperClosed (KovarScopeSpace.inr '' C ∪ L_C) :=
      isProperClosed_image_inr_union_of_finite hCid ((hℱfin.sep _).image _) fun A hA hCA ↦ by
        have hAℱ : A ∈ ℱ := by
          by_contra hAnot
          have hcov : (A ∩ ⋃₀ ℱ).Finite := by
            have heq : A ∩ ⋃₀ ℱ = ⋃ B ∈ ℱ, A ∩ B := by ext; simp
            exact heq ▸ hℱfin.biUnion fun B hB ↦ hmad.2.1 hA (hℱsub hB) (fun h ↦ hAnot (h ▸ hB))
          exact hCA ((hrem.union hcov).subset fun n ⟨hnC, hnA⟩ ↦ by
            classical exact if hnU : n ∈ ⋃₀ ℱ then Or.inr ⟨hnA, hnU⟩ else Or.inl ⟨hnC, hnU⟩)
        exact ⟨A, ⟨hAℱ, hCA⟩, rfl⟩
    have hs_sub : s ∩ range KovarScopeSpace.inr ⊆ KovarScopeSpace.inr '' C ∪ L_C := by
      rintro _ ⟨hys, n, rfl⟩; exact Or.inl ⟨n, hys, rfl⟩
    rcases (closure_minimal hs_sub (KovarScopeSpace.isClosed_iff.mpr (Or.inr hF₁_prop))) hzcl with
      ⟨n, hns, rfl⟩ | ⟨B, ⟨hBℱ, hCB_inf⟩, hBz⟩
    · exact False.elim (hzs hns)
    · exact ⟨B, hℱsub hBℱ, by simpa using congrArg KovarScopeSpace.equivNat hBz, hCB_inf⟩
  · exact exists_mem_kovarMadFamily_kovarLimitMap_eq hCid (KovarScopeSpace.equivNat z)

/-- `KovarScopeSpace` is a Fréchet–Urysohn space. -/
instance instFrechetUrysohnSpaceKovarScopeSpace : FrechetUrysohnSpace KovarScopeSpace where
  closure_subset_seqClosure s z hzcl := by
    by_cases hzs : z ∈ s
    · exact subset_seqClosure hzs
    · have hsplit : s = (s ∩ range KovarScopeSpace.inl) ∪ (s ∩ range KovarScopeSpace.inr) := by
        rw [← inter_union_distrib_left, range_inl_union_range_inr, inter_univ]
      rw [hsplit, closure_union] at hzcl
      rcases hzcl with hz_inl | hz_inr
      · obtain ⟨x, rfl⟩ :=
          (closure_minimal inter_subset_right KovarScopeSpace.isClosed_range_inl) hz_inl
        have himg : KovarScopeSpace.inl '' (KovarScopeSpace.inl ⁻¹' s) =
            s ∩ range KovarScopeSpace.inl := by ext w; cases w <;> simp
        have hxcl : x ∈ closure (KovarScopeSpace.inl ⁻¹' s) := by
          rwa [KovarScopeSpace.isClosedEmbedding_inl.isInducing.closure_eq_preimage_closure_image,
            himg]
        obtain ⟨u, hus, hux⟩ := mem_closure_iff_seq_limit.mp hxcl
        exact ⟨fun n ↦ KovarScopeSpace.inl (u n), fun n ↦ hus n,
          KovarScopeSpace.isClosedEmbedding_inl.continuous.continuousAt.tendsto.comp hux⟩
      · obtain ⟨B, hBmad, hBz, hCB_inf⟩ :=
          exists_mem_kovarMadFamily_of_mem_closure_range_inr hzs hz_inr
        let e : ℕ ↪ ((KovarScopeSpace.inr ⁻¹' s) ∩ B : Set ℕ) := hCB_inf.natEmbedding
        refine ⟨fun n ↦ KovarScopeSpace.inr (e n).1, fun n ↦ (e n).2.1, ?_⟩
        have hlim := tendsto_inr_of_injective_mem_kovarMadFamily hBmad
          (Subtype.val_injective.comp e.injective) (fun n ↦ (e n).2.2)
        have hzeq : KovarScopeSpace.equivNat.symm (kovarLimitMap B) = z := by
          rw [hBz, Equiv.symm_apply_apply]
        rwa [hzeq] at hlim
private lemma eq_of_tendsto_of_frequently_range_inl {u : ℕ → KovarScopeSpace}
    {p q : KovarScopeSpace} (hp : Tendsto u atTop (𝓝 p)) (hq : Tendsto u atTop (𝓝 q))
    (hfreq : ∃ᶠ n in atTop, u n ∈ range KovarScopeSpace.inl) : p = q := by
  obtain ⟨φ, hφ, huφ⟩ := extraction_of_frequently_atTop hfreq
  have hp_sub : Tendsto (u ∘ φ) atTop (𝓝 p) := hp.comp hφ.tendsto_atTop
  have hq_sub : Tendsto (u ∘ φ) atTop (𝓝 q) := hq.comp hφ.tendsto_atTop
  have hev_inl : ∀ᶠ k in atTop, (u ∘ φ) k ∈ range KovarScopeSpace.inl := Eventually.of_forall huφ
  obtain ⟨p₀, rfl⟩ := KovarScopeSpace.isClosed_range_inl.mem_of_tendsto hp_sub hev_inl
  obtain ⟨q₀, rfl⟩ := KovarScopeSpace.isClosed_range_inl.mem_of_tendsto hq_sub hev_inl
  choose w hw using huφ; have hweq : KovarScopeSpace.inl ∘ w = u ∘ φ := funext hw
  rw [← hweq] at hp_sub hq_sub
  exact congrArg KovarScopeSpace.inl (USSpace.eq_of_tendsto
    (KovarScopeSpace.isClosedEmbedding_inl.isInducing.tendsto_nhds_iff.mpr hp_sub)
    (KovarScopeSpace.isClosedEmbedding_inl.isInducing.tendsto_nhds_iff.mpr hq_sub))
private lemma eq_of_tendsto_of_eventually_range_inr {u : ℕ → KovarScopeSpace}
    {p q : KovarScopeSpace} (hp : Tendsto u atTop (𝓝 p)) (hq : Tendsto u atTop (𝓝 q))
    (hev_inr : ∀ᶠ n in atTop, u n ∈ range KovarScopeSpace.inr) : p = q := by
  by_contra hpq
  have hev_p : ∀ᶠ n in atTop, u n ≠ p :=
    hq (isClosed_singleton.isOpen_compl.mem_nhds (Ne.symm hpq))
  have hev_q : ∀ᶠ n in atTop, u n ≠ q :=
    hp (isClosed_singleton.isOpen_compl.mem_nhds hpq)
  let R' : Set KovarScopeSpace := (range u ∩ range KovarScopeSpace.inr) \ {p, q}
  have hev_R' : ∀ᶠ n in atTop, u n ∈ R' :=
    ((hev_inr.and hev_p).and hev_q).mono fun n ⟨⟨hn_inr, hnp⟩, hnq⟩ ↦
      ⟨⟨⟨n, rfl⟩, hn_inr⟩, by simp [hnp, hnq]⟩
  have hR'_inf : R'.Infinite := fun hfin ↦
    (hfin.isClosed.mem_of_tendsto hp hev_R').2 (Or.inl rfl)
  let S : Set ℕ := KovarScopeSpace.inr ⁻¹' R'
  have hS_inf : S.Infinite := by
    refine fun hfin ↦ hR'_inf ((hfin.image KovarScopeSpace.inr).subset ?_)
    rintro _ ⟨⟨hu, n, rfl⟩, hnot⟩; exact ⟨n, ⟨⟨hu, n, rfl⟩, hnot⟩, rfl⟩
  have hmad := isNatMadFamily_iff.mp isNatMadFamily_kovarMadFamily
  obtain ⟨B, hBmad, hSB_inf⟩ := hmad.2.2 S hS_inf
  let I : Set ℕ := S ∩ B
  let zB : KovarScopeSpace := KovarScopeSpace.equivNat.symm (kovarLimitMap B)
  let F_H : Set KovarScopeSpace := KovarScopeSpace.inr '' I ∪ {zB}
  have hFH_prop : KovarScopeSpace.IsProperClosed F_H :=
    isProperClosed_image_inr_union_of_finite
      (kovarIdeal_mono_aux inter_subset_right (kovarIdeal_mem_aux hBmad))
      (finite_singleton zB) fun A hA hIA_inf ↦ by
        have hBA_inf := hIA_inf.mono (inter_subset_inter_left A inter_subset_right)
        have hAB_eq : A = B := by by_contra hne; exact hBA_inf (hmad.2.1 hBmad hA (Ne.symm hne))
        exact mem_singleton_iff.mpr (by simp [zB, hAB_eq])
  have hFH_cl : IsClosed F_H := KovarScopeSpace.isClosed_iff.mpr (Or.inr hFH_prop)
  have hrange_inf : (range u ∩ F_H).Infinite := by
    refine (hSB_inf.image KovarScopeSpace.inr_injective.injOn).mono ?_
    rintro _ ⟨m, hmI, rfl⟩; exact ⟨hmI.1.1.1, Or.inl ⟨m, hmI, rfl⟩⟩
  have hmem_zB : ∀ {w : KovarScopeSpace},
      w ∈ ({p, q} : Set KovarScopeSpace) → w ∈ F_H → w = zB := by
    rintro w hwpq (⟨m, hmI, rfl⟩ | hwz)
    · exact False.elim (hmI.1.2 hwpq)
    · exact mem_singleton_iff.mp hwz
  have hnot_both : p ∉ F_H ∨ q ∉ F_H := by
    by_contra! hboth
    exact hpq ((hmem_zB (Or.inl rfl) hboth.1).trans (hmem_zB (Or.inr rfl) hboth.2).symm)
  have hfin_of_notMem : ∀ {z : KovarScopeSpace},
      Tendsto u atTop (𝓝 z) → z ∉ F_H → (range u ∩ F_H).Finite := fun hz hznot ↦ by
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hz (hFH_cl.isOpen_compl.mem_nhds hznot))
    refine ((finite_Iio N).image u).subset ?_
    rintro _ ⟨⟨n, rfl⟩, hnFH⟩; exact ⟨n, Nat.lt_of_not_ge (fun hle ↦ hN n hle hnFH), rfl⟩
  exact hnot_both.elim
    (fun hpnot ↦ hrange_inf (hfin_of_notMem hp hpnot))
    (fun hqnot ↦ hrange_inf (hfin_of_notMem hq hqnot))

/-- `KovarScopeSpace` is a $\mathrm{US}$-space: sequential limits are unique. -/
instance instUSSpaceKovarScopeSpace : USSpace KovarScopeSpace where
  eq_of_tendsto u p q hp hq := by
    by_cases hfreq : ∃ᶠ n in atTop, u n ∈ range KovarScopeSpace.inl
    · exact eq_of_tendsto_of_frequently_range_inl hp hq hfreq
    · refine eq_of_tendsto_of_eventually_range_inr hp hq ?_
      rw [← compl_range_inl_eq_range_inr]; exact not_frequently.mp hfreq
/-- `KovarScopeSpace` is a $\mathrm{KC}$-space: every compact subset is closed. -/
instance instKCSpaceKovarScopeSpace : KCSpace KovarScopeSpace :=
  KCSpace.of_frechetUrysohnSpace_usSpace

/-! ### 4. $k$-Irreducible Subsets and the Scope Counterexample -/

/-- The embedded copy `range KovarScopeSpace.inl` of `KovarVanDouwenSpace` is $k$-irreducible in
`KovarScopeSpace`. -/
theorem KovarScopeSpace.isKIrreducible_range_inl :
    IsKIrreducible (range KovarScopeSpace.inl) := by
  rw [← image_univ, KovarScopeSpace.isClosedEmbedding_inl.isEmbedding.isKIrreducible_image_iff,
    ← mem_kIrreducibles_iff, kIrreducibles_kovarVanDouwenSpace]
  exact Or.inr rfl
/-- `range KovarScopeSpace.inl` is a proper subset of `Set.univ` in `KovarScopeSpace`. -/
theorem KovarScopeSpace.range_inl_ne_univ :
    range KovarScopeSpace.inl ≠ (univ : Set KovarScopeSpace) := fun heq ↦ by
  have hmem : KovarScopeSpace.inr 0 ∈ range KovarScopeSpace.inl := heq ▸ mem_univ _; simp at hmem
/-- `range KovarScopeSpace.inl` is not equal to any singleton `{z}` in `KovarScopeSpace`. -/
theorem KovarScopeSpace.range_inl_ne_singleton (z : KovarScopeSpace) :
    range KovarScopeSpace.inl ≠ {z} := fun heq ↦ by
  have h₀ : KovarScopeSpace.inl ⟨0⟩ ∈ ({z} : Set KovarScopeSpace) := heq ▸ ⟨⟨0⟩, rfl⟩
  have h₁ : KovarScopeSpace.inl ⟨1⟩ ∈ ({z} : Set KovarScopeSpace) := heq ▸ ⟨⟨1⟩, rfl⟩
  have heq₀₁ : (KovarScopeSpace.inl ⟨0⟩ : KovarScopeSpace) = KovarScopeSpace.inl ⟨1⟩ :=
    (mem_singleton_iff.mp h₀).trans (mem_singleton_iff.mp h₁).symm
  simp at heq₀₁

/-- On `KovarScopeSpace`, the family of $k$-irreducible subsets strictly exceeds singletons
together with `Set.univ` because `range KovarScopeSpace.inl` is an additional proper non-singleton
$k$-irreducible subset. -/
theorem kIrreducibles_kovarScopeSpace_ne :
    kIrreducibles KovarScopeSpace ≠
      (Set.singleton '' (univ : Set KovarScopeSpace)) ∪ {univ} := fun heq ↦ by
  have hmem : range KovarScopeSpace.inl ∈
      (Set.singleton '' (univ : Set KovarScopeSpace)) ∪ {univ} := by
    rw [← heq, mem_kIrreducibles_iff]; exact KovarScopeSpace.isKIrreducible_range_inl
  rcases hmem with ⟨z, -, hsing⟩ | huniv
  · exact KovarScopeSpace.range_inl_ne_singleton z hsing.symm
  · exact KovarScopeSpace.range_inl_ne_univ (mem_singleton_iff.mp huniv)
/-- `KovarScopeSpace` is not co-sober. -/
theorem not_coSoberSpace_kovarScopeSpace : ¬ CoSoberSpace KovarScopeSpace := fun hcosob ↦
  let ⟨z, hz⟩ := coSoberSpace_iff_forall_isKIrreducible_eq_singleton.mp hcosob
    KovarScopeSpace.isKIrreducible_range_inl
  KovarScopeSpace.range_inl_ne_singleton z hz
/-- **Scope counterexample**: there exists a countably infinite, compact, Fréchet–Urysohn,
anti-Hausdorff $\mathrm{US}$- and $\mathrm{KC}$-space whose $k$-irreducible subsets are not
exhausted by its singletons together with `Set.univ`. -/
theorem exists_kovarScope_counterexample :
    ∃ (M : Type) (_ : TopologicalSpace M),
      Countable M ∧ Infinite M ∧ CompactSpace M ∧ FrechetUrysohnSpace M ∧
      AntiHausdorffSpace M ∧ USSpace M ∧ KCSpace M ∧
      kIrreducibles M ≠ (Set.singleton '' (univ : Set M)) ∪ {univ} :=
  ⟨KovarScopeSpace, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, kIrreducibles_kovarScopeSpace_ne⟩
/-- **Sharpness of the $\omega$-MAD proper-closed hypothesis**: compactness, countability,
infinitude, the Fréchet–Urysohn and $\mathrm{US}$ properties, and anti-Hausdorffness do not by
themselves imply $\mathrm{K\text{-}Irr}(M) = \{\{x\} : x \in M\} \cup \{M\}$. -/
theorem not_forall_kIrreducibles_eq_of_compact_frechet_us_antiHausdorff :
    ¬ ∀ (M : Type) [TopologicalSpace M],
      Countable M → Infinite M → CompactSpace M → FrechetUrysohnSpace M →
      USSpace M → AntiHausdorffSpace M →
      kIrreducibles M = (Set.singleton '' (univ : Set M)) ∪ {univ} := fun hall ↦
  kIrreducibles_kovarScopeSpace_ne
    (hall KovarScopeSpace inferInstance inferInstance inferInstance
      inferInstance inferInstance inferInstance)

end TopologicalSpace

end Papers.«arxiv_2610_14434»
