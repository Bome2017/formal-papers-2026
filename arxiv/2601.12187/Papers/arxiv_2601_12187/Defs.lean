module

/- Source paper attribution (adapted work):
   Adapted from: Rafał Filipów, Adam Kwela, and Paolo Leonetti,
   "Sets of Ramsey-limit points and IP-limit points", arXiv:2601.12187 (v1),
   https://arxiv.org/abs/2601.12187 (DOI: https://doi.org/10.1090/proc/17799).
   Copyright (c) 2026 Rafał Filipów, Adam Kwela, and Paolo Leonetti. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties
   (Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source
   preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Combinatorics.Ramsey.FiniteSums
public import PaperLib.SetTheory.Combinatorics.CantorIdeal.Basic
public import Papers.arxiv_2601_12187.InfiniteSubset

/-!
# Partition Regular Functions, Set Ideals, and Combinatorial Set Families

This module defines the core combinatorial structures for partition regular functions and set
ideals under standard Lean axioms:

1. **Ideals containing finite sets** (`Papers.arxiv_2601_12187.SetIdeal`): free ideals on `Ψ`
   (wrapping `Set.IsFreeIdeal`) together with their coideals `SetIdeal.coideal` in `[Ψ]^ω`.
2. **Partition regular functions** (`Papers.arxiv_2601_12187.PartitionRegularFun`): maps
   `ρ : ℱ → [Ψ]^ω` on a nonempty finite-difference-closed family `ℱ ⊆ [Ω]^ω` satisfying
   monotonicity, the Ramsey property, and the separating property, together with the generated
   ideal `PartitionRegularFun.generatedIdeal` (`ℐ_ρ`) and the canonical partition regular
   function `SetIdeal.toPartitionRegularFun` (`ρ_ℐ`).
3. **Two-element subsets and finite sums**: the countably infinite type `NatPair` (`[ℕ]^2`), the
   pair-subset operator `pairSubsets` / `pairSubsetsInf`, the finite-sums operator
   `finiteSumsSetInf` built on `Set.finiteSums`, and `IsIPSet`.
-/

public section

namespace Papers.arxiv_2601_12187

namespace Set
export PaperLib.SetTheory.CantorIdeal (IsFreeIdeal)
end Set

/-! ### Ideals of subsets containing all finite sets -/

/-- A free ideal on `Ψ`: a proper family of subsets of `Ψ` containing all finite sets and closed
under subsets and finite unions. -/
@[ext]
structure SetIdeal (Ψ : Type*) where
  /-- Underlying family of small subsets of `Ψ`. -/
  sets : Set (Set Ψ)
  /-- Proof that `sets` is a free ideal on `Ψ`. -/
  isFreeIdeal' : Set.IsFreeIdeal sets

namespace SetIdeal

variable {Ψ : Type*}

/-- `SetLike` instance identifying `ℐ : SetIdeal Ψ` with its family of subsets of `Ψ`. -/
instance instSetLike : SetLike (SetIdeal Ψ) (Set Ψ) where
  coe := SetIdeal.sets
  coe_injective ℐ 𝒥 h := by cases ℐ; cases 𝒥; congr

/-- Underlying `Set.IsFreeIdeal` witness for `ℐ : SetIdeal Ψ`. -/
lemma isFreeIdeal (ℐ : SetIdeal Ψ) : Set.IsFreeIdeal (ℐ : Set (Set Ψ)) := ℐ.isFreeIdeal'

/-- Properness: the full set `Set.univ` does not belong to `ℐ`. -/
lemma univ_notMem (ℐ : SetIdeal Ψ) : Set.univ ∉ ℐ := ℐ.isFreeIdeal.univ_notMem

/-- Every finite subset of `Ψ` belongs to `ℐ`. -/
lemma finite_mem (ℐ : SetIdeal Ψ) ⦃S : Set Ψ⦄ (hS : S.Finite) : S ∈ ℐ :=
  ℐ.isFreeIdeal.finite_mem hS

/-- Downward closure of `ℐ` under subset inclusion. -/
lemma subset_mem (ℐ : SetIdeal Ψ) ⦃A B : Set Ψ⦄ (hAB : A ⊆ B) (hB : B ∈ ℐ) : A ∈ ℐ :=
  ℐ.isFreeIdeal.subset_mem hAB hB

/-- Closure of `ℐ` under binary unions. -/
lemma union_mem (ℐ : SetIdeal Ψ) ⦃A B : Set Ψ⦄ (hA : A ∈ ℐ) (hB : B ∈ ℐ) : A ∪ B ∈ ℐ :=
  ℐ.isFreeIdeal.union_mem hA hB

@[simp, grind =]
lemma mem_sets {ℐ : SetIdeal Ψ} {S : Set Ψ} : S ∈ ℐ.sets ↔ S ∈ ℐ := Iff.rfl

@[simp, grind .]
lemma empty_mem (ℐ : SetIdeal Ψ) : (∅ : Set Ψ) ∈ ℐ := ℐ.isFreeIdeal.empty_mem

@[simp, grind .]
lemma singleton_mem (ℐ : SetIdeal Ψ) (a : Ψ) : ({a} : Set Ψ) ∈ ℐ :=
  ℐ.isFreeIdeal.singleton_mem a

@[simp, grind .]
lemma finset_mem (ℐ : SetIdeal Ψ) (K : Finset Ψ) : (K : Set Ψ) ∈ ℐ :=
  ℐ.finite_mem K.finite_toSet

/-- `SetIdeal Ψ` is closed under finite indexed unions. -/
lemma biUnion_finset_mem {ι : Type*} (ℐ : SetIdeal Ψ) (s : Finset ι) {f : ι → Set Ψ}
    (hf : ∀ i ∈ s, f i ∈ ℐ) : (⋃ i ∈ s, f i) ∈ ℐ :=
  ℐ.isFreeIdeal.biUnion_finset_mem hf

/-- Any type admitting a `SetIdeal` is infinite. -/
lemma infinite (ℐ : SetIdeal Ψ) : Infinite Ψ := ℐ.isFreeIdeal'.infinite

/-- Any set outside `ℐ : SetIdeal Ψ` is infinite. -/
lemma infinite_of_notMem {ℐ : SetIdeal Ψ} {S : Set Ψ} (hS : S ∉ ℐ) : S.Infinite :=
  ℐ.isFreeIdeal.infinite_of_notMem hS

/-- Removing a set in `ℐ` from an `ℐ`-positive set preserves `ℐ`-positivity. -/
lemma sdiff_notMem_of_notMem {ℐ : SetIdeal Ψ} {S T : Set Ψ} (hS : S ∉ ℐ) (hT : T ∈ ℐ) :
    S \ T ∉ ℐ :=
  fun hdiff ↦ hS (ℐ.subset_mem (Set.subset_sdiff_union S T) (ℐ.union_mem hdiff hT))

/-- Removing a `Finset Ψ` from an `ℐ`-positive set preserves `ℐ`-positivity. -/
lemma sdiff_finset_notMem_of_notMem {ℐ : SetIdeal Ψ} {S : Set Ψ} (hS : S ∉ ℐ) (K : Finset Ψ) :
    S \ (K : Set Ψ) ∉ ℐ :=
  ℐ.sdiff_notMem_of_notMem hS (ℐ.finset_mem K)

/-- If `A ∪ B ∉ ℐ`, then at least one of `A` or `B` lies outside `ℐ`. -/
lemma or_notMem_of_union_notMem {ℐ : SetIdeal Ψ} {A B : Set Ψ} (h : A ∪ B ∉ ℐ) :
    A ∉ ℐ ∨ B ∉ ℐ := by
  by_contra! hab
  exact h (ℐ.union_mem hab.1 hab.2)

/-- The coideal `ℐ⁺ ⊆ [Ψ]^ω` of infinite subsets of `Ψ` not belonging to `ℐ`. -/
def coideal (ℐ : SetIdeal Ψ) : Set (InfiniteSubset Ψ) :=
  {F : InfiniteSubset Ψ | (F : Set Ψ) ∉ ℐ}

lemma coideal_def (ℐ : SetIdeal Ψ) :
    ℐ.coideal = {F : InfiniteSubset Ψ | (F : Set Ψ) ∉ ℐ} := by rfl

@[simp, grind =]
lemma mem_coideal_iff {ℐ : SetIdeal Ψ} {F : InfiniteSubset Ψ} :
    F ∈ ℐ.coideal ↔ (F : Set Ψ) ∉ ℐ := Iff.rfl

end SetIdeal

/-! ### Partition regular functions and generated ideals -/

/-- A partition regular function `ρ : ℱ → [Ψ]^ω` defined on a nonempty family `ℱ ⊆ [Ω]^ω` closed
under finite set differences, satisfying monotonicity `(M)`, the Ramsey property `(R)`, and the
separating property `(S)`. -/
@[ext]
structure PartitionRegularFun (Ω Ψ : Type*) where
  /-- Domain family `ℱ ⊆ [Ω]^ω` of infinite subsets of `Ω`. -/
  domain : Set (InfiniteSubset Ω)
  /-- Nonemptiness of the domain family `ℱ`. -/
  domain_nonempty : domain.Nonempty
  /-- Closure of `ℱ` under removing finite subsets `K : Finset Ω`. -/
  sdiff_mem : ∀ ⦃A : InfiniteSubset Ω⦄, A ∈ domain → ∀ K : Finset Ω, A.sdiffFinset K ∈ domain
  /-- Underlying function `ρ : ℱ → [Ψ]^ω`. -/
  toFun : domain → InfiniteSubset Ψ
  /-- Property `(M)`: monotonicity `E ⊆ F → ρ(E) ⊆ ρ(F)` for `E, F ∈ ℱ`. -/
  monotone' : ∀ ⦃E F : domain⦄, (E.1 : Set Ω) ⊆ F.1 → (toFun E : Set Ψ) ⊆ toFun F
  /-- Property `(R)`: if `ρ(F) = A ∪ B`, some `E ∈ ℱ` satisfies `ρ(E) ⊆ A` or `ρ(E) ⊆ B`. -/
  ramsey' : ∀ (F : domain) (A B : Set Ψ),
    (toFun F : Set Ψ) = A ∪ B → ∃ E : domain, (toFun E : Set Ψ) ⊆ A ∨ (toFun E : Set Ψ) ⊆ B
  /-- Property `(S)`: every `F ∈ ℱ` contains some `E ∈ ℱ` such that each element of `ρ(E)` can be
  excluded from `ρ(E \ K)` for a suitable finite set `K : Finset Ω`. -/
  separating' : ∀ F : domain, ∃ E : domain, (E.1 : Set Ω) ⊆ F.1 ∧
    ∀ a ∈ toFun E, ∃ K : Finset Ω, a ∉ toFun ⟨E.1.sdiffFinset K, sdiff_mem E.2 K⟩

namespace PartitionRegularFun

variable {Ω Ψ : Type*}

/-- Finite-difference operation `F \ K` inside the domain subtype `ρ.domain`. -/
@[expose]
def sdiffSub (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) (K : Finset Ω) : ρ.domain :=
  ⟨F.1.sdiffFinset K, ρ.sdiff_mem F.2 K⟩

lemma sdiffSub_def (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) (K : Finset Ω) :
    ρ.sdiffSub F K = ⟨F.1.sdiffFinset K, ρ.sdiff_mem F.2 K⟩ := rfl

@[simp, grind =]
lemma coe_sdiffSub (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) (K : Finset Ω) :
    (ρ.sdiffSub F K).1 = F.1.sdiffFinset K := rfl

@[simp]
lemma sdiffSub_empty (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) :
    ρ.sdiffSub F ∅ = F := by ext1; simp

@[simp]
lemma sdiffSub_sdiffSub [DecidableEq Ω] (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain)
    (K₁ K₂ : Finset Ω) :
    ρ.sdiffSub (ρ.sdiffSub F K₁) K₂ = ρ.sdiffSub F (K₁ ∪ K₂) := by ext1; simp

/-- Monotonicity `(M)` of a partition regular function `ρ`: `E ⊆ F → ρ(E) ⊆ ρ(F)`. -/
lemma mono (ρ : PartitionRegularFun Ω Ψ) {E F : ρ.domain} (hEF : (E.1 : Set Ω) ⊆ F.1) :
    (ρ.toFun E : Set Ψ) ⊆ ρ.toFun F := ρ.monotone' hEF

/-- `ρ(F \ K)` is always contained in `ρ(F)`. -/
lemma toFun_sdiffSub_subset (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) (K : Finset Ω) :
    (ρ.toFun (ρ.sdiffSub F K) : Set Ψ) ⊆ ρ.toFun F :=
  ρ.mono (F.1.sdiffFinset_subset K)

/-- `K ↦ ρ(F \ K)` is antitone with respect to finite-set inclusion `K₁ ⊆ K₂`. -/
lemma toFun_sdiffSub_anti (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) {K₁ K₂ : Finset Ω}
    (hK : K₁ ⊆ K₂) : (ρ.toFun (ρ.sdiffSub F K₂) : Set Ψ) ⊆ ρ.toFun (ρ.sdiffSub F K₁) :=
  ρ.mono (F.1.sdiffFinset_anti_right hK)

/-- Ramsey partition property `(R)` of a partition regular function `ρ`. -/
lemma ramsey (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) {A B : Set Ψ}
    (hAB : (ρ.toFun F : Set Ψ) = A ∪ B) :
    ∃ E : ρ.domain, (ρ.toFun E : Set Ψ) ⊆ A ∨ (ρ.toFun E : Set Ψ) ⊆ B :=
  ρ.ramsey' F A B hAB

/-- Separating property `(S)` of a partition regular function `ρ`, phrased with `sdiffSub`. -/
lemma separating (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) :
    ∃ E : ρ.domain, (E.1 : Set Ω) ⊆ F.1 ∧
      ∀ a ∈ ρ.toFun E, ∃ K : Finset Ω, a ∉ ρ.toFun (ρ.sdiffSub E K) :=
  ρ.separating' F

/-- Ideal `ℐ_ρ = {S ⊆ Ψ | ∀ F ∈ ℱ, ρ(F) ⊈ S}` generated by a partition regular function `ρ`. -/
def generatedIdeal (ρ : PartitionRegularFun Ω Ψ) : SetIdeal Ψ where
  sets := {S : Set Ψ | ∀ F : ρ.domain, ¬ ((ρ.toFun F : Set Ψ) ⊆ S)}
  isFreeIdeal' :=
    ⟨fun A B hA hB F hFAB ↦ by
        have hsplit : (ρ.toFun F : Set Ψ) =
            ((ρ.toFun F : Set Ψ) ∩ A) ∪ ((ρ.toFun F : Set Ψ) ∩ B) := by
          rw [← Set.inter_union_distrib_left, Set.inter_eq_left.mpr hFAB]
        obtain ⟨E, hEA | hEB⟩ := ρ.ramsey F hsplit
        · exact hA E (hEA.trans Set.inter_subset_right)
        · exact hB E (hEB.trans Set.inter_subset_right),
      fun _ _ hAB hB F hFA ↦ hB F (hFA.trans hAB),
      fun _ hS F hsub ↦ (ρ.toFun F).infinite (hS.subset hsub),
      fun h ↦ let ⟨F₀, hF₀⟩ := ρ.domain_nonempty; h ⟨F₀, hF₀⟩ (Set.subset_univ _)⟩

@[simp, grind =]
lemma mem_generatedIdeal_iff {ρ : PartitionRegularFun Ω Ψ} {S : Set Ψ} :
    S ∈ ρ.generatedIdeal ↔ ∀ F : ρ.domain, ¬ ((ρ.toFun F : Set Ψ) ⊆ S) := Iff.rfl

/-- A set `S ⊆ Ψ` is `ℐ_ρ`-positive if and only if it contains `ρ(F)` for some `F ∈ ℱ`. -/
lemma notMem_generatedIdeal_iff {ρ : PartitionRegularFun Ω Ψ} {S : Set Ψ} :
    S ∉ ρ.generatedIdeal ↔ ∃ F : ρ.domain, (ρ.toFun F : Set Ψ) ⊆ S := by
  simp only [mem_generatedIdeal_iff]; push Not; rfl

/-- Every image `ρ(F)` lies outside the generated ideal `ℐ_ρ`. -/
lemma toFun_notMem_generatedIdeal (ρ : PartitionRegularFun Ω Ψ) (F : ρ.domain) :
    (ρ.toFun F : Set Ψ) ∉ ρ.generatedIdeal :=
  notMem_generatedIdeal_iff.mpr ⟨F, Set.Subset.rfl⟩

/-- An infinite subset `G : InfiniteSubset Ψ` belongs to `(ℐ_ρ)⁺` iff `ρ(F) ⊆ G` for some `F`. -/
lemma mem_coideal_generatedIdeal_iff {ρ : PartitionRegularFun Ω Ψ} {G : InfiniteSubset Ψ} :
    G ∈ ρ.generatedIdeal.coideal ↔ ∃ F : ρ.domain, (ρ.toFun F : Set Ψ) ⊆ G := by
  rw [SetIdeal.mem_coideal_iff, notMem_generatedIdeal_iff]

/-- The codomain `Ψ` of any partition regular function is infinite. -/
lemma infinite_codomain (ρ : PartitionRegularFun Ω Ψ) : Infinite Ψ := ρ.generatedIdeal.infinite

/-- The domain `Ω` of any partition regular function is infinite. -/
lemma infinite_domain (ρ : PartitionRegularFun Ω Ψ) : Infinite Ω :=
  let ⟨F, _⟩ := ρ.domain_nonempty
  Set.infinite_univ_iff.mp (F.infinite.mono (Set.subset_univ _))

end PartitionRegularFun

namespace SetIdeal

variable {Ψ : Type*}

/-- Canonical partition regular function `ρ_ℐ : ℐ⁺ → [Ψ]^ω` sending `F ∈ ℐ⁺` to `F`. -/
def toPartitionRegularFun (ℐ : SetIdeal Ψ) : PartitionRegularFun Ψ Ψ :=
  let _ : Infinite Ψ := ℐ.infinite
  { domain := ℐ.coideal
    domain_nonempty := ⟨InfiniteSubset.univ, ℐ.univ_notMem⟩
    sdiff_mem := fun _ hA K ↦ ℐ.sdiff_finset_notMem_of_notMem hA K
    toFun := fun F ↦ F.1
    monotone' := fun _ _ h ↦ h
    ramsey' := fun F A B hAB ↦ by
      have hunion : A ∪ B ∉ ℐ := hAB ▸ F.2
      rcases ℐ.or_notMem_of_union_notMem hunion with hA | hB
      · exact ⟨⟨⟨A, ℐ.infinite_of_notMem hA⟩, hA⟩, Or.inl Set.Subset.rfl⟩
      · exact ⟨⟨⟨B, ℐ.infinite_of_notMem hB⟩, hB⟩, Or.inr Set.Subset.rfl⟩
    separating' := fun F ↦ ⟨F, Set.Subset.rfl, fun a _ ↦ ⟨{a}, by simp⟩⟩ }

lemma domain_toPartitionRegularFun (ℐ : SetIdeal Ψ) :
    ℐ.toPartitionRegularFun.domain = ℐ.coideal := by rfl

@[simp, grind =]
lemma mem_domain_toPartitionRegularFun_iff {ℐ : SetIdeal Ψ} {F : InfiniteSubset Ψ} :
    F ∈ ℐ.toPartitionRegularFun.domain ↔ (F : Set Ψ) ∉ ℐ := Iff.rfl

@[simp, grind =]
lemma toFun_toPartitionRegularFun (ℐ : SetIdeal Ψ) (F : ℐ.toPartitionRegularFun.domain) :
    ℐ.toPartitionRegularFun.toFun F = F.1 := by rfl

/-- The underlying map `ρ_ℐ : ℐ⁺ → [Ψ]^ω` is continuous. -/
@[continuity, fun_prop]
lemma continuous_toFun_toPartitionRegularFun (ℐ : SetIdeal Ψ) :
    Continuous ℐ.toPartitionRegularFun.toFun := continuous_subtype_val

/-- The underlying map `ρ_ℐ : ℐ⁺ → [Ψ]^ω` is Borel measurable. -/
@[fun_prop]
lemma measurable_toFun_toPartitionRegularFun (ℐ : SetIdeal Ψ) :
    Measurable ℐ.toPartitionRegularFun.toFun := measurable_subtype_coe

/-- The ideal generated by `ρ_ℐ` coincides with the original ideal `ℐ`. -/
@[simp, grind =]
lemma generatedIdeal_toPartitionRegularFun (ℐ : SetIdeal Ψ) :
    ℐ.toPartitionRegularFun.generatedIdeal = ℐ := by
  apply SetLike.ext; intro S
  rw [← not_iff_not, PartitionRegularFun.notMem_generatedIdeal_iff]
  exact ⟨fun ⟨F, hFS⟩ hS ↦ F.2 (ℐ.subset_mem hFS hS),
    fun hS ↦ ⟨⟨⟨S, ℐ.infinite_of_notMem hS⟩, hS⟩, Set.Subset.rfl⟩⟩

end SetIdeal

/-! ### Two-element subsets, finite-sum sets, and IP-sets -/

/-- The countably infinite type `[ℕ]^2` of `2`-element subsets of `ℕ`. -/
abbrev NatPair : Type := {s : Finset ℕ // s.card = 2}

/-- `[ℕ]^2` is infinite, witnessed by `n ↦ {0, n + 1}`. -/
scoped instance instInfiniteNatPair : Infinite NatPair :=
  Infinite.of_injective
    (fun n : ℕ ↦ (⟨{0, n + 1}, Finset.card_pair (Nat.succ_ne_zero n).symm⟩ : NatPair))
    fun m n h ↦ by
      have hset : ({0, m + 1} : Finset ℕ) = {0, n + 1} := Subtype.mk.inj h
      have hm : m + 1 ∈ ({0, n + 1} : Finset ℕ) := hset ▸ Finset.mem_insert_of_mem
        (Finset.mem_singleton_self (m + 1))
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      omega

namespace NatPair

/-- Canonical constructor `{i, j} : NatPair` from an ordered pair `i < j` of natural numbers. -/
@[expose]
def ofLt {i j : ℕ} (hij : i < j) : NatPair := ⟨{i, j}, Finset.card_pair hij.ne⟩

lemma ofLt_def {i j : ℕ} (hij : i < j) : ofLt hij = ⟨{i, j}, Finset.card_pair hij.ne⟩ := rfl

@[simp, grind =]
lemma val_ofLt {i j : ℕ} (hij : i < j) : (ofLt hij).1 = {i, j} := rfl

@[simp, grind =]
lemma ofLt_inj {i j k l : ℕ} (hij : i < j) (hkl : k < l) :
    ofLt hij = ofLt hkl ↔ i = k ∧ j = l := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ by subst hi hj; rfl⟩
  have hset : ({i, j} : Finset ℕ) = {k, l} := Subtype.mk.inj h
  have hi_mem : i ∈ ({k, l} : Finset ℕ) := hset ▸ Finset.mem_insert_self i {j}
  have hj_mem : j ∈ ({k, l} : Finset ℕ) :=
    hset ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  have hk_mem : k ∈ ({i, j} : Finset ℕ) := hset.symm ▸ Finset.mem_insert_self k {l}
  have hl_mem : l ∈ ({i, j} : Finset ℕ) :=
    hset.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self l)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi_mem hj_mem hk_mem hl_mem
  omega

/-- Every `p : NatPair` is uniquely of the form `NatPair.ofLt hij` for some `i < j`. -/
lemma exists_lt_eq (p : NatPair) : ∃ i j : ℕ, ∃ hij : i < j, p = ofLt hij := by
  obtain ⟨a, b, hab, hp⟩ := Finset.card_eq_two.mp p.2
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact ⟨a, b, hlt, Subtype.ext hp⟩
  · exact ⟨b, a, hgt, Subtype.ext (hp.trans (Finset.pair_comm a b))⟩

end NatPair

/-- Family `[D]^2 ⊆ [ℕ]^2` of `2`-element subsets contained in `D : Set ℕ`. -/
@[expose]
def pairSubsets (D : Set ℕ) : Set NatPair := {p : NatPair | (p.1 : Set ℕ) ⊆ D}

lemma pairSubsets_def (D : Set ℕ) : pairSubsets D = {p : NatPair | (p.1 : Set ℕ) ⊆ D} := rfl

@[simp, grind =]
lemma mem_pairSubsets_iff {D : Set ℕ} {p : NatPair} :
    p ∈ pairSubsets D ↔ (p.1 : Set ℕ) ⊆ D := Iff.rfl

@[grind =]
lemma mem_pairSubsets_ofLt_iff {D : Set ℕ} {i j : ℕ} (hij : i < j) :
    NatPair.ofLt hij ∈ pairSubsets D ↔ i ∈ D ∧ j ∈ D := by simp [Set.insert_subset_iff]

/-- `pairSubsets` is monotone with respect to subset inclusion `D₁ ⊆ D₂`. -/
lemma pairSubsets_mono {D₁ D₂ : Set ℕ} (h : D₁ ⊆ D₂) :
    pairSubsets D₁ ⊆ pairSubsets D₂ := fun _ hp ↦ hp.trans h

/-- If `D ⊆ ℕ` is infinite, then `[D]^2` is infinite. -/
lemma pairSubsets_infinite {D : Set ℕ} (hD : D.Infinite) : (pairSubsets D).Infinite := by
  obtain ⟨i₀, hi₀⟩ := hD.nonempty
  have htail : (D \ (Finset.range (i₀ + 1) : Set ℕ)).Infinite :=
    hD.sdiff (Finset.finite_toSet _)
  have : Infinite ↥(D \ (Finset.range (i₀ + 1) : Set ℕ)) := htail.to_subtype
  refine Set.infinite_of_injective_forall_mem
    (f := fun j : ↥(D \ (Finset.range (i₀ + 1) : Set ℕ)) ↦
      NatPair.ofLt (by
        have hj := j.2.2
        simp only [Finset.coe_range, Set.mem_Iio] at hj
        omega : i₀ < j.1))
    (fun j₁ j₂ h ↦ Subtype.ext ((NatPair.ofLt_inj _ _).mp h).2)
    fun j ↦ (mem_pairSubsets_ofLt_iff _).mpr ⟨hi₀, j.2.1⟩

/-- Bundled map `[ℕ]^ω → [[ℕ]^2]^ω` sending an infinite set `D` to `[D]^2`. -/
@[expose]
def pairSubsetsInf (D : InfiniteSubset ℕ) : InfiniteSubset NatPair :=
  ⟨pairSubsets D, pairSubsets_infinite D.infinite⟩

lemma pairSubsetsInf_def (D : InfiniteSubset ℕ) :
    pairSubsetsInf D = ⟨pairSubsets D, pairSubsets_infinite D.infinite⟩ := rfl

@[simp, grind =]
lemma coe_pairSubsetsInf (D : InfiniteSubset ℕ) :
    (pairSubsetsInf D : Set NatPair) = pairSubsets D := rfl

@[simp, grind =]
lemma mem_pairSubsetsInf_iff {D : InfiniteSubset ℕ} {p : NatPair} :
    p ∈ pairSubsetsInf D ↔ (p.1 : Set ℕ) ⊆ D := Iff.rfl

/-- If `D ⊆ ℕ` is infinite, then its finite-sums set `D.finiteSums` is infinite. -/
lemma finiteSums_infinite {D : Set ℕ} (hD : D.Infinite) : D.finiteSums.Infinite :=
  hD.mono (Set.subset_finiteSums D)

/-- Bundled map `[ℕ]^ω → [ℕ]^ω` sending an infinite set `D` to `FS(D) = (D : Set ℕ).finiteSums`. -/
@[expose]
def finiteSumsSetInf (D : InfiniteSubset ℕ) : InfiniteSubset ℕ :=
  ⟨(D : Set ℕ).finiteSums, finiteSums_infinite D.infinite⟩

lemma finiteSumsSetInf_def (D : InfiniteSubset ℕ) :
    finiteSumsSetInf D = ⟨(D : Set ℕ).finiteSums, finiteSums_infinite D.infinite⟩ := rfl

@[simp, grind =]
lemma coe_finiteSumsSetInf (D : InfiniteSubset ℕ) :
    (finiteSumsSetInf D : Set ℕ) = (D : Set ℕ).finiteSums := rfl

@[simp, grind =]
lemma mem_finiteSumsSetInf_iff {D : InfiniteSubset ℕ} {m : ℕ} :
    m ∈ finiteSumsSetInf D ↔
      ∃ F : Finset ℕ, (F : Set ℕ) ⊆ D ∧ F.Nonempty ∧ ∑ y ∈ F, y = m := by
  rw [← SetLike.mem_coe, coe_finiteSumsSetInf]
  exact Set.mem_finiteSums_iff

/-- A subset `S ⊆ ℕ` is an `IP`-set if it contains `D.finiteSums` for some infinite `D ⊆ ℕ`. -/
def IsIPSet (S : Set ℕ) : Prop := ∃ D : Set ℕ, D.Infinite ∧ D.finiteSums ⊆ S

lemma isIPSet_def (S : Set ℕ) : IsIPSet S = (∃ D : Set ℕ, D.Infinite ∧ D.finiteSums ⊆ S) := by rfl

@[simp, grind =]
lemma isIPSet_iff {S : Set ℕ} :
    IsIPSet S ↔ ∃ D : Set ℕ, D.Infinite ∧ D.finiteSums ⊆ S := Iff.rfl

end Papers.arxiv_2601_12187
