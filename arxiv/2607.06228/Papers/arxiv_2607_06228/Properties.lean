module

/- Source paper attribution (adapted work):
   Creators: Bill Jackson, Shin-ichi Tanigawa
   Title: Symmetric Powers of Matroids
   Source: arXiv:2607.06228 (https://arxiv.org/abs/2607.06228), arXiv math.CO (2026)
   Copyright: Copyright © 2026 Bill Jackson, Shin-ichi Tanigawa
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
   Disclaimer: Distributed without warranties of any kind (CC BY 4.0 Section 5).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source.
   Non-endorsement: Neither the authors nor licensors endorse this adaptation. -/

public import PaperLib.Combinatorics.Matroid.Order
public import Papers.arxiv_2607_06228.Words

import Mathlib.Tactic.TautoSet

/-!
# Symmetric-Power Properties, Abstract Rigidity Counterparts, and Matroid Duality

This module formalizes the 11 primal and 10 dual structural properties on pairs of matroids
`M : Matroid V` and `N : Matroid (Sym V k)`, proves the extension-to-coning reduction, establishes
every row of the matroid duality correspondence, derives both primal and dual multilinearity
implication chains, and includes non-vacuity and separation checks on free and loopy matroids.

## Main declarations

- Primal properties: `SymQPower`, `Multilinearity`,
  `CircuitMultilinearity`, `StrongOrderMultilinearity`,
  `WeakOrderMultilinearity`, `FlatProp`, `ClosureProp`,
  `StrongSPRankProp`, `SPRankProp`, `IsSymPower`.
- Dual properties: `DualSymQPower`, `DualMultilinearity`, `RRP`,
  `StrongRRP`, `ConingP`, `WConingP`, `CycP`, `CoCP`,
  `ExtP`, `ZeroExtP`.
- Structural bridges and duality: `ExtP.coningP`, `ExtP.wConingP`,
  `dualSymQPower_iff_dual`, `dualMultilinearity_iff_dual`,
  `rrp_iff_dual_spRankProp`, `strongRRP_iff_dual_strongSPRankProp`,
  `coningP_iff_dual_closureProp`, `cycP_iff_dual_flatProp`,
  `coCP_iff_dual_circuitMultilinearity`,
  `extP_iff_dual_strongOrderMultilinearity`,
  `zeroExtP_and_wConingP_iff_dual_weakOrderMultilinearity`, `multilinearity_symQPower_two`, and
  the primal and dual implication chains.

## Source correspondence

In Bill Jackson and Shin-ichi Tanigawa, *Symmetric Powers of Matroids* (`arXiv:2607.06228`,
Sections 1.2 and 2):

- Section 1.2: `\label{prop:weak}` (`propWeak_tfae`,
  `Matroid.weakOrder_dual_iff_of_rank_eq`),
  `\label{prop:strong}` (`propStrong_tfae`, `Matroid.strongOrder_iff_eq_of_rank_eq`).
- Introduction & Section 2.1: `SymQPower`, `IsSymPower`,
  `Multilinearity`, `StrongOrderMultilinearity`, `WeakOrderMultilinearity`,
  `CircuitMultilinearity`, `eq:biliearity_implication`
  (`SymQPower.multilinearity`, `Multilinearity.circuitMultilinearity`,
  `CircuitMultilinearity.strongOrderMultilinearity`,
  `StrongOrderMultilinearity.weakOrderMultilinearity`).
- Section 2.2: `FlatProp`, `ClosureProp`, `StrongSPRankProp`,
  `SPRankProp`.
- Section 2.4: `DualSymQPower`, `DualMultilinearity`, `RRP`,
  `StrongRRP`, `ConingP`, `WConingP`, `CycP`, `CoCP`,
  `ExtP`, `ZeroExtP`, `\label{lem:extension_coning}` (`ExtP.coningP`),
  `\label{lem:duality}` (`eq:ExtP`, `eq:ext_strong1`, `eq:ext_weak0`, `eq:ext_weak1`), and
  `\label{eq:dual_biliearity_implication}`.
-/

@[expose] public section

open Set Function Matroid

namespace Papers.arxiv_2607_06228

section ComapHelpers

private lemma comap_eq_comapOn_univ {α β : Type*} {N : Matroid β} (hNE : N.E = Set.univ)
    (f : α → β) : N.comap f = (N ↾ Set.range f).comapOn Set.univ f := by
  refine ext_indep (by simp [hNE]) fun I _ ↦ ?_
  rw [comap_indep_iff, comapOn_indep_iff, restrict_indep_iff]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨⟨h1, image_subset_range f I⟩, h2, subset_univ _⟩,
    fun ⟨⟨h1, _⟩, h2, _⟩ ↦ ⟨h1, h2⟩⟩

private lemma comap_dual_eq_contract_comap {α β : Type*} {N : Matroid β} (hNE : N.E = Set.univ)
    {f : α → β} (hf : Injective f) :
    (N.comap f)✶ = (N✶ ／ (Set.range f)ᶜ).comap f := by
  rw [comap_eq_comapOn_univ hNE f]
  have hbij : BijOn f Set.univ (N ↾ Set.range f).E := by
    rw [restrict_ground_eq, ← image_univ]
    exact hf.injOn.bijOn_image
  rw [comapOn_dual_eq_of_bijOn hbij]
  have hr : (N ↾ Set.range f)✶ = N✶ ／ (Set.range f)ᶜ := by
    rw [← N.delete_compl (hNE ▸ subset_univ _), hNE, compl_eq_univ_sdiff, dual_delete]
  rw [hr]
  refine ext_indep ?_ fun I _ ↦ ?_
  · rw [comapOn_ground_eq, comap_ground_eq, contract_ground, dual_ground, hNE,
      compl_eq_univ_sdiff, sdiff_sdiff_cancel_left (subset_univ _)]
    ext x
    simp
  · rw [comapOn_indep_iff, comap_indep_iff]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2, subset_univ _⟩⟩

private lemma comap_dual_eq_dual_contract_comap {α β : Type*} {N : Matroid β}
    (hNE : N.E = Set.univ) {f : α → β} (hf : Injective f) :
    ((N✶).comap f)✶ = (N ／ (Set.range f)ᶜ).comap f := by
  simpa using comap_dual_eq_contract_comap (N := N✶) (dual_ground.trans hNE) hf

private lemma comap_isCircuit_iff_of_inj {α β : Type*} {N : Matroid β} (hNE : N.E = Set.univ)
    {f : α → β} (hf : Injective f) {C : Set α} :
    (N.comap f).IsCircuit C ↔ N.IsCircuit (f '' C) := by
  have hdep : ∀ D : Set α, (N.comap f).Dep D ↔ N.Dep (f '' D) := fun D ↦ by
    rw [dep_iff, dep_iff, comap_indep_iff, comap_ground_eq, hNE, preimage_univ]
    exact ⟨fun ⟨h, _⟩ ↦ ⟨fun hi ↦ h ⟨hi, hf.injOn⟩, subset_univ _⟩,
      fun ⟨h, _⟩ ↦ ⟨fun ⟨hi, _⟩ ↦ h hi, subset_univ _⟩⟩
  rw [isCircuit_iff, isCircuit_iff, hdep C]
  refine and_congr_right fun _ ↦ ⟨fun hmin D hD hDC ↦ ?_, fun hmin D hD hDC ↦ ?_⟩
  · have hsub : D ⊆ Set.range f := fun y hy ↦ by
      obtain ⟨x, _, rfl⟩ := hDC hy
      exact mem_range_self x
    obtain ⟨D₀, rfl⟩ := subset_range_iff_exists_image_eq.mp hsub
    have hD₀C : D₀ ⊆ C := (Set.image_subset_image_iff hf).mp hDC
    rw [hmin ((hdep D₀).mpr hD) hD₀C]
  · have hD₀ := hmin ((hdep D).mp hD) (image_mono hDC)
    exact (Set.image_injective.mpr hf) hD₀

private lemma range_symPrepend {V : Type*} {k : ℕ} (hk : 1 ≤ k) (τ : Sym V (k - 1)) :
    Set.range (symPrepend hk τ) = symSlice hk τ Set.univ := by
  ext e
  simp

private lemma range_symConcat {V : Type*} {i j k : ℕ} (h : i + j = k) (α : Sym V i) :
    Set.range (symConcat h α) = symMul h {α} Set.univ := by
  ext e
  simp

private lemma restrict_dual_compl {α : Type*} {M : Matroid α} (hME : M.E = Set.univ)
    (R : Set α) : (M ↾ R)✶ = M✶ ／ Rᶜ := by
  rw [← M.delete_compl (hME ▸ subset_univ _), hME, compl_eq_univ_sdiff, dual_delete]

private lemma restrict_isColoop_iff_mem_dual_closure {α : Type*} {M : Matroid α}
    (hME : M.E = Set.univ) {R : Set α} {e : α} (heR : e ∈ R) :
    (M ↾ R).IsColoop e ↔ e ∈ M✶.closure Rᶜ := by
  rw [← dual_isLoop_iff_isColoop, restrict_dual_compl hME R, contract_isLoop_iff_mem_closure]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hc ↦ hc heR⟩⟩

private lemma symOn_compl_eq_compl_symLift {V : Type*} {k : ℕ} (hk : 1 ≤ k) (X : Set V) :
    symOn Xᶜ k = (symLift hk X)ᶜ :=
  Set.Subset.antisymm (disjoint_symOn_compl_symLift hk X).subset_compl_right fun s hs ↦ by
    have hcov : s ∈ symOn Xᶜ k ∪ symLift hk X := by
      rw [symOn_compl_union_symLift hk X]
      exact mem_univ s
    exact hcov.elim id fun hlift ↦ (hs hlift).elim

private lemma compl_symOn_eq_symLift_compl {V : Type*} {k : ℕ} (hk : 1 ≤ k) (X : Set V) :
    (symOn X k)ᶜ = symLift hk Xᶜ := by
  calc
    (symOn X k)ᶜ = (symOn Xᶜᶜ k)ᶜ := by rw [compl_compl]
    _ = (symLift hk Xᶜ)ᶜᶜ := by rw [symOn_compl_eq_compl_symLift hk Xᶜ]
    _ = symLift hk Xᶜ := compl_compl _

private lemma symOn_compl_inter_compl {V : Type*} (X : Set V) :
    (Set.univ : Set V) \ X = Xᶜ := (compl_eq_univ_sdiff X).symm

private lemma symConcat_injective_right {V : Type*} {i j k : ℕ} (h : i + j = k) (α : Sym V i) :
    Injective (symConcat h α) := fun _ _ heq ↦ (symConcat_inj_right h α).mp heq

end ComapHelpers

section PrimalProperties

variable {V : Type*} {k : ℕ}

/-- **Multilinearity**: for every loop-free `(k - 1)`-word `τ`, the slice `τ ⋅ V` pulls back to
`M` via `v ↦ τ ⋅ v`, and every `τ ⋅ v` with `v ∈ M.loops` is a loop of `N`. -/
def Multilinearity (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  (∀ τ ∈ symOn (M.E \ M.loops) (k - 1), N.comap (symPrepend hk τ) = M) ∧
    (∀ τ : Sym V (k - 1), ∀ v ∈ M.loops, N.IsLoop (symPrepend hk τ v))

/-- **Symmetric Q-power**: `N` satisfies `Multilinearity` with respect to `M`, and for every
`1 ≤ i ≤ k - 1` and loop-free `i`-words `α₁, α₂`, the slices `α₁ ⋅ Sym_{k-i}(V)` and
`α₂ ⋅ Sym_{k-i}(V)` are canonically isomorphic via `α₁ ⋅ β ↦ α₂ ⋅ β`. -/
def SymQPower (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  (∀ (i : ℕ), 1 ≤ i → ∀ hik : i ≤ k - 1,
    ∀ α₁ ∈ symOn (M.E \ M.loops) i, ∀ α₂ ∈ symOn (M.E \ M.loops) i,
      N.comap (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α₁) =
        N.comap (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α₂)) ∧
    Multilinearity N M hk

/-- **Circuit Multilinearity**: for every loop-free `τ` and circuit `C` of `M`, `τ ⋅ C` is a
circuit of `N`, and every `τ ⋅ v` with `v ∈ M.loops` is a loop of `N`. -/
def CircuitMultilinearity (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  (∀ τ ∈ symOn (M.E \ M.loops) (k - 1),
    ∀ C, M.IsCircuit C → N.IsCircuit (symPrepend hk τ '' C)) ∧
    (∀ τ : Sym V (k - 1), ∀ v ∈ M.loops, N.IsLoop (symPrepend hk τ v))

/-- **Strong Order Multilinearity**: for every loop-free `τ`, `M✶` precedes `(N|_{τ ⋅ V})✶` in
the strong order via `τ ⋅ v ↦ v`, and every `τ ⋅ v` with `v ∈ M.loops` is a loop of `N`. -/
def StrongOrderMultilinearity (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  (∀ τ ∈ symOn (M.E \ M.loops) (k - 1), M✶.StrongOrder (N.comap (symPrepend hk τ))✶) ∧
    (∀ τ : Sym V (k - 1), ∀ v ∈ M.loops, N.IsLoop (symPrepend hk τ v))

/-- **Weak Order Multilinearity**: for every loop-free `τ`, `M✶` precedes `(N|_{τ ⋅ V})✶` in
the weak order via `τ ⋅ v ↦ v`, and every `τ ⋅ v` with `v ∈ M.loops` is a loop of `N`. -/
def WeakOrderMultilinearity (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  (∀ τ ∈ symOn (M.E \ M.loops) (k - 1), M✶.WeakOrder (N.comap (symPrepend hk τ))✶) ∧
    (∀ τ : Sym V (k - 1), ∀ v ∈ M.loops, N.IsLoop (symPrepend hk τ v))

/-- **Flat Property**: for every flat `F` of `M`, the lifted ideal `F ⋅ Sym_{k-1}(V)` is a flat
of `N`. -/
def FlatProp (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  ∀ F : Set V, M.IsFlat F → N.IsFlat (symLift hk F)

/-- **Closure Property**: for every `X ⊆ V`, `cl_M(X) ⋅ Sym_{k-1}(V) ⊆ cl_N(X ⋅ Sym_{k-1}(V))`. -/
def ClosureProp (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  ∀ X : Set V, symLift hk (M.closure X) ⊆ N.closure (symLift hk X)

/-- **Strong SP-rank Property**: for every `X ⊆ V`, the `N`-rank of `X ⋅ Sym_{k-1}(V)` equals
`\binom{\rank M + k - 1}{k} - \binom{\rank M - r_M(X) + k - 1}{k}`. -/
def StrongSPRankProp (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  ∀ X : Set V, N.rk (symLift hk X) = binomDiff M.rank k (M.rk X)

/-- **SP-rank Property**: the rank of `N` equals `\binom{\rank M + k - 1}{k}`. -/
def SPRankProp (N : Matroid (Sym V k)) (M : Matroid V) : Prop :=
  N.rank = (M.rank + k - 1).choose k

/-- A `k`-th **symmetric power** of `M` is a `k`-th symmetric quasi-power of `M` satisfying the
SP-rank Property. -/
def IsSymPower (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  SymQPower N M hk ∧ SPRankProp N M

lemma isSymPower_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    IsSymPower N M hk ↔ SymQPower N M hk ∧ SPRankProp N M := Iff.rfl

lemma multilinearity_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    Multilinearity N M hk ↔
      (∀ τ ∈ symOn (M.E \ M.loops) (k - 1), N.comap (symPrepend hk τ) = M) ∧
        (∀ τ : Sym V (k - 1), ∀ v ∈ M.loops, N.IsLoop (symPrepend hk τ v)) := Iff.rfl

lemma symQPower_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    SymQPower N M hk ↔
      (∀ (i : ℕ), 1 ≤ i → ∀ hik : i ≤ k - 1,
        ∀ α₁ ∈ symOn (M.E \ M.loops) i, ∀ α₂ ∈ symOn (M.E \ M.loops) i,
          N.comap (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α₁) =
            N.comap (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α₂)) ∧
        Multilinearity N M hk := Iff.rfl

lemma circuitMultilinearity_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    CircuitMultilinearity N M hk ↔
      (∀ τ ∈ symOn (M.E \ M.loops) (k - 1),
        ∀ C, M.IsCircuit C → N.IsCircuit (symPrepend hk τ '' C)) ∧
        (∀ τ : Sym V (k - 1), ∀ v ∈ M.loops, N.IsLoop (symPrepend hk τ v)) := Iff.rfl

lemma strongOrderMultilinearity_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    StrongOrderMultilinearity N M hk ↔
      (∀ τ ∈ symOn (M.E \ M.loops) (k - 1), M✶.StrongOrder (N.comap (symPrepend hk τ))✶) ∧
        (∀ τ : Sym V (k - 1), ∀ v ∈ M.loops, N.IsLoop (symPrepend hk τ v)) := Iff.rfl

lemma weakOrderMultilinearity_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    WeakOrderMultilinearity N M hk ↔
      (∀ τ ∈ symOn (M.E \ M.loops) (k - 1), M✶.WeakOrder (N.comap (symPrepend hk τ))✶) ∧
        (∀ τ : Sym V (k - 1), ∀ v ∈ M.loops, N.IsLoop (symPrepend hk τ v)) := Iff.rfl

lemma flatProp_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    FlatProp N M hk ↔ ∀ F : Set V, M.IsFlat F → N.IsFlat (symLift hk F) := Iff.rfl

lemma closureProp_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    ClosureProp N M hk ↔ ∀ X : Set V, symLift hk (M.closure X) ⊆ N.closure (symLift hk X) :=
  Iff.rfl

lemma strongSPRankProp_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    StrongSPRankProp N M hk ↔ ∀ X : Set V, N.rk (symLift hk X) = binomDiff M.rank k (M.rk X) :=
  Iff.rfl

lemma spRankProp_def {N : Matroid (Sym V k)} {M : Matroid V} :
    SPRankProp N M ↔ N.rank = (M.rank + k - 1).choose k := Iff.rfl

/-- Equivalence between `N.comap (symConcat h α₁) = N.comap (symConcat h α₂)` and a canonical
bundled `Matroid.Iso` between restrictions along `α₁` and `α₂`. -/
lemma comap_symConcat_eq_iff_isIso {N : Matroid (Sym V k)} (hNE : N.E = Set.univ)
    {i j : ℕ} (h : i + j = k) (α₁ α₂ : Sym V i) :
    N.comap (symConcat h α₁) = N.comap (symConcat h α₂) ↔
      ∃ e : (N ↾ symMul h {α₁} Set.univ).Iso (N ↾ symMul h {α₂} Set.univ),
        ∀ β : Sym V j, (e.toEquiv ⟨symConcat h α₁ β, α₁, rfl, β, trivial, rfl⟩).1 =
          symConcat h α₂ β := by
  let f₁ : Sym V j → (N ↾ symMul h {α₁} Set.univ).E :=
    fun β ↦ ⟨symConcat h α₁ β, α₁, rfl, β, trivial, rfl⟩
  let f₂ : Sym V j → (N ↾ symMul h {α₂} Set.univ).E :=
    fun β ↦ ⟨symConcat h α₂ β, α₂, rfl, β, trivial, rfl⟩
  have hf₁ : Bijective f₁ := ⟨fun _ _ hβ ↦
    (symConcat_inj_right h α₁).mp (congrArg Subtype.val hβ),
    by rintro ⟨_, α, hα, β, -, rfl⟩; obtain rfl := hα; exact ⟨β, rfl⟩⟩
  have hf₂ : Bijective f₂ := ⟨fun _ _ hβ ↦
    (symConcat_inj_right h α₂).mp (congrArg Subtype.val hβ),
    by rintro ⟨_, α, hα, β, -, rfl⟩; obtain rfl := hα; exact ⟨β, rfl⟩⟩
  let e₁ : Sym V j ≃ (N ↾ symMul h {α₁} Set.univ).E := Equiv.ofBijective f₁ hf₁
  let e₂ : Sym V j ≃ (N ↾ symMul h {α₂} Set.univ).E := Equiv.ofBijective f₂ hf₂
  let e₀ := e₁.symm.trans e₂
  have he₁_symm : ∀ β : Sym V j, e₁.symm (f₁ β) = β := fun β ↦ e₁.symm_apply_apply β
  have he₀ : ∀ β : Sym V j, (e₀ (f₁ β)).1 = symConcat h α₂ β := fun β ↦ by
    change (e₂ (e₁.symm (f₁ β))).1 = symConcat h α₂ β
    rw [he₁_symm β]
    rfl
  constructor
  · intro heq
    refine ⟨Iso.ofForallIndep e₀ fun I ↦ ?_, he₀⟩
    have himg1 : ((↑) '' I : Set (Sym V k)) = symConcat h α₁ '' (e₁.symm '' I) := by
      ext y
      simp only [mem_image]
      constructor
      · rintro ⟨x, hxI, rfl⟩
        refine ⟨e₁.symm x, ⟨x, hxI, rfl⟩, ?_⟩
        exact congrArg Subtype.val (e₁.apply_symm_apply x)
      · rintro ⟨β, ⟨x, hxI, rfl⟩, rfl⟩
        exact ⟨x, hxI, (congrArg Subtype.val (e₁.apply_symm_apply x)).symm⟩
    have himg2 : ((↑) '' (e₀ '' I) : Set (Sym V k)) = symConcat h α₂ '' (e₁.symm '' I) := by
      ext y
      simp only [mem_image, e₀, Equiv.trans_apply]
      constructor
      · rintro ⟨_, ⟨x, hxI, rfl⟩, rfl⟩
        exact ⟨e₁.symm x, ⟨x, hxI, rfl⟩, rfl⟩
      · rintro ⟨β, ⟨x, hxI, rfl⟩, rfl⟩
        exact ⟨e₂ (e₁.symm x), ⟨x, hxI, rfl⟩, rfl⟩
    rw [restrict_indep_iff, restrict_indep_iff, himg1, himg2]
    have hs1 : symConcat h α₁ '' (e₁.symm '' I) ⊆ symMul h {α₁} Set.univ := by
      rintro _ ⟨β, -, rfl⟩
      exact ⟨α₁, rfl, β, trivial, rfl⟩
    have hs2 : symConcat h α₂ '' (e₁.symm '' I) ⊆ symMul h {α₂} Set.univ := by
      rintro _ ⟨β, -, rfl⟩
      exact ⟨α₂, rfl, β, trivial, rfl⟩
    rw [and_iff_left hs1, and_iff_left hs2]
    have hind := congrArg (fun K ↦ K.Indep (e₁.symm '' I)) heq
    rw [comap_indep_iff, comap_indep_iff] at hind
    simpa [(symConcat_injective_right h α₁).injOn, (symConcat_injective_right h α₂).injOn,
      hNE] using hind
  · rintro ⟨e, he⟩
    refine ext_indep (by simp [hNE]) fun I _ ↦ ?_
    rw [comap_indep_iff, comap_indep_iff,
      and_iff_left ((symConcat_injective_right h α₁).injOn),
      and_iff_left ((symConcat_injective_right h α₂).injOn)]
    let I₁ : Set (N ↾ symMul h {α₁} Set.univ).E := f₁ '' I
    have hiff := e.indep_image_iff (I := I₁) (Subtype.coe_image_subset _ _)
    have hL : (N ↾ symMul h {α₁} Set.univ).Indep ((↑) '' I₁) ↔
        N.Indep (symConcat h α₁ '' I) := by
      have him : ((↑) '' I₁ : Set (Sym V k)) = symConcat h α₁ '' I := by
        ext y; simp [I₁, f₁]
      rw [him, restrict_indep_iff]
      refine and_iff_left ?_
      rintro _ ⟨β, -, rfl⟩
      exact ⟨α₁, rfl, β, trivial, rfl⟩
    have hR : (N ↾ symMul h {α₂} Set.univ).Indep (e.image ((↑) '' I₁)) ↔
        N.Indep (symConcat h α₂ '' I) := by
      have him : e.image ((↑) '' I₁) = symConcat h α₂ '' I := by
        ext y
        rw [Iso.image_def]
        simp only [mem_image, mem_preimage, I₁]
        constructor
        · rintro ⟨x, ⟨z, ⟨u, ⟨β, hβ, rfl⟩, hu⟩, rfl⟩, rfl⟩
          have hu' : z = f₁ β := Subtype.ext hu.symm
          rw [hu']
          exact ⟨β, hβ, (he β).symm⟩
        · rintro ⟨β, hβ, rfl⟩
          exact ⟨e.toEquiv (f₁ β), ⟨f₁ β, ⟨f₁ β, ⟨β, hβ, rfl⟩, rfl⟩, rfl⟩, he β⟩
      rw [him, restrict_indep_iff]
      refine and_iff_left ?_
      rintro _ ⟨β, -, rfl⟩
      exact ⟨α₂, rfl, β, trivial, rfl⟩
    rw [← hL, ← hR, hiff]

end PrimalProperties

section DualProperties

variable {V : Type*} {k : ℕ}

/-- **Dual Multilinearity (DM)**: for every coloop-free `(k - 1)`-word `τ`, contracting
`(τ ⋅ V)ᶜ` from `N` pulls back to `M` via `v ↦ τ ⋅ v`, and every `τ ⋅ v` with `v ∈ M.coloops` is
a coloop of `N`. -/
def DualMultilinearity (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  (∀ τ ∈ symOn (M.E \ M.coloops) (k - 1),
    (N ／ (symSlice hk τ Set.univ)ᶜ).comap (symPrepend hk τ) = M) ∧
    (∀ τ : Sym V (k - 1), ∀ v ∈ M.coloops, N.IsColoop (symPrepend hk τ v))

/-- **Dual Symmetric Q-power**: `N` satisfies `DualMultilinearity` with respect to `M`, and for
every `1 ≤ i ≤ k - 1` and coloop-free `i`-words `α₁, α₂`, contracting `(α₁ ⋅ Sym_{k-i}(V))ᶜ` and
`(α₂ ⋅ Sym_{k-i}(V))ᶜ` from `N` yields canonically isomorphic matroids via `α₁ ⋅ β ↦ α₂ ⋅ β`. -/
def DualSymQPower (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  (∀ (i : ℕ), 1 ≤ i → ∀ hik : i ≤ k - 1,
    ∀ α₁ ∈ symOn (M.E \ M.coloops) i, ∀ α₂ ∈ symOn (M.E \ M.coloops) i,
      (N ／ (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
          {α₁} Set.univ)ᶜ).comap
        (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α₁) =
        (N ／ (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
            {α₂} Set.univ)ᶜ).comap
          (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α₂)) ∧
    DualMultilinearity N M hk

/-- **Rigidity Rank Property (RRP)**: the rank of `N` equals
`\binom{|V| + k - 1}{k} - \binom{|V| - \rank M + k - 1}{k}`. -/
def RRP (N : Matroid (Sym V k)) (M : Matroid V) : Prop :=
  N.rank = binomDiff (Nat.card V) k M.rank

/-- **Strong Rigidity Rank Property (StrongRRP)**: for every `X ⊆ V`, the `N`-rank of `Sym_k(X)`
equals `\binom{|X| + k - 1}{k} - \binom{|X| - r_M(X) + k - 1}{k}`. -/
def StrongRRP (N : Matroid (Sym V k)) (M : Matroid V) : Prop :=
  ∀ X : Set V, N.rk (symOn X k) = binomDiff X.ncard k (M.rk X)

/-- **Coning Property (ConingP)**: for every `X ⊆ V` and `v ∈ M.E \ cl_M(X)`, every word in
`v ⋅ Sym_{k-1}(X ∪ {v})` is a coloop of `N|_{Sym_k(X ∪ {v})}`. -/
def ConingP (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  ∀ X : Set V, ∀ v ∈ M.E \ M.closure X,
    ∀ e ∈ symMul (Nat.add_sub_cancel' hk) (symOne {v})
      (symOn (insert v X) (k - 1)), (N ↾ symOn (insert v X) k).IsColoop e

/-- **Weak Coning Property (WConingP)**: for every `v ∈ M.coloops` and `τ : Sym V (k - 1)`,
`τ ⋅ v` is a coloop of `N`. -/
def WConingP (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  ∀ v ∈ M.coloops, ∀ τ : Sym V (k - 1), N.IsColoop (symPrepend hk τ v)

/-- **Cyclic Property (CycP)**: for every cyclic set `X` of `M`, `Sym_k(X)` is cyclic in `N`. -/
def CycP (N : Matroid (Sym V k)) (M : Matroid V) : Prop :=
  ∀ X : Set V, M.IsCyclic X → N.IsCyclic (symOn X k)

/-- **Cocircuit Property (CoCP)**: for every coloop-free `τ` and cocircuit `C` of `M`, `τ ⋅ C` is
a cocircuit of `N`, and every `τ ⋅ v` with `v ∈ M.coloops` is a coloop of `N`. -/
def CoCP (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  (∀ τ ∈ symOn (M.E \ M.coloops) (k - 1),
    ∀ C, M.IsCocircuit C → N.IsCocircuit (symPrepend hk τ '' C)) ∧
    (∀ τ : Sym V (k - 1), ∀ v ∈ M.coloops, N.IsColoop (symPrepend hk τ v))

/-- **Extension Property (ExtP)**: for every `N`-independent `I`, every `τ : Sym V (k - 1)`, and
every `v ∈ M.E \ cl_M(lk(τ, I))`, `insert (τ ⋅ v) I` is `N`-independent. -/
def ExtP (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  ∀ (I : Set (Sym V k)) (τ : Sym V (k - 1)) (v : V),
    N.Indep I → v ∈ M.E \ M.closure (symLinkOne hk τ I) →
      N.Indep (insert (symPrepend hk τ v) I)

/-- **0-Extension Property (0-ExtP)**: for every `M`-independent `X`, `N`-independent `I`, and
`τ : Sym V (k - 1)` with `lk(τ, I) = ∅`, `I ∪ (τ ⋅ X)` is `N`-independent. -/
def ZeroExtP (N : Matroid (Sym V k)) (M : Matroid V) (hk : 1 ≤ k) : Prop :=
  ∀ (X : Set V) (I : Set (Sym V k)) (τ : Sym V (k - 1)),
    M.Indep X → N.Indep I → symLinkOne hk τ I = ∅ →
      N.Indep (I ∪ symSlice hk τ X)

lemma dualMultilinearity_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    DualMultilinearity N M hk ↔
      (∀ τ ∈ symOn (M.E \ M.coloops) (k - 1),
        (N ／ (symSlice hk τ Set.univ)ᶜ).comap (symPrepend hk τ) = M) ∧
        (∀ τ : Sym V (k - 1), ∀ v ∈ M.coloops, N.IsColoop (symPrepend hk τ v)) := Iff.rfl

lemma dualSymQPower_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    DualSymQPower N M hk ↔
      (∀ (i : ℕ), 1 ≤ i → ∀ hik : i ≤ k - 1,
        ∀ α₁ ∈ symOn (M.E \ M.coloops) i, ∀ α₂ ∈ symOn (M.E \ M.coloops) i,
          (N ／ (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
              {α₁} Set.univ)ᶜ).comap
            (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α₁) =
            (N ／ (symMul (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1)))
                {α₂} Set.univ)ᶜ).comap
              (symConcat (Nat.add_sub_of_le (Nat.le_trans hik (Nat.sub_le k 1))) α₂)) ∧
        DualMultilinearity N M hk := Iff.rfl

lemma rrp_def {N : Matroid (Sym V k)} {M : Matroid V} :
    RRP N M ↔ N.rank = binomDiff (Nat.card V) k M.rank := Iff.rfl

lemma strongRRP_def {N : Matroid (Sym V k)} {M : Matroid V} :
    StrongRRP N M ↔ ∀ X : Set V, N.rk (symOn X k) = binomDiff X.ncard k (M.rk X) := Iff.rfl

lemma coningP_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    ConingP N M hk ↔
      ∀ X : Set V, ∀ v ∈ M.E \ M.closure X,
        ∀ e ∈ symMul (Nat.add_sub_cancel' hk) (symOne {v})
          (symOn (insert v X) (k - 1)), (N ↾ symOn (insert v X) k).IsColoop e := Iff.rfl

lemma wConingP_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    WConingP N M hk ↔
      ∀ v ∈ M.coloops, ∀ τ : Sym V (k - 1), N.IsColoop (symPrepend hk τ v) := Iff.rfl

lemma cycP_def {N : Matroid (Sym V k)} {M : Matroid V} :
    CycP N M ↔ ∀ X : Set V, M.IsCyclic X → N.IsCyclic (symOn X k) := Iff.rfl

lemma coCP_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    CoCP N M hk ↔
      (∀ τ ∈ symOn (M.E \ M.coloops) (k - 1),
        ∀ C, M.IsCocircuit C → N.IsCocircuit (symPrepend hk τ '' C)) ∧
        (∀ τ : Sym V (k - 1), ∀ v ∈ M.coloops, N.IsColoop (symPrepend hk τ v)) := Iff.rfl

lemma extP_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    ExtP N M hk ↔
      ∀ (I : Set (Sym V k)) (τ : Sym V (k - 1)) (v : V),
        N.Indep I → v ∈ M.E \ M.closure (symLinkOne hk τ I) →
          N.Indep (insert (symPrepend hk τ v) I) := Iff.rfl

lemma zeroExtP_def {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k} :
    ZeroExtP N M hk ↔
      ∀ (X : Set V) (I : Set (Sym V k)) (τ : Sym V (k - 1)),
        M.Indep X → N.Indep I → symLinkOne hk τ I = ∅ →
          N.Indep (I ∪ symSlice hk τ X) := Iff.rfl

end DualProperties

section ExtensionToConing

private lemma union_finset_indep_of_step {α : Type*} {N : Matroid α} {I₀ : Set α} {F : Finset α}
    (hI₀ : N.Indep I₀)
    (hstep : ∀ e ∈ F, ∀ J ⊆ I₀ ∪ (F : Set α), e ∉ J → N.Indep J → N.Indep (insert e J)) :
    N.Indep (I₀ ∪ (F : Set α)) := by
  classical
  have haux : ∀ S : Finset α, S ⊆ F → N.Indep (I₀ ∪ (S : Set α)) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simpa using hI₀
    | @insert e S heS ih =>
      intro hSF
      have hsub : S ⊆ F := Finset.Subset.trans (Finset.subset_insert e S) hSF
      have hIS : N.Indep (I₀ ∪ (S : Set α)) := ih hsub
      by_cases heI₀ : e ∈ I₀
      · rw [Finset.coe_insert, union_insert, insert_eq_of_mem (Or.inl heI₀)]
        exact hIS
      · have heJ : e ∉ I₀ ∪ (S : Set α) := fun h ↦ h.elim heI₀ heS
        have hJsub : I₀ ∪ (S : Set α) ⊆ I₀ ∪ (F : Set α) :=
          union_subset_union_right I₀ (Finset.coe_subset.mpr hsub)
        rw [Finset.coe_insert, union_insert]
        exact hstep e (hSF (Finset.mem_insert_self e S)) (I₀ ∪ (S : Set α)) hJsub heJ hIS
  exact haux F (Finset.Subset.rfl)

private lemma symPrepend_erase_eq {V : Type*} [DecidableEq V] {k : ℕ} (hk : 1 ≤ k)
    {e : Sym V k} {v : V} (hv : v ∈ e) :
    ∃ τ : Sym V (k - 1),
      symPrepend hk τ v = e ∧
        Multiset.count v (τ : Multiset V) + 1 = Multiset.count v (e : Multiset V) := by
  have hv' : v ∈ (e : Multiset V) := Sym.mem_coe.mpr hv
  have hcard : Multiset.card ((e : Multiset V).erase v) = k - 1 := by
    rw [Multiset.card_erase_of_mem hv', Sym.card_coe, Nat.pred_eq_sub_one]
  let τ : Sym V (k - 1) := ⟨(e : Multiset V).erase v, hcard⟩
  refine ⟨τ, Sym.ext ?_, ?_⟩
  · rw [coe_symPrepend]
    exact Multiset.cons_erase hv'
  · have heq : v ::ₘ (τ : Multiset V) = (e : Multiset V) := Multiset.cons_erase hv'
    have hcnt := congrArg (Multiset.count v) heq
    simpa [Multiset.count_cons_self] using hcnt

/-- If `N` satisfies `ExtP` with respect to `M`, then `N` satisfies `ConingP` with respect to
`M`. -/
theorem ExtP.coningP {V : Type*} [Finite V] {k : ℕ} (hk : 1 ≤ k) {N : Matroid (Sym V k)}
    {M : Matroid V} (hNE : N.E = Set.univ) (hExt : ExtP N M hk) : ConingP N M hk := by
  classical
  cases nonempty_fintype V
  intro X v hv
  have hvX : v ∉ X := fun hv_mem ↦ hv.2 (M.mem_closure_of_mem' hv_mem hv.1)
  let S₀ : Set (Sym V k) := symOn X k
  let C : Set (Sym V k) :=
    symMul (Nat.add_sub_cancel' hk) (symOne {v}) (symOn (insert v X) (k - 1))
  let R : Set (Sym V k) := symOn (insert v X) k
  have hR_eq : R = S₀ ∪ C := symOn_insert_eq_union hk v X
  have hS₀C : Disjoint S₀ C := disjoint_symOn_insert_symMul hk hvX
  obtain ⟨I, hI⟩ := N.exists_isBasis S₀ (hNE ▸ subset_univ _)
  have hIS₀ : I ⊆ S₀ := hI.subset
  let layer : ℕ → Set (Sym V k) := fun i ↦
    I ∪ { e ∈ C | Multiset.count v (e : Multiset V) ≤ i }
  have hlayer : ∀ i : ℕ, N.Indep (layer i) := by
    intro i
    induction i with
    | zero =>
      have hempty : { e ∈ C | Multiset.count v (e : Multiset V) ≤ 0 } = ∅ := by
        refine Set.eq_empty_of_forall_notMem fun e ⟨heC, hle⟩ ↦ ?_
        obtain ⟨α, ⟨u, huv, rfl⟩, β, -, rfl⟩ := heC
        have huv' : u = v := huv
        subst huv'
        have hv_mem : u ∈ (symConcat (Nat.add_sub_cancel' hk) (symSingleton u) β :
            Multiset V) := by
          change u ∈ symConcat (Nat.add_sub_cancel' hk) (symSingleton u) β
          exact mem_symConcat.mpr (Or.inl (by simp))
        have hpos : 0 < Multiset.count u
            (symConcat (Nat.add_sub_cancel' hk) (symSingleton u) β : Multiset V) :=
          Multiset.count_pos.mpr hv_mem
        omega
      have hlayer0 : layer 0 = I := Set.Subset.antisymm
        (union_subset Subset.rfl fun e ⟨heC, hle⟩ ↦
          (Set.eq_empty_iff_forall_notMem.mp hempty e ⟨heC, hle⟩).elim)
        subset_union_left
      rw [hlayer0]
      exact hI.indep
    | succ i ih =>
      let L : Set (Sym V k) := { e ∈ C | Multiset.count v (e : Multiset V) = i + 1 }
      have hL_eq : layer (i + 1) = layer i ∪ (L.toFinset : Set (Sym V k)) := by
        ext e
        simp only [layer, L, mem_union, Finset.mem_coe, Set.mem_toFinset, mem_ofPred_eq]
        constructor
        · rintro (heI | ⟨heC, hle⟩)
          · exact Or.inl (Or.inl heI)
          · rcases Nat.eq_or_lt_of_le hle with heq | hlt
            · exact Or.inr ⟨heC, heq⟩
            · exact Or.inl (Or.inr ⟨heC, Nat.lt_succ_iff.mp hlt⟩)
        · rintro ((heI | ⟨heC, hle⟩) | ⟨heC, heq⟩)
          · exact Or.inl heI
          · exact Or.inr ⟨heC, by omega⟩
          · exact Or.inr ⟨heC, by omega⟩
      rw [hL_eq]
      refine union_finset_indep_of_step ih fun e heL J hJsub heJ hJind ↦ ?_
      rw [Set.mem_toFinset] at heL
      have hv_e : v ∈ e := by
        obtain ⟨α, ⟨u, huv, rfl⟩, β, -, rfl⟩ := heL.1
        have huv' : u = v := huv
        subst huv'
        exact mem_symConcat.mpr (Or.inl (by simp))
      obtain ⟨τ, hτ_eq, hτ_cnt⟩ := symPrepend_erase_eq hk hv_e
      have hlink : symLinkOne hk τ J ⊆ X := by
        intro u hu
        have he'J : symPrepend hk τ u ∈ J := hu
        have hu_ne : u ≠ v := by
          rintro rfl
          exact heJ (hτ_eq ▸ he'J)
        have heL_cnt : Multiset.count v (e : Multiset V) = i + 1 := heL.2
        have he'cnt : Multiset.count v (symPrepend hk τ u : Multiset V) = i := by
          rw [coe_symPrepend, Multiset.count_cons_of_ne hu_ne.symm]
          omega
        rcases hJsub he'J with (he'I | ⟨he'C, _⟩) | he'L
        · exact hIS₀ he'I u (by simp)
        · have he'R : symPrepend hk τ u ∈ R := hR_eq ▸ Or.inr he'C
          exact (he'R u (by simp)).resolve_left hu_ne
        · rw [Finset.mem_coe, Set.mem_toFinset] at he'L
          have he'_cnt2 : Multiset.count v (symPrepend hk τ u : Multiset V) = i + 1 := he'L.2
          omega
      have hv_not_cl : v ∈ M.E \ M.closure (symLinkOne hk τ J) :=
        ⟨hv.1, fun hmem ↦ hv.2 (M.closure_mono hlink hmem)⟩
      rw [← hτ_eq]
      exact hExt J τ v hJind hv_not_cl
  have hIk_eq : layer k = I ∪ C := by
    ext e
    change e ∈ I ∨ (e ∈ C ∧ Multiset.count v (e : Multiset V) ≤ k) ↔ e ∈ I ∨ e ∈ C
    constructor
    · rintro (heI | ⟨heC, _⟩)
      · exact Or.inl heI
      · exact Or.inr heC
    · rintro (heI | heC)
      · exact Or.inl heI
      · refine Or.inr ⟨heC, ?_⟩
        calc Multiset.count v (e : Multiset V) ≤ Multiset.card (e : Multiset V) :=
            Multiset.count_le_card v _
          _ = k := Sym.card_coe
  have hIk : N.Indep (I ∪ C) := hIk_eq ▸ hlayer k
  intro e heC
  have heR : e ∈ R := hR_eq ▸ Or.inr heC
  rw [restrict_isColoop_iff (hNE ▸ subset_univ _)]
  refine ⟨fun hecl ↦ ?_, heR⟩
  have heI : e ∉ I := fun hmem ↦ hS₀C.notMem_of_mem_left (hIS₀ hmem) heC
  have hRdiff : R \ {e} = S₀ ∪ (C \ {e}) := by
    rw [hR_eq]
    ext x
    simp only [mem_sdiff, mem_union, mem_singleton_iff]
    constructor
    · rintro ⟨hxS | hxC, hne⟩
      · exact Or.inl hxS
      · exact Or.inr ⟨hxC, hne⟩
    · rintro (hxS | ⟨hxC, hne⟩)
      · refine ⟨Or.inl hxS, fun hxe ↦ hS₀C.notMem_of_mem_left (hxe ▸ hxS) heC⟩
      · exact ⟨Or.inr hxC, hne⟩
  have hsub : R \ {e} ⊆ N.closure ((I ∪ C) \ {e}) := by
    rw [hRdiff]
    refine union_subset ?_ ?_
    · have hIeq : I ⊆ (I ∪ C) \ {e} := fun x hx ↦ ⟨Or.inl hx, fun hxe ↦ heI (hxe ▸ hx)⟩
      exact hI.subset_closure.trans (N.closure_mono hIeq)
    · have hCeq : C \ {e} ⊆ (I ∪ C) \ {e} := fun x ⟨hxC, hne⟩ ↦ ⟨Or.inr hxC, hne⟩
      exact hCeq.trans (N.subset_closure _ (hNE ▸ subset_univ _))
  have hcl_sub : N.closure (R \ {e}) ⊆ N.closure ((I ∪ C) \ {e}) :=
    N.closure_subset_closure_of_subset_closure hsub
  exact hIk.notMem_closure_sdiff_of_mem (Or.inr heC) (hcl_sub hecl)

/-- If `N` satisfies `ExtP` with respect to `M`, then `N` satisfies `WConingP` with respect to `M`
(taking `X = V \ {v}` in `ExtP.coningP`). -/
theorem ExtP.wConingP {V : Type*} [Finite V] {k : ℕ} (hk : 1 ≤ k) {N : Matroid (Sym V k)}
    {M : Matroid V} (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hExt : ExtP N M hk) :
    WConingP N M hk := by
  have hcon := hExt.coningP hk hNE
  intro v hv τ
  have hv_col : v ∈ M.E \ M.closure (M.E \ {v}) := by
    refine ⟨M.coloops_subset_ground hv, ?_⟩
    exact (isColoop_iff_notMem_closure_compl (M.coloops_subset_ground hv)).mp hv
  have hins : insert v (M.E \ {v}) = Set.univ := by
    rw [hME]
    ext x
    simp
  have hemem : symPrepend hk τ v ∈ symMul (Nat.add_sub_cancel' hk) (symOne {v})
      (symOn (insert v (M.E \ {v})) (k - 1)) := by
    rw [hins, symOn_univ, symLift_singleton_eq_symMul hk v Set.univ]
    exact ⟨τ, trivial, rfl⟩
  have hcol := hcon (M.E \ {v}) v hv_col (symPrepend hk τ v) hemem
  have hrest : N ↾ symOn (insert v (M.E \ {v})) k = N := by
    rw [hins, symOn_univ, ← hNE, restrict_ground_eq_self]
  rwa [hrest] at hcol

end ExtensionToConing

section DualityTable

variable {V : Type*} {k : ℕ}

/-- Matroid duality equivalence between `DualSymQPower` for `(N, M)` and `SymQPower` for
`(N✶, M✶)`. -/
theorem dualSymQPower_iff_dual {N : Matroid (Sym V k)} {M : Matroid V}
    (hNE : N.E = Set.univ) (hk : 1 ≤ k) :
    DualSymQPower N M hk ↔ SymQPower N✶ M✶ hk := by
  have hdl : M.E \ M.coloops = M✶.E \ M✶.loops := by rw [dual_ground, dual_loops]
  have hmult : DualMultilinearity N M hk ↔ Multilinearity N✶ M✶ hk := by
    refine and_congr ?_ ?_
    · rw [hdl]
      refine forall₂_congr fun τ _ ↦ ?_
      rw [← range_symPrepend hk τ,
        ← comap_dual_eq_dual_contract_comap hNE (symPrepend_injective hk τ)]
      exact ⟨fun h ↦ by rw [← h, dual_dual], fun h ↦ by rw [h, dual_dual]⟩
    · refine forall₂_congr fun τ v ↦ ?_
      rw [← dual_loops, dual_isLoop_iff_isColoop]
  refine and_congr ?_ hmult
  rw [hdl]
  refine forall₃_congr fun i hi1 hik ↦ forall₂_congr fun α₁ _ ↦ forall₂_congr fun α₂ _ ↦ ?_
  have hik' : i ≤ k := Nat.le_trans hik (Nat.sub_le k 1)
  have hf₁ := symConcat_injective_right (Nat.add_sub_of_le hik') α₁
  have hf₂ := symConcat_injective_right (Nat.add_sub_of_le hik') α₂
  rw [← range_symConcat (Nat.add_sub_of_le hik') α₁,
    ← range_symConcat (Nat.add_sub_of_le hik') α₂,
    ← comap_dual_eq_dual_contract_comap hNE hf₁,
    ← comap_dual_eq_dual_contract_comap hNE hf₂, dual_inj]

/-- Matroid duality equivalence between `DualMultilinearity` for `(N, M)` and `Multilinearity` for
`(N✶, M✶)`. -/
theorem dualMultilinearity_iff_dual {N : Matroid (Sym V k)} {M : Matroid V}
    (hNE : N.E = Set.univ) (hk : 1 ≤ k) :
    DualMultilinearity N M hk ↔ Multilinearity N✶ M✶ hk := by
  have hdl : M.E \ M.coloops = M✶.E \ M✶.loops := by rw [dual_ground, dual_loops]
  refine and_congr ?_ ?_
  · rw [hdl]
    refine forall₂_congr fun τ _ ↦ ?_
    rw [← range_symPrepend hk τ,
      ← comap_dual_eq_dual_contract_comap hNE (symPrepend_injective hk τ)]
    exact ⟨fun h ↦ by rw [← h, dual_dual], fun h ↦ by rw [h, dual_dual]⟩
  · refine forall₂_congr fun τ v ↦ ?_
    rw [← dual_loops, dual_isLoop_iff_isColoop]

/-- Matroid duality equivalence between `RRP` for `(N, M)` and `SPRankProp` for `(N✶, M✶)`. -/
theorem rrp_iff_dual_spRankProp [Finite V] {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) :
    RRP N M ↔ SPRankProp N✶ M✶ := by
  have hrM : M.rank + M✶.rank = Nat.card V := by
    simpa [hME, Set.ncard_univ] using M.rank_add_dual_rank
  have hrN : N.rank + N✶.rank = (Nat.card V + k - 1).choose k := by
    have hcard : N.E.ncard = (Nat.card V + k - 1).choose k := by
      rw [hNE, ← symOn_univ k, ncard_symOn, Set.ncard_univ]
    simpa [hcard] using N.rank_add_dual_rank
  have hle : M.rank ≤ Nat.card V := by omega
  have hdiff := binomDiff_add_choose (n := Nat.card V) (k := k) (r := M.rank) hle
  have hm_dual : M✶.rank = Nat.card V - M.rank := by omega
  simp only [RRP, SPRankProp, hm_dual]
  omega

/-- Matroid duality equivalence between `StrongRRP` for `(N, M)` and `StrongSPRankProp` for
`(N✶, M✶)`. -/
theorem strongRRP_iff_dual_strongSPRankProp [Finite V] {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hk : 1 ≤ k) :
    StrongRRP N M ↔ StrongSPRankProp N✶ M✶ hk := by
  have hN_card : (Set.univ : Set (Sym V k)).ncard = (Nat.card V + k - 1).choose k := by
    rw [← symOn_univ k, ncard_symOn, Set.ncard_univ]
  have hrM_sum : M.rank + M✶.rank = Nat.card V := by
    simpa [hME, Set.ncard_univ] using M.rank_add_dual_rank
  have hrN_sum : N.rank + N✶.rank = (Nat.card V + k - 1).choose k := by
    simpa [hNE, hN_card] using N.rank_add_dual_rank
  have hdual_rel : ∀ X : Set V,
      N✶.rk (symLift hk Xᶜ) + N.rank =
        N.rk (symOn X k) + ((Nat.card V + k - 1).choose k - (X.ncard + k - 1).choose k) ∧
      M✶.rk Xᶜ + M.rank = M.rk X + (Nat.card V - X.ncard) := by
    intro X
    have hXfin : X.Finite := Set.toFinite X
    have hXc_fin : Xᶜ.Finite := Set.toFinite Xᶜ
    have hXc_card : Xᶜ.ncard = Nat.card V - X.ncard := by
      have h := Set.ncard_union_eq disjoint_compl_right hXfin hXc_fin
      rw [Set.union_compl_self, Set.ncard_univ] at h
      omega
    have hM_dual := M.dual_rk_add_rank (X := Xᶜ) (hME ▸ subset_univ _)
    rw [hME, symOn_compl_inter_compl, compl_compl, hXc_card] at hM_dual
    have hlift_eq : symLift hk Xᶜ = N.E \ symOn X k := by
      rw [hNE, ← compl_eq_univ_sdiff, compl_symOn_eq_symLift_compl hk X]
    have hlift_card : (symLift hk Xᶜ).ncard =
        (Nat.card V + k - 1).choose k - (X.ncard + k - 1).choose k := by
      have hdisj : Disjoint (symOn X k) (symLift hk Xᶜ) := by
        simpa [compl_compl] using disjoint_symOn_compl_symLift hk Xᶜ
      have hunion : symOn X k ∪ symLift hk Xᶜ = Set.univ := by
        simpa [compl_compl] using symOn_compl_union_symLift hk Xᶜ
      have h := Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)
      rw [hunion, hN_card, ncard_symOn] at h
      omega
    have hN_dual := N.dual_rk_add_rank (X := symLift hk Xᶜ) (hNE ▸ subset_univ _)
    have hsdiff : N.E \ symLift hk Xᶜ = symOn X k := by
      rw [hlift_eq, sdiff_sdiff_cancel_left (hNE ▸ subset_univ _)]
    rw [hsdiff, hlift_card] at hN_dual
    exact ⟨hN_dual, hM_dual⟩
  have hbounds : ∀ X : Set V,
      X.ncard ≤ Nat.card V ∧ M.rank ≤ Nat.card V ∧ M.rk X ≤ X.ncard ∧
        X.ncard - M.rk X ≤ Nat.card V - M.rank := by
    intro X
    have hXfin : X.Finite := Set.toFinite X
    have hm1 : X.ncard ≤ Nat.card V := by
      simpa [Set.ncard_univ] using Set.ncard_le_ncard (subset_univ X) (Set.toFinite _)
    have hm2 : M.rank ≤ Nat.card V := by omega
    have hm3 : M.rk X ≤ X.ncard := M.rk_le_ncard hXfin
    have hm5 : X.ncard - M.rk X ≤ Nat.card V - M.rank := by
      have hsub := (hdual_rel X).2
      have hm_le : M✶.rk Xᶜ ≤ M✶.rank := M✶.rk_le_rank Xᶜ
      omega
    exact ⟨hm1, hm2, hm3, hm5⟩
  have hbinom_bound : ∀ X : Set V,
      X.ncard ≤ Nat.card V → M.rank ≤ Nat.card V → M.rk X ≤ X.ncard →
        X.ncard - M.rk X ≤ Nat.card V - M.rank →
        binomDiff (Nat.card V) k M.rank ≤
          (Nat.card V + k - 1).choose k - (X.ncard + k - 1).choose k +
            binomDiff X.ncard k (M.rk X) := by
    intro X hm1 hm2 hm3 hm5
    simp only [binomDiff_def]
    have hle_a : (X.ncard - M.rk X + k - 1).choose k ≤ (X.ncard + k - 1).choose k :=
      Nat.choose_le_choose k (by omega)
    have hle_b : (X.ncard - M.rk X + k - 1).choose k ≤ (Nat.card V - M.rank + k - 1).choose k :=
      Nat.choose_le_choose k (by omega)
    have hle_c : (Nat.card V - M.rank + k - 1).choose k ≤ (Nat.card V + k - 1).choose k :=
      Nat.choose_le_choose k (by omega)
    omega
  constructor
  · intro hS Y
    have hY := (hdual_rel Yᶜ).1
    have hMY := (hdual_rel Yᶜ).2
    rw [compl_compl] at hY hMY
    have hRRP : RRP N M := by
      have h := hS Set.univ
      rwa [symOn_univ, ← hNE, rk_ground, Set.ncard_univ, ← hME, rk_ground] at h
    have hSY := hS Yᶜ
    obtain ⟨hm1, hm2, hm3, hm5⟩ := hbounds Yᶜ
    have hbin := binomDiff_dual_sub (n := Nat.card V) (m := Yᶜ.ncard)
      (r := M.rank) (s := M.rk Yᶜ) (k := k) hm1 hm2 hm3 hm5
    have heq_M : Nat.card V - Yᶜ.ncard + M.rk Yᶜ - M.rank = M✶.rk Y := by omega
    have heq_rM : Nat.card V - M.rank = M✶.rank := by omega
    rw [heq_M, heq_rM] at hbin
    rw [hSY, hRRP] at hY
    have hle1 : (Yᶜ.ncard + k - 1).choose k ≤ (Nat.card V + k - 1).choose k :=
      Nat.choose_le_choose k (by omega)
    have hle2 := hbinom_bound Yᶜ hm1 hm2 hm3 hm5
    omega
  · intro hSS X
    have hlift_univ : symLift hk (Set.univ : Set V) = Set.univ := by
      rw [← compl_empty, ← compl_symOn_eq_symLift_compl hk (∅ : Set V), symOn_empty hk,
        compl_empty]
    have hSP : SPRankProp N✶ M✶ := by
      have h := hSS Set.univ
      have hNE' : N✶.E = Set.univ := dual_ground.trans hNE
      have hME' : M✶.E = Set.univ := dual_ground.trans hME
      rwa [hlift_univ, ← hNE', rk_ground, ← hME', rk_ground, binomDiff_self _ hk] at h
    have hRRP : RRP N M := (rrp_iff_dual_spRankProp hME hNE).mpr hSP
    have hSX := hSS Xᶜ
    have hNX := (hdual_rel X).1
    have hMX := (hdual_rel X).2
    obtain ⟨hm1, hm2, hm3, hm5⟩ := hbounds X
    have hbin := binomDiff_dual_sub (n := Nat.card V) (m := X.ncard)
      (r := M.rank) (s := M.rk X) (k := k) hm1 hm2 hm3 hm5
    have heq_M : Nat.card V - X.ncard + M.rk X - M.rank = M✶.rk Xᶜ := by omega
    have heq_rM : Nat.card V - M.rank = M✶.rank := by omega
    rw [heq_M, heq_rM] at hbin
    rw [hSX, hRRP] at hNX
    have hle1 : (X.ncard + k - 1).choose k ≤ (Nat.card V + k - 1).choose k :=
      Nat.choose_le_choose k (by omega)
    have hle2 := hbinom_bound X hm1 hm2 hm3 hm5
    omega

/-- Matroid duality equivalence between `ConingP` for `(N, M)` and `ClosureProp` for `(N✶, M✶)`. -/
theorem coningP_iff_dual_closureProp {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hk : 1 ≤ k) :
    ConingP N M hk ↔ ClosureProp N✶ M✶ hk := by
  classical
  have hM_equiv : ∀ X : Set V, ∀ v : V, v ∉ X →
      (v ∈ M.E \ M.closure X ↔ v ∈ M✶.closure (insert v X)ᶜ) := by
    intro X v hvX
    have hvE : v ∈ M.E := hME ▸ trivial
    have hcol : (M ↾ insert v X).IsColoop v ↔ v ∈ M✶.closure (insert v X)ᶜ :=
      restrict_isColoop_iff_mem_dual_closure hME (mem_insert v X)
    rw [restrict_isColoop_iff (hME ▸ subset_univ _), Set.insert_sdiff_self_of_notMem hvX] at hcol
    exact ⟨fun ⟨_, hcl⟩ ↦ hcol.mp ⟨hcl, mem_insert v X⟩, fun hmem ↦ ⟨hvE, (hcol.mpr hmem).1⟩⟩
  have hN_part : ∀ X : Set V, ∀ v : V, v ∉ X →
      (symOn (insert v X) k)ᶜ = symLift hk (insert v X)ᶜ := by
    intro X v _
    exact compl_symOn_eq_symLift_compl hk (insert v X)
  constructor
  · intro hCon Y s hs
    obtain ⟨v, hvs, hvcl⟩ := (mem_symLift hk).mp hs
    by_cases hvY : v ∈ Y
    · exact N✶.subset_closure (symLift hk Y) (dual_ground.trans hNE ▸ subset_univ _)
        ((mem_symLift hk).mpr ⟨v, hvs, hvY⟩)
    · let X : Set V := (insert v Y)ᶜ
      have hvX : v ∉ X := fun h ↦ h (mem_insert v Y)
      have hXc : (insert v X)ᶜ = Y := by
        ext u
        by_cases huv : u = v <;> simp [X, huv, hvY]
      have hv_ncl : v ∈ M.E \ M.closure X := (hM_equiv X v hvX).mpr (hXc ▸ hvcl)
      obtain ⟨τ, hτ, -⟩ := symPrepend_erase_eq hk hvs
      by_cases hτX : ∀ u ∈ τ, u ∈ insert v X
      · have hs_mem : s ∈ symMul (Nat.add_sub_cancel' hk) (symOne {v})
            (symOn (insert v X) (k - 1)) := by
          rw [symLift_singleton_eq_symMul hk v]
          exact ⟨τ, hτX, hτ⟩
        have hcol := hCon X v hv_ncl s hs_mem
        have hsR : s ∈ symOn (insert v X) k :=
          (symOn_insert_eq_union hk v X).symm ▸ Or.inr hs_mem
        have hmem := (restrict_isColoop_iff_mem_dual_closure hNE hsR).mp hcol
        rwa [hN_part X v hvX, hXc] at hmem
      · push Not at hτX
        obtain ⟨y, hyτ, hyX⟩ := hτX
        have hyY : y ∈ Y := by rwa [← hXc]
        have hys : y ∈ s := hτ ▸ (mem_symPrepend hk).mpr (Or.inr hyτ)
        exact N✶.subset_closure (symLift hk Y) (dual_ground.trans hNE ▸ subset_univ _)
          ((mem_symLift hk).mpr ⟨y, hys, hyY⟩)
  · intro hCl X v hv e he
    have hvX : v ∉ X := fun h ↦ hv.2 (M.mem_closure_of_mem' h hv.1)
    have hv_dual : v ∈ M✶.closure (insert v X)ᶜ := (hM_equiv X v hvX).mp hv
    have he_lift : e ∈ symLift hk (M✶.closure (insert v X)ᶜ) := by
      refine (mem_symLift hk).mpr ⟨v, ?_, hv_dual⟩
      rw [symLift_singleton_eq_symMul hk v] at he
      obtain ⟨τ, -, rfl⟩ := he
      exact (mem_symPrepend hk).mpr (Or.inl rfl)
    have he_cl := hCl (insert v X)ᶜ he_lift
    rw [← hN_part X v hvX] at he_cl
    have heR : e ∈ symOn (insert v X) k :=
      (symOn_insert_eq_union hk v X).symm ▸ Or.inr he
    exact (restrict_isColoop_iff_mem_dual_closure hNE heR).mpr he_cl

/-- Matroid duality equivalence between `CycP` for `(N, M)` and `FlatProp` for `(N✶, M✶)`. -/
theorem cycP_iff_dual_flatProp {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hk : 1 ≤ k) :
    CycP N M ↔ FlatProp N✶ M✶ hk := by
  constructor
  · intro hCyc F hF
    have hFc : M.IsCyclic Fᶜ := by
      have h := (isFlat_iff_compl_isCyclic_dual.mp hF).2
      rwa [dual_dual, dual_ground, hME, symOn_compl_inter_compl] at h
    have hNCyc := hCyc Fᶜ hFc
    rw [isFlat_iff_compl_isCyclic_dual, dual_dual, dual_ground, hNE,
      symOn_compl_inter_compl, ← symOn_compl_eq_compl_symLift hk F]
    exact ⟨subset_univ _, hNCyc⟩
  · intro hFlat X hX
    have hXc : M✶.IsFlat Xᶜ := by
      have h := (isCyclic_iff_compl_isFlat_dual.mp hX).2
      rwa [hME, symOn_compl_inter_compl] at h
    have hNFlat := hFlat Xᶜ hXc
    rw [isCyclic_iff_compl_isFlat_dual, hNE, symOn_compl_inter_compl,
      compl_symOn_eq_symLift_compl hk]
    exact ⟨subset_univ _, hNFlat⟩

/-- Matroid duality equivalence between `CoCP` for `(N, M)` and `CircuitMultilinearity` for
`(N✶, M✶)`. -/
theorem coCP_iff_dual_circuitMultilinearity {N : Matroid (Sym V k)} {M : Matroid V}
    (hk : 1 ≤ k) :
    CoCP N M hk ↔ CircuitMultilinearity N✶ M✶ hk := by
  refine and_congr ?_ ?_
  · rw [show M.E \ M.coloops = M✶.E \ M✶.loops by rw [dual_ground, dual_loops]]
  · refine forall₂_congr fun τ v ↦ ?_
    rw [← dual_loops, dual_isLoop_iff_isColoop]

private lemma strongOrderMultilinearity_dual_iff {N : Matroid (Sym V k)} {M : Matroid V}
    (hNE : N.E = Set.univ) (hk : 1 ≤ k) :
    StrongOrderMultilinearity N✶ M✶ hk ↔
      (∀ τ ∈ symOn (M.E \ M.coloops) (k - 1),
        M.StrongOrder ((N ／ (symSlice hk τ Set.univ)ᶜ).comap (symPrepend hk τ))) ∧
        WConingP N M hk := by
  refine and_congr ?_ ?_
  · rw [show M✶.E \ M✶.loops = M.E \ M.coloops by rw [dual_ground, dual_loops]]
    refine forall₂_congr fun τ _ ↦ ?_
    rw [dual_dual, ← range_symPrepend hk τ,
      comap_dual_eq_dual_contract_comap hNE (symPrepend_injective hk τ)]
  · constructor
    · intro h v hv τ
      have hv' : v ∈ M✶.loops := by rwa [dual_loops]
      exact dual_isLoop_iff_isColoop.mp (h τ v hv')
    · intro h τ v hv
      have hv' : v ∈ M.coloops := by rwa [← dual_loops]
      exact dual_isLoop_iff_isColoop.mpr (h v hv' τ)

/-- Matroid duality equivalence between `ExtP` for `(N, M)` and `StrongOrderMultilinearity` for
`(N✶, M✶)`. -/
theorem extP_iff_dual_strongOrderMultilinearity [Finite V] {N : Matroid (Sym V k)} {M : Matroid V}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hk : 1 ≤ k) :
    ExtP N M hk ↔ StrongOrderMultilinearity N✶ M✶ hk := by
  classical
  rw [strongOrderMultilinearity_dual_iff hNE hk]
  constructor
  · intro hExt
    refine ⟨fun τ _ ↦ ?_, hExt.wConingP hk hME hNE⟩
    let g := symPrepend hk τ
    let K : Set (Sym V k) := (symSlice hk τ Set.univ)ᶜ
    have hground : M.E = ((N ／ K).comap g).E := by
      rw [hME, comap_ground_eq, contract_ground, hNE, symOn_compl_inter_compl, compl_compl,
        ← range_symPrepend hk τ, preimage_range]
    refine strongOrder_def.mpr ⟨hground, fun F hF ↦ ?_⟩
    rw [isFlat_iff_closure_eq]
    refine Subset.antisymm (fun v hvcl ↦ ?_)
      (((N ／ K).comap g).subset_closure F (hground ▸ hF.subset_ground))
    rw [comap_closure_eq, mem_preimage, contract_closure_eq] at hvcl
    by_contra hvF
    obtain ⟨I, hI⟩ := N.exists_isBasis ((g '' F) ∪ K) (hNE ▸ subset_univ _)
    have hlink : symLinkOne hk τ I ⊆ F := by
      intro u hu
      have hmem : g u ∈ (g '' F) ∪ K := hI.subset hu
      rcases hmem with ⟨w, hwF, hwu⟩ | hK
      · exact (symPrepend_injective hk τ hwu) ▸ hwF
      · exfalso
        exact hK ⟨u, trivial, rfl⟩
    have hv_ncl : v ∈ M.E \ M.closure (symLinkOne hk τ I) := by
      refine ⟨hME ▸ trivial, fun hmem ↦ hvF ?_⟩
      have hsub := M.closure_mono hlink hmem
      rwa [hF.closure] at hsub
    have hins : N.Indep (insert (g v) I) := hExt I τ v hI.indep hv_ncl
    have hgv_mem : g v ∈ N.closure I := by
      rw [hI.closure_eq_closure]
      exact hvcl.1
    by_cases hgvI : g v ∈ I
    · exact hvF (hlink hgvI)
    · exact (hI.indep.notMem_closure_iff_of_notMem hgvI).mpr hins hgv_mem
  · rintro ⟨hStrong, hWCon⟩ I τ v hIind hv
    let g := symPrepend hk τ
    let K : Set (Sym V k) := (symSlice hk τ Set.univ)ᶜ
    by_cases hτ : τ ∈ symOn (M.E \ M.coloops) (k - 1)
    · have hS := hStrong τ hτ
      have hcl_sub : ((N ／ K).comap g).closure (symLinkOne hk τ I) ⊆
          M.closure (symLinkOne hk τ I) := (strongOrder_iff_closure.mp hS).2 _
      have hgv_notI : g v ∉ I := fun hmem ↦ hv.2 (M.mem_closure_of_mem' hmem hv.1)
      rw [← hIind.notMem_closure_iff_of_notMem hgv_notI]
      intro hmem
      have hclK : g v ∈ N.closure (I ∪ K) :=
        N.closure_mono subset_union_left hmem
      have hcon : g v ∈ (N ／ K).closure I := by
        rw [contract_closure_eq]
        exact ⟨hclK, fun h ↦ h ⟨v, trivial, rfl⟩⟩
      have hinter : I ∩ (N ／ K).E = g '' symLinkOne hk τ I := by
        rw [contract_ground, hNE, symOn_compl_inter_compl, compl_compl,
          ← symSlice_symLinkOne hk τ I]
        rfl
      rw [← (N ／ K).closure_inter_ground I, hinter] at hcon
      have hv_comap : v ∈ ((N ／ K).comap g).closure (symLinkOne hk τ I) := by
        rw [comap_closure_eq]
        exact hcon
      exact hv.2 (hcl_sub hv_comap)
    · have hex : ∃ u ∈ τ, u ∈ M.coloops := by
        by_contra hnone
        push Not at hnone
        exact hτ fun u hu ↦ ⟨hME ▸ trivial, hnone u hu⟩
      obtain ⟨u, huτ, hucol⟩ := hex
      have hu_mem : u ∈ g v := (mem_symPrepend hk).mpr (Or.inr huτ)
      obtain ⟨τ', hτ'eq, -⟩ := symPrepend_erase_eq hk hu_mem
      have hcol : N.IsColoop (g v) := hτ'eq ▸ hWCon u hucol τ'
      exact hcol.insert_indep_of_indep hIind

private lemma weakOrderMultilinearity_dual_iff {N : Matroid (Sym V k)} {M : Matroid V}
    (hNE : N.E = Set.univ) (hk : 1 ≤ k) :
    WeakOrderMultilinearity N✶ M✶ hk ↔
      (∀ τ ∈ symOn (M.E \ M.coloops) (k - 1),
        M.WeakOrder ((N ／ (symSlice hk τ Set.univ)ᶜ).comap (symPrepend hk τ))) ∧
        WConingP N M hk := by
  refine and_congr ?_ ?_
  · rw [show M✶.E \ M✶.loops = M.E \ M.coloops by rw [dual_ground, dual_loops]]
    refine forall₂_congr fun τ _ ↦ ?_
    rw [dual_dual, ← range_symPrepend hk τ,
      comap_dual_eq_dual_contract_comap hNE (symPrepend_injective hk τ)]
  · constructor
    · intro h v hv τ
      have hv' : v ∈ M✶.loops := by rwa [dual_loops]
      exact dual_isLoop_iff_isColoop.mp (h τ v hv')
    · intro h τ v hv
      have hv' : v ∈ M.coloops := by rwa [← dual_loops]
      exact dual_isLoop_iff_isColoop.mpr (h v hv' τ)

/-- Matroid duality equivalence between `ZeroExtP ∧ WConingP` for `(N, M)` and
`WeakOrderMultilinearity` for `(N✶, M✶)`. -/
theorem zeroExtP_and_wConingP_iff_dual_weakOrderMultilinearity {N : Matroid (Sym V k)}
    {M : Matroid V} (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (hk : 1 ≤ k) :
    ZeroExtP N M hk ∧ WConingP N M hk ↔ WeakOrderMultilinearity N✶ M✶ hk := by
  classical
  rw [weakOrderMultilinearity_dual_iff hNE hk]
  have hzero_iff : ZeroExtP N M hk ↔ ∀ τ : Sym V (k - 1),
      M.WeakOrder ((N ／ (symSlice hk τ Set.univ)ᶜ).comap (symPrepend hk τ)) := by
    constructor
    · intro hZero τ
      let g := symPrepend hk τ
      let K : Set (Sym V k) := (symSlice hk τ Set.univ)ᶜ
      have hground : M.E = ((N ／ K).comap g).E := by
        rw [hME, comap_ground_eq, contract_ground, hNE, symOn_compl_inter_compl, compl_compl,
          ← range_symPrepend hk τ, preimage_range]
      refine weakOrder_def.mpr ⟨hground, fun X hX ↦ ?_⟩
      rw [comap_indep_iff]
      refine ⟨?_, (symPrepend_injective hk τ).injOn⟩
      obtain ⟨B, hB⟩ := N.exists_isBasis K (hNE ▸ subset_univ _)
      have hlinkB : symLinkOne hk τ B = ∅ := by
        rw [symLinkOne_eq_empty_iff hk, Set.disjoint_left]
        intro e heB
        exact fun heS ↦ hB.subset heB heS
      have hind := hZero X B τ hX hB.indep hlinkB
      have hdisj : Disjoint K (g '' X) := by
        rw [Set.disjoint_left]
        rintro e heK ⟨u, -, rfl⟩
        exact heK ⟨u, trivial, rfl⟩
      rw [hB.contract_indep_iff]
      exact ⟨union_comm (g '' X) B ▸ hind, hdisj⟩
    · intro hW X I τ hX hI hlink
      let g := symPrepend hk τ
      let K : Set (Sym V k) := (symSlice hk τ Set.univ)ᶜ
      have hIK : I ⊆ K := by
        have hdisj := (symLinkOne_eq_empty_iff hk).mp hlink
        exact hdisj.subset_compl_right
      obtain ⟨B, hB, hIB⟩ := hI.subset_isBasis_of_subset hIK (hNE ▸ subset_univ _)
      have hind_c : ((N ／ K).comap g).Indep X := (hW τ).indep hX
      rw [comap_indep_iff] at hind_c
      have hind_union : N.Indep (g '' X ∪ B) := (hB.contract_indep_iff.mp hind_c.1).1
      exact hind_union.subset (union_subset_union_left _ hIB |>.trans (union_comm B _).subset)
  rw [hzero_iff]
  constructor
  · rintro ⟨hall, hw⟩
    exact ⟨fun τ _ ↦ hall τ, hw⟩
  · rintro ⟨hsub, hw⟩
    refine ⟨fun τ ↦ ?_, hw⟩
    by_cases hτ : τ ∈ symOn (M.E \ M.coloops) (k - 1)
    · exact hsub τ hτ
    · let g := symPrepend hk τ
      let K : Set (Sym V k) := (symSlice hk τ Set.univ)ᶜ
      have hground : M.E = ((N ／ K).comap g).E := by
        rw [hME, comap_ground_eq, contract_ground, hNE, symOn_compl_inter_compl, compl_compl,
          ← range_symPrepend hk τ, preimage_range]
      refine weakOrder_def.mpr ⟨hground, fun X hX ↦ ?_⟩
      rw [comap_indep_iff]
      refine ⟨?_, (symPrepend_injective hk τ).injOn⟩
      have hex : ∃ u ∈ τ, u ∈ M.coloops := by
        by_contra hnone
        push Not at hnone
        exact hτ fun u hu ↦ ⟨hME ▸ trivial, hnone u hu⟩
      obtain ⟨u, huτ, hucol⟩ := hex
      have hsub_col : g '' X ⊆ N.coloops := by
        rintro _ ⟨v, -, rfl⟩
        have hu_mem : u ∈ g v := (mem_symPrepend hk).mpr (Or.inr huτ)
        obtain ⟨τ', hτ'eq, -⟩ := symPrepend_erase_eq hk hu_mem
        exact hτ'eq ▸ hw u hucol τ'
      obtain ⟨B, hB⟩ := N.exists_isBasis K (hNE ▸ subset_univ _)
      have hdisj : Disjoint K (g '' X) := by
        rw [Set.disjoint_left]
        rintro e heK ⟨v, -, rfl⟩
        exact heK ⟨v, trivial, rfl⟩
      rw [hB.contract_indep_iff]
      exact ⟨union_comm (g '' X) B ▸
        (union_indep_iff_indep_of_subset_coloops hsub_col).mpr hB.indep, hdisj⟩

end DualityTable

section ImplicationChains

variable {V : Type*} {k : ℕ}

/-- Every `k`-th symmetric quasi-power satisfies `Multilinearity`. -/
theorem SymQPower.multilinearity {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k}
    (h : SymQPower N M hk) : Multilinearity N M hk := h.2

/-- For `k = 2`, `Multilinearity` implies `SymQPower`. -/
theorem multilinearity_symQPower_two {N : Matroid (Sym V 2)} {M : Matroid V}
    (h : Multilinearity N M (by omega)) : SymQPower N M (by omega) := by
  refine ⟨fun i hi1 hik α₁ hα₁ α₂ hα₂ ↦ ?_, h⟩
  have hi : i = 1 := by omega
  subst hi
  have hcomp : ∀ α : Sym V 1,
      N.comap (symConcat (Nat.add_sub_of_le (by omega : 1 ≤ 2)) α) =
        (N.comap (symPrepend (by omega : 1 ≤ 2) α)).comap Sym.oneEquiv.symm := by
    intro α
    have heq_apply : ∀ x, symConcat (Nat.add_sub_of_le (by omega : 1 ≤ 2)) α x =
        symPrepend (by omega : 1 ≤ 2) α (Sym.oneEquiv.symm x) := fun x ↦ Sym.ext <| by
      rw [symPrepend_eq_symConcat, coe_symConcat, coe_symConcat, Equiv.apply_symm_apply]
    have hgr : (N.comap (symConcat (Nat.add_sub_of_le (by omega : 1 ≤ 2)) α)).E =
        ((N.comap (symPrepend (by omega : 1 ≤ 2) α)).comap Sym.oneEquiv.symm).E := by
      ext x; simp [heq_apply x]
    refine ext_indep hgr fun I _ ↦ ?_
    simp only [comap_indep_iff]
    have himg : symConcat (Nat.add_sub_of_le (by omega : 1 ≤ 2)) α '' I =
        symPrepend (by omega : 1 ≤ 2) α '' (Sym.oneEquiv.symm '' I) := by
      ext y; simp only [mem_image]
      exact ⟨fun ⟨β, hβ, heq⟩ ↦ ⟨Sym.oneEquiv.symm β, ⟨β, hβ, rfl⟩, heq ▸ (heq_apply β).symm⟩,
        fun ⟨_, ⟨β, hβ, rfl⟩, heq⟩ ↦ ⟨β, hβ, heq ▸ heq_apply β⟩⟩
    have hinj1 : Injective (symConcat (Nat.add_sub_of_le (by omega : 1 ≤ 2)) α) :=
      fun _ _ hab ↦ (symConcat_inj_right _ α).mp hab
    rw [himg, and_iff_left hinj1.injOn, and_iff_left Sym.oneEquiv.symm.injective.injOn,
      and_iff_left (symPrepend_injective (by omega : 1 ≤ 2) α).injOn]
  rw [hcomp α₁, hcomp α₂, h.1 α₁ hα₁, h.1 α₂ hα₂]

/-- Every matroid satisfying `Multilinearity` satisfies `CircuitMultilinearity`. -/
theorem Multilinearity.circuitMultilinearity {N : Matroid (Sym V k)} {M : Matroid V}
    {hk : 1 ≤ k} (hNE : N.E = Set.univ) (h : Multilinearity N M hk) :
    CircuitMultilinearity N M hk := by
  refine ⟨fun τ hτ C hC ↦ ?_, h.2⟩
  have hcm : (N.comap (symPrepend hk τ)).IsCircuit C := (h.1 τ hτ).symm ▸ hC
  exact (comap_isCircuit_iff_of_inj hNE (symPrepend_injective hk τ)).mp hcm

/-- Every matroid satisfying `CircuitMultilinearity` satisfies `StrongOrderMultilinearity`. -/
theorem CircuitMultilinearity.strongOrderMultilinearity {N : Matroid (Sym V k)} {M : Matroid V}
    {hk : 1 ≤ k} (hME : M.E = Set.univ) (hNE : N.E = Set.univ)
    (h : CircuitMultilinearity N M hk) : StrongOrderMultilinearity N M hk := by
  refine ⟨fun τ hτ ↦ ?_, h.2⟩
  rw [strongOrder_dual_iff, strongOrder_iff_isCircuit]
  have hground : (N.comap (symPrepend hk τ)).E = M.E := by
    rw [comap_ground_eq, hNE, preimage_univ, hME]
  refine ⟨hground, fun C hC e heC ↦ ⟨C, Subset.rfl, ?_, heC⟩⟩
  exact (comap_isCircuit_iff_of_inj hNE (symPrepend_injective hk τ)).mpr (h.1 τ hτ C hC)

/-- Every matroid satisfying `StrongOrderMultilinearity` satisfies `WeakOrderMultilinearity`. -/
theorem StrongOrderMultilinearity.weakOrderMultilinearity {N : Matroid (Sym V k)} {M : Matroid V}
    {hk : 1 ≤ k} (h : StrongOrderMultilinearity N M hk) : WeakOrderMultilinearity N M hk :=
  ⟨fun τ hτ ↦ (h.1 τ hτ).weakOrder, h.2⟩

/-- Every matroid satisfying `DualSymQPower` satisfies `DualMultilinearity`. -/
theorem DualSymQPower.dualMultilinearity {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k}
    (h : DualSymQPower N M hk) : DualMultilinearity N M hk := h.2

/-- Every matroid satisfying `DualMultilinearity` satisfies `CoCP`. -/
theorem DualMultilinearity.coCP {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k}
    (hNE : N.E = Set.univ) (h : DualMultilinearity N M hk) : CoCP N M hk := by
  rw [coCP_iff_dual_circuitMultilinearity hk]
  exact ((dualMultilinearity_iff_dual hNE hk).mp h).circuitMultilinearity (dual_ground.trans hNE)

/-- Every matroid satisfying `CoCP` satisfies `ExtP`. -/
theorem CoCP.extP [Finite V] {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (h : CoCP N M hk) : ExtP N M hk := by
  rw [extP_iff_dual_strongOrderMultilinearity hME hNE hk]
  exact ((coCP_iff_dual_circuitMultilinearity hk).mp h).strongOrderMultilinearity
    (dual_ground.trans hME) (dual_ground.trans hNE)

/-- Every matroid satisfying `ExtP` satisfies `ZeroExtP`. -/
theorem ExtP.zeroExtP [Finite V] {N : Matroid (Sym V k)} {M : Matroid V} {hk : 1 ≤ k}
    (hME : M.E = Set.univ) (hNE : N.E = Set.univ) (h : ExtP N M hk) : ZeroExtP N M hk := by
  have hS : StrongOrderMultilinearity N✶ M✶ hk :=
    (extP_iff_dual_strongOrderMultilinearity hME hNE hk).mp h
  have hW : WeakOrderMultilinearity N✶ M✶ hk := hS.weakOrderMultilinearity
  exact ((zeroExtP_and_wConingP_iff_dual_weakOrderMultilinearity hME hNE hk).mpr hW).1

end ImplicationChains

section OrderEquivalences

/-- Proposition `prop:weak`: equivalent characterizations of the weak order on two matroids on a
finite ground set `V`, together with self-duality under equal rank. -/
theorem propWeak_tfae {V : Type*} [Finite V] {M₁ M₂ : Matroid V}
    (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ) :
    List.TFAE
      [ ∀ X : Set V, M₁.rk X ≤ M₂.rk X,
        ∀ I : Set V, M₁.Indep I → M₂.Indep I,
        ∀ C : Set V, M₂.IsCircuit C → ∃ C₀ ⊆ C, M₁.IsCircuit C₀ ] ∧
      (M₁.rank = M₂.rank → (M₁.WeakOrder M₂ ↔ M₁✶.WeakOrder M₂✶)) := by
  have hE : M₁.E = M₂.E := hE₁.trans hE₂.symm
  have _ : M₁.Finite := ⟨by rw [hE₁]; exact Set.finite_univ⟩
  have _ : M₂.Finite := ⟨by rw [hE₂]; exact Set.finite_univ⟩
  refine ⟨?_, fun hr ↦ (weakOrder_dual_iff_of_rank_eq hr).symm⟩
  have hw1 : M₁.WeakOrder M₂ ↔ ∀ X : Set V, M₁.rk X ≤ M₂.rk X :=
    weakOrder_iff_rk.trans (and_iff_right hE)
  have hw2 : M₁.WeakOrder M₂ ↔ ∀ I : Set V, M₁.Indep I → M₂.Indep I :=
    weakOrder_def.trans ⟨fun ⟨_, h⟩ I hI ↦ h hI, fun h ↦ ⟨hE, fun _ hI ↦ h _ hI⟩⟩
  have hw3 : M₁.WeakOrder M₂ ↔ ∀ C : Set V, M₂.IsCircuit C → ∃ C₀ ⊆ C, M₁.IsCircuit C₀ :=
    weakOrder_iff_isCircuit.trans (and_iff_right hE)
  tfae_have 1 ↔ 2 := hw1.symm.trans hw2
  tfae_have 2 ↔ 3 := hw2.symm.trans hw3
  tfae_finish

/-- Proposition `prop:strong`: equivalent characterizations of the strong order on two matroids on
a finite ground set `V`, together with equality under equal rank. -/
theorem propStrong_tfae {V : Type*} [Finite V] {M₁ M₂ : Matroid V}
    (hE₁ : M₁.E = Set.univ) (hE₂ : M₂.E = Set.univ) :
    List.TFAE
      [ ∀ ⦃X Y : Set V⦄, X ⊆ Y → M₁.rk Y - M₁.rk X ≤ M₂.rk Y - M₂.rk X,
        ∀ F : Set V, M₁.IsFlat F → M₂.IsFlat F,
        ∀ X : Set V, M₂.closure X ⊆ M₁.closure X,
        ∀ C : Set V, M₂.IsCircuit C →
          ∃ Cs : Set (Set V), (∀ C₀ ∈ Cs, M₁.IsCircuit C₀) ∧ C = ⋃₀ Cs,
        M₂✶.StrongOrder M₁✶ ] ∧
      (M₁.rank = M₂.rank → (M₁.StrongOrder M₂ ↔ M₁ = M₂)) := by
  have hE : M₁.E = M₂.E := hE₁.trans hE₂.symm
  have _ : M₁.Finite := ⟨by rw [hE₁]; exact Set.finite_univ⟩
  have _ : M₂.Finite := ⟨by rw [hE₂]; exact Set.finite_univ⟩
  refine ⟨?_, fun hr ↦ strongOrder_iff_eq_of_rank_eq hr⟩
  have hs1 : M₁.StrongOrder M₂ ↔
      ∀ ⦃X Y : Set V⦄, X ⊆ Y → M₁.rk Y - M₁.rk X ≤ M₂.rk Y - M₂.rk X :=
    strongOrder_iff_rk_sub.trans (and_iff_right hE)
  have hs2 : M₁.StrongOrder M₂ ↔ ∀ F : Set V, M₁.IsFlat F → M₂.IsFlat F :=
    strongOrder_def.trans ⟨fun ⟨_, h⟩ F hF ↦ h hF, fun h ↦ ⟨hE, fun _ hF ↦ h _ hF⟩⟩
  have hs3 : M₁.StrongOrder M₂ ↔ ∀ X : Set V, M₂.closure X ⊆ M₁.closure X :=
    strongOrder_iff_closure.trans (and_iff_right hE)
  have hs4 : M₁.StrongOrder M₂ ↔
      ∀ C : Set V, M₂.IsCircuit C →
        ∃ Cs : Set (Set V), (∀ C₀ ∈ Cs, M₁.IsCircuit C₀) ∧ C = ⋃₀ Cs :=
    strongOrder_iff_exists_sUnion_isCircuit.trans (and_iff_right hE)
  have hs5 : M₁.StrongOrder M₂ ↔ M₂✶.StrongOrder M₁✶ := strongOrder_dual_iff.symm
  tfae_have 1 ↔ 2 := hs1.symm.trans hs2
  tfae_have 2 ↔ 3 := hs2.symm.trans hs3
  tfae_have 2 ↔ 4 := hs2.symm.trans hs4
  tfae_have 2 ↔ 5 := hs2.symm.trans hs5
  tfae_finish

end OrderEquivalences

section IntendedDomainWitnesses

/-- The free matroid on `Sym V k` is a genuine `k`-th symmetric power of the free matroid on any
finite type `V` (`1 ≤ k`), witnessing joint inhabitation of all primal properties. -/
theorem freeOn_isSymPower (V : Type*) [Finite V] {k : ℕ} (hk : 1 ≤ k) :
    (freeOn (Set.univ : Set (Sym V k))).Finite ∧
      IsSymPower (freeOn (Set.univ : Set (Sym V k))) (freeOn (Set.univ : Set V)) hk := by
  refine ⟨⟨Set.toFinite _⟩, ⟨fun i _ _ α₁ α₂ _ _ ↦ ext_indep rfl fun I _ ↦ ?_,
      ⟨fun τ _ ↦ ext_indep rfl fun I _ ↦ ?_, fun τ v hv ↦ ?_⟩⟩, ?_⟩
  · simp [comap_indep_iff, (symConcat_injective_right _ _).injOn]
  · simp [comap_indep_iff, (symPrepend_injective hk τ).injOn]
  · simp at hv
  · rw [SPRankProp, rank_def, eRank_freeOn, ← Set.ncard_def, Set.ncard_univ,
      rank_def, eRank_freeOn, ← Set.ncard_def, Set.ncard_univ, Sym.natCard_sym_eq_choose]

/-- Separation check: on any nonempty type `V` and `k = 2`, the loopy matroid on `Sym V 2`
fails `Multilinearity` with respect to the free matroid on `V`. -/
theorem loopyOn_not_multilinearity (V : Type*) [Nonempty V] :
    ¬ Multilinearity (loopyOn (Set.univ : Set (Sym V 2)))
        (freeOn (Set.univ : Set V)) (by omega) := by
  intro ⟨hlin, _⟩
  obtain ⟨v⟩ := ‹Nonempty V›
  let τ : Sym V (2 - 1) := Sym.cast rfl (symSingleton v)
  have hv_mem : τ ∈
      symOn ((freeOn (Set.univ : Set V)).E \ (freeOn (Set.univ : Set V)).loops) (2 - 1) :=
    mem_symOn.mpr fun u _ ↦ ⟨mem_univ u, fun h ↦ by simp at h⟩
  have heq := hlin τ hv_mem
  have hind : (freeOn (Set.univ : Set V)).Indep {v} := by simp
  rw [← heq, comap_indep_iff] at hind
  simp at hind

end IntendedDomainWitnesses

end Papers.arxiv_2607_06228
