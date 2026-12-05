module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Arz, "Pathology-Free Real-Space
   Renormalization Group Theory on an Inverse Limit Space", arXiv:2609.18356 (v1),
   https://arxiv.org/abs/2609.18356. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Papers.arxiv_2609_18356.QuotientAndCumulants

/-!
# Infinite-Volume Spin Interactions and Inverse-Limit Embedding

This module formalizes infinite-volume multi-body spin interactions `Φ = {Φ_Γ : Ω_Γ → ℝ}`, the
Banach space `ℬ¹` of absolutely summable interactions, infinite-lattice covering towers
`(Λ_∞, (Λ_n)_{n ∈ ℕ})`, and the canonical inverse-limit embedding `Φ ↦ H^Φ ∈ 𝒱_∞` from
Section 2 and Section 2.1 of Fabio Arz, *Pathology-Free Real-Space Renormalization Group Theory
on an Inverse Limit Space* (`arXiv:2609.18356v1`, lines 473–485 & 755–797).

## Main declarations

* `Papers.arxiv_2609_18356.Interaction`, `Interaction.IsAbsSummable`,
  `Interaction.HasLinearDiamDecay`, `Interaction.IsZ2Invariant`: infinite-volume multi-body spin
  interactions on a lattice `V`, the `ℬ¹` norm `‖Φ‖_{ℬ¹} = ∑_{Γ ∋ x₀} ‖Φ_Γ‖_∞`, and the linear
  diameter-decay condition `∑_{Γ ∋ x₀} diam(Γ) · ‖Φ_Γ‖_∞ < ∞` (`Eq1`).
* `Papers.arxiv_2609_18356.InfiniteLatticeTower`: an inverse-limit RGT tower `(Λ_n)_{n ∈ ℕ}`
  covered by an infinite connected translation-transitive lattice `Λ_∞` via block-compatible
  graph coverings `π_{∞,n} : Λ_∞ → Λ_n` (`eq. 481`) with sub-volume boundary shell scaling.
* `Papers.arxiv_2609_18356.InfiniteLatticeTower.interactionHamiltonian`: canonical embedding
  `Φ ↦ H^Φ ∈ 𝒱_∞` via deck-transformation cosets `S_n` (`Proposition 2.8`, first claim).

## Source correspondence

* Section 2 (`eqs. 475–484`) and Section 2.1 (`eqs. 757–797`, first part of `Proposition 2.8`) in
  `main.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_18356

open Filter Topology Finset BigOperators Function
open scoped NNReal Graph

section Interactions

/-- An infinite-volume multi-body spin interaction `Φ = {Φ_Γ : Ω_Γ → ℝ : Γ ⊂ Λ_∞, |Γ| < ∞}`
with vanishing empty-set term `Φ_∅ = 0` (`Section 2.1`, eq. 757). -/
structure Interaction (V : Type*) where
  /-- Local potential `Φ_Γ : (Γ → Bool) → ℝ` on finite subsets `Γ ⊂ V`. -/
  potential : ∀ Γ : Finset V, (Γ → Bool) → ℝ
  /-- Empty-set normalization `Φ_∅ = 0`. -/
  potential_empty : ∀ σ : (∅ : Finset V) → Bool, potential ∅ σ = 0

namespace Interaction

attribute [local instance] Finset.fintypeCoeSort

variable {V : Type*}

instance instZero : Zero (Interaction V) where
  zero :=
    { potential := fun _ _ ↦ 0
      potential_empty := fun _ ↦ rfl }

instance instAdd : Add (Interaction V) where
  add Φ Ψ :=
    { potential := fun Γ σ ↦ Φ.potential Γ σ + Ψ.potential Γ σ
      potential_empty := fun σ ↦ by simp [Φ.potential_empty, Ψ.potential_empty] }

instance instSMul : SMul ℝ (Interaction V) where
  smul c Φ :=
    { potential := fun Γ σ ↦ c * Φ.potential Γ σ
      potential_empty := fun σ ↦ by simp [Φ.potential_empty] }

@[simp]
theorem zero_potential (Γ : Finset V) (σ : Γ → Bool) :
    (0 : Interaction V).potential Γ σ = 0 := by rfl

@[simp]
theorem add_potential (Φ Ψ : Interaction V) (Γ : Finset V) (σ : Γ → Bool) :
    (Φ + Ψ).potential Γ σ = Φ.potential Γ σ + Ψ.potential Γ σ := by rfl

@[simp]
theorem smul_potential (c : ℝ) (Φ : Interaction V) (Γ : Finset V) (σ : Γ → Bool) :
    (c • Φ).potential Γ σ = c * Φ.potential Γ σ := by rfl

/-- Single-site constant interaction assigning `c` to every singleton `{x}` (`|Γ| = 1`) and `0`
otherwise; shifting by `siteConst c` adds `|Λ_n| c` to `H_n^Φ` without altering DLR Gibbs
measures. -/
def siteConst (c : ℝ) : Interaction V where
  potential Γ _ := if Γ.card = 1 then c else 0
  potential_empty _ := by simp

@[simp]
theorem siteConst_potential (c : ℝ) (Γ : Finset V) (σ : Γ → Bool) :
    (siteConst c : Interaction V).potential Γ σ = if Γ.card = 1 then c else 0 := by rfl

variable (Φ : Interaction V)

/-- Uniform norm `‖Φ_Γ‖_∞ = sup_{σ ∈ Ω_Γ} |Φ_Γ(σ)|` (`Section 2.1`, eq. 761). -/
noncomputable def supNorm [DecidableEq V] (Γ : Finset V) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun σ : Γ → Bool ↦ |Φ.potential Γ σ|

theorem supNorm_def [DecidableEq V] (Γ : Finset V) :
    Φ.supNorm Γ =
      Finset.univ.sup' Finset.univ_nonempty fun σ : Γ → Bool ↦ |Φ.potential Γ σ| := by rfl

theorem supNorm_nonneg [DecidableEq V] (Γ : Finset V) : 0 ≤ Φ.supNorm Γ :=
  (abs_nonneg _).trans
    (Finset.le_sup' (fun σ : Γ → Bool ↦ |Φ.potential Γ σ|) (Finset.mem_univ (fun _ ↦ false)))

theorem abs_potential_le_supNorm [DecidableEq V] (Γ : Finset V) (σ : Γ → Bool) :
    |Φ.potential Γ σ| ≤ Φ.supNorm Γ :=
  Finset.le_sup' (fun τ : Γ → Bool ↦ |Φ.potential Γ τ|) (Finset.mem_univ σ)

theorem supNorm_le_iff [DecidableEq V] {Γ : Finset V} {M : ℝ} (_hM : 0 ≤ M) :
    Φ.supNorm Γ ≤ M ↔ ∀ σ : Γ → Bool, |Φ.potential Γ σ| ≤ M := by
  rw [supNorm_def, Finset.sup'_le_iff]
  exact ⟨fun h σ ↦ h σ (Finset.mem_univ σ), fun h σ _ ↦ h σ⟩

@[simp]
theorem supNorm_empty [DecidableEq V] : Φ.supNorm ∅ = 0 := by
  apply le_antisymm _ (Φ.supNorm_nonneg ∅)
  refine Finset.sup'_le _ _ fun σ _ ↦ ?_
  simp [Φ.potential_empty]

@[simp]
theorem supNorm_zero [DecidableEq V] (Γ : Finset V) :
    (0 : Interaction V).supNorm Γ = 0 := by
  apply le_antisymm _ (supNorm_nonneg 0 Γ)
  refine Finset.sup'_le _ _ fun _ _ ↦ ?_
  simp

theorem supNorm_siteConst [DecidableEq V] (c : ℝ) (Γ : Finset V) :
    (siteConst c : Interaction V).supNorm Γ = if Γ.card = 1 then |c| else 0 := by
  by_cases h1 : Γ.card = 1
  · simp only [h1, ↓reduceIte]
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun _ _ ↦ ?_
      simp [h1]
    · have hle := abs_potential_le_supNorm (siteConst c) Γ (fun _ ↦ false)
      simpa [h1] using hle
  · simp only [h1, ↓reduceIte]
    apply le_antisymm _ (supNorm_nonneg _ Γ)
    refine Finset.sup'_le _ _ fun _ _ ↦ ?_
    simp [h1]

theorem supNorm_add_le [DecidableEq V] (Ψ : Interaction V) (Γ : Finset V) :
    (Φ + Ψ).supNorm Γ ≤ Φ.supNorm Γ + Ψ.supNorm Γ := by
  refine Finset.sup'_le _ _ fun σ _ ↦ ?_
  exact (abs_add_le _ _).trans
    (add_le_add (Φ.abs_potential_le_supNorm Γ σ) (Ψ.abs_potential_le_supNorm Γ σ))

/-- Absolute summability `Φ ∈ ℬ¹`: `‖Φ‖_{ℬ¹} := ∑_{Γ ∋ x₀} ‖Φ_Γ‖_∞ < ∞` (`eq. 761`). -/
def IsAbsSummable [DecidableEq V] (x₀ : V) : Prop :=
  Summable fun Γ : {Γ : Finset V // x₀ ∈ Γ} ↦ Φ.supNorm Γ.1

theorem isAbsSummable_def [DecidableEq V] (x₀ : V) :
    Φ.IsAbsSummable x₀ = Summable fun Γ : {Γ : Finset V // x₀ ∈ Γ} ↦ Φ.supNorm Γ.1 := by rfl

theorem isAbsSummable_zero [DecidableEq V] (x₀ : V) : (0 : Interaction V).IsAbsSummable x₀ := by
  rw [isAbsSummable_def]
  simp only [supNorm_zero]
  exact summable_zero

theorem isAbsSummable_siteConst [DecidableEq V] (c : ℝ) (x₀ : V) :
    (siteConst c : Interaction V).IsAbsSummable x₀ := by
  rw [isAbsSummable_def]
  refine summable_of_ne_finset_zero (s := {⟨{x₀}, Finset.mem_singleton_self x₀⟩}) ?_
  intro Γ hΓ
  rw [supNorm_siteConst]
  have hne : Γ.1.card ≠ 1 := by
    intro hcard
    apply hΓ
    rw [Finset.mem_singleton]
    apply Subtype.ext
    obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
    have hx₀ : x₀ ∈ ({y} : Finset V) := hy ▸ Γ.2
    have hxy : y = x₀ := (Finset.mem_singleton.mp hx₀).symm
    exact hy.trans (congrArg (fun a : V ↦ ({a} : Finset V)) hxy)
  simp [hne]

theorem isAbsSummable_add [DecidableEq V] {Ψ : Interaction V} {x₀ : V}
    (hΦ : Φ.IsAbsSummable x₀) (hΨ : Ψ.IsAbsSummable x₀) :
    (Φ + Ψ).IsAbsSummable x₀ :=
  Summable.of_nonneg_of_le (fun Γ ↦ (Φ + Ψ).supNorm_nonneg Γ.1)
    (fun Γ ↦ Φ.supNorm_add_le Ψ Γ.1) (hΦ.add hΨ)

/-- Banach space norm `‖Φ‖_{ℬ¹} := ∑_{Γ ∋ x₀} ‖Φ_Γ‖_∞` (`Section 2.1`, eq. 761). -/
noncomputable def absSummableNorm [DecidableEq V] (x₀ : V) : ℝ :=
  ∑' Γ : {Γ : Finset V // x₀ ∈ Γ}, Φ.supNorm Γ.1

theorem absSummableNorm_def [DecidableEq V] (x₀ : V) :
    Φ.absSummableNorm x₀ = ∑' Γ : {Γ : Finset V // x₀ ∈ Γ}, Φ.supNorm Γ.1 := by rfl

theorem absSummableNorm_nonneg [DecidableEq V] (x₀ : V) : 0 ≤ Φ.absSummableNorm x₀ :=
  tsum_nonneg fun Γ ↦ Φ.supNorm_nonneg Γ.1

/-- Linear diameter-decay condition `∑_{Γ ∋ x₀} diam(Γ) · ‖Φ_Γ‖_∞ < ∞` (`Eq1`, eq. 772). -/
def HasLinearDiamDecay [DecidableEq V] (diam : Finset V → ℕ) (x₀ : V) : Prop :=
  Summable fun Γ : {Γ : Finset V // x₀ ∈ Γ} ↦
    (diam Γ.1 : ℝ) * Φ.supNorm Γ.1

theorem hasLinearDiamDecay_def [DecidableEq V] (diam : Finset V → ℕ) (x₀ : V) :
    Φ.HasLinearDiamDecay diam x₀ =
      Summable fun Γ : {Γ : Finset V // x₀ ∈ Γ} ↦ (diam Γ.1 : ℝ) * Φ.supNorm Γ.1 := by rfl

/-- `ℤ₂` spin-flip invariance `Φ_Γ(-σ_Γ) = Φ_Γ(σ_Γ)` (`Section 2.1`, line 763). -/
def IsZ2Invariant : Prop :=
  ∀ (Γ : Finset V) (σ : Γ → Bool), Φ.potential Γ (fun x ↦ !σ x) = Φ.potential Γ σ

theorem isZ2Invariant_def :
    Φ.IsZ2Invariant =
      (∀ (Γ : Finset V) (σ : Γ → Bool), Φ.potential Γ (fun x ↦ !σ x) = Φ.potential Γ σ) := by
  rfl

theorem isZ2Invariant_zero : (0 : Interaction V).IsZ2Invariant := fun _ _ ↦ rfl

theorem isZ2Invariant_siteConst (c : ℝ) : (siteConst c : Interaction V).IsZ2Invariant :=
  fun _ _ ↦ rfl

theorem isZ2Invariant_add {Ψ : Interaction V}
    (hΦ : Φ.IsZ2Invariant) (hΨ : Ψ.IsZ2Invariant) : (Φ + Ψ).IsZ2Invariant :=
  fun Γ σ ↦ by simp [hΦ Γ σ, hΨ Γ σ]

end Interaction

private theorem summable_finite_prod {α β : Type*} [Finite α] {f : α × β → ℝ}
    (hf : ∀ a : α, Summable fun b : β ↦ f (a, b)) : Summable f := by
  cases nonempty_fintype α
  have hnorm : Summable fun p : α × β ↦ ‖f p‖ :=
    (summable_prod_of_nonneg (fun p ↦ norm_nonneg (f p))).mpr
      ⟨fun a ↦ (hf a).norm, Summable.of_finite⟩
  exact hnorm.of_norm

/-- Deck-transformation equivalence relation on nonempty finite subsets of `V(GInf)`:
`A ~ B` iff `B = d(A)` for some `d ∈ 𝒟(π)`. -/
def deckRelFor {VInf EInf Vn En : Type*}
    {GInf : Graph VInf EInf} {Gn : Graph Vn En} (π : GraphHom GInf Gn)
    (A B : {S : Finset V(GInf) // S.Nonempty}) : Prop :=
  ∃ d : deckSubgroup π,
    B.1 = A.1.map d.1.toIso.vertexEquiv.toEmbedding

theorem deckRelFor_equivalence {VInf EInf Vn En : Type*}
    {GInf : Graph VInf EInf} {Gn : Graph Vn En} (π : GraphHom GInf Gn) :
    Equivalence (deckRelFor π) where
  refl A := ⟨1, Finset.ext fun x ↦ by
    rw [Finset.mem_map]
    refine ⟨fun hx ↦ ⟨x, hx, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · simp [GraphAut.one_toIso]
    · simp only [Equiv.toEmbedding_apply, Subgroup.coe_one, GraphAut.one_toIso,
        Graph.Iso.refl_vertexEquiv, Equiv.refl_apply] at hyx
      exact hyx ▸ hy⟩
  symm {A B} := by
    rintro ⟨d, hd⟩
    refine ⟨d⁻¹, Finset.ext fun x ↦ ?_⟩
    rw [Finset.mem_map]
    refine ⟨fun hx ↦ ?_, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · refine ⟨d.1.toIso.vertexEquiv x, ?_, ?_⟩
      · rw [hd, Finset.mem_map]
        exact ⟨x, hx, rfl⟩
      · simp only [Equiv.toEmbedding_apply, Subgroup.coe_inv, GraphAut.inv_toIso,
          Graph.Iso.symm_vertexEquiv]
        exact d.1.toIso.vertexEquiv.symm_apply_apply x
    · rw [hd, Finset.mem_map] at hy
      rcases hy with ⟨z, hz, hzy⟩
      simp only [Equiv.toEmbedding_apply] at hzy
      simp only [Equiv.toEmbedding_apply, Subgroup.coe_inv, GraphAut.inv_toIso,
        Graph.Iso.symm_vertexEquiv, ← hzy, Equiv.symm_apply_apply] at hyx
      exact hyx ▸ hz
  trans {A B C} := by
    rintro ⟨d₁, hd₁⟩ ⟨d₂, hd₂⟩
    refine ⟨d₂ * d₁, Finset.ext fun x ↦ ?_⟩
    rw [Finset.mem_map]
    refine ⟨fun hx ↦ ?_, fun ⟨z, hz, hzx⟩ ↦ ?_⟩
    · rw [hd₂, Finset.mem_map] at hx
      rcases hx with ⟨y, hy, hyx⟩
      rw [hd₁, Finset.mem_map] at hy
      rcases hy with ⟨z, hz, hzy⟩
      refine ⟨z, hz, ?_⟩
      simp only [Equiv.toEmbedding_apply, Subgroup.coe_mul, GraphAut.mul_toIso,
        Graph.Iso.trans_vertexEquiv, Equiv.trans_apply] at hyx hzy ⊢
      rw [hzy, hyx]
    · rw [hd₂, Finset.mem_map]
      refine ⟨d₁.1.toIso.vertexEquiv z, ?_, ?_⟩
      · rw [hd₁, Finset.mem_map]
        exact ⟨z, hz, rfl⟩
      · simp only [Equiv.toEmbedding_apply, Subgroup.coe_mul, GraphAut.mul_toIso,
          Graph.Iso.trans_vertexEquiv, Equiv.trans_apply] at hzx ⊢
        exact hzx

/-- Setoid of `𝒟(π)`-orbits of nonempty finite subsets of `V(GInf)`. -/
def deckSetoidFor {VInf EInf Vn En : Type*}
    {GInf : Graph VInf EInf} {Gn : Graph Vn En} (π : GraphHom GInf Gn) :
    Setoid {S : Finset V(GInf) // S.Nonempty} :=
  ⟨deckRelFor π, deckRelFor_equivalence π⟩

theorem deckRelFor_def {VInf EInf Vn En : Type*}
    {GInf : Graph VInf EInf} {Gn : Graph Vn En} (π : GraphHom GInf Gn)
    (A B : {S : Finset V(GInf) // S.Nonempty}) :
    deckRelFor π A B =
      (∃ d : deckSubgroup π, B.1 = A.1.map d.1.toIso.vertexEquiv.toEmbedding) := by rfl

theorem deckRelFor_iff {VInf EInf Vn En : Type*}
    {GInf : Graph VInf EInf} {Gn : Graph Vn En} (π : GraphHom GInf Gn)
    (A B : {S : Finset V(GInf) // S.Nonempty}) :
    deckRelFor π A B ↔
      ∃ d : deckSubgroup π, B.1 = A.1.map d.1.toIso.vertexEquiv.toEmbedding := by rfl

@[simp]
theorem deckSetoidFor_rel_iff {VInf EInf Vn En : Type*}
    {GInf : Graph VInf EInf} {Gn : Graph Vn En} (π : GraphHom GInf Gn)
    (A B : {S : Finset V(GInf) // S.Nonempty}) :
    (deckSetoidFor π).r A B ↔
      ∃ d : deckSubgroup π, B.1 = A.1.map d.1.toIso.vertexEquiv.toEmbedding := by rfl

theorem quotient_deckSetoidFor_eq_iff {VInf EInf Vn En : Type*}
    {GInf : Graph VInf EInf} {Gn : Graph Vn En} (π : GraphHom GInf Gn)
    (A B : {S : Finset V(GInf) // S.Nonempty}) :
    Quotient.mk (deckSetoidFor π) A = Quotient.mk (deckSetoidFor π) B ↔
      ∃ d : deckSubgroup π, B.1 = A.1.map d.1.toIso.vertexEquiv.toEmbedding := by
  exact Quotient.eq

/-- A covering RGT tower `(Λ_n)_{n ∈ ℕ}` covered by an infinite connected translation-transitive
lattice `Λ_∞` via block-compatible coverings `π_{∞,n} : Λ_∞ → Λ_n` (`Section 2`, eqs. 475–484)
with sub-volume boundary shell scaling (`Section 2.1`, lines 755–830). -/
structure InfiniteLatticeTower extends CoveringRGTTower where
  /-- Vertex carrier of the infinite lattice `Λ_∞`. -/
  InfVertex : Type*
  /-- Edge carrier of the infinite lattice `Λ_∞`. -/
  InfEdge : Type*
  /-- Infinite lattice multigraph `Λ_∞`. -/
  infGraph : Graph InfVertex InfEdge
  /-- Decidable equality on `InfVertex`. -/
  decEqInfVertex : DecidableEq InfVertex
  /-- Countability of `V(Λ_∞)`. -/
  countableInfVertex : Countable V(infGraph)
  /-- Connectedness of `Λ_∞`. -/
  infConnected : infGraph.Connected
  /-- Distinguished origin `0 ∈ V(Λ_∞)` (`eq. 761`). -/
  origin : V(infGraph)
  /-- Covering projections `π_{∞,n} : Λ_∞ → Λ_n`. -/
  infProj : ∀ n : ℕ, GraphHom infGraph (toCoveringRGTTower.graph n)
  /-- Each `π_{∞,n}` is a multigraph covering. -/
  covering_infProj : ∀ n : ℕ, GraphCovering (infProj n)
  /-- Projection compatibility `π_{n,m} ∘ π_{∞,n} = π_{∞,m}` for `m ≤ n` (`condition ii`). -/
  infProj_comp : ∀ {n m : ℕ} (h : m ≤ n),
    (toCoveringRGTTower.proj h).comp (infProj n) = infProj m
  /-- Infinite-lattice block decomposition `V(Λ_∞) × Fin b ≃ V(Λ_∞)` (`φ⁻¹(x') = B_{x'}`,
  eq. 475). -/
  infBlock : V(infGraph) × Fin toCoveringRGTTower.b ≃ V(infGraph)
  /-- Compatibility of `π_{∞,n}` with the block structure (`condition i`, eq. 481):
  `π_{∞,n+1}(infBlock(x, j)) = block_n(π_{∞,n}(x), j)`. -/
  infBlock_compat : ∀ (n : ℕ) (x : V(infGraph)) (j : Fin toCoveringRGTTower.b),
    (infProj (n + 1)).toVertex (infBlock (x, j)) =
      toCoveringRGTTower.block n ((infProj n).toVertex x, j)
  /-- Spatial symmetry/translation group `G_∞` of `Λ_∞` preserved by the RGT (`line 763`). -/
  InfSym : Type*
  /-- Group structure on `G_∞`. -/
  infSymGroup : Group InfSym
  /-- Action of `G_∞` on `V(Λ_∞)` by graph automorphisms. -/
  infSymAction : @MulAction InfSym V(infGraph) infSymGroup.toMonoid
  /-- Every `g ∈ G_∞` acts via a graph isomorphism of `Λ_∞`. -/
  infSym_isGraphIso : ∀ g : InfSym, ∃ φ : Graph.Iso infGraph infGraph,
    ∀ x : V(infGraph), φ.vertexEquiv x = (infSymAction.toSMul).smul g x
  /-- Vertex transitivity of `G_∞` on `V(Λ_∞)` (`lines 810 & 814`). -/
  infSym_transitive : ∀ x y : V(infGraph),
    ∃ g : InfSym, (infSymAction.toSMul).smul g x = y
  /-- Every deck transformation `d ∈ 𝒟(π_{∞,n})` lies in `G_∞`. -/
  deck_in_infSym : ∀ (n : ℕ) (d : deckSubgroup (infProj n)),
    ∃ g : InfSym, ∀ x : V(infGraph),
      Graph.Iso.vertexEquiv (GraphAut.toIso d.1) x = (infSymAction.toSMul).smul g x
  /-- Regularity of `π_{∞,n}`: `𝒟(π_{∞,n})` acts transitively on each vertex fiber. -/
  deck_fiber_transitive : ∀ (n : ℕ) (x y : V(infGraph)),
    (infProj n).toVertex x = (infProj n).toVertex y →
    ∃ d : deckSubgroup (infProj n), Graph.Iso.vertexEquiv (GraphAut.toIso d.1) x = y
  /-- Connected covering rigidity: a deck transformation of `π_{∞,n}` that preserves the
  `π_{∞,n+1}`-projection of one vertex belongs to `𝒟(π_{∞,n+1})`. -/
  deck_proj_succ_of_point : ∀ (n : ℕ) (d : deckSubgroup (infProj n)) (x₀ : V(infGraph)),
    (infProj (n + 1)).toVertex (Graph.Iso.vertexEquiv (GraphAut.toIso d.1) x₀) =
      (infProj (n + 1)).toVertex x₀ →
    d.1 ∈ deckSubgroup (infProj (n + 1))
  /-- Every finite-volume symmetry `s ∈ S_n` lifts along `π_{∞,n}` to `(g, flip) ∈ G_∞ × ℤ₂`
  with `g` normalizing `𝒟(π_{∞,n})` (`lines 490 & 786`, ensuring `H^Φ_n ∈ 𝒱_n` for
  `G_∞ × ℤ₂`-invariant interactions). -/
  sym_lifts_to_infSym : ∀ (n : ℕ) (s : toCoveringRGTTower.Sym n),
    ∃ (g : InfSym) (flip : Bool),
      (∀ (σ : SpinConfig (toCoveringRGTTower.VAt n)) (x : V(infGraph)),
        ((toCoveringRGTTower.symAction n).toSMul).smul s σ ((infProj n).toVertex x) =
          Bool.xor flip (σ ((infProj n).toVertex ((infSymAction.toSMul).smul g x)))) ∧
      (∀ d : deckSubgroup (infProj n), ∃ d' : deckSubgroup (infProj n),
        ∀ x : V(infGraph),
          (infSymAction.toSMul).smul g (Graph.Iso.vertexEquiv (GraphAut.toIso d.1) x) =
            Graph.Iso.vertexEquiv (GraphAut.toIso d'.1) ((infSymAction.toSMul).smul g x)) ∧
      (∀ d : deckSubgroup (infProj n), ∃ d' : deckSubgroup (infProj n),
        ∀ x : V(infGraph),
          (infSymAction.toSMul).smul g⁻¹ (Graph.Iso.vertexEquiv (GraphAut.toIso d.1) x) =
            Graph.Iso.vertexEquiv (GraphAut.toIso d'.1) ((infSymAction.toSMul).smul g⁻¹ x))
  /-- Index-`b^{n-m}` coset decomposition (`eqs. 790–793`): for `m ≤ n`, each `𝒟(π_{∞,m})`-orbit
  of nonempty finite subsets splits into `b^{n-m}` disjoint `𝒟(π_{∞,n})`-orbits. -/
  orbit_refinement_card : ∀ {n m : ℕ}, m ≤ n → ∀ (Γ : Finset V(infGraph)),
    Γ.Nonempty →
    Nat.card {O : Quotient (deckSetoidFor (infProj n)) //
      ∃ (A : {S : Finset V(infGraph) // S.Nonempty}) (d : deckSubgroup (infProj m)),
        Quotient.mk _ A = O ∧
        A.1 = Γ.map (Graph.Iso.vertexEquiv (GraphAut.toIso d.1)).toEmbedding} =
      toCoveringRGTTower.b ^ (n - m)
  /-- Sub-volume boundary shell scaling (`eq. 816`): for each level `n + 1`, piece `i`, and
  shell distance `r : ℕ`,
  `#{x ∈ V(Λ_n) : d_{Λ_{n+1}}(ι_i(x), ∂Q_i^{n+1}) = r} ≤ C_bnd · (b^{α_bnd})^{n+1}`
  with `0 ≤ α_bnd < 1`. -/
  boundary_shell_scaling : ∃ (C_bnd α_bnd : ℝ), 0 < C_bnd ∧ 0 ≤ α_bnd ∧ α_bnd < 1 ∧
    ∀ (n : ℕ) (i : Fin toCoveringRGTTower.b) (r : ℕ),
      (((Finset.univ.filter fun x : toCoveringRGTTower.VAt n ↦
          setDist (toCoveringRGTTower.graph (n + 1))
            ((toCoveringRGTTower.fundDomPartition n).pieceVertexEquiv (i, x)).1
            (vertexBoundary (toCoveringRGTTower.fundDom n i)
              (toCoveringRGTTower.graph (n + 1))) = r).card : ℝ)) ≤
        C_bnd * ((toCoveringRGTTower.b : ℝ) ^ α_bnd) ^ (n + 1)

namespace InfiniteLatticeTower

attribute [local instance] InfiniteLatticeTower.decEqInfVertex
attribute [local instance] InfiniteLatticeTower.countableInfVertex
attribute [local instance] InfiniteLatticeTower.infSymGroup
attribute [local instance] InfiniteLatticeTower.infSymAction
attribute [local instance] CoveringRGTTower.fintypeVertex
attribute [local instance] CoveringRGTTower.decEqVertex
attribute [local instance] CoveringRGTTower.symGroup
attribute [local instance] CoveringRGTTower.symAction
attribute [local instance] Finset.fintypeCoeSort

/-- Vertex type `V(Λ_∞)` of the infinite lattice. -/
abbrev VInf (L : InfiniteLatticeTower) : Type _ := V(L.infGraph)

theorem infSym_transitive_smul (L : InfiniteLatticeTower) (x y : L.VInf) :
    ∃ g : L.InfSym, g • x = y :=
  L.infSym_transitive x y

theorem deck_in_infSym_smul (L : InfiniteLatticeTower) (n : ℕ) (d : deckSubgroup (L.infProj n)) :
    ∃ g : L.InfSym, ∀ x : L.VInf, d.1.toIso.vertexEquiv x = g • x :=
  L.deck_in_infSym n d

/-- Infinite-lattice coarse-graining map `φ : V(Λ_∞) → V(Λ_∞)` (`eq. 475`). -/
noncomputable def infCoarseGrain (L : InfiniteLatticeTower) (u : L.VInf) : L.VInf :=
  (L.infBlock.symm u).1

theorem infCoarseGrain_def (L : InfiniteLatticeTower) (u : L.VInf) :
    L.infCoarseGrain u = (L.infBlock.symm u).1 := by rfl

/-- Finite-level coarse-graining map `φ_{n+1} : V(Λ_{n+1}) → V(Λ_n)` (`eq. 480`). -/
noncomputable def levelCoarseGrain (L : InfiniteLatticeTower) (n : ℕ)
    (u : L.toCoveringRGTTower.VAt (n + 1)) : L.toCoveringRGTTower.VAt n :=
  ((L.toCoveringRGTTower.block n).symm u).1

theorem levelCoarseGrain_def (L : InfiniteLatticeTower) (n : ℕ)
    (u : L.toCoveringRGTTower.VAt (n + 1)) :
    L.levelCoarseGrain n u = ((L.toCoveringRGTTower.block n).symm u).1 := by rfl

/-- Commutation `π_{∞,n} ∘ φ = φ_{n+1} ∘ π_{∞,n+1}` (`Section 2`, condition i, eq. 481). -/
theorem infProj_infCoarseGrain (L : InfiniteLatticeTower) (n : ℕ) (u : L.VInf) :
    (L.infProj n).toVertex (L.infCoarseGrain u) =
      L.levelCoarseGrain n ((L.infProj (n + 1)).toVertex u) := by
  obtain ⟨⟨x, j⟩, rfl⟩ := L.infBlock.surjective u
  dsimp [infCoarseGrain, levelCoarseGrain]
  rw [Equiv.symm_apply_apply, L.infBlock_compat n x j, Equiv.symm_apply_apply]

/-- Coset space `S_n = {Γ ⊂ Λ_∞ : 0 < |Γ| < ∞} / 𝒟(π_{∞,n})` (`Section 2.1`, eq. 778). -/
abbrev OrbitSet (L : InfiniteLatticeTower) (n : ℕ) : Type _ :=
  Quotient (deckSetoidFor (L.infProj n))

/-- Translate a finite vertex subset `Γ ⊂ V(Λ_∞)` by `g ∈ G_∞`. -/
def translateFinset (L : InfiniteLatticeTower) (g : L.InfSym) (Γ : Finset L.VInf) :
    Finset L.VInf :=
  Γ.map ⟨fun x ↦ g • x, MulAction.injective g⟩

theorem translateFinset_def (L : InfiniteLatticeTower) (g : L.InfSym) (Γ : Finset L.VInf) :
    L.translateFinset g Γ = Γ.map ⟨fun x ↦ g • x, MulAction.injective g⟩ := by rfl

theorem mem_translateFinset_iff (L : InfiniteLatticeTower) (g : L.InfSym) (Γ : Finset L.VInf)
    (y : L.VInf) :
    y ∈ L.translateFinset g Γ ↔ ∃ x ∈ Γ, g • x = y := by
  rw [translateFinset, Finset.mem_map]
  rfl

@[simp]
theorem card_translateFinset (L : InfiniteLatticeTower) (g : L.InfSym) (Γ : Finset L.VInf) :
    (L.translateFinset g Γ).card = Γ.card := by
  rw [translateFinset, Finset.card_map]

theorem translateFinset_nonempty (L : InfiniteLatticeTower) {g : L.InfSym}
    {Γ : Finset L.VInf} (hΓ : Γ.Nonempty) :
    (L.translateFinset g Γ).Nonempty :=
  hΓ.map

/-- Symmetry invariance of an infinite-volume interaction `Φ` under `G_∞ × ℤ₂`
(`Section 2.1`, lines 763–766). -/
def IsSymmetricInteraction (L : InfiniteLatticeTower) (Φ : Interaction L.VInf) : Prop :=
  Φ.IsZ2Invariant ∧
  ∀ (g : L.InfSym) (Γ : Finset L.VInf)
    (σ : L.translateFinset g Γ → Bool),
    Φ.potential (L.translateFinset g Γ) σ =
      Φ.potential Γ (fun x ↦ σ ⟨g • x, (L.mem_translateFinset_iff g Γ (g • x.1)).mpr
        ⟨x.1, x.2, rfl⟩⟩)

theorem isSymmetricInteraction_def (L : InfiniteLatticeTower) (Φ : Interaction L.VInf) :
    L.IsSymmetricInteraction Φ =
      (Φ.IsZ2Invariant ∧
        ∀ (g : L.InfSym) (Γ : Finset L.VInf) (σ : L.translateFinset g Γ → Bool),
          Φ.potential (L.translateFinset g Γ) σ =
            Φ.potential Γ (fun x ↦ σ ⟨g • x, (L.mem_translateFinset_iff g Γ (g • x.1)).mpr
              ⟨x.1, x.2, rfl⟩⟩)) := by rfl

theorem isSymmetricInteraction_iff (L : InfiniteLatticeTower) (Φ : Interaction L.VInf) :
    L.IsSymmetricInteraction Φ ↔
      Φ.IsZ2Invariant ∧
        ∀ (g : L.InfSym) (Γ : Finset L.VInf) (σ : L.translateFinset g Γ → Bool),
          Φ.potential (L.translateFinset g Γ) σ =
            Φ.potential Γ (fun x ↦ σ ⟨g • x, (L.mem_translateFinset_iff g Γ (g • x.1)).mpr
              ⟨x.1, x.2, rfl⟩⟩) := by rfl

theorem isSymmetricInteraction_zero (L : InfiniteLatticeTower) :
    L.IsSymmetricInteraction (0 : Interaction L.VInf) :=
  ⟨Interaction.isZ2Invariant_zero, fun _ _ _ ↦ rfl⟩

theorem isSymmetricInteraction_siteConst (L : InfiniteLatticeTower) (c : ℝ) :
    L.IsSymmetricInteraction (Interaction.siteConst c) :=
  ⟨Interaction.isZ2Invariant_siteConst c, fun _ Γ _ ↦ by simp⟩

theorem isSymmetricInteraction_add (L : InfiniteLatticeTower) {Φ Ψ : Interaction L.VInf}
    (hΦ : L.IsSymmetricInteraction Φ) (hΨ : L.IsSymmetricInteraction Ψ) :
    L.IsSymmetricInteraction (Φ + Ψ) :=
  ⟨Interaction.isZ2Invariant_add Φ hΦ.1 hΨ.1, fun g Γ σ ↦ by
    simp [hΦ.2 g Γ σ, hΨ.2 g Γ σ]⟩

theorem potential_translateFinset (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ : L.IsSymmetricInteraction Φ) (g : L.InfSym) (Γ : Finset L.VInf)
    (σ : L.translateFinset g Γ → Bool) :
    Φ.potential (L.translateFinset g Γ) σ =
      Φ.potential Γ (fun x ↦ σ ⟨g • x, (L.mem_translateFinset_iff g Γ (g • x.1)).mpr
        ⟨x.1, x.2, rfl⟩⟩) :=
  hΦ.2 g Γ σ

theorem supNorm_translateFinset (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ : L.IsSymmetricInteraction Φ) (g : L.InfSym) (Γ : Finset L.VInf) :
    Φ.supNorm (L.translateFinset g Γ) = Φ.supNorm Γ := by
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun σ _ ↦ ?_
    rw [L.potential_translateFinset hΦ g Γ σ]
    exact Φ.abs_potential_le_supNorm Γ _
  · refine Finset.sup'_le _ _ fun τ _ ↦ ?_
    let σ : L.translateFinset g Γ → Bool := fun y ↦
      τ ⟨g⁻¹ • y.1, by
        rcases (L.mem_translateFinset_iff g Γ y.1).mp y.2 with ⟨x, hx, hxy⟩
        rw [← hxy, inv_smul_smul]
        exact hx⟩
    have hpot : Φ.potential Γ τ = Φ.potential (L.translateFinset g Γ) σ := by
      rw [L.potential_translateFinset hΦ g Γ σ]
      congr 1
      ext x
      simp only [σ, inv_smul_smul]
    rw [hpot]
    exact Φ.abs_potential_le_supNorm (L.translateFinset g Γ) σ

/-- By `G_∞`-transitivity, `Φ.IsAbsSummable L.origin` implies `Φ.IsAbsSummable x` at every site
`x ∈ V(Λ_∞)` with the same norm `‖Φ‖_{ℬ¹}`. -/
theorem isAbsSummable_at_all_sites (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ) (x : L.VInf) :
    Φ.IsAbsSummable x ∧ Φ.absSummableNorm x = Φ.absSummableNorm L.origin := by
  obtain ⟨g, hg⟩ := L.infSym_transitive_smul L.origin x
  let e : {Γ : Finset L.VInf // L.origin ∈ Γ} ≃ {Γ : Finset L.VInf // x ∈ Γ} :=
    { toFun := fun Γ ↦ ⟨L.translateFinset g Γ.1,
        (L.mem_translateFinset_iff g Γ.1 x).mpr ⟨L.origin, Γ.2, hg⟩⟩
      invFun := fun Δ ↦ ⟨L.translateFinset g⁻¹ Δ.1,
        (L.mem_translateFinset_iff g⁻¹ Δ.1 L.origin).mpr
          ⟨x, Δ.2, by rw [← hg, inv_smul_smul]⟩⟩
      left_inv := fun Γ ↦ by
        apply Subtype.ext
        refine Finset.ext fun y ↦ ?_
        rw [L.mem_translateFinset_iff]
        refine ⟨?_, fun hy ↦ ⟨g • y, (L.mem_translateFinset_iff g Γ.1 _).mpr ⟨y, hy, rfl⟩,
          inv_smul_smul g y⟩⟩
        rintro ⟨w, hw, hwy⟩
        rcases (L.mem_translateFinset_iff g Γ.1 w).mp hw with ⟨z, hz, hzw⟩
        rw [← hwy, ← hzw, inv_smul_smul]
        exact hz
      right_inv := fun Δ ↦ by
        apply Subtype.ext
        refine Finset.ext fun y ↦ ?_
        rw [L.mem_translateFinset_iff]
        refine ⟨?_, fun hy ↦ ⟨g⁻¹ • y, (L.mem_translateFinset_iff g⁻¹ Δ.1 _).mpr ⟨y, hy, rfl⟩,
          smul_inv_smul g y⟩⟩
        rintro ⟨w, hw, hwy⟩
        rcases (L.mem_translateFinset_iff g⁻¹ Δ.1 w).mp hw with ⟨z, hz, hzw⟩
        rw [← hwy, ← hzw, smul_inv_smul]
        exact hz }
  have heq : ((fun Δ : {Γ : Finset L.VInf // x ∈ Γ} ↦ Φ.supNorm Δ.1) ∘ e) =
      fun Γ ↦ Φ.supNorm Γ.1 := by
    ext Γ
    exact L.supNorm_translateFinset hΦ_sym g Γ.1
  have hsum_x : Φ.IsAbsSummable x := by
    rw [Interaction.isAbsSummable_def]
    exact e.summable_iff.mp (by rw [heq]; exact hΦ_sum)
  refine ⟨hsum_x, ?_⟩
  rw [Interaction.absSummableNorm_def, ← e.tsum_eq]
  change (∑' Γ : {Γ : Finset L.VInf // L.origin ∈ Γ},
    ((fun Δ : {Γ : Finset L.VInf // x ∈ Γ} ↦ Φ.supNorm Δ.1) ∘ e) Γ) = _
  rw [heq, Interaction.absSummableNorm_def]

/-- Diameter `diam_{Λ_∞}(Γ)` of a finite vertex subset `Γ ⊂ V(Λ_∞)`. -/
noncomputable def subsetDiam (L : InfiniteLatticeTower) (Γ : Finset L.VInf) : ℕ :=
  graphDiam L.infGraph (Subtype.val '' (Γ : Set L.VInf))

theorem subsetDiam_def (L : InfiniteLatticeTower) (Γ : Finset L.VInf) :
    L.subsetDiam Γ = graphDiam L.infGraph (Subtype.val '' (Γ : Set L.VInf)) := by rfl

theorem subsetDiam_translateFinset (L : InfiniteLatticeTower) (g : L.InfSym) (Γ : Finset L.VInf) :
    L.subsetDiam (L.translateFinset g Γ) = L.subsetDiam Γ := by
  obtain ⟨φ, hφ⟩ := L.infSym_isGraphIso g
  have hset : (Subtype.val '' (L.translateFinset g Γ : Set L.VInf) : Set L.InfVertex) =
      (fun x : L.VInf ↦ (φ.vertexEquiv x).1) '' (Γ : Set L.VInf) := by
    ext x
    simp only [Set.mem_image, Finset.mem_coe, L.mem_translateFinset_iff]
    constructor
    · rintro ⟨w, ⟨y, hy, rfl⟩, rfl⟩
      refine ⟨y, hy, ?_⟩
      rw [hφ y]
      rfl
    · rintro ⟨y, hy, rfl⟩
      refine ⟨g • y, ⟨y, hy, rfl⟩, ?_⟩
      rw [hφ y]
      rfl
  rw [subsetDiam_def, subsetDiam_def]
  let S₁ := (Subtype.val '' (L.translateFinset g Γ : Set L.VInf) : Set L.InfVertex)
  let S₂ := (Subtype.val '' (Γ : Set L.VInf) : Set L.InfVertex)
  change sSup ((fun p : L.InfVertex × L.InfVertex ↦ graphDist L.infGraph p.1 p.2) '' (S₁ ×ˢ S₁)) =
    sSup ((fun p : L.InfVertex × L.InfVertex ↦ graphDist L.infGraph p.1 p.2) '' (S₂ ×ˢ S₂))
  congr 1
  ext r
  simp only [S₁, S₂, Set.mem_image, Set.mem_prod, hset, Finset.mem_coe]
  constructor
  · rintro ⟨⟨_, _⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
    exact ⟨(x.1, y.1), ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, (graphDist_iso_eq φ x y).symm⟩
  · rintro ⟨⟨_, _⟩, ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, rfl⟩
    exact ⟨((φ.vertexEquiv x).1, (φ.vertexEquiv y).1),
      ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩, graphDist_iso_eq φ x y⟩

/-- Well-defined uniform norm `‖Φ_Γ‖_∞` on cosets `[Γ] ∈ S_n`. -/
noncomputable def orbitSupNorm (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ : L.IsSymmetricInteraction Φ) (n : ℕ) : L.OrbitSet n → ℝ :=
  Quotient.lift (fun A ↦ Φ.supNorm A.1) fun A B ⟨d, hd⟩ ↦ by
    obtain ⟨g, hg⟩ := L.deck_in_infSym_smul n d
    have htr : B.1 = L.translateFinset g A.1 := Finset.ext fun x ↦ by
      rw [hd, Finset.mem_map, L.mem_translateFinset_iff]
      simp only [Equiv.toEmbedding_apply, hg]
    rw [htr, L.supNorm_translateFinset hΦ]

@[simp]
theorem orbitSupNorm_mk (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ : L.IsSymmetricInteraction Φ) (n : ℕ) (A : {S : Finset L.VInf // S.Nonempty}) :
    L.orbitSupNorm hΦ n (Quotient.mk _ A) = Φ.supNorm A.1 := by rfl

theorem orbitSupNorm_nonneg (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ : L.IsSymmetricInteraction Φ) (n : ℕ) (O : L.OrbitSet n) :
    0 ≤ L.orbitSupNorm hΦ n O := by
  induction O using Quotient.inductionOn with
  | h A => exact Φ.supNorm_nonneg A.1

/-- Pullback of a level-`n` spin configuration `σ : Ω_{Λ_n}` to a finite subset `Γ ⊂ V(Λ_∞)`. -/
def restrictPullback (L : InfiniteLatticeTower) (n : ℕ)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt n)) (Γ : Finset L.VInf) : Γ → Bool :=
  fun x ↦ σ ((L.infProj n).toVertex x.1)

@[simp]
theorem restrictPullback_apply (L : InfiniteLatticeTower) (n : ℕ)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt n)) (Γ : Finset L.VInf) (x : Γ) :
    L.restrictPullback n σ Γ x = σ ((L.infProj n).toVertex x.1) := by rfl

/-- Well-defined interaction energy `Φ_Γ(π_{∞,n}^* σ)` on cosets `[Γ] ∈ S_n`
(`Section 2.1`, eq. 780). -/
noncomputable def orbitEnergy (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ : L.IsSymmetricInteraction Φ) (n : ℕ)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt n)) : L.OrbitSet n → ℝ :=
  Quotient.lift (fun A ↦ Φ.potential A.1 (L.restrictPullback n σ A.1)) fun A B ⟨d, hd⟩ ↦ by
    obtain ⟨g, hg⟩ := L.deck_in_infSym_smul n d
    have htr : B.1 = L.translateFinset g A.1 := Finset.ext fun x ↦ by
      rw [hd, Finset.mem_map, L.mem_translateFinset_iff]
      simp only [Equiv.toEmbedding_apply, hg]
    have heq_pot : ∀ (Γ : Finset L.VInf),
        Φ.potential (L.translateFinset g Γ) (L.restrictPullback n σ (L.translateFinset g Γ)) =
          Φ.potential Γ (L.restrictPullback n σ Γ) := by
      intro Γ
      rw [L.potential_translateFinset hΦ g Γ _]
      congr 1
      ext x
      dsimp [restrictPullback]
      have hdeck : (L.infProj n).toVertex (g • x.1) = (L.infProj n).toVertex x.1 := by
        rw [← hg x.1]
        exact congrArg (fun φ ↦ φ.toVertex x.1) d.2
      rw [hdeck]
    calc Φ.potential A.1 (L.restrictPullback n σ A.1)
        = Φ.potential (L.translateFinset g A.1)
            (L.restrictPullback n σ (L.translateFinset g A.1)) := (heq_pot A.1).symm
      _ = Φ.potential B.1 (L.restrictPullback n σ B.1) := by
          generalize L.translateFinset g A.1 = C at htr ⊢
          subst htr
          rfl

@[simp]
theorem orbitEnergy_mk (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ : L.IsSymmetricInteraction Φ) (n : ℕ)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt n)) (A : {S : Finset L.VInf // S.Nonempty}) :
    L.orbitEnergy hΦ n σ (Quotient.mk _ A) = Φ.potential A.1 (L.restrictPullback n σ A.1) := by
  rfl

theorem abs_orbitEnergy_le_orbitSupNorm (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ : L.IsSymmetricInteraction Φ) (n : ℕ)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt n)) (O : L.OrbitSet n) :
    |L.orbitEnergy hΦ n σ O| ≤ L.orbitSupNorm hΦ n O := by
  induction O using Quotient.inductionOn with
  | h A => exact Φ.abs_potential_le_supNorm A.1 _

/-- Chosen preimage lift `x̃ ∈ V(Λ_∞)` of `x ∈ V(Λ_n)` under `π_{∞,n}`. -/
noncomputable def liftVertex (L : InfiniteLatticeTower) (n : ℕ)
    (x : L.toCoveringRGTTower.VAt n) : L.VInf :=
  ((L.covering_infProj n).surj_vertex x).choose

theorem infProj_liftVertex (L : InfiniteLatticeTower) (n : ℕ)
    (x : L.toCoveringRGTTower.VAt n) :
    (L.infProj n).toVertex (L.liftVertex n x) = x :=
  ((L.covering_infProj n).surj_vertex x).choose_spec

/-- Chosen symmetry `g_x ∈ G_∞` transporting `0` to `liftVertex n x`. -/
noncomputable def shiftToLift (L : InfiniteLatticeTower) (n : ℕ)
    (x : L.toCoveringRGTTower.VAt n) : L.InfSym :=
  (L.infSym_transitive_smul L.origin (L.liftVertex n x)).choose

theorem shiftToLift_origin (L : InfiniteLatticeTower) (n : ℕ)
    (x : L.toCoveringRGTTower.VAt n) :
    L.shiftToLift n x • L.origin = L.liftVertex n x :=
  (L.infSym_transitive_smul L.origin (L.liftVertex n x)).choose_spec

/-- Canonical surjection `V(Λ_n) × {Γ ⊂ Λ_∞ : 0 ∈ Γ} ↠ S_n` transporting rooted subsets to
`𝒟(π_{∞,n})`-orbits (`eqs. 784 & 812`). -/
noncomputable def rootedToOrbit (L : InfiniteLatticeTower) (n : ℕ)
    (p : L.toCoveringRGTTower.VAt n × {Γ : Finset L.VInf // L.origin ∈ Γ}) :
    L.OrbitSet n :=
  Quotient.mk _ ⟨L.translateFinset (L.shiftToLift n p.1) p.2.1,
    L.translateFinset_nonempty ⟨L.origin, p.2.2⟩⟩

theorem rootedToOrbit_surjective (L : InfiniteLatticeTower) (n : ℕ) :
    Surjective (L.rootedToOrbit n) := by
  intro O
  induction O using Quotient.inductionOn with
  | h A =>
    obtain ⟨y, hy⟩ := A.2
    let x := (L.infProj n).toVertex y
    obtain ⟨d, hd⟩ := L.deck_fiber_transitive n y (L.liftVertex n x)
      (L.infProj_liftVertex n x).symm
    obtain ⟨gd, hgd⟩ := L.deck_in_infSym_smul n d
    let g := (L.shiftToLift n x)⁻¹ * gd
    let Γ' : Finset L.VInf := L.translateFinset g A.1
    have h0 : L.origin ∈ Γ' := by
      rw [L.mem_translateFinset_iff]
      refine ⟨y, hy, ?_⟩
      dsimp [g]
      rw [mul_smul, ← hgd y, hd, ← L.shiftToLift_origin n x, inv_smul_smul]
    refine ⟨(x, ⟨Γ', h0⟩), Quotient.sound ⟨d⁻¹, Finset.ext fun z ↦ ?_⟩⟩
    rw [Finset.mem_map]
    refine ⟨fun hz ↦ ?_, fun ⟨u, hu, huz⟩ ↦ ?_⟩
    · refine ⟨L.shiftToLift n x • (g • z), ?_, ?_⟩
      · exact (L.mem_translateFinset_iff _ Γ' _).mpr
          ⟨g • z, (L.mem_translateFinset_iff g A.1 _).mpr ⟨z, hz, rfl⟩, rfl⟩
      · simp only [Equiv.toEmbedding_apply, Subgroup.coe_inv, GraphAut.inv_toIso,
          Graph.Iso.symm_vertexEquiv]
        have h1 : L.shiftToLift n x • (g • z) = gd • z := by
          dsimp [g]; rw [← mul_smul, mul_inv_cancel_left]
        rw [h1, ← hgd z]
        exact d.1.toIso.vertexEquiv.symm_apply_apply z
    · simp only [Equiv.toEmbedding_apply, Subgroup.coe_inv, GraphAut.inv_toIso,
        Graph.Iso.symm_vertexEquiv] at huz
      rcases (L.mem_translateFinset_iff _ Γ' u).mp hu with ⟨w, hw, hwu⟩
      rcases (L.mem_translateFinset_iff g A.1 w).mp hw with ⟨v, hv, hvw⟩
      have h1 : L.shiftToLift n x • (g • v) = gd • v := by
        dsimp [g]; rw [← mul_smul, mul_inv_cancel_left]
      have hu_eq : u = d.1.toIso.vertexEquiv v := by
        rw [← hwu, ← hvw, h1, ← hgd v]
      rw [hu_eq, Equiv.symm_apply_apply] at huz
      exact huz ▸ hv

/-- Summability of `‖Φ_Γ‖_∞` over `S_n` and bound `∑_{[Γ] ∈ S_n} ‖Φ_Γ‖_∞ ≤ |Λ_n| · ‖Φ‖_{ℬ¹}`
(`Section 2.1`, eq. 784). -/
theorem summable_orbitSupNorm (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ) (n : ℕ) :
    Summable (L.orbitSupNorm hΦ_sym n) ∧
      (∑' O : L.OrbitSet n, L.orbitSupNorm hΦ_sym n O) ≤
        (L.toCoveringRGTTower.vol n : ℝ) * Φ.absSummableNorm L.origin := by
  let fRoot : L.toCoveringRGTTower.VAt n × {Γ : Finset L.VInf // L.origin ∈ Γ} → ℝ :=
    fun p ↦ Φ.supNorm p.2.1
  have hfRoot_sum : Summable fRoot := summable_finite_prod fun _ ↦ hΦ_sum
  have hcomp_eq : ∀ p, L.orbitSupNorm hΦ_sym n (L.rootedToOrbit n p) = fRoot p := by
    intro p
    dsimp [rootedToOrbit, fRoot]
    exact L.supNorm_translateFinset hΦ_sym _ _
  let s : L.OrbitSet n → L.toCoveringRGTTower.VAt n × {Γ : Finset L.VInf // L.origin ∈ Γ} :=
    Function.surjInv (L.rootedToOrbit_surjective n)
  have hs_inj : Injective s := Function.injective_surjInv (L.rootedToOrbit_surjective n)
  have hs_eq : ∀ O : L.OrbitSet n, L.orbitSupNorm hΦ_sym n O = fRoot (s O) := by
    intro O
    rw [← hcomp_eq (s O), Function.surjInv_eq (L.rootedToOrbit_surjective n) O]
  have horb_sum : Summable (L.orbitSupNorm hΦ_sym n) := by
    rw [funext hs_eq]
    exact hfRoot_sum.comp_injective hs_inj
  refine ⟨horb_sum, ?_⟩
  have htsum_le : (∑' O : L.OrbitSet n, fRoot (s O)) ≤ ∑' p, fRoot p :=
    tsum_comp_le_tsum_of_inj hfRoot_sum (fun p ↦ Φ.supNorm_nonneg p.2.1) hs_inj
  rw [funext hs_eq]
  refine htsum_le.trans_eq ?_
  rw [hfRoot_sum.tsum_prod, tsum_fintype]
  simp [fRoot, Interaction.absSummableNorm_def, CoveringRGTTower.vol_def]

theorem summable_orbitEnergy (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ) (n : ℕ)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt n)) :
    Summable (L.orbitEnergy hΦ_sym n σ) := by
  refine Summable.of_norm_bounded (L.summable_orbitSupNorm hΦ_sum hΦ_sym n).1 fun O ↦ ?_
  rw [Real.norm_eq_abs]
  exact L.abs_orbitEnergy_le_orbitSupNorm hΦ_sym n σ O

/-- Finite-volume level-`n` Hamiltonian `H^Φ_n(σ) := ∑_{[Γ] ∈ S_n} Φ_Γ(π_{∞,n}^* σ)` induced by
an infinite-volume interaction `Φ` (`Section 2.1`, eq. 780). -/
noncomputable def interactionLevelHamiltonian (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sym : L.IsSymmetricInteraction Φ) (n : ℕ)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt n)) : ℝ :=
  ∑' O : L.OrbitSet n, L.orbitEnergy hΦ_sym n σ O

theorem interactionLevelHamiltonian_def (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sym : L.IsSymmetricInteraction Φ) (n : ℕ)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt n)) :
    L.interactionLevelHamiltonian hΦ_sym n σ =
      ∑' O : L.OrbitSet n, L.orbitEnergy hΦ_sym n σ O := by rfl

theorem interactionLevelHamiltonian_mem_levelSpace (L : InfiniteLatticeTower)
    {Φ : Interaction L.VInf} (hΦ_sym : L.IsSymmetricInteraction Φ) (n : ℕ) :
    L.interactionLevelHamiltonian hΦ_sym n ∈ L.toCoveringRGTTower.LevelSpace n := by
  intro s σ
  obtain ⟨g, flip, hσ, hnorm, hnorm_inv⟩ := L.sym_lifts_to_infSym n s
  let mapG : {S : Finset L.VInf // S.Nonempty} → {S : Finset L.VInf // S.Nonempty} :=
    fun A ↦ ⟨L.translateFinset g A.1, L.translateFinset_nonempty A.2⟩
  let mapGInv : {S : Finset L.VInf // S.Nonempty} → {S : Finset L.VInf // S.Nonempty} :=
    fun A ↦ ⟨L.translateFinset g⁻¹ A.1, L.translateFinset_nonempty A.2⟩
  let e : L.OrbitSet n ≃ L.OrbitSet n :=
    { toFun := Quotient.map mapG fun A B ⟨d, hd⟩ ↦ by
        obtain ⟨d', hd'⟩ := hnorm d
        refine ⟨d', Finset.ext fun x ↦ ?_⟩
        rw [L.mem_translateFinset_iff, Finset.mem_map]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw, hwx⟩
          rw [hd, Finset.mem_map] at hw
          rcases hw with ⟨u, hu, huw⟩
          refine ⟨g • u, (L.mem_translateFinset_iff g A.1 _).mpr ⟨u, hu, rfl⟩, ?_⟩
          simp only [Equiv.toEmbedding_apply] at huw ⊢
          rw [← hwx, ← huw]
          exact (hd' u).symm
        · rintro ⟨w, hw, hwx⟩
          rcases (L.mem_translateFinset_iff g A.1 w).mp hw with ⟨u, hu, huw⟩
          refine ⟨d.1.toIso.vertexEquiv u, ?_, ?_⟩
          · rw [hd, Finset.mem_map]
            exact ⟨u, hu, rfl⟩
          · simp only [Equiv.toEmbedding_apply] at hwx
            rw [← hwx, ← huw]
            exact hd' u
      invFun := Quotient.map mapGInv fun A B ⟨d, hd⟩ ↦ by
        obtain ⟨d', hd'⟩ := hnorm_inv d
        refine ⟨d', Finset.ext fun x ↦ ?_⟩
        rw [L.mem_translateFinset_iff, Finset.mem_map]
        refine ⟨?_, ?_⟩
        · rintro ⟨w, hw, hwx⟩
          rw [hd, Finset.mem_map] at hw
          rcases hw with ⟨u, hu, huw⟩
          refine ⟨g⁻¹ • u, (L.mem_translateFinset_iff g⁻¹ A.1 _).mpr ⟨u, hu, rfl⟩, ?_⟩
          simp only [Equiv.toEmbedding_apply] at huw ⊢
          rw [← hwx, ← huw]
          exact (hd' u).symm
        · rintro ⟨w, hw, hwx⟩
          rcases (L.mem_translateFinset_iff g⁻¹ A.1 w).mp hw with ⟨u, hu, huw⟩
          refine ⟨d.1.toIso.vertexEquiv u, ?_, ?_⟩
          · rw [hd, Finset.mem_map]
            exact ⟨u, hu, rfl⟩
          · simp only [Equiv.toEmbedding_apply] at hwx
            rw [← hwx, ← huw]
            exact hd' u
      left_inv := fun O ↦ by
        induction O using Quotient.inductionOn with
        | h A =>
          apply congrArg (Quotient.mk _)
          apply Subtype.ext
          refine Finset.ext fun x ↦ ?_
          rw [L.mem_translateFinset_iff]
          refine ⟨?_, fun hx ↦ ⟨g • x, (L.mem_translateFinset_iff g A.1 _).mpr ⟨x, hx, rfl⟩,
            inv_smul_smul g x⟩⟩
          rintro ⟨w, hw, hwx⟩
          rcases (L.mem_translateFinset_iff g A.1 w).mp hw with ⟨z, hz, hzw⟩
          rw [← hwx, ← hzw, inv_smul_smul]
          exact hz
      right_inv := fun O ↦ by
        induction O using Quotient.inductionOn with
        | h A =>
          apply congrArg (Quotient.mk _)
          apply Subtype.ext
          refine Finset.ext fun x ↦ ?_
          rw [L.mem_translateFinset_iff]
          refine ⟨?_, fun hx ↦ ⟨g⁻¹ • x, (L.mem_translateFinset_iff g⁻¹ A.1 _).mpr ⟨x, hx, rfl⟩,
            smul_inv_smul g x⟩⟩
          rintro ⟨w, hw, hwx⟩
          rcases (L.mem_translateFinset_iff g⁻¹ A.1 w).mp hw with ⟨z, hz, hzw⟩
          rw [← hwx, ← hzw, smul_inv_smul]
          exact hz }
  have he_energy : ∀ O : L.OrbitSet n,
      L.orbitEnergy hΦ_sym n (s • σ) O = L.orbitEnergy hΦ_sym n σ (e O) := by
    intro O
    induction O using Quotient.inductionOn with
    | h A =>
      change Φ.potential A.1 (L.restrictPullback n (s • σ) A.1) =
        Φ.potential (L.translateFinset g A.1) (L.restrictPullback n σ (L.translateFinset g A.1))
      rw [L.potential_translateFinset hΦ_sym g A.1 _]
      cases flip
      · congr 1
        ext x
        have h1 : (s • σ) ((L.infProj n).toVertex x.1) =
            Bool.xor false (σ ((L.infProj n).toVertex (g • x.1))) := hσ σ x.1
        simpa using h1
      · have hflip : L.restrictPullback n (s • σ) A.1 =
            fun x : A.1 ↦ !(σ ((L.infProj n).toVertex (g • x.1))) := by
          ext x
          have h1 : (s • σ) ((L.infProj n).toVertex x.1) =
              Bool.xor true (σ ((L.infProj n).toVertex (g • x.1))) := hσ σ x.1
          simpa using h1
        rw [hflip, hΦ_sym.1 A.1]
        rfl
  rw [interactionLevelHamiltonian_def, interactionLevelHamiltonian_def]
  simp_rw [he_energy]
  exact e.tsum_eq (L.orbitEnergy hΦ_sym n σ)

/-- Canonical projection `S_n → S_m` (`m ≤ n`) induced by `𝒟(π_{∞,n}) ≤ 𝒟(π_{∞,m})`. -/
def orbitProj (L : InfiniteLatticeTower) {n m : ℕ} (hmn : m ≤ n) :
    L.OrbitSet n → L.OrbitSet m :=
  Quotient.map id fun A B ⟨d, hd⟩ ↦ by
    let d' : deckSubgroup (L.infProj m) :=
      ⟨d.1, by
        change (L.infProj m).comp (isoToGraphHom d.1.toIso) = L.infProj m
        rw [← L.infProj_comp hmn, GraphHom.comp_assoc, d.2]⟩
    exact ⟨d', hd⟩

@[simp]
theorem orbitProj_mk (L : InfiniteLatticeTower) {n m : ℕ} (hmn : m ≤ n)
    (A : {S : Finset L.VInf // S.Nonempty}) :
    L.orbitProj hmn (Quotient.mk _ A) = Quotient.mk _ A := by rfl

theorem orbitProj_surjective (L : InfiniteLatticeTower) {n m : ℕ} (hmn : m ≤ n) :
    Surjective (L.orbitProj hmn) := by
  intro O
  induction O using Quotient.inductionOn with
  | h A => exact ⟨Quotient.mk _ A, rfl⟩

theorem orbitEnergy_pullbackConfig (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sym : L.IsSymmetricInteraction Φ) {n m : ℕ} (hmn : m ≤ n)
    (σ : SpinConfig (L.toCoveringRGTTower.VAt m)) (O : L.OrbitSet n) :
    L.orbitEnergy hΦ_sym n (L.toCoveringRGTTower.pullbackConfig hmn σ) O =
      L.orbitEnergy hΦ_sym m σ (L.orbitProj hmn O) := by
  induction O using Quotient.inductionOn with
  | h A =>
    change Φ.potential A.1 (L.restrictPullback n (L.toCoveringRGTTower.pullbackConfig hmn σ) A.1) =
      Φ.potential A.1 (L.restrictPullback m σ A.1)
    congr 1
    ext x
    simp only [restrictPullback_apply, CoveringRGTTower.pullbackConfig_apply]
    rw [← L.infProj_comp hmn]
    rfl

theorem orbitProj_fiber_card (L : InfiniteLatticeTower) {n m : ℕ} (hmn : m ≤ n)
    (O₀ : L.OrbitSet m) :
    Nat.card {O : L.OrbitSet n // L.orbitProj hmn O = O₀} =
      L.toCoveringRGTTower.b ^ (n - m) := by
  induction O₀ using Quotient.inductionOn with
  | h Γ =>
    have heq_sub :
        {O : L.OrbitSet n // L.orbitProj hmn O = Quotient.mk _ Γ} =
        {O : Quotient (deckSetoidFor (L.infProj n)) //
          ∃ (A : {S : Finset L.VInf // S.Nonempty}) (d : deckSubgroup (L.infProj m)),
            Quotient.mk _ A = O ∧
            A.1 = Γ.1.map (Graph.Iso.vertexEquiv (GraphAut.toIso d.1)).toEmbedding} := by
      congr 1
      ext O
      dsimp only [orbitProj]
      induction O using Quotient.inductionOn with
      | h A =>
        dsimp only [Quotient.map_mk, id_eq]
        rw [Quotient.eq]
        constructor
        · intro hrel
          rcases (deckRelFor_equivalence (L.infProj m)).symm hrel with ⟨d', hd'⟩
          exact ⟨A, d', rfl, hd'⟩
        · rintro ⟨B, d, hBA, hBΓ⟩
          rcases Quotient.exact hBA with ⟨dn, hdn⟩
          let dm : deckSubgroup (L.infProj m) :=
            ⟨dn.1, by
              change (L.infProj m).comp (isoToGraphHom dn.1.toIso) = L.infProj m
              rw [← L.infProj_comp hmn, GraphHom.comp_assoc, dn.2]⟩
          have hΓB : deckRelFor (L.infProj m) Γ B := ⟨d, hBΓ⟩
          have hBA_m : deckRelFor (L.infProj m) B A := ⟨dm, hdn⟩
          exact (deckRelFor_equivalence (L.infProj m)).symm
            ((deckRelFor_equivalence (L.infProj m)).trans hΓB hBA_m)
    rw [heq_sub]
    exact L.orbit_refinement_card hmn Γ.1 Γ.2

/-- Inverse-limit compatibility `ω_{n,m} H^Φ_n = H^Φ_m` (`Section 2.1`, eq. 796), establishing
`H^Φ ∈ 𝒱_∞`. -/
theorem normProj_interactionLevelHamiltonian (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    {n m : ℕ} (hmn : m ≤ n) :
    L.toCoveringRGTTower.normProj hmn (L.interactionLevelHamiltonian hΦ_sym n) =
      L.interactionLevelHamiltonian hΦ_sym m := by
  ext σ
  rw [CoveringRGTTower.normProj_apply, interactionLevelHamiltonian_def,
    interactionLevelHamiltonian_def]
  simp_rw [L.orbitEnergy_pullbackConfig hΦ_sym hmn σ]
  let gProj := L.orbitProj hmn
  have hsum_proj : Summable fun O : L.OrbitSet n ↦
      L.orbitEnergy hΦ_sym m σ (gProj O) := by
    refine Summable.of_norm_bounded (L.summable_orbitSupNorm hΦ_sum hΦ_sym n).1 fun O ↦ ?_
    rw [Real.norm_eq_abs]
    have hnorm_eq : L.orbitSupNorm hΦ_sym m (gProj O) = L.orbitSupNorm hΦ_sym n O := by
      induction O using Quotient.inductionOn with
      | h A => rfl
    rw [← hnorm_eq]
    exact L.abs_orbitEnergy_le_orbitSupNorm hΦ_sym m σ (gProj O)
  let eFib := Equiv.sigmaFiberEquiv gProj
  have hsum_sig : Summable fun p : (O₀ : L.OrbitSet m) × {O : L.OrbitSet n // gProj O = O₀} ↦
      L.orbitEnergy hΦ_sym m σ (gProj p.2.1) :=
    eFib.summable_iff.mpr hsum_proj
  have heFib_eq :
      (fun c : (O₀ : L.OrbitSet m) × {O : L.OrbitSet n // gProj O = O₀} ↦
        L.orbitEnergy hΦ_sym m σ (L.orbitProj hmn (eFib c))) =
      fun c ↦ L.orbitEnergy hΦ_sym m σ (gProj c.2.1) := rfl
  rw [← eFib.tsum_eq, heFib_eq, hsum_sig.tsum_sigma]
  have hfib : ∀ O₀ : L.OrbitSet m,
      (∑' O : {O : L.OrbitSet n // gProj O = O₀},
        L.orbitEnergy hΦ_sym m σ (gProj O.1)) =
      ((L.toCoveringRGTTower.b : ℝ) ^ (n - m)) * L.orbitEnergy hΦ_sym m σ O₀ := by
    intro O₀
    have hconst : ∀ O : {O : L.OrbitSet n // gProj O = O₀},
        L.orbitEnergy hΦ_sym m σ (gProj O.1) = L.orbitEnergy hΦ_sym m σ O₀ :=
      fun O ↦ congrArg _ O.2
    simp_rw [hconst]
    have hfin : Finite {O : L.OrbitSet n // gProj O = O₀} := by
      refine Nat.finite_of_card_ne_zero ?_
      rw [L.orbitProj_fiber_card hmn O₀]
      exact pow_ne_zero _ L.toCoveringRGTTower.b_pos.ne'
    have _ : Fintype {O : L.OrbitSet n // gProj O = O₀} := Fintype.ofFinite _
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      L.orbitProj_fiber_card hmn O₀, nsmul_eq_mul, Nat.cast_pow]
  simp_rw [hfib, tsum_mul_left]
  exact inv_mul_cancel_left₀ (pow_ne_zero _ L.toCoveringRGTTower.b_cast_ne_zero) _

/-- The inverse-limit Hamiltonian `H^Φ ∈ 𝒱_∞` associated to an absolutely summable symmetric
infinite-volume interaction `Φ` (`Section 2.1`, Proposition 2.8, first claim). -/
noncomputable def interactionHamiltonian (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ) :
    L.toCoveringRGTTower.InverseLimitSpace where
  level n := L.interactionLevelHamiltonian hΦ_sym n
  mem_level n := L.interactionLevelHamiltonian_mem_levelSpace hΦ_sym n
  proj_compat hmn := L.normProj_interactionLevelHamiltonian hΦ_sum hΦ_sym hmn

@[simp]
theorem interactionHamiltonian_level (L : InfiniteLatticeTower) {Φ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ) (n : ℕ) :
    (L.interactionHamiltonian hΦ_sum hΦ_sym).level n =
      L.interactionLevelHamiltonian hΦ_sym n := by rfl

@[simp]
theorem interactionHamiltonian_zero (L : InfiniteLatticeTower) :
    L.interactionHamiltonian (Interaction.isAbsSummable_zero L.origin)
      L.isSymmetricInteraction_zero = 0 := by
  ext n σ
  rw [interactionHamiltonian_level, interactionLevelHamiltonian_def]
  have hzero : L.orbitEnergy L.isSymmetricInteraction_zero n σ = 0 := by
    ext O
    induction O using Quotient.inductionOn with
    | h A => rfl
  simp [hzero]

theorem interactionHamiltonian_add (L : InfiniteLatticeTower) {Φ Ψ : Interaction L.VInf}
    (hΦ_sum : Φ.IsAbsSummable L.origin) (hΦ_sym : L.IsSymmetricInteraction Φ)
    (hΨ_sum : Ψ.IsAbsSummable L.origin) (hΨ_sym : L.IsSymmetricInteraction Ψ) :
    L.interactionHamiltonian (Φ.isAbsSummable_add hΦ_sum hΨ_sum)
      (L.isSymmetricInteraction_add hΦ_sym hΨ_sym) =
      L.interactionHamiltonian hΦ_sum hΦ_sym + L.interactionHamiltonian hΨ_sum hΨ_sym := by
  ext n σ
  change L.interactionLevelHamiltonian (L.isSymmetricInteraction_add hΦ_sym hΨ_sym) n σ =
    L.interactionLevelHamiltonian hΦ_sym n σ + L.interactionLevelHamiltonian hΨ_sym n σ
  rw [interactionLevelHamiltonian_def, interactionLevelHamiltonian_def,
    interactionLevelHamiltonian_def]
  have hadd : L.orbitEnergy (L.isSymmetricInteraction_add hΦ_sym hΨ_sym) n σ =
      fun O ↦ L.orbitEnergy hΦ_sym n σ O + L.orbitEnergy hΨ_sym n σ O := by
    ext O
    induction O using Quotient.inductionOn with
    | h A => rfl
  rw [hadd, (L.summable_orbitEnergy hΦ_sum hΦ_sym n σ).tsum_add
    (L.summable_orbitEnergy hΨ_sum hΨ_sym n σ)]

/-- Singleton orbits in `S_n` are in bijection with `V(Λ_n)`, so `H^{siteConst c} = constDensity c`
in `𝒱_∞`. -/
theorem interactionHamiltonian_siteConst (L : InfiniteLatticeTower) (c : ℝ) :
    L.interactionHamiltonian (Interaction.isAbsSummable_siteConst c L.origin)
      (L.isSymmetricInteraction_siteConst c) =
      L.toCoveringRGTTower.constDensity c := by
  classical
  ext n σ
  rw [interactionHamiltonian_level, interactionLevelHamiltonian_def,
    CoveringRGTTower.constDensity_level]
  let singMap : L.toCoveringRGTTower.VAt n → L.OrbitSet n := fun x ↦
    Quotient.mk _ ⟨{L.liftVertex n x}, Finset.singleton_nonempty _⟩
  have hsing_inj : Injective singMap := by
    intro x₁ x₂ h
    rcases Quotient.exact h with ⟨d, hd⟩
    have hmem : L.liftVertex n x₂ ∈
        ({L.liftVertex n x₁} : Finset L.VInf).map d.1.toIso.vertexEquiv.toEmbedding := by
      rw [← hd]; exact Finset.mem_singleton_self _
    rw [Finset.mem_map] at hmem
    rcases hmem with ⟨u, hu, hux⟩
    rw [Finset.mem_singleton.mp hu] at hux
    simp only [Equiv.toEmbedding_apply] at hux
    have hdeck := congrArg (fun φ ↦ φ.toVertex (L.liftVertex n x₁)) d.2
    change (L.infProj n).toVertex (d.1.toIso.vertexEquiv (L.liftVertex n x₁)) =
      (L.infProj n).toVertex (L.liftVertex n x₁) at hdeck
    rw [hux, L.infProj_liftVertex, L.infProj_liftVertex] at hdeck
    exact hdeck.symm
  have hsupp : ∀ O : L.OrbitSet n,
      O ∉ Finset.univ.image singMap →
        L.orbitEnergy (L.isSymmetricInteraction_siteConst c) n σ O = 0 := by
    intro O hO
    induction O using Quotient.inductionOn with
    | h A =>
      rw [orbitEnergy_mk, Interaction.siteConst_potential]
      have hne : A.1.card ≠ 1 := by
        intro hcard
        apply hO
        obtain ⟨y, hy⟩ := Finset.card_eq_one.mp hcard
        let x := (L.infProj n).toVertex y
        refine Finset.mem_image.mpr ⟨x, Finset.mem_univ x, ?_⟩
        obtain ⟨d, hd⟩ := L.deck_fiber_transitive n (L.liftVertex n x) y (L.infProj_liftVertex n x)
        refine Quotient.sound ⟨d, Finset.ext fun z ↦ ?_⟩
        rw [hy, Finset.mem_singleton, Finset.mem_map]
        simp only [Finset.mem_singleton, Equiv.toEmbedding_apply, exists_eq_left, hd]
        exact ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩
      simp [hne]
  rw [tsum_eq_sum hsupp, Finset.sum_image (fun x _ y _ h ↦ hsing_inj h)]
  have hval : ∀ x : L.toCoveringRGTTower.VAt n,
      L.orbitEnergy (L.isSymmetricInteraction_siteConst c) n σ (singMap x) = c := by
    intro x
    simp [singMap]
  simp_rw [hval]
  rw [Finset.sum_const, Finset.card_univ, CoveringRGTTower.vol_def, nsmul_eq_mul]

end InfiniteLatticeTower

end Interactions

end Papers.arxiv_2609_18356
