module
/- Source paper attribution (adapted work):
   Authors: Li-Hong Xie.
   Title: "Answer some Tkachenko's questions in factorizable semitopological groups",
   arXiv:2610.15385 (v1), https://arxiv.org/abs/2610.15385.
   Copyright (c) 2026 Li-Hong Xie. Source paper licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/
   (legal code: https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5, Disclaimer of Warranties and Limitation of Liability).
   Modifications: This Lean 4 file is an AI-generated formalization adapted from the source paper.
   No endorsement by the original author or licensor is implied. -/

public import PaperLib.Topology.Cardinal.Tightness
public import PaperLib.Topology.Separation.Semiregular
public import Mathlib.Topology.CompactOpen
public import Mathlib.Topology.MetricSpace.Polish

import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity

/-!
# Factorizability Classes, $d$-Open Maps, and Universal Parameter Extensions

This module formalizes Tkachenko's $(\mathbb{X}, \mathbb{O})$-factorizability framework for
semitopological and quasitopological groups (multiplicative and additive), cardinal-invariant
monotonicity under continuous $d$-open surjections onto regular spaces, the parameter-space
Dugundji extension into $[0, 1]$, the Polish universal parameter group
$\mathbb{R}^X \times \mathbb{Z}^{X \times \mathbb{N}^+}$ parametrizing $C(X, [0, 1])$ for
countable first-countable spaces $X$, and the $[0, 1]$-factorization embedding test
(`arXiv:2610.15385v1`).

## Main declarations

- `SemitopologicalGroup.FactorsThrough`, `SemitopologicalGroup.IsSpaceFactorizable`,
  `SemitopologicalGroup.IsClassFactorizable`, `SemitopologicalGroup.IsSGOf`,
  `SemitopologicalGroup.IsQGOf`, `SemitopologicalGroup.IsFCSG`, `SemitopologicalGroup.IsSCSG`,
  `SemitopologicalGroup.IsFCSGReg`, `SemitopologicalGroup.IsFCSGTych`,
  `SemitopologicalGroup.IsSCSGReg`, `SemitopologicalGroup.IsSCSGTych`,
  `SemitopologicalGroup.IsFCQG`, `SemitopologicalGroup.IsSCQG`, `SemitopologicalGroup.IsFCQGTych`,
  `SemitopologicalGroup.IsSCQGTych` (with `SemitopologicalAddGroup` counterparts).
- `TopologicalSpace.IsDOpenMap`, `TopologicalSpace.IsDOpenMap.pointCharacter_le`,
  `TopologicalSpace.IsDOpenMap.topologicalWeight_le`,
  `TopologicalSpace.IsDOpenMap.firstCountableTopology`,
  `TopologicalSpace.IsDOpenMap.secondCountableTopology`,
  `TopologicalSpace.exists_continuous_prod_Icc_extension`,
  `TopologicalSpace.UniversalParamGroup`, `TopologicalSpace.universalContinuousMapIcc`,
  `TopologicalSpace.exists_universal_continuousMap_Icc`,
  `TopologicalSpace.exists_universal_continuousMap_Icc_mul`,
  `TopologicalSpace.continuous_unrestrictedEval_Icc_iff_discreteTopology`,
  `TopologicalSpace.isEmbedding_of_forall_continuousMap_Icc_comp`.

## Source correspondence

In `arXiv:2610.15385v1` (`factorizable-semitopological-groups.tex`):
- Section 1 (lines 167–188) and Section 4 (lines 894–896): `SemitopologicalGroup.FactorsThrough`,
  `SemitopologicalGroup.IsSpaceFactorizable`, `SemitopologicalGroup.IsClassFactorizable`,
  `SemitopologicalGroup.isSpaceFactorizable_iff_isClassFactorizable_eq`,
  `SemitopologicalGroup.isSpaceFactorizable_of_self`, `ContinuousMulEquiv.isSpaceFactorizable_iff`,
  `ContinuousMulEquiv.isClassFactorizable_iff`, and target classes `IsSGOf` through `IsSCQGTych`.
- Lemma 2.8: `TopologicalSpace.IsDOpenMap`,
  `TopologicalSpace.IsOpenMap.isDOpenMap`, `TopologicalSpace.IsDOpenMap.pointCharacter_le`,
  `TopologicalSpace.IsDOpenMap.topologicalWeight_le`,
  `TopologicalSpace.IsDOpenMap.max_aleph0_topologicalWeight_le`,
  `TopologicalSpace.IsDOpenMap.firstCountableTopology`,
  `TopologicalSpace.IsDOpenMap.secondCountableTopology`.
- Lemma 3.1:
  `TopologicalSpace.exists_continuous_prod_Icc_extension`,
  `TopologicalSpace.exists_continuous_prod_Icc_extension_of_continuous`.
- Lemma 3.2: `TopologicalSpace.UniversalParamGroup`,
  `TopologicalSpace.universalContinuousMapIcc`,
  `TopologicalSpace.exists_universal_continuousMap_Icc`,
  `TopologicalSpace.exists_universal_continuousMap_Icc_mul`,
  `TopologicalSpace.continuous_unrestrictedEval_Icc_iff_discreteTopology`.
- Lemma 3.3:
  `TopologicalSpace.isEmbedding_of_forall_continuousMap_Icc_comp`.

## Formalization Notes

- In Lemma 3.2 (, `arXiv:2610.15385v1`, line 672), continuity of
  $E : X \times P \to [0, 1]$ is argued via unrestricted evaluation
  $\mathrm{ev} : X \times [0, 1]^X \to [0, 1]$, claiming $\mathrm{ev}$ is continuous for the
  product topology. By `TopologicalSpace.continuous_unrestrictedEval_Icc_iff_discreteTopology`
  (`TopologicalSpace.not_continuous_unrestrictedEval_Icc_real`), $\mathrm{ev}$ is continuous iff
  $X$ is discrete; Lemma 3.2 holds unchanged via the modulus $m(x, k)$ in $P$.
-/

@[expose] public section

universe u v w

namespace Papers.arxiv_2610_15385

namespace SemitopologicalGroup

/-- A map $f : G \to X$ on a group $G$ with a topology *factors through* a target object class
$\mathcal{O}$ via a continuous surjective homomorphism onto some $H \in \mathcal{O}$. -/
@[to_additive SemitopologicalAddGroup.FactorsThrough
  /-- Additive counterpart of `SemitopologicalGroup.FactorsThrough`. -/]
def FactorsThrough (𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop)
    {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
    (f : G → X) : Prop :=
  ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H),
    𝒪 H ∧ ∃ (p : G →* H) (h : H → X),
      Continuous p ∧ Function.Surjective p ∧ Continuous h ∧ f = h ∘ p
@[to_additive SemitopologicalAddGroup.factorsThrough_def]
lemma factorsThrough_def (𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop)
    {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X] (f : G → X) :
    FactorsThrough 𝒪 f = (∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H),
      𝒪 H ∧ ∃ (p : G →* H) (h : H → X),
        Continuous p ∧ Function.Surjective p ∧ Continuous h ∧ f = h ∘ p) := rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.factorsThrough_iff]
lemma factorsThrough_iff {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X] {f : G → X} :
    FactorsThrough 𝒪 f ↔ ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H),
      𝒪 H ∧ ∃ (p : G →* H) (h : H → X),
        Continuous p ∧ Function.Surjective p ∧ Continuous h ∧ f = h ∘ p := Iff.rfl

/-- Monotonicity of `SemitopologicalGroup.FactorsThrough` in the target class $\mathcal{O}$. -/
@[to_additive] theorem FactorsThrough.mono
    {𝒪₁ 𝒪₂ : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    (h𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], 𝒪₁ H → 𝒪₂ H)
    {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X] {f : G → X}
    (hf : FactorsThrough 𝒪₁ f) : FactorsThrough 𝒪₂ f :=
  let ⟨H, hG, hT, hH, p, h, hpc, hps, hhc, heq⟩ := hf
  ⟨H, hG, hT, h𝒪 H hH, p, h, hpc, hps, hhc, heq⟩
@[to_additive] private lemma FactorsThrough.of_self
    {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G : Type u} [Group G] [TopologicalSpace G] (hG : 𝒪 G)
    {X : Type v} [TopologicalSpace X] {f : G → X} (hf : Continuous f) : FactorsThrough 𝒪 f :=
  ⟨G, inferInstance, inferInstance, hG, MonoidHom.id G, f, continuous_id, Function.surjective_id,
    hf, rfl⟩
@[to_additive] private lemma FactorsThrough.comp_left
    {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G : Type u} [Group G] [TopologicalSpace G]
    {X : Type v} [TopologicalSpace X] {Y : Type w} [TopologicalSpace Y]
    {f : G → X} {g : X → Y} (hg : Continuous g) (hf : FactorsThrough 𝒪 f) :
    FactorsThrough 𝒪 (g ∘ f) :=
  let ⟨H, hG, hT, hH, p, h, hpc, hps, hhc, hfeq⟩ := hf
  ⟨H, hG, hT, hH, p, g ∘ h, hpc, hps, hg.comp hhc, hfeq ▸ rfl⟩
/-- A group $G$ with a topology is *$(X, \mathcal{O})$-factorizable* if every continuous map
$f : G \to X$ factors through a continuous surjective homomorphism onto some $H \in \mathcal{O}$. -/
@[to_additive SemitopologicalAddGroup.IsSpaceFactorizable
  /-- Additive counterpart of `SemitopologicalGroup.IsSpaceFactorizable`. -/]
def IsSpaceFactorizable (𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop)
    (G : Type u) [Group G] [TopologicalSpace G] (X : Type v) [TopologicalSpace X] : Prop :=
  ∀ f : G → X, Continuous f → FactorsThrough 𝒪 f
@[to_additive SemitopologicalAddGroup.isSpaceFactorizable_def]
lemma isSpaceFactorizable_def (𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop)
    (G : Type u) [Group G] [TopologicalSpace G] (X : Type v) [TopologicalSpace X] :
    IsSpaceFactorizable 𝒪 G X = (∀ f : G → X, Continuous f → FactorsThrough 𝒪 f) := rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isSpaceFactorizable_iff]
lemma isSpaceFactorizable_iff {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X] :
    IsSpaceFactorizable 𝒪 G X ↔ ∀ f : G → X, Continuous f → FactorsThrough 𝒪 f := Iff.rfl
/-- Monotonicity of `SemitopologicalGroup.IsSpaceFactorizable` in $\mathcal{O}$. -/
@[to_additive] theorem IsSpaceFactorizable.mono
    {𝒪₁ 𝒪₂ : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    (h𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], 𝒪₁ H → 𝒪₂ H)
    {G : Type u} [Group G] [TopologicalSpace G] {X : Type v} [TopologicalSpace X]
    (h : IsSpaceFactorizable 𝒪₁ G X) : IsSpaceFactorizable 𝒪₂ G X := fun f hf ↦ (h f hf).mono h𝒪
/-- Every group $G \in \mathcal{O}$ is $(X, \mathcal{O})$-factorizable for every space $X$. -/
@[to_additive SemitopologicalAddGroup.isSpaceFactorizable_of_self]
theorem isSpaceFactorizable_of_self {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G : Type u} [Group G] [TopologicalSpace G] (hG : 𝒪 G) (X : Type v) [TopologicalSpace X] :
    IsSpaceFactorizable 𝒪 G X := fun _ hf ↦ FactorsThrough.of_self hG hf
/-- A group $G$ with a topology is *$(\mathcal{X}, \mathcal{O})$-factorizable* if $G$ is
$(X, \mathcal{O})$-factorizable for every topological space $X$ satisfying $\mathcal{X}(X)$. -/
@[to_additive SemitopologicalAddGroup.IsClassFactorizable
  /-- Additive counterpart of `SemitopologicalGroup.IsClassFactorizable`. -/]
def IsClassFactorizable (𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop)
    (𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop)
    (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∀ (X : Type v) [TopologicalSpace X], 𝒳 X → IsSpaceFactorizable 𝒪 G X
@[to_additive SemitopologicalAddGroup.isClassFactorizable_def]
lemma isClassFactorizable_def (𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop)
    (𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop)
    (G : Type u) [Group G] [TopologicalSpace G] : IsClassFactorizable 𝒳 𝒪 G =
      (∀ (X : Type v) [TopologicalSpace X], 𝒳 X → IsSpaceFactorizable 𝒪 G X) := rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isClassFactorizable_iff]
lemma isClassFactorizable_iff {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G : Type u} [Group G] [TopologicalSpace G] : IsClassFactorizable 𝒳 𝒪 G ↔
      ∀ (X : Type v) [TopologicalSpace X], 𝒳 X → IsSpaceFactorizable 𝒪 G X := Iff.rfl

/-- Variance of `IsClassFactorizable`: contravariant in $\mathcal{X}$, covariant in
$\mathcal{O}$. -/
@[to_additive] theorem IsClassFactorizable.mono {𝒳₁ 𝒳₂ : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {𝒪₁ 𝒪₂ : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    (h𝒳 : ∀ (X : Type v) [TopologicalSpace X], 𝒳₂ X → 𝒳₁ X)
    (h𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], 𝒪₁ H → 𝒪₂ H)
    {G : Type u} [Group G] [TopologicalSpace G]
    (h : IsClassFactorizable 𝒳₁ 𝒪₁ G) : IsClassFactorizable 𝒳₂ 𝒪₂ G :=
  fun X _ hX ↦ (h X (h𝒳 X hX)).mono h𝒪

/-- Single-space $(X, \mathcal{O})$-factorizability coincides with class factorizability for the
class of spaces homeomorphic to $X$. -/
@[to_additive SemitopologicalAddGroup.isSpaceFactorizable_iff_isClassFactorizable_eq]
theorem isSpaceFactorizable_iff_isClassFactorizable_eq
    (𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop)
    (G : Type u) [Group G] [TopologicalSpace G] (X : Type v) [TopologicalSpace X] :
    IsSpaceFactorizable 𝒪 G X ↔
      IsClassFactorizable (fun (Y : Type v) (_ : TopologicalSpace Y) ↦ Nonempty (Y ≃ₜ X)) 𝒪 G := by
  refine ⟨fun h Y _ ⟨e⟩ f hf ↦ ?_, fun h ↦ h X ⟨Homeomorph.refl X⟩⟩
  have h₁ := (h (e ∘ f) (e.continuous.comp hf)).comp_left e.symm.continuous
  rwa [← Function.comp_assoc, e.symm_comp_self, Function.id_comp] at h₁

end SemitopologicalGroup

namespace ContinuousMulEquiv

/-- Precomposing with `e : G₁ ≃ₜ* G₂` preserves and reflects `FactorsThrough`. -/
@[to_additive ContinuousAddEquiv.factorsThrough_comp_iff] theorem factorsThrough_comp_iff
    {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (e : G₁ ≃ₜ* G₂) {X : Type v} [TopologicalSpace X] {f : G₂ → X} :
    SemitopologicalGroup.FactorsThrough 𝒪 (f ∘ e) ↔ SemitopologicalGroup.FactorsThrough 𝒪 f := by
  refine ⟨fun ⟨H, hG, hT, hH, p, h, hpc, hps, hhc, hfeq⟩ ↦
    ⟨H, hG, hT, hH, p.comp e.symm.toMulEquiv.toMonoidHom, h, hpc.comp e.continuous_invFun,
      hps.comp e.symm.surjective, hhc, ?_⟩,
    fun ⟨H, hG, hT, hH, p, h, hpc, hps, hhc, hfeq⟩ ↦
    ⟨H, hG, hT, hH, p.comp e.toMulEquiv.toMonoidHom, h, hpc.comp e.continuous_toFun,
      hps.comp e.surjective, hhc, ?_⟩⟩
  · ext g; change f g = h (p (e.symm g)); simpa [Function.comp_apply] using congrFun hfeq (e.symm g)
  · ext g; change f (e g) = h (p (e g)); exact congrFun hfeq (e g)

/-- Single-space $(X, \mathcal{O})$-factorizability is invariant under `e : G₁ ≃ₜ* G₂`. -/
@[to_additive ContinuousAddEquiv.isSpaceFactorizable_iff] theorem isSpaceFactorizable_iff
    {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (e : G₁ ≃ₜ* G₂) {X : Type v} [TopologicalSpace X] :
    SemitopologicalGroup.IsSpaceFactorizable 𝒪 G₁ X ↔
      SemitopologicalGroup.IsSpaceFactorizable 𝒪 G₂ X :=
  ⟨fun h f hf ↦ (factorsThrough_comp_iff e).mp (h (f ∘ e) (hf.comp e.continuous_toFun)),
    fun h f hf ↦ (factorsThrough_comp_iff e.symm).mp
      (h (f ∘ e.symm) (hf.comp e.continuous_invFun))⟩
/-- Class $(\mathcal{X}, \mathcal{O})$-factorizability is invariant under `e : G₁ ≃ₜ* G₂`. -/
@[to_additive ContinuousAddEquiv.isClassFactorizable_iff] theorem isClassFactorizable_iff
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G₁ G₂ : Type u} [Group G₁] [TopologicalSpace G₁] [Group G₂] [TopologicalSpace G₂]
    (e : G₁ ≃ₜ* G₂) : SemitopologicalGroup.IsClassFactorizable 𝒳 𝒪 G₁ ↔
      SemitopologicalGroup.IsClassFactorizable 𝒳 𝒪 G₂ :=
  forall₂_congr fun _ _ ↦ forall_congr' fun _ ↦ isSpaceFactorizable_iff e
end ContinuousMulEquiv
namespace SemitopologicalGroup
@[to_additive SemitopologicalAddGroup.exists_quotientKer_equiv_aux]
private lemma exists_quotientKer_equiv_aux {G : Type u} [Group G]
    {L : Type w} [Group L] [tL : TopologicalSpace L] {p : G →* L} (hp : Function.Surjective p) :
    ∃ (τQ : TopologicalSpace (G ⧸ p.ker)) (e : G ⧸ p.ker ≃ₜ* L),
      τQ = TopologicalSpace.induced (QuotientGroup.kerLift p) tL ∧
        ∀ g : G, e (QuotientGroup.mk' p.ker g) = p g := by
  let eAlg : G ⧸ p.ker ≃* L := MulEquiv.ofBijective (QuotientGroup.kerLift p)
    ⟨QuotientGroup.kerLift_injective p, fun y ↦ let ⟨g, hg⟩ := hp y; ⟨g, hg⟩⟩
  let τQ : TopologicalSpace (G ⧸ p.ker) := TopologicalSpace.induced eAlg tL
  let eHomeo : G ⧸ p.ker ≃ₜ L := eAlg.toEquiv.toHomeomorphOfIsInducing ⟨rfl⟩
  exact ⟨τQ, ⟨eAlg, eHomeo.continuous_toFun, eHomeo.continuous_invFun⟩, rfl, fun _ ↦ rfl⟩
/-- Any continuous surjective homomorphism `p : G →* L` into `L : Type w` pulls back via
`QuotientGroup.kerLift p` to `H : Type u` with `e : H ≃ₜ* L` and `e (q g) = p g`. -/
@[to_additive SemitopologicalAddGroup.exists_quotientKer_continuousAddEquiv]
theorem exists_quotientKer_continuousMulEquiv {G : Type u} [Group G] [TopologicalSpace G]
    {L : Type w} [Group L] [TopologicalSpace L] {p : G →* L}
    (hp_cont : Continuous p) (hp_surj : Function.Surjective p) :
    ∃ (H : Type u) (_ : Group H) (_ : TopologicalSpace H) (e : H ≃ₜ* L) (q : G →* H),
      Continuous q ∧ Function.Surjective q ∧ ∀ g : G, e (q g) = p g :=
  let ⟨τQ, e, hτQ, heq⟩ := exists_quotientKer_equiv_aux hp_surj
  ⟨G ⧸ p.ker, inferInstance, τQ, e, QuotientGroup.mk' p.ker,
    by rw [hτQ, continuous_induced_rng]; exact hp_cont, QuotientGroup.mk'_surjective p.ker, heq⟩
/-- Universe-independence of surjective homomorphic images for isomorphism-closed target classes. -/
@[to_additive SemitopologicalAddGroup.factorsThrough_of_surjective_hom]
theorem factorsThrough_of_surjective_hom
    {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G : Type u} [Group G] [TopologicalSpace G] {L : Type w} [Group L] [TopologicalSpace L]
    {X : Type v} [TopologicalSpace X] {f : G → X} (p : G →* L) (h : L → X)
    (hp_cont : Continuous p) (hp_surj : Function.Surjective p)
    (hh_cont : Continuous h) (hf : f = h ∘ p)
    (h𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Nonempty (H ≃ₜ* L) → 𝒪 H) :
    FactorsThrough 𝒪 f :=
  let ⟨H, hG, hT, e, q, hqc, hqs, he⟩ := exists_quotientKer_continuousMulEquiv hp_cont hp_surj
  ⟨H, hG, hT, h𝒪 H ⟨e⟩, q, h ∘ e, hqc, hqs, hh_cont.comp e.continuous_toFun,
    funext fun g ↦ by simp [hf, Function.comp_apply, he]⟩
/-- Tkachenko's class $\mathbb{SG}(\mathcal{P})$ of semitopological groups with $\mathcal{P}$. -/
@[to_additive SemitopologicalAddGroup.IsSGOf
  /-- Additive counterpart of `SemitopologicalGroup.IsSGOf`. -/]
def IsSGOf (P : ∀ (Y : Type u) [TopologicalSpace Y], Prop)
    (H : Type u) [Group H] [TopologicalSpace H] : Prop := SeparatelyContinuousMul H ∧ P H
@[to_additive SemitopologicalAddGroup.isSGOf_def]
lemma isSGOf_def (P : ∀ (Y : Type u) [TopologicalSpace Y], Prop)
    (H : Type u) [Group H] [TopologicalSpace H] :
    IsSGOf P H = (SeparatelyContinuousMul H ∧ P H) := rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isSGOf_iff]
lemma isSGOf_iff {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    {H : Type u} [Group H] [TopologicalSpace H] :
    IsSGOf P H ↔ SeparatelyContinuousMul H ∧ P H := Iff.rfl
/-- Tkachenko's class $\mathbb{QG}(\mathcal{P})$ of quasitopological groups with $\mathcal{P}$. -/
@[to_additive SemitopologicalAddGroup.IsQGOf
  /-- Additive counterpart of `SemitopologicalGroup.IsQGOf`. -/]
def IsQGOf (P : ∀ (Y : Type u) [TopologicalSpace Y], Prop)
    (H : Type u) [Group H] [TopologicalSpace H] : Prop :=
  SeparatelyContinuousMul H ∧ ContinuousInv H ∧ P H
@[to_additive SemitopologicalAddGroup.isQGOf_def]
lemma isQGOf_def (P : ∀ (Y : Type u) [TopologicalSpace Y], Prop)
    (H : Type u) [Group H] [TopologicalSpace H] :
    IsQGOf P H = (SeparatelyContinuousMul H ∧ ContinuousInv H ∧ P H) := rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isQGOf_iff]
lemma isQGOf_iff {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    {H : Type u} [Group H] [TopologicalSpace H] :
    IsQGOf P H ↔ SeparatelyContinuousMul H ∧ ContinuousInv H ∧ P H := Iff.rfl
/-- Monotonicity of `IsSGOf` in $\mathcal{P}$. -/
@[to_additive] theorem IsSGOf.mono {P₁ P₂ : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hP : ∀ (Y : Type u) [TopologicalSpace Y], P₁ Y → P₂ Y)
    {H : Type u} [Group H] [TopologicalSpace H] (h : IsSGOf P₁ H) : IsSGOf P₂ H := ⟨h.1, hP H h.2⟩
/-- Monotonicity of `IsQGOf` in $\mathcal{P}$. -/
@[to_additive] theorem IsQGOf.mono {P₁ P₂ : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hP : ∀ (Y : Type u) [TopologicalSpace Y], P₁ Y → P₂ Y)
    {H : Type u} [Group H] [TopologicalSpace H] (h : IsQGOf P₁ H) : IsQGOf P₂ H :=
  ⟨h.1, h.2.1, hP H h.2.2⟩
/-- Every member of $\mathbb{QG}(\mathcal{P})$ belongs to $\mathbb{SG}(\mathcal{P})$. -/
@[to_additive] theorem IsQGOf.isSGOf {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    {H : Type u} [Group H] [TopologicalSpace H] (h : IsQGOf P H) : IsSGOf P H := ⟨h.1, h.2.2⟩
section ConcreteClasses
variable (H : Type u) [Group H] [TopologicalSpace H]
/-- Tkachenko's class $\mathbb{FCSG}$ of first-countable semitopological groups. -/
@[to_additive SemitopologicalAddGroup.IsFCSG /-- Additive counterpart of `IsFCSG`. -/]
def IsFCSG : Prop := SeparatelyContinuousMul H ∧ FirstCountableTopology H
@[to_additive SemitopologicalAddGroup.isFCSG_def]
lemma isFCSG_def : IsFCSG H = (SeparatelyContinuousMul H ∧ FirstCountableTopology H) := rfl
/-- Tkachenko's class $\mathbb{SCSG}$ of second-countable semitopological groups. -/
@[to_additive SemitopologicalAddGroup.IsSCSG /-- Additive counterpart of `IsSCSG`. -/]
def IsSCSG : Prop := SeparatelyContinuousMul H ∧ SecondCountableTopology H
@[to_additive SemitopologicalAddGroup.isSCSG_def]
lemma isSCSG_def : IsSCSG H = (SeparatelyContinuousMul H ∧ SecondCountableTopology H) := rfl
/-- Tkachenko's class $\mathbb{FCSG}_r$ of regular ($T_3$) first-countable semitopological
groups. -/
@[to_additive SemitopologicalAddGroup.IsFCSGReg /-- Additive counterpart of `IsFCSGReg`. -/]
def IsFCSGReg : Prop := SeparatelyContinuousMul H ∧ FirstCountableTopology H ∧ T3Space H
@[to_additive SemitopologicalAddGroup.isFCSGReg_def] lemma isFCSGReg_def :
    IsFCSGReg H = (SeparatelyContinuousMul H ∧ FirstCountableTopology H ∧ T3Space H) := rfl
/-- Tkachenko's class $\mathbb{FCSG}_t$ of Tychonoff ($T_{3\frac{1}{2}}$) first-countable
semitopological groups. -/
@[to_additive SemitopologicalAddGroup.IsFCSGTych /-- Additive counterpart of `IsFCSGTych`. -/]
def IsFCSGTych : Prop := SeparatelyContinuousMul H ∧ FirstCountableTopology H ∧ T35Space H
@[to_additive SemitopologicalAddGroup.isFCSGTych_def] lemma isFCSGTych_def :
    IsFCSGTych H = (SeparatelyContinuousMul H ∧ FirstCountableTopology H ∧ T35Space H) := rfl
/-- Tkachenko's class $\mathbb{SCSG}_r$ of regular ($T_3$) second-countable semitopological
groups. -/
@[to_additive SemitopologicalAddGroup.IsSCSGReg /-- Additive counterpart of `IsSCSGReg`. -/]
def IsSCSGReg : Prop := SeparatelyContinuousMul H ∧ SecondCountableTopology H ∧ T3Space H
@[to_additive SemitopologicalAddGroup.isSCSGReg_def] lemma isSCSGReg_def :
    IsSCSGReg H = (SeparatelyContinuousMul H ∧ SecondCountableTopology H ∧ T3Space H) := rfl
/-- Tkachenko's class $\mathbb{SCSG}_t$ of Tychonoff ($T_{3\frac{1}{2}}$) second-countable
semitopological groups. -/
@[to_additive SemitopologicalAddGroup.IsSCSGTych /-- Additive counterpart of `IsSCSGTych`. -/]
def IsSCSGTych : Prop := SeparatelyContinuousMul H ∧ SecondCountableTopology H ∧ T35Space H
@[to_additive SemitopologicalAddGroup.isSCSGTych_def] lemma isSCSGTych_def :
    IsSCSGTych H = (SeparatelyContinuousMul H ∧ SecondCountableTopology H ∧ T35Space H) := rfl
/-- Tkachenko's class $\mathbb{FCQG}$ of first-countable quasitopological groups. -/
@[to_additive SemitopologicalAddGroup.IsFCQG /-- Additive counterpart of `IsFCQG`. -/]
def IsFCQG : Prop := SeparatelyContinuousMul H ∧ ContinuousInv H ∧ FirstCountableTopology H
@[to_additive SemitopologicalAddGroup.isFCQG_def] lemma isFCQG_def :
    IsFCQG H = (SeparatelyContinuousMul H ∧ ContinuousInv H ∧ FirstCountableTopology H) := rfl
/-- Tkachenko's class $\mathbb{SCQG}$ of second-countable quasitopological groups. -/
@[to_additive SemitopologicalAddGroup.IsSCQG /-- Additive counterpart of `IsSCQG`. -/]
def IsSCQG : Prop := SeparatelyContinuousMul H ∧ ContinuousInv H ∧ SecondCountableTopology H
@[to_additive SemitopologicalAddGroup.isSCQG_def] lemma isSCQG_def :
    IsSCQG H = (SeparatelyContinuousMul H ∧ ContinuousInv H ∧ SecondCountableTopology H) := rfl
/-- Tkachenko's class $\mathbb{FCQG}_t$ of Tychonoff ($T_{3\frac{1}{2}}$) first-countable
quasitopological groups. -/
@[to_additive SemitopologicalAddGroup.IsFCQGTych /-- Additive counterpart of `IsFCQGTych`. -/]
def IsFCQGTych : Prop :=
  SeparatelyContinuousMul H ∧ ContinuousInv H ∧ FirstCountableTopology H ∧ T35Space H
@[to_additive SemitopologicalAddGroup.isFCQGTych_def] lemma isFCQGTych_def : IsFCQGTych H =
    (SeparatelyContinuousMul H ∧ ContinuousInv H ∧ FirstCountableTopology H ∧ T35Space H) := rfl
/-- Tkachenko's class $\mathbb{SCQG}_t$ of Tychonoff ($T_{3\frac{1}{2}}$) second-countable
quasitopological groups. -/
@[to_additive SemitopologicalAddGroup.IsSCQGTych /-- Additive counterpart of `IsSCQGTych`. -/]
def IsSCQGTych : Prop :=
  SeparatelyContinuousMul H ∧ ContinuousInv H ∧ SecondCountableTopology H ∧ T35Space H
@[to_additive SemitopologicalAddGroup.isSCQGTych_def] lemma isSCQGTych_def : IsSCQGTych H =
    (SeparatelyContinuousMul H ∧ ContinuousInv H ∧ SecondCountableTopology H ∧ T35Space H) := rfl
end ConcreteClasses

section ConcreteClassAPI
variable {H : Type u} [Group H] [TopologicalSpace H]
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isFCSG_iff]
lemma isFCSG_iff : IsFCSG H ↔ SeparatelyContinuousMul H ∧ FirstCountableTopology H := Iff.rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isSCSG_iff]
lemma isSCSG_iff : IsSCSG H ↔ SeparatelyContinuousMul H ∧ SecondCountableTopology H := Iff.rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isFCSGReg_iff] lemma isFCSGReg_iff :
    IsFCSGReg H ↔ SeparatelyContinuousMul H ∧ FirstCountableTopology H ∧ T3Space H := Iff.rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isFCSGTych_iff] lemma isFCSGTych_iff :
    IsFCSGTych H ↔ SeparatelyContinuousMul H ∧ FirstCountableTopology H ∧ T35Space H := Iff.rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isSCSGReg_iff] lemma isSCSGReg_iff :
    IsSCSGReg H ↔ SeparatelyContinuousMul H ∧ SecondCountableTopology H ∧ T3Space H := Iff.rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isSCSGTych_iff] lemma isSCSGTych_iff :
    IsSCSGTych H ↔ SeparatelyContinuousMul H ∧ SecondCountableTopology H ∧ T35Space H := Iff.rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isFCQG_iff] lemma isFCQG_iff :
    IsFCQG H ↔ SeparatelyContinuousMul H ∧ ContinuousInv H ∧ FirstCountableTopology H := Iff.rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isSCQG_iff] lemma isSCQG_iff :
    IsSCQG H ↔ SeparatelyContinuousMul H ∧ ContinuousInv H ∧ SecondCountableTopology H := Iff.rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isFCQGTych_iff] lemma isFCQGTych_iff :
    IsFCQGTych H ↔ SeparatelyContinuousMul H ∧ ContinuousInv H ∧ FirstCountableTopology H ∧
      T35Space H := Iff.rfl
@[to_additive (attr := simp, grind =) SemitopologicalAddGroup.isSCQGTych_iff] lemma isSCQGTych_iff :
    IsSCQGTych H ↔ SeparatelyContinuousMul H ∧ ContinuousInv H ∧ SecondCountableTopology H ∧
      T35Space H := Iff.rfl
/-- Every second-countable semitopological group is first-countable. -/
@[to_additive] theorem IsSCSG.isFCSG (h : IsSCSG H) : IsFCSG H := have := h.2; ⟨h.1, inferInstance⟩
/-- Every Tychonoff first-countable semitopological group is regular ($T_3$). -/
@[to_additive] theorem IsFCSGTych.isFCSGReg (h : IsFCSGTych H) : IsFCSGReg H :=
  have := h.2.2; ⟨h.1, h.2.1, inferInstance⟩
/-- Every regular first-countable semitopological group is first-countable. -/
@[to_additive] theorem IsFCSGReg.isFCSG (h : IsFCSGReg H) : IsFCSG H := ⟨h.1, h.2.1⟩
/-- Every Tychonoff second-countable semitopological group is regular ($T_3$). -/
@[to_additive] theorem IsSCSGTych.isSCSGReg (h : IsSCSGTych H) : IsSCSGReg H :=
  have := h.2.2; ⟨h.1, h.2.1, inferInstance⟩
/-- Every regular second-countable semitopological group is second-countable. -/
@[to_additive] theorem IsSCSGReg.isSCSG (h : IsSCSGReg H) : IsSCSG H := ⟨h.1, h.2.1⟩
/-- Every regular second-countable semitopological group is regular and first-countable. -/
@[to_additive] theorem IsSCSGReg.isFCSGReg (h : IsSCSGReg H) : IsFCSGReg H :=
  have := h.2.1; ⟨h.1, inferInstance, h.2.2⟩
/-- Every Tychonoff second-countable semitopological group is Tychonoff and first-countable. -/
@[to_additive] theorem IsSCSGTych.isFCSGTych (h : IsSCSGTych H) : IsFCSGTych H :=
  have := h.2.1; ⟨h.1, inferInstance, h.2.2⟩
/-- Every first-countable quasitopological group is first-countable semitopological. -/
@[to_additive] theorem IsFCQG.isFCSG (h : IsFCQG H) : IsFCSG H := ⟨h.1, h.2.2⟩
/-- Every second-countable quasitopological group is second-countable semitopological. -/
@[to_additive] theorem IsSCQG.isSCSG (h : IsSCQG H) : IsSCSG H := ⟨h.1, h.2.2⟩
/-- Every second-countable quasitopological group is first-countable quasitopological. -/
@[to_additive] theorem IsSCQG.isFCQG (h : IsSCQG H) : IsFCQG H :=
  have := h.2.2; ⟨h.1, h.2.1, inferInstance⟩
/-- Every Tychonoff first-countable quasitopological group is first-countable quasitopological. -/
@[to_additive] theorem IsFCQGTych.isFCQG (h : IsFCQGTych H) : IsFCQG H := ⟨h.1, h.2.1, h.2.2.1⟩
/-- Every Tychonoff first-countable quasitopological group is in $\mathbb{FCSG}_t$. -/
@[to_additive] theorem IsFCQGTych.isFCSGTych (h : IsFCQGTych H) : IsFCSGTych H :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩
/-- Every Tychonoff second-countable quasitopological group is in $\mathbb{SCQG}$. -/
@[to_additive] theorem IsSCQGTych.isSCQG (h : IsSCQGTych H) : IsSCQG H := ⟨h.1, h.2.1, h.2.2.1⟩
/-- Every Tychonoff second-countable quasitopological group is in $\mathbb{SCSG}_t$. -/
@[to_additive] theorem IsSCQGTych.isSCSGTych (h : IsSCQGTych H) : IsSCSGTych H :=
  ⟨h.1, h.2.2.1, h.2.2.2⟩
/-- Every Tychonoff second-countable quasitopological group is in $\mathbb{FCQG}_t$. -/
@[to_additive] theorem IsSCQGTych.isFCQGTych (h : IsSCQGTych H) : IsFCQGTych H :=
  have := h.2.2.1; ⟨h.1, h.2.1, inferInstance, h.2.2.2⟩
end ConcreteClassAPI

/-- Clamping helper: if `(fun y ↦ (F y : ℝ)) = h ∘ p` with `Continuous h`, composing `h` with
`Set.projIcc 0 1` yields `h' : C(L, Set.Icc (0 : ℝ) 1)` satisfying `∀ y, F y = h' (p y)`. -/
theorem exists_continuousMap_Icc_comp_of_coe_eq
    {Y : Type u} [TopologicalSpace Y] {L : Type v} [TopologicalSpace L]
    (F : C(Y, Set.Icc (0 : ℝ) 1)) {p : Y → L} {h : L → ℝ}
    (hh : Continuous h) (hcomp : (fun y : Y ↦ (F y : ℝ)) = h ∘ p) :
    ∃ h' : C(L, Set.Icc (0 : ℝ) 1), ∀ y : Y, F y = h' (p y) := by
  refine ⟨⟨Set.projIcc (0 : ℝ) 1 zero_le_one ∘ h, continuous_projIcc.comp hh⟩, fun y ↦ ?_⟩
  have hy : (F y : ℝ) = h (p y) := congrFun hcomp y
  exact Subtype.ext (by simp [Function.comp_apply, ← hy, Set.projIcc_of_mem zero_le_one (F y).2])

/-- If `(fun g ↦ (F g : ℝ))` factors through $\mathcal{O}$, so does $F \in C(G, [0, 1])$. -/
@[to_additive SemitopologicalAddGroup.factorsThrough_of_factorsThrough_coe_Icc]
theorem factorsThrough_of_factorsThrough_coe_Icc
    {𝒪 : ∀ (H : Type u) [Group H] [TopologicalSpace H], Prop}
    {G : Type u} [Group G] [TopologicalSpace G] (F : C(G, Set.Icc (0 : ℝ) 1))
    (hF : FactorsThrough 𝒪 (fun g : G ↦ (F g : ℝ))) : FactorsThrough 𝒪 F :=
  let ⟨H, hG, hT, hH, p, _, hpc, hps, hhc, hc⟩ := hF
  let ⟨h', hh'⟩ := exists_continuousMap_Icc_comp_of_coe_eq F hhc hc
  ⟨H, hG, hT, hH, p, h', hpc, hps, h'.continuous, funext hh'⟩

end SemitopologicalGroup

namespace TopologicalSpace

open Cardinal Filter Set Topology _root_.TopologicalSpace

/-- A map $p : X \to Z$ between topological spaces is *$d$-open* if
$p(U) \subseteq \mathrm{int}(\overline{p(U)})$ for every open set $U \subseteq X$. -/
def IsDOpenMap {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (p : X → Z) : Prop :=
  ∀ U : Set X, IsOpen U → p '' U ⊆ interior (closure (p '' U))
lemma isDOpenMap_def {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] (p : X → Z) :
    IsDOpenMap p = ∀ U : Set X, IsOpen U → p '' U ⊆ interior (closure (p '' U)) := rfl
@[simp, grind =] lemma isDOpenMap_iff {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {p : X → Z} : IsDOpenMap p ↔ ∀ U : Set X, IsOpen U → p '' U ⊆ interior (closure (p '' U)) :=
  Iff.rfl

/-- Every open map between topological spaces is $d$-open. -/
theorem IsOpenMap.isDOpenMap {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    {p : X → Z} (hp : IsOpenMap p) : IsDOpenMap p := fun U hU ↦ (hp U hU).subset_interior_closure

private lemma IsDOpenMap.exists_interior_closure_image_subset_of_regular
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [RegularSpace Z]
    {p : X → Z} (hp_cont : Continuous p) (hp_dopen : IsDOpenMap p)
    {x : X} {O : Set Z} (hO : O ∈ 𝓝 (p x)) (ℬ : Set (Set X)) (hsub : ∀ B ∈ ℬ, IsOpen B)
    (hbase : ∀ W : Set X, IsOpen W → x ∈ W → ∃ B ∈ ℬ, x ∈ B ∧ B ⊆ W) :
    ∃ B ∈ ℬ, p x ∈ interior (closure (p '' B)) ∧ interior (closure (p '' B)) ⊆ O := by
  rcases exists_mem_nhds_isClosed_subset hO with ⟨F, hF_nhds, hF_closed, hFO⟩
  rcases mem_nhds_iff.mp hF_nhds with ⟨W, hWF, hW_open, hpxW⟩
  rcases hbase (p ⁻¹' W) (hW_open.preimage hp_cont) hpxW with ⟨B, hBℬ, hxB, hBW⟩
  exact ⟨B, hBℬ, hp_dopen B (hsub B hBℬ) (Set.mem_image_of_mem p hxB), interior_subset.trans
    ((closure_mono ((Set.image_subset_iff.mpr hBW).trans hWF)).trans
      (hF_closed.closure_eq.subset.trans hFO))⟩

private lemma IsDOpenMap.isTopologicalBasis_image_interior_closure
    {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z] [RegularSpace Z]
    {p : X → Z} (hp_cont : Continuous p) (hp_surj : Function.Surjective p)
    (hp_dopen : IsDOpenMap p) {ℬ : Set (Set X)} (hℬ : IsTopologicalBasis ℬ) :
    IsTopologicalBasis ((fun B : Set X ↦ interior (closure (p '' B))) '' ℬ) := by
  refine isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨_, _, h⟩ ↦ h ▸ isOpen_interior)
    fun z O hzO hOo ↦ ?_
  rcases hp_surj z with ⟨x, rfl⟩
  rcases hp_dopen.exists_interior_closure_image_subset_of_regular hp_cont (hOo.mem_nhds hzO) ℬ
    (fun B hB ↦ hℬ.isOpen hB) (fun W hW hxW ↦ hℬ.exists_subset_of_mem_open hxW hW) with
    ⟨B, hBℬ, hpx, hBO⟩
  exact ⟨interior (closure (p '' B)), Set.mem_image_of_mem _ hBℬ, hpx, hBO⟩

/-- Under a continuous $d$-open map $p : X \to Z$ into a regular space $Z$,
$\chi(p(x), Z) \le \chi(x, X)$ holds at every point $x \in X$. -/
theorem IsDOpenMap.pointCharacter_le
    {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] [RegularSpace Z]
    {p : X → Z} (hp_cont : Continuous p) (hp_dopen : IsDOpenMap p) (x : X) :
    pointCharacter (p x) ≤ pointCharacter x := by
  rcases exists_eq_pointCharacter x with ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩; rw [← hcard]
  let ℬZ : Set (Set Z) := (fun B : Set X ↦ interior (closure (p '' B))) '' ℬ
  have hsubZ : ℬZ ⊆ openNhds (p x) := fun _ ⟨B, hBℬ, hV⟩ ↦
    let ⟨hBo, hxB⟩ := mem_openNhds_iff.mp (hsub hBℬ)
    hV ▸ mem_openNhds_iff.mpr ⟨isOpen_interior, hp_dopen B hBo (Set.mem_image_of_mem p hxB)⟩
  refine (pointCharacter_le_of_isBase hsubZ fun O hO ↦ ?_).trans mk_image_le
  rcases mem_openNhds_iff.mp hO with ⟨hOo, hpxO⟩
  rcases hp_dopen.exists_interior_closure_image_subset_of_regular hp_cont (hOo.mem_nhds hpxO) ℬ
    (fun B hB ↦ (mem_openNhds_iff.mp (hsub hB)).1)
    (fun W hWo hxW ↦ let ⟨B, hBℬ, hBW⟩ := hbase W (mem_openNhds_iff.mpr ⟨hWo, hxW⟩)
      ⟨B, hBℬ, (mem_openNhds_iff.mp (hsub hBℬ)).2, hBW⟩) with ⟨B, hBℬ, -, hBO⟩
  exact ⟨interior (closure (p '' B)), Set.mem_image_of_mem _ hBℬ, hBO⟩

/-- Under a continuous $d$-open surjection $p : X \to Z$ onto a regular space $Z$,
$w(Z) \le w(X)$. -/
theorem IsDOpenMap.topologicalWeight_le
    {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] [RegularSpace Z]
    {p : X → Z} (hp_cont : Continuous p) (hp_surj : Function.Surjective p)
    (hp_dopen : IsDOpenMap p) : topologicalWeight Z ≤ topologicalWeight X :=
  let ⟨_, hℬ, hcard⟩ := exists_isTopologicalBasis_card_eq_topologicalWeight X
  hcard ▸ (topologicalWeight_le_card_of_isTopologicalBasis
    (hp_dopen.isTopologicalBasis_image_interior_closure hp_cont hp_surj hℬ)).trans mk_image_le

/-- Infinite-cardinal weight bound $\max(\aleph_0, w(Z)) \le \max(\aleph_0, w(X))$ for a continuous
$d$-open surjection $p : X \to Z$ onto a regular space $Z$. -/
theorem IsDOpenMap.max_aleph0_topologicalWeight_le
    {X Z : Type u} [TopologicalSpace X] [TopologicalSpace Z] [RegularSpace Z]
    {p : X → Z} (hp_cont : Continuous p) (hp_surj : Function.Surjective p)
    (hp_dopen : IsDOpenMap p) :
    max Cardinal.aleph0 (topologicalWeight Z) ≤ max Cardinal.aleph0 (topologicalWeight X) :=
  max_le_max_left Cardinal.aleph0 (hp_dopen.topologicalWeight_le hp_cont hp_surj)

/-- First countability is preserved by continuous $d$-open surjections onto regular spaces. -/
theorem IsDOpenMap.firstCountableTopology
    {X : Type u} {Z : Type v} [TopologicalSpace X] [FirstCountableTopology X]
    [TopologicalSpace Z] [RegularSpace Z] {p : X → Z}
    (hp_cont : Continuous p) (hp_surj : Function.Surjective p) (hp_dopen : IsDOpenMap p) :
    FirstCountableTopology Z := by
  refine ⟨fun z ↦ ?_⟩; rcases hp_surj z with ⟨x, rfl⟩
  rcases (𝓝 x).exists_antitone_basis with ⟨B, hB⟩
  refine (Filter.hasBasis_iff.mpr fun O ↦ ⟨fun hO ↦ ?_, fun ⟨n, _, hnO⟩ ↦ ?_⟩ :
    (𝓝 (p x)).HasBasis (fun _ : ℕ ↦ True)
      (fun n : ℕ ↦ interior (closure (p '' interior (B n))))).isCountablyGenerated
  · rcases hp_dopen.exists_interior_closure_image_subset_of_regular hp_cont hO
      (Set.range fun n : ℕ ↦ interior (B n)) (fun _ ⟨_, h⟩ ↦ h ▸ isOpen_interior)
      (fun W hWo hxW ↦ let ⟨n, _, hnW⟩ := (hB.1.mem_iff' W).mp (hWo.mem_nhds hxW)
        ⟨interior (B n), ⟨n, rfl⟩, mem_interior_iff_mem_nhds.mpr (hB.1.mem_of_mem (i := n) trivial),
          interior_subset.trans hnW⟩) with ⟨_, ⟨n, rfl⟩, -, hnO⟩
    exact ⟨n, trivial, hnO⟩
  · exact mem_of_superset (isOpen_interior.mem_nhds (hp_dopen (interior (B n)) isOpen_interior
      (Set.mem_image_of_mem p (mem_interior_iff_mem_nhds.mpr (hB.1.mem_of_mem (i := n) trivial)))))
      hnO

/-- Second countability is preserved by continuous $d$-open surjections onto regular spaces. -/
theorem IsDOpenMap.secondCountableTopology
    {X : Type u} {Z : Type v} [TopologicalSpace X] [SecondCountableTopology X]
    [TopologicalSpace Z] [RegularSpace Z] {p : X → Z}
    (hp_cont : Continuous p) (hp_surj : Function.Surjective p) (hp_dopen : IsDOpenMap p) :
    SecondCountableTopology Z :=
  (hp_dopen.isTopologicalBasis_image_interior_closure hp_cont hp_surj
    (isBasis_countableBasis X)).secondCountableTopology ((countable_countableBasis X).image _)
end TopologicalSpace
end Papers.arxiv_2610_15385
end
public section
universe u v
namespace Papers.arxiv_2610_15385
namespace TopologicalSpace
open Filter Set Topology _root_.TopologicalSpace
private lemma continuous_sum_finset_real {Y ι : Type*} [TopologicalSpace Y] (s : Finset ι)
    {f : ι → Y → ℝ} (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun y : Y ↦ ∑ i ∈ s, f i y) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Parameter-space Dugundji extension: for any topological space $X$ (without separation or
normality assumptions), any metrizable space $B$, and any nonempty closed subset $P \subseteq B$,
every continuous map $E \in C(X \times P, [0, 1])$ extends to $F \in C(X \times B, [0, 1])$. -/
theorem exists_continuous_prod_Icc_extension
    {X : Type u} {B : Type v} [TopologicalSpace X] [TopologicalSpace B] [MetrizableSpace B]
    {P : Set B} (hP_ne : P.Nonempty) (hP_closed : IsClosed P)
    (E : C(X × P, Set.Icc (0 : ℝ) 1)) :
    ∃ F : C(X × B, Set.Icc (0 : ℝ) 1), ∀ (x : X) (p : P), F (x, p.1) = E (x, p) := by
  classical
  let _ : MetricSpace B := TopologicalSpace.metrizableSpaceMetric B
  let U₀ : Set B := Pᶜ
  have hd_pos : ∀ i : U₀, 0 < Metric.infDist i.1 P :=
    fun i ↦ (hP_closed.notMem_iff_infDist_pos hP_ne).mp i.2
  let W : U₀ → Set U₀ := fun i ↦ Subtype.val ⁻¹' Metric.ball i.1 (Metric.infDist i.1 P / 4)
  rcases PartitionOfUnity.exists_isSubordinate isClosed_univ W
    (fun _ ↦ Metric.isOpen_ball.preimage continuous_subtype_val)
    (fun u _ ↦ Set.mem_iUnion.mpr ⟨u, Metric.mem_ball_self (by linarith [hd_pos u])⟩) with
    ⟨pou, hpou_sub⟩
  choose p_val hp_mem hp_dist using fun i : U₀ ↦ (Metric.infDist_lt_iff hP_ne).mp
    (show Metric.infDist i.1 P < 2 * Metric.infDist i.1 P by linarith [hd_pos i])
  let q : U₀ → P := fun i ↦ ⟨p_val i, hp_mem i⟩
  let G₀ : X × U₀ → ℝ := fun ⟨x, u⟩ ↦ ∑ᶠ i : U₀, pou i u * (E (x, q i) : ℝ)
  have hG₀_eq_sum : ∀ (x : X) (u : U₀),
      G₀ (x, u) = ∑ i ∈ pou.finsupport u, pou i u * (E (x, q i) : ℝ) :=
    fun x u ↦ (pou.sum_finsupport_smul_eq_finsum (fun i _ ↦ (E (x, q i) : ℝ))).symm
  have hG₀_cont : Continuous G₀ := by
    rw [continuous_iff_continuousAt]; rintro ⟨x₁, u₁⟩
    rcases pou.locallyFinite.exists_finset_support u₁ with ⟨I, hI⟩
    have hfin_cont : Continuous (fun z : X × U₀ ↦ ∑ i ∈ I, pou i z.2 * (E (z.1, q i) : ℝ)) :=
      continuous_sum_finset_real I fun i _ ↦ ((pou i).continuous.comp continuous_snd).mul
        (continuous_subtype_val.comp (E.continuous.comp (continuous_fst.prodMk continuous_const)))
    have hprod_I : (Set.univ : Set X) ×ˢ {u : U₀ | Function.support (pou · u) ⊆ I} ∈
        𝓝 (x₁, u₁) := by rw [nhds_prod_eq]; exact Filter.prod_mem_prod Filter.univ_mem hI
    refine hfin_cont.continuousAt.congr ?_; filter_upwards [hprod_I] with z hz
    exact (finsum_eq_sum_of_support_subset _ fun i hi ↦ hz.2 fun h0 ↦ hi (by simp [h0])).symm
  let F_real : X × B → ℝ := fun ⟨x, b⟩ ↦
    if hb : b ∈ P then (E (x, ⟨b, hb⟩) : ℝ) else G₀ (x, ⟨b, hb⟩)
  have hF_mem : ∀ z : X × B, F_real z ∈ Set.Icc (0 : ℝ) 1 := by
    rintro ⟨x, b⟩; by_cases hb : b ∈ P
    · simp only [F_real, hb, ↓reduceDIte]; exact (E (x, ⟨b, hb⟩)).2
    · simp only [F_real, hb, ↓reduceDIte, hG₀_eq_sum]
      refine ⟨Finset.sum_nonneg fun i _ ↦ mul_nonneg (pou.nonneg i _) (E (x, q i)).2.1, ?_⟩
      calc ∑ i ∈ pou.finsupport ⟨b, hb⟩, pou i ⟨b, hb⟩ * (E (x, q i) : ℝ)
          ≤ ∑ i ∈ pou.finsupport ⟨b, hb⟩, pou i ⟨b, hb⟩ * 1 :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left (E (x, q i)).2.2 (pou.nonneg i _)
        _ = 1 := by simpa using pou.sum_finsupport (Set.mem_univ ⟨b, hb⟩)
  have hF_cont : Continuous F_real := by
    rw [continuous_iff_continuousAt]; rintro ⟨x₀, b₀⟩; by_cases hb₀ : b₀ ∈ P
    · let p₀ : P := ⟨b₀, hb₀⟩; rw [Metric.continuousAt_iff']; intro ε hε
      have hpre : (fun z : X × P ↦ (E z : ℝ)) ⁻¹' Metric.ball (E (x₀, p₀) : ℝ) ε ∈ 𝓝 (x₀, p₀) :=
        (continuous_subtype_val.comp E.continuous).continuousAt (Metric.ball_mem_nhds _ hε)
      rw [nhds_prod_eq] at hpre
      rcases Filter.mem_prod_iff.mp hpre with ⟨U, hU_nhds, V, hV_nhds, hUV⟩
      rcases Metric.mem_nhds_iff.mp hV_nhds with ⟨δ, hδ_pos, hδ_sub⟩
      have hball : U ×ˢ Metric.ball b₀ (δ / 4) ∈ 𝓝 (x₀, b₀) := by
        rw [nhds_prod_eq]
        exact Filter.prod_mem_prod hU_nhds (Metric.ball_mem_nhds b₀ (by linarith))
      filter_upwards [hball] with ⟨x, b⟩ ⟨hxU, hb_dist⟩
      rw [Real.dist_eq, show F_real (x₀, b₀) = (E (x₀, p₀) : ℝ) by simp [F_real, hb₀, p₀]]
      by_cases hb : b ∈ P
      · simp only [F_real, hb, ↓reduceDIte]
        have hp_mem_ball : (⟨b, hb⟩ : P) ∈ Metric.ball p₀ δ := by
          rw [Metric.mem_ball, Subtype.dist_eq]; linarith [Metric.mem_ball.mp hb_dist]
        exact Metric.mem_ball.mp (hUV ⟨hxU, hδ_sub hp_mem_ball⟩)
      · simp only [F_real, hb, ↓reduceDIte, hG₀_eq_sum]
        let u : U₀ := ⟨b, hb⟩; let S : Finset U₀ := pou.finsupport u
        have hsum_one : ∑ i ∈ S, pou i u = 1 := pou.sum_finsupport (Set.mem_univ u)
        have hS_ne : S.Nonempty := by
          by_contra hS_emp
          rw [Finset.not_nonempty_iff_eq_empty.mp hS_emp, Finset.sum_empty] at hsum_one
          norm_num at hsum_one
        have hterm_lt : ∀ i ∈ S,
            |pou i u * ((E (x, q i) : ℝ) - (E (x₀, p₀) : ℝ))| < pou i u * ε := fun i hiS ↦ by
          have hne_zero : pou i u ≠ 0 := (pou.mem_finsupport u).mp hiS
          have hpou_pos : 0 < pou i u := lt_of_le_of_ne (pou.nonneg i u) hne_zero.symm
          have hdbi : dist b i.1 < Metric.infDist i.1 P / 4 :=
            hpou_sub i (subset_tsupport _ hne_zero)
          have hinf_lb : 3 * Metric.infDist i.1 P < 4 * Metric.infDist b P := by
            linarith [Metric.infDist_le_infDist_add_dist (x := i.1) (y := b) (s := P),
              dist_comm b i.1]
          have hdbq : dist b (q i).1 < 3 * Metric.infDist b P := by
            linarith [dist_triangle b i.1 (q i).1, hp_dist i]
          have hq_mem_ball : q i ∈ Metric.ball p₀ δ := by
            rw [Metric.mem_ball, Subtype.dist_eq]
            linarith [Metric.infDist_le_dist_of_mem hb₀ (x := b),
              dist_triangle (q i).1 b b₀, Metric.mem_ball.mp hb_dist, dist_comm (q i).1 b]
          rw [abs_mul, abs_of_pos hpou_pos]
          exact mul_lt_mul_of_pos_left (Metric.mem_ball.mp (hUV ⟨hxU, hδ_sub hq_mem_ball⟩)) hpou_pos
        have hdiff_eq : (∑ i ∈ S, pou i u * (E (x, q i) : ℝ)) - (E (x₀, p₀) : ℝ) =
            ∑ i ∈ S, pou i u * ((E (x, q i) : ℝ) - (E (x₀, p₀) : ℝ)) := by
          simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum_one, one_mul]
        rw [hdiff_eq]
        calc |∑ i ∈ S, pou i u * ((E (x, q i) : ℝ) - (E (x₀, p₀) : ℝ))|
            ≤ ∑ i ∈ S, |pou i u * ((E (x, q i) : ℝ) - (E (x₀, p₀) : ℝ))| :=
              Finset.abs_sum_le_sum_abs _ _
          _ < ∑ i ∈ S, pou i u * ε := Finset.sum_lt_sum_of_nonempty hS_ne hterm_lt
          _ = ε := by rw [← Finset.sum_mul, hsum_one, one_mul]
    · have hcontOn : ContinuousOn F_real ((Set.univ : Set X) ×ˢ U₀) := by
        rw [continuousOn_iff_continuous_domRestrict]
        let ψ : ↥((Set.univ : Set X) ×ˢ U₀) → X × U₀ := fun z ↦ (z.1.1, ⟨z.1.2, z.2.2⟩)
        have hψ_cont : Continuous ψ := (continuous_fst.comp continuous_subtype_val).prodMk
          ((continuous_snd.comp continuous_subtype_val).subtype_mk fun z ↦ z.2.2)
        have heq_on : ((Set.univ : Set X) ×ˢ U₀).domRestrict F_real = G₀ ∘ ψ := by
          ext z; have hz' : z.1.2 ∉ P := z.2.2; simp [Set.domRestrict, F_real, hz', ψ]
        rw [heq_on]; exact hG₀_cont.comp hψ_cont
      exact hcontOn.continuousAt ((isOpen_univ.prod hP_closed.isOpen_compl).mem_nhds ⟨trivial, hb₀⟩)
  exact ⟨⟨fun z ↦ ⟨F_real z, hF_mem z⟩, hF_cont.subtype_mk hF_mem⟩,
    fun x p ↦ Subtype.ext (by simp [F_real, p.2])⟩

/-- Unbundled form of `TopologicalSpace.exists_continuous_prod_Icc_extension`. -/
theorem exists_continuous_prod_Icc_extension_of_continuous
    {X : Type u} {B : Type v} [TopologicalSpace X] [TopologicalSpace B] [MetrizableSpace B]
    {P : Set B} (hP_ne : P.Nonempty) (hP_closed : IsClosed P)
    {E : X × P → Set.Icc (0 : ℝ) 1} (hE : Continuous E) :
    ∃ F : X × B → Set.Icc (0 : ℝ) 1, Continuous F ∧ ∀ (x : X) (p : P), F (x, p.1) = E (x, p) :=
  let ⟨F, hF⟩ := exists_continuous_prod_Icc_extension hP_ne hP_closed ⟨E, hE⟩; ⟨F, F.continuous, hF⟩

/-- The universal parameter group $\mathbb{R}^X \times \mathbb{Z}^{X \times \mathbb{N}^+}$ endowed
with pointwise group operations and the product topology (with $\mathbb{Z}$ discrete). -/
@[expose] def UniversalParamGroup (X : Type u) : Type u := (X → ℝ) × (X × ℕ+ → ℤ)

namespace UniversalParamGroup
variable {X : Type u}
/-- Construct an element of `UniversalParamGroup X` from a real profile and integer modulus. -/
@[expose] def of (v : X → ℝ) (m : X × ℕ+ → ℤ) : UniversalParamGroup X := (v, m)
/-- Real-valued profile coordinate in $\mathbb{R}^X$. -/
@[expose] def fst (b : UniversalParamGroup X) : X → ℝ := Prod.fst b
/-- Discrete integer modulus coordinate in $\mathbb{Z}^{X \times \mathbb{N}^+}$. -/
@[expose] def snd (b : UniversalParamGroup X) : X × ℕ+ → ℤ := Prod.snd b
@[ext] theorem ext {a b : UniversalParamGroup X} (h₁ : a.fst = b.fst) (h₂ : a.snd = b.snd) :
    a = b := Prod.ext h₁ h₂
@[simp, grind =] lemma fst_of (v : X → ℝ) (m : X × ℕ+ → ℤ) : (of v m).fst = v := rfl
@[simp, grind =] lemma snd_of (v : X → ℝ) (m : X × ℕ+ → ℤ) : (of v m).snd = m := rfl
/-- Abelian group structure on `UniversalParamGroup X`. -/
instance instAddCommGroup : AddCommGroup (UniversalParamGroup X) :=
  inferInstanceAs (AddCommGroup ((X → ℝ) × (X × ℕ+ → ℤ)))
/-- Product topology on `UniversalParamGroup X`. -/
instance instTopologicalSpace : TopologicalSpace (UniversalParamGroup X) :=
  inferInstanceAs (TopologicalSpace ((X → ℝ) × (X × ℕ+ → ℤ)))
/-- `UniversalParamGroup X` is a topological additive group for every type $X$. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (UniversalParamGroup X) :=
  inferInstanceAs (IsTopologicalAddGroup ((X → ℝ) × (X × ℕ+ → ℤ)))
/-- `UniversalParamGroup X` is Tychonoff ($T_{3\frac{1}{2}}$) for every type $X$. -/
instance instT35Space : T35Space (UniversalParamGroup X) :=
  inferInstanceAs (T35Space ((X → ℝ) × (X × ℕ+ → ℤ)))
/-- For countable $X$, `UniversalParamGroup X` is a Polish space. -/
instance instPolishSpace [Countable X] : PolishSpace (UniversalParamGroup X) :=
  inferInstanceAs (PolishSpace ((X → ℝ) × (X × ℕ+ → ℤ)))
@[simp, grind =] lemma fst_zero : (0 : UniversalParamGroup X).fst = 0 := rfl
@[simp, grind =] lemma snd_zero : (0 : UniversalParamGroup X).snd = 0 := rfl
@[simp, grind =] lemma fst_add (a b : UniversalParamGroup X) : (a + b).fst = a.fst + b.fst := rfl
@[simp, grind =] lemma snd_add (a b : UniversalParamGroup X) : (a + b).snd = a.snd + b.snd := rfl
@[simp, grind =] lemma fst_neg (a : UniversalParamGroup X) : (-a).fst = -a.fst := rfl
@[simp, grind =] lemma snd_neg (a : UniversalParamGroup X) : (-a).snd = -a.snd := rfl
/-- Topological additive group isomorphism to
$(X \to \mathbb{R}) \times (X \times \mathbb{N}^+ \to \mathbb{Z})$. -/
@[expose] def continuousAddEquivProd (X : Type u) :
    UniversalParamGroup X ≃ₜ+ (X → ℝ) × (X × ℕ+ → ℤ) := ContinuousAddEquiv.refl _
@[simp, grind =] lemma continuousAddEquivProd_apply (b : UniversalParamGroup X) :
    continuousAddEquivProd X b = (b.fst, b.snd) := rfl
@[simp, grind =] lemma continuousAddEquivProd_symm_apply (p : (X → ℝ) × (X × ℕ+ → ℤ)) :
    (continuousAddEquivProd X).symm p = of p.1 p.2 := rfl
/-- Continuity of `UniversalParamGroup.fst`. -/
@[fun_prop] theorem continuous_fst : Continuous (fst : UniversalParamGroup X → X → ℝ) :=
  _root_.continuous_fst
/-- Continuity of `UniversalParamGroup.snd`. -/
@[fun_prop] theorem continuous_snd : Continuous (snd : UniversalParamGroup X → X × ℕ+ → ℤ) :=
  _root_.continuous_snd
/-- Joint continuity of `UniversalParamGroup.of`. -/
theorem continuous_of {Y : Type*} [TopologicalSpace Y] {f : Y → X → ℝ} {g : Y → X × ℕ+ → ℤ}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun y : Y ↦ of (f y) (g y)) :=
  hf.prodMk hg
/-- Continuous real-valued functions separate points of `UniversalParamGroup X`. -/
theorem separatesPoints_continuous_real (X : Type u) :
    SeparatesPoints {f : UniversalParamGroup X → ℝ | Continuous f} :=
  separatesPoints_continuous_of_t35Space
end UniversalParamGroup

/-- Every `UniversalParamGroup X` is semiregular. -/
theorem isSemiregularSpace_universalParamGroup (X : Type u) :
    IsSemiregularSpace (UniversalParamGroup X) := inferInstance
/-- Tychonoff instance on `Multiplicative (UniversalParamGroup X)`. -/
instance instT35SpaceMultiplicativeUniversalParamGroup (X : Type u) :
    T35Space (Multiplicative (UniversalParamGroup X)) :=
  (Homeomorph.ofAdd (X := UniversalParamGroup X)).symm.isEmbedding.t35Space
/-- Polish space instance on `Multiplicative (UniversalParamGroup X)` for countable $X$. -/
instance instPolishSpaceMultiplicativeUniversalParamGroup (X : Type u) [Countable X] :
    PolishSpace (Multiplicative (UniversalParamGroup X)) :=
  (Homeomorph.ofAdd (X := UniversalParamGroup X)).symm.isClosedEmbedding.polishSpace

private lemma exists_two_zpow_neg_lt (ε : ℝ) (hε : 0 < ε) : ∃ k : ℕ+, (2 : ℝ) ^ (-(k : ℤ)) < ε := by
  rcases exists_nat_one_div_lt hε with ⟨n, hn⟩; refine ⟨⟨n + 1, Nat.succ_pos n⟩, ?_⟩
  have hpow_gt : ((n + 1 : ℕ) : ℝ) < (2 : ℝ) ^ (n + 1) := by exact_mod_cast Nat.lt_two_pow_self
  have hinv_lt : ((2 : ℝ) ^ (n + 1))⁻¹ < 1 / ((n : ℝ) + 1) := by
    have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; rfl
    rw [one_div, ← hcast]; exact inv_strictAnti₀ (by positivity) hpow_gt
  have hzpow : (2 : ℝ) ^ (-((⟨n + 1, Nat.succ_pos n⟩ : ℕ+) : ℤ)) = ((2 : ℝ) ^ (n + 1))⁻¹ := by
    change (2 : ℝ) ^ (-((n + 1 : ℕ) : ℤ)) = ((2 : ℝ) ^ (n + 1))⁻¹; rw [zpow_neg, zpow_natCast]
  exact (hzpow.trans_lt hinv_lt).trans hn

private lemma exists_universal_continuousMap_Icc_core
    (X : Type u) [TopologicalSpace X] [Countable X] [FirstCountableTopology X] :
    ∃ F : C(X × UniversalParamGroup X, Set.Icc (0 : ℝ) 1),
      ∀ g : C(X, Set.Icc (0 : ℝ) 1), ∃ b : UniversalParamGroup X, ∀ x : X, F (x, b) = g x := by
  classical
  choose U hU_open hU_mem hU_basis using fun x : X ↦
    let ⟨B, hB⟩ := (𝓝 x).exists_antitone_basis
    (⟨fun m : ℕ+ ↦ interior (B (m.val - 1)), fun _ ↦ isOpen_interior,
      fun m ↦ mem_interior_iff_mem_nhds.mpr (hB.1.mem_of_mem (i := m.val - 1) trivial),
      fun O hO ↦ let ⟨n, _, hnO⟩ := (hB.1.mem_iff' O).mp hO
        ⟨⟨n + 1, Nat.succ_pos n⟩, by simpa using interior_subset.trans hnO⟩⟩ :
      ∃ U : ℕ+ → Set X, (∀ m, IsOpen (U m)) ∧ (∀ m, x ∈ U m) ∧ ∀ O ∈ 𝓝 x, ∃ m, U m ⊆ O)
  let P : Set (UniversalParamGroup X) :=
    {b | (∀ x : X, b.fst x ∈ Set.Icc (0 : ℝ) 1) ∧ (∀ p : X × ℕ+, (1 : ℤ) ≤ b.snd p) ∧
      ∀ (x : X) (k m : ℕ+), b.snd (x, k) = (m : ℤ) →
        ∀ y ∈ U x m, |b.fst y - b.fst x| ≤ (2 : ℝ) ^ (-(k : ℤ))}
  have hP_ne : P.Nonempty := ⟨UniversalParamGroup.of (fun _ ↦ 0) (fun _ ↦ 1),
    fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ le_rfl, fun _ _ _ _ _ _ ↦ by
      simp only [UniversalParamGroup.fst_of, sub_self, abs_zero]; exact (zpow_pos zero_lt_two _).le⟩
  have hP_closed : IsClosed P := by
    have hP_eq : P = (⋂ x : X, {b : UniversalParamGroup X | b.fst x ∈ Set.Icc (0 : ℝ) 1}) ∩
        ((⋂ p : X × ℕ+, (fun b : UniversalParamGroup X ↦ b.snd p) ⁻¹' {z : ℤ | 1 ≤ z}) ∩
          ⋂ (x : X) (k : ℕ+) (m : ℕ+) (y : U x m),
            (((fun b : UniversalParamGroup X ↦ b.snd (x, k)) ⁻¹' {z : ℤ | z ≠ (m : ℤ)}) ∪
              {b : UniversalParamGroup X | |b.fst y.1 - b.fst x| ≤ (2 : ℝ) ^ (-(k : ℤ))})) := by
      ext b; simp only [P, Set.mem_inter_iff, Set.mem_iInter, Set.mem_union, Set.mem_preimage,
        Set.mem_ofPred_eq]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, fun x k m y ↦ ?_⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2,
        fun x k m hm y hy ↦ (h3 x k m ⟨y, hy⟩).resolve_left (not_not.mpr hm)⟩⟩
      by_cases hm : b.snd (x, k) = (m : ℤ)
      · exact Or.inr (h3 x k m hm y.1 y.2)
      · exact Or.inl hm
    rw [hP_eq]; exact IsClosed.inter
      (isClosed_iInter fun x ↦
        isClosed_Icc.preimage ((continuous_apply x).comp UniversalParamGroup.continuous_fst))
      (IsClosed.inter
        (isClosed_iInter fun p ↦ (isClosed_discrete {z : ℤ | 1 ≤ z}).preimage
          ((continuous_apply p).comp UniversalParamGroup.continuous_snd))
        (isClosed_iInter fun x ↦ isClosed_iInter fun k ↦ isClosed_iInter fun m ↦
          isClosed_iInter fun y ↦ IsClosed.union
            ((isClosed_discrete {z : ℤ | z ≠ (m : ℤ)}).preimage
              ((continuous_apply (x, k)).comp UniversalParamGroup.continuous_snd))
            (isClosed_le ((((continuous_apply y.1).comp UniversalParamGroup.continuous_fst).sub
              ((continuous_apply x).comp UniversalParamGroup.continuous_fst)).abs)
              continuous_const)))
  let E_fun : X × P → Set.Icc (0 : ℝ) 1 := fun ⟨x, p⟩ ↦ ⟨p.1.fst x, p.2.1 x⟩
  have hE_cont : Continuous E_fun := by
    refine Continuous.subtype_mk ?_ fun ⟨x, p⟩ ↦ p.2.1 x
    rw [continuous_iff_continuousAt]; rintro ⟨x₀, p₀⟩; rw [Metric.continuousAt_iff']; intro ε hε
    rcases exists_two_zpow_neg_lt (ε / 2) (half_pos hε) with ⟨k, hk⟩
    have hm₀_ge : (1 : ℤ) ≤ p₀.1.snd (x₀, k) := p₀.2.2.1 (x₀, k)
    let m₀ : ℕ+ := ⟨(p₀.1.snd (x₀, k)).toNat, by omega⟩
    have hm₀_eq : p₀.1.snd (x₀, k) = (m₀ : ℤ) := by
      change p₀.1.snd (x₀, k) = ((p₀.1.snd (x₀, k)).toNat : ℤ); omega
    let VP : Set P := {p : P | p.1.snd (x₀, k) = (m₀ : ℤ) ∧ |p.1.fst x₀ - p₀.1.fst x₀| < ε / 2}
    have hVP_open : IsOpen VP := IsOpen.inter
      ((isOpen_discrete {(m₀ : ℤ)}).preimage ((continuous_apply (x₀, k)).comp
        (UniversalParamGroup.continuous_snd.comp continuous_subtype_val)))
      (isOpen_lt ((((continuous_apply x₀).comp
        (UniversalParamGroup.continuous_fst.comp continuous_subtype_val)).sub
        continuous_const).abs) continuous_const)
    have hprod_nhds : U x₀ m₀ ×ˢ VP ∈ 𝓝 (x₀, p₀) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod ((hU_open x₀ m₀).mem_nhds (hU_mem x₀ m₀))
        (hVP_open.mem_nhds ⟨hm₀_eq, by simp [half_pos hε]⟩)
    filter_upwards [hprod_nhds] with ⟨x, p⟩ ⟨hxU, hpVP⟩
    rw [Real.dist_eq]; linarith [p.2.2.2 x₀ k m₀ hpVP.1 x hxU,
      abs_sub_le (p.1.fst x) (p.1.fst x₀) (p₀.1.fst x₀), hpVP.2]
  rcases exists_continuous_prod_Icc_extension hP_ne hP_closed ⟨E_fun, hE_cont⟩ with ⟨F, hF_ext⟩
  refine ⟨F, fun g ↦ ?_⟩
  have hmod : ∀ (x : X) (k : ℕ+),
      ∃ m : ℕ+, ∀ y ∈ U x m, |(g y : ℝ) - (g x : ℝ)| ≤ (2 : ℝ) ^ (-(k : ℤ)) := fun x k ↦
    let ⟨m, hm⟩ := hU_basis x _ ((continuous_subtype_val.comp g.continuous).continuousAt
      (Metric.closedBall_mem_nhds (g x : ℝ) (zpow_pos zero_lt_two (-(k : ℤ)))))
    ⟨m, fun y hy ↦ Metric.mem_closedBall.mp (hm hy)⟩
  choose m_mod hm_mod using hmod
  let bg : UniversalParamGroup X :=
    UniversalParamGroup.of (fun x ↦ (g x : ℝ)) (fun p ↦ (m_mod p.1 p.2 : ℤ))
  have hbg : bg ∈ P := by
    refine ⟨fun x ↦ (g x).2, fun p ↦ ?_, fun x k m hm y hy ↦ ?_⟩
    · change (1 : ℤ) ≤ ((m_mod p.1 p.2 : ℕ) : ℤ)
      have hpos : 0 < (m_mod p.1 p.2 : ℕ) := (m_mod p.1 p.2).pos; omega
    · have hm' : ((m_mod x k : ℕ) : ℤ) = (m : ℤ) := hm
      have hmeq : m_mod x k = m := PNat.eq (Nat.cast_inj.mp hm'); subst hmeq; exact hm_mod x k y hy
  exact ⟨bg, fun x ↦ (hF_ext x ⟨bg, hbg⟩).trans (Subtype.ext rfl)⟩

/-- Canonical universal continuous map $F \in C(X \times \mathrm{UniversalParamGroup}(X), [0, 1])$
whose slices exhaust $C(X, [0, 1])$ for any countable first-countable space $X$. -/
noncomputable def universalContinuousMapIcc
    (X : Type u) [TopologicalSpace X] [Countable X] [FirstCountableTopology X] :
    C(X × UniversalParamGroup X, Set.Icc (0 : ℝ) 1) :=
  (exists_universal_continuousMap_Icc_core X).choose

/-- Every $g \in C(X, [0, 1])$ on a countable first-countable space $X$ occurs as a slice of
`TopologicalSpace.universalContinuousMapIcc X`. -/
theorem exists_universalContinuousMapIcc_eq
    {X : Type u} [TopologicalSpace X] [Countable X] [FirstCountableTopology X]
    (g : C(X, Set.Icc (0 : ℝ) 1)) :
    ∃ b : UniversalParamGroup X, ∀ x : X, universalContinuousMapIcc X (x, b) = g x :=
  (exists_universal_continuousMap_Icc_core X).choose_spec g

private lemma setOf_exists_universalContinuousMapIcc_eq
    (X : Type u) [TopologicalSpace X] [Countable X] [FirstCountableTopology X] :
    {g : X → Set.Icc (0 : ℝ) 1 |
      ∃ b : UniversalParamGroup X, ∀ x : X, universalContinuousMapIcc X (x, b) = g x} =
      {g : X → Set.Icc (0 : ℝ) 1 | Continuous g} := by
  ext g; refine ⟨fun ⟨b, hb⟩ ↦ (funext fun x ↦ (hb x).symm) ▸
    (universalContinuousMapIcc X).continuous.comp (continuous_id.prodMk continuous_const),
    fun hg ↦ exists_universalContinuousMapIcc_eq ⟨g, hg⟩⟩

/-- Universal $[0, 1]$-valued slice function over the Polish abelian topological group
`UniversalParamGroup X` for a nonempty countable first-countable space $X$. -/
theorem exists_universal_continuousMap_Icc
    (X : Type u) [TopologicalSpace X] [Nonempty X] [Countable X] [FirstCountableTopology X] :
    ∃ F : C(X × UniversalParamGroup X, Set.Icc (0 : ℝ) 1),
      {g : X → Set.Icc (0 : ℝ) 1 | ∃ b : UniversalParamGroup X, ∀ x : X, F (x, b) = g x} =
        {g : X → Set.Icc (0 : ℝ) 1 | Continuous g} ∧
      Set.range (fun b : UniversalParamGroup X ↦ (F.comp .prodSwap).curry b) = Set.univ := by
  have _ : Nonempty X := ‹_›
  refine ⟨universalContinuousMapIcc X, setOf_exists_universalContinuousMapIcc_eq X, ?_⟩
  ext g; simp only [Set.mem_range, Set.mem_univ, iff_true]
  exact let ⟨b, hb⟩ := exists_universalContinuousMapIcc_eq g; ⟨b, ContinuousMap.ext hb⟩

/-- Multiplicative counterpart of `exists_universal_continuousMap_Icc` over the Polish commutative
topological group `Multiplicative (UniversalParamGroup X)`. -/
theorem exists_universal_continuousMap_Icc_mul
    (X : Type u) [TopologicalSpace X] [Nonempty X] [Countable X] [FirstCountableTopology X] :
    ∃ F : C(X × Multiplicative (UniversalParamGroup X), Set.Icc (0 : ℝ) 1),
      {g : X → Set.Icc (0 : ℝ) 1 |
        ∃ b : Multiplicative (UniversalParamGroup X), ∀ x : X, F (x, b) = g x} =
        {g : X → Set.Icc (0 : ℝ) 1 | Continuous g} ∧
      Set.range (fun b : Multiplicative (UniversalParamGroup X) ↦
        (F.comp .prodSwap).curry b) = Set.univ := by
  have _ : Nonempty X := ‹_›
  let toAddC : C(Multiplicative (UniversalParamGroup X), UniversalParamGroup X) :=
    ⟨Multiplicative.toAdd, continuous_toAdd⟩
  let toAddMap : C(X × Multiplicative (UniversalParamGroup X), X × UniversalParamGroup X) :=
    ContinuousMap.prodMk .fst (toAddC.comp .snd)
  refine ⟨(universalContinuousMapIcc X).comp toAddMap, ?_, ?_⟩
  · rw [← setOf_exists_universalContinuousMapIcc_eq X]; ext g; simp only [Set.mem_ofPred_eq]
    exact ⟨fun ⟨b, hb⟩ ↦ ⟨Multiplicative.toAdd b, fun x ↦ by simpa [toAddMap, toAddC] using hb x⟩,
      fun ⟨b, hb⟩ ↦ ⟨Multiplicative.ofAdd b, fun x ↦ by simpa [toAddMap, toAddC] using hb x⟩⟩
  · ext g; simp only [Set.mem_range, Set.mem_univ, iff_true]
    rcases exists_universalContinuousMapIcc_eq g with ⟨b, hb⟩
    exact ⟨Multiplicative.ofAdd b, ContinuousMap.ext fun x ↦ by simpa [toAddMap, toAddC] using hb x⟩

/-- Unrestricted evaluation $\mathrm{ev} : X \times [0, 1]^X \to [0, 1]$ with respect to the
product topology on $[0, 1]^X$ is jointly continuous if and only if $X$ is discrete. -/
theorem continuous_unrestrictedEval_Icc_iff_discreteTopology
    (X : Type u) [TopologicalSpace X] :
    Continuous (fun p : X × (X → Set.Icc (0 : ℝ) 1) ↦ p.2 p.1) ↔ DiscreteTopology X := by
  classical
  refine ⟨fun hev ↦ discreteTopology_iff_forall_isOpen.mpr fun s ↦ ?_, fun _ ↦ ?_⟩
  · let vs : X → Set.Icc (0 : ℝ) 1 := fun x ↦
      if x ∈ s then (⟨1, Set.right_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1)
      else (⟨0, Set.left_mem_Icc.mpr zero_le_one⟩ : Set.Icc (0 : ℝ) 1)
    have hslice : Continuous vs := hev.comp (continuous_id.prodMk (continuous_const (y := vs)))
    have hpre : vs ⁻¹' {t : Set.Icc (0 : ℝ) 1 | (1 / 2 : ℝ) < (t : ℝ)} = s := by
      ext x; by_cases hxs : x ∈ s
      · simp [vs, hxs]; norm_num
      · simp [vs, hxs]
    exact hpre ▸ (isOpen_Ioi.preimage continuous_subtype_val).preimage hslice
  · rw [continuous_iff_continuousAt]; rintro ⟨x₀, v₀⟩; rw [ContinuousAt, Filter.tendsto_def]
    intro O hO
    have hprod : ({x₀} : Set X) ×ˢ (Function.eval x₀ ⁻¹' O) ∈ 𝓝 (x₀, v₀) := by
      rw [nhds_prod_eq]; exact Filter.prod_mem_prod ((isOpen_discrete {x₀}).mem_nhds rfl)
        ((continuous_apply x₀).continuousAt hO)
    refine Filter.mem_of_superset hprod fun ⟨x, v⟩ ⟨hx, hv⟩ ↦ ?_
    have hxeq : x = x₀ := Set.mem_singleton_iff.mp hx; change v x ∈ O; exact hxeq ▸ hv

/-- Non-discreteness witness on $\mathbb{R}$: unrestricted evaluation
$\mathbb{R} \times [0, 1]^{\mathbb{R}} \to [0, 1]$ is not continuous for the product topology. -/
theorem not_continuous_unrestrictedEval_Icc_real :
    ¬ Continuous (fun p : ℝ × (ℝ → Set.Icc (0 : ℝ) 1) ↦ p.2 p.1) := by
  rw [continuous_unrestrictedEval_Icc_iff_discreteTopology]; intro hdisc
  rcases Metric.isOpen_iff.mp (@isOpen_discrete ℝ _ hdisc {(0 : ℝ)}) 0 rfl with ⟨ε, hε, hsub⟩
  have hmem : ε / 2 ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]; linarith
  have heq : ε / 2 = 0 := hsub hmem; linarith

/-- If $Y$ is a Tychonoff ($T_{3\frac{1}{2}}$) space and $a : Y \to L$ is a continuous map into an
arbitrary topological space $L$ through which every $\varphi \in C(Y, [0, 1])$ factors as
$\varphi = u \circ a$ for some $u \in C(L, [0, 1])$, then $a$ is a topological embedding. -/
theorem isEmbedding_of_forall_continuousMap_Icc_comp
    {Y : Type u} {L : Type v} [TopologicalSpace Y] [T35Space Y] [TopologicalSpace L]
    {a : Y → L} (ha : Continuous a)
    (hfactor : ∀ φ : C(Y, Set.Icc (0 : ℝ) 1),
      ∃ u : C(L, Set.Icc (0 : ℝ) 1), ∀ y : Y, φ y = u (a y)) :
    Topology.IsEmbedding a := by
  refine ⟨⟨le_antisymm (continuous_iff_le_induced.mp ha) ?_⟩, ?_⟩
  · intro U hU
    have hW_ex : ∀ y₀ ∈ U, ∃ W : Set L, IsOpen W ∧ a y₀ ∈ W ∧ a ⁻¹' W ⊆ U := fun y₀ hy₀ ↦ by
      rcases CompletelyRegularSpace.completely_regular_isOpen y₀ U hU hy₀ with
        ⟨φ_fun, hφ_cont, hφ_y₀, hφ_compl⟩
      rcases hfactor ⟨φ_fun, hφ_cont⟩ with ⟨u, hu⟩
      refine ⟨{t : L | (u t : ℝ) < 1},
        isOpen_Iio.preimage (continuous_subtype_val.comp u.continuous), ?_, fun y hy ↦ ?_⟩
      · have h0 : (u (a y₀) : ℝ) = 0 := by simpa [hφ_y₀] using congrArg Subtype.val (hu y₀).symm
        change (u (a y₀) : ℝ) < 1; linarith
      · by_contra hyU
        have hu1 : (u (a y) : ℝ) = 1 := by
          simpa [hφ_compl hyU] using congrArg Subtype.val (hu y).symm
        have hlt : (u (a y) : ℝ) < 1 := hy; linarith
    choose W hW_open hay₀ hW_sub using hW_ex
    refine ⟨⋃ (y₀ : Y) (hy₀ : y₀ ∈ U), W y₀ hy₀,
      isOpen_iUnion fun y₀ ↦ isOpen_iUnion fun hy₀ ↦ hW_open y₀ hy₀,
      Set.Subset.antisymm (fun y hy ↦ let ⟨y₀, hy₀, hyW⟩ := Set.mem_iUnion₂.mp hy
        hW_sub y₀ hy₀ hyW) (fun y hy ↦ Set.mem_iUnion₂.mpr ⟨y, hy, hay₀ y hy⟩)⟩
  · intro y₁ y₂ hay; by_contra hne
    rcases separatesPoints_continuous_of_t35Space_Icc hne with ⟨φ_fun, hφ_cont, hφ_ne⟩
    rcases hfactor ⟨φ_fun, hφ_cont⟩ with ⟨u, hu⟩
    exact hφ_ne ((hu y₁).trans ((congrArg u hay).trans (hu y₂).symm))

end TopologicalSpace

end Papers.arxiv_2610_15385
