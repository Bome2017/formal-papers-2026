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
public import Papers.arxiv_2610_15385.Reflections
public import Papers.arxiv_2610_15385.UniversalExtension

import PaperLib.Topology.Metrizable.HilbertCube
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Topology.Metrizable.Basic

/-!
# Symmetry Transfer and Factorizations of Countable Semitopological Groups

This module formalizes Section 4 (Theorems/Propositions/Corollaries 4.2–4.6) of
`arXiv:2610.15385v1`:

- **Theorem 4.2**: For any quasitopological group $G$,
  $(\mathcal{X}, \mathbb{SG}(\mathcal{P}))$-factorizability coincides with
  $(\mathcal{X}, \mathbb{QG}(\mathcal{P}))$-factorizability whenever $\mathcal{P}$ is preserved
  by subspaces (`IsEmbedding` / `IsInducing`) and finite products, via the symmetrization
  $H \mapsto H^*$ preserving the underlying homomorphism, its kernel, and the target map.
- **Corollary 4.3**: Affirmative answers to Tkachenko's Problems 6.6 and 6.7:
  for every quasitopological group $G$ (without separation assumptions),
  $(\mathbb{R}, \mathbb{FCSG})$-factorizability is equivalent to
  $(\mathbb{R}, \mathbb{FCQG})$-factorizability, and
  $(\mathbb{R}, \mathbb{SCSG})$-factorizability is equivalent to
  $(\mathbb{R}, \mathbb{SCQG})$-factorizability.
- **Corollary 4.4**: The same symmetry transfer holds for arbitrary
  $\mathcal{X}$ and target conditions given by metrizability, $\chi(H) \le \kappa$,
  $w(H) \le \kappa$, or $\mathrm{nw}(H) \le \kappa$ ($\kappa \ge \aleph_0$), optionally
  conjoined with $T_2$, $T_3$, or $T_{3\frac{1}{2}}$.
- **Proposition 4.5**: Every countable family
  $\mathcal{F} \subseteq C(H, \mathbb{R})$ on a countable semitopological (resp. quasitopological)
  group $H$ factors continuously through a continuous surjective homomorphism onto a
  second-countable Tychonoff semitopological (resp. quasitopological) group $L$, constructed by
  quotienting by the normal subgroup of two-sided orbit stabilizers of $\mathcal{F}$.
- **Theorem 4.6**: Every countable semitopological group is
  $(X, \mathbb{SCSG}_t)$-factorizable and every countable quasitopological group is
  $(X, \mathbb{SCQG}_t)$-factorizable for $X = \mathbb{R}$ and for every separable metrizable
  space $X$.

## Main declarations

- `Papers.arxiv_2610_15385.SemitopologicalGroup.factorsThrough_isQGOf_of_isSGOf_exact`,
  `Papers.arxiv_2610_15385.SemitopologicalGroup.isClassFactorizable_isSGOf_iff_isQGOf`,
  `Papers.arxiv_2610_15385.SemitopologicalAddGroup.isClassFactorizable_isSGOf_iff_isQGOf`:
  symmetrization transfer of $(\mathcal{X}, \mathbb{SG}(\mathcal{P}))$-factorizability to
  $(\mathcal{X}, \mathbb{QG}(\mathcal{P}))$-factorizability (Theorem 4.2).
- `Papers.arxiv_2610_15385.SemitopologicalGroup.isSpaceFactorizable_real_isFCSG_iff_isFCQG`,
  `Papers.arxiv_2610_15385.SemitopologicalGroup.isSpaceFactorizable_real_isSCSG_iff_isSCQG`:
  equivalence of $(\mathbb{R}, \mathbb{FCSG})$ / $(\mathbb{R}, \mathbb{FCQG})$ and
  $(\mathbb{R}, \mathbb{SCSG})$ / $(\mathbb{R}, \mathbb{SCQG})$ factorizability (Corollary 4.3).
- `Papers.arxiv_2610_15385.SemitopologicalGroup.isClassFactorizable_metrizable_isSGOf_iff_isQGOf`,
  `SemitopologicalGroup.isClassFactorizable_pointCharacter_le_isSGOf_iff_isQGOf`,
  `SemitopologicalGroup.isClassFactorizable_topologicalWeight_le_isSGOf_iff_isQGOf`,
  `SemitopologicalGroup.isClassFactorizable_networkWeight_le_isSGOf_iff_isQGOf`:
  symmetry transfer for metrizability and cardinal invariants with separation axioms
  (Corollary 4.4).
- `Papers.arxiv_2610_15385.SemitopologicalGroup.exists_countable_family_factorization`,
  `Papers.arxiv_2610_15385.SemitopologicalGroup.exists_countable_family_factorization_isSCQGTych`:
  simultaneous continuous factorization of countable real-valued families on countable
  semitopological and quasitopological groups (Proposition 4.5).
- `Papers.arxiv_2610_15385.SemitopologicalGroup.isSpaceFactorizable_real_isSCSGTych_of_countable`,
  `Papers.arxiv_2610_15385.SemitopologicalGroup.isSpaceFactorizable_real_isSCQGTych_of_countable`,
  `SemitopologicalGroup.isSpaceFactorizable_separable_metrizable_isSCSGTych_of_countable`,
  `SemitopologicalGroup.isSpaceFactorizable_separable_metrizable_isSCQGTych_of_countable`:
  factorizability of countable semitopological and quasitopological groups with respect to
  $\mathbb{R}$ and separable metrizable spaces (Theorem 4.6).

## Source correspondence

In `arXiv:2610.15385v1` (`factorizable-semitopological-groups.tex`):
- Theorem 4.2:
  `SemitopologicalGroup.factorsThrough_isQGOf_of_isSGOf_exact`,
  `SemitopologicalGroup.factorsThrough_isQGOf_of_isSGOf_exact_of_isEmbedding`,
  `SemitopologicalGroup.isSpaceFactorizable_isSGOf_iff_isQGOf`,
  `SemitopologicalGroup.isClassFactorizable_isSGOf_iff_isQGOf`,
  `SemitopologicalAddGroup.isSpaceFactorizable_isSGOf_iff_isQGOf`,
  `SemitopologicalAddGroup.isClassFactorizable_isSGOf_iff_isQGOf`.
- Corollary 4.3:
  `SemitopologicalGroup.isSpaceFactorizable_real_isFCSG_iff_isFCQG`,
  `SemitopologicalGroup.isClassFactorizable_real_isFCSG_iff_isFCQG`,
  `SemitopologicalGroup.isSpaceFactorizable_real_isSCSG_iff_isSCQG`,
  `SemitopologicalGroup.isClassFactorizable_real_isSCQG_iff_isSCQG` (and additive counterparts).
- Corollary 4.4:
  `SemitopologicalGroup.isClassFactorizable_metrizable_isSGOf_iff_isQGOf`,
  `SemitopologicalGroup.isClassFactorizable_pointCharacter_le_isSGOf_iff_isQGOf`,
  `SemitopologicalGroup.isClassFactorizable_spaceCharacter_le_isSGOf_iff_isQGOf`,
  `SemitopologicalGroup.isClassFactorizable_topologicalWeight_le_isSGOf_iff_isQGOf`,
  `SemitopologicalGroup.isClassFactorizable_networkWeight_le_isSGOf_iff_isQGOf`,
  and separation-retention theorems `isClassFactorizable_isSGOf_and_t2Space_iff_isQGOf_and_t2Space`,
  `isClassFactorizable_isSGOf_and_t3Space_iff_isQGOf_and_t3Space`,
  `isClassFactorizable_isSGOf_and_t35Space_iff_isQGOf_and_t35Space`.
- Proposition 4.5:
  `SemitopologicalGroup.exists_countable_family_factorization`,
  `SemitopologicalGroup.exists_countable_family_factorization_isSCQGTych`
  (and additive counterparts).
- Theorem 4.6:
  `SemitopologicalGroup.isSpaceFactorizable_real_isSCSGTych_of_countable`,
  `SemitopologicalGroup.isSpaceFactorizable_real_isSCQGTych_of_countable`,
  `SemitopologicalGroup.isSpaceFactorizable_separable_metrizable_isSCSGTych_of_countable`,
  `SemitopologicalGroup.isSpaceFactorizable_separable_metrizable_isSCQGTych_of_countable`,
  `SemitopologicalGroup.isClassFactorizable_separable_metrizable_isSCSGTych_of_countable`,
  `SemitopologicalGroup.isClassFactorizable_separable_metrizable_isSCQGTych_of_countable`
  (and additive counterparts).

## Formalization Notes

None.
-/

public section

universe u v

namespace Papers.arxiv_2610_15385

open Cardinal Filter Set Topology _root_.TopologicalSpace

section MultiplicativeTransportAux

private lemma mulSepMulOfAdd (H : Type u) [Add H] [t : TopologicalSpace H]
    [SeparatelyContinuousAdd H] :
    @SeparatelyContinuousMul (Multiplicative H) t _ :=
  @SeparatelyContinuousMul.mk (Multiplicative H) t _
    (fun {a} ↦ by
      change @Continuous H H t t (fun x ↦ Multiplicative.toAdd a + x)
      exact continuous_const_add (Multiplicative.toAdd a))
    (fun {a} ↦ by
      change @Continuous H H t t (fun x ↦ x + Multiplicative.toAdd a)
      exact continuous_add_const (Multiplicative.toAdd a))

private lemma mulContInvOfNeg (H : Type u) [Neg H] [t : TopologicalSpace H] [ContinuousNeg H] :
    @ContinuousInv (Multiplicative H) t _ :=
  @ContinuousInv.mk (Multiplicative H) t _ (by
    change @Continuous H H t t Neg.neg
    exact continuous_neg)

private lemma addSepAddOfMul (L : Type u) [Mul L] [t : TopologicalSpace L]
    [SeparatelyContinuousMul L] :
    @SeparatelyContinuousAdd (Additive L) t _ :=
  @SeparatelyContinuousAdd.mk (Additive L) t _
    (fun {a} ↦ by
      change @Continuous L L t t (fun x ↦ Additive.toMul a * x)
      exact continuous_const_mul (Additive.toMul a))
    (fun {a} ↦ by
      change @Continuous L L t t (fun x ↦ x * Additive.toMul a)
      exact continuous_mul_const (Additive.toMul a))

private lemma addContNegOfInv (L : Type u) [Inv L] [t : TopologicalSpace L] [ContinuousInv L] :
    @ContinuousNeg (Additive L) t _ :=
  @ContinuousNeg.mk (Additive L) t _ (by
    change @Continuous L L t t Inv.inv
    exact continuous_inv)

end MultiplicativeTransportAux

section SymmetrizationAux

namespace Symmetrized

/-- If $p : G \to* H$ is surjective, then its symmetrized lift $p^* : G \to* H^*$ is
surjective. -/
theorem surjective_symmetrizedLift {G H : Type u} [Group G] [Group H] {p : G →* H}
    (hp : Function.Surjective p) : Function.Surjective (symmetrizedLift p) := fun y ↦
  let ⟨g, hg⟩ := hp y.toSymm
  ⟨g, toSymm_injective hg⟩

/-- The symmetrized lift $p^* : G \to* H^*$ has the exact same kernel as $p : G \to* H$. -/
theorem ker_symmetrizedLift {G H : Type u} [Group G] [Group H] (p : G →* H) :
    (symmetrizedLift p).ker = p.ker :=
  Subgroup.ext fun _ ↦
    ⟨fun hg ↦ congrArg toSymm hg, fun hg ↦ toSymm_injective hg⟩

/-- Any topological property $\mathcal{P}$ preserved by embeddings (`IsEmbedding`) and binary
products transfers from $H$ to $H^*$. -/
theorem property_of_isEmbedding_of_prod
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    {H : Type u} [Inv H] [TopologicalSpace H] (hH : P H) :
    P (Symmetrized H) :=
  hsub (isEmbedding_diag H) (hprod hH)

end Symmetrized

end SymmetrizationAux

section TransferSymmetry

namespace SemitopologicalGroup

/-- **Theorem 4.2 (individual factorization lift, embedding-closed $\mathcal{P}$)**: Any
factorization $f = h \circ p$ through a continuous surjective homomorphism $p : G \to* H$ onto
$H \in \mathbb{SG}(\mathcal{P})$ from a quasitopological group $G$ converts to
$f = (h \circ j) \circ p^*$ through $H^* \in \mathbb{QG}(\mathcal{P})$, with the same underlying
homomorphism, kernel, and map to $X$. -/
theorem factorsThrough_isQGOf_of_isSGOf_exact_of_isEmbedding
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    {G H : Type u} [Group G] [TopologicalSpace G] [ContinuousInv G]
    [Group H] [TopologicalSpace H] (hH : IsSGOf P H)
    {X : Type v} [TopologicalSpace X] {f : G → X} {p : G →* H} {h : H → X}
    (hp_cont : Continuous p) (hp_surj : Function.Surjective p)
    (hh_cont : Continuous h) (hf : f = h ∘ p) :
    IsQGOf P (Symmetrized H) ∧
      Continuous (Symmetrized.symmetrizedLift p) ∧
      Function.Surjective (Symmetrized.symmetrizedLift p) ∧
      Continuous (h ∘ Symmetrized.symmetrizedHom H) ∧
      f = (h ∘ Symmetrized.symmetrizedHom H) ∘ Symmetrized.symmetrizedLift p ∧
      (∀ g : G, (Symmetrized.symmetrizedLift p g).toSymm = p g) ∧
      (Symmetrized.symmetrizedLift p).ker = p.ker := by
  have _ : SeparatelyContinuousMul H := hH.1
  exact ⟨⟨inferInstance, inferInstance,
      Symmetrized.property_of_isEmbedding_of_prod hsub hprod hH.2⟩,
    Symmetrized.continuous_symmetrizedLift hp_cont,
    Symmetrized.surjective_symmetrizedLift hp_surj,
    hh_cont.comp (Symmetrized.continuous_symmetrizedHom H),
    hf, fun _ ↦ rfl, Symmetrized.ker_symmetrizedLift p⟩

/-- **Theorem 4.2 (individual factorization lift, `IsInducing`-closed $\mathcal{P}$)**: Any
factorization $f = h \circ p$ through a continuous surjective homomorphism $p : G \to* H$ onto
$H \in \mathbb{SG}(\mathcal{P})$ from a quasitopological group $G$ converts to
$f = (h \circ j) \circ p^*$ through $H^* \in \mathbb{QG}(\mathcal{P})$, preserving the underlying
homomorphism, its kernel, and the target map. -/
theorem factorsThrough_isQGOf_of_isSGOf_exact
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsInducing f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    {G H : Type u} [Group G] [TopologicalSpace G] [ContinuousInv G]
    [Group H] [TopologicalSpace H] (hH : IsSGOf P H)
    {X : Type v} [TopologicalSpace X] {f : G → X} {p : G →* H} {h : H → X}
    (hp_cont : Continuous p) (hp_surj : Function.Surjective p)
    (hh_cont : Continuous h) (hf : f = h ∘ p) :
    IsQGOf P (Symmetrized H) ∧
      Continuous (Symmetrized.symmetrizedLift p) ∧
      Function.Surjective (Symmetrized.symmetrizedLift p) ∧
      Continuous (h ∘ Symmetrized.symmetrizedHom H) ∧
      f = (h ∘ Symmetrized.symmetrizedHom H) ∘ Symmetrized.symmetrizedLift p ∧
      (∀ g : G, (Symmetrized.symmetrizedLift p g).toSymm = p g) ∧
      (Symmetrized.symmetrizedLift p).ker = p.ker :=
  factorsThrough_isQGOf_of_isSGOf_exact_of_isEmbedding
    (fun hemb ↦ hsub hemb.isInducing) hprod hH hp_cont hp_surj hh_cont hf

/-- **Theorem 4.2 (single-space symmetry transfer, embedding-closed $\mathcal{P}$)**: For every
quasitopological group $G$ and every space $X$, $(X, \mathbb{SG}(\mathcal{P}))$-factorizability
coincides with $(X, \mathbb{QG}(\mathcal{P}))$-factorizability. -/
theorem isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G]
    (X : Type v) [TopologicalSpace X] :
    IsSpaceFactorizable (IsSGOf P) G X ↔ IsSpaceFactorizable (IsQGOf P) G X := by
  refine ⟨fun hG f hf ↦ ?_, fun hG ↦ hG.mono fun _ _ _ hH ↦ hH.isSGOf⟩
  rcases hG f hf with ⟨H, _, _, hH, p, h, hpc, hps, hhc, hfeq⟩
  rcases factorsThrough_isQGOf_of_isSGOf_exact_of_isEmbedding hsub hprod hH hpc hps hhc hfeq with
    ⟨hH', hpc', hps', hhc', hfeq', -, -⟩
  exact ⟨Symmetrized H, inferInstance, inferInstance, hH',
    Symmetrized.symmetrizedLift p, h ∘ Symmetrized.symmetrizedHom H, hpc', hps', hhc', hfeq'⟩

/-- **Theorem 4.2 (single-space symmetry transfer)**: For every quasitopological group $G$ and
every space $X$, $(X, \mathbb{SG}(\mathcal{P}))$-factorizability coincides with
$(X, \mathbb{QG}(\mathcal{P}))$-factorizability whenever $\mathcal{P}$ is preserved by
`IsInducing` and binary products. -/
theorem isSpaceFactorizable_isSGOf_iff_isQGOf
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsInducing f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G]
    (X : Type v) [TopologicalSpace X] :
    IsSpaceFactorizable (IsSGOf P) G X ↔ IsSpaceFactorizable (IsQGOf P) G X :=
  isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding (fun hemb ↦ hsub hemb.isInducing) hprod G X

/-- **Theorem 4.2 (class symmetry transfer, embedding-closed $\mathcal{P}$)**: For every
quasitopological group $G$ and every class $\mathcal{X}$,
$(\mathcal{X}, \mathbb{SG}(\mathcal{P}))$-factorizability coincides with
$(\mathcal{X}, \mathbb{QG}(\mathcal{P}))$-factorizability. -/
theorem isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf P) G ↔ IsClassFactorizable 𝒳 (IsQGOf P) G :=
  forall₂_congr fun X _ ↦ forall_congr' fun _ ↦
    isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding hsub hprod G X

/-- **Theorem 4.2**: For every quasitopological group $G$ and
every class $\mathcal{X}$ of topological spaces,
$(\mathcal{X}, \mathbb{SG}(\mathcal{P}))$-factorizability is equivalent to
$(\mathcal{X}, \mathbb{QG}(\mathcal{P}))$-factorizability whenever $\mathcal{P}$ is preserved
by subspaces (`IsInducing`) and binary products. -/
theorem isClassFactorizable_isSGOf_iff_isQGOf
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsInducing f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf P) G ↔ IsClassFactorizable 𝒳 (IsQGOf P) G :=
  isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding (fun hemb ↦ hsub hemb.isInducing) hprod G

/-- Conjunction combinator for Theorem 4.2 under `IsEmbedding` and binary products. -/
theorem isClassFactorizable_isSGOf_and_iff_isQGOf_and_of_isEmbedding
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P₁ P₂ : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub₁ : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P₁ B → P₁ A)
    (hprod₁ : ∀ {A : Type u} [TopologicalSpace A], P₁ A → P₁ (A × A))
    (hsub₂ : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P₂ B → P₂ A)
    (hprod₂ : ∀ {A : Type u} [TopologicalSpace A], P₂ A → P₂ (A × A))
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ P₁ Y ∧ P₂ Y) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ P₁ Y ∧ P₂ Y) G :=
  isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding
    (fun hf h ↦ ⟨hsub₁ hf h.1, hsub₂ hf h.2⟩) (fun h ↦ ⟨hprod₁ h.1, hprod₂ h.2⟩) G

/-- Conjunction combinator for Theorem 4.2 under `IsInducing` and binary products. -/
theorem isClassFactorizable_isSGOf_and_iff_isQGOf_and
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P₁ P₂ : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub₁ : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsInducing f → P₁ B → P₁ A)
    (hprod₁ : ∀ {A : Type u} [TopologicalSpace A], P₁ A → P₁ (A × A))
    (hsub₂ : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsInducing f → P₂ B → P₂ A)
    (hprod₂ : ∀ {A : Type u} [TopologicalSpace A], P₂ A → P₂ (A × A))
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ P₁ Y ∧ P₂ Y) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ P₁ Y ∧ P₂ Y) G :=
  isClassFactorizable_isSGOf_iff_isQGOf
    (fun hf h ↦ ⟨hsub₁ hf h.1, hsub₂ hf h.2⟩) (fun h ↦ ⟨hprod₁ h.1, hprod₂ h.2⟩) G

end SemitopologicalGroup

namespace SemitopologicalAddGroup

/-- Additive counterpart of
`SemitopologicalGroup.isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding`. -/
theorem isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [AddGroup G] [TopologicalSpace G] [ContinuousNeg G]
    (X : Type v) [TopologicalSpace X] :
    IsSpaceFactorizable (IsSGOf P) G X ↔ IsSpaceFactorizable (IsQGOf P) G X := by
  refine ⟨fun hG f hf ↦ ?_, fun hG ↦ hG.mono fun _ _ _ hH ↦ hH.isSGOf⟩
  let _ : Group (Multiplicative G) := Multiplicative.group
  let _ : TopologicalSpace (Multiplicative G) := ‹TopologicalSpace G›
  have _ : ContinuousInv (Multiplicative G) := mulContInvOfNeg G
  let f' : Multiplicative G → X := f
  have hG_qg : SemitopologicalGroup.FactorsThrough (SemitopologicalGroup.IsQGOf P) f' :=
    (SemitopologicalGroup.isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding
      hsub hprod (Multiplicative G) X).mp
      (fun g hg ↦ by
        rcases hG g hg with ⟨H, _, tH, hH, p, h, hpc, hps, hhc, hgeq⟩
        let _ : TopologicalSpace (Multiplicative H) := tH
        have _ := hH.1
        exact ⟨Multiplicative H, inferInstance, tH, ⟨mulSepMulOfAdd H, hH.2⟩,
          p.toMultiplicative, h, hpc, hps, hhc, hgeq⟩)
      f' hf
  rcases hG_qg with ⟨L, _, tL, hL, q, h, hqc, hqs, hhc, hfeq⟩
  let _ : TopologicalSpace (Additive L) := tL
  have _ := hL.1
  have _ := hL.2.1
  exact ⟨Additive L, inferInstance, tL, ⟨addSepAddOfMul L, addContNegOfInv L, hL.2.2⟩,
    q.toAdditive, h, hqc, hqs, hhc, hfeq⟩

/-- Additive counterpart of `SemitopologicalGroup.isSpaceFactorizable_isSGOf_iff_isQGOf`. -/
theorem isSpaceFactorizable_isSGOf_iff_isQGOf
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsInducing f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [AddGroup G] [TopologicalSpace G] [ContinuousNeg G]
    (X : Type v) [TopologicalSpace X] :
    IsSpaceFactorizable (IsSGOf P) G X ↔ IsSpaceFactorizable (IsQGOf P) G X :=
  isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding (fun hemb ↦ hsub hemb.isInducing) hprod G X

/-- Additive counterpart of
`SemitopologicalGroup.isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding`. -/
theorem isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [AddGroup G] [TopologicalSpace G] [ContinuousNeg G] :
    IsClassFactorizable 𝒳 (IsSGOf P) G ↔ IsClassFactorizable 𝒳 (IsQGOf P) G :=
  forall₂_congr fun X _ ↦ forall_congr' fun _ ↦
    isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding hsub hprod G X

/-- Additive counterpart of `SemitopologicalGroup.isClassFactorizable_isSGOf_iff_isQGOf`. -/
theorem isClassFactorizable_isSGOf_iff_isQGOf
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsInducing f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [AddGroup G] [TopologicalSpace G] [ContinuousNeg G] :
    IsClassFactorizable 𝒳 (IsSGOf P) G ↔ IsClassFactorizable 𝒳 (IsQGOf P) G :=
  isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding (fun hemb ↦ hsub hemb.isInducing) hprod G

/-- Additive counterpart of
`SemitopologicalGroup.isClassFactorizable_isSGOf_and_iff_isQGOf_and_of_isEmbedding`. -/
theorem isClassFactorizable_isSGOf_and_iff_isQGOf_and_of_isEmbedding
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P₁ P₂ : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub₁ : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P₁ B → P₁ A)
    (hprod₁ : ∀ {A : Type u} [TopologicalSpace A], P₁ A → P₁ (A × A))
    (hsub₂ : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P₂ B → P₂ A)
    (hprod₂ : ∀ {A : Type u} [TopologicalSpace A], P₂ A → P₂ (A × A))
    (G : Type u) [AddGroup G] [TopologicalSpace G] [ContinuousNeg G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ P₁ Y ∧ P₂ Y) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ P₁ Y ∧ P₂ Y) G :=
  isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding
    (fun hf h ↦ ⟨hsub₁ hf h.1, hsub₂ hf h.2⟩) (fun h ↦ ⟨hprod₁ h.1, hprod₂ h.2⟩) G

end SemitopologicalAddGroup

attribute [to_additive existing
  SemitopologicalAddGroup.isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding]
  SemitopologicalGroup.isSpaceFactorizable_isSGOf_iff_isQGOf_of_isEmbedding

attribute [to_additive existing
  SemitopologicalAddGroup.isSpaceFactorizable_isSGOf_iff_isQGOf]
  SemitopologicalGroup.isSpaceFactorizable_isSGOf_iff_isQGOf

attribute [to_additive existing
  SemitopologicalAddGroup.isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding]
  SemitopologicalGroup.isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding

attribute [to_additive existing
  SemitopologicalAddGroup.isClassFactorizable_isSGOf_iff_isQGOf]
  SemitopologicalGroup.isClassFactorizable_isSGOf_iff_isQGOf

attribute [to_additive existing
  SemitopologicalAddGroup.isClassFactorizable_isSGOf_and_iff_isQGOf_and_of_isEmbedding]
  SemitopologicalGroup.isClassFactorizable_isSGOf_and_iff_isQGOf_and_of_isEmbedding

end TransferSymmetry

section CardinalAndCountabilityClosure

namespace TopologicalSpace

/-- Point character is monotone under `Topology.IsInducing`: $\chi(x, A) \le \chi(f(x), B)$. -/
theorem pointCharacter_le_of_isInducing {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Topology.IsInducing f) (x : A) :
    pointCharacter x ≤ pointCharacter (f x) := by
  rcases exists_eq_pointCharacter (f x) with ⟨ℬ, ⟨hsub, hbase⟩, hcard⟩
  rw [← hcard]
  let ℬA : Set (Set A) := (fun U : Set B ↦ f ⁻¹' U) '' ℬ
  have hsubA : ℬA ⊆ openNhds x := by
    rintro _ ⟨U, hUℬ, rfl⟩
    rcases mem_openNhds_iff.mp (hsub hUℬ) with ⟨hUo, hfxU⟩
    exact mem_openNhds_iff.mpr ⟨hUo.preimage hf.continuous, hfxU⟩
  refine (pointCharacter_le_of_isBase hsubA fun W hW ↦ ?_).trans mk_image_le
  rcases mem_openNhds_iff.mp hW with ⟨hWo, hxW⟩
  rcases hf.isOpen_iff.mp hWo with ⟨U, hUo, rfl⟩
  rcases hbase U (mem_openNhds_iff.mpr ⟨hUo, hxW⟩) with ⟨U₀, hU₀ℬ, hU₀U⟩
  exact ⟨f ⁻¹' U₀, Set.mem_image_of_mem _ hU₀ℬ, Set.preimage_mono hU₀U⟩

/-- For an infinite cardinal $\kappa$, if $\chi(a, A) \le \kappa$ for all $a \in A$, then
$\chi(p, A \times A) \le \kappa$ for all $p \in A \times A$. -/
theorem pointCharacter_prod_le {A : Type u} [TopologicalSpace A] {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hA : ∀ a : A, pointCharacter a ≤ κ) (p : A × A) :
    pointCharacter p ≤ κ := by
  rcases exists_eq_pointCharacter p.1 with ⟨ℬ₁, ⟨hsub₁, hbase₁⟩, hcard₁⟩
  rcases exists_eq_pointCharacter p.2 with ⟨ℬ₂, ⟨hsub₂, hbase₂⟩, hcard₂⟩
  let ℬ : Set (Set (A × A)) := (fun q : Set A × Set A ↦ q.1 ×ˢ q.2) '' (ℬ₁ ×ˢ ℬ₂)
  have hsub : ℬ ⊆ openNhds p := by
    rintro _ ⟨⟨U, V⟩, ⟨hU, hV⟩, rfl⟩
    rcases mem_openNhds_iff.mp (hsub₁ hU) with ⟨hUo, hp₁U⟩
    rcases mem_openNhds_iff.mp (hsub₂ hV) with ⟨hVo, hp₂V⟩
    exact mem_openNhds_iff.mpr ⟨hUo.prod hVo, ⟨hp₁U, hp₂V⟩⟩
  have hbase : ∀ W ∈ openNhds p, ∃ B ∈ ℬ, B ⊆ W := by
    intro W hW
    rcases mem_openNhds_iff.mp hW with ⟨hWo, hpW⟩
    have hnhds : W ∈ 𝓝 p.1 ×ˢ 𝓝 p.2 := by rw [← nhds_prod_eq]; exact hWo.mem_nhds hpW
    rcases Filter.mem_prod_iff.mp hnhds with ⟨U₀, hU₀, V₀, hV₀, hU₀V₀⟩
    rcases mem_nhds_iff.mp hU₀ with ⟨U, hUU₀, hUo, hp₁U⟩
    rcases mem_nhds_iff.mp hV₀ with ⟨V, hVV₀, hVo, hp₂V⟩
    rcases hbase₁ U (mem_openNhds_iff.mpr ⟨hUo, hp₁U⟩) with ⟨B₁, hB₁, hB₁U⟩
    rcases hbase₂ V (mem_openNhds_iff.mpr ⟨hVo, hp₂V⟩) with ⟨B₂, hB₂, hB₂V⟩
    exact ⟨B₁ ×ˢ B₂, ⟨(B₁, B₂), ⟨hB₁, hB₂⟩, rfl⟩,
      (Set.prod_mono (hB₁U.trans hUU₀) (hB₂V.trans hVV₀)).trans hU₀V₀⟩
  calc pointCharacter p ≤ #ℬ := pointCharacter_le_of_isBase hsub hbase
    _ ≤ #(ℬ₁ ×ˢ ℬ₂) := mk_image_le
    _ = #ℬ₁ * #ℬ₂ := by rw [mk_congr (Equiv.Set.prod ℬ₁ ℬ₂), mk_prod]; simp
    _ = pointCharacter p.1 * pointCharacter p.2 := by rw [hcard₁, hcard₂]
    _ ≤ κ * κ := mul_le_mul' (hA p.1) (hA p.2)
    _ = κ := mul_eq_self hκ

/-- Space character is monotone under `Topology.IsInducing`: $\chi(A) \le \chi(B)$. -/
theorem spaceCharacter_le_of_isInducing {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Topology.IsInducing f) :
    spaceCharacter A ≤ spaceCharacter B :=
  ciSup_le' fun x ↦
    (pointCharacter_le_of_isInducing hf x).trans (pointCharacter_le_spaceCharacter (f x))

/-- For an infinite cardinal $\kappa$, $\chi(A) \le \kappa$ implies
$\chi(A \times A) \le \kappa$. -/
theorem spaceCharacter_prod_le {A : Type u} [TopologicalSpace A] {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hA : spaceCharacter A ≤ κ) :
    spaceCharacter (A × A) ≤ κ :=
  ciSup_le' fun p ↦
    pointCharacter_prod_le hκ (fun a ↦ (pointCharacter_le_spaceCharacter a).trans hA) p

/-- Topological weight is monotone under `Topology.IsInducing`: $w(A) \le w(B)$. -/
theorem topologicalWeight_le_of_isInducing {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Topology.IsInducing f) :
    topologicalWeight A ≤ topologicalWeight B := by
  rcases exists_isTopologicalBasis_card_eq_topologicalWeight B with ⟨ℬ, hℬ, hcard⟩
  rw [← hcard]
  have hℬA : IsTopologicalBasis ((fun U : Set B ↦ f ⁻¹' U) '' ℬ) := by
    refine isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨U, hUℬ, hV⟩ ↦ hV ▸ (hℬ.isOpen hUℬ).preimage hf.continuous) fun x W hxW hWo ↦ ?_
    rcases hf.isOpen_iff.mp hWo with ⟨U, hUo, rfl⟩
    rcases hℬ.exists_subset_of_mem_open hxW hUo with ⟨U₀, hU₀ℬ, hfxU₀, hU₀U⟩
    exact ⟨f ⁻¹' U₀, Set.mem_image_of_mem _ hU₀ℬ, hfxU₀, Set.preimage_mono hU₀U⟩
  exact (topologicalWeight_le_card_of_isTopologicalBasis hℬA).trans mk_image_le

/-- For an infinite cardinal $\kappa$, $w(A) \le \kappa$ implies $w(A \times A) \le \kappa$. -/
theorem topologicalWeight_prod_le {A : Type u} [TopologicalSpace A] {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hA : topologicalWeight A ≤ κ) :
    topologicalWeight (A × A) ≤ κ := by
  rcases exists_isTopologicalBasis_card_eq_topologicalWeight A with ⟨ℬ, hℬ, hcard⟩
  let ℬ₂ : Set (Set (A × A)) := (fun q : Set A × Set A ↦ q.1 ×ˢ q.2) '' (ℬ ×ˢ ℬ)
  have hℬ₂ : IsTopologicalBasis ℬ₂ := by
    refine isTopologicalBasis_of_isOpen_of_nhds
      (fun _ ⟨⟨U, V⟩, ⟨hU, hV⟩, hW⟩ ↦ hW ▸ (hℬ.isOpen hU).prod (hℬ.isOpen hV))
      fun p W hpW hWo ↦ ?_
    have hnhds : W ∈ 𝓝 p.1 ×ˢ 𝓝 p.2 := by rw [← nhds_prod_eq]; exact hWo.mem_nhds hpW
    rcases Filter.mem_prod_iff.mp hnhds with ⟨U₀, hU₀, V₀, hV₀, hU₀V₀⟩
    rcases mem_nhds_iff.mp hU₀ with ⟨U, hUU₀, hUo, hp₁U⟩
    rcases mem_nhds_iff.mp hV₀ with ⟨V, hVV₀, hVo, hp₂V⟩
    rcases hℬ.exists_subset_of_mem_open hp₁U hUo with ⟨B₁, hB₁, hp₁B₁, hB₁U⟩
    rcases hℬ.exists_subset_of_mem_open hp₂V hVo with ⟨B₂, hB₂, hp₂B₂, hB₂V⟩
    exact ⟨B₁ ×ˢ B₂, ⟨(B₁, B₂), ⟨hB₁, hB₂⟩, rfl⟩, ⟨hp₁B₁, hp₂B₂⟩,
      (Set.prod_mono (hB₁U.trans hUU₀) (hB₂V.trans hVV₀)).trans hU₀V₀⟩
  calc topologicalWeight (A × A) ≤ #ℬ₂ := topologicalWeight_le_card_of_isTopologicalBasis hℬ₂
    _ ≤ #(ℬ ×ˢ ℬ) := mk_image_le
    _ = #ℬ * #ℬ := by rw [mk_congr (Equiv.Set.prod ℬ ℬ), mk_prod]; simp
    _ = topologicalWeight A * topologicalWeight A := by rw [hcard]
    _ ≤ κ * κ := mul_le_mul' hA hA
    _ = κ := mul_eq_self hκ

/-- Network weight is monotone under `Topology.IsInducing`: $\mathrm{nw}(A) \le \mathrm{nw}(B)$. -/
theorem networkWeight_le_of_isInducing {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {f : A → B} (hf : Topology.IsInducing f) :
    networkWeight A ≤ networkWeight B := by
  rcases exists_isTopologicalNetwork_card_le (X := B) with ⟨𝒩, h𝒩, hcard⟩
  let 𝒩A : Set (Set A) := (fun N : Set B ↦ f ⁻¹' N) '' 𝒩
  have h𝒩A : IsTopologicalNetwork 𝒩A := by
    rw [isTopologicalNetwork_iff]
    intro W hWo x hxW
    rcases hf.isOpen_iff.mp hWo with ⟨U, hUo, rfl⟩
    rcases h𝒩.exists_mem_subset hUo hxW with ⟨N, hN𝒩, hfxN, hNU⟩
    exact ⟨f ⁻¹' N, Set.mem_image_of_mem _ hN𝒩, hfxN, Set.preimage_mono hNU⟩
  calc networkWeight A ≤ #𝒩A := networkWeight_le_of_isTopologicalNetwork h𝒩A
    _ ≤ #𝒩 := mk_image_le
    _ ≤ networkWeight B := hcard

/-- For an infinite cardinal $\kappa$, $\mathrm{nw}(A) \le \kappa$ implies
$\mathrm{nw}(A \times A) \le \kappa$. -/
theorem networkWeight_prod_le {A : Type u} [TopologicalSpace A] {κ : Cardinal.{u}}
    (hκ : Cardinal.aleph0 ≤ κ) (hA : networkWeight A ≤ κ) :
    networkWeight (A × A) ≤ κ := by
  rcases exists_isTopologicalNetwork_card_le (X := A) with ⟨𝒩, h𝒩, hcard⟩
  let 𝒩₂ : Set (Set (A × A)) := (fun q : Set A × Set A ↦ q.1 ×ˢ q.2) '' (𝒩 ×ˢ 𝒩)
  have h𝒩₂ : IsTopologicalNetwork 𝒩₂ := by
    rw [isTopologicalNetwork_iff]
    intro W hWo p hpW
    have hnhds : W ∈ 𝓝 p.1 ×ˢ 𝓝 p.2 := by rw [← nhds_prod_eq]; exact hWo.mem_nhds hpW
    rcases Filter.mem_prod_iff.mp hnhds with ⟨U₀, hU₀, V₀, hV₀, hU₀V₀⟩
    rcases mem_nhds_iff.mp hU₀ with ⟨U, hUU₀, hUo, hp₁U⟩
    rcases mem_nhds_iff.mp hV₀ with ⟨V, hVV₀, hVo, hp₂V⟩
    rcases h𝒩.exists_mem_subset hUo hp₁U with ⟨N₁, hN₁, hp₁N₁, hN₁U⟩
    rcases h𝒩.exists_mem_subset hVo hp₂V with ⟨N₂, hN₂, hp₂N₂, hN₂V⟩
    exact ⟨N₁ ×ˢ N₂, ⟨(N₁, N₂), ⟨hN₁, hN₂⟩, rfl⟩, ⟨hp₁N₁, hp₂N₂⟩,
      (Set.prod_mono (hN₁U.trans hUU₀) (hN₂V.trans hVV₀)).trans hU₀V₀⟩
  calc networkWeight (A × A) ≤ #𝒩₂ := networkWeight_le_of_isTopologicalNetwork h𝒩₂
    _ ≤ #(𝒩 ×ˢ 𝒩) := mk_image_le
    _ = #𝒩 * #𝒩 := by rw [mk_congr (Equiv.Set.prod 𝒩 𝒩), mk_prod]; simp
    _ ≤ κ * κ := mul_le_mul' (hcard.trans hA) (hcard.trans hA)
    _ = κ := mul_eq_self hκ

end TopologicalSpace

end CardinalAndCountabilityClosure

section Corollaries66_67AndCardinal

namespace SemitopologicalGroup

/-- **Corollary 4.3 (, Problem 6.6, single-space)**: For every quasitopological
group $G$ (without separation assumptions), $(\mathbb{R}, \mathbb{FCSG})$-factorizability
coincides with $(\mathbb{R}, \mathbb{FCQG})$-factorizability. -/
@[to_additive SemitopologicalAddGroup.isSpaceFactorizable_real_isFCSG_iff_isFCQG
  /-- Additive counterpart of `SemitopologicalGroup.isSpaceFactorizable_real_isFCSG_iff_isFCQG`. -/]
theorem isSpaceFactorizable_real_isFCSG_iff_isFCQG
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsSpaceFactorizable IsFCSG G ℝ ↔ IsSpaceFactorizable IsFCQG G ℝ :=
  isSpaceFactorizable_isSGOf_iff_isQGOf
    (fun hf hB ↦ by let _ := hB; exact hf.firstCountableTopology)
    (fun hA ↦ by let _ := hA; infer_instance) G ℝ

/-- **Corollary 4.3 (, Problem 6.6, class form)**: For every quasitopological
group $G$, factorizability through $\mathbb{FCSG}$ coincides with factorizability through
$\mathbb{FCQG}$ for spaces homeomorphic to $\mathbb{R}$. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_real_isFCSG_iff_isFCQG
  /-- Additive counterpart of `SemitopologicalGroup.isClassFactorizable_real_isFCSG_iff_isFCQG`. -/]
theorem isClassFactorizable_real_isFCSG_iff_isFCQG
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable (fun (X : Type) _ ↦ Nonempty (X ≃ₜ ℝ)) IsFCSG G ↔
      IsClassFactorizable (fun (X : Type) _ ↦ Nonempty (X ≃ₜ ℝ)) IsFCQG G := by
  rw [← isSpaceFactorizable_iff_isClassFactorizable_eq,
    ← isSpaceFactorizable_iff_isClassFactorizable_eq]
  exact isSpaceFactorizable_real_isFCSG_iff_isFCQG G

/-- **Corollary 4.3 (, Problem 6.7, single-space)**: For every quasitopological
group $G$ (without separation assumptions), $(\mathbb{R}, \mathbb{SCSG})$-factorizability
coincides with $(\mathbb{R}, \mathbb{SCQG})$-factorizability. -/
@[to_additive SemitopologicalAddGroup.isSpaceFactorizable_real_isSCSG_iff_isSCQG
  /-- Additive counterpart of `SemitopologicalGroup.isSpaceFactorizable_real_isSCSG_iff_isSCQG`. -/]
theorem isSpaceFactorizable_real_isSCSG_iff_isSCQG
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsSpaceFactorizable IsSCSG G ℝ ↔ IsSpaceFactorizable IsSCQG G ℝ :=
  isSpaceFactorizable_isSGOf_iff_isQGOf
    (fun hf hB ↦ by let _ := hB; exact hf.secondCountableTopology)
    (fun hA ↦ by let _ := hA; infer_instance) G ℝ

/-- **Corollary 4.3 (, Problem 6.7, class form)**: For every quasitopological
group $G$, factorizability through $\mathbb{SCSG}$ coincides with factorizability through
$\mathbb{SCQG}$ for spaces homeomorphic to $\mathbb{R}$. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_real_isSCSG_iff_isSCQG
  /-- Additive counterpart of `SemitopologicalGroup.isClassFactorizable_real_isSCSG_iff_isSCQG`. -/]
theorem isClassFactorizable_real_isSCSG_iff_isSCQG
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable (fun (X : Type) _ ↦ Nonempty (X ≃ₜ ℝ)) IsSCSG G ↔
      IsClassFactorizable (fun (X : Type) _ ↦ Nonempty (X ≃ₜ ℝ)) IsSCQG G := by
  rw [← isSpaceFactorizable_iff_isClassFactorizable_eq,
    ← isSpaceFactorizable_iff_isClassFactorizable_eq]
  exact isSpaceFactorizable_real_isSCSG_iff_isSCQG G

/-- **Corollary 4.4 (first countability, arbitrary $\mathcal{X}$)**: For every quasitopological
group $G$ and every class $\mathcal{X}$, $(\mathcal{X}, \mathbb{FCSG})$-factorizability coincides
with $(\mathcal{X}, \mathbb{FCQG})$-factorizability. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_firstCountable_isSGOf_iff_isQGOf]
theorem isClassFactorizable_firstCountable_isSGOf_iff_isQGOf
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 IsFCSG G ↔ IsClassFactorizable 𝒳 IsFCQG G :=
  isClassFactorizable_isSGOf_iff_isQGOf
    (fun hf hB ↦ by let _ := hB; exact hf.firstCountableTopology)
    (fun hA ↦ by let _ := hA; infer_instance) G

/-- **Corollary 4.4 (second countability, arbitrary $\mathcal{X}$)**: For every quasitopological
group $G$ and every class $\mathcal{X}$, $(\mathcal{X}, \mathbb{SCSG})$-factorizability coincides
with $(\mathcal{X}, \mathbb{SCQG})$-factorizability. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_secondCountable_isSGOf_iff_isQGOf]
theorem isClassFactorizable_secondCountable_isSGOf_iff_isQGOf
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 IsSCSG G ↔ IsClassFactorizable 𝒳 IsSCQG G :=
  isClassFactorizable_isSGOf_iff_isQGOf
    (fun hf hB ↦ by let _ := hB; exact hf.secondCountableTopology)
    (fun hA ↦ by let _ := hA; infer_instance) G

/-- **Corollary 4.4 (, metrizability)**: For every quasitopological group
$G$ and every class $\mathcal{X}$, factorizability through metrizable semitopological groups
coincides with factorizability through metrizable quasitopological groups. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_metrizable_isSGOf_iff_isQGOf]
theorem isClassFactorizable_metrizable_isSGOf_iff_isQGOf
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ TopologicalSpace.MetrizableSpace Y) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ TopologicalSpace.MetrizableSpace Y) G :=
  isClassFactorizable_isSGOf_iff_isQGOf_of_isEmbedding
    (fun hemb hB ↦ by let _ := hB; exact hemb.metrizableSpace)
    (fun hA ↦ by let _ := hA; infer_instance) G

/-- **Corollary 4.4 (, character $\chi(H) \le \kappa$)**: For every
quasitopological group $G$, infinite cardinal $\kappa \ge \aleph_0$, and class $\mathcal{X}$,
factorizability through semitopological groups of pointwise character $\le \kappa$ coincides with
factorizability through quasitopological groups of pointwise character $\le \kappa$. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_pointCharacter_le_isSGOf_iff_isQGOf]
theorem isClassFactorizable_pointCharacter_le_isSGOf_iff_isQGOf
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ ∀ y : Y, TopologicalSpace.pointCharacter y ≤ κ) G ↔
      IsClassFactorizable 𝒳
        (IsQGOf fun Y _ ↦ ∀ y : Y, TopologicalSpace.pointCharacter y ≤ κ) G :=
  isClassFactorizable_isSGOf_iff_isQGOf
    (fun hf hB a ↦ (TopologicalSpace.pointCharacter_le_of_isInducing hf a).trans (hB _))
    (fun hA p ↦ TopologicalSpace.pointCharacter_prod_le hκ hA p) G

/-- **Corollary 4.4 (, space character $\chi(H) \le \kappa$)**: Global
supremum formulation of character transfer for $\kappa \ge \aleph_0$. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_spaceCharacter_le_isSGOf_iff_isQGOf]
theorem isClassFactorizable_spaceCharacter_le_isSGOf_iff_isQGOf
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ TopologicalSpace.spaceCharacter Y ≤ κ) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ TopologicalSpace.spaceCharacter Y ≤ κ) G :=
  isClassFactorizable_isSGOf_iff_isQGOf
    (fun hf hB ↦ (TopologicalSpace.spaceCharacter_le_of_isInducing hf).trans hB)
    (fun hA ↦ TopologicalSpace.spaceCharacter_prod_le hκ hA) G

/-- **Corollary 4.4 (, weight $w(H) \le \kappa$)**: For every
quasitopological group $G$, infinite cardinal $\kappa \ge \aleph_0$, and class $\mathcal{X}$,
factorizability through semitopological groups of weight $\le \kappa$ coincides with
factorizability through quasitopological groups of weight $\le \kappa$. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_topologicalWeight_le_isSGOf_iff_isQGOf]
theorem isClassFactorizable_topologicalWeight_le_isSGOf_iff_isQGOf
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ TopologicalSpace.topologicalWeight Y ≤ κ) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ TopologicalSpace.topologicalWeight Y ≤ κ) G :=
  isClassFactorizable_isSGOf_iff_isQGOf
    (fun hf hB ↦ (TopologicalSpace.topologicalWeight_le_of_isInducing hf).trans hB)
    (fun hA ↦ TopologicalSpace.topologicalWeight_prod_le hκ hA) G

/-- **Corollary 4.4 (, network weight $\mathrm{nw}(H) \le \kappa$)**: For
every quasitopological group $G$, infinite cardinal $\kappa \ge \aleph_0$, and class
$\mathcal{X}$, factorizability through semitopological groups of network weight $\le \kappa$
coincides with factorizability through quasitopological groups of network weight $\le \kappa$. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_networkWeight_le_isSGOf_iff_isQGOf]
theorem isClassFactorizable_networkWeight_le_isSGOf_iff_isQGOf
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {κ : Cardinal.{u}} (hκ : Cardinal.aleph0 ≤ κ)
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ TopologicalSpace.networkWeight Y ≤ κ) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ TopologicalSpace.networkWeight Y ≤ κ) G :=
  isClassFactorizable_isSGOf_iff_isQGOf
    (fun hf hB ↦ (TopologicalSpace.networkWeight_le_of_isInducing hf).trans hB)
    (fun hA ↦ TopologicalSpace.networkWeight_prod_le hκ hA) G

/-- **Corollary 4.4 (Hausdorff retention)**: Retaining a $T_2$ requirement on targets in
Theorem 4.2. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_isSGOf_and_t2Space_iff_isQGOf_and_t2Space]
theorem isClassFactorizable_isSGOf_and_t2Space_iff_isQGOf_and_t2Space
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ P Y ∧ T2Space Y) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ P Y ∧ T2Space Y) G :=
  isClassFactorizable_isSGOf_and_iff_isQGOf_and_of_isEmbedding hsub hprod
    (fun hemb hB ↦ by let _ := hB; exact hemb.t2Space)
    (fun hA ↦ by let _ := hA; infer_instance) G

/-- **Corollary 4.4 (regularity retention)**: Retaining a $T_3$ requirement on targets in
Theorem 4.2. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_isSGOf_and_t3Space_iff_isQGOf_and_t3Space]
theorem isClassFactorizable_isSGOf_and_t3Space_iff_isQGOf_and_t3Space
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ P Y ∧ T3Space Y) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ P Y ∧ T3Space Y) G :=
  isClassFactorizable_isSGOf_and_iff_isQGOf_and_of_isEmbedding hsub hprod
    (fun hemb hB ↦ by let _ := hB; exact hemb.t3Space)
    (fun hA ↦ by let _ := hA; infer_instance) G

/-- **Corollary 4.4 (Tychonoff retention)**: Retaining a $T_{3\frac{1}{2}}$ requirement on targets
in Theorem 4.2. -/
@[to_additive
  SemitopologicalAddGroup.isClassFactorizable_isSGOf_and_t35Space_iff_isQGOf_and_t35Space]
theorem isClassFactorizable_isSGOf_and_t35Space_iff_isQGOf_and_t35Space
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    {P : ∀ (Y : Type u) [TopologicalSpace Y], Prop}
    (hsub : ∀ {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {f : A → B},
      Topology.IsEmbedding f → P B → P A)
    (hprod : ∀ {A : Type u} [TopologicalSpace A], P A → P (A × A))
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 (IsSGOf fun Y _ ↦ P Y ∧ T35Space Y) G ↔
      IsClassFactorizable 𝒳 (IsQGOf fun Y _ ↦ P Y ∧ T35Space Y) G :=
  isClassFactorizable_isSGOf_and_iff_isQGOf_and_of_isEmbedding hsub hprod
    (fun hemb hB ↦ by let _ := hB; exact hemb.t35Space)
    (fun hA ↦ by let _ := hA; infer_instance) G

/-- **Corollary 4.4 ($\mathbb{FCSG}_t$ vs $\mathbb{FCQG}_t$)**: For every quasitopological group
$G$ and every class $\mathcal{X}$, $(\mathcal{X}, \mathbb{FCSG}_t)$-factorizability coincides
with $(\mathcal{X}, \mathbb{FCQG}_t)$-factorizability. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_isFCSGTych_iff_isFCQGTych]
theorem isClassFactorizable_isFCSGTych_iff_isFCQGTych
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 IsFCSGTych G ↔ IsClassFactorizable 𝒳 IsFCQGTych G :=
  isClassFactorizable_isSGOf_and_t35Space_iff_isQGOf_and_t35Space
    (fun hemb hB ↦ by let _ := hB; exact hemb.isInducing.firstCountableTopology)
    (fun hA ↦ by let _ := hA; infer_instance) G

/-- **Corollary 4.4 ($\mathbb{SCSG}_t$ vs $\mathbb{SCQG}_t$)**: For every quasitopological group
$G$ and every class $\mathcal{X}$, $(\mathcal{X}, \mathbb{SCSG}_t)$-factorizability coincides
with $(\mathcal{X}, \mathbb{SCQG}_t)$-factorizability. -/
@[to_additive SemitopologicalAddGroup.isClassFactorizable_isSCSGTych_iff_isSCQGTych]
theorem isClassFactorizable_isSCSGTych_iff_isSCQGTych
    {𝒳 : ∀ (X : Type v) [TopologicalSpace X], Prop}
    (G : Type u) [Group G] [TopologicalSpace G] [ContinuousInv G] :
    IsClassFactorizable 𝒳 IsSCSGTych G ↔ IsClassFactorizable 𝒳 IsSCQGTych G :=
  isClassFactorizable_isSGOf_and_t35Space_iff_isQGOf_and_t35Space
    (fun hemb hB ↦ by let _ := hB; exact hemb.isInducing.secondCountableTopology)
    (fun hA ↦ by let _ := hA; infer_instance) G

end SemitopologicalGroup

end Corollaries66_67AndCardinal

section CountableOrbitsAndFactorization

namespace SemitopologicalGroup

private def orbitTranslate {H : Type u} [Mul H] (f : H → ℝ) (a b : H) : H → ℝ :=
  fun x ↦ f (a * x * b)

private lemma orbitTranslate_orbitTranslate {H : Type u} [Semigroup H] (f : H → ℝ)
    (a₀ b₀ a b : H) :
    orbitTranslate (orbitTranslate f a₀ b₀) a b = orbitTranslate f (a₀ * a) (b * b₀) := by
  ext x
  simp [orbitTranslate, mul_assoc]

private lemma orbitTranslate_one_one {H : Type u} [Monoid H] (f : H → ℝ) :
    orbitTranslate f 1 1 = f := by
  ext x
  simp [orbitTranslate]

/-- **Proposition 4.5 (, semitopological case)**: Let $H$ be a
countable semitopological group and $\mathcal{F} \subseteq C(H, \mathbb{R})$ a countable family.
Then there exist a second-countable Tychonoff semitopological group $L$ and a continuous
surjective homomorphism $p : H \to* L$ such that every member of $\mathcal{F}$ factors
continuously through $p$. -/
theorem exists_countable_family_factorization
    {H : Type u} [Group H] [TopologicalSpace H] [Countable H] [SeparatelyContinuousMul H]
    {ι : Type*} [Countable ι] (ℱ : ι → C(H, ℝ)) :
    ∃ (L : Type u) (_ : Group L) (_ : TopologicalSpace L)
      (p : H →* L) (h_fam : ι → C(L, ℝ)),
      IsSCSGTych L ∧ Continuous p ∧ Function.Surjective p ∧
        ∀ (i : ι) (x : H), ℱ i x = h_fam i (p x) := by
  let 𝒜 : Set (H → ℝ) := Set.range fun t : ι × H × H ↦ orbitTranslate (ℱ t.1) t.2.1 t.2.2
  have h𝒜_countable : 𝒜.Countable := Set.countable_range _
  have h𝒜_cont : ∀ u ∈ 𝒜, Continuous u := by
    rintro _ ⟨⟨i, a, b⟩, rfl⟩
    exact (ℱ i).continuous.comp ((continuous_mul_const b).comp (continuous_const_mul a))
  have h𝒜_closed : ∀ u ∈ 𝒜, ∀ a b : H, orbitTranslate u a b ∈ 𝒜 := by
    rintro _ ⟨⟨i, a₀, b₀⟩, rfl⟩ a b
    exact ⟨⟨i, a₀ * a, b * b₀⟩, (orbitTranslate_orbitTranslate (ℱ i) a₀ b₀ a b).symm⟩
  have hℱ_mem : ∀ i : ι, (ℱ i : H → ℝ) ∈ 𝒜 := fun i ↦
    ⟨⟨i, 1, 1⟩, orbitTranslate_one_one (ℱ i)⟩
  let N : Subgroup H :=
    { carrier := {n : H | ∀ u ∈ 𝒜, u n = u 1}
      one_mem' := fun _ _ ↦ rfl
      mul_mem' := fun {n m} hn hm u hu ↦ by
        have h1 : orbitTranslate u n 1 m = orbitTranslate u n 1 1 :=
          hm (orbitTranslate u n 1) (h𝒜_closed u hu n 1)
        simp only [orbitTranslate, mul_one] at h1
        exact h1.trans (hn u hu)
      inv_mem' := fun {n} hn u hu ↦ by
        have h1 : orbitTranslate u n⁻¹ 1 n = orbitTranslate u n⁻¹ 1 1 :=
          hn (orbitTranslate u n⁻¹ 1) (h𝒜_closed u hu n⁻¹ 1)
        simp only [orbitTranslate, mul_one, inv_mul_cancel] at h1
        exact h1.symm }
  have hN_normal : N.Normal :=
    ⟨fun n hn a u hu ↦ by
      have h1 : orbitTranslate u a a⁻¹ n = orbitTranslate u a a⁻¹ 1 :=
        hn (orbitTranslate u a a⁻¹) (h𝒜_closed u hu a a⁻¹)
      simpa [orbitTranslate, mul_one, mul_inv_cancel] using h1⟩
  let L := H ⧸ N
  let p : H →* L := QuotientGroup.mk' N
  have hp_surj : Function.Surjective p := QuotientGroup.mk'_surjective N
  have hN_iff : ∀ x y : H, x⁻¹ * y ∈ N ↔ ∀ u ∈ 𝒜, u x = u y := by
    intro x y
    refine ⟨fun hxy u hu ↦ ?_, fun hxy u hu ↦ ?_⟩
    · have h1 : orbitTranslate u x 1 (x⁻¹ * y) = orbitTranslate u x 1 1 :=
        hxy (orbitTranslate u x 1) (h𝒜_closed u hu x 1)
      simpa [orbitTranslate, mul_one, mul_inv_cancel_left] using h1.symm
    · have h1 : orbitTranslate u x⁻¹ 1 x = orbitTranslate u x⁻¹ 1 y :=
        hxy (orbitTranslate u x⁻¹ 1) (h𝒜_closed u hu x⁻¹ 1)
      simpa [orbitTranslate, mul_one, inv_mul_cancel] using h1.symm
  let uBar : 𝒜 → L → ℝ := fun u ↦
    Quotient.lift u.1 fun x y hxy ↦
      (hN_iff x y).mp (QuotientGroup.leftRel_apply.mp hxy) u.1 u.2
  let τL : TopologicalSpace L :=
    ⨅ u : 𝒜, TopologicalSpace.induced (uBar u) inferInstance
  let emb : L → (𝒜 → ℝ) := fun z u ↦ uBar u z
  have hemb : @Topology.IsEmbedding L (𝒜 → ℝ) τL _ emb := by
    refine ⟨⟨?_⟩, fun z₁ z₂ heq ↦ ?_⟩
    · rw [Pi.topologicalSpace, induced_iInf]
      refine iInf_congr fun u ↦ ?_
      rw [induced_compose]
      rfl
    · rcases hp_surj z₁ with ⟨x₁, rfl⟩
      rcases hp_surj z₂ with ⟨x₂, rfl⟩
      apply QuotientGroup.eq.mpr
      rw [hN_iff]
      intro u hu
      exact congrFun heq ⟨u, hu⟩
  have _ : Countable 𝒜 := h𝒜_countable.to_subtype
  have hL_t35 : @T35Space L τL := hemb.t35Space
  have hL_sc : @SecondCountableTopology L τL := hemb.secondCountableTopology
  have hp_cont : @Continuous H L _ τL p :=
    continuous_iInf_rng.mpr fun u ↦ continuous_induced_rng.mpr (h𝒜_cont u.1 u.2)
  have hL_sep : @SeparatelyContinuousMul L τL _ :=
    { continuous_const_mul := by
        intro a
        rcases hp_surj a with ⟨x, rfl⟩
        refine continuous_iInf_rng.mpr fun u ↦ continuous_induced_rng.mpr ?_
        let u' : 𝒜 := ⟨orbitTranslate u.1 x 1, h𝒜_closed u.1 u.2 x 1⟩
        have hcomp : (uBar u ∘ fun z : L ↦ p x * z) = uBar u' := by
          ext z
          rcases hp_surj z with ⟨y, rfl⟩
          have hmul : p x * p y = p (x * y) := (map_mul p x y).symm
          rw [Function.comp_apply, hmul]
          change u.1 (x * y) = orbitTranslate u.1 x 1 y
          simp [orbitTranslate]
        rw [hcomp]
        exact continuous_iInf_dom (i := u') continuous_induced_dom
      continuous_mul_const := by
        intro a
        rcases hp_surj a with ⟨x, rfl⟩
        refine continuous_iInf_rng.mpr fun u ↦ continuous_induced_rng.mpr ?_
        let u'' : 𝒜 := ⟨orbitTranslate u.1 1 x, h𝒜_closed u.1 u.2 1 x⟩
        have hcomp : (uBar u ∘ fun z : L ↦ z * p x) = uBar u'' := by
          ext z
          rcases hp_surj z with ⟨y, rfl⟩
          have hmul : p y * p x = p (y * x) := (map_mul p y x).symm
          rw [Function.comp_apply, hmul]
          change u.1 (y * x) = orbitTranslate u.1 1 x y
          simp [orbitTranslate]
        rw [hcomp]
        exact continuous_iInf_dom (i := u'') continuous_induced_dom }
  let h_fam : ι → @ContinuousMap L ℝ τL _ := fun i ↦
    let ui : 𝒜 := ⟨ℱ i, hℱ_mem i⟩
    ⟨uBar ui, continuous_iInf_dom (i := ui) continuous_induced_dom⟩
  exact ⟨L, inferInstance, τL, p, h_fam, ⟨hL_sep, hL_sc, hL_t35⟩, hp_cont, hp_surj,
    fun _ _ ↦ rfl⟩

/-- **Proposition 4.5 (, quasitopological case)**: If $H$ is a
countable quasitopological group and $\mathcal{F} \subseteq C(H, \mathbb{R})$ is a countable
family, then every member of $\mathcal{F}$ factors continuously through a continuous surjective
homomorphism onto a second-countable Tychonoff quasitopological group $L^*$. -/
theorem exists_countable_family_factorization_isSCQGTych
    {H : Type u} [Group H] [TopologicalSpace H] [Countable H]
    [SeparatelyContinuousMul H] [ContinuousInv H]
    {ι : Type*} [Countable ι] (ℱ : ι → C(H, ℝ)) :
    ∃ (L : Type u) (_ : Group L) (_ : TopologicalSpace L)
      (p : H →* L) (h_fam : ι → C(L, ℝ)),
      IsSCQGTych L ∧ Continuous p ∧ Function.Surjective p ∧
        ∀ (i : ι) (x : H), ℱ i x = h_fam i (p x) := by
  rcases exists_countable_family_factorization ℱ with
    ⟨L, _, tL, p, h_fam, hL_scsg, hp_cont, hp_surj, hfac⟩
  let _ : TopologicalSpace L := tL
  have _ : SeparatelyContinuousMul L := hL_scsg.1
  have _ : SecondCountableTopology L := hL_scsg.2.1
  have _ : T35Space L := hL_scsg.2.2
  refine ⟨Symmetrized L, inferInstance, inferInstance,
    Symmetrized.symmetrizedLift p,
    fun i ↦ (h_fam i).comp ⟨Symmetrized.symmetrizedHom L, Symmetrized.continuous_symmetrizedHom L⟩,
    ⟨inferInstance, inferInstance, (Symmetrized.isEmbedding_diag L).secondCountableTopology,
      (Symmetrized.isEmbedding_diag L).t35Space⟩,
    Symmetrized.continuous_symmetrizedLift hp_cont,
    Symmetrized.surjective_symmetrizedLift hp_surj,
    hfac⟩

end SemitopologicalGroup

namespace SemitopologicalAddGroup

/-- Additive counterpart of `SemitopologicalGroup.exists_countable_family_factorization`. -/
theorem exists_countable_family_factorization
    {H : Type u} [AddGroup H] [TopologicalSpace H] [Countable H] [SeparatelyContinuousAdd H]
    {ι : Type*} [Countable ι] (ℱ : ι → C(H, ℝ)) :
    ∃ (L : Type u) (_ : AddGroup L) (_ : TopologicalSpace L)
      (p : H →+ L) (h_fam : ι → C(L, ℝ)),
      IsSCSGTych L ∧ Continuous p ∧ Function.Surjective p ∧
        ∀ (i : ι) (x : H), ℱ i x = h_fam i (p x) := by
  let _ : TopologicalSpace (Multiplicative H) := ‹TopologicalSpace H›
  have _ : Countable (Multiplicative H) := ‹Countable H›
  have _ : SeparatelyContinuousMul (Multiplicative H) := mulSepMulOfAdd H
  rcases SemitopologicalGroup.exists_countable_family_factorization
    (H := Multiplicative H) ℱ with ⟨L, _, tL, p, h_fam, hL, hpc, hps, hfac⟩
  let _ : TopologicalSpace (Additive L) := tL
  have _ := hL.1
  exact ⟨Additive L, inferInstance, tL, p.toAdditive, h_fam,
    ⟨addSepAddOfMul L, hL.2.1, hL.2.2⟩, hpc, hps, hfac⟩

/-- Additive counterpart of
`SemitopologicalGroup.exists_countable_family_factorization_isSCQGTych`. -/
theorem exists_countable_family_factorization_isSCQGTych
    {H : Type u} [AddGroup H] [TopologicalSpace H] [Countable H]
    [SeparatelyContinuousAdd H] [ContinuousNeg H]
    {ι : Type*} [Countable ι] (ℱ : ι → C(H, ℝ)) :
    ∃ (L : Type u) (_ : AddGroup L) (_ : TopologicalSpace L)
      (p : H →+ L) (h_fam : ι → C(L, ℝ)),
      IsSCQGTych L ∧ Continuous p ∧ Function.Surjective p ∧
        ∀ (i : ι) (x : H), ℱ i x = h_fam i (p x) := by
  let _ : TopologicalSpace (Multiplicative H) := ‹TopologicalSpace H›
  have _ : Countable (Multiplicative H) := ‹Countable H›
  have _ : SeparatelyContinuousMul (Multiplicative H) := mulSepMulOfAdd H
  have _ : ContinuousInv (Multiplicative H) := mulContInvOfNeg H
  rcases SemitopologicalGroup.exists_countable_family_factorization_isSCQGTych
    (H := Multiplicative H) ℱ with ⟨L, _, tL, p, h_fam, hL, hpc, hps, hfac⟩
  let _ : TopologicalSpace (Additive L) := tL
  have _ := hL.1
  have _ := hL.2.1
  exact ⟨Additive L, inferInstance, tL, p.toAdditive, h_fam,
    ⟨addSepAddOfMul L, addContNegOfInv L, hL.2.2.1, hL.2.2.2⟩, hpc, hps, hfac⟩

end SemitopologicalAddGroup

namespace SemitopologicalGroup

private lemma isEmbedding_hilbertCube_to_nat_real :
    Topology.IsEmbedding (fun q : TopologicalSpace.HilbertCube ↦ fun n : ℕ ↦ (q n : ℝ)) := by
  refine ⟨⟨?_⟩, fun q₁ q₂ h ↦ funext fun n ↦ Subtype.ext (congrFun h n)⟩
  rw [Pi.topologicalSpace, Pi.topologicalSpace, induced_iInf]
  refine iInf_congr fun n ↦ ?_
  rw [instTopologicalSpaceSubtype, induced_compose, induced_compose]
  rfl

private lemma factorsThrough_of_isEmbedding_nat_real
    {𝒪 : ∀ (L : Type u) [Group L] [TopologicalSpace L], Prop}
    {H : Type u} [Group H] [TopologicalSpace H]
    (hprod : ∀ ℱ : ℕ → C(H, ℝ),
      ∃ (L : Type u) (_ : Group L) (_ : TopologicalSpace L)
        (p : H →* L) (h_fam : ℕ → C(L, ℝ)),
        𝒪 L ∧ Continuous p ∧ Function.Surjective p ∧
          ∀ (n : ℕ) (x : H), ℱ n x = h_fam n (p x))
    {X : Type v} [TopologicalSpace X] {emb : X → (ℕ → ℝ)}
    (hemb : Topology.IsEmbedding emb) {f : H → X} (hf : Continuous f) :
    FactorsThrough 𝒪 f := by
  classical
  let ℱ : ℕ → C(H, ℝ) := fun n ↦
    ⟨fun x ↦ emb (f x) n, (continuous_apply n).comp (hemb.continuous.comp hf)⟩
  rcases hprod ℱ with ⟨L, _, tL, p, h_fam, hL, hpc, hps, hfac⟩
  let _ : TopologicalSpace L := tL
  let Φ : L → (ℕ → ℝ) := fun z n ↦ h_fam n z
  have hΦ_cont : Continuous Φ := continuous_pi fun n ↦ (h_fam n).continuous
  have hΦ_range : ∀ z : L, ∃ x : X, Φ z = emb x := by
    intro z
    rcases hps z with ⟨g, rfl⟩
    exact ⟨f g, funext fun n ↦ (hfac n g).symm⟩
  have hX_ne : Nonempty X := let ⟨x, _⟩ := hΦ_range 1; ⟨x⟩
  let invEmb : (ℕ → ℝ) → X := Function.invFun emb
  have hinv_left : ∀ x : X, invEmb (emb x) = x := Function.leftInverse_invFun hemb.injective
  let h : L → X := invEmb ∘ Φ
  have hemb_h : emb ∘ h = Φ := by
    ext z
    rcases hΦ_range z with ⟨x, hx⟩
    simp [h, hx, hinv_left]
  have hh_cont : Continuous h := by
    rw [hemb.isInducing.continuous_iff, hemb_h]
    exact hΦ_cont
  refine ⟨L, inferInstance, tL, hL, p, h, hpc, hps, hh_cont, ?_⟩
  ext g
  have hΦp : Φ (p g) = emb (f g) := funext fun n ↦ (hfac n g).symm
  simp [h, hΦp, hinv_left]

/-- **Theorem 4.6 (, real-valued semitopological case)**: Every countable
semitopological group $H$ is $(\mathbb{R}, \mathbb{SCSG}_t)$-factorizable. -/
theorem isSpaceFactorizable_real_isSCSGTych_of_countable
    (H : Type u) [Group H] [TopologicalSpace H] [Countable H] [SeparatelyContinuousMul H] :
    IsSpaceFactorizable IsSCSGTych H ℝ := by
  intro f hf
  rcases exists_countable_family_factorization (fun _ : Unit ↦ ⟨f, hf⟩) with
    ⟨L, _, tL, p, h_fam, hL, hpc, hps, hfac⟩
  exact ⟨L, inferInstance, tL, hL, p, h_fam (), hpc, hps, (h_fam ()).continuous,
    funext fun x ↦ hfac () x⟩

/-- **Theorem 4.6 (, real-valued quasitopological case)**: Every countable
quasitopological group $H$ is $(\mathbb{R}, \mathbb{SCQG}_t)$-factorizable. -/
theorem isSpaceFactorizable_real_isSCQGTych_of_countable
    (H : Type u) [Group H] [TopologicalSpace H] [Countable H]
    [SeparatelyContinuousMul H] [ContinuousInv H] :
    IsSpaceFactorizable IsSCQGTych H ℝ := by
  intro f hf
  rcases exists_countable_family_factorization_isSCQGTych (fun _ : Unit ↦ ⟨f, hf⟩) with
    ⟨L, _, tL, p, h_fam, hL, hpc, hps, hfac⟩
  exact ⟨L, inferInstance, tL, hL, p, h_fam (), hpc, hps, (h_fam ()).continuous,
    funext fun x ↦ hfac () x⟩

/-- **Theorem 4.6 (, separable metrizable semitopological case)**: Every
countable semitopological group $H$ is $(X, \mathbb{SCSG}_t)$-factorizable for every separable
metrizable space $X$. -/
theorem isSpaceFactorizable_separable_metrizable_isSCSGTych_of_countable
    (H : Type u) [Group H] [TopologicalSpace H] [Countable H] [SeparatelyContinuousMul H]
    (X : Type v) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SeparableSpace X] :
    IsSpaceFactorizable IsSCSGTych H X := by
  rcases TopologicalSpace.exists_isEmbedding_hilbertCube X with ⟨j, hj⟩
  intro f hf
  exact factorsThrough_of_isEmbedding_nat_real exists_countable_family_factorization
    (isEmbedding_hilbertCube_to_nat_real.comp hj) hf

/-- **Theorem 4.6 (, separable metrizable quasitopological case)**: Every
countable quasitopological group $H$ is $(X, \mathbb{SCQG}_t)$-factorizable for every separable
metrizable space $X$. -/
theorem isSpaceFactorizable_separable_metrizable_isSCQGTych_of_countable
    (H : Type u) [Group H] [TopologicalSpace H] [Countable H]
    [SeparatelyContinuousMul H] [ContinuousInv H]
    (X : Type v) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SeparableSpace X] :
    IsSpaceFactorizable IsSCQGTych H X := by
  rcases TopologicalSpace.exists_isEmbedding_hilbertCube X with ⟨j, hj⟩
  intro f hf
  exact factorsThrough_of_isEmbedding_nat_real exists_countable_family_factorization_isSCQGTych
    (isEmbedding_hilbertCube_to_nat_real.comp hj) hf

/-- **Theorem 4.6 (, class form, semitopological case)**: Every countable
semitopological group $H$ is $(\mathcal{X}, \mathbb{SCSG}_t)$-factorizable for the class
$\mathcal{X}$ of separable metrizable spaces. -/
theorem isClassFactorizable_separable_metrizable_isSCSGTych_of_countable
    (H : Type u) [Group H] [TopologicalSpace H] [Countable H] [SeparatelyContinuousMul H] :
    IsClassFactorizable
      (fun (X : Type v) _ ↦ TopologicalSpace.MetrizableSpace X ∧ SeparableSpace X)
      IsSCSGTych H := fun X _ hX ↦ by
  let _ := hX.1
  let _ := hX.2
  exact isSpaceFactorizable_separable_metrizable_isSCSGTych_of_countable H X

/-- **Theorem 4.6 (, class form, quasitopological case)**: Every countable
quasitopological group $H$ is $(\mathcal{X}, \mathbb{SCQG}_t)$-factorizable for the class
$\mathcal{X}$ of separable metrizable spaces. -/
theorem isClassFactorizable_separable_metrizable_isSCQGTych_of_countable
    (H : Type u) [Group H] [TopologicalSpace H] [Countable H]
    [SeparatelyContinuousMul H] [ContinuousInv H] :
    IsClassFactorizable
      (fun (X : Type v) _ ↦ TopologicalSpace.MetrizableSpace X ∧ SeparableSpace X)
      IsSCQGTych H := fun X _ hX ↦ by
  let _ := hX.1
  let _ := hX.2
  exact isSpaceFactorizable_separable_metrizable_isSCQGTych_of_countable H X

end SemitopologicalGroup

namespace SemitopologicalAddGroup

/-- Additive counterpart of
`SemitopologicalGroup.isSpaceFactorizable_real_isSCSGTych_of_countable`. -/
theorem isSpaceFactorizable_real_isSCSGTych_of_countable
    (H : Type u) [AddGroup H] [TopologicalSpace H] [Countable H] [SeparatelyContinuousAdd H] :
    IsSpaceFactorizable IsSCSGTych H ℝ := by
  intro f hf
  rcases exists_countable_family_factorization (fun _ : Unit ↦ ⟨f, hf⟩) with
    ⟨L, _, tL, p, h_fam, hL, hpc, hps, hfac⟩
  exact ⟨L, inferInstance, tL, hL, p, h_fam (), hpc, hps, (h_fam ()).continuous,
    funext fun x ↦ hfac () x⟩

/-- Additive counterpart of
`SemitopologicalGroup.isSpaceFactorizable_real_isSCQGTych_of_countable`. -/
theorem isSpaceFactorizable_real_isSCQGTych_of_countable
    (H : Type u) [AddGroup H] [TopologicalSpace H] [Countable H]
    [SeparatelyContinuousAdd H] [ContinuousNeg H] :
    IsSpaceFactorizable IsSCQGTych H ℝ := by
  intro f hf
  rcases exists_countable_family_factorization_isSCQGTych (fun _ : Unit ↦ ⟨f, hf⟩) with
    ⟨L, _, tL, p, h_fam, hL, hpc, hps, hfac⟩
  exact ⟨L, inferInstance, tL, hL, p, h_fam (), hpc, hps, (h_fam ()).continuous,
    funext fun x ↦ hfac () x⟩

/-- Additive counterpart of
`SemitopologicalGroup.isSpaceFactorizable_separable_metrizable_isSCSGTych_of_countable`. -/
theorem isSpaceFactorizable_separable_metrizable_isSCSGTych_of_countable
    (H : Type u) [AddGroup H] [TopologicalSpace H] [Countable H] [SeparatelyContinuousAdd H]
    (X : Type v) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SeparableSpace X] :
    IsSpaceFactorizable IsSCSGTych H X := by
  let _ : TopologicalSpace (Multiplicative H) := ‹TopologicalSpace H›
  have _ : Countable (Multiplicative H) := ‹Countable H›
  have _ : SeparatelyContinuousMul (Multiplicative H) := mulSepMulOfAdd H
  intro f hf
  rcases SemitopologicalGroup.isSpaceFactorizable_separable_metrizable_isSCSGTych_of_countable
    (Multiplicative H) X f hf with ⟨L, _, tL, hL, p, h, hpc, hps, hhc, hfeq⟩
  let _ : TopologicalSpace (Additive L) := tL
  have _ := hL.1
  exact ⟨Additive L, inferInstance, tL, ⟨addSepAddOfMul L, hL.2.1, hL.2.2⟩,
    p.toAdditive, h, hpc, hps, hhc, hfeq⟩

/-- Additive counterpart of
`SemitopologicalGroup.isSpaceFactorizable_separable_metrizable_isSCQGTych_of_countable`. -/
theorem isSpaceFactorizable_separable_metrizable_isSCQGTych_of_countable
    (H : Type u) [AddGroup H] [TopologicalSpace H] [Countable H]
    [SeparatelyContinuousAdd H] [ContinuousNeg H]
    (X : Type v) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [SeparableSpace X] :
    IsSpaceFactorizable IsSCQGTych H X := by
  let _ : TopologicalSpace (Multiplicative H) := ‹TopologicalSpace H›
  have _ : Countable (Multiplicative H) := ‹Countable H›
  have _ : SeparatelyContinuousMul (Multiplicative H) := mulSepMulOfAdd H
  have _ : ContinuousInv (Multiplicative H) := mulContInvOfNeg H
  intro f hf
  rcases SemitopologicalGroup.isSpaceFactorizable_separable_metrizable_isSCQGTych_of_countable
    (Multiplicative H) X f hf with ⟨L, _, tL, hL, p, h, hpc, hps, hhc, hfeq⟩
  let _ : TopologicalSpace (Additive L) := tL
  have _ := hL.1
  have _ := hL.2.1
  exact ⟨Additive L, inferInstance, tL, ⟨addSepAddOfMul L, addContNegOfInv L, hL.2.2.1, hL.2.2.2⟩,
    p.toAdditive, h, hpc, hps, hhc, hfeq⟩

/-- Additive counterpart of
`SemitopologicalGroup.isClassFactorizable_separable_metrizable_isSCSGTych_of_countable`. -/
theorem isClassFactorizable_separable_metrizable_isSCSGTych_of_countable
    (H : Type u) [AddGroup H] [TopologicalSpace H] [Countable H] [SeparatelyContinuousAdd H] :
    IsClassFactorizable
      (fun (X : Type v) _ ↦ TopologicalSpace.MetrizableSpace X ∧ SeparableSpace X)
      IsSCSGTych H := fun X _ hX ↦ by
  let _ := hX.1
  let _ := hX.2
  exact isSpaceFactorizable_separable_metrizable_isSCSGTych_of_countable H X

/-- Additive counterpart of
`SemitopologicalGroup.isClassFactorizable_separable_metrizable_isSCQGTych_of_countable`. -/
theorem isClassFactorizable_separable_metrizable_isSCQGTych_of_countable
    (H : Type u) [AddGroup H] [TopologicalSpace H] [Countable H]
    [SeparatelyContinuousAdd H] [ContinuousNeg H] :
    IsClassFactorizable
      (fun (X : Type v) _ ↦ TopologicalSpace.MetrizableSpace X ∧ SeparableSpace X)
      IsSCQGTych H := fun X _ hX ↦ by
  let _ := hX.1
  let _ := hX.2
  exact isSpaceFactorizable_separable_metrizable_isSCQGTych_of_countable H X

end SemitopologicalAddGroup

end CountableOrbitsAndFactorization

end Papers.arxiv_2610_15385
