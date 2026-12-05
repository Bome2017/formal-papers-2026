module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shirin Alimirzaei, Dave Witte Morris,
   "Isomorphisms of abelian Cayley graphs with their natural edge-colouring", arXiv:2609.09563v1,
   https://arxiv.org/abs/2609.09563v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Edge-Coloured Abelian Cayley Graphs: Core Definitions and Basic API

This module introduces the foundational definitions for chromatic isomorphisms and Colour-preserving
Automorphism (CCA) rigidity of abelian Cayley graphs over Mathlib's `SimpleGraph.addCayley`:

* **Connectedness & edge-crossing**: `SimpleGraph.addCayley_adj_of_neg_eq`,
  `SimpleGraph.addCayley_connected_iff`, `SimpleGraph.exists_not_and_add_of_connected`, and
  `SimpleGraph.exists_and_not_add_of_connected`.
* **Affine bijections**: `AddGroup.IsAffineBijection`, characterization as composition of a group
  isomorphism and translation on either side, and closure under identity, composition, inverse, and
  left translation.
* **Colour-preserving and chromatic isomorphisms**: `SimpleGraph.IsColourPreservingAut`,
  `SimpleGraph.IsChromaticIso` (respecting the natural $\{\pm s\}$ edge-colouring via a
  negation-equivariant bijection $\pi \colon S_1 \simeq S_2$), `SimpleGraph.IsWeakChromaticIso`
  (the weaker condition omitting $\pi(-s) = -\pi(s)$), and `SimpleGraph.IsAddMulChromaticIso`,
  together with permanence under group isomorphisms, translations, composition, and inversion,
  and equivalence of weak and chromatic automorphisms when $S$ is finite.
* **CCA properties and $T(S, c)$ sets**: `SimpleGraph.IsCCA`, `SimpleGraph.IsStronglyCCA`,
  `SimpleGraph.abelianCayleyTSet`.
* **Local neighbour bijections $\pi^\varphi_g$**: `SimpleGraph.cayleyStepFun`,
  `SimpleGraph.cayleyStepEquiv`, and `SimpleGraph.IsChromaticIso.stepEquiv`.

## Main declarations

* `SimpleGraph.addCayley_adj_of_neg_eq`, `SimpleGraph.addCayley_connected_iff`,
  `SimpleGraph.exists_not_and_add_of_connected`, `SimpleGraph.exists_and_not_add_of_connected`
* `AddGroup.IsAffineBijection`, `AddGroup.isAffineBijection_iff_exists_add_left`
* `SimpleGraph.IsColourPreservingAut`, `SimpleGraph.IsChromaticIso`,
  `SimpleGraph.IsWeakChromaticIso`, `SimpleGraph.IsAddMulChromaticIso`
* `SimpleGraph.IsCCA`, `SimpleGraph.IsStronglyCCA`, `SimpleGraph.abelianCayleyTSet`
* `SimpleGraph.cayleyStepFun`, `SimpleGraph.cayleyStepEquiv`,
  `SimpleGraph.IsChromaticIso.stepEquiv`

## Source correspondence

Corresponds to Section 1 (Definition 1.1, Definition 1.5, Theorem 1.6 notation) and Section 2
(Definition 2.1) of Shirin Alimirzaei and Dave Witte Morris,
*Isomorphisms of abelian Cayley graphs with their natural edge-colouring* (`arXiv:2609.09563`).
-/

@[expose] public section

open scoped Pointwise

namespace Papers.arxiv_2609_09563

open SimpleGraph

section AffineBijection

variable {G₁ G₂ G₃ : Type*} [AddGroup G₁] [AddGroup G₂] [AddGroup G₃]

/-- A map $\varphi \colon G_1 \to G_2$ is an *affine bijection* if it is the composition of a group
isomorphism $\tau \colon G_1 \simeq_+ G_2$ and a translation $x \mapsto \tau(x) + b$ (or,
equivalently in `isAffineBijection_iff_exists_add_left`, $x \mapsto \tau(x + g_1)$). -/
def IsAffineBijection (φ : G₁ → G₂) : Prop :=
  ∃ (τ : G₁ ≃+ G₂) (b : G₂), ∀ x : G₁, φ x = τ x + b

/-- Definitional unfolding of `AddGroup.IsAffineBijection`. -/
lemma isAffineBijection_def (φ : G₁ → G₂) :
    IsAffineBijection φ = ∃ (τ : G₁ ≃+ G₂) (b : G₂), ∀ x : G₁, φ x = τ x + b := rfl

/-- Logical characterization of `AddGroup.IsAffineBijection`. -/
@[simp, grind =]
lemma isAffineBijection_iff {φ : G₁ → G₂} :
    IsAffineBijection φ ↔ ∃ (τ : G₁ ≃+ G₂) (b : G₂), ∀ x : G₁, φ x = τ x + b := Iff.rfl

/-- An affine bijection $\varphi(x) = \tau(x) + b$ also writes as $\varphi(x) = \tau(x + g_1)$ for
$g_1 = \tau^{-1}(b)$. -/
theorem isAffineBijection_iff_exists_add_left {φ : G₁ → G₂} :
    IsAffineBijection φ ↔ ∃ (τ : G₁ ≃+ G₂) (g₁ : G₁), ∀ x : G₁, φ x = τ (x + g₁) := by
  constructor
  · rintro ⟨τ, b, hφ⟩
    refine ⟨τ, τ.symm b, fun x ↦ ?_⟩
    rw [map_add, τ.apply_symm_apply, hφ]
  · rintro ⟨τ, g₁, hφ⟩
    refine ⟨τ, τ g₁, fun x ↦ ?_⟩
    rw [hφ, map_add]

/-- Every affine bijection is bijective. -/
theorem IsAffineBijection.bijective {φ : G₁ → G₂} (hφ : IsAffineBijection φ) :
    Function.Bijective φ := by
  rcases hφ with ⟨τ, b, h⟩
  have hfun : φ = Equiv.addRight b ∘ τ := funext h
  rw [hfun]
  exact (Equiv.addRight b).bijective.comp τ.bijective

/-- The identity map is an affine bijection. -/
theorem isAffineBijection_id (G : Type*) [AddGroup G] : IsAffineBijection (id : G → G) :=
  ⟨AddEquiv.refl G, 0, fun _ ↦ (add_zero _).symm⟩

/-- Every group isomorphism is an affine bijection. -/
theorem isAffineBijection_addEquiv (τ : G₁ ≃+ G₂) : IsAffineBijection τ :=
  ⟨τ, 0, fun x ↦ (add_zero (τ x)).symm⟩

/-- Every right translation $x \mapsto x + b$ is an affine bijection. -/
theorem isAffineBijection_addRight (b : G₁) : IsAffineBijection (fun x : G₁ ↦ x + b) :=
  ⟨AddEquiv.refl G₁, b, fun _ ↦ rfl⟩

/-- Every left translation $x \mapsto b + x$ in an abelian group is an affine bijection. -/
theorem isAffineBijection_addLeft {G : Type*} [AddCommGroup G] (b : G) :
    IsAffineBijection (fun x : G ↦ b + x) :=
  ⟨AddEquiv.refl G, b, fun x ↦ add_comm b x⟩

/-- Composition of affine bijections is an affine bijection. -/
theorem IsAffineBijection.comp {ψ : G₂ → G₃} {φ : G₁ → G₂}
    (hψ : IsAffineBijection ψ) (hφ : IsAffineBijection φ) :
    IsAffineBijection (ψ ∘ φ) := by
  rcases hφ with ⟨τ₁, b₁, h₁⟩
  rcases hψ with ⟨τ₂, b₂, h₂⟩
  refine ⟨τ₁.trans τ₂, τ₂ b₁ + b₂, fun x ↦ ?_⟩
  simp only [Function.comp_apply, h₁, h₂, AddEquiv.coe_trans, map_add, add_assoc]

/-- The inverse of an affine bijection `φ : G₁ ≃ G₂` is an affine bijection. -/
theorem IsAffineBijection.symm_of_equiv {φ : G₁ ≃ G₂} (hφ : IsAffineBijection φ) :
    IsAffineBijection φ.symm := by
  rcases hφ with ⟨τ, b, h⟩
  refine ⟨τ.symm, τ.symm (-b), fun y ↦ ?_⟩
  apply φ.injective
  rw [φ.apply_symm_apply, h, map_add, τ.apply_symm_apply, τ.apply_symm_apply,
    neg_add_cancel_right]

end AffineBijection

section CayleyBasics

variable {G : Type*} [AddGroup G]

/-- In an additive group, symmetric subsets ($-S = S$) satisfy `∀ s ∈ S, -s ∈ S`. -/
lemma neg_eq_self_iff_forall_neg_mem {S : Set G} : -S = S ↔ ∀ s ∈ S, -s ∈ S := by
  constructor
  · intro h s hs
    rw [← h]
    exact Set.neg_mem_neg.mpr hs
  · intro h
    ext s
    refine ⟨fun hs ↦ ?_, fun hs ↦ Set.mem_neg.mpr (h s hs)⟩
    have hns : -s ∈ S := Set.mem_neg.mp hs
    simpa only [neg_neg] using h (-s) hns

/-- Adjacency in `SimpleGraph.addCayley S` for a symmetric subset ($-S = S$): $u$ and $v$ are
adjacent if and only if $u \neq v$ and $-u + v \in S$. -/
theorem addCayley_adj_of_neg_eq {S : Set G} (hS : -S = S) {u v : G} :
    (addCayley S).Adj u v ↔ u ≠ v ∧ -u + v ∈ S := by
  rw [addCayley_adj]
  refine and_congr_right' ⟨?_, Or.inl⟩
  rintro (h | h)
  · exact h
  · have hneg : -(-v + u) ∈ -S := Set.neg_mem_neg.mpr h
    rw [hS, neg_add_rev, neg_neg] at hneg
    exact hneg

/-- In a connected Cayley graph `SimpleGraph.addCayley S`, the set $S$ generates $G$
(and conversely, generating sets yield connected Cayley graphs). -/
theorem addCayley_connected_iff {S : Set G} :
    (addCayley S).Connected ↔ AddSubgroup.closure S = ⊤ := by
  constructor
  · intro hc
    rw [eq_top_iff]
    intro g _
    obtain ⟨w⟩ := hc.preconnected 0 g
    suffices ∀ {u v : G}, (addCayley S).Walk u v → -u + v ∈ AddSubgroup.closure S by
      simpa using this w
    intro u v p
    induction p with
    | nil => simp
    | @cons a b c hadj _ ih =>
      have hab : -a + b ∈ AddSubgroup.closure S := by
        rcases ((addCayley_adj S a b).mp hadj).2 with h | h
        · exact AddSubgroup.subset_closure h
        · have hneg := (AddSubgroup.closure S).neg_mem (AddSubgroup.subset_closure h)
          simpa [neg_add_rev] using hneg
      have hsum := (AddSubgroup.closure S).add_mem hab ih
      simpa [add_assoc] using hsum
  · intro hgen
    refine ⟨fun u v ↦ ?_⟩
    have hreach : ∀ w : G, (addCayley S).Reachable 0 w := by
      intro w
      have hw : w ∈ AddSubgroup.closure S := hgen ▸ AddSubgroup.mem_top w
      refine AddSubgroup.closure_induction ?_ (Reachable.refl 0) ?_ ?_ hw
      · intro s hs
        by_cases hs0 : s = 0
        · subst hs0; exact Reachable.refl 0
        · exact ((addCayley_adj S 0 s).mpr ⟨Ne.symm hs0, Or.inl (by simpa using hs)⟩).reachable
      · intro x y _ _ hx hy
        obtain ⟨p⟩ := hy
        let f : addCayley S →g addCayley S :=
          { toFun := fun z ↦ x + z
            map_rel' := fun hadj ↦ addCayley_adj_add_iff_right.mpr hadj }
        exact hx.trans ⟨by simpa [f] using p.map f⟩
      · intro x _ hx
        obtain ⟨p⟩ := hx
        let f : addCayley S →g addCayley S :=
          { toFun := fun z ↦ -x + z
            map_rel' := fun hadj ↦ addCayley_adj_add_iff_right.mpr hadj }
        have hshift : (addCayley S).Reachable (-x) 0 := ⟨by simpa [f] using p.map f⟩
        exact hshift.symm
    exact (hreach u).symm.trans (hreach v)

private lemma exists_not_and_add_walk {S : Set G} (hS : -S = S)
    {P : G → Prop} {b a : G} (w : (addCayley S).Walk b a) (ha : P a) (hb : ¬ P b) :
    ∃ h : G, ∃ t ∈ S, ¬ P h ∧ P (h + t) := by
  induction w with
  | nil => exact (hb ha).elim
  | @cons u v c hadj _ ih =>
    by_cases hv : P v
    · obtain ⟨_, huv⟩ := (addCayley_adj_of_neg_eq hS).mp hadj
      refine ⟨u, -u + v, huv, hb, ?_⟩
      simpa using hv
    · exact ih ha hv

/-- If `(addCayley S).Connected` with symmetric `-S = S`, and `P : G → Prop` holds at `a` and
fails at `b`, then there exist `h : G` and `t ∈ S` with `¬ P h` and `P (h + t)`. -/
theorem exists_not_and_add_of_connected {S : Set G} (hS : -S = S)
    (hc : (addCayley S).Connected) {P : G → Prop} {a b : G} (ha : P a) (hb : ¬ P b) :
    ∃ h : G, ∃ t ∈ S, ¬ P h ∧ P (h + t) :=
  let ⟨w⟩ := hc.preconnected b a
  exists_not_and_add_walk hS w ha hb

/-- If `(addCayley S).Connected` with symmetric `-S = S`, and `P : G → Prop` holds at `a` and
fails at `b`, then there exist `h : G` and `t ∈ S` with `P h` and `¬ P (h + t)`. -/
theorem exists_and_not_add_of_connected {S : Set G} (hS : -S = S)
    (hc : (addCayley S).Connected) {P : G → Prop} {a b : G} (ha : P a) (hb : ¬ P b) :
    ∃ h : G, ∃ t ∈ S, P h ∧ ¬ P (h + t) := by
  obtain ⟨h, t, ht, hnh, hht⟩ :=
    exists_not_and_add_of_connected hS hc (P := fun x ↦ ¬ P x) hb (not_not.mpr ha)
  exact ⟨h, t, ht, not_not.mp hnh, hht⟩

end CayleyBasics

section ColourDefinitions

variable {G G₁ G₂ G₃ : Type*} [AddGroup G] [AddGroup G₁] [AddGroup G₂] [AddGroup G₃]

/-- An automorphism $\varphi$ of $\mathrm{Cay}(G; S)$ is *colour-preserving* if it preserves the
natural edge-colouring $\{\pm s\}$: for all $g \in G$ and $s \in S$,
$\varphi(g + s) \in \{\varphi(g) + s, \varphi(g) - s\}$. -/
def IsColourPreservingAut (S : Set G) (φ : addCayley S ≃g addCayley S) : Prop :=
  ∀ g : G, ∀ s ∈ S, φ (g + s) = φ g + s ∨ φ (g + s) = φ g - s

/-- Definitional unfolding of `SimpleGraph.IsColourPreservingAut`. -/
lemma isColourPreservingAut_def (S : Set G) (φ : addCayley S ≃g addCayley S) :
    IsColourPreservingAut S φ =
      (∀ g : G, ∀ s ∈ S, φ (g + s) = φ g + s ∨ φ (g + s) = φ g - s) := rfl

/-- Logical characterization of `SimpleGraph.IsColourPreservingAut`. -/
@[simp, grind =]
lemma isColourPreservingAut_iff {S : Set G} {φ : addCayley S ≃g addCayley S} :
    IsColourPreservingAut S φ ↔
      ∀ g : G, ∀ s ∈ S, φ (g + s) = φ g + s ∨ φ (g + s) = φ g - s := Iff.rfl

/-- An isomorphism $\varphi \colon \mathrm{Cay}(G_1; S_1) \simeq_g \mathrm{Cay}(G_2; S_2)$ is
*chromatic* if it respects the natural $\{\pm s\}$ edge-colourings: there is a negation-equivariant
bijection $\pi \colon S_1 \simeq S_2$ ($\pi(-s) = -\pi(s)$ whenever $-s \in S_1$) such that
$\varphi(g + s) \in \{\varphi(g) \pm \pi(s)\}$ for all $g \in G_1$ and $s \in S_1$. -/
def IsChromaticIso (S₁ : Set G₁) (S₂ : Set G₂) (φ : addCayley S₁ ≃g addCayley S₂) : Prop :=
  ∃ π : S₁ ≃ S₂,
    (∀ s : S₁, ∀ hs : -s.1 ∈ S₁, (π ⟨-s.1, hs⟩).1 = -(π s).1) ∧
    ∀ (g : G₁) (s : S₁), φ (g + s.1) = φ g + (π s).1 ∨ φ (g + s.1) = φ g - (π s).1

/-- Definitional unfolding of `SimpleGraph.IsChromaticIso`. -/
lemma isChromaticIso_def (S₁ : Set G₁) (S₂ : Set G₂) (φ : addCayley S₁ ≃g addCayley S₂) :
    IsChromaticIso S₁ S₂ φ =
      (∃ π : S₁ ≃ S₂,
        (∀ s : S₁, ∀ hs : -s.1 ∈ S₁, (π ⟨-s.1, hs⟩).1 = -(π s).1) ∧
        ∀ (g : G₁) (s : S₁), φ (g + s.1) = φ g + (π s).1 ∨ φ (g + s.1) = φ g - (π s).1) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsChromaticIso`. -/
@[simp, grind =]
lemma isChromaticIso_iff {S₁ : Set G₁} {S₂ : Set G₂} {φ : addCayley S₁ ≃g addCayley S₂} :
    IsChromaticIso S₁ S₂ φ ↔
      ∃ π : S₁ ≃ S₂,
        (∀ s : S₁, ∀ hs : -s.1 ∈ S₁, (π ⟨-s.1, hs⟩).1 = -(π s).1) ∧
        ∀ (g : G₁) (s : S₁), φ (g + s.1) = φ g + (π s).1 ∨ φ (g + s.1) = φ g - (π s).1 :=
  Iff.rfl

/-- The weaker condition on `φ : addCayley S₁ ≃g addCayley S₂` asking only for an arbitrary
bijection `π : S₁ ≃ S₂` (without negation-equivariance `π(-s) = -π(s)`) satisfying
`φ(g + s) ∈ {φ(g) ± π(s)}`. -/
def IsWeakChromaticIso (S₁ : Set G₁) (S₂ : Set G₂) (φ : addCayley S₁ ≃g addCayley S₂) : Prop :=
  ∃ π : S₁ ≃ S₂, ∀ (g : G₁) (s : S₁),
    φ (g + s.1) = φ g + (π s).1 ∨ φ (g + s.1) = φ g - (π s).1

/-- Definitional unfolding of `SimpleGraph.IsWeakChromaticIso`. -/
lemma isWeakChromaticIso_def (S₁ : Set G₁) (S₂ : Set G₂) (φ : addCayley S₁ ≃g addCayley S₂) :
    IsWeakChromaticIso S₁ S₂ φ =
      (∃ π : S₁ ≃ S₂, ∀ (g : G₁) (s : S₁),
        φ (g + s.1) = φ g + (π s).1 ∨ φ (g + s.1) = φ g - (π s).1) := rfl

/-- Logical characterization of `SimpleGraph.IsWeakChromaticIso`. -/
@[simp, grind =]
lemma isWeakChromaticIso_iff {S₁ : Set G₁} {S₂ : Set G₂}
    {φ : addCayley S₁ ≃g addCayley S₂} :
    IsWeakChromaticIso S₁ S₂ φ ↔
      ∃ π : S₁ ≃ S₂, ∀ (g : G₁) (s : S₁),
        φ (g + s.1) = φ g + (π s).1 ∨ φ (g + s.1) = φ g - (π s).1 := Iff.rfl

/-- Every chromatic isomorphism satisfies `SimpleGraph.IsWeakChromaticIso`. -/
theorem IsChromaticIso.isWeakChromaticIso {S₁ : Set G₁} {S₂ : Set G₂}
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) :
    IsWeakChromaticIso S₁ S₂ φ :=
  ⟨hφ.choose, hφ.choose_spec.2⟩

/-- Multiplicative-group chromatic isomorphism from an additive Cayley graph
`SimpleGraph.addCayley S₁` to a multiplicative Cayley graph `SimpleGraph.mulCayley S₂`. -/
def IsAddMulChromaticIso {H : Type*} [Group H] (S₁ : Set G₁) (S₂ : Set H)
    (φ : addCayley S₁ ≃g mulCayley S₂) : Prop :=
  ∃ π : S₁ ≃ S₂,
    (∀ s : S₁, ∀ hs : -s.1 ∈ S₁, (π ⟨-s.1, hs⟩).1 = ((π s).1)⁻¹) ∧
    ∀ (g : G₁) (s : S₁), φ (g + s.1) = φ g * (π s).1 ∨ φ (g + s.1) = φ g * ((π s).1)⁻¹

/-- Definitional unfolding of `SimpleGraph.IsAddMulChromaticIso`. -/
lemma isAddMulChromaticIso_def {H : Type*} [Group H] (S₁ : Set G₁) (S₂ : Set H)
    (φ : addCayley S₁ ≃g mulCayley S₂) :
    IsAddMulChromaticIso S₁ S₂ φ =
      (∃ π : S₁ ≃ S₂,
        (∀ s : S₁, ∀ hs : -s.1 ∈ S₁, (π ⟨-s.1, hs⟩).1 = ((π s).1)⁻¹) ∧
        ∀ (g : G₁) (s : S₁), φ (g + s.1) = φ g * (π s).1 ∨ φ (g + s.1) = φ g * ((π s).1)⁻¹) :=
  rfl

/-- Logical characterization of `SimpleGraph.IsAddMulChromaticIso`. -/
@[simp, grind =]
lemma isAddMulChromaticIso_iff {H : Type*} [Group H] {S₁ : Set G₁} {S₂ : Set H}
    {φ : addCayley S₁ ≃g mulCayley S₂} :
    IsAddMulChromaticIso S₁ S₂ φ ↔
      ∃ π : S₁ ≃ S₂,
        (∀ s : S₁, ∀ hs : -s.1 ∈ S₁, (π ⟨-s.1, hs⟩).1 = ((π s).1)⁻¹) ∧
        ∀ (g : G₁) (s : S₁), φ (g + s.1) = φ g * (π s).1 ∨ φ (g + s.1) = φ g * ((π s).1)⁻¹ :=
  Iff.rfl

/-- A Cayley graph $\mathrm{Cay}(G; S)$ is *CCA* if every colour-preserving automorphism is an
affine bijection. -/
def IsCCA (S : Set G) : Prop :=
  ∀ φ : addCayley S ≃g addCayley S, IsColourPreservingAut S φ → IsAffineBijection φ

/-- Definitional unfolding of `IsCCA`. -/
lemma isCCA_def (S : Set G) :
    IsCCA S =
      (∀ φ : addCayley S ≃g addCayley S,
        IsColourPreservingAut S φ → IsAffineBijection φ) := rfl

/-- Logical characterization of `IsCCA`. -/
@[simp, grind =]
lemma isCCA_iff {S : Set G} :
    IsCCA S ↔
      ∀ φ : addCayley S ≃g addCayley S,
        IsColourPreservingAut S φ → IsAffineBijection φ := Iff.rfl

/-- A Cayley graph $\mathrm{Cay}(G; S)$ is *strongly CCA* if every colour-permuting (chromatic)
automorphism is an affine bijection. -/
def IsStronglyCCA (S : Set G) : Prop :=
  ∀ φ : addCayley S ≃g addCayley S, IsChromaticIso S S φ → IsAffineBijection φ

/-- Definitional unfolding of `IsStronglyCCA`. -/
lemma isStronglyCCA_def (S : Set G) :
    IsStronglyCCA S =
      (∀ φ : addCayley S ≃g addCayley S,
        IsChromaticIso S S φ → IsAffineBijection φ) := rfl

/-- Logical characterization of `IsStronglyCCA`. -/
@[simp, grind =]
lemma isStronglyCCA_iff {S : Set G} :
    IsStronglyCCA S ↔
      ∀ φ : addCayley S ≃g addCayley S,
        IsChromaticIso S S φ → IsAffineBijection φ := Iff.rfl

/-- Every colour-preserving automorphism is a chromatic isomorphism (via `Equiv.refl S`). -/
theorem IsColourPreservingAut.isChromaticIso {S : Set G} {φ : addCayley S ≃g addCayley S}
    (hφ : IsColourPreservingAut S φ) : IsChromaticIso S S φ :=
  ⟨Equiv.refl S, fun _ _ ↦ rfl, fun g s ↦ hφ g s.1 s.2⟩

/-- Every strongly CCA Cayley graph is CCA. -/
theorem IsStronglyCCA.isCCA {S : Set G} (hS : IsStronglyCCA S) : IsCCA S :=
  fun φ hφ ↦ hS φ hφ.isChromaticIso

/-- The identity automorphism is colour-preserving. -/
theorem isColourPreservingAut_refl (S : Set G) :
    IsColourPreservingAut S (Iso.refl : addCayley S ≃g addCayley S) :=
  fun _ _ _ ↦ Or.inl rfl

/-- Left translation $x \mapsto b + x$ as a graph automorphism of `SimpleGraph.addCayley S`. -/
def addLeftCayleyIso (S : Set G) (b : G) : addCayley S ≃g addCayley S where
  toEquiv := Equiv.addLeft b
  map_rel_iff' := by simp [addCayley_adj_add_iff_right]

/-- Evaluation of `SimpleGraph.addLeftCayleyIso`. -/
@[simp, grind =]
lemma addLeftCayleyIso_apply (S : Set G) (b x : G) :
    addLeftCayleyIso S b x = b + x := rfl

/-- Inverse evaluation of `SimpleGraph.addLeftCayleyIso`. -/
@[simp, grind =]
lemma addLeftCayleyIso_symm_apply (S : Set G) (b x : G) :
    (addLeftCayleyIso S b).symm x = -b + x := rfl

/-- In an abelian group, left translation $x \mapsto b + x$ is a colour-preserving automorphism of
`SimpleGraph.addCayley S`. -/
theorem isColourPreservingAut_addLeft {A : Type*} [AddCommGroup A] (S : Set A) (b : A) :
    IsColourPreservingAut S (addLeftCayleyIso S b) :=
  fun g s _ ↦ Or.inl (by simp [add_assoc])

/-- Composition of colour-preserving automorphisms is colour-preserving. -/
theorem IsColourPreservingAut.comp {S : Set G} {φ ψ : addCayley S ≃g addCayley S}
    (hφ : IsColourPreservingAut S φ) (hψ : IsColourPreservingAut S ψ) :
    IsColourPreservingAut S (ψ.trans φ) := by
  intro g s hs
  rcases hψ g s hs with h1 | h1
  · simpa [RelIso.trans_apply, h1] using hφ (ψ g) s hs
  · have hstep : φ ((ψ g - s) + s) = φ (ψ g - s) + s ∨
        φ ((ψ g - s) + s) = φ (ψ g - s) - s := hφ (ψ g - s) s hs
    rw [sub_add_cancel] at hstep
    change φ (ψ (g + s)) = φ (ψ g) + s ∨ φ (ψ (g + s)) = φ (ψ g) - s
    rw [h1]
    rcases hstep with h2 | h2
    · exact Or.inr (eq_sub_of_add_eq h2.symm)
    · exact Or.inl (eq_add_of_sub_eq h2.symm)

/-- The inverse of a colour-preserving automorphism of a symmetric Cayley graph is
colour-preserving. -/
theorem IsColourPreservingAut.symm {S : Set G} (hS : -S = S)
    {φ : addCayley S ≃g addCayley S} (hφ : IsColourPreservingAut S φ) :
    IsColourPreservingAut S φ.symm := by
  intro y s hs
  set x := φ.symm y
  have hy : φ x = y := φ.apply_symm_apply y
  have hs' : -s ∈ S := (neg_eq_self_iff_forall_neg_mem.mp hS) s hs
  have h1 := hφ x s hs
  have h2 := hφ x (-s) hs'
  rw [hy] at h1 h2
  have h2' : φ (x - s) = y - s ∨ φ (x - s) = y + s := by
    simpa [sub_eq_add_neg, neg_neg] using h2
  by_cases hss : s = -s
  · have hys : y - s = y + s := by rw [sub_eq_add_neg, ← hss]
    rw [hys] at h1
    rcases h1 with h1a | h1a
    · exact Or.inl (φ.injective (by rw [φ.apply_symm_apply, h1a]))
    · exact Or.inl (φ.injective (by rw [φ.apply_symm_apply, h1a]))
  · have hxs : x + s ≠ x - s := fun heq ↦ hss <| by
      rw [sub_eq_add_neg] at heq
      exact add_left_cancel heq
    rcases h1 with h1a | h1a <;> rcases h2' with h2a | h2a
    · exact Or.inl (φ.injective (by rw [φ.apply_symm_apply, h1a]))
    · exact Or.inl (φ.injective (by rw [φ.apply_symm_apply, h1a]))
    · exact absurd (φ.injective (h1a.trans h2a.symm)) hxs
    · exact Or.inr (φ.injective (by rw [φ.apply_symm_apply, h2a]))

/-- A group isomorphism $\tau \colon G_1 \simeq_+ G_2$ induces a chromatic graph isomorphism from
$\mathrm{Cay}(G_1; S_1)$ onto $\mathrm{Cay}(G_2; \tau(S_1))$. -/
def addEquivCayleyIso (S₁ : Set G₁) (τ : G₁ ≃+ G₂) :
    addCayley S₁ ≃g addCayley (τ '' S₁) where
  toEquiv := τ.toEquiv
  map_rel_iff' {u v} := by
    simp only [addCayley_adj, AddEquiv.toEquiv_eq_coe, EquivLike.coe_coe, ne_eq,
      EmbeddingLike.apply_eq_iff_eq, Set.mem_image]
    refine and_congr_right' ?_
    constructor
    · rintro (⟨s, hs, heq⟩ | ⟨s, hs, heq⟩)
      · exact Or.inl (by
          have hinj : τ (-u + v) = τ s := by rw [map_add, map_neg, heq]
          exact τ.injective hinj ▸ hs)
      · exact Or.inr (by
          have hinj : τ (-v + u) = τ s := by rw [map_add, map_neg, heq]
          exact τ.injective hinj ▸ hs)
    · rintro (h | h)
      · exact Or.inl ⟨-u + v, h, by rw [map_add, map_neg]⟩
      · exact Or.inr ⟨-v + u, h, by rw [map_add, map_neg]⟩

/-- Evaluation of `SimpleGraph.addEquivCayleyIso`. -/
@[simp, grind =]
lemma addEquivCayleyIso_apply (S₁ : Set G₁) (τ : G₁ ≃+ G₂) (x : G₁) :
    addEquivCayleyIso S₁ τ x = τ x := rfl

/-- Inverse evaluation of `SimpleGraph.addEquivCayleyIso`. -/
@[simp, grind =]
lemma addEquivCayleyIso_symm_apply (S₁ : Set G₁) (τ : G₁ ≃+ G₂) (y : G₂) :
    (addEquivCayleyIso S₁ τ).symm y = τ.symm y := rfl

/-- The canonical isomorphism `SimpleGraph.addEquivCayleyIso S₁ τ` is chromatic. -/
theorem isChromaticIso_addEquivCayleyIso (S₁ : Set G₁) (τ : G₁ ≃+ G₂) :
    IsChromaticIso S₁ (τ '' S₁) (addEquivCayleyIso S₁ τ) := by
  refine ⟨Equiv.Set.image (⇑τ) S₁ τ.injective, ?_, fun g s ↦ Or.inl ?_⟩
  · intro s hs
    simp [Equiv.Set.image_apply]
  · simp [Equiv.Set.image_apply]

/-- Composition of chromatic isomorphisms is chromatic. -/
theorem IsChromaticIso.comp {S₁ : Set G₁} {S₂ : Set G₂} {S₃ : Set G₃}
    {ψ : addCayley S₂ ≃g addCayley S₃} {φ : addCayley S₁ ≃g addCayley S₂}
    (hψ : IsChromaticIso S₂ S₃ ψ) (hφ : IsChromaticIso S₁ S₂ φ) :
    IsChromaticIso S₁ S₃ (φ.trans ψ) := by
  rcases hφ with ⟨π₁, hπ₁_neg, hπ₁⟩
  rcases hψ with ⟨π₂, hπ₂_neg, hπ₂⟩
  refine ⟨π₁.trans π₂, ?_, fun g s ↦ ?_⟩
  · intro s hs
    have h1 : (π₁ ⟨-s.1, hs⟩).1 = -(π₁ s).1 := hπ₁_neg s hs
    have hmem : -(π₁ s).1 ∈ S₂ := h1 ▸ (π₁ ⟨-s.1, hs⟩).2
    have h2 : (π₂ ⟨-(π₁ s).1, hmem⟩).1 = -(π₂ (π₁ s)).1 := hπ₂_neg (π₁ s) hmem
    have hsub : (⟨-(π₁ s).1, hmem⟩ : S₂) = π₁ ⟨-s.1, hs⟩ := Subtype.ext h1.symm
    rw [Equiv.trans_apply, Equiv.trans_apply, ← hsub, h2]
  · rcases hπ₁ g s with ha | ha
    · simpa [RelIso.trans_apply, ha] using hπ₂ (φ g) (π₁ s)
    · have hstep := hπ₂ (φ g - (π₁ s).1) (π₁ s)
      rw [sub_add_cancel] at hstep
      change ψ (φ (g + s.1)) = ψ (φ g) + (π₂ (π₁ s)).1 ∨
        ψ (φ (g + s.1)) = ψ (φ g) - (π₂ (π₁ s)).1
      rw [ha]
      rcases hstep with hb | hb
      · exact Or.inr (eq_sub_of_add_eq hb.symm)
      · exact Or.inl (eq_add_of_sub_eq hb.symm)

/-- The inverse of a chromatic isomorphism with symmetric domain is chromatic. -/
theorem IsChromaticIso.symm {S₁ : Set G₁} {S₂ : Set G₂} (hS₁ : -S₁ = S₁)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) :
    IsChromaticIso S₂ S₁ φ.symm := by
  rcases hφ with ⟨π, hπ_neg, hπ⟩
  refine ⟨π.symm, ?_, fun y t ↦ ?_⟩
  · intro t ht
    have hneg_mem : -(π.symm t).1 ∈ S₁ := (neg_eq_self_iff_forall_neg_mem.mp hS₁) _ (π.symm t).2
    have hπneg : (π ⟨-(π.symm t).1, hneg_mem⟩).1 = -(π (π.symm t)).1 :=
      hπ_neg (π.symm t) hneg_mem
    rw [π.apply_symm_apply] at hπneg
    have hsub : (⟨-t.1, ht⟩ : S₂) = π ⟨-(π.symm t).1, hneg_mem⟩ := Subtype.ext hπneg.symm
    rw [hsub, π.symm_apply_apply]
  · set s : S₁ := π.symm t
    have hπs : π s = t := π.apply_symm_apply t
    set x := φ.symm y
    have hy : φ x = y := φ.apply_symm_apply y
    have hs_neg : -s.1 ∈ S₁ := (neg_eq_self_iff_forall_neg_mem.mp hS₁) s.1 s.2
    have h1 := hπ x s
    rw [hy, hπs] at h1
    have h2 := hπ x ⟨-s.1, hs_neg⟩
    rw [hy, hπ_neg s hs_neg, hπs] at h2
    have h2' : φ (x - s.1) = y - t.1 ∨ φ (x - s.1) = y + t.1 := by
      simpa [sub_eq_add_neg, neg_neg] using h2
    by_cases htt : t.1 = -t.1
    · have hyt : y - t.1 = y + t.1 := by rw [sub_eq_add_neg, ← htt]
      rw [hyt] at h1
      rcases h1 with h1a | h1a
      · exact Or.inl (φ.injective (by rw [φ.apply_symm_apply, h1a]))
      · exact Or.inl (φ.injective (by rw [φ.apply_symm_apply, h1a]))
    · have hxs : x + s.1 ≠ x - s.1 := fun heq ↦ htt <| by
        have hs0 : s.1 = -s.1 := by
          rw [sub_eq_add_neg] at heq
          exact add_left_cancel heq
        have hs2 : -(⟨-s.1, hs_neg⟩ : S₁).1 = s.1 := neg_neg s.1
        have hsub : (⟨-s.1, hs_neg⟩ : S₁) = s := Subtype.ext hs0.symm
        have hpi := hπ_neg s hs_neg
        rw [hsub, hπs] at hpi
        exact hpi
      rcases h1 with h1a | h1a <;> rcases h2' with h2a | h2a
      · exact Or.inl (φ.injective (by rw [φ.apply_symm_apply, h1a]))
      · exact Or.inl (φ.injective (by rw [φ.apply_symm_apply, h1a]))
      · exact absurd (φ.injective (h1a.trans h2a.symm)) hxs
      · exact Or.inr (φ.injective (by rw [φ.apply_symm_apply, h2a]))

/-- Any weak chromatic isomorphism $\varphi$ automatically matches membership of $0$ in $S_1$ and
$S_2$. -/
theorem IsWeakChromaticIso.zero_mem_iff {S₁ : Set G₁} {S₂ : Set G₂}
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsWeakChromaticIso S₁ S₂ φ) :
    (0 : G₁) ∈ S₁ ↔ (0 : G₂) ∈ S₂ := by
  rcases hφ with ⟨π, hπ⟩
  constructor
  · intro h0
    have hstep := hπ 0 ⟨0, h0⟩
    rw [add_zero] at hstep
    rcases hstep with h | h
    · have hzero : (π ⟨0, h0⟩).1 = 0 := by simpa using h.symm
      exact hzero ▸ (π ⟨0, h0⟩).2
    · have hzero : (π ⟨0, h0⟩).1 = 0 := by simpa [sub_eq_add_neg] using h.symm
      exact hzero ▸ (π ⟨0, h0⟩).2
  · intro h0
    set s := π.symm ⟨0, h0⟩
    have hstep := hπ 0 s
    rw [π.apply_symm_apply] at hstep
    rcases hstep with h | h
    · have hzero : φ (0 + s.1) = φ 0 := by simpa using h
      have hs0 : s.1 = 0 := by simpa using φ.injective hzero
      exact hs0 ▸ s.2
    · have hzero : φ (0 + s.1) = φ 0 := by simpa using h
      have hs0 : s.1 = 0 := by simpa using φ.injective hzero
      exact hs0 ▸ s.2

/-- Any chromatic isomorphism automatically matches membership of $0$ in $S_1$ and $S_2$. -/
theorem IsChromaticIso.zero_mem_iff {S₁ : Set G₁} {S₂ : Set G₂}
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) :
    (0 : G₁) ∈ S₁ ↔ (0 : G₂) ∈ S₂ :=
  hφ.isWeakChromaticIso.zero_mem_iff

/-- For single-graph automorphisms with $S$ finite, `IsWeakChromaticIso` coincides with
`IsChromaticIso`: any bijection $\pi \colon S \simeq S$ witnessing
$\varphi(g + s) \in \{\varphi(g) \pm \pi(s)\}$ is automatically negation-equivariant. -/
theorem isChromaticIso_self_iff_isWeakChromaticIso_of_finite {A : Type*} [AddCommGroup A]
    {S : Set A} (hfin : S.Finite) (φ : addCayley S ≃g addCayley S) :
    IsChromaticIso S S φ ↔ IsWeakChromaticIso S S φ := by
  classical
  refine ⟨IsChromaticIso.isWeakChromaticIso, fun ⟨π, hπ⟩ ↦ ⟨π, ?_, hπ⟩⟩
  have horder2 : ∀ s : S, 2 • (π s).1 = 0 → 2 • s.1 = 0 := by
    intro s hs2
    have hneg : -(π s).1 = (π s).1 :=
      neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using hs2)
    have hstep0 : φ s.1 = φ 0 + (π s).1 := by
      rcases (by simpa using hπ 0 s : φ s.1 = φ 0 + (π s).1 ∨ φ s.1 = φ 0 - (π s).1) with h | h
      · exact h
      · simpa [sub_eq_add_neg, hneg] using h
    have hstep1 : φ (s.1 + s.1) = φ s.1 + (π s).1 := by
      rcases hπ s.1 s with h | h
      · exact h
      · simpa [sub_eq_add_neg, hneg] using h
    have hsum : φ (2 • s.1) = φ 0 := by
      rw [two_nsmul, hstep1, hstep0, add_assoc, ← two_nsmul, hs2, add_zero]
    exact φ.injective hsum
  let _ : Finite S := hfin.to_subtype
  let f : {s : S // 2 • s.1 = 0} → {s : S // 2 • s.1 = 0} :=
    fun t ↦ ⟨π.symm t.1, horder2 (π.symm t.1) (by rw [π.apply_symm_apply]; exact t.2)⟩
  have hfinj : Function.Injective f := fun t₁ t₂ h ↦
    Subtype.ext (π.symm.injective (congrArg Subtype.val h))
  have hfsurj : Function.Surjective f := Finite.surjective_of_injective hfinj
  have h2iff : ∀ s : S, 2 • s.1 = 0 → 2 • (π s).1 = 0 := by
    intro s hs
    obtain ⟨t, ht⟩ := hfsurj ⟨s, hs⟩
    have hst : π.symm t.1 = s := congrArg Subtype.val ht
    rw [← hst, π.apply_symm_apply]
    exact t.2
  intro s hs
  by_cases hs2 : 2 • s.1 = 0
  · have hneg_s : -s.1 = s.1 :=
      neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using hs2)
    have hsub : (⟨-s.1, hs⟩ : S) = s := Subtype.ext hneg_s
    have hneg_pi : -(π s).1 = (π s).1 :=
      neg_eq_iff_add_eq_zero.mpr (by simpa [two_nsmul] using h2iff s hs2)
    rw [hsub, hneg_pi]
  · have hne : (⟨-s.1, hs⟩ : S) ≠ s := fun heq ↦ hs2 <| by
      have hval : -s.1 = s.1 := congrArg Subtype.val heq
      rw [two_nsmul]
      nth_rw 1 [← hval]
      exact neg_add_cancel s.1
    have hpi_ne : (π ⟨-s.1, hs⟩).1 ≠ (π s).1 := fun heq ↦
      hne (π.injective (Subtype.ext heq))
    have hA := hπ (-s.1) s
    rw [neg_add_cancel] at hA
    have hB : φ (-s.1) = φ 0 + (π ⟨-s.1, hs⟩).1 ∨
        φ (-s.1) = φ 0 - (π ⟨-s.1, hs⟩).1 := by
      simpa using hπ 0 ⟨-s.1, hs⟩
    have hAdiff : φ (-s.1) - φ 0 = -(π s).1 ∨ φ (-s.1) - φ 0 = (π s).1 := by
      rcases hA with h | h
      · exact Or.inl (by rw [h, sub_add_eq_sub_sub, sub_self, zero_sub])
      · exact Or.inr (by rw [h, sub_sub_cancel])
    have hBdiff : φ (-s.1) - φ 0 = (π ⟨-s.1, hs⟩).1 ∨
        φ (-s.1) - φ 0 = -(π ⟨-s.1, hs⟩).1 := by
      rcases hB with h | h
      · exact Or.inl (by rw [h, add_sub_cancel_left])
      · exact Or.inr (by rw [h, sub_sub_cancel_left])
    rcases hAdiff with hA1 | hA1 <;> rcases hBdiff with hB1 | hB1
    · exact hB1.symm.trans hA1
    · exact absurd (neg_injective (by rw [← hB1, hA1])) hpi_ne
    · exact absurd (hB1.symm.trans hA1) hpi_ne
    · exact neg_injective (by rw [neg_neg]; exact hB1.symm.trans hA1)

/-- For a symmetric set $S \subseteq G$ and $c \in G$, the set
$T(S, c) = \{t \in S \mid 2t \neq c\} \cup \{c\}$. -/
def abelianCayleyTSet {A : Type*} [AddGroup A] (S : Set A) (c : A) : Set A :=
  {t ∈ S | 2 • t ≠ c} ∪ {c}

/-- Definitional unfolding of `SimpleGraph.abelianCayleyTSet`. -/
lemma abelianCayleyTSet_def {A : Type*} [AddGroup A] (S : Set A) (c : A) :
    abelianCayleyTSet S c = {t ∈ S | 2 • t ≠ c} ∪ {c} := rfl

/-- Membership characterization for `SimpleGraph.abelianCayleyTSet`. -/
@[simp, grind =]
lemma mem_abelianCayleyTSet_iff {A : Type*} [AddGroup A] {S : Set A} {c t : A} :
    t ∈ abelianCayleyTSet S c ↔ (t ∈ S ∧ 2 • t ≠ c) ∨ t = c := Iff.rfl

/-- Every double `2 • t` of an element `t ∈ S` belongs to `abelianCayleyTSet S c` closure. -/
theorem two_nsmul_mem_closure_abelianCayleyTSet {A : Type*} [AddGroup A]
    {S : Set A} {c t : A} (ht : t ∈ S) :
    2 • t ∈ AddSubgroup.closure (abelianCayleyTSet S c) := by
  by_cases h2 : 2 • t = c
  · rw [h2]
    exact AddSubgroup.subset_closure (Or.inr rfl)
  · rw [two_nsmul]
    exact (AddSubgroup.closure _).add_mem
      (AddSubgroup.subset_closure (Or.inl ⟨ht, h2⟩))
      (AddSubgroup.subset_closure (Or.inl ⟨ht, h2⟩))

/-- In an abelian group, `2 • g ∈ ⟨T(S, c)⟩` for every `g : G` when `S` generates `G`. -/
theorem two_nsmul_mem_closure_abelianCayleyTSet_of_closure_eq_top {A : Type*} [AddCommGroup A]
    {S : Set A} (hgen : AddSubgroup.closure S = ⊤) (c g : A) :
    2 • g ∈ AddSubgroup.closure (abelianCayleyTSet S c) := by
  have hg : g ∈ AddSubgroup.closure S := hgen ▸ AddSubgroup.mem_top g
  induction hg using AddSubgroup.closure_induction with
  | mem x hx => exact two_nsmul_mem_closure_abelianCayleyTSet hx
  | zero => simp
  | add x y _ _ hx hy =>
    rw [nsmul_add]
    exact (AddSubgroup.closure _).add_mem hx hy
  | neg x _ hx =>
    rw [two_nsmul, ← neg_add, ← two_nsmul]
    exact (AddSubgroup.closure _).neg_mem hx

end ColourDefinitions

section StepMap

variable {G₁ G₂ : Type*} [AddGroup G₁] [AddGroup G₂]

/-- The local edge-shift function $\pi^\varphi_g(s) = -\varphi(g) + \varphi(g + s)$ (which in an
abelian group equals $\varphi(g + s) - \varphi(g)$). -/
def cayleyStepFun (φ : G₁ → G₂) (g s : G₁) : G₂ :=
  -φ g + φ (g + s)

/-- Definitional unfolding of `SimpleGraph.cayleyStepFun`. -/
lemma cayleyStepFun_def (φ : G₁ → G₂) (g s : G₁) :
    cayleyStepFun φ g s = -φ g + φ (g + s) := rfl

/-- In an abelian group, `cayleyStepFun φ g s = φ (g + s) - φ g`. -/
@[simp, grind =]
lemma cayleyStepFun_eq_sub {A₁ A₂ : Type*} [AddGroup A₁] [AddCommGroup A₂]
    (φ : A₁ → A₂) (g s : A₁) :
    cayleyStepFun φ g s = φ (g + s) - φ g :=
  neg_add_eq_sub (φ g) (φ (g + s))

/-- Addition identity `φ g + cayleyStepFun φ g s = φ (g + s)`. -/
@[simp, grind =]
lemma add_cayleyStepFun (φ : G₁ → G₂) (g s : G₁) :
    φ g + cayleyStepFun φ g s = φ (g + s) := by
  simp [cayleyStepFun]

/-- For a graph isomorphism $\varphi \colon \mathrm{Cay}(G_1; S_1) \simeq_g \mathrm{Cay}(G_2; S_2)$
between symmetric Cayley graphs matching identity membership ($0 \in S_1 \iff 0 \in S_2$),
`cayleyStepFun φ g` maps $S_1$ into $S_2$. -/
theorem cayleyStepFun_mem {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) (h0 : (0 : G₁) ∈ S₁ ↔ (0 : G₂) ∈ S₂)
    (φ : addCayley S₁ ≃g addCayley S₂) (g : G₁) {s : G₁} (hs : s ∈ S₁) :
    cayleyStepFun φ g s ∈ S₂ := by
  by_cases hs0 : s = 0
  · subst hs0
    simpa [cayleyStepFun] using h0.mp hs
  · have hadj₁ : (addCayley S₁).Adj g (g + s) :=
      (addCayley_adj_of_neg_eq hS₁).mpr ⟨fun h ↦ hs0 (by simpa using h.symm), by simpa using hs⟩
    have hadj₂ := (φ.map_rel_iff).mpr hadj₁
    exact ((addCayley_adj_of_neg_eq hS₂).mp hadj₂).2

/-- For a graph isomorphism $\varphi \colon \mathrm{Cay}(G_1; S_1) \simeq_g \mathrm{Cay}(G_2; S_2)$
between symmetric Cayley graphs with $0 \in S_1 \iff 0 \in S_2$, the local neighbour bijection
$\pi^\varphi_g \colon S_1 \simeq S_2$ satisfying $\varphi(g + s) = \varphi(g) + \pi^\varphi_g(s)$.
-/
noncomputable def cayleyStepEquiv {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) (h0 : (0 : G₁) ∈ S₁ ↔ (0 : G₂) ∈ S₂)
    (φ : addCayley S₁ ≃g addCayley S₂) (g : G₁) : S₁ ≃ S₂ where
  toFun s := ⟨cayleyStepFun φ g s.1, cayleyStepFun_mem hS₁ hS₂ h0 φ g s.2⟩
  invFun t :=
    ⟨cayleyStepFun φ.symm (φ g) t.1, cayleyStepFun_mem hS₂ hS₁ h0.symm φ.symm (φ g) t.2⟩
  left_inv s := Subtype.ext <| by
    change cayleyStepFun φ.symm (φ g) (cayleyStepFun φ g s.1) = s.1
    rw [cayleyStepFun_def, add_cayleyStepFun, φ.symm_apply_apply, φ.symm_apply_apply,
      neg_add_cancel_left]
  right_inv t := Subtype.ext <| by
    change cayleyStepFun φ g (cayleyStepFun φ.symm (φ g) t.1) = t.1
    rw [cayleyStepFun_def, cayleyStepFun_def, φ.symm_apply_apply, add_neg_cancel_left,
      φ.apply_symm_apply, neg_add_cancel_left]

/-- Coercion of `SimpleGraph.cayleyStepEquiv` equals `SimpleGraph.cayleyStepFun`. -/
@[simp, grind =]
lemma coe_cayleyStepEquiv {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) (h0 : (0 : G₁) ∈ S₁ ↔ (0 : G₂) ∈ S₂)
    (φ : addCayley S₁ ≃g addCayley S₂) (g : G₁) (s : S₁) :
    (cayleyStepEquiv hS₁ hS₂ h0 φ g s : G₂) = cayleyStepFun φ g s.1 := rfl

/-- Characterization of `cayleyStepEquiv`: $\varphi(g + s) = \varphi(g) + \pi^\varphi_g(s)$. -/
theorem add_cayleyStepEquiv {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂) (h0 : (0 : G₁) ∈ S₁ ↔ (0 : G₂) ∈ S₂)
    (φ : addCayley S₁ ≃g addCayley S₂) (g : G₁) (s : S₁) :
    φ (g + s.1) = φ g + (cayleyStepEquiv hS₁ hS₂ h0 φ g s).1 :=
  (add_cayleyStepFun φ g s.1).symm

/-- Specialized `SimpleGraph.cayleyStepEquiv` for a chromatic isomorphism (requiring no explicit
identity-membership hypothesis `h0`). -/
noncomputable def IsChromaticIso.stepEquiv {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) (g : G₁) : S₁ ≃ S₂ :=
  cayleyStepEquiv hS₁ hS₂ hφ.zero_mem_iff φ g

/-- Coercion of `SimpleGraph.IsChromaticIso.stepEquiv` equals `SimpleGraph.cayleyStepFun`. -/
@[simp, grind =]
lemma IsChromaticIso.coe_stepEquiv {S₁ : Set G₁} {S₂ : Set G₂}
    (hS₁ : -S₁ = S₁) (hS₂ : -S₂ = S₂)
    {φ : addCayley S₁ ≃g addCayley S₂} (hφ : IsChromaticIso S₁ S₂ φ) (g : G₁) (s : S₁) :
    (hφ.stepEquiv hS₁ hS₂ g s : G₂) = cayleyStepFun φ g s.1 := rfl

end StepMap

end Papers.arxiv_2609_09563
