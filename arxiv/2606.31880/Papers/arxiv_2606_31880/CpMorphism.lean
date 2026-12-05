module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
John Harding and Ilya Shapirovsky, "On Modal Logics of Connectedness in Metric Spaces",
arXiv:2606.31880, https://arxiv.org/abs/2606.31880, EPTCS 447 (2026), pp. 484-499,
doi:10.4204/EPTCS.447.27. Original paper copyright (c) 2026 John Harding and Ilya Shapirovsky,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Defs

import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Topology.MetricSpace.Basic

/-!
# Morphisms from Topological Spaces to Preorders (`cp`-Morphisms)

Formalization of `cp`-morphisms (interior maps onto finite preorders endowed with the upset
topology), dense-in-itself spaces, and the existence of `cp`-morphisms from dense-in-itself
separable metric spaces onto finite quasitrees from John Harding and Ilya Shapirovsky,
*On Modal Logics of Connectedness in Metric Spaces* (`arXiv:2606.31880`).

## Main declarations

- **Definition and basic properties of `cp`-morphisms**:
  - `MetricModalLogic.IsCpMorphism`, `MetricModalLogic.isCpMorphism_def`,
    `MetricModalLogic.isCpMorphism_iff`, `MetricModalLogic.IsCpMorphism.surjective`,
    `MetricModalLogic.IsCpMorphism.closure_preimage_singleton`,
    `MetricModalLogic.IsCpMorphism.isClosed_preimage_iic`,
    `MetricModalLogic.IsCpMorphism.closure_preimage`,
    `MetricModalLogic.IsCpMorphism.isOpen_preimage_ici`,
    `MetricModalLogic.IsCpMorphism.isOpen_preimage_of_isUpperSet`,
    `MetricModalLogic.IsCpMorphism.isClosed_preimage_of_isLowerSet`,
    `MetricModalLogic.IsCpMorphism.comp_pMorphism`,
    `MetricModalLogic.IsCpMorphism.of_topology_eq`,
    `MetricModalLogic.IsCpMorphism.infinite_preimage_of_not_minimal`.
- **Dense-in-itself spaces**:
  - `MetricModalLogic.IsDenseInItself`, `MetricModalLogic.isDenseInItself_def`,
    `MetricModalLogic.isDenseInItself_iff`,
    `MetricModalLogic.IsDenseInItself.infinite_of_isOpen_nonempty`,
    `MetricModalLogic.IsDenseInItself.of_isOpen`,
    `MetricModalLogic.isDenseInItself_iff_nontrivial`.
- **Existence of `cp`-morphisms onto finite quasitrees**:
  - `MetricModalLogic.exists_dense_fibers_of_denseInItself_separable_metric`,
    `MetricModalLogic.exists_isCpMorphism_of_denseInItself_separable_metric`,
    `MetricModalLogic.exists_isCpMorphism_of_connected_denseInItself_separable_metric`.

## Source correspondence

- `sections/4-5-MetrComp.tex` (Section 5.3, lines 250–262;
  Section 5.6, lines 574–576 and 612–617): `MetricModalLogic.IsCpMorphism` and its topological,
  order-theoretic, compositional, and fiber-cardinality properties.
- `sections/2-AxAndMod.tex` (lines 144–150):
  `MetricModalLogic.IsDenseInItself`, `MetricModalLogic.isDenseInItself_iff_nontrivial`.
- `sections/4-5-MetrComp.tex` (`\label{lem:ShehtmanLem16}`,
  lines 265–271): `MetricModalLogic.exists_isCpMorphism_of_denseInItself_separable_metric` and
  `MetricModalLogic.exists_isCpMorphism_of_connected_denseInItself_separable_metric`.

## Formalization Notes

None.
-/

@[expose] public section

namespace MetricModalLogic

section CpMorphism

/-- A map $f : X \to W$ from a topological space to a preorder is a *cp-morphism* if it is
surjective and for every $a \in W$, the closure of $f^{-1}(\{a\})$ equals $f^{-1}(\downarrow a)$. -/
def IsCpMorphism {X W : Type*} [TopologicalSpace X] [Preorder W] (f : X → W) : Prop :=
  Function.Surjective f ∧ ∀ a : W, closure (f ⁻¹' {a}) = f ⁻¹' Set.Iic a

/-- Definitional expansion of `MetricModalLogic.IsCpMorphism`. -/
theorem isCpMorphism_def {X W : Type*} [TopologicalSpace X] [Preorder W] (f : X → W) :
    IsCpMorphism f =
      (Function.Surjective f ∧ ∀ a : W, closure (f ⁻¹' {a}) = f ⁻¹' Set.Iic a) :=
  rfl

/-- Unfolding characterization of `MetricModalLogic.IsCpMorphism`. -/
@[simp, grind =]
theorem isCpMorphism_iff {X W : Type*} [TopologicalSpace X] [Preorder W] {f : X → W} :
    IsCpMorphism f ↔
      Function.Surjective f ∧ ∀ a : W, closure (f ⁻¹' {a}) = f ⁻¹' Set.Iic a :=
  Iff.rfl

/-- Every cp-morphism is surjective. -/
theorem IsCpMorphism.surjective {X W : Type*} [TopologicalSpace X] [Preorder W] {f : X → W}
    (hf : IsCpMorphism f) : Function.Surjective f :=
  hf.1

/-- For a cp-morphism $f$, the closure of the fiber $f^{-1}(\{a\})$ equals $f^{-1}(\downarrow a)$.
-/
theorem IsCpMorphism.closure_preimage_singleton {X W : Type*} [TopologicalSpace X] [Preorder W]
    {f : X → W} (hf : IsCpMorphism f) (a : W) :
    closure (f ⁻¹' {a}) = f ⁻¹' Set.Iic a :=
  hf.2 a

/-- For a cp-morphism $f$, the preimage of every principal downset $\downarrow a$ is closed. -/
theorem IsCpMorphism.isClosed_preimage_iic {X W : Type*} [TopologicalSpace X] [Preorder W]
    {f : X → W} (hf : IsCpMorphism f) (a : W) :
    IsClosed (f ⁻¹' Set.Iic a) := by
  rw [← hf.closure_preimage_singleton a]
  exact isClosed_closure

/-- For a cp-morphism $f$ onto a finite preorder $W$ and any $U \subseteq W$, the closure of
$f^{-1}(U)$ equals $f^{-1}(\downarrow U)$. -/
theorem IsCpMorphism.closure_preimage {X W : Type*} [TopologicalSpace X] [Preorder W] [Finite W]
    {f : X → W} (hf : IsCpMorphism f) (U : Set W) :
    closure (f ⁻¹' U) = f ⁻¹' (⋃ a ∈ U, Set.Iic a) := by
  have hpre : f ⁻¹' U = ⋃ a ∈ U, f ⁻¹' {a} := by
    ext x
    simp
  rw [hpre, (Set.toFinite U).closure_biUnion]
  ext x
  simp [hf.closure_preimage_singleton]

/-- For a cp-morphism $f$ onto a finite preorder $W$, the preimage of every principal upset
$\uparrow a$ is open. -/
theorem IsCpMorphism.isOpen_preimage_ici {X W : Type*} [TopologicalSpace X] [Preorder W] [Finite W]
    {f : X → W} (hf : IsCpMorphism f) : ∀ a : W, IsOpen (f ⁻¹' Set.Ici a) := by
  intro a
  rw [← isClosed_compl_iff]
  have hcompl : (f ⁻¹' Set.Ici a)ᶜ = f ⁻¹' (Set.Ici a)ᶜ := rfl
  have hdown : (Set.Ici a)ᶜ = ⋃ b ∈ (Set.Ici a)ᶜ, Set.Iic b := by
    ext b
    simp only [Set.mem_compl_iff, Set.mem_Ici, Set.mem_iUnion, Set.mem_Iic, exists_prop]
    exact ⟨fun hb ↦ ⟨b, hb, le_rfl⟩, fun ⟨c, hc, hbc⟩ hac ↦ hc (hac.trans hbc)⟩
  rw [hcompl, ← closure_eq_iff_isClosed, hf.closure_preimage, ← hdown]

/-- For a cp-morphism $f$ onto a finite preorder $W$, the preimage of any upper set is open. -/
theorem IsCpMorphism.isOpen_preimage_of_isUpperSet {X W : Type*} [TopologicalSpace X] [Preorder W]
    [Finite W] {f : X → W} (hf : IsCpMorphism f) {U : Set W} (hU : IsUpperSet U) :
    IsOpen (f ⁻¹' U) := by
  have hUeq : U = ⋃ a ∈ U, Set.Ici a := by
    ext b
    simp only [Set.mem_iUnion, Set.mem_Ici, exists_prop]
    exact ⟨fun hb ↦ ⟨b, hb, le_rfl⟩, fun ⟨a, ha, hab⟩ ↦ hU hab ha⟩
  rw [hUeq, Set.preimage_iUnion₂]
  exact isOpen_biUnion fun a _ ↦ hf.isOpen_preimage_ici a

/-- For a cp-morphism $f$ onto a finite preorder $W$, the preimage of any lower set is closed. -/
theorem IsCpMorphism.isClosed_preimage_of_isLowerSet {X W : Type*} [TopologicalSpace X] [Preorder W]
    [Finite W] {f : X → W} (hf : IsCpMorphism f) {L : Set W} (hL : IsLowerSet L) :
    IsClosed (f ⁻¹' L) := by
  rw [← isOpen_compl_iff]
  have hcompl : (f ⁻¹' L)ᶜ = f ⁻¹' Lᶜ := rfl
  rw [hcompl]
  exact hf.isOpen_preimage_of_isUpperSet hL.compl

/-- Composing a cp-morphism $f : X \to W_1$ (with $W_1$ finite) with a surjective preorder
$p$-morphism $g : W_1 \to W_2$ yields a cp-morphism $g \circ f : X \to W_2$. -/
theorem IsCpMorphism.comp_pMorphism {X W₁ W₂ : Type*} [TopologicalSpace X] [Preorder W₁] [Finite W₁]
    [Preorder W₂] {f : X → W₁} (hf : IsCpMorphism f) {g : W₁ → W₂}
    (hg_surj : Function.Surjective g) (hg_mono : Monotone g)
    (hg_back : ∀ (a : W₁) (b : W₂), g a ≤ b → ∃ c : W₁, a ≤ c ∧ g c = b) :
    IsCpMorphism (g ∘ f) := by
  refine ⟨hg_surj.comp hf.surjective, fun b ↦ ?_⟩
  have hpre : (g ∘ f) ⁻¹' {b} = f ⁻¹' (g ⁻¹' {b}) := rfl
  have hset : (⋃ a ∈ g ⁻¹' {b}, Set.Iic a) = g ⁻¹' Set.Iic b := by
    ext a
    simp only [Set.mem_iUnion, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iic, exists_prop]
    exact ⟨fun ⟨c, hcb, hac⟩ ↦ hcb ▸ hg_mono hac, fun hga ↦
      let ⟨c, hac, hcb⟩ := hg_back a b hga
      ⟨c, hcb, hac⟩⟩
  rw [hpre, hf.closure_preimage, hset]
  rfl

/-- Equality of topologies on $X$ preserves the cp-morphism property. -/
theorem IsCpMorphism.of_topology_eq {X W : Type*} {t₁ t₂ : TopologicalSpace X} [Preorder W]
    {f : X → W} (ht : t₁ = t₂) (hf : @IsCpMorphism X W t₁ _ f) :
    @IsCpMorphism X W t₂ _ f := by
  subst ht
  exact hf

/-- In a $T_1$ space, if $f : X \to W$ is a cp-morphism and $a \in W$ is not minimal (there exists
$c < a$), then the fiber $f^{-1}(\{a\})$ is infinite. -/
theorem IsCpMorphism.infinite_preimage_of_not_minimal {X W : Type*} [TopologicalSpace X]
    [T1Space X] [Preorder W] {f : X → W} (hf : IsCpMorphism f) {a : W}
    (hmin : ∃ c : W, c < a) :
    (f ⁻¹' {a}).Infinite := by
  obtain ⟨c, hca⟩ := hmin
  obtain ⟨x, rfl⟩ := hf.surjective c
  intro hfin
  have hxcl : x ∈ closure (f ⁻¹' {a}) := by
    rw [hf.closure_preimage_singleton a]
    exact hca.le
  rw [hfin.isClosed.closure_eq] at hxcl
  exact hca.ne hxcl

end CpMorphism

section DenseInItself

/-- A topological space $X$ is *dense-in-itself* if it has no isolated points, i.e., no singleton
subset is open. -/
def IsDenseInItself (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ x : X, ¬ IsOpen ({x} : Set X)

/-- Definitional expansion of `MetricModalLogic.IsDenseInItself`. -/
theorem isDenseInItself_def (X : Type*) [TopologicalSpace X] :
    IsDenseInItself X = ∀ x : X, ¬ IsOpen ({x} : Set X) :=
  rfl

/-- Unfolding characterization of `MetricModalLogic.IsDenseInItself`. -/
@[simp, grind =]
theorem isDenseInItself_iff (X : Type*) [TopologicalSpace X] :
    IsDenseInItself X ↔ ∀ x : X, ¬ IsOpen ({x} : Set X) :=
  Iff.rfl

/-- In a dense-in-itself $T_1$ space, every nonempty open set is infinite. -/
theorem IsDenseInItself.infinite_of_isOpen_nonempty {X : Type*} [TopologicalSpace X] [T1Space X]
    (hdense : IsDenseInItself X) {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) :
    U.Infinite := by
  intro hfin
  obtain ⟨x, hx⟩ := hne
  have hdiff_closed : IsClosed (U \ {x}) := (hfin.subset Set.sdiff_subset).isClosed
  have hsingle : U \ (U \ {x}) = {x} := by
    ext y
    simp only [Set.mem_sdiff, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, hy⟩ ↦ by_contra fun hne' ↦ hy ⟨‹_›, hne'⟩,
      fun hy ↦ ⟨hy ▸ hx, fun h ↦ h.2 hy⟩⟩
  have hopen : IsOpen ({x} : Set X) := by
    rw [← hsingle]
    exact hU.sdiff hdiff_closed
  exact hdense x hopen

/-- Every open subspace of a dense-in-itself topological space is dense-in-itself. -/
theorem IsDenseInItself.of_isOpen {X : Type*} [TopologicalSpace X] (hdense : IsDenseInItself X)
    {U : Set X} (hU : IsOpen U) :
    IsDenseInItself {x : X // x ∈ U} := by
  intro x hxopen
  have himg : IsOpen ((Subtype.val : {x : X // x ∈ U} → X) '' ({x} : Set {x : X // x ∈ U})) :=
    hU.isOpenMap_subtype_val _ hxopen
  rw [Set.image_singleton] at himg
  exact hdense x.1 himg

/-- A connected metric space is dense-in-itself if and only if it has more than one point. -/
theorem isDenseInItself_iff_nontrivial (X : Type*) [MetricSpace X] [ConnectedSpace X] :
    IsDenseInItself X ↔ Nontrivial X := by
  constructor
  · intro hdense
    rw [← not_subsingleton_iff_nontrivial]
    intro hsub
    obtain ⟨x⟩ := (inferInstance : Nonempty X)
    have hsingle : ({x} : Set X) = Set.univ := by
      ext y
      simp [Subsingleton.elim y x]
    have hopen : IsOpen ({x} : Set X) := by
      rw [hsingle]
      exact isOpen_univ
    exact hdense x hopen
  · intro hnt x hxopen
    have hclopen : IsClopen ({x} : Set X) := ⟨isClosed_singleton, hxopen⟩
    rcases isClopen_iff.mp hclopen with hempty | huniv
    · exact Set.singleton_ne_empty x hempty
    · obtain ⟨y, hy⟩ := exists_ne x
      have hy_mem : y ∈ ({x} : Set X) := by
        rw [huniv]
        trivial
      exact hy (Set.mem_singleton_iff.mp hy_mem)

end DenseInItself

section CountableBasisAndDensePartition

private lemma exists_nonempty_open_basis (X : Type*) [MetricSpace X] [Nonempty X]
    [TopologicalSpace.SeparableSpace X] :
    ∃ B : ℕ → Set X, (∀ k, IsOpen (B k)) ∧ (∀ k, (B k).Nonempty) ∧
      TopologicalSpace.IsTopologicalBasis (Set.range B) := by
  have hsc : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
  obtain ⟨t, ht_cnt, ht_empty, ht_basis⟩ := TopologicalSpace.exists_countable_basis X
  have ht_ne : t.Nonempty := by
    by_contra hne
    rw [Set.not_nonempty_iff_eq_empty] at hne
    have huniv := ht_basis.sUnion_eq
    rw [hne, Set.sUnion_empty] at huniv
    exact Set.univ_nonempty.ne_empty huniv.symm
  obtain ⟨B, hBrng⟩ := ht_cnt.exists_eq_range ht_ne
  refine ⟨B, fun k ↦ ?_, fun k ↦ ?_, ?_⟩
  · exact ht_basis.isOpen (hBrng ▸ Set.mem_range_self k)
  · rw [Set.nonempty_iff_ne_empty]
    intro hk
    apply ht_empty
    rw [hBrng, ← hk]
    exact Set.mem_range_self k
  · rwa [← hBrng]

private structure DensePickState (Y : Type*) (B : ℕ → Set Y) (k : ℕ) (t : ℕ) where
  pt : ℕ → Y
  hmem : ∀ s < t, pt s ∈ B (s / k)
  hdiff : ∀ s₁ s₂, s₁ < s₂ → s₂ < t → pt s₁ ≠ pt s₂

private noncomputable def densePickZero {Y : Type*} [Nonempty Y]
    (B : ℕ → Set Y) (k : ℕ) : DensePickState Y B k 0 where
  pt := fun _ ↦ Classical.arbitrary Y
  hmem := fun _ hs ↦ absurd hs (Nat.not_lt_zero _)
  hdiff := fun _ _ _ hs₂ ↦ absurd hs₂ (Nat.not_lt_zero _)

private noncomputable def densePickStep {Y : Type*} [MetricSpace Y]
    (hdense : IsDenseInItself Y) {B : ℕ → Set Y} (hB_open : ∀ n, IsOpen (B n))
    (hB_ne : ∀ n, (B n).Nonempty) (k t : ℕ) (st : DensePickState Y B k t) :
    DensePickState Y B k (t + 1) := by
  classical
  let used : Set Y := st.pt '' {s : ℕ | s < t}
  have hused_fin : used.Finite := (Set.finite_lt_nat t).image st.pt
  have hinf : (B (t / k)).Infinite := hdense.infinite_of_isOpen_nonempty (hB_open _) (hB_ne _)
  have hne : (B (t / k) \ used).Nonempty := (hinf.sdiff hused_fin).nonempty
  let y := hne.some
  have hyB : y ∈ B (t / k) := hne.some_mem.1
  have hy_used : y ∉ used := hne.some_mem.2
  refine
    { pt := Function.update st.pt t y
      hmem := fun s hs ↦ ?_
      hdiff := fun s₁ s₂ h₁₂ hs₂ ↦ ?_ }
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · rw [Function.update_of_ne hlt.ne]
      exact st.hmem s hlt
    · rw [Function.update_self]
      exact hyB
  · rcases Nat.lt_succ_iff_lt_or_eq.mp hs₂ with hlt | rfl
    · have hs₁ : s₁ < t := h₁₂.trans hlt
      rw [Function.update_of_ne hs₁.ne, Function.update_of_ne hlt.ne]
      exact st.hdiff s₁ s₂ h₁₂ hlt
    · rw [Function.update_of_ne h₁₂.ne, Function.update_self]
      intro heq
      apply hy_used
      exact ⟨s₁, h₁₂, heq⟩

private noncomputable def densePickAt {Y : Type*} [MetricSpace Y] [Nonempty Y]
    (hdense : IsDenseInItself Y) {B : ℕ → Set Y} (hB_open : ∀ n, IsOpen (B n))
    (hB_ne : ∀ n, (B n).Nonempty) (k : ℕ) :
    (t : ℕ) → DensePickState Y B k t
  | 0 => densePickZero B k
  | t + 1 => densePickStep hdense hB_open hB_ne k t (densePickAt hdense hB_open hB_ne k t)

private lemma densePickAt_pt_eq_of_lt {Y : Type*} [MetricSpace Y] [Nonempty Y]
    (hdense : IsDenseInItself Y) {B : ℕ → Set Y} (hB_open : ∀ n, IsOpen (B n))
    (hB_ne : ∀ n, (B n).Nonempty) (k : ℕ) {s n : ℕ} (hs : s < n) :
    (densePickAt hdense hB_open hB_ne k n).pt s =
      (densePickAt hdense hB_open hB_ne k (s + 1)).pt s := by
  induction n with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · have hupd : (densePickAt hdense hB_open hB_ne k (m + 1)).pt s =
          (densePickAt hdense hB_open hB_ne k m).pt s := by
        change (densePickStep hdense hB_open hB_ne k m _).pt s = _
        exact Function.update_of_ne hlt.ne _ _
      rw [hupd]
      exact ih hlt
    · rfl

/-- On any nonempty dense-in-itself separable metric space $Y$ and any nonempty finite type $C$,
there exists a map $g : Y \to C$ whose fibers $g^{-1}(\{c\})$ are all dense in $Y$. -/
theorem exists_dense_fibers_of_denseInItself_separable_metric
    (Y : Type*) [MetricSpace Y] [Nonempty Y] [TopologicalSpace.SeparableSpace Y]
    (hdense : IsDenseInItself Y) (C : Type*) [Finite C] [Nonempty C] :
    ∃ g : Y → C, ∀ c : C, Dense (g ⁻¹' {c}) := by
  classical
  obtain ⟨B, hB_open, hB_ne, hB_basis⟩ := exists_nonempty_open_basis Y
  let k := Nat.card C
  have hk_pos : 0 < k := Nat.card_pos
  let eC : C ≃ Fin k := Nat.equivFinOfCardPos hk_pos.ne'
  let p : ℕ → Y := fun t ↦ (densePickAt hdense hB_open hB_ne k (t + 1)).pt t
  have hp_mem : ∀ t : ℕ, p t ∈ B (t / k) := fun t ↦
    (densePickAt hdense hB_open hB_ne k (t + 1)).hmem t (Nat.lt_succ_self t)
  have hp_inj : Function.Injective p := by
    intro s₁ s₂ heq
    rcases lt_trichotomy s₁ s₂ with hlt | rfl | hgt
    · have h1 : p s₁ = (densePickAt hdense hB_open hB_ne k (s₂ + 1)).pt s₁ :=
        (densePickAt_pt_eq_of_lt hdense hB_open hB_ne k (Nat.lt_succ_of_lt hlt)).symm
      have hdiff := (densePickAt hdense hB_open hB_ne k (s₂ + 1)).hdiff s₁ s₂ hlt
        (Nat.lt_succ_self s₂)
      exact absurd (h1.symm.trans heq) hdiff
    · rfl
    · have h2 : p s₂ = (densePickAt hdense hB_open hB_ne k (s₁ + 1)).pt s₂ :=
        (densePickAt_pt_eq_of_lt hdense hB_open hB_ne k (Nat.lt_succ_of_lt hgt)).symm
      have hdiff := (densePickAt hdense hB_open hB_ne k (s₁ + 1)).hdiff s₂ s₁ hgt
        (Nat.lt_succ_self s₁)
      exact absurd (h2.symm.trans heq.symm) hdiff
  let g (y : Y) : C :=
    if h : ∃ t : ℕ, p t = y then eC.symm ⟨h.choose % k, Nat.mod_lt _ hk_pos⟩
    else Classical.arbitrary C
  refine ⟨g, fun c ↦ dense_iff_inter_open.mpr fun U hU_open hU_ne ↦ ?_⟩
  obtain ⟨y, hyU⟩ := hU_ne
  obtain ⟨S, hS_rng, hyS, hSU⟩ := hB_basis.exists_subset_of_mem_open hyU hU_open
  obtain ⟨n, rfl⟩ := hS_rng
  let j := eC c
  let t := n * k + j.1
  have ht_div : t / k = n := by
    dsimp only [t]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hk_pos, Nat.div_eq_of_lt j.2,
      Nat.zero_add]
  have ht_mod : t % k = j.1 := by
    dsimp only [t]
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt j.2]
  have hpt_mem : p t ∈ U := hSU (ht_div ▸ hp_mem t)
  have hpt_val : g (p t) = c := by
    have hex : ∃ s : ℕ, p s = p t := ⟨t, rfl⟩
    have hch : hex.choose = t := hp_inj hex.choose_spec
    simp only [g, dite_eq_left, hex, hch, ht_mod, Fin.eta, Equiv.symm_apply_apply, j]
  exact ⟨p t, hpt_mem, hpt_val⟩

end CountableBasisAndDensePartition

section ShehtmanLemma16

private lemma exists_mem_sdiff_iUnion_closed_union_finite
    {X : Type*} [TopologicalSpace X] [T1Space X] (hdense : IsDenseInItself X)
    {t : ℕ} {S : ℕ → Set X}
    (hS_closed : ∀ s < t, IsClosed (S s))
    (hS_disj : ∀ s₁ < t, ∀ s₂ < t, s₁ ≠ s₂ → Disjoint (S s₁) (S s₂))
    {P : Set X} (hP : P.Finite)
    {U : Set X} (hU_open : IsOpen U) {x : X} (hxU : x ∈ U)
    (hx_not_int : ∀ s < t, x ∉ interior (S s)) :
    (U \ ((⋃ s < t, S s) ∪ P)).Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hne
  by_cases hxS : ∃ s₀ < t, x ∈ S s₀
  · obtain ⟨s₀, hs₀, hx_s₀⟩ := hxS
    let F' : Set X := ⋃ s ∈ (Finset.range t).erase s₀, S s
    have hF'_closed : IsClosed F' :=
      isClosed_biUnion_finset fun s hs ↦
        hS_closed s (Finset.mem_range.mp (Finset.mem_of_mem_erase hs))
    have hxF' : x ∉ F' := by
      simp only [F', Set.mem_iUnion, Finset.mem_erase, Finset.mem_range, not_exists]
      intro s ⟨hne_s, hs_lt⟩ hx_s
      exact (hS_disj s₀ hs₀ s hs_lt hne_s.symm).le_bot ⟨hx_s₀, hx_s⟩
    let U' : Set X := U \ F'
    have hU'_open : IsOpen U' := hU_open.sdiff hF'_closed
    have hxU' : x ∈ U' := ⟨hxU, hxF'⟩
    have hU'_sub : U' \ P ⊆ S s₀ := by
      intro y ⟨⟨hyU, hyF'⟩, hyP⟩
      rcases hne hyU with hy_all | hy_P
      · obtain ⟨s, hs_lt, hy_s⟩ := Set.mem_iUnion₂.mp hy_all
        by_cases hst : s = s₀
        · rwa [hst] at hy_s
        · exfalso
          apply hyF'
          simp only [F', Set.mem_iUnion, Finset.mem_erase, Finset.mem_range]
          exact ⟨s, ⟨hst, hs_lt⟩, hy_s⟩
      · exact absurd hy_P hyP
    have hU'_cl : U' ⊆ closure (U' \ P) := by
      intro y hyU'
      rw [mem_closure_iff]
      intro W' hW'_open hyW'
      have hinf := hdense.infinite_of_isOpen_nonempty (hU'_open.inter hW'_open) ⟨y, hyU', hyW'⟩
      obtain ⟨z, ⟨hzU', hzW'⟩, hzP⟩ := (hinf.sdiff hP).nonempty
      exact ⟨z, hzW', hzU', hzP⟩
    have hU'_in_S : U' ⊆ S s₀ :=
      hU'_cl.trans (closure_minimal hU'_sub (hS_closed s₀ hs₀))
    exact hx_not_int s₀ hs₀ (interior_maximal hU'_in_S hU'_open hxU')
  · push Not at hxS
    let F : Set X := ⋃ s ∈ Finset.range t, S s
    have hF_closed : IsClosed F :=
      isClosed_biUnion_finset fun s hs ↦ hS_closed s (Finset.mem_range.mp hs)
    have hxF : x ∉ F := by
      simp only [F, Set.mem_iUnion, Finset.mem_range, not_exists]
      exact hxS
    have hUF_open : IsOpen (U \ F) := hU_open.sdiff hF_closed
    have hUF_sub : U \ F ⊆ P := by
      intro y ⟨hyU, hyF⟩
      rcases hne hyU with hy_all | hy_P
      · exfalso
        apply hyF
        simpa [F] using hy_all
      · exact hy_P
    exact (hdense.infinite_of_isOpen_nonempty hUF_open ⟨x, hxU, hxF⟩) (hP.subset hUF_sub)

private structure ConstrState (X : Type*) [TopologicalSpace X] (m : ℕ) (t : ℕ) where
  V : ℕ → Set X
  S : ℕ → Set X
  color : ℕ → Fin m
  P : Finset X
  hV_eq : ∀ s, V s = interior (S s)
  hS_closed : ∀ s, IsClosed (S s)
  hS_disj : Pairwise fun s₁ s₂ ↦ Disjoint (S s₁) (S s₂)
  hP_disj : ∀ s, Disjoint (P : Set X) (S s)
  hS_empty : ∀ s, t ≤ s → S s = ∅

private def initConstrState {X : Type*} [TopologicalSpace X] {m : ℕ} (x₀ : X) (hm : 0 < m) :
    ConstrState X m 0 where
  V := fun _ ↦ ∅
  S := fun _ ↦ ∅
  color := fun _ ↦ ⟨0, hm⟩
  P := {x₀}
  hV_eq := fun _ ↦ interior_empty.symm
  hS_closed := fun _ ↦ isClosed_empty
  hS_disj := fun _ _ _ ↦ Set.disjoint_iff.mpr (by simp)
  hP_disj := fun _ ↦ Set.disjoint_iff.mpr (by simp)
  hS_empty := fun _ _ ↦ rfl

private noncomputable def reservePointConstrState {X : Type*} [TopologicalSpace X] {m : ℕ}
    {B : ℕ → Set X} {k t : ℕ} (st : ConstrState X m t)
    (hO : (B k \ ((⋃ s < t, st.S s) ∪ (st.P : Set X))).Nonempty) :
    ConstrState X m (t + 1) := by
  classical
  let p := hO.some
  have hp : p ∈ B k \ ((⋃ s < t, st.S s) ∪ (st.P : Set X)) := hO.some_mem
  exact
    { V := st.V
      S := st.S
      color := st.color
      P := insert p st.P
      hV_eq := st.hV_eq
      hS_closed := st.hS_closed
      hS_disj := st.hS_disj
      hP_disj := fun s ↦ by
        rw [Finset.coe_insert, Set.disjoint_insert_left]
        refine ⟨fun hps ↦ ?_, st.hP_disj s⟩
        by_cases hst : s < t
        · exact hp.2 (Or.inl (Set.mem_iUnion₂.mpr ⟨s, hst, hps⟩))
        · have hs_empty := st.hS_empty s (Nat.le_of_not_lt hst)
          rw [hs_empty] at hps
          exact hps
      hS_empty := fun s hs ↦ st.hS_empty s (Nat.le_of_succ_le hs) }

private noncomputable def stepConstrState {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m)))
    (t : ℕ) (st : ConstrState X m t) : ConstrState X m (t + 1) := by
  classical
  let k := (enum t).1
  let task := (enum t).2
  let F : Set X := ⋃ s < t, st.S s
  let O : Set X := B k \ (F ∪ (st.P : Set X))
  have hF_eq : F = ⋃ s ∈ Finset.range t, st.S s := by
    ext z
    simp [F, Finset.mem_range]
  have hF_closed : IsClosed F := by
    rw [hF_eq]
    exact isClosed_biUnion_finset fun s _ ↦ st.hS_closed s
  have hP_closed : IsClosed (st.P : Set X) := st.P.finite_toSet.isClosed
  have hO_open : IsOpen O := (hB_open k).sdiff (hF_closed.union hP_closed)
  by_cases hO : O.Nonempty
  · match task with
    | none => exact reservePointConstrState st hO
    | some none => exact reservePointConstrState st hO
    | some (some j) =>
      let p := hO.some
      have hp : p ∈ O := hO.some_mem
      let hrad := Metric.isOpen_iff.mp hO_open p hp
      let r₀ := hrad.choose
      have hr₀ : 0 < r₀ := hrad.choose_spec.1
      have hball : Metric.ball p r₀ ⊆ O := hrad.choose_spec.2
      let ρ := r₀ / 2
      have hcball : Metric.closedBall p ρ ⊆ O :=
        (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hball
      have hcball_disj_S : ∀ s, s ≠ t → Disjoint (Metric.closedBall p ρ) (st.S s) := by
        intro s hne
        by_cases hlt : s < t
        · rw [Set.disjoint_left]
          intro z hz hzs
          exact (hcball hz).2 (Or.inl (Set.mem_iUnion₂.mpr ⟨s, hlt, hzs⟩))
        · rw [st.hS_empty s (Nat.le_of_not_lt hlt)]
          exact Set.disjoint_iff.mpr (by simp)
      exact
        { V := Function.update st.V t (interior (Metric.closedBall p ρ))
          S := Function.update st.S t (Metric.closedBall p ρ)
          color := Function.update st.color t j
          P := st.P
          hV_eq := fun s ↦ by
            by_cases hst : s = t
            · subst hst; simp
            · simp [Function.update_of_ne hst, st.hV_eq s]
          hS_closed := fun s ↦ by
            by_cases hst : s = t
            · subst hst; simp [Metric.isClosed_closedBall]
            · simp [Function.update_of_ne hst, st.hS_closed s]
          hS_disj := fun s₁ s₂ hne ↦ by
            dsimp only
            by_cases h1 : s₁ = t
            · subst h1
              rw [Function.update_self, Function.update_of_ne hne.symm]
              exact hcball_disj_S s₂ hne.symm
            · by_cases h2 : s₂ = t
              · subst h2
                rw [Function.update_of_ne h1, Function.update_self]
                exact (hcball_disj_S s₁ h1).symm
              · rw [Function.update_of_ne h1, Function.update_of_ne h2]
                exact st.hS_disj hne
          hP_disj := fun s ↦ by
            by_cases hst : s = t
            · subst hst
              rw [Function.update_self, Set.disjoint_right]
              intro z hz hzP
              exact (hcball hz).2 (Or.inr hzP)
            · rw [Function.update_of_ne hst]
              exact st.hP_disj s
          hS_empty := fun s hs ↦ by
            have hne : s ≠ t := (Nat.lt_of_succ_le hs).ne'
            rw [Function.update_of_ne hne]
            exact st.hS_empty s (Nat.le_of_succ_le hs) }
  · exact
      { V := st.V
        S := st.S
        color := st.color
        P := st.P
        hV_eq := st.hV_eq
        hS_closed := st.hS_closed
        hS_disj := st.hS_disj
        hP_disj := st.hP_disj
        hS_empty := fun s hs ↦ st.hS_empty s (Nat.le_of_succ_le hs) }

private noncomputable def constrAt {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) (x₀ : X) (hm : 0 < m) :
    (t : ℕ) → ConstrState X m t
  | 0 => initConstrState x₀ hm
  | t + 1 => stepConstrState B hB_open enum t (constrAt B hB_open enum x₀ hm t)

private lemma stepConstrState_P_subset {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) (t : ℕ) (st : ConstrState X m t) :
    (st.P : Set X) ⊆ ((stepConstrState B hB_open enum t st).P : Set X) := by
  classical
  dsimp [stepConstrState]
  split_ifs with hO
  · cases (enum t).2 with
    | none => exact Finset.subset_insert _ _
    | some o => cases o with
      | none => exact Finset.subset_insert _ _
      | some j => exact Set.Subset.rfl
  · exact Set.Subset.rfl

private lemma stepConstrState_S_eq_of_ne {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) {s t : ℕ} (hne : s ≠ t)
    (st : ConstrState X m t) :
    (stepConstrState B hB_open enum t st).S s = st.S s := by
  dsimp [stepConstrState]
  split_ifs with hO
  · cases (enum t).2 with
    | none => rfl
    | some o => cases o with
      | none => rfl
      | some j => exact Function.update_of_ne hne _ _
  · rfl

private lemma stepConstrState_V_eq_of_ne {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) {s t : ℕ} (hne : s ≠ t)
    (st : ConstrState X m t) :
    (stepConstrState B hB_open enum t st).V s = st.V s := by
  dsimp [stepConstrState]
  split_ifs with hO
  · cases (enum t).2 with
    | none => rfl
    | some o => cases o with
      | none => rfl
      | some j => exact Function.update_of_ne hne _ _
  · rfl

private lemma stepConstrState_color_eq_of_ne {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) {s t : ℕ} (hne : s ≠ t)
    (st : ConstrState X m t) :
    (stepConstrState B hB_open enum t st).color s = st.color s := by
  dsimp [stepConstrState]
  split_ifs with hO
  · cases (enum t).2 with
    | none => rfl
    | some o => cases o with
      | none => rfl
      | some j => exact Function.update_of_ne hne _ _
  · rfl

private lemma constrAt_P_subset {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) (x₀ : X) (hm : 0 < m)
    {t₁ t₂ : ℕ} (hle : t₁ ≤ t₂) :
    ((constrAt B hB_open enum x₀ hm t₁).P : Set X) ⊆
      ((constrAt B hB_open enum x₀ hm t₂).P : Set X) := by
  classical
  induction t₂ with
  | zero =>
    rw [Nat.le_zero.mp hle]
  | succ n ih =>
    rcases Nat.le_succ_iff.mp hle with hle' | rfl
    · exact (ih hle').trans (stepConstrState_P_subset B hB_open enum n _)
    · exact Set.Subset.rfl

private lemma constrAt_S_eq_of_lt {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) (x₀ : X) (hm : 0 < m)
    {s n : ℕ} (hs : s < n) :
    (constrAt B hB_open enum x₀ hm n).S s =
      (constrAt B hB_open enum x₀ hm (s + 1)).S s := by
  induction n with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · rw [constrAt, stepConstrState_S_eq_of_ne B hB_open enum hlt.ne, ih hlt]
    · rfl

private lemma constrAt_V_eq_of_lt {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) (x₀ : X) (hm : 0 < m)
    {s n : ℕ} (hs : s < n) :
    (constrAt B hB_open enum x₀ hm n).V s =
      (constrAt B hB_open enum x₀ hm (s + 1)).V s := by
  induction n with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · rw [constrAt, stepConstrState_V_eq_of_ne B hB_open enum hlt.ne, ih hlt]
    · rfl

private lemma constrAt_color_eq_of_lt {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) (x₀ : X) (hm : 0 < m)
    {s n : ℕ} (hs : s < n) :
    (constrAt B hB_open enum x₀ hm n).color s =
      (constrAt B hB_open enum x₀ hm (s + 1)).color s := by
  induction n with
  | zero => exact absurd hs (Nat.not_lt_zero _)
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hlt | rfl
    · rw [constrAt, stepConstrState_color_eq_of_ne B hB_open enum hlt.ne, ih hlt]
    · rfl

private lemma stepConstrState_none_mem {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) (t : ℕ) (st : ConstrState X m t)
    (htask : (enum t).2 = none)
    (hO : (B (enum t).1 \ ((⋃ s < t, st.S s) ∪ (st.P : Set X))).Nonempty) :
    ∃ p ∈ B (enum t).1, p ∈ ((stepConstrState B hB_open enum t st).P : Set X) := by
  classical
  dsimp [stepConstrState]
  simp only [hO, ↓reduceDIte, htask]
  exact ⟨hO.some, hO.some_mem.1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _)⟩

private lemma stepConstrState_some_none_mem {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) (t : ℕ) (st : ConstrState X m t)
    (htask : (enum t).2 = some none)
    (hO : (B (enum t).1 \ ((⋃ s < t, st.S s) ∪ (st.P : Set X))).Nonempty) :
    ∃ p ∈ B (enum t).1,
      p ∈ ((stepConstrState B hB_open enum t st).P : Set X) ∧ p ∉ (st.P : Set X) := by
  classical
  dsimp [stepConstrState]
  simp only [hO, ↓reduceDIte, htask]
  exact ⟨hO.some, hO.some_mem.1, Finset.mem_coe.mpr (Finset.mem_insert_self _ _),
    fun hpP ↦ hO.some_mem.2 (Or.inr hpP)⟩

private lemma stepConstrState_some_some_mem {X : Type*} [MetricSpace X] {m : ℕ}
    (B : ℕ → Set X) (hB_open : ∀ k, IsOpen (B k))
    (enum : ℕ → ℕ × Option (Option (Fin m))) (t : ℕ) (st : ConstrState X m t) (j : Fin m)
    (htask : (enum t).2 = some (some j))
    (hO : (B (enum t).1 \ ((⋃ s < t, st.S s) ∪ (st.P : Set X))).Nonempty) :
    ((stepConstrState B hB_open enum t st).V t).Nonempty ∧
      (stepConstrState B hB_open enum t st).V t ⊆ B (enum t).1 ∧
      (stepConstrState B hB_open enum t st).color t = j := by
  dsimp [stepConstrState]
  simp only [hO, ↓reduceDIte, htask]
  let F : Set X := ⋃ s < t, st.S s
  let O : Set X := B (enum t).1 \ (F ∪ (st.P : Set X))
  have hF_eq : F = ⋃ s ∈ Finset.range t, st.S s := by
    ext z
    simp [F, Finset.mem_range]
  have hF_closed : IsClosed F := by
    rw [hF_eq]
    exact isClosed_biUnion_finset fun s _ ↦ st.hS_closed s
  have hO_open : IsOpen O := (hB_open (enum t).1).sdiff (hF_closed.union st.P.finite_toSet.isClosed)
  let hrad := Metric.isOpen_iff.mp hO_open hO.some hO.some_mem
  have hr₀ : 0 < hrad.choose := hrad.choose_spec.1
  have hcball : Metric.closedBall hO.some (hrad.choose / 2) ⊆ O :=
    (Metric.closedBall_subset_ball (half_lt_self hr₀)).trans hrad.choose_spec.2
  refine ⟨⟨hO.some, ?_⟩, ?_, Function.update_self t j st.color⟩
  · rw [Function.update_self]
    exact interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self (half_pos hr₀))
  · rw [Function.update_self]
    exact interior_subset.trans (hcball.trans Set.sdiff_subset)

private lemma finite_quasitree_decomp {W : Type*} [Preorder W] [Finite W]
    (r : W)
    (hchain : ∀ a x y : W, x ≤ a → y ≤ a → x ≤ y ∨ y ≤ x)
    (hM : ∃ x : W, ¬ x ≤ r) :
    ∃ (m : ℕ) (rj : Fin m → W),
      0 < m ∧
      (∀ j, ¬ rj j ≤ r) ∧
      (∀ x, ¬ x ≤ r → ∃ j, rj j ≤ x) ∧
      (∀ i j x, rj i ≤ x → rj j ≤ x → i = j) ∧
      (∀ j, Nat.card {w : W // rj j ≤ w} < Nat.card W) := by
  classical
  let M := {x : W // ¬ x ≤ r}
  have hM_ne : Nonempty M := ⟨⟨hM.choose, hM.choose_spec⟩⟩
  let Q := Antisymmetrization M (· ≤ ·)
  have hQ_fin : Finite Q :=
    Finite.of_surjective (toAntisymmetrization (· ≤ ·))
      fun q ↦ Quotient.inductionOn' q fun a ↦ ⟨a, rfl⟩
  have hQ_ne : Nonempty Q := ⟨toAntisymmetrization (· ≤ ·) hM_ne.some⟩
  let mins : Set Q := {q : Q | ∀ q' : Q, q' ≤ q → q' = q}
  have ex_min : ∀ q : Q, ∃ q₀ ∈ mins, q₀ ≤ q := by
    intro q
    obtain ⟨q₀, hq₀_le, hq₀_min⟩ :=
      WellFoundedLT.exists_minimal inferInstance (Set.Iic q) ⟨q, Set.mem_Iic.mpr le_rfl⟩
    refine ⟨q₀, fun q' hq' ↦ ?_, hq₀_le⟩
    exact le_antisymm hq' (hq₀_min (hq'.trans hq₀_le) hq')
  have hmins_ne : mins.Nonempty := by
    obtain ⟨q₀, hq₀, _⟩ := ex_min hQ_ne.some
    exact ⟨q₀, hq₀⟩
  have hmins_fin : Finite mins := (Set.toFinite mins).to_subtype
  have hmins_sub_ne : Nonempty mins := hmins_ne.to_subtype
  let m := Nat.card mins
  have hm_pos : 0 < m := @Nat.card_pos mins hmins_sub_ne hmins_fin
  let e_mins : mins ≃ Fin m := Nat.equivFinOfCardPos hm_pos.ne'
  let qj : Fin m → Q := fun j ↦ (e_mins.symm j).1
  let rj : Fin m → W := fun j ↦ (ofAntisymmetrization (· ≤ ·) (qj j)).1
  have hr_mem : ∀ j, ¬ rj j ≤ r := fun j ↦ (ofAntisymmetrization (· ≤ ·) (qj j)).2
  have hr_min : ∀ j (x : W), ¬ x ≤ r → x ≤ rj j → rj j ≤ x := by
    intro j x hx hxr
    have hle : toAntisymmetrization (· ≤ ·) (⟨x, hx⟩ : M) ≤ qj j := by
      rw [← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (qj j)]
      exact hxr
    have heq := (e_mins.symm j).2 _ hle
    have hge : qj j ≤ toAntisymmetrization (· ≤ ·) (⟨x, hx⟩ : M) := heq.ge
    rw [← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (qj j)] at hge
    exact hge
  have hr_cov : ∀ x, ¬ x ≤ r → ∃ j, rj j ≤ x := by
    intro x hx
    obtain ⟨q₀, hq₀, hle⟩ := ex_min (toAntisymmetrization (· ≤ ·) (⟨x, hx⟩ : M))
    let j := e_mins ⟨q₀, hq₀⟩
    refine ⟨j, ?_⟩
    have hqj : qj j = q₀ := congrArg Subtype.val (e_mins.symm_apply_apply ⟨q₀, hq₀⟩)
    rw [← hqj, ← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (qj j)] at hle
    exact hle
  have hr_disj : ∀ i j x, rj i ≤ x → rj j ≤ x → i = j := by
    intro i j x hix hjx
    rcases hchain x (rj i) (rj j) hix hjx with hij | hji
    · have hji := hr_min j (rj i) (hr_mem i) hij
      have hqeq : qj i = qj j := by
        rw [← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (qj i),
          ← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (qj j),
          toAntisymmetrization_eq]
        exact ⟨hij, hji⟩
      exact e_mins.symm.injective (Subtype.ext hqeq)
    · have hij := hr_min i (rj j) (hr_mem j) hji
      have hqeq : qj i = qj j := by
        rw [← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (qj i),
          ← toAntisymmetrization_ofAntisymmetrization (· ≤ ·) (qj j),
          toAntisymmetrization_eq]
        exact ⟨hij, hji⟩
      exact e_mins.symm.injective (Subtype.ext hqeq)
  have hcard_lt : ∀ j, Nat.card {w : W // rj j ≤ w} < Nat.card W := by
    intro j
    have hle := Nat.card_le_card_of_injective (Subtype.val : {w : W // rj j ≤ w} → W)
      Subtype.val_injective
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    have hbij := Subtype.val_injective.bijective_of_nat_card_le heq.ge
    obtain ⟨⟨w, hw⟩, hwr⟩ := hbij.2 r
    exact hr_mem j (hwr ▸ hw)
  exact ⟨m, rj, hm_pos, hr_mem, hr_cov, hr_disj, hcard_lt⟩

private def taskDecode (m rem : ℕ) : Option (Option (Fin m)) :=
  if rem = 0 then none
  else if rem = 1 then some none
  else if hlt : rem - 2 < m then some (some ⟨rem - 2, hlt⟩)
  else none

private def taskEnum (m t : ℕ) : ℕ × Option (Option (Fin m)) :=
  (t / (m + 2), taskDecode m (t % (m + 2)))

private def taskCode {m : ℕ} : Option (Option (Fin m)) → ℕ
  | none => 0
  | some none => 1
  | some (some j) => j.1 + 2

private lemma taskEnum_hit {m : ℕ} (k : ℕ) (task : Option (Option (Fin m))) :
    taskEnum m (k * (m + 2) + taskCode task) = (k, task) := by
  have hd_pos : 0 < m + 2 := Nat.succ_pos _
  have hcode_lt : taskCode task < m + 2 := by
    cases task with
    | none => simp [taskCode]
    | some o => cases o with
      | none => simp [taskCode]
      | some j => simp [taskCode]
  have hdiv : (k * (m + 2) + taskCode task) / (m + 2) = k := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hd_pos,
      Nat.div_eq_of_lt hcode_lt, Nat.zero_add]
  have hmod : (k * (m + 2) + taskCode task) % (m + 2) = taskCode task := by
    rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hcode_lt]
  dsimp only [taskEnum]
  rw [hdiv, hmod]
  cases task with
  | none => simp [taskCode, taskDecode]
  | some o => cases o with
    | none => simp [taskCode, taskDecode]
    | some j =>
      simp only [taskCode, taskDecode, Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false,
        ↓reduceIte]
      have hne1 : j.1 + 2 ≠ 1 := by omega
      simp [hne1]

private lemma constrAt_isDenseInItself_K {X : Type*} [MetricSpace X] {m : ℕ}
    (hdense : IsDenseInItself X) {B : ℕ → Set X} (hB_open : ∀ k, IsOpen (B k))
    (hB_basis : TopologicalSpace.IsTopologicalBasis (Set.range B))
    (x₀ : X) (hm_pos : 0 < m) :
    let stAt := constrAt B hB_open (taskEnum m) x₀ hm_pos
    let V : ℕ → Set X := fun t ↦ (stAt (t + 1)).V t
    let K : Set X := (⋃ t, V t)ᶜ
    IsDenseInItself {x : X // x ∈ K} := by
  intro stAt V K ⟨x, hxK⟩ hxopen
  rw [isOpen_induced_iff] at hxopen
  obtain ⟨U, hU_open, hU_pre⟩ := hxopen
  have hxU : x ∈ U := by
    have hmem : (⟨x, hxK⟩ : {x : X // x ∈ K}) ∈ ({⟨x, hxK⟩} : Set {x : X // x ∈ K}) := rfl
    rw [← hU_pre] at hmem
    exact hmem
  obtain ⟨S_b, hS_rng, hxS, hSU⟩ := hB_basis.exists_subset_of_mem_open hxU hU_open
  obtain ⟨k, rfl⟩ := hS_rng
  have hP_sub_K : ∀ t, ((stAt t).P : Set X) ⊆ K := by
    intro t y hyP
    simp only [K, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
    intro s hys
    let N := max t (s + 1)
    have hPt := constrAt_P_subset B hB_open (taskEnum m) x₀ hm_pos (le_max_left t (s + 1))
    have hSs := constrAt_S_eq_of_lt B hB_open (taskEnum m) x₀ hm_pos
      (Nat.lt_of_lt_of_le (Nat.lt_succ_self s) (le_max_right t (s + 1)))
    have hyVs : y ∈ interior ((stAt (s + 1)).S s) := by
      rwa [← (stAt (s + 1)).hV_eq s]
    have hySs : y ∈ (stAt N).S s := by
      rw [hSs]
      exact interior_subset hyVs
    exact ((stAt N).hP_disj s).le_bot ⟨hPt hyP, hySs⟩
  have hO_ne_of_K : ∀ t, (taskEnum m t).1 = k →
      (B (taskEnum m t).1 \ ((⋃ s < t, (stAt t).S s) ∪ (stAt t).P)).Nonempty := by
    intro t hkt
    rw [hkt]
    refine exists_mem_sdiff_iUnion_closed_union_finite hdense
      (fun s _ ↦ (stAt t).hS_closed s)
      (fun s₁ _ s₂ _ hne ↦ (stAt t).hS_disj hne)
      (stAt t).P.finite_toSet (hB_open k) hxS (fun s hs hxs ↦ ?_)
    rw [← (stAt t).hV_eq s, constrAt_V_eq_of_lt B hB_open (taskEnum m) x₀ hm_pos hs] at hxs
    exact hxK (Set.mem_iUnion.mpr ⟨s, hxs⟩)
  let t₁ := k * (m + 2) + taskCode (m := m) none
  let t₂ := k * (m + 2) + taskCode (m := m) (some none)
  have ht₁_eq : taskEnum m t₁ = (k, none) := taskEnum_hit k none
  have ht₂_eq : taskEnum m t₂ = (k, some none) := taskEnum_hit k (some none)
  have ht₁_lt : t₁ < t₂ := by simp [t₁, t₂, taskCode]
  obtain ⟨p₁, hp₁B, hp₁P⟩ := stepConstrState_none_mem B hB_open (taskEnum m) t₁ (stAt t₁)
    (congrArg Prod.snd ht₁_eq) (hO_ne_of_K t₁ (congrArg Prod.fst ht₁_eq))
  obtain ⟨p₂, hp₂B, hp₂P, hp₂nP⟩ :=
    stepConstrState_some_none_mem B hB_open (taskEnum m) t₂ (stAt t₂)
      (congrArg Prod.snd ht₂_eq) (hO_ne_of_K t₂ (congrArg Prod.fst ht₂_eq))
  have hp₁_P₂ : p₁ ∈ ((stAt t₂).P : Set X) :=
    constrAt_P_subset B hB_open (taskEnum m) x₀ hm_pos ht₁_lt hp₁P
  have hp₁₂ : p₁ ≠ p₂ := fun heq ↦ hp₂nP (heq ▸ hp₁_P₂)
  have hk₁ : (taskEnum m t₁).1 = k := congrArg Prod.fst ht₁_eq
  have hk₂ : (taskEnum m t₂).1 = k := congrArg Prod.fst ht₂_eq
  rw [hk₁] at hp₁B
  rw [hk₂] at hp₂B
  have hp₁_eq : (⟨p₁, hP_sub_K (t₁ + 1) hp₁P⟩ : {x : X // x ∈ K}) = ⟨x, hxK⟩ := by
    rw [← Set.mem_singleton_iff, ← hU_pre]
    exact hSU hp₁B
  have hp₂_eq : (⟨p₂, hP_sub_K (t₂ + 1) hp₂P⟩ : {x : X // x ∈ K}) = ⟨x, hxK⟩ := by
    rw [← Set.mem_singleton_iff, ← hU_pre]
    exact hSU hp₂B
  exact hp₁₂ (congrArg Subtype.val (hp₁_eq.trans hp₂_eq.symm))

private lemma glued_isCpMorphism {X W : Type*} [MetricSpace X] [Preorder W] [Finite W]
    (B : ℕ → Set X) (hB_basis : TopologicalSpace.IsTopologicalBasis (Set.range B))
    (V : ℕ → Set X) (hV_open : ∀ t, IsOpen (V t))
    (hV_disj : Pairwise fun s₁ s₂ ↦ Disjoint (V s₁) (V s₂))
    {m : ℕ} (color : ℕ → Fin m) (rj : Fin m → W)
    (r : W) (hr : ∀ x : W, r ≤ x)
    (hr_cov : ∀ x, ¬ x ≤ r → ∃ j, rj j ≤ x)
    (K : Set X) (hK_eq : K = (⋃ t, V t)ᶜ)
    (x₀ : X) (hx₀_K : x₀ ∈ K)
    (hcolor_hit : ∀ (k : ℕ) (j : Fin m), (B k ∩ K).Nonempty →
      ∃ t : ℕ, (V t).Nonempty ∧ V t ⊆ B k ∧ color t = j)
    (f_K : {x : X // x ∈ K} → {w : W // w ≤ r})
    (hf_K : ∀ c : {w : W // w ≤ r}, Dense (f_K ⁻¹' {c}))
    (f_sub : ∀ (t : ℕ), (V t).Nonempty → {x : X // x ∈ V t} → {w : W // rj (color t) ≤ w})
    (hf_sub : ∀ (t : ℕ) (ht : (V t).Nonempty), IsCpMorphism (f_sub t ht)) :
    ∃ f : X → W, IsCpMorphism f := by
  classical
  have hK_ne : Nonempty {x : X // x ∈ K} := ⟨⟨x₀, hx₀_K⟩⟩
  let f (x : X) : W :=
    if hx : x ∈ K then (f_K ⟨x, hx⟩).1
    else
      let hxU : ∃ t, x ∈ V t := by simpa [hK_eq] using hx
      (f_sub hxU.choose ⟨x, hxU.choose_spec⟩ ⟨x, hxU.choose_spec⟩).1
  have hf_K_eq : ∀ {x : X} (hx : x ∈ K), f x = (f_K ⟨x, hx⟩).1 := fun hx ↦ by
    dsimp only [f]
    simp only [hx, ↓reduceDIte]
  have hf_sub_congr : ∀ {t₁ t₂ : ℕ} (ht_eq : t₁ = t₂) (h₁ : (V t₁).Nonempty)
      (h₂ : (V t₂).Nonempty) (x₁ : {x : X // x ∈ V t₁}) (x₂ : {x : X // x ∈ V t₂}),
      x₁.1 = x₂.1 → (f_sub t₁ h₁ x₁).1 = (f_sub t₂ h₂ x₂).1 := by
    rintro t₁ _ rfl h₁ h₂ ⟨x, hx₁⟩ ⟨y, hy₂⟩ rfl
    rfl
  have hf_V_eq : ∀ {t : ℕ} {x : X} (hx : x ∈ V t), f x = (f_sub t ⟨x, hx⟩ ⟨x, hx⟩).1 := by
    intro t x hx
    have hnx : x ∉ K := by rw [hK_eq]; exact fun hxK ↦ hxK (Set.mem_iUnion.mpr ⟨t, hx⟩)
    dsimp only [f]
    simp only [hnx, ↓reduceDIte]
    let hxU : ∃ s, x ∈ V s := by simpa [hK_eq] using hnx
    have ht_eq : hxU.choose = t := by
      by_contra hne
      exact (hV_disj hne).le_bot ⟨hxU.choose_spec, hx⟩
    exact hf_sub_congr ht_eq ⟨x, hxU.choose_spec⟩ ⟨x, hx⟩ ⟨x, hxU.choose_spec⟩ ⟨x, hx⟩ rfl
  refine ⟨f, fun a ↦ ?_, fun a ↦ subset_antisymm ?_ ?_⟩
  · by_cases har : a ≤ r
    · obtain ⟨⟨x, hxK⟩, hfx⟩ := (hf_K ⟨a, har⟩).nonempty
      refine ⟨x, ?_⟩
      rw [hf_K_eq hxK]
      exact congrArg Subtype.val hfx
    · obtain ⟨j, hj⟩ := hr_cov a har
      obtain ⟨S₀, hS₀_rng, hx₀S₀, -⟩ :=
        hB_basis.exists_subset_of_mem_open (Set.mem_univ x₀) isOpen_univ
      obtain ⟨k, rfl⟩ := hS₀_rng
      obtain ⟨t, ht, _, hcol⟩ := hcolor_hit k j ⟨x₀, hx₀S₀, hx₀_K⟩
      have ha_t : rj (color t) ≤ a := hcol ▸ hj
      obtain ⟨y, hy⟩ := (hf_sub t ht).surjective ⟨a, ha_t⟩
      refine ⟨y.1, ?_⟩
      rw [hf_V_eq y.2]
      exact congrArg Subtype.val hy
  · refine closure_minimal ?_ ?_
    · intro x hx
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
      rw [Set.mem_preimage, Set.mem_Iic, hx]
    · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
      intro x hx
      have hfx_nle : ¬ f x ≤ a := hx
      have hx_nK : x ∉ K := by
        intro hxK
        apply hfx_nle
        rw [hf_K_eq hxK]
        exact (f_K ⟨x, hxK⟩).2.trans (hr a)
      have hxU : ∃ t, x ∈ V t := by simpa [hK_eq] using hx_nK
      obtain ⟨t, hxt⟩ := hxU
      have ht : (V t).Nonempty := ⟨x, hxt⟩
      let L_t : Set {w : W // rj (color t) ≤ w} := {w | w.1 ≤ a}
      have hL_t : IsLowerSet L_t := fun _ _ h₁₂ hw₂ ↦ le_trans h₁₂ hw₂
      have hopen_sub : IsOpen (f_sub t ht ⁻¹' L_t)ᶜ :=
        ((hf_sub t ht).isClosed_preimage_of_isLowerSet hL_t).isOpen_compl
      let U := (Subtype.val : {y : X // y ∈ V t} → X) '' (f_sub t ht ⁻¹' L_t)ᶜ
      refine ⟨U, fun y hy ↦ ?_, (hV_open t).isOpenMap_subtype_val _ hopen_sub, ?_⟩
      · obtain ⟨⟨y, hyt⟩, hy_mem, rfl⟩ := hy
        change ¬ f y ≤ a
        rw [hf_V_eq hyt]
        exact hy_mem
      · refine ⟨⟨x, hxt⟩, ?_, rfl⟩
        change ¬ (f_sub t ht ⟨x, hxt⟩).1 ≤ a
        rwa [← hf_V_eq hxt]
  · intro x hfx
    rw [Set.mem_preimage, Set.mem_Iic] at hfx
    by_cases hxK : x ∈ K
    · by_cases har : a ≤ r
      · have hmem : (⟨x, hxK⟩ : {y : X // y ∈ K}) ∈ closure (f_K ⁻¹' {⟨a, har⟩}) := by
          rw [(hf_K ⟨a, har⟩).closure_eq]
          trivial
        rw [closure_subtype] at hmem
        refine closure_mono ?_ hmem
        rintro _ ⟨⟨y, hyK⟩, hy_eq, rfl⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff, hf_K_eq hyK]
        exact congrArg Subtype.val hy_eq
      · obtain ⟨j, hj⟩ := hr_cov a har
        rw [Metric.mem_closure_iff]
        intro ε hε
        obtain ⟨S₀, hS₀_rng, hxS₀, hS₀_sub⟩ :=
          hB_basis.exists_subset_of_mem_open (Metric.mem_ball_self hε) Metric.isOpen_ball
        obtain ⟨k, rfl⟩ := hS₀_rng
        obtain ⟨t, ht, hVt_sub, hcol⟩ := hcolor_hit k j ⟨x, hxS₀, hxK⟩
        have ha_t : rj (color t) ≤ a := hcol ▸ hj
        obtain ⟨y, hy⟩ := (hf_sub t ht).surjective ⟨a, ha_t⟩
        refine ⟨y.1, ?_, Metric.mem_ball_comm.mp (hS₀_sub (hVt_sub y.2))⟩
        rw [Set.mem_preimage, Set.mem_singleton_iff, hf_V_eq y.2]
        exact congrArg Subtype.val hy
    · have hxU : ∃ t, x ∈ V t := by simpa [hK_eq] using hxK
      obtain ⟨t, hxt⟩ := hxU
      have ht : (V t).Nonempty := ⟨x, hxt⟩
      have ha_t : rj (color t) ≤ a := by
        have hrx := (f_sub t ht ⟨x, hxt⟩).2
        rw [← hf_V_eq hxt] at hrx
        exact hrx.trans hfx
      have hmem : (⟨x, hxt⟩ : {y : X // y ∈ V t}) ∈
          closure (f_sub t ht ⁻¹' {⟨a, ha_t⟩}) := by
        rw [(hf_sub t ht).closure_preimage_singleton ⟨a, ha_t⟩]
        change (f_sub t ht ⟨x, hxt⟩).1 ≤ a
        rwa [← hf_V_eq hxt]
      rw [closure_subtype] at hmem
      refine closure_mono ?_ hmem
      rintro _ ⟨⟨y, hyt⟩, hy_eq, rfl⟩
      rw [Set.mem_preimage, Set.mem_singleton_iff, hf_V_eq hyt]
      exact congrArg Subtype.val hy_eq

private lemma exists_isCpMorphism_card :
    ∀ (n : ℕ) (X : Type*) [MetricSpace X] [Nonempty X] [TopologicalSpace.SeparableSpace X],
      IsDenseInItself X →
      ∀ (W : Type*) [Preorder W] [Finite W],
        Nat.card W = n →
        (∃ r : W, ∀ x : W, r ≤ x) →
        (∀ a x y : W, x ≤ a → y ≤ a → x ≤ y ∨ y ≤ x) →
        ∃ f : X → W, IsCpMorphism f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro X _ _ _ hdense W _ _ hcard hroot hchain
    obtain ⟨r, hr⟩ := hroot
    by_cases hM : ∃ x : W, ¬ x ≤ r
    · obtain ⟨m, rj, hm_pos, _, hr_cov, _, hcard_lt⟩ :=
        finite_quasitree_decomp r hchain hM
      classical
      have hsc : SecondCountableTopology X := UniformSpace.secondCountable_of_separable X
      obtain ⟨B, hB_open, _, hB_basis⟩ := exists_nonempty_open_basis X
      let x₀ : X := Classical.arbitrary X
      let stAt := constrAt B hB_open (taskEnum m) x₀ hm_pos
      let V : ℕ → Set X := fun t ↦ (stAt (t + 1)).V t
      let S : ℕ → Set X := fun t ↦ (stAt (t + 1)).S t
      let color : ℕ → Fin m := fun t ↦ (stAt (t + 1)).color t
      have hV_eq : ∀ t, V t = interior (S t) := fun t ↦ (stAt (t + 1)).hV_eq t
      have hV_open : ∀ t, IsOpen (V t) := fun t ↦ by rw [hV_eq t]; exact isOpen_interior
      have hV_sub_S : ∀ t, V t ⊆ S t := fun t ↦ by rw [hV_eq t]; exact interior_subset
      have hS_disj : Pairwise fun s₁ s₂ ↦ Disjoint (S s₁) (S s₂) := by
        intro s₁ s₂ hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := constrAt_S_eq_of_lt B hB_open (taskEnum m) x₀ hm_pos (Nat.lt_succ_of_lt hlt)
          change (stAt (s₂ + 1)).S s₁ = S s₁ at h1
          rw [← h1]
          exact (stAt (s₂ + 1)).hS_disj hne
        · have h2 := constrAt_S_eq_of_lt B hB_open (taskEnum m) x₀ hm_pos (Nat.lt_succ_of_lt hgt)
          change (stAt (s₁ + 1)).S s₂ = S s₂ at h2
          rw [← h2]
          exact (stAt (s₁ + 1)).hS_disj hne
      have hV_disj : Pairwise fun s₁ s₂ ↦ Disjoint (V s₁) (V s₂) :=
        fun _ _ hne ↦ (hS_disj hne).mono (hV_sub_S _) (hV_sub_S _)
      let K : Set X := (⋃ t, V t)ᶜ
      have hx₀_K : x₀ ∈ K := by
        simp only [K, Set.mem_compl_iff, Set.mem_iUnion, not_exists]
        intro t ht
        exact ((stAt (t + 1)).hP_disj t).le_bot
          ⟨constrAt_P_subset B hB_open (taskEnum m) x₀ hm_pos (Nat.zero_le _)
            (Finset.mem_singleton_self x₀), hV_sub_S t ht⟩
      have hdense_K : IsDenseInItself {x : X // x ∈ K} :=
        constrAt_isDenseInItself_K hdense hB_open hB_basis x₀ hm_pos
      have hK_ne : Nonempty {x : X // x ∈ K} := ⟨⟨x₀, hx₀_K⟩⟩
      have hC_ne : Nonempty {w : W // w ≤ r} := ⟨⟨r, le_rfl⟩⟩
      obtain ⟨f_K, hf_K⟩ := exists_dense_fibers_of_denseInItself_separable_metric
        {x : X // x ∈ K} hdense_K {w : W // w ≤ r}
      have hf_sub_ex : ∀ (t : ℕ) (ht : (V t).Nonempty),
          ∃ f_t : {x : X // x ∈ V t} → {w : W // rj (color t) ≤ w}, IsCpMorphism f_t := by
        intro t ht
        have hVt_ne : Nonempty {x : X // x ∈ V t} := ht.to_subtype
        exact ih (Nat.card {w : W // rj (color t) ≤ w}) (hcard ▸ hcard_lt (color t))
          {x : X // x ∈ V t} (hdense.of_isOpen (hV_open t))
          {w : W // rj (color t) ≤ w} rfl ⟨⟨rj (color t), le_rfl⟩, fun w ↦ w.2⟩
          (fun a a₁ a₂ ha₁ ha₂ ↦ hchain a.1 a₁.1 a₂.1 ha₁ ha₂)
      have hcolor_hit : ∀ (k : ℕ) (j : Fin m), (B k ∩ K).Nonempty →
          ∃ t : ℕ, (V t).Nonempty ∧ V t ⊆ B k ∧ color t = j := by
        intro k j ⟨x, hxBk, hxK⟩
        let t := k * (m + 2) + taskCode (m := m) (some (some j))
        have ht_eq : taskEnum m t = (k, some (some j)) := taskEnum_hit k (some (some j))
        have hO : (B (taskEnum m t).1 \ ((⋃ s < t, (stAt t).S s) ∪ (stAt t).P)).Nonempty := by
          rw [congrArg Prod.fst ht_eq]
          refine exists_mem_sdiff_iUnion_closed_union_finite hdense
            (fun s _ ↦ (stAt t).hS_closed s) (fun s₁ _ s₂ _ hne ↦ (stAt t).hS_disj hne)
            (stAt t).P.finite_toSet (hB_open k) hxBk (fun s hs hxs ↦ ?_)
          rw [← (stAt t).hV_eq s, constrAt_V_eq_of_lt B hB_open (taskEnum m) x₀ hm_pos hs] at hxs
          exact hxK (Set.mem_iUnion.mpr ⟨s, hxs⟩)
        obtain ⟨hVne, hVsub, hcol⟩ := stepConstrState_some_some_mem B hB_open (taskEnum m) t
          (stAt t) j (congrArg Prod.snd ht_eq) hO
        rw [congrArg Prod.fst ht_eq] at hVsub
        exact ⟨t, hVne, hVsub, hcol⟩
      exact glued_isCpMorphism B hB_basis V hV_open hV_disj color rj r hr hr_cov K rfl x₀
        hx₀_K hcolor_hit f_K hf_K (fun t ht ↦ (hf_sub_ex t ht).choose)
        (fun t ht ↦ (hf_sub_ex t ht).choose_spec)
    · push Not at hM
      have hW_ne : Nonempty W := ⟨r⟩
      obtain ⟨g, hg⟩ := exists_dense_fibers_of_denseInItself_separable_metric X hdense W
      refine ⟨g, fun a ↦ ?_, fun a ↦ ?_⟩
      · obtain ⟨x, hx⟩ := (hg a).nonempty
        exact ⟨x, hx⟩
      · rw [(hg a).closure_eq]
        ext x
        simp only [Set.mem_univ, Set.mem_preimage, Set.mem_Iic, true_iff]
        exact (hM (g x)).trans (hr a)

/-- If $X$ is a nonempty dense-in-itself separable metric space and $W$ is a finite quasitree
(a finite rooted preorder in which every principal downset is a chain), then there exists a
cp-morphism $f : X \to W$. -/
theorem exists_isCpMorphism_of_denseInItself_separable_metric
    (X : Type*) [MetricSpace X] [Nonempty X] [TopologicalSpace.SeparableSpace X]
    (hdense : IsDenseInItself X)
    (W : Type*) [Preorder W] [Finite W]
    (hroot : ∃ r : W, ∀ x : W, r ≤ x)
    (hchain : ∀ a x y : W, x ≤ a → y ≤ a → x ≤ y ∨ y ≤ x) :
    ∃ f : X → W, IsCpMorphism f :=
  exists_isCpMorphism_card (Nat.card W) X hdense W rfl hroot hchain

/-- If $X$ is a connected dense-in-itself separable metric space and $W$ is a finite quasitree,
then there exists a cp-morphism $f : X \to W$. -/
theorem exists_isCpMorphism_of_connected_denseInItself_separable_metric
    (X : Type*) [MetricSpace X] [ConnectedSpace X] [TopologicalSpace.SeparableSpace X]
    (hdense : IsDenseInItself X)
    (W : Type*) [Preorder W] [Finite W]
    (hroot : ∃ r : W, ∀ x : W, r ≤ x)
    (hchain : ∀ a x y : W, x ≤ a → y ≤ a → x ≤ y ∨ y ≤ x) :
    ∃ f : X → W, IsCpMorphism f :=
  exists_isCpMorphism_of_denseInItself_separable_metric X hdense W hroot hchain

end ShehtmanLemma16

end MetricModalLogic
