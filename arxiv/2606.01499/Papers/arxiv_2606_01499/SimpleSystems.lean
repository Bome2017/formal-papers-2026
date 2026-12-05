module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ethan Akin, "Realizing Arbitrary Depth",
   arXiv:2606.01499v2, https://arxiv.org/abs/2606.01499v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_01499.DepthBase

import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Simple and Totally Simple Dynamical Systems

This module develops simple and totally simple systems from Section 4 of Ethan Akin,
*Realizing Arbitrary Depth* (`arXiv:2606.01499v2`), together with subspace restriction and
topological conjugacy bridges for the Birkhoff and Cantor--Bendixson step operators:

1. `IsSimple`: countable systems with a fixed point $e$ as unique recurrent point and every
   non-isolated point lying in the $\omega$-limit set of some isolated point; chain transitivity,
   absence of isolated periodic points in the nontrivial case, coincidence of one-step Birkhoff
   operators (`eq3.03` and `eq0.02`), and conjugacy invariance.
2. Subspace bridges for $\omega$-limit sets, $\alpha$-limit sets, `blStep`, `blPMStep`, `nwStep`,
   and `cbStep` under closed invariant restrictions `restrictHomeo`, plus conjugacy of `blStep`,
   `transfiniteBL`, and `depthBL`.
3. `IsTotallySimple`: systems remaining simple at every stage `transfiniteBL f α`, coincidence of
   all three Birkhoff hierarchies everywhere (`transfiniteBL = transfiniteBLPM = transfiniteBN`)
   and with `transfiniteCB` up to `depthBL f`, arrival at $\{e\} = \Xi(f)$ at `depthBL f`, and
   the depth identities $\theta_{\mathrm{BL}} = \theta_{\mathrm{BL}\pm} = \theta_{\mathrm{BN}}$ and
   $\theta_{\mathrm{CB}} = \theta_{\mathrm{BL}} + 1$.

## Main declarations

- `IsSimple`, `IsSimple.isChainTransitive`, `IsSimple.not_isOpen_singleton_base_of_nontrivial`,
  `IsSimple.no_isolated_periodicPts_of_nontrivial`, `IsSimple.blStep_eq_blPMStep_eq_nwStep`,
  `IsSimple.blStep_eq_cbStep_of_nontrivial`, `IsSimple.of_homeomorph_conj`.
- `image_val_omegaLimitSet_restrictHomeo`, `image_val_blStep_image`,
  `image_val_blStep_restrictHomeo`, `image_val_blPMStep_restrictHomeo`,
  `image_val_nwStep_restrictHomeo`, `image_val_cbStep_univ`, `blStep_conj`,
  `transfiniteBL_conj`, `depthBL_conj`.
- `IsTotallySimple`, `IsTotallySimple.transfiniteBL_eq`,
  `IsTotallySimple.transfiniteBL_eq_transfiniteCB`, `IsTotallySimple.transfiniteBL_depthBL`,
  `IsTotallySimple.depth_eqs`, `IsTotallySimple.of_homeomorph_conj`.

## Source correspondence

Corresponds to `Arbitrary_Depth-2026-rev2.tex`:

- `def0.01`, `eq0.02`, `eq3.03`: `IsSimple`, `IsSimple.blStep_eq_blPMStep_eq_nwStep`,
  `IsSimple.blStep_eq_cbStep_of_nontrivial`.
- `df3.03`, `eq3.04`, `eq3.05`: `IsTotallySimple`, `IsTotallySimple.transfiniteBL_eq`,
  `IsTotallySimple.transfiniteBL_eq_transfiniteCB`, `IsTotallySimple.transfiniteBL_depthBL`,
  `IsTotallySimple.depth_eqs`.

-/

@[expose] public section

namespace Papers.arxiv_2606_01499

open Set Filter TopologicalSpace Ordinal
open scoped Topology

universe u

section SimpleSystems

/-- A homeomorphism $f : X \simeqₜ X$ with basepoint $e \in X$ is a *simple system* when $X$ is
countable, $e$ is the unique recurrent point (and a fixed point), and every non-isolated point of
$X$ is an $\omega$-limit point of some isolated point. -/
def IsSimple {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (e : X) : Prop :=
  Countable X ∧ f e = e ∧ Dynamics.recurrentSet f = {e} ∧
    ∀ x : X, ¬ IsOpen ({x} : Set X) → ∃ y : X, IsOpen ({y} : Set X) ∧ x ∈ omegaLimitSet f y

/-- Definitional unfolding of `IsSimple`. -/
lemma isSimple_def {X : Type*} [TopologicalSpace X] (f : X ≃ₜ X) (e : X) :
    IsSimple f e =
      (Countable X ∧ f e = e ∧ Dynamics.recurrentSet f = {e} ∧
        ∀ x : X, ¬ IsOpen ({x} : Set X) → ∃ y : X, IsOpen ({y} : Set X) ∧ x ∈ omegaLimitSet f y) :=
  rfl

/-- Simp characterization of `IsSimple`. -/
@[simp, grind =]
lemma isSimple_iff {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {e : X} :
    IsSimple f e ↔
      Countable X ∧ f e = e ∧ Dynamics.recurrentSet f = {e} ∧
        ∀ x : X, ¬ IsOpen ({x} : Set X) → ∃ y : X, IsOpen ({y} : Set X) ∧ x ∈ omegaLimitSet f y :=
  Iff.rfl

/-- Countability of the state space of a simple system. -/
lemma IsSimple.countable {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {e : X}
    (hf : IsSimple f e) : Countable X :=
  hf.1

/-- Basepoint fixation in a simple system. -/
lemma IsSimple.fix_base {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {e : X}
    (hf : IsSimple f e) : f e = e :=
  hf.2.1

/-- Unique recurrent point in a simple system. -/
lemma IsSimple.recurrentSet_eq {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {e : X}
    (hf : IsSimple f e) : Dynamics.recurrentSet f = {e} :=
  hf.2.2.1

/-- Every non-isolated point of a simple system belongs to the $\omega$-limit set of some
isolated point. -/
lemma IsSimple.exists_isolated_mem_omegaLimitSet {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X}
    {e : X} (hf : IsSimple f e) {x : X} (hx : ¬ IsOpen ({x} : Set X)) :
    ∃ y : X, IsOpen ({y} : Set X) ∧ x ∈ omegaLimitSet f y :=
  hf.2.2.2 x hx

/-- Every simple system on a compact Hausdorff space is chain transitive. -/
theorem IsSimple.isChainTransitive {X : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    {f : X ≃ₜ X} {e : X} (hf : IsSimple f e) : IsChainTransitive f :=
  isChainTransitive_of_unique_fixed_recurrent hf.recurrentSet_eq

/-- Every trivial (singleton) system is simple. -/
theorem isSimple_of_subsingleton {X : Type*} [TopologicalSpace X] [Subsingleton X]
    (f : X ≃ₜ X) (e : X) : IsSimple f e := by
  refine ⟨inferInstance, Subsingleton.elim (f e) e, ?_, fun x hx ↦ ?_⟩
  · ext y
    simp only [Dynamics.mem_recurrentSet_iff, mem_singleton_iff]
    rw [Subsingleton.elim y e]
    refine ⟨fun _ ↦ rfl, fun _ ↦ ?_⟩
    exact Dynamics.uniformlyRecurrentSet_subset_recurrentSet f
      (Dynamics.periodicPts_subset_uniformlyRecurrentSet f ⟨1, Nat.one_pos, Subsingleton.elim _ _⟩)
  · exfalso
    apply hx
    have huniv : ({x} : Set X) = Set.univ :=
      Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y x
    exact huniv ▸ isOpen_univ

/-- In any nontrivial simple system on a compact space, the basepoint $e$ is not isolated. -/
theorem IsSimple.not_isOpen_singleton_base_of_nontrivial {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nontrivial X] {f : X ≃ₜ X} {e : X} (hf : IsSimple f e) :
    ¬ IsOpen ({e} : Set X) := by
  intro he_open
  rcases exists_ne e with ⟨x, hxe⟩
  let K := omegaLimitSet f x
  have hKcl : IsClosed K := isClosed_omegaLimitSet f x
  have hKne : K.Nonempty := nonempty_omegaLimitSet f x
  have hKinv : MapsTo f K K := mapsTo_omegaLimitSet f.continuous x
  let _ : CompactSpace K := isCompact_iff_compactSpace.mp hKcl.isCompact
  let _ : Nonempty K := hKne.to_subtype
  rcases exists_isRecurrentPt (f.continuous.restrict hKinv) with ⟨z, hz⟩
  have hz_rec : z.1 ∈ Dynamics.recurrentSet f := by
    rw [Dynamics.isRecurrentPt_iff_forall_nhds] at hz
    rw [Dynamics.mem_recurrentSet_iff, Dynamics.isRecurrentPt_iff_forall_nhds]
    intro U hU M
    have hUK : Subtype.val ⁻¹' U ∈ 𝓝 z := by
      rw [nhds_induced]; exact Filter.preimage_mem_comap hU
    rcases hz (Subtype.val ⁻¹' U) hUK M with ⟨n, hnM, hfn⟩
    refine ⟨n, hnM, ?_⟩
    have hval : ∀ (m : ℕ) (w : K), ((hKinv.restrict f K K)^[m] w : X) = f^[m] w.1 := by
      intro m
      induction m with
      | zero => intro w; rfl
      | succ m ih =>
        intro w
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', MapsTo.val_restrict_apply,
          ih]
    rwa [← hval n z]
  rw [hf.recurrentSet_eq, mem_singleton_iff] at hz_rec
  have he_omega : e ∈ omegaLimitSet f x := hz_rec ▸ z.2
  rcases mem_omegaLimitSet_iff_isOpen.mp he_omega {e} he_open (mem_singleton e) 1 with
    ⟨n, _, hfn⟩
  rw [mem_singleton_iff] at hfn
  exact hxe ((f.injective.iterate n) (hfn.trans (Function.IsFixedPt.iterate hf.fix_base n).symm))

/-- A nontrivial simple system on a compact space contains no isolated periodic points. -/
theorem IsSimple.no_isolated_periodicPts_of_nontrivial {X : Type*} [TopologicalSpace X]
    [CompactSpace X] [Nontrivial X] {f : X ≃ₜ X} {e : X} (hf : IsSimple f e) :
    ∀ x : X, IsOpen ({x} : Set X) → x ∉ Function.periodicPts f := by
  intro x hx_open hx_per
  have hx_rec : x ∈ Dynamics.recurrentSet f :=
    Dynamics.uniformlyRecurrentSet_subset_recurrentSet f
      (Dynamics.periodicPts_subset_uniformlyRecurrentSet f hx_per)
  rw [hf.recurrentSet_eq, mem_singleton_iff] at hx_rec
  subst hx_rec
  exact hf.not_isOpen_singleton_base_of_nontrivial hx_open

/-- In any simple system, `cbStep Set.univ ⊆ blStep f Set.univ`. -/
theorem IsSimple.cbStep_univ_subset_blStep_univ {X : Type*} [TopologicalSpace X]
    {f : X ≃ₜ X} {e : X} (hf : IsSimple f e) :
    cbStep (Set.univ : Set X) ⊆ blStep f Set.univ := by
  intro x hx
  rw [mem_cbStep_univ_iff_not_isolated] at hx
  rcases hf.exists_isolated_mem_omegaLimitSet hx with ⟨y, _, hxy⟩
  rw [blStep_univ]
  exact subset_closure (mem_iUnion.mpr ⟨y, hxy⟩)

/-- For any simple system on a compact space,
$z_{\mathrm{BL}}(X) = z_{\mathrm{BL}\pm}(X) = z_{\mathrm{BN}}(X)$. -/
theorem IsSimple.blStep_eq_blPMStep_eq_nwStep {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {f : X ≃ₜ X} {e : X} (hf : IsSimple f e) :
    blStep f Set.univ = blPMStep f Set.univ ∧ blPMStep f Set.univ = nwStep f Set.univ := by
  by_cases hnt : Nontrivial X
  · have hchain := xiCenter_subset_chain_of_no_isolated_periodicPts
      (hf.no_isolated_periodicPts_of_nontrivial)
    have hcb : cbStep (Set.univ : Set X) ⊆ blStep f Set.univ := hf.cbStep_univ_subset_blStep_univ
    rw [← nwStep_univ f] at hchain
    have h1 : blStep f Set.univ = blPMStep f Set.univ :=
      Subset.antisymm hchain.2.1 (hchain.2.2.1.trans (hchain.2.2.2.trans hcb))
    have h2 : blPMStep f Set.univ = nwStep f Set.univ :=
      Subset.antisymm hchain.2.2.1 (hchain.2.2.2.trans (hcb.trans hchain.2.1))
    exact ⟨h1, h2⟩
  · rw [not_nontrivial_iff_subsingleton] at hnt
    have huniv : ∀ S : Set X, e ∈ S → S = Set.univ := fun S heS ↦
      Set.eq_univ_iff_forall.mpr fun y ↦ Subsingleton.elim y e ▸ heS
    have he_rec : e ∈ Dynamics.recurrentSet f := hf.recurrentSet_eq ▸ mem_singleton e
    have hbl : blStep f Set.univ = Set.univ :=
      huniv _ ⟨mem_univ e, subset_closure (mem_iUnion₂.mpr ⟨e, mem_univ e, he_rec⟩)⟩
    have hblpm : blPMStep f Set.univ = Set.univ :=
      huniv _ ⟨mem_univ e, subset_closure (mem_iUnion₂.mpr ⟨e, mem_univ e, Or.inr he_rec⟩)⟩
    have hnw : nwStep f Set.univ = Set.univ :=
      huniv _ (by
        rw [nwStep_univ]
        exact Dynamics.recurrentSet_subset_nonwanderingSet f he_rec)
    rw [hbl, hblpm, hnw]
    exact ⟨rfl, rfl⟩

/-- For any nontrivial simple system on a compact space,
$z_{\mathrm{BL}}(X) = z_{\mathrm{CB}}(X)$. -/
theorem IsSimple.blStep_eq_cbStep_of_nontrivial {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [Nontrivial X] {f : X ≃ₜ X} {e : X} (hf : IsSimple f e) :
    blStep f Set.univ = cbStep (Set.univ : Set X) := by
  have hchain := xiCenter_subset_chain_of_no_isolated_periodicPts
    (hf.no_isolated_periodicPts_of_nontrivial)
  exact Subset.antisymm (hchain.2.1.trans (hchain.2.2.1.trans hchain.2.2.2))
    hf.cbStep_univ_subset_blStep_univ

private lemma omegaLimitSet_conj_aux {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    (φ : A ≃ₜ B) (g₁ : A ≃ₜ A) (g₂ : B ≃ₜ B) (hφ : ∀ a, φ (g₁ a) = g₂ (φ a)) (a : A) :
    omegaLimitSet g₁ a = φ ⁻¹' omegaLimitSet g₂ (φ a) := by
  have hiter : ∀ (n : ℕ) (x : A), φ (g₁^[n] x) = g₂^[n] (φ x) := fun n x ↦ by
    induction n generalizing x with
    | zero => rfl
    | succ n ih => rw [Function.iterate_succ_apply, ih, hφ, ← Function.iterate_succ_apply]
  ext x
  rw [mem_preimage, mem_omegaLimitSet_iff_isOpen, mem_omegaLimitSet_iff_isOpen]
  constructor
  · intro hx V hVo hφxV N
    rcases hx (φ ⁻¹' V) (hVo.preimage φ.continuous) hφxV N with ⟨n, hn, hgn⟩
    exact ⟨n, hn, by simpa only [mem_preimage, hiter] using hgn⟩
  · intro hx U hUo hxU N
    have hx' : φ.symm (φ x) ∈ U := by simpa only [φ.symm_apply_apply] using hxU
    rcases hx (φ.symm ⁻¹' U) (hUo.preimage φ.symm.continuous) hx' N with ⟨n, hn, hgn⟩
    refine ⟨n, hn, ?_⟩
    rw [mem_preimage, ← hiter, φ.symm_apply_apply] at hgn
    exact hgn

/-- Topological conjugacy preserves `IsSimple`. -/
theorem IsSimple.of_homeomorph_conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} (φ : X ≃ₜ Y) (hφ : ∀ x : X, φ (f x) = g (φ x)) {e : X}
    (hf : IsSimple f e) : IsSimple g (φ e) := by
  have hcount : Countable Y := by
    have _ : Countable X := hf.countable
    exact φ.symm.injective.countable
  refine ⟨hcount, by rw [← hφ e, hf.fix_base], ?_, fun y hy_not ↦ ?_⟩
  · ext z
    obtain ⟨x, rfl⟩ := φ.surjective z
    rw [Dynamics.mem_recurrentSet_iff, isRecurrentPt_iff_mem_omegaLimitSet, mem_singleton_iff,
      φ.injective.eq_iff]
    have hmem := Set.ext_iff.mp (omegaLimitSet_conj_aux φ f g hφ x) x
    rw [mem_preimage] at hmem
    rw [← hmem]
    have hrec := Set.ext_iff.mp hf.recurrentSet_eq x
    simpa only [Dynamics.mem_recurrentSet_iff, isRecurrentPt_iff_mem_omegaLimitSet,
      mem_singleton_iff] using hrec
  · obtain ⟨x, rfl⟩ := φ.surjective y
    have hx_not : ¬ IsOpen ({x} : Set X) := by
      intro hopen
      apply hy_not
      have himg : φ '' ({x} : Set X) = {φ x} := by simp
      rw [← himg]
      exact φ.isOpenMap _ hopen
    rcases hf.exists_isolated_mem_omegaLimitSet hx_not with ⟨z, hz_open, hxz⟩
    refine ⟨φ z, ?_, ?_⟩
    · have himg : φ '' ({z} : Set X) = {φ z} := by simp
      rw [← himg]
      exact φ.isOpenMap _ hz_open
    · rw [omegaLimitSet_conj_aux φ f g hφ z] at hxz
      exact hxz

/-- Equivalence of `IsSimple` under topological conjugacy. -/
theorem isSimple_iff_of_homeomorph_conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} (φ : X ≃ₜ Y) (hφ : ∀ x : X, φ (f x) = g (φ x)) (e : X) :
    IsSimple f e ↔ IsSimple g (φ e) := by
  refine ⟨IsSimple.of_homeomorph_conj φ hφ, fun hg ↦ ?_⟩
  have hφ_symm : ∀ y : Y, φ.symm (g y) = f (φ.symm y) := fun y ↦ by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply]
  simpa only [φ.symm_apply_apply] using hg.of_homeomorph_conj φ.symm hφ_symm

end SimpleSystems

section SubspaceBridges

/-- Image of `omegaLimitSet (restrictHomeo f hS.2) x` under `Subtype.val` equals
`omegaLimitSet f x.1` for a closed $f$-invariant subset $S$. -/
theorem image_val_omegaLimitSet_restrictHomeo {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X}
    {S : Set X} (hS : IsClosedInvariant f S) (x : S) :
    (Subtype.val : S → X) '' omegaLimitSet (restrictHomeo f hS.2) x = omegaLimitSet f x.1 := by
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [mem_omegaLimitSet_iff_isOpen] at hz ⊢
    intro U hUo hzU N
    rcases hz (Subtype.val ⁻¹' U) (hUo.preimage continuous_subtype_val) hzU N with ⟨n, hn, hfn⟩
    exact ⟨n, hn, by simpa only [mem_preimage, coe_restrictHomeo_iterate] using hfn⟩
  · intro hy
    have hyS : y ∈ S := by
      have horb : {w | ∃ n ≥ 0, f^[n] x.1 = w} ⊆ S := by
        rintro _ ⟨n, _, rfl⟩
        have hmaps : MapsTo f S S := fun _ hw ↦ hS.2.subset (mem_image_of_mem f hw)
        exact hmaps.iterate n x.2
      exact hS.1.closure_eq ▸
        closure_mono horb (mem_iInter.mp (omegaLimitSet_eq_iInter f x.1 ▸ hy) 0)
    refine ⟨⟨y, hyS⟩, ?_, rfl⟩
    rw [mem_omegaLimitSet_iff_isOpen] at hy ⊢
    intro V hVo hyV N
    rcases isOpen_induced_iff.mp hVo with ⟨U, hUo, hUV⟩
    have hyU : y ∈ U := by
      change (⟨y, hyS⟩ : S) ∈ Subtype.val ⁻¹' U
      rwa [hUV]
    rcases hy U hUo hyU N with ⟨n, hn, hfn⟩
    refine ⟨n, hn, ?_⟩
    rw [← hUV, mem_preimage, coe_restrictHomeo_iterate]
    exact hfn

/-- Image of `alphaLimitSet (restrictHomeo f hS.2) x` under `Subtype.val` equals
`alphaLimitSet f x.1` for a closed $f$-invariant subset $S$. -/
theorem image_val_alphaLimitSet_restrictHomeo {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X}
    {S : Set X} (hS : IsClosedInvariant f S) (x : S) :
    (Subtype.val : S → X) '' alphaLimitSet (restrictHomeo f hS.2) x = alphaLimitSet f x.1 := by
  have hSsymm : IsClosedInvariant f.symm S := by
    refine ⟨hS.1, ?_⟩
    ext y
    constructor
    · rintro ⟨w, hw, rfl⟩; exact mapsTo_symm_of_image_eq f hS.2 hw
    · intro hy; exact ⟨f y, hS.2.subset (mem_image_of_mem f hy), f.symm_apply_apply y⟩
  have heq : (restrictHomeo f hS.2).symm = restrictHomeo f.symm hSsymm.2 := by
    ext z; rfl
  rw [alphaLimitSet_def, heq]
  exact image_val_omegaLimitSet_restrictHomeo hSsymm x

/-- Image of `blStep (restrictHomeo f hS.2) U` under `Subtype.val` equals
`blStep f (Subtype.val '' U)` for any subset $U \subseteq S$ of a closed $f$-invariant $S$. -/
theorem image_val_blStep_image {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {S : Set X}
    (hS : IsClosedInvariant f S) (U : Set S) :
    (Subtype.val : S → X) '' blStep (restrictHomeo f hS.2) U = blStep f (Subtype.val '' U) := by
  rw [blStep_def, blStep_def, Set.image_inter Subtype.val_injective]
  have hcl_img :
      (Subtype.val : S → X) '' closure (⋃ x ∈ U, omegaLimitSet (restrictHomeo f hS.2) x) =
      closure ((Subtype.val : S → X) '' (⋃ x ∈ U, omegaLimitSet (restrictHomeo f hS.2) x)) := by
    refine Subset.antisymm (image_closure_subset_closure_image continuous_subtype_val) ?_
    refine closure_minimal (image_mono subset_closure) ?_
    exact hS.1.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
  have hu_img :
      (Subtype.val : S → X) '' (⋃ x ∈ U, omegaLimitSet (restrictHomeo f hS.2) x) =
      ⋃ x ∈ (Subtype.val : S → X) '' U, omegaLimitSet f x := by
    ext y
    simp only [mem_image, mem_iUnion, exists_prop]
    constructor
    · rintro ⟨z, ⟨x, hxU, hzx⟩, rfl⟩
      refine ⟨x.1, ⟨x, hxU, rfl⟩, ?_⟩
      rw [← image_val_omegaLimitSet_restrictHomeo hS x]
      exact mem_image_of_mem Subtype.val hzx
    · rintro ⟨_, ⟨x, hxU, rfl⟩, hy⟩
      rw [← image_val_omegaLimitSet_restrictHomeo hS x] at hy
      rcases hy with ⟨z, hzx, rfl⟩
      exact ⟨z, ⟨x, hxU, hzx⟩, rfl⟩
  rw [hcl_img, hu_img]

/-- Image of `blStep (restrictHomeo f hS.2) Set.univ` under `Subtype.val` equals `blStep f S`
for a closed $f$-invariant subset $S$. -/
theorem image_val_blStep_restrictHomeo {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {S : Set X}
    (hS : IsClosedInvariant f S) :
    (Subtype.val : S → X) '' blStep (restrictHomeo f hS.2) Set.univ = blStep f S := by
  simpa only [Set.image_univ, Subtype.range_coe] using image_val_blStep_image hS Set.univ

/-- Image of `blPMStep (restrictHomeo f hS.2) Set.univ` under `Subtype.val` equals `blPMStep f S`
for a closed $f$-invariant subset $S$. -/
theorem image_val_blPMStep_restrictHomeo {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {S : Set X}
    (hS : IsClosedInvariant f S) :
    (Subtype.val : S → X) '' blPMStep (restrictHomeo f hS.2) Set.univ = blPMStep f S := by
  rw [blPMStep_univ, blPMStep_def]
  have hcl_img : (Subtype.val : S → X) ''
      closure (⋃ x : S, alphaLimitSet (restrictHomeo f hS.2) x ∪
        omegaLimitSet (restrictHomeo f hS.2) x) =
      closure ((Subtype.val : S → X) ''
        (⋃ x : S, alphaLimitSet (restrictHomeo f hS.2) x ∪
          omegaLimitSet (restrictHomeo f hS.2) x)) := by
    refine Subset.antisymm (image_closure_subset_closure_image continuous_subtype_val) ?_
    refine closure_minimal (image_mono subset_closure) ?_
    exact hS.1.isClosedEmbedding_subtypeVal.isClosedMap _ isClosed_closure
  have hu_img : (Subtype.val : S → X) ''
      (⋃ x : S, alphaLimitSet (restrictHomeo f hS.2) x ∪
        omegaLimitSet (restrictHomeo f hS.2) x) =
      ⋃ x ∈ S, alphaLimitSet f x ∪ omegaLimitSet f x := by
    rw [image_iUnion]
    ext y
    simp only [mem_iUnion, image_union, image_val_alphaLimitSet_restrictHomeo hS,
      image_val_omegaLimitSet_restrictHomeo hS, Subtype.exists, exists_prop]
  rw [hcl_img, hu_img]
  refine Subset.antisymm (fun y hy ↦ ⟨?_, hy⟩) inter_subset_right
  have hsub : (⋃ x ∈ S, alphaLimitSet f x ∪ omegaLimitSet f x) ⊆ S := by
    rintro z hz
    rw [mem_iUnion₂] at hz
    rcases hz with ⟨x, hxS, hzx | hzx⟩
    · rw [← image_val_alphaLimitSet_restrictHomeo hS ⟨x, hxS⟩] at hzx
      rcases hzx with ⟨w, _, rfl⟩
      exact w.2
    · rw [← image_val_omegaLimitSet_restrictHomeo hS ⟨x, hxS⟩] at hzx
      rcases hzx with ⟨w, _, rfl⟩
      exact w.2
  exact hS.1.closure_eq ▸ closure_mono hsub hy

/-- Image of `nwStep (restrictHomeo f hS.2) Set.univ` under `Subtype.val` equals `nwStep f S`
for a closed $f$-invariant subset $S$. -/
theorem image_val_nwStep_restrictHomeo {X : Type*} [TopologicalSpace X] {f : X ≃ₜ X} {S : Set X}
    (hS : IsClosedInvariant f S) :
    (Subtype.val : S → X) '' nwStep (restrictHomeo f hS.2) Set.univ = nwStep f S := by
  have hmaps : MapsTo f S S := fun _ hx ↦ hS.2.subset (mem_image_of_mem f hx)
  rw [nwStep_univ, nwStep_def]
  have hpre : (Subtype.val : S → X) ⁻¹' Dynamics.restrictedNonwanderingSet f S =
      Dynamics.nonwanderingSet (restrictHomeo f hS.2) :=
    Dynamics.preimage_val_restrictedNonwanderingSet hmaps
  rw [← hpre, Set.image_preimage_eq_iff, Subtype.range_coe]
  exact Dynamics.restrictedNonwanderingSet_subset f S

/-- On a compact metrizable space $X$ with a homeomorphism $f : X \simeqₜ X$, the Birkhoff limit
hierarchy stabilizes at Birkhoff's center:
`transfiniteBL f (depthBL f) = Dynamics.birkhoffCenter f`. -/
theorem transfiniteBL_depthBL_eq_birkhoffCenter {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [MetrizableSpace X] (f : X ≃ₜ X) :
    transfiniteBL f (depthBL f) = Dynamics.birkhoffCenter f := by
  let A := transfiniteBL f (depthBL f)
  have hA : IsClosedInvariant f A := isClosedInvariant_transfiniteBL f (depthBL f)
  have hstab : blStep f A = A := by
    change blStep f (transfiniteSet (blStep f) (depthBL f)) =
      transfiniteSet (blStep f) (depthBL f)
    rw [← transfiniteSet_add_one (blStep f) (depthBL f)]
    exact transfiniteSet_add_one_ordinalDepth (blStep_subset f)
  have hbl_sub : blStep (restrictHomeo f hA.2) Set.univ = Set.univ := by
    apply Set.image_injective.mpr Subtype.coe_injective
    rw [Set.image_univ, Subtype.range_coe, image_val_blStep_restrictHomeo hA, hstab]
  let _ : CompactSpace A := isCompact_iff_compactSpace.mp hA.1.isCompact
  let _ : MetrizableSpace A := inferInstance
  have hcent : IsCentral (restrictHomeo f hA.2) :=
    (blStep_eq_univ_iff_isCentral (restrictHomeo f hA.2)).mp hbl_sub
  rw [isCentral_iff_dense_recurrentSet] at hcent
  have hrec_sub : (Subtype.val : A → X) '' Dynamics.recurrentSet (restrictHomeo f hA.2) ⊆
      Dynamics.recurrentSet f := by
    rintro _ ⟨⟨y, hyA⟩, hyrec, rfl⟩
    rw [Dynamics.mem_recurrentSet_iff, isRecurrentPt_iff_mem_omegaLimitSet,
      ← image_val_omegaLimitSet_restrictHomeo hA ⟨y, hyA⟩]
    exact ⟨⟨y, hyA⟩, isRecurrentPt_iff_mem_omegaLimitSet.mp hyrec, rfl⟩
  have hA_sub : A ⊆ Dynamics.birkhoffCenter f := by
    calc
      A = (Subtype.val : A → X) '' Set.univ := (Set.image_univ.trans Subtype.range_coe).symm
      _ = (Subtype.val : A → X) '' closure (Dynamics.recurrentSet (restrictHomeo f hA.2)) := by
            rw [hcent.closure_eq]
      _ ⊆ closure ((Subtype.val : A → X) '' Dynamics.recurrentSet (restrictHomeo f hA.2)) :=
            image_closure_subset_closure_image continuous_subtype_val
      _ ⊆ closure (Dynamics.recurrentSet f) := closure_mono hrec_sub
      _ = Dynamics.birkhoffCenter f := (Dynamics.birkhoffCenter_def f).symm
  exact Subset.antisymm hA_sub (birkhoffCenter_subset_transfiniteBL f (depthBL f))

/-- Image of `cbStep (Set.univ : Set S)` under `Subtype.val` equals `cbStep S`. -/
theorem image_val_cbStep_univ {X : Type*} [TopologicalSpace X] (S : Set X) :
    (Subtype.val : S → X) '' cbStep (Set.univ : Set S) = cbStep S := by
  ext x
  simp only [mem_image, Subtype.exists, exists_and_right, exists_eq_right]
  constructor
  · rintro ⟨hxS, hx⟩
    rw [mem_cbStep_univ_iff_not_isolated] at hx
    rw [cbStep_def, relDerivedSet_apply, mem_inter_iff, mem_derivedSet]
    refine ⟨?_, hxS⟩
    by_contra hnot
    apply hx
    rw [AccPt, Filter.neBot_iff, not_not, ← Filter.empty_mem_iff_bot,
      Filter.mem_inf_principal] at hnot
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hnot
    rcases hnot with ⟨W, hW, hWsub⟩
    rcases mem_nhds_iff.mp hW with ⟨U, hUW, hUo, hxU⟩
    rw [isOpen_induced_iff]
    refine ⟨U, hUo, ?_⟩
    ext ⟨z, hzS⟩
    simp only [mem_preimage, mem_singleton_iff, Subtype.mk.injEq]
    constructor
    · intro hzU
      by_contra hzne
      exact hWsub ⟨hUW hzU, hzne⟩ hzS
    · rintro rfl
      exact hxU
  · intro hx
    rw [cbStep_def, relDerivedSet_apply, mem_inter_iff, mem_derivedSet] at hx
    rcases hx with ⟨hacc, hxS⟩
    refine ⟨hxS, ?_⟩
    rw [mem_cbStep_univ_iff_not_isolated]
    intro hopen
    rw [isOpen_induced_iff] at hopen
    rcases hopen with ⟨U, hUo, hUeq⟩
    have hxU : x ∈ U := by
      have : (⟨x, hxS⟩ : S) ∈ Subtype.val ⁻¹' U := hUeq ▸ mem_singleton _
      exact this
    rw [AccPt, Filter.neBot_iff] at hacc
    apply hacc
    rw [← Filter.empty_mem_iff_bot]
    refine Filter.mem_inf_of_inter (s := U \ {x}) (t := S) ?_ (Filter.mem_principal_self S) ?_
    · rw [mem_nhdsWithin]
      exact ⟨U, hUo, hxU, Subset.rfl⟩
    · intro z ⟨⟨hzU, hzne⟩, hzS⟩
      have hz_sub : (⟨z, hzS⟩ : S) ∈ Subtype.val ⁻¹' U := hzU
      rw [hUeq, mem_singleton_iff] at hz_sub
      exact hzne (congrArg Subtype.val hz_sub)

/-- Conjugacy of `blStep` under a homeomorphism $\varphi : X \simeqₜ Y$. -/
theorem blStep_conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {f : X ≃ₜ X}
    {g : Y ≃ₜ Y} (φ : X ≃ₜ Y) (hφ : ∀ x : X, φ (f x) = g (φ x)) (S : Set X) :
    φ '' blStep f S = blStep g (φ '' S) := by
  rw [blStep_def, blStep_def, Set.image_inter φ.injective, φ.image_closure]
  congr 2
  ext y
  simp only [mem_image, mem_iUnion, exists_prop]
  constructor
  · rintro ⟨z, ⟨x, hxS, hzx⟩, rfl⟩
    refine ⟨φ x, ⟨x, hxS, rfl⟩, ?_⟩
    rw [omegaLimitSet_conj_aux φ f g hφ x] at hzx
    exact hzx
  · rintro ⟨_, ⟨x, hxS, rfl⟩, hy⟩
    refine ⟨φ.symm y, ⟨x, hxS, ?_⟩, φ.apply_symm_apply y⟩
    rw [omegaLimitSet_conj_aux φ f g hφ x, mem_preimage, φ.apply_symm_apply]
    exact hy

/-- Conjugacy of `transfiniteBL` under a homeomorphism $\varphi : X \simeqₜ Y$ in the same
universe. -/
theorem transfiniteBL_conj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X ≃ₜ X}
    {g : Y ≃ₜ Y} (φ : X ≃ₜ Y) (hφ : ∀ x : X, φ (f x) = g (φ x)) (α : Ordinal.{u}) :
    transfiniteBL g α = φ '' transfiniteBL f α := by
  induction α using Ordinal.limitRecOn with
  | zero =>
    rw [transfiniteBL_def, transfiniteBL_def, transfiniteSet_zero, transfiniteSet_zero,
      Set.image_univ, φ.surjective.range_eq]
  | add_one γ ih =>
    rw [transfiniteBL_def, transfiniteBL_def, transfiniteSet_add_one, transfiniteSet_add_one,
      ← transfiniteBL_def, ← transfiniteBL_def, ih]
    exact (blStep_conj φ hφ (transfiniteBL f γ)).symm
  | limit γ hγ ih =>
    rw [transfiniteBL_def, transfiniteBL_def, transfiniteSet_limit _ hγ,
      transfiniteSet_limit _ hγ]
    ext y
    obtain ⟨x, rfl⟩ := φ.surjective y
    simp only [mem_iInter, mem_image, φ.injective.eq_iff, exists_eq_right]
    refine forall₂_congr fun β hβ ↦ ?_
    rw [← transfiniteBL_def, ← transfiniteBL_def, ih β hβ]
    simp [φ.injective.eq_iff]

/-- Conjugacy invariance of `depthBL` under a homeomorphism $\varphi : X \simeqₜ Y$. -/
theorem depthBL_conj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : X ≃ₜ X}
    {g : Y ≃ₜ Y} (φ : X ≃ₜ Y) (hφ : ∀ x : X, φ (f x) = g (φ x)) :
    depthBL g = depthBL f := by
  simp only [depthBL_def, ordinalDepth_def]
  congr 1
  ext α
  simp only [Set.mem_ofPred_eq, ← transfiniteBL_def, transfiniteBL_conj φ hφ]
  exact (Set.image_injective.mpr φ.injective).eq_iff

end SubspaceBridges

section TotallySimpleSystems

/-- A dynamical system $(X, f)$ with basepoint $e$ is *totally simple* when it is simple and
every stage $(X_\alpha, f|_{X_\alpha})$ of its Birkhoff $\omega$-limit hierarchy is also simple. -/
def IsTotallySimple {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X) (e : X) : Prop :=
  IsSimple f e ∧
    ∀ α : Ordinal.{u}, ∃ h : IsClosedInvariant f (transfiniteBL f α),
      ∃ he : e ∈ transfiniteBL f α, IsSimple (restrictHomeo f h.2) ⟨e, he⟩

/-- Definitional unfolding of `IsTotallySimple`. -/
lemma isTotallySimple_def {X : Type u} [TopologicalSpace X] (f : X ≃ₜ X) (e : X) :
    IsTotallySimple f e =
      (IsSimple f e ∧
        ∀ α : Ordinal.{u}, ∃ h : IsClosedInvariant f (transfiniteBL f α),
          ∃ he : e ∈ transfiniteBL f α, IsSimple (restrictHomeo f h.2) ⟨e, he⟩) :=
  rfl

/-- Simp characterization of `IsTotallySimple`. -/
@[simp, grind =]
lemma isTotallySimple_iff {X : Type u} [TopologicalSpace X] {f : X ≃ₜ X} {e : X} :
    IsTotallySimple f e ↔
      IsSimple f e ∧
        ∀ α : Ordinal.{u}, ∃ h : IsClosedInvariant f (transfiniteBL f α),
          ∃ he : e ∈ transfiniteBL f α, IsSimple (restrictHomeo f h.2) ⟨e, he⟩ :=
  Iff.rfl

/-- Every totally simple system is simple. -/
lemma IsTotallySimple.isSimple {X : Type u} [TopologicalSpace X] {f : X ≃ₜ X} {e : X}
    (hf : IsTotallySimple f e) : IsSimple f e :=
  hf.1

/-- Basepoint belongs to every stage `transfiniteBL f α` whenever `f e = e`. -/
theorem mem_transfiniteBL_of_isFixedPt {X : Type u} [TopologicalSpace X] {f : X ≃ₜ X} {e : X}
    (he : f e = e) (α : Ordinal.{u}) : e ∈ transfiniteBL f α :=
  recurrentSet_subset_transfiniteBL f α
    (Dynamics.uniformlyRecurrentSet_subset_recurrentSet f
      (Dynamics.periodicPts_subset_uniformlyRecurrentSet f ⟨1, Nat.one_pos, he⟩))

/-- In a totally simple system, every stage `transfiniteBL f α` yields a simple restricted
system. -/
lemma IsTotallySimple.isSimple_restrict {X : Type u} [TopologicalSpace X] {f : X ≃ₜ X} {e : X}
    (hf : IsTotallySimple f e) (α : Ordinal.{u})
    (h : IsClosedInvariant f (transfiniteBL f α) := isClosedInvariant_transfiniteBL f α)
    (he : e ∈ transfiniteBL f α := mem_transfiniteBL_of_isFixedPt hf.isSimple.fix_base α) :
    IsSimple (restrictHomeo f h.2) ⟨e, he⟩ := by
  rcases hf.2 α with ⟨_, _, hsimp⟩
  exact hsimp

/-- Every trivial (singleton) system is totally simple. -/
theorem isTotallySimple_of_subsingleton {X : Type u} [TopologicalSpace X] [Subsingleton X]
    (f : X ≃ₜ X) (e : X) : IsTotallySimple f e := by
  refine ⟨isSimple_of_subsingleton f e, fun α ↦ ?_⟩
  exact ⟨isClosedInvariant_transfiniteBL f α,
    mem_transfiniteBL_of_isFixedPt (Subsingleton.elim _ _) α,
    isSimple_of_subsingleton _ _⟩

/-- For any totally simple system on a compact space, all three Birkhoff hierarchies
agree at every ordinal $\alpha$:
`transfiniteBL f α = transfiniteBLPM f α = transfiniteBN f α`. -/
theorem IsTotallySimple.transfiniteBL_eq {X : Type u} [TopologicalSpace X] [CompactSpace X]
    {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) (α : Ordinal.{u}) :
    transfiniteBL f α = transfiniteBLPM f α ∧ transfiniteBL f α = transfiniteBN f α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [transfiniteBL_def, transfiniteBLPM_def, transfiniteBN_def]
  | add_one γ ih =>
    rw [transfiniteBL_def, transfiniteBLPM_def, transfiniteBN_def, transfiniteSet_add_one,
      transfiniteSet_add_one, transfiniteSet_add_one, ← transfiniteBL_def, ← transfiniteBLPM_def,
      ← transfiniteBN_def, ← ih.1, ← ih.2]
    let S := transfiniteBL f γ
    have hS : IsClosedInvariant f S := isClosedInvariant_transfiniteBL f γ
    have heS : e ∈ S := mem_transfiniteBL_of_isFixedPt hf.isSimple.fix_base γ
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.1.isCompact
    have hsimp := hf.isSimple_restrict γ hS heS
    have heq := hsimp.blStep_eq_blPMStep_eq_nwStep
    have h1 : blStep f S = blPMStep f S := by
      rw [← image_val_blStep_restrictHomeo hS, ← image_val_blPMStep_restrictHomeo hS, heq.1]
    have h2 : blStep f S = nwStep f S := by
      rw [← image_val_blStep_restrictHomeo hS, ← image_val_nwStep_restrictHomeo hS, heq.1, heq.2]
    exact ⟨h1, h2⟩
  | limit γ hγ ih =>
    rw [transfiniteBL_def, transfiniteBLPM_def, transfiniteBN_def, transfiniteSet_limit _ hγ,
      transfiniteSet_limit _ hγ, transfiniteSet_limit _ hγ]
    refine ⟨iInter₂_congr fun β hβ ↦ (ih β hβ).1, iInter₂_congr fun β hβ ↦ (ih β hβ).2⟩

/-- In a totally simple system on a compact Hausdorff space, no nontrivial stage of
`transfiniteBL` can stabilize. -/
theorem IsSimple.blStep_ne_self_of_nontrivial {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {f : X ≃ₜ X} {S : Set X} (hS : IsClosedInvariant f S) {e : X} (heS : e ∈ S)
    (hnt : Nontrivial S) (hsimp : IsSimple (restrictHomeo f hS.2) ⟨e, heS⟩) :
    blStep f S ≠ S := by
  intro heq
  let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.1.isCompact
  have hbl : blStep (restrictHomeo f hS.2) Set.univ = Set.univ := by
    apply Set.image_injective.mpr Subtype.val_injective
    rw [image_val_blStep_restrictHomeo hS, heq, Set.image_univ, Subtype.range_coe]
  have hcb : cbStep (Set.univ : Set S) = Set.univ := by
    rw [← hsimp.blStep_eq_cbStep_of_nontrivial, hbl]
  have hno_iso : ∀ x : S, ¬ IsOpen ({x} : Set S) := fun x ↦ by
    rw [← mem_cbStep_univ_iff_not_isolated, hcb]
    exact mem_univ x
  have _ : Countable S := hsimp.countable
  have hcompl_open : ∀ y : S, IsOpen (({y} : Set S)ᶜ) := fun y ↦ isClosed_singleton.isOpen_compl
  have hcompl_dense : ∀ y : S, Dense (({y} : Set S)ᶜ) := fun y ↦
    (dense_compl_singleton_iff_not_open).mpr (hno_iso y)
  rcases (dense_iInter_of_isOpen hcompl_open hcompl_dense).nonempty with ⟨z, hz⟩
  rw [mem_iInter] at hz
  exact hz z (mem_singleton z)

/-- At `depthBL f`, a totally simple system reaches its Birkhoff center $\{e\}$, which equals
`xiCenter f`. -/
theorem IsTotallySimple.transfiniteBL_depthBL {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) :
    transfiniteBL f (depthBL f) = {e} ∧ xiCenter f = {e} := by
  have hxi : xiCenter f = {e} := by
    rw [xiCenter_def, Dynamics.birkhoffCenter_def, hf.isSimple.recurrentSet_eq,
      isClosed_singleton.closure_eq]
  refine ⟨?_, hxi⟩
  let S := transfiniteBL f (depthBL f)
  have hS : IsClosedInvariant f S := isClosedInvariant_transfiniteBL f (depthBL f)
  have heS : e ∈ S := mem_transfiniteBL_of_isFixedPt hf.isSimple.fix_base (depthBL f)
  by_cases hnt : Nontrivial S
  · exfalso
    have hstab : blStep f S = S := by
      change blStep f (transfiniteSet (blStep f) (depthBL f)) =
        transfiniteSet (blStep f) (depthBL f)
      rw [← transfiniteSet_add_one (blStep f) (depthBL f)]
      exact transfiniteSet_add_one_ordinalDepth (blStep_subset f)
    exact IsSimple.blStep_ne_self_of_nontrivial hS heS hnt (hf.isSimple_restrict (depthBL f) hS heS)
      hstab
  · rw [not_nontrivial_iff_subsingleton] at hnt
    ext x
    simp only [mem_singleton_iff]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ heS⟩
    exact congrArg Subtype.val (@Subsingleton.elim S hnt ⟨x, hx⟩ ⟨e, heS⟩)

/-- For $\alpha < \theta_{\mathrm{BL}}(X, f)$ in a totally simple system, `transfiniteBL f α` is
nontrivial. -/
theorem IsTotallySimple.nontrivial_transfiniteBL_of_lt {X : Type u} [TopologicalSpace X]
    {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) {α : Ordinal.{u}} (hα : α < depthBL f) :
    Nontrivial (transfiniteBL f α) := by
  have he : e ∈ transfiniteBL f α := mem_transfiniteBL_of_isFixedPt hf.isSimple.fix_base α
  have hne : transfiniteBL f (α + 1) ≠ transfiniteBL f α :=
    transfiniteSet_add_one_ne_of_lt_ordinalDepth (blStep_subset f) hα
  by_contra hnot
  rw [not_nontrivial_iff_subsingleton] at hnot
  have hsing : transfiniteBL f α = {e} := by
    ext x
    simp only [mem_singleton_iff]
    exact ⟨fun hx ↦ congrArg Subtype.val (@Subsingleton.elim _ hnot ⟨x, hx⟩ ⟨e, he⟩),
      fun hx ↦ hx ▸ he⟩
  have hfix : blStep f {e} = {e} := by
    refine Subset.antisymm (blStep_subset f {e}) (singleton_subset_iff.mpr ⟨mem_singleton e, ?_⟩)
    refine subset_closure (mem_iUnion₂.mpr ⟨e, mem_singleton e, ?_⟩)
    exact Dynamics.uniformlyRecurrentSet_subset_recurrentSet f
      (Dynamics.periodicPts_subset_uniformlyRecurrentSet f ⟨1, Nat.one_pos, hf.isSimple.fix_base⟩)
  apply hne
  rw [transfiniteBL_def, transfiniteSet_add_one, ← transfiniteBL_def, hsing, hfix]

/-- In a totally simple system on a compact space, `transfiniteBL f α = transfiniteCB X α`
for all $\alpha \le \theta_{\mathrm{BL}}(X, f)$. -/
theorem IsTotallySimple.transfiniteBL_eq_transfiniteCB {X : Type u} [TopologicalSpace X]
    [CompactSpace X] {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e)
    {α : Ordinal.{u}} (hα : α ≤ depthBL f) :
    transfiniteBL f α = transfiniteCB X α := by
  induction α using Ordinal.limitRecOn with
  | zero => simp [transfiniteBL_def, transfiniteCB_def]
  | add_one γ ih =>
    have hγ_lt : γ < depthBL f := lt_of_lt_of_le (Order.lt_succ γ) hα
    rw [transfiniteBL_def, transfiniteCB_def, transfiniteSet_add_one, transfiniteSet_add_one,
      ← transfiniteBL_def, ← transfiniteCB_def, ← ih hγ_lt.le]
    let S := transfiniteBL f γ
    have hS : IsClosedInvariant f S := isClosedInvariant_transfiniteBL f γ
    have heS : e ∈ S := mem_transfiniteBL_of_isFixedPt hf.isSimple.fix_base γ
    let _ : CompactSpace S := isCompact_iff_compactSpace.mp hS.1.isCompact
    have _ : Nontrivial S := hf.nontrivial_transfiniteBL_of_lt hγ_lt
    have hsimp := hf.isSimple_restrict γ hS heS
    rw [← image_val_blStep_restrictHomeo hS, ← image_val_cbStep_univ S,
      hsimp.blStep_eq_cbStep_of_nontrivial]
  | limit γ hγ ih =>
    rw [transfiniteBL_def, transfiniteCB_def, transfiniteSet_limit _ hγ,
      transfiniteSet_limit _ hγ]
    exact iInter₂_congr fun β hβ ↦ ih β hβ (hβ.le.trans hα)

/-- In a totally simple system on a compact Hausdorff space,
$\theta_{\mathrm{BL}} = \theta_{\mathrm{BL}\pm} = \theta_{\mathrm{BN}}$ and
$\theta_{\mathrm{CB}} = \theta_{\mathrm{BL}} + 1$. -/
theorem IsTotallySimple.depth_eqs {X : Type u} [TopologicalSpace X] [CompactSpace X]
    [T2Space X] {f : X ≃ₜ X} {e : X} (hf : IsTotallySimple f e) :
    depthBL f = depthBLPM f ∧ depthBL f = depthBN f ∧ depthCB X = depthBL f + 1 := by
  have hbl_eq : ∀ α : Ordinal.{u}, transfiniteBL f α = transfiniteBLPM f α := fun α ↦
    (hf.transfiniteBL_eq α).1
  have hbn_eq : ∀ α : Ordinal.{u}, transfiniteBL f α = transfiniteBN f α := fun α ↦
    (hf.transfiniteBL_eq α).2
  have h1 : depthBL f = depthBLPM f := by
    simp only [depthBL_def, depthBLPM_def, ordinalDepth_def]
    congr 1; ext α
    simp only [Set.mem_ofPred_eq, ← transfiniteBL_def, ← transfiniteBLPM_def, hbl_eq]
  have h2 : depthBL f = depthBN f := by
    simp only [depthBL_def, depthBN_def, ordinalDepth_def]
    congr 1; ext α
    simp only [Set.mem_ofPred_eq, ← transfiniteBL_def, ← transfiniteBN_def, hbn_eq]
  refine ⟨h1, h2, ?_⟩
  let θ := depthBL f
  have hcb_θ : transfiniteCB X θ = {e} :=
    (hf.transfiniteBL_eq_transfiniteCB le_rfl).symm.trans hf.transfiniteBL_depthBL.1
  have hcb_succ : transfiniteCB X (θ + 1) = ∅ := by
    rw [transfiniteCB_def, transfiniteSet_add_one, ← transfiniteCB_def, hcb_θ]
    ext x
    simp only [cbStep_def, relDerivedSet_apply, mem_inter_iff, mem_derivedSet, mem_singleton_iff,
      mem_empty_iff_false, iff_false, not_and]
    intro hacc hx
    subst hx
    rw [AccPt, Filter.neBot_iff] at hacc
    apply hacc
    rw [← Filter.empty_mem_iff_bot]
    refine Filter.mem_inf_of_inter (s := ({x} : Set X)ᶜ) (t := {x}) ?_
      (Filter.mem_principal_self {x}) (compl_inter_self {x}).subset
    rw [mem_nhdsWithin]
    exact ⟨Set.univ, isOpen_univ, mem_univ x, fun _ h ↦ h.2⟩
  have hcb_le : depthCB X ≤ θ + 1 := by
    rw [depthCB_def, ordinalDepth_le_iff (z := cbStep) (fun _ ↦ relDerivedSet_subset)]
    change transfiniteCB X (θ + 1 + 1) = transfiniteCB X (θ + 1)
    rw [transfiniteCB_def, transfiniteSet_add_one, ← transfiniteCB_def, hcb_succ]
    ext x; simp [cbStep_def]
  have hcb_ge : θ + 1 ≤ depthCB X := by
    by_contra hlt
    have hlt' : depthCB X ≤ θ := Order.lt_succ_iff.mp (not_le.mp hlt)
    have hstab : transfiniteCB X (depthCB X + 1) = transfiniteCB X (depthCB X) :=
      transfiniteSet_add_one_ordinalDepth (z := cbStep) (fun _ ↦ relDerivedSet_subset)
    rcases hlt'.eq_or_lt with heq | hlt_θ
    · rw [heq, hcb_succ, hcb_θ] at hstab
      exact singleton_ne_empty e hstab.symm
    · have heq1 : transfiniteCB X (depthCB X) = transfiniteBL f (depthCB X) :=
        (hf.transfiniteBL_eq_transfiniteCB hlt_θ.le).symm
      have heq2 : transfiniteCB X (depthCB X + 1) = transfiniteBL f (depthCB X + 1) :=
        (hf.transfiniteBL_eq_transfiniteCB (Order.add_one_le_of_lt hlt_θ)).symm
      rw [heq1, heq2] at hstab
      exact transfiniteSet_add_one_ne_of_lt_ordinalDepth (blStep_subset f) hlt_θ hstab
  exact le_antisymm hcb_le hcb_ge

/-- Topological conjugacy preserves `IsTotallySimple`. -/
theorem IsTotallySimple.of_homeomorph_conj {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X ≃ₜ X} {g : Y ≃ₜ Y} (φ : X ≃ₜ Y) (hφ : ∀ x : X, φ (f x) = g (φ x)) {e : X}
    (hf : IsTotallySimple f e) : IsTotallySimple g (φ e) := by
  refine ⟨hf.isSimple.of_homeomorph_conj φ hφ, fun α ↦ ?_⟩
  let A := transfiniteBL f α
  let B := transfiniteBL g α
  have hA : IsClosedInvariant f A := isClosedInvariant_transfiniteBL f α
  have hB : IsClosedInvariant g B := isClosedInvariant_transfiniteBL g α
  have hAB : B = φ '' A := transfiniteBL_conj φ hφ α
  have heA : e ∈ A := mem_transfiniteBL_of_isFixedPt hf.isSimple.fix_base α
  have heB : φ e ∈ B := hAB ▸ mem_image_of_mem φ heA
  have hinv_mem : ∀ y : B, φ.symm y.1 ∈ A := fun y ↦ by
    rcases hAB.subset y.2 with ⟨x, hxA, hxy⟩
    simpa [← hxy] using hxA
  let φA : A ≃ₜ B :=
    { toFun := fun x ↦ ⟨φ x.1, hAB ▸ mem_image_of_mem φ x.2⟩
      invFun := fun y ↦ ⟨φ.symm y.1, hinv_mem y⟩
      left_inv := fun x ↦ Subtype.ext (φ.symm_apply_apply x.1)
      right_inv := fun y ↦ Subtype.ext (φ.apply_symm_apply y.1)
      continuous_toFun := (φ.continuous.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (φ.symm.continuous.comp continuous_subtype_val).subtype_mk hinv_mem }
  have hφA : ∀ x : A, φA (restrictHomeo f hA.2 x) = restrictHomeo g hB.2 (φA x) := fun x ↦
    Subtype.ext (hφ x.1)
  exact ⟨hB, heB, (hf.isSimple_restrict α hA heA).of_homeomorph_conj φA hφA⟩

/-- Equivalence of `IsTotallySimple` under topological conjugacy. -/
theorem isTotallySimple_iff_of_homeomorph_conj {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] {f : X ≃ₜ X} {g : Y ≃ₜ Y} (φ : X ≃ₜ Y)
    (hφ : ∀ x : X, φ (f x) = g (φ x)) (e : X) :
    IsTotallySimple f e ↔ IsTotallySimple g (φ e) := by
  refine ⟨IsTotallySimple.of_homeomorph_conj φ hφ, fun hg ↦ ?_⟩
  have hφ_symm : ∀ y : Y, φ.symm (g y) = f (φ.symm y) := fun y ↦ by
    apply φ.injective
    rw [φ.apply_symm_apply, hφ, φ.apply_symm_apply]
  simpa only [φ.symm_apply_apply] using hg.of_homeomorph_conj φ.symm hφ_symm

end TotallySimpleSystems

end Papers.arxiv_2606_01499
