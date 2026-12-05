module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jose C. Martin, "Dynamics of self-maps in
   their primal topologies", arXiv:2601.15264, https://arxiv.org/abs/2601.15264. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.PeriodicPts.InjectiveFunctionalGraph
public import PaperLib.Dynamics.Topological.ChainRecurrence
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2601_15264.Alexandrov

/-!
# Primal Topology Dynamics

Formalizes Section 4 (`sec-prim`, lines 196–246 and 278–349) of José C. Martín,
*"Dynamics of self-maps in their primal topologies"* (`arXiv:2601.15264`), in Lean with standard
axioms.

## Main declarations

- **Topology & conjugacy**: `primalTopology`, `alexandrovDiscrete_primalTopology`,
  `isClosed_primalTopology_iff`, `closure_singleton_primalTopology`,
  `mem_nhdsKer_singleton_primalTopology`, `nhdsKer_trichotomy_primalTopology`,
  `primalQuasiUniformity`, `isCompatibleQuasiUniformity_primalQuasiUniformity`,
  `homeomorph_primalTopology_of_conj`, `primalTopology_restrict_eq_subtype`, `orbit_conj`,
  `nonwanderingSet_conj`, `omegaSet_conj`, `recurrentSet_conj`, `isMinimalSubset_conj`,
  `isMartinsTransitive_conj`, `isTopologicallyErgodic_conj`.
- **Periodicity, components & structure**: `isPeriodicPt_of_iterate_mem_nhdsKer_primalTopology`,
  `nonwanderingSet_primalTopology_eq_limitSet`, `isClopen_funcGraphComp_primalTopology`,
  `connectedComponent_primalTopology_eq_funcGraphComp`, `image_val_recurrentSet_restrict_eq_orbit`,
  `omegaSet_primalTopology_eq_orbit_of_mem_funcGraphComp`,
  `recurrentSet_primalTopology_eq_periodicPts`, `isMinimalSubset_primalTopology_iff`.
- **Ergodicity, mixing & `triRel`**: `isMartinsTransitive_primalTopology_iff`,
  `isMartinsTransitive_primalTopology_iff_exists_equiv_zmod`,
  `isTopologicallyErgodic_primalTopology_iff_surjective_nhdsKer_total`,
  `isTopologicallyErgodic_primalTopology_iff_orbit_union_preorbit`, `ZNegUnionFin`, `tailCycleMap`,
  `isTopologicallyErgodic_primalTopology_classification`,
  `isTopologicallyErgodic_iff_isStronglyMixing_primalTopology`, `triRel`,
  `funcGraphRel_iff_triRel_or_symm`, `proximalSet_primalQuasiUniformity_eq_triRel`,
  `triRel_inter_prod_eq_iff_exists_periodicPts`,
  `triRel_subset_proximalSet_of_isCompatibleQuasiUniformity`.

## Source correspondence

- Lines 64, 200–224 (`lem-1`, `the-4`): primal topology, `primalQuasiUniformity`, $\Omega(f)$.
- Lines 226–246 (`the-1`, `it-5`–`it-9a`): connected components, $\omega$-sets, minimality.
- Lines 279–325 (`lem-2`, `the-5`, classification, mixing): transitivity, ergodicity, mixing.
- Lines 327–348 (`it-13`, `it-14`, Corollary): proximal preorder `triRel` and compatibility.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_15264

open Set Function Filter
open scoped Topology

section PrimalTopologyAndBasicProperties

variable {X : Type*}

/-- The primal topology $\tau_f = \{A \subseteq X \mid f^{-1}(A) \subseteq A\}$ on $X$. -/
@[instance_reducible]
def primalTopology (f : X → X) : TopologicalSpace X where
  IsOpen A := f ⁻¹' A ⊆ A
  isOpen_univ := Set.subset_univ _
  isOpen_inter _ _ hs ht := by rw [Set.preimage_inter]; exact Set.inter_subset_inter hs ht
  isOpen_sUnion S hS := by
    rw [Set.preimage_sUnion]
    exact Set.iUnion₂_subset fun s hs ↦ (hS s hs).trans (Set.subset_sUnion_of_mem hs)

/-- A subset $A \subseteq X$ is open in `primalTopology` $f$ iff $f^{-1}(A) \subseteq A$. -/
lemma isOpen_primalTopology_iff {f : X → X} {A : Set X} :
    @IsOpen X (primalTopology f) A ↔ f ⁻¹' A ⊆ A := Iff.rfl

/-- If $A$ is open in `primalTopology` $f$ and $f^{[k]}(x) \in A$, then $x \in A$. -/
lemma mem_of_iterate_mem_of_isOpen_primalTopology {f : X → X} {A : Set X}
    (hA : @IsOpen X (primalTopology f) A) : ∀ {k : ℕ} {x : X}, f^[k] x ∈ A → x ∈ A := by
  intro k; induction k with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx; rw [Function.iterate_succ_apply] at hx
    exact (isOpen_primalTopology_iff.mp hA) (ih hx)

/-- The primal topology `primalTopology` $f$ is Alexandroff-discrete. -/
theorem alexandrovDiscrete_primalTopology (f : X → X) :
    @AlexandrovDiscrete X (primalTopology f) := by
  let : TopologicalSpace X := primalTopology f
  refine ⟨fun S hS ↦ ?_⟩; rw [isOpen_primalTopology_iff, Set.preimage_sInter]
  exact Set.subset_sInter fun s hs ↦ (Set.biInter_subset_of_mem hs).trans (hS s hs)

/-- A subset $A \subseteq X$ is closed in `primalTopology` $f$ iff $f(A) \subseteq A$. -/
theorem isClosed_primalTopology_iff {f : X → X} {A : Set X} :
    @IsClosed X (primalTopology f) A ↔ f '' A ⊆ A := by
  let : TopologicalSpace X := primalTopology f
  rw [← isOpen_compl_iff, isOpen_primalTopology_iff, Set.preimage_compl,
    Set.compl_subset_compl, Set.image_subset_iff]

/-- A subset $A \subseteq X$ is closed in `primalTopology` $f$ iff `Set.MapsTo` $f$ $A$ $A$. -/
theorem isClosed_primalTopology_iff_mapsTo {f : X → X} {A : Set X} :
    @IsClosed X (primalTopology f) A ↔ Set.MapsTo f A A :=
  isClosed_primalTopology_iff.trans Set.image_subset_iff

/-- In `primalTopology` $f$, the closure of $\{x\}$ equals the forward orbit $\mathcal{O}_f(x)$. -/
theorem closure_singleton_primalTopology (f : X → X) (x : X) :
    @closure X (primalTopology f) {x} = orbit f x := by
  let : TopologicalSpace X := primalTopology f
  refine Set.Subset.antisymm (closure_minimal (Set.singleton_subset_iff.mpr (mem_orbit_self f x))
      (isClosed_primalTopology_iff_mapsTo.mpr (orbit_mapsTo f x))) fun y hy ↦ ?_
  rw [mem_orbit_iff] at hy; rcases hy with ⟨k, rfl⟩
  induction k with
  | zero => exact subset_closure (Set.mem_singleton x)
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact isClosed_primalTopology_iff_mapsTo.mp isClosed_closure ih

/-- Every self-map $f : X \to X$ is continuous with respect to `primalTopology` $f$. -/
theorem continuous_self_primalTopology (f : X → X) :
    @Continuous X X (primalTopology f) (primalTopology f) f := by
  let : TopologicalSpace X := primalTopology f
  rw [continuous_def]; exact fun _ hU ↦ Set.preimage_mono (isOpen_primalTopology_iff.mp hU)

/-- In `primalTopology` $f$, $y \in \mathrm{nhdsKer}\;\{x\}$ iff $\exists k,\, f^{[k]}(y) = x$. -/
theorem mem_nhdsKer_singleton_primalTopology {f : X → X} {x y : X} :
    y ∈ @nhdsKer X (primalTopology f) {x} ↔ ∃ k : ℕ, f^[k] y = x := by
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f; constructor
  · intro hy; let U : Set X := {z : X | ∃ k : ℕ, f^[k] z = x}
    have hU : IsOpen U := by
      rw [isOpen_primalTopology_iff]; rintro z ⟨k, hk⟩
      exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩
    exact (nhdsKer_minimal (t := U) (Set.singleton_subset_iff.mpr ⟨0, rfl⟩) hU) hy
  · rintro ⟨k, rfl⟩
    exact mem_of_iterate_mem_of_isOpen_primalTopology isOpen_nhdsKer
      (subset_nhdsKer (Set.mem_singleton _))

/-- In `primalTopology` $f$, $\mathrm{nhdsKer}\;\{x\} = \{y \mid \exists k,\, f^{[k]}(y) = x\}$. -/
theorem nhdsKer_singleton_primalTopology (f : X → X) (x : X) :
    @nhdsKer X (primalTopology f) {x} = {y : X | ∃ k : ℕ, f^[k] y = x} := by
  ext y; exact mem_nhdsKer_singleton_primalTopology

/-- In `primalTopology` $f$, $\mathrm{nhdsKer}\;\{x\} \subseteq \mathrm{nhdsKer}\;\{y\}$ iff
$\exists k,\, f^{[k]}(x) = y$. -/
theorem nhdsKer_subset_iff_primalTopology {f : X → X} {x y : X} :
    @nhdsKer X (primalTopology f) {x} ⊆ @nhdsKer X (primalTopology f) {y} ↔
      ∃ k : ℕ, f^[k] x = y := by
  let : TopologicalSpace X := primalTopology f
  refine ⟨fun h ↦ mem_nhdsKer_singleton_primalTopology.mp
    (h (subset_nhdsKer (Set.mem_singleton x))), fun ⟨k, hk⟩ z hz ↦ ?_⟩
  rcases mem_nhdsKer_singleton_primalTopology.mp hz with ⟨m, rfl⟩
  exact mem_nhdsKer_singleton_primalTopology.mpr ⟨k + m, hk ▸ Function.iterate_add_apply f k m z⟩

/-- In `primalTopology` $f$, $\mathrm{nhdsKer}\;\{x\} \subseteq \mathrm{nhdsKer}\;\{y\}$ iff
$y \in \mathcal{O}_f(x)$. -/
theorem nhdsKer_subset_iff_mem_orbit_primalTopology {f : X → X} {x y : X} :
    @nhdsKer X (primalTopology f) {x} ⊆ @nhdsKer X (primalTopology f) {y} ↔ y ∈ orbit f x :=
  nhdsKer_subset_iff_primalTopology.trans mem_orbit_iff.symm

/-- Trichotomy for minimal open neighborhoods in `primalTopology` $f$. -/
theorem nhdsKer_trichotomy_primalTopology (f : X → X) (x y : X) :
    @nhdsKer X (primalTopology f) {x} ⊆ @nhdsKer X (primalTopology f) {y} ∨
      @nhdsKer X (primalTopology f) {y} ⊆ @nhdsKer X (primalTopology f) {x} ∨
      Disjoint (@nhdsKer X (primalTopology f) {x}) (@nhdsKer X (primalTopology f) {y}) := by
  let : TopologicalSpace X := primalTopology f
  by_cases hdisj : Disjoint (nhdsKer {x}) (nhdsKer {y}); · exact Or.inr (Or.inr hdisj)
  rw [Set.not_disjoint_iff] at hdisj; rcases hdisj with ⟨z, hzx, hzy⟩
  rcases mem_nhdsKer_singleton_primalTopology.mp hzx with ⟨a, rfl⟩
  rcases mem_nhdsKer_singleton_primalTopology.mp hzy with ⟨b, rfl⟩
  rcases le_total a b with hab | hba
  · exact Or.inl (nhdsKer_subset_iff_primalTopology.mpr
      ⟨b - a, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]⟩)
  · exact Or.inr (Or.inl (nhdsKer_subset_iff_primalTopology.mpr
      ⟨a - b, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hba]⟩))

/-- The finest compatible quasi-uniformity $\mathcal{U}_f$ on `primalTopology` $f$. -/
def primalQuasiUniformity (f : X → X) : Set (Set (X × X)) :=
  @QuasiUniformity.specializationQuasiUniformity X (primalTopology f)

/-- Definitional unfolding of `primalQuasiUniformity`. -/
lemma primalQuasiUniformity_def (f : X → X) :
    primalQuasiUniformity f =
      @QuasiUniformity.specializationQuasiUniformity X (primalTopology f) := rfl

/-- Membership characterization for `primalQuasiUniformity` $f$. -/
theorem mem_primalQuasiUniformity_iff {f : X → X} {U : Set (X × X)} :
    U ∈ primalQuasiUniformity f ↔ ∀ x y : X, (∃ k : ℕ, f^[k] y = x) → (x, y) ∈ U := by
  let : TopologicalSpace X := primalTopology f
  rw [primalQuasiUniformity_def, QuasiUniformity.mem_specializationQuasiUniformity,
    specializationEntourage_eq_nhdsKer]
  exact ⟨fun h x y hxy ↦ h (mem_nhdsKer_singleton_primalTopology.mpr hxy),
    fun h ⟨x, y⟩ hxy ↦ h x y (mem_nhdsKer_singleton_primalTopology.mp hxy)⟩

/-- `primalQuasiUniformity` $f$ is compatible with `primalTopology` $f$. -/
theorem isCompatibleQuasiUniformity_primalQuasiUniformity (f : X → X) :
    @QuasiUniformity.IsCompatibleQuasiUniformity X (primalTopology f) (primalQuasiUniformity f) :=
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f
  isCompatibleQuasiUniformity_specializationQuasiUniformity

end PrimalTopologyAndBasicProperties

section ConjugacyAndInvariantSubspace

variable {X Y : Type*}

/-- A bijection $e : X \simeq Y$ conjugating $f : X \to X$ to $g : Y \to Y$ is a homeomorphism
between $(X, \tau_f)$ and $(Y, \tau_g)$. -/
def homeomorph_primalTopology_of_conj {f : X → X} {g : Y → Y} (e : X ≃ Y)
    (hconj : ∀ x, e (f x) = g (e x)) : @Homeomorph X Y (primalTopology f) (primalTopology g) :=
  let : TopologicalSpace X := primalTopology f
  let : TopologicalSpace Y := primalTopology g
  { toEquiv := e
    continuous_toFun := continuous_def.mpr fun U hU x hx ↦
      (isOpen_primalTopology_iff.mp hU) (by change g (e x) ∈ U; rw [← hconj x]; exact hx)
    continuous_invFun := continuous_def.mpr fun U hU y hy ↦ by
      have hs : e.symm (g y) = f (e.symm y) :=
        e.symm_apply_eq.mpr (by rw [hconj, e.apply_symm_apply])
      exact (isOpen_primalTopology_iff.mp hU)
        (by change f (e.symm y) ∈ U; rw [← hs]; exact hy) }

@[simp]
lemma homeomorph_primalTopology_of_conj_apply {f : X → X} {g : Y → Y} (e : X ≃ Y)
    (hconj : ∀ x, e (f x) = g (e x)) (x : X) :
    @DFunLike.coe (@Homeomorph X Y (primalTopology f) (primalTopology g)) X (fun _ ↦ Y)
      (@EquivLike.toFunLike _ _ _ (@Homeomorph.instEquivLike X Y (primalTopology f)
        (primalTopology g))) (homeomorph_primalTopology_of_conj e hconj) x = e x := rfl

@[simp]
lemma homeomorph_primalTopology_of_conj_symm_apply {f : X → X} {g : Y → Y} (e : X ≃ Y)
    (hconj : ∀ x, e (f x) = g (e x)) (y : Y) :
    @DFunLike.coe (@Homeomorph Y X (primalTopology g) (primalTopology f)) Y (fun _ ↦ X)
      (@EquivLike.toFunLike _ _ _ (@Homeomorph.instEquivLike Y X (primalTopology g)
        (primalTopology f))) (@Homeomorph.symm X Y (primalTopology f) (primalTopology g)
          (homeomorph_primalTopology_of_conj e hconj)) y = e.symm y := rfl

/-- If $C \subseteq X$ is forward- and backward-invariant under $f$, the primal topology of $f|_C$
equals the subspace topology from $(X, \tau_f)$. -/
theorem primalTopology_restrict_eq_subtype {f : X → X} {C : Set X} (hCf : Set.MapsTo f C C)
    (hCb : f ⁻¹' C ⊆ C) :
    @primalTopology C (Set.MapsTo.restrict f C C hCf) =
      @instTopologicalSpaceSubtype X _ (primalTopology f) := by
  let : TopologicalSpace X := primalTopology f
  ext A; rw [@isOpen_induced_iff C X (primalTopology f)]; constructor
  · intro hA; refine ⟨Subtype.val '' A, ?_, Set.preimage_image_eq A Subtype.val_injective⟩
    rw [isOpen_primalTopology_iff]; rintro x ⟨a, haA, haeq⟩
    have hxC : x ∈ C := hCb (show f x ∈ C by rw [← haeq]; exact a.2)
    have hmem : Set.MapsTo.restrict f C C hCf ⟨x, hxC⟩ ∈ A := by
      rw [show Set.MapsTo.restrict f C C hCf ⟨x, hxC⟩ = a from Subtype.ext haeq.symm]; exact haA
    exact ⟨⟨x, hxC⟩, (isOpen_primalTopology_iff.mp hA) hmem, rfl⟩
  · rintro ⟨U, hU, rfl⟩; rw [isOpen_primalTopology_iff] at hU ⊢; exact fun _ hx ↦ hU hx

private lemma iterate_conj_apply {f : X → X} {g : Y → Y} (e : X → Y)
    (hconj : ∀ x, e (f x) = g (e x)) (k : ℕ) (x : X) :
    e (f^[k] x) = g^[k] (e x) := Function.Semiconj.iterate_right hconj k x

/-- Forward orbits are transported by an equivalence conjugating $f$ to $g$. -/
theorem orbit_equiv_conj {f : X → X} {g : Y → Y} (e : X ≃ Y) (hconj : ∀ x, e (f x) = g (e x))
    (x : X) : e '' orbit f x = orbit g (e x) := by
  ext y; obtain ⟨z, rfl⟩ := e.surjective y; simp only [e.injective.mem_set_image, mem_orbit_iff]
  exact exists_congr fun k ↦ by rw [← iterate_conj_apply e hconj k x]; exact e.injective.eq_iff.symm

/-- Periodic points are transported by an equivalence conjugating $f$ to $g$. -/
theorem periodicPts_equiv_conj {f : X → X} {g : Y → Y} (e : X ≃ Y)
    (hconj : ∀ x, e (f x) = g (e x)) : e '' Function.periodicPts f = Function.periodicPts g := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [e.injective.mem_set_image, Function.mem_periodicPts, Function.IsPeriodicPt,
    Function.IsFixedPt]
  exact exists_congr fun k ↦ and_congr_right fun _ ↦
    by rw [← iterate_conj_apply e hconj k x]; exact e.injective.eq_iff.symm

/-- Single-map preperiodic points are transported by an equivalence conjugating $f$ to $g$. -/
theorem singlePreperiodicSet_equiv_conj {f : X → X} {g : Y → Y} (e : X ≃ Y)
    (hconj : ∀ x, e (f x) = g (e x)) :
    e '' Dynamics.singlePreperiodicSet f = Dynamics.singlePreperiodicSet g := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [e.injective.mem_set_image, Dynamics.mem_singlePreperiodicSet_iff]
  exact exists₂_congr fun m n ↦ and_congr_right fun _ ↦ by
    rw [← iterate_conj_apply e hconj m x, ← iterate_conj_apply e hconj n x]
    exact e.injective.eq_iff.symm

section HomeomorphTransport

variable [TopologicalSpace X] [TopologicalSpace Y]

private lemma conj_symm {f : X → X} {g : Y → Y} (e : X ≃ₜ Y) (hconj : ∀ x, e (f x) = g (e x)) :
    ∀ y, e.symm (g y) = f (e.symm y) := fun y ↦
  e.symm_apply_eq.mpr (by rw [hconj, e.apply_symm_apply])

/-- Forward orbits are transported by a topological conjugacy $e : X \simeqₜ Y$. -/
theorem orbit_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y) (hconj : ∀ x, e (f x) = g (e x)) (x : X) :
    e '' orbit f x = orbit g (e x) := orbit_equiv_conj e.toEquiv hconj x

/-- Periodic points are transported by a topological conjugacy $e : X \simeqₜ Y$. -/
theorem periodicPts_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y) (hconj : ∀ x, e (f x) = g (e x)) :
    e '' Function.periodicPts f = Function.periodicPts g := periodicPts_equiv_conj e.toEquiv hconj

/-- Single-map preperiodic points are transported by a topological conjugacy $e : X \simeqₜ Y$. -/
theorem singlePreperiodicSet_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) :
    e '' Dynamics.singlePreperiodicSet f = Dynamics.singlePreperiodicSet g :=
  singlePreperiodicSet_equiv_conj e.toEquiv hconj

/-- Hitting-time sets are invariant under conjugacy by a homeomorphism. -/
theorem hittingTimes_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y) (hconj : ∀ x, e (f x) = g (e x))
    (U V : Set X) : Dynamics.hittingTimes g (e '' U) (e '' V) = Dynamics.hittingTimes f U V := by
  ext k; simp only [Dynamics.mem_hittingTimes_iff, Set.Nonempty, Set.mem_inter_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hxU, rfl⟩, rfl⟩, y, hyV, hy⟩
    rw [← iterate_conj_apply e hconj k x] at hy
    exact ⟨f^[k] x, ⟨x, hxU, rfl⟩, (e.injective hy).symm ▸ hyV⟩
  · rintro ⟨_, ⟨x, hxU, rfl⟩, hfxV⟩
    exact ⟨g^[k] (e x), ⟨e x, ⟨x, hxU, rfl⟩, rfl⟩, f^[k] x, hfxV, iterate_conj_apply e hconj k x⟩

private lemma nonwanderingSet_image_subset {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) : e '' nonwanderingSet f ⊆ nonwanderingSet g := by
  rintro _ ⟨x, hx, rfl⟩; rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_isOpen] at hx ⊢
  intro V hV hexV; have hinv := hx (e ⁻¹' V) (hV.preimage e.continuous) hexV
  rwa [← hittingTimes_conj e hconj (e ⁻¹' V) (e ⁻¹' V),
    Set.image_preimage_eq V e.surjective] at hinv

/-- Martín's cofinal non-wandering set is transported by a topological conjugacy $e : X \simeqₜ Y$.
-/
theorem nonwanderingSet_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) : e '' nonwanderingSet f = nonwanderingSet g :=
  Set.Subset.antisymm (nonwanderingSet_image_subset e hconj) fun y hy ↦
    ⟨e.symm y, nonwanderingSet_image_subset e.symm (conj_symm e hconj) ⟨y, hy, rfl⟩,
      e.apply_symm_apply y⟩

/-- Limit sets $\omega(x)$ are transported by a topological conjugacy $e : X \simeqₜ Y$. -/
theorem omegaSet_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y) (hconj : ∀ x, e (f x) = g (e x))
    (x : X) : e '' omegaSet f x = omegaSet g (e x) := by
  rw [omegaSet_def, omegaSet_def, Set.image_iInter e.bijective]
  exact Set.iInter_congr fun k ↦ by
    rw [e.image_closure, orbit_conj e hconj, iterate_conj_apply e hconj k x]

/-- The recurrent locus `Dynamics.recurrentSet` is transported by $e : X \simeqₜ Y$. -/
theorem recurrentSet_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) : e '' Dynamics.recurrentSet f = Dynamics.recurrentSet g := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [e.injective.mem_set_image, Dynamics.mem_recurrentSet_iff,
    isRecurrentPt_iff_mem_omegaSet, ← omegaSet_conj e hconj x]

private lemma isMinimalSubset_of_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) {Λ : Set X} (hΛ : Dynamics.IsMinimalSubset f Λ) :
    Dynamics.IsMinimalSubset g (e '' Λ) := by
  rw [Dynamics.isMinimalSubset_iff] at hΛ ⊢; rcases hΛ with ⟨hne, hcl, hmap, hmin⟩
  refine ⟨hne.image e, e.isClosed_image.mpr hcl,
    by rintro _ ⟨x, hx, rfl⟩; exact ⟨f x, hmap hx, hconj x⟩, fun K' hK'e ⟨y, hy⟩ hK'cl hK'm ↦ ?_⟩
  have hK := hmin (e ⁻¹' K') (fun _ hx ↦ e.injective.mem_set_image.mp (hK'e hx))
    ⟨e.symm y, by simpa using hy⟩ (hK'cl.preimage e.continuous)
    (fun x hx ↦ show e (f x) ∈ K' by rw [hconj x]; exact hK'm hx)
  rw [← hK]; exact (Set.image_preimage_eq K' e.surjective).symm

/-- Minimal closed forward-invariant subsets (`Dynamics.IsMinimalSubset`) are preserved by $e$. -/
theorem isMinimalSubset_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) {Λ : Set X} :
    Dynamics.IsMinimalSubset g (e '' Λ) ↔ Dynamics.IsMinimalSubset f Λ :=
  ⟨fun h ↦ by simpa [Set.image_image] using isMinimalSubset_of_conj e.symm (conj_symm e hconj) h,
   isMinimalSubset_of_conj e hconj⟩

private lemma isMartinsTransitivePt_of_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) {x : X} (hx : IsMartinsTransitivePt f x) :
    IsMartinsTransitivePt g (e x) := by
  rw [isMartinsTransitivePt_iff] at hx ⊢; intro V hV ⟨y, hy⟩ n
  rcases hx (e ⁻¹' V) (hV.preimage e.continuous) ⟨e.symm y, by simpa using hy⟩ n with
    ⟨k, hk, hmem⟩
  exact ⟨k, hk, by rw [← iterate_conj_apply e hconj k x]; exact hmem⟩

/-- Transitive points (`IsMartinsTransitivePt`) are preserved by $e : X \simeqₜ Y$. -/
theorem isMartinsTransitivePt_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) {x : X} :
    IsMartinsTransitivePt g (e x) ↔ IsMartinsTransitivePt f x :=
  ⟨fun h ↦ by simpa using isMartinsTransitivePt_of_conj e.symm (conj_symm e hconj) h,
   isMartinsTransitivePt_of_conj e hconj⟩

/-- Topological transitivity (`IsMartinsTransitive`) is preserved by $e : X \simeqₜ Y$. -/
theorem isMartinsTransitive_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) : IsMartinsTransitive g ↔ IsMartinsTransitive f := by
  rw [isMartinsTransitive_iff, isMartinsTransitive_iff]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨x, hx⟩ ↦ ⟨e x, (isMartinsTransitivePt_conj e hconj).mpr hx⟩⟩
  obtain ⟨x, rfl⟩ := e.surjective y; exact ⟨x, (isMartinsTransitivePt_conj e hconj).mp hy⟩

private lemma isTopologicallyErgodic_of_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) (hf : IsTopologicallyErgodic f) :
    IsTopologicallyErgodic g := by
  rw [isTopologicallyErgodic_iff] at hf ⊢; intro U' V' hU' ⟨y₁, hy₁⟩ hV' ⟨y₂, hy₂⟩
  rw [← Set.image_preimage_eq U' e.surjective, ← Set.image_preimage_eq V' e.surjective,
    hittingTimes_conj e hconj]
  exact hf (e ⁻¹' U') (e ⁻¹' V') (hU'.preimage e.continuous) ⟨e.symm y₁, by simpa using hy₁⟩
    (hV'.preimage e.continuous) ⟨e.symm y₂, by simpa using hy₂⟩

/-- Topological ergodicity (`IsTopologicallyErgodic`) is preserved by $e : X \simeqₜ Y$. -/
theorem isTopologicallyErgodic_conj {f : X → X} {g : Y → Y} (e : X ≃ₜ Y)
    (hconj : ∀ x, e (f x) = g (e x)) : IsTopologicallyErgodic g ↔ IsTopologicallyErgodic f :=
  ⟨isTopologicallyErgodic_of_conj e.symm (conj_symm e hconj),
   isTopologicallyErgodic_of_conj e hconj⟩

end HomeomorphTransport

end ConjugacyAndInvariantSubspace

section PeriodicReturnAndNonwandering

variable {X : Type*}

/-- If $f^{[n]}(x) \in \mathrm{nhdsKer}\;\{x\}$ in `primalTopology` $f$ for some $n > 0$,
then $x$ is periodic. -/
theorem isPeriodicPt_of_iterate_mem_nhdsKer_primalTopology {f : X → X} {x : X}
    (hx : ∃ n : ℕ, 0 < n ∧ f^[n] x ∈ @nhdsKer X (primalTopology f) {x}) :
    x ∈ Function.periodicPts f := by
  rcases hx with ⟨n, hn, hfn⟩; rcases mem_nhdsKer_singleton_primalTopology.mp hfn with ⟨k, hk⟩
  exact ⟨k + n, Nat.add_pos_right k hn,
    by simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_add_apply] using hk⟩

/-- In `primalTopology` $f$, `nonwanderingSet` $f$ coincides with `Dynamics.limitSet` $f$. -/
theorem nonwanderingSet_primalTopology_eq_limitSet (f : X → X) :
    @nonwanderingSet X (primalTopology f) f = Dynamics.limitSet f := by
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f
  ext x; rw [mem_nonwanderingSet_iff, isNonwanderingPt_iff_infinite_hittingTimes,
    Dynamics.mem_limitSet_iff]; constructor
  · intro hx n
    have hnhds : nhdsKer {x} ∈ 𝓝 x := isOpen_nhdsKer.mem_nhds (subset_nhdsKer (Set.mem_singleton x))
    rcases Set.infinite_iff_exists_gt.mp (hx (nhdsKer {x}) hnhds) n with ⟨k, hk, hkn⟩
    rw [Dynamics.mem_hittingTimes_iff] at hk; rcases hk with ⟨_, ⟨y, _, rfl⟩, hfy⟩
    rcases mem_nhdsKer_singleton_primalTopology.mp hfy with ⟨m, hm⟩
    exact ⟨f^[m + k - n] y, by
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (by omega), Function.iterate_add_apply]
      exact hm⟩
  · intro hx U hU; rw [Set.infinite_iff_exists_gt]; intro M; rcases hx (M + 1) with ⟨y, hy⟩
    refine ⟨M + 1, ?_, Nat.lt_succ_self M⟩; rw [Dynamics.mem_hittingTimes_iff]
    exact ⟨x, ⟨y, (mem_nhds_iff_nhdsKer_singleton_subset.mp hU)
      (mem_nhdsKer_singleton_primalTopology.mpr ⟨M + 1, hy⟩), hy⟩, mem_of_mem_nhds hU⟩

/-- In `primalTopology` $f$, `nonwanderingSet` $f = \bigcap_k f^{[k]}(\mathrm{univ})$. -/
theorem nonwanderingSet_primalTopology_eq_iInter_image_univ (f : X → X) :
    @nonwanderingSet X (primalTopology f) f = ⋂ k : ℕ, f^[k] '' Set.univ := by
  rw [nonwanderingSet_primalTopology_eq_limitSet, Dynamics.limitSet_def]; simp only [Set.image_univ]

/-- On $(\mathbb{N}, \tau_{\mathrm{succ}})$, $1$ belongs to `Dynamics.nonwanderingSet`. -/
theorem one_mem_dynamics_nonwanderingSet_succ_primalTopology :
    (1 : ℕ) ∈ @Dynamics.nonwanderingSet ℕ (primalTopology Nat.succ) Nat.succ := by
  let : TopologicalSpace ℕ := primalTopology Nat.succ
  let : AlexandrovDiscrete ℕ := alexandrovDiscrete_primalTopology Nat.succ
  rw [Dynamics.mem_nonwanderingSet_iff, Dynamics.isNonwanderingPt_iff]; intro U hU
  exact ⟨1, le_rfl, 0, (mem_nhds_iff_nhdsKer_singleton_subset.mp hU)
    (mem_nhdsKer_singleton_primalTopology.mpr ⟨1, rfl⟩), show (1 : ℕ) ∈ U from mem_of_mem_nhds hU⟩

/-- On $(\mathbb{N}, \tau_{\mathrm{succ}})$, $1$ does not belong to `nonwanderingSet`. -/
theorem one_notMem_nonwanderingSet_succ_primalTopology :
    (1 : ℕ) ∉ @nonwanderingSet ℕ (primalTopology Nat.succ) Nat.succ := by
  rw [nonwanderingSet_primalTopology_eq_limitSet, Dynamics.limitSet_nat_succ]
  exact Set.notMem_empty 1

/-- Separation between `Dynamics.nonwanderingSet` and `nonwanderingSet` on $(\mathbb{N},
\tau_{\mathrm{succ}})$. -/
theorem nat_succ_mem_dynamics_nonwanderingSet_not_nonwanderingSet :
    (1 : ℕ) ∈ @Dynamics.nonwanderingSet ℕ (primalTopology Nat.succ) Nat.succ ∧
      (1 : ℕ) ∉ @nonwanderingSet ℕ (primalTopology Nat.succ) Nat.succ :=
  ⟨one_mem_dynamics_nonwanderingSet_succ_primalTopology,
    one_notMem_nonwanderingSet_succ_primalTopology⟩

end PeriodicReturnAndNonwandering

section ConnectedComponentsAndStructure

variable {X : Type*}

/-- Every functional graph component `Dynamics.funcGraphComp` $f$ $x$ is forward-invariant. -/
theorem funcGraphComp_mapsTo (f : X → X) (x : X) :
    Set.MapsTo f (Dynamics.funcGraphComp f x) (Dynamics.funcGraphComp f x) :=
  fun _ hy ↦ Dynamics.tau_mem_funcGraphComp f hy

/-- Every functional graph component `Dynamics.funcGraphComp` $f$ $x$ is backward-invariant. -/
theorem funcGraphComp_preimage_subset (f : X → X) (x : X) :
    f ⁻¹' Dynamics.funcGraphComp f x ⊆ Dynamics.funcGraphComp f x :=
  fun _ hy ↦ Dynamics.mem_funcGraphComp_of_tau_mem f hy

/-- Every component in the range of `Dynamics.funcGraphComp` $f$ is forward-invariant. -/
theorem funcGraphComp_mapsTo_of_mem_range {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f)) : Set.MapsTo f C C :=
  let ⟨x, hx⟩ := hC; hx ▸ funcGraphComp_mapsTo f x

/-- Every component in the range of `Dynamics.funcGraphComp` $f$ is backward-invariant. -/
theorem funcGraphComp_preimage_subset_of_mem_range {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f)) : f ⁻¹' C ⊆ C :=
  let ⟨x, hx⟩ := hC; hx ▸ funcGraphComp_preimage_subset f x

/-- Every `Dynamics.funcGraphComp` $f$ $x$ is clopen in `primalTopology` $f$. -/
theorem isClopen_funcGraphComp_primalTopology (f : X → X) (x : X) :
    @IsClopen X (primalTopology f) (Dynamics.funcGraphComp f x) :=
  ⟨isClosed_primalTopology_iff_mapsTo.mpr (funcGraphComp_mapsTo f x),
    isOpen_primalTopology_iff.mpr (funcGraphComp_preimage_subset f x)⟩

/-- Every `Dynamics.funcGraphComp` $f$ $x$ is preconnected in `primalTopology` $f$. -/
theorem isPreconnected_funcGraphComp_primalTopology (f : X → X) (x : X) :
    @IsPreconnected X (primalTopology f) (Dynamics.funcGraphComp f x) := by
  let : TopologicalSpace X := primalTopology f
  rintro U V hU hV hC ⟨a, haC, haU⟩ ⟨b, hbC, hbV⟩
  have hbC' := hbC; rw [← Dynamics.funcGraphComp_eq_of_mem f haC] at hbC'
  rcases (Dynamics.mem_funcGraphComp_iff f a b).mp hbC' with ⟨m, n, hmn⟩
  rcases hC ((funcGraphComp_mapsTo f x).iterate m haC) with hzmU | hzmV
  · exact ⟨b, hbC, mem_of_iterate_mem_of_isOpen_primalTopology hU (hmn ▸ hzmU), hbV⟩
  · exact ⟨a, haC, haU, mem_of_iterate_mem_of_isOpen_primalTopology hV hzmV⟩

/-- Every `Dynamics.funcGraphComp` $f$ $x$ is connected in `primalTopology` $f$. -/
theorem isConnected_funcGraphComp_primalTopology (f : X → X) (x : X) :
    @IsConnected X (primalTopology f) (Dynamics.funcGraphComp f x) :=
  ⟨⟨x, Dynamics.self_mem_funcGraphComp f x⟩, isPreconnected_funcGraphComp_primalTopology f x⟩

/-- In `primalTopology` $f$, `@connectedComponent` $x$ equals `Dynamics.funcGraphComp` $f$ $x$. -/
theorem connectedComponent_primalTopology_eq_funcGraphComp (f : X → X) (x : X) :
    @connectedComponent X (primalTopology f) x = Dynamics.funcGraphComp f x := by
  let : TopologicalSpace X := primalTopology f
  refine Set.Subset.antisymm ?_ ((isConnected_funcGraphComp_primalTopology f x)
    |>.subset_connectedComponent (Dynamics.self_mem_funcGraphComp f x))
  have hcl := isClopen_funcGraphComp_primalTopology f x
  exact isPreconnected_connectedComponent.subset_left_of_subset_union hcl.isOpen
    hcl.isClosed.isOpen_compl disjoint_compl_right (fun z _ ↦ Classical.em _)
    ⟨x, mem_connectedComponent, Dynamics.self_mem_funcGraphComp f x⟩

/-- The connected components of $(X, \tau_f)$ are the functional graph components of $f$. -/
theorem range_connectedComponent_primalTopology_eq_range_funcGraphComp (f : X → X) :
    Set.range (@connectedComponent X (primalTopology f)) = Set.range (Dynamics.funcGraphComp f) :=
  congrArg Set.range (funext (connectedComponent_primalTopology_eq_funcGraphComp f))

/-- Shifting along the forward orbit of a periodic point preserves its forward orbit. -/
theorem orbit_iterate_eq_of_mem_periodicPts {f : X → X} {x : X}
    (hx : x ∈ Function.periodicPts f) (m : ℕ) : orbit f (f^[m] x) = orbit f x := by
  rcases hx with ⟨p, hp, hpx⟩; ext y; simp only [mem_orbit_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k + m, Function.iterate_add_apply f k m x ▸ hk⟩, fun ⟨j, hj⟩ ↦ ?_⟩
  have hle : m ≤ j + m * p := by have := Nat.le_mul_of_pos_right m hp; omega
  exact ⟨j + m * p - m, by
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel hle, Function.iterate_add_apply,
      (hpx.const_mul m).eq, hj]⟩

/-- Any two periodic points in the same functional graph component have the same forward orbit. -/
theorem orbit_eq_of_mem_funcGraphComp_of_mem_periodicPts {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f)) {x y : X} (hxC : x ∈ C) (hyC : y ∈ C)
    (hx : x ∈ Function.periodicPts f) (hy : y ∈ Function.periodicPts f) :
    orbit f x = orbit f y := by
  rcases hC with ⟨z, rfl⟩; rw [← Dynamics.funcGraphComp_eq_of_mem f hxC] at hyC
  rcases (Dynamics.mem_funcGraphComp_iff f x y).mp hyC with ⟨m, n, hmn⟩
  rw [← orbit_iterate_eq_of_mem_periodicPts hx m, hmn, orbit_iterate_eq_of_mem_periodicPts hy n]

/-- If a component $C$ contains a periodic point $x$, every $y \in C$ eventually hits $x$. -/
theorem exists_iterate_eq_of_mem_funcGraphComp_of_mem_periodicPts {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f)) {x : X} (hxC : x ∈ C)
    (hx : x ∈ Function.periodicPts f) : ∀ y ∈ C, ∃ n : ℕ, f^[n] y = x := by
  rcases hC with ⟨z, rfl⟩; intro y hyC; rw [← Dynamics.funcGraphComp_eq_of_mem f hxC] at hyC
  rcases (Dynamics.mem_funcGraphComp_iff f x y).mp hyC with ⟨m, k, hmk⟩; rcases hx with ⟨p, hp, hpx⟩
  exact ⟨m * p - m + k, by rw [Function.iterate_add_apply, ← hmk, ← Function.iterate_add_apply,
    Nat.sub_add_cancel (Nat.le_mul_of_pos_right m hp), (hpx.const_mul m).eq]⟩

private lemma image_val_orbit_restrict {f : X → X} {C : Set X} (hCf : Set.MapsTo f C C) (u : C) :
    Subtype.val '' orbit (Set.MapsTo.restrict f C C hCf) u = orbit f u.1 := by
  ext z; simp only [Set.mem_image, mem_orbit_iff]
  exact ⟨fun ⟨v, ⟨k, hkv⟩, hv⟩ ↦ ⟨k, hv ▸ hkv ▸ (hCf.coe_iterate_restrict u k).symm⟩,
    fun ⟨k, hk⟩ ↦ ⟨(Set.MapsTo.restrict f C C hCf)^[k] u, ⟨k, rfl⟩,
      (hCf.coe_iterate_restrict u k).trans hk⟩⟩

/-- If $C$ meets $\mathrm{Per}(f)$ at $x$, the recurrent locus of $f|_C$ projects onto
$\mathcal{O}_f(x)$. -/
theorem image_val_recurrentSet_restrict_eq_orbit {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f)) {x : X} (hxC : x ∈ C)
    (hx : x ∈ Function.periodicPts f) :
    let hCf := funcGraphComp_mapsTo_of_mem_range hC; let fC := Set.MapsTo.restrict f C C hCf
    Subtype.val '' @Dynamics.recurrentSet C (primalTopology fC) fC = orbit f x := by
  intro hCf fC; let : TopologicalSpace C := primalTopology fC
  let : AlexandrovDiscrete C := alexandrovDiscrete_primalTopology fC
  ext z; simp only [Set.mem_image, Dynamics.mem_recurrentSet_iff]; constructor
  · rintro ⟨u, hu, rfl⟩
    rcases Dynamics.isRecurrentPt_iff_forall_nhds.mp hu (nhdsKer {u})
      (isOpen_nhdsKer.mem_nhds (subset_nhdsKer (Set.mem_singleton u))) 1 with ⟨k, hk1, hfk⟩
    rcases isPeriodicPt_of_iterate_mem_nhdsKer_primalTopology ⟨k, hk1, hfk⟩ with ⟨p, hp, hup⟩
    have hu1 : u.1 ∈ Function.periodicPts f := ⟨p, hp, by
      change f^[p] u.1 = u.1; rw [← hCf.coe_iterate_restrict u p]
      exact congrArg Subtype.val hup.eq⟩
    rw [← orbit_eq_of_mem_funcGraphComp_of_mem_periodicPts hC u.2 hxC hu1 hx]
    exact mem_orbit_self f u.1
  · intro hz; rcases mem_orbit_iff.mp hz with ⟨k, rfl⟩; rcases hx with ⟨p, hp, hpx⟩
    refine ⟨⟨f^[k] x, hCf.iterate k hxC⟩, (Dynamics.periodicPts_subset_uniformlyRecurrentSet fC
      ⟨p, hp, Subtype.ext ?_⟩).isRecurrentPt, rfl⟩
    change (fC^[p] ⟨f^[k] x, hCf.iterate k hxC⟩).1 = f^[k] x
    rw [hCf.coe_iterate_restrict]; exact (hpx.apply_iterate k).eq

/-- Subtype-topology version of `image_val_recurrentSet_restrict_eq_orbit`. -/
theorem image_val_recurrentSet_subtype_eq_orbit {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f)) {x : X} (hxC : x ∈ C)
    (hx : x ∈ Function.periodicPts f) :
    let hCf := funcGraphComp_mapsTo_of_mem_range hC; let fC := Set.MapsTo.restrict f C C hCf
    Subtype.val '' @Dynamics.recurrentSet C (@instTopologicalSpaceSubtype X _ (primalTopology f))
      fC = orbit f x :=
  (congrArg (fun τ ↦ Subtype.val '' @Dynamics.recurrentSet C τ (Set.MapsTo.restrict f C C _))
    (primalTopology_restrict_eq_subtype _
      (funcGraphComp_preimage_subset_of_mem_range hC))).symm.trans
    (image_val_recurrentSet_restrict_eq_orbit hC hxC hx)

/-- If $C$ meets $\mathrm{Per}(f)$ at $x$, $\omega_f(y) = \mathcal{O}_f(x)$ for every $y \in C$. -/
theorem omegaSet_primalTopology_eq_orbit_of_mem_funcGraphComp {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f)) {x : X} (hxC : x ∈ C)
    (hx : x ∈ Function.periodicPts f) :
    ∀ y ∈ C, @omegaSet X (primalTopology f) f y = orbit f x := by
  let : TopologicalSpace X := primalTopology f
  have hCf := funcGraphComp_mapsTo_of_mem_range hC; intro y hyC; refine Set.Subset.antisymm ?_ ?_
  · rcases exists_iterate_eq_of_mem_funcGraphComp_of_mem_periodicPts hC hxC hx y hyC with ⟨N, hNy⟩
    intro z hz; have hzN := mem_omegaSet_iff.mp hz N
    rwa [hNy, (isClosed_primalTopology_iff_mapsTo.mpr (orbit_mapsTo f x)).closure_eq] at hzN
  · intro z hz; rw [mem_omegaSet_iff]; intro k
    rcases exists_iterate_eq_of_mem_funcGraphComp_of_mem_periodicPts hC hxC hx (f^[k] y)
      (hCf.iterate k hyC) with ⟨n, hn⟩
    rcases mem_orbit_iff.mp hz with ⟨m, rfl⟩
    exact subset_closure (mem_orbit_iff.mpr ⟨m + n, by rw [Function.iterate_add_apply, hn]⟩)

/-- If $C$ contains a periodic point $x$, $\omega_{f|_C}(y)$ projects onto $\mathcal{O}_f(x)$. -/
theorem image_val_omegaSet_restrict_eq_orbit {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f)) {x : X} (hxC : x ∈ C)
    (hx : x ∈ Function.periodicPts f) (y : C) :
    let hCf := funcGraphComp_mapsTo_of_mem_range hC; let fC := Set.MapsTo.restrict f C C hCf
    Subtype.val '' @omegaSet C (primalTopology fC) fC y = orbit f x := by
  intro hCf fC; let : TopologicalSpace C := primalTopology fC
  have horbC : ∀ u : C, closure (orbit fC u) = orbit fC u := fun u ↦
    (isClosed_primalTopology_iff_mapsTo.mpr (orbit_mapsTo fC u)).closure_eq
  ext z; simp only [Set.mem_image, mem_omegaSet_iff, horbC]; constructor
  · rintro ⟨u, hu, rfl⟩
    rcases exists_iterate_eq_of_mem_funcGraphComp_of_mem_periodicPts hC hxC hx y.1 y.2 with ⟨N, hNy⟩
    rcases hu N with ⟨m, hm⟩; have hmval := congrArg Subtype.val hm
    rw [hCf.coe_iterate_restrict, hCf.coe_iterate_restrict, hNy] at hmval; exact ⟨m, hmval⟩
  · intro hz; rcases mem_orbit_iff.mp hz with ⟨m, rfl⟩
    refine ⟨⟨f^[m] x, hCf.iterate m hxC⟩, fun k ↦ ?_, rfl⟩
    rcases exists_iterate_eq_of_mem_funcGraphComp_of_mem_periodicPts hC hxC hx (f^[k] y.1)
      (hCf.iterate k y.2) with ⟨n, hn⟩
    refine ⟨m + n, Subtype.ext ?_⟩; change (fC^[m + n] (fC^[k] y)).1 = f^[m] x
    rw [hCf.coe_iterate_restrict, hCf.coe_iterate_restrict, Function.iterate_add_apply, hn]

/-- Subtype-topology version of `image_val_omegaSet_restrict_eq_orbit`. -/
theorem image_val_omegaSet_subtype_eq_orbit {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f)) {x : X} (hxC : x ∈ C)
    (hx : x ∈ Function.periodicPts f) (y : C) :
    let hCf := funcGraphComp_mapsTo_of_mem_range hC; let fC := Set.MapsTo.restrict f C C hCf
    Subtype.val '' @omegaSet C (@instTopologicalSpaceSubtype X _ (primalTopology f)) fC y =
      orbit f x :=
  (congrArg (fun τ ↦ Subtype.val '' @omegaSet C τ (Set.MapsTo.restrict f C C _) y)
    (primalTopology_restrict_eq_subtype _
      (funcGraphComp_preimage_subset_of_mem_range hC))).symm.trans
    (image_val_omegaSet_restrict_eq_orbit hC hxC hx y)

/-- If $C$ contains no periodic points and $x \in C$, then for any $y \in X$, eventually
$f^{[k]}(y) \notin \mathrm{nhdsKer}\;\{x\}$. -/
theorem exists_forall_ge_iterate_notMem_nhdsKer_of_disjoint_periodicPts {f : X → X} {C : Set X}
    (hdisj : Disjoint C (Function.periodicPts f)) {x y : X} (hxC : x ∈ C) :
    ∃ n : ℕ, ∀ k ≥ n, f^[k] y ∉ @nhdsKer X (primalTopology f) {x} := by
  by_cases hex : ∃ m : ℕ, f^[m] y = x
  · rcases hex with ⟨m, hm⟩; refine ⟨m + 1, fun k hk hmem ↦ ?_⟩
    have hk_sub : f^[k - m] x = f^[k] y := by
      rw [← hm, ← Function.iterate_add_apply, Nat.sub_add_cancel (by omega)]
    exact Set.disjoint_left.mp hdisj hxC
      (isPeriodicPt_of_iterate_mem_nhdsKer_primalTopology ⟨k - m, by omega, hk_sub ▸ hmem⟩)
  · refine ⟨0, fun k _ hmem ↦ ?_⟩; rcases mem_nhdsKer_singleton_primalTopology.mp hmem with ⟨r, hr⟩
    exact hex ⟨r + k, by rw [Function.iterate_add_apply]; exact hr⟩

/-- If $C$ has no periodic points, `Dynamics.recurrentSet` of $f|_C$ is empty. -/
theorem recurrentSet_restrict_eq_empty_of_disjoint_periodicPts {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f))
    (hdisj : Disjoint C (Function.periodicPts f)) :
    let hCf := funcGraphComp_mapsTo_of_mem_range hC; let fC := Set.MapsTo.restrict f C C hCf
    @Dynamics.recurrentSet C (primalTopology fC) fC = ∅ := by
  intro hCf fC; let : TopologicalSpace C := primalTopology fC
  let : AlexandrovDiscrete C := alexandrovDiscrete_primalTopology fC
  ext u; simp only [Dynamics.mem_recurrentSet_iff, Set.mem_empty_iff_false, iff_false]; intro hu
  rcases Dynamics.isRecurrentPt_iff_forall_nhds.mp hu (nhdsKer {u})
    (isOpen_nhdsKer.mem_nhds (subset_nhdsKer (Set.mem_singleton u))) 1 with ⟨k, hk1, hfk⟩
  rcases isPeriodicPt_of_iterate_mem_nhdsKer_primalTopology ⟨k, hk1, hfk⟩ with ⟨p, hp, hup⟩
  exact Set.disjoint_left.mp hdisj u.2 ⟨p, hp, by
    change f^[p] u.1 = u.1; rw [← hCf.coe_iterate_restrict u p]; exact congrArg Subtype.val hup.eq⟩

/-- Subtype-topology version of `recurrentSet_restrict_eq_empty_of_disjoint_periodicPts`. -/
theorem recurrentSet_subtype_eq_empty_of_disjoint_periodicPts {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f))
    (hdisj : Disjoint C (Function.periodicPts f)) :
    let hCf := funcGraphComp_mapsTo_of_mem_range hC; let fC := Set.MapsTo.restrict f C C hCf
    @Dynamics.recurrentSet C (@instTopologicalSpaceSubtype X _ (primalTopology f)) fC = ∅ :=
  (congrArg (fun τ ↦ @Dynamics.recurrentSet C τ (Set.MapsTo.restrict f C C _))
    (primalTopology_restrict_eq_subtype _
      (funcGraphComp_preimage_subset_of_mem_range hC))).symm.trans
    (recurrentSet_restrict_eq_empty_of_disjoint_periodicPts hC hdisj)

/-- If $C$ has no periodic points, $\omega_f(y) = \emptyset$ for every $y \in C$. -/
theorem omegaSet_primalTopology_eq_empty_of_disjoint_periodicPts {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f))
    (hdisj : Disjoint C (Function.periodicPts f)) :
    ∀ y ∈ C, @omegaSet X (primalTopology f) f y = ∅ := by
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f
  have hCf := funcGraphComp_mapsTo_of_mem_range hC; intro y hyC; ext z
  simp only [Set.mem_empty_iff_false, iff_false]; intro hz
  have hz0 := mem_omegaSet_iff.mp hz 0
  rw [Function.iterate_zero_apply,
    (isClosed_primalTopology_iff_mapsTo.mpr (orbit_mapsTo f y)).closure_eq] at hz0
  rcases mem_orbit_iff.mp hz0 with ⟨m, rfl⟩
  rcases exists_forall_ge_iterate_notMem_nhdsKer_of_disjoint_periodicPts hdisj
    (hCf.iterate m hyC) with ⟨n, hn⟩
  rcases mem_closure_iff.mp (mem_omegaSet_iff.mp hz n) (nhdsKer {f^[m] y}) isOpen_nhdsKer
    (subset_nhdsKer (Set.mem_singleton _)) with ⟨_, hker, hj⟩
  rcases mem_orbit_iff.mp hj with ⟨j, rfl⟩
  rw [← Function.iterate_add_apply] at hker; exact hn (j + n) (Nat.le_add_left n j) hker

/-- If $C$ has no periodic points, $\omega_{f|_C}(y) = \emptyset$ for every $y : C$. -/
theorem omegaSet_restrict_eq_empty_of_disjoint_periodicPts {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f))
    (hdisj : Disjoint C (Function.periodicPts f)) (y : C) :
    let hCf := funcGraphComp_mapsTo_of_mem_range hC; let fC := Set.MapsTo.restrict f C C hCf
    @omegaSet C (primalTopology fC) fC y = ∅ := by
  intro hCf fC; ext u; simp only [Set.mem_empty_iff_false, iff_false]; intro hu
  have hu1 : u.1 ∈ @omegaSet X (primalTopology f) f y.1 := by
    let : TopologicalSpace C := primalTopology fC; let : TopologicalSpace X := primalTopology f
    rw [mem_omegaSet_iff]; intro k
    have hcont : @Continuous C X (primalTopology fC) (primalTopology f) Subtype.val := by
      rw [primalTopology_restrict_eq_subtype hCf (funcGraphComp_preimage_subset_of_mem_range hC)]
      exact continuous_subtype_val
    have hmem := image_closure_subset_closure_image hcont
      (Set.mem_image_of_mem Subtype.val (mem_omegaSet_iff.mp hu k))
    rwa [image_val_orbit_restrict hCf, hCf.coe_iterate_restrict] at hmem
  rw [omegaSet_primalTopology_eq_empty_of_disjoint_periodicPts hC hdisj y.1 y.2] at hu1; exact hu1

/-- Subtype-topology version of `omegaSet_restrict_eq_empty_of_disjoint_periodicPts`. -/
theorem omegaSet_subtype_eq_empty_of_disjoint_periodicPts {f : X → X} {C : Set X}
    (hC : C ∈ Set.range (Dynamics.funcGraphComp f))
    (hdisj : Disjoint C (Function.periodicPts f)) (y : C) :
    let hCf := funcGraphComp_mapsTo_of_mem_range hC; let fC := Set.MapsTo.restrict f C C hCf
    @omegaSet C (@instTopologicalSpaceSubtype X _ (primalTopology f)) fC y = ∅ :=
  (congrArg (fun τ ↦ @omegaSet C τ (Set.MapsTo.restrict f C C _) y)
    (primalTopology_restrict_eq_subtype _
      (funcGraphComp_preimage_subset_of_mem_range hC))).symm.trans
    (omegaSet_restrict_eq_empty_of_disjoint_periodicPts hC hdisj y)

/-- In `primalTopology` $f$, `Dynamics.recurrentSet` $f$ equals `Function.periodicPts` $f$. -/
theorem recurrentSet_primalTopology_eq_periodicPts (f : X → X) :
    @Dynamics.recurrentSet X (primalTopology f) f = Function.periodicPts f := by
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f
  refine Set.Subset.antisymm ?_ ((Dynamics.periodicPts_subset_uniformlyRecurrentSet f).trans
      (Dynamics.uniformlyRecurrentSet_subset_recurrentSet f))
  intro x hx
  rcases Dynamics.isRecurrentPt_iff_forall_nhds.mp (Dynamics.mem_recurrentSet_iff.mp hx)
    (nhdsKer {x}) (isOpen_nhdsKer.mem_nhds (subset_nhdsKer (Set.mem_singleton x))) 1 with
    ⟨n, hn, hfn⟩; exact isPeriodicPt_of_iterate_mem_nhdsKer_primalTopology ⟨n, hn, hfn⟩

/-- In `primalTopology` $f$, $\bigcup_{x \in X} \omega(x)$ equals `Function.periodicPts` $f$. -/
theorem iUnion_omegaSet_primalTopology_eq_periodicPts (f : X → X) :
    (⋃ x : X, @omegaSet X (primalTopology f) f x) = Function.periodicPts f := by
  let : TopologicalSpace X := primalTopology f
  ext y; rw [Set.mem_iUnion]; constructor
  · rintro ⟨x, hy⟩; let C := Dynamics.funcGraphComp f x
    by_cases hper : (C ∩ Function.periodicPts f).Nonempty
    · rcases hper with ⟨z, hzC, ⟨p, hp, hzp⟩⟩
      rw [omegaSet_primalTopology_eq_orbit_of_mem_funcGraphComp ⟨x, rfl⟩ hzC ⟨p, hp, hzp⟩ x
        (Dynamics.self_mem_funcGraphComp f x), mem_orbit_iff] at hy
      rcases hy with ⟨k, rfl⟩; exact ⟨p, hp, hzp.apply_iterate k⟩
    · have hdisj := Set.disjoint_iff_inter_eq_empty.mpr (Set.not_nonempty_iff_eq_empty.mp hper)
      rw [omegaSet_primalTopology_eq_empty_of_disjoint_periodicPts ⟨x, rfl⟩ hdisj x
        (Dynamics.self_mem_funcGraphComp f x)] at hy; exact False.elim hy
  · intro hy; refine ⟨y, ?_⟩
    rw [← isRecurrentPt_iff_mem_omegaSet, ← Dynamics.mem_recurrentSet_iff,
      recurrentSet_primalTopology_eq_periodicPts]; exact hy

/-- In `primalTopology` $f$, `Dynamics.recurrentSet` $f = \bigcup_{x \in X} \omega(x)$. -/
theorem recurrentSet_primalTopology_eq_iUnion_omegaSet (f : X → X) :
    @Dynamics.recurrentSet X (primalTopology f) f = ⋃ x : X, @omegaSet X (primalTopology f) f x :=
  (recurrentSet_primalTopology_eq_periodicPts f).trans
    (iUnion_omegaSet_primalTopology_eq_periodicPts f).symm

/-- In `primalTopology` $f$, $\Lambda$ is minimal iff $\Lambda = \mathcal{O}_f(x)$ for some
periodic point $x$. -/
theorem isMinimalSubset_primalTopology_iff (f : X → X) (Λ : Set X) :
    @Dynamics.IsMinimalSubset X (primalTopology f) f Λ ↔
      ∃ x ∈ Function.periodicPts f, Λ = orbit f x := by
  let : TopologicalSpace X := primalTopology f; constructor
  · intro hΛ; rcases hΛ.nonempty with ⟨x, hxΛ⟩
    have horb_cl : ∀ u, IsClosed (orbit f u) :=
      fun u ↦ isClosed_primalTopology_iff_mapsTo.mpr (orbit_mapsTo f u)
    have hΛ_eq : orbit f x = Λ := hΛ.eq_of_subset
      (by rintro _ ⟨k, rfl⟩; exact hΛ.mapsTo.iterate k hxΛ)
      ⟨x, mem_orbit_self f x⟩ (horb_cl x) (orbit_mapsTo f x)
    have hfx_eq : orbit f (f x) = Λ := hΛ.eq_of_subset
      (by rw [← hΛ_eq]; rintro _ ⟨k, rfl⟩; exact ⟨k + 1, Function.iterate_succ_apply f k x⟩)
      ⟨f x, mem_orbit_self f (f x)⟩ (horb_cl (f x)) (orbit_mapsTo f (f x))
    rcases mem_orbit_iff.mp (hfx_eq.symm ▸ hxΛ : x ∈ orbit f (f x)) with ⟨k, hk⟩
    exact ⟨x, ⟨k + 1, Nat.succ_pos k, by
      simpa only [Function.IsPeriodicPt, Function.IsFixedPt, Function.iterate_succ_apply] using hk⟩,
      hΛ_eq.symm⟩
  · rintro ⟨x, hx, rfl⟩
    refine Dynamics.isMinimalSubset_iff.mpr ⟨⟨x, mem_orbit_self f x⟩,
      isClosed_primalTopology_iff_mapsTo.mpr (orbit_mapsTo f x), orbit_mapsTo f x, ?_⟩
    intro K hK ⟨y, hyK⟩ _ hKmap; refine Set.Subset.antisymm hK ?_
    rcases mem_orbit_iff.mp (hK hyK) with ⟨m, rfl⟩; rw [← orbit_iterate_eq_of_mem_periodicPts hx m]
    rintro _ ⟨k, rfl⟩; exact hKmap.iterate k hyK

end ConnectedComponentsAndStructure

section TransitivityErgodicityAndMixing

variable {X : Type*}

/-- In `primalTopology` $f$, $f$ is transitive iff $X$ consists of a single periodic orbit. -/
theorem isMartinsTransitive_primalTopology_iff (f : X → X) :
    @IsMartinsTransitive X (primalTopology f) f ↔
      ∃ x : X, x ∈ Function.periodicPts f ∧ orbit f x = Set.univ := by
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f; constructor
  · rintro ⟨x, hx⟩
    have hx_per : x ∈ Function.periodicPts f :=
      let ⟨k, hk1, hfk⟩ :=
        hx (nhdsKer {x}) isOpen_nhdsKer ⟨x, subset_nhdsKer (Set.mem_singleton x)⟩ 1
      isPeriodicPt_of_iterate_mem_nhdsKer_primalTopology ⟨k, hk1, hfk⟩
    refine ⟨x, hx_per, Set.eq_univ_of_forall fun y ↦ ?_⟩
    rcases hx (nhdsKer {y}) isOpen_nhdsKer ⟨y, subset_nhdsKer (Set.mem_singleton y)⟩ 0 with
      ⟨k, _, h⟩
    rcases mem_nhdsKer_singleton_primalTopology.mp h with ⟨r, hr⟩
    exact ⟨r + k, by dsimp only; rw [Function.iterate_add_apply]; exact hr⟩
  · rintro ⟨x, ⟨p, hp, hpx⟩, huniv⟩; refine ⟨x, fun U _ ⟨u, huU⟩ n ↦ ?_⟩
    rcases mem_orbit_iff.mp (huniv ▸ Set.mem_univ u : u ∈ orbit f x) with ⟨m, rfl⟩
    refine ⟨m + n * p, by have := Nat.le_mul_of_pos_right n hp; omega, ?_⟩
    rw [Function.iterate_add_apply, (hpx.const_mul n).eq]; exact huU

/-- In `primalTopology` $f$, $f$ is transitive iff $(X, f)$ is conjugate to
$(\mathrm{ZMod}\;m, z \mapsto z + 1)$ for some $m > 0$. -/
theorem isMartinsTransitive_primalTopology_iff_exists_equiv_zmod (f : X → X) :
    @IsMartinsTransitive X (primalTopology f) f ↔
      ∃ (m : ℕ), 0 < m ∧ ∃ e : X ≃ ZMod m, ∀ x, e (f x) = e x + 1 := by
  rw [isMartinsTransitive_primalTopology_iff]; constructor
  · rintro ⟨x₀, hx₀, huniv⟩
    let m := Function.minimalPeriod f x₀
    have hm := Function.minimalPeriod_pos_of_mem_periodicPts hx₀
    let : NeZero m := ⟨hm.ne'⟩; let φ : ZMod m → X := fun z ↦ f^[z.val] x₀
    have hφ_succ : ∀ z : ZMod m, φ (z + 1) = f (φ z) := fun z ↦ by
      have hz : z + 1 = ((z.val + 1 : ℕ) : ZMod m) := by simp
      dsimp only [φ]; rw [hz, ZMod.val_natCast, Function.iterate_mod_minimalPeriod_eq,
        Function.iterate_succ_apply']
    have hφ_bij : Function.Bijective φ := ⟨fun a b hab ↦ by
      have heq := Function.iterate_injOn_Iio_minimalPeriod (ZMod.val_lt a) (ZMod.val_lt b) hab
      rw [← ZMod.natCast_zmod_val a, ← ZMod.natCast_zmod_val b, heq], fun y ↦ by
      rcases mem_orbit_iff.mp (huniv ▸ Set.mem_univ y : y ∈ orbit f x₀) with ⟨k, rfl⟩
      exact ⟨(k : ZMod m), by
        dsimp only [φ]; rw [ZMod.val_natCast, Function.iterate_mod_minimalPeriod_eq]⟩⟩
    let e : X ≃ ZMod m := (Equiv.ofBijective φ hφ_bij).symm; refine ⟨m, hm, e, fun x ↦ ?_⟩
    have hx : φ (e x) = x := (Equiv.ofBijective φ hφ_bij).apply_symm_apply x
    have hfx : f x = φ (e x + 1) := by rw [hφ_succ (e x), hx]
    rw [hfx]; exact (Equiv.ofBijective φ hφ_bij).symm_apply_apply (e x + 1)
  · rintro ⟨m, hm, e, he⟩; let : NeZero m := ⟨hm.ne'⟩; let x₀ := e.symm 0
    have hiter : ∀ k : ℕ, f^[k] x₀ = e.symm (k : ZMod m) := fun k ↦ by
      induction k with
      | zero => simp [x₀]
      | succ k ih =>
        rw [Function.iterate_succ_apply', ih]; apply e.injective
        rw [he, e.apply_symm_apply, e.apply_symm_apply, Nat.cast_succ]
    refine ⟨x₀, ⟨m, hm, by change f^[m] x₀ = x₀; rw [hiter m, ZMod.natCast_self]⟩,
      Set.eq_univ_of_forall fun y ↦ ⟨(e y).val, ?_⟩⟩
    dsimp only; rw [hiter, ZMod.natCast_zmod_val, e.symm_apply_apply]

/-- If $f : X \to X$ is surjective, every complete preorbit is infinite. -/
theorem Preorbit.isInfinite_of_surjective {f : X → X} (hf : Function.Surjective f) {x : X}
    (p : Preorbit f x) (hp : p.IsComplete) : p.IsInfinite :=
  (Preorbit.isComplete_def p).mp hp |>.elim id fun ⟨_, _, _, _, hnot⟩ ↦ False.elim (hnot (hf _))

/-- If $f : X \to X$ is surjective, every point $x \in X$ admits a complete infinite preorbit. -/
theorem Preorbit.exists_isComplete_isInfinite_of_surjective {f : X → X}
    (hf : Function.Surjective f) (x : X) : ∃ p : Preorbit f x, p.IsComplete ∧ p.IsInfinite := by
  classical
  let s : ℕ → X := Nat.rec x fun _ prev ↦ (hf prev).choose
  exact ⟨Preorbit.infiniteOfSeq s rfl fun k ↦ (hf (s k)).choose_spec,
    Preorbit.isComplete_of_isInfinite rfl, rfl⟩

/-- If $f$ is surjective, $\mathrm{nhdsKer}\;\{x\} \subseteq f^{[k]}(\mathrm{nhdsKer}\;\{x\})$. -/
theorem nhdsKer_subset_iterate_image_nhdsKer_of_surjective {f : X → X}
    (hf : Function.Surjective f) (k : ℕ) (x : X) :
    @nhdsKer X (primalTopology f) {x} ⊆ f^[k] '' @nhdsKer X (primalTopology f) {x} := by
  intro y hy; rcases mem_nhdsKer_singleton_primalTopology.mp hy with ⟨m, rfl⟩
  rcases (hf.iterate k) y with ⟨z, rfl⟩
  exact ⟨z, mem_nhdsKer_singleton_primalTopology.mpr ⟨m + k, Function.iterate_add_apply f m k z⟩,
    rfl⟩

private lemma hittingTimes_eq_univ_of_surjective_nhdsKer_total {f : X → X}
    (hsurj : Function.Surjective f)
    (htot : ∀ x y : X, @nhdsKer X (primalTopology f) {x} ⊆ @nhdsKer X (primalTopology f) {y} ∨
      @nhdsKer X (primalTopology f) {y} ⊆ @nhdsKer X (primalTopology f) {x})
    {U V : Set X} (hU : @IsOpen X (primalTopology f) U) (hUne : U.Nonempty)
    (hV : @IsOpen X (primalTopology f) V) (hVne : V.Nonempty) :
    Dynamics.hittingTimes f U V = Set.univ := by
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f
  rcases hUne with ⟨x, hxU⟩; rcases hVne with ⟨y, hyV⟩
  have hxker := hU.nhdsKer_subset.mpr (Set.singleton_subset_iff.mpr hxU)
  have hyker := hV.nhdsKer_subset.mpr (Set.singleton_subset_iff.mpr hyV)
  ext k; simp only [Dynamics.mem_hittingTimes_iff, Set.mem_univ, iff_true]
  have him := (nhdsKer_subset_iterate_image_nhdsKer_of_surjective hsurj k x).trans
    (Set.image_mono hxker)
  exact (htot x y).elim (fun h ↦ ⟨x, him (subset_nhdsKer (Set.mem_singleton x)),
      hyker (h (subset_nhdsKer (Set.mem_singleton x)))⟩)
    (fun h ↦ ⟨y, him (h (subset_nhdsKer (Set.mem_singleton y))),
      hyker (subset_nhdsKer (Set.mem_singleton y))⟩)

/-- Topological ergodicity in `primalTopology` $f$ iff $f$ is surjective and minimal open
neighborhoods are totally ordered by inclusion. -/
theorem isTopologicallyErgodic_primalTopology_iff_surjective_nhdsKer_total (f : X → X) :
    @IsTopologicallyErgodic X (primalTopology f) f ↔
      Function.Surjective f ∧
        ∀ x y : X, @nhdsKer X (primalTopology f) {x} ⊆ @nhdsKer X (primalTopology f) {y} ∨
          @nhdsKer X (primalTopology f) {y} ⊆ @nhdsKer X (primalTopology f) {x} := by
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f; constructor
  · intro hf; rw [isTopologicallyErgodic_iff] at hf; refine ⟨fun x ↦ ?_, fun x y ↦ ?_⟩
    · by_contra hnr
      have hker_eq : nhdsKer {x} = {x} := by
        ext z; simp only [mem_nhdsKer_singleton_primalTopology, Set.mem_singleton_iff]
        refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hz ↦ ⟨0, hz⟩⟩; cases k with
        | zero => exact hk
        | succ k =>
          exact False.elim (hnr ⟨f^[k] z, by simpa [Function.iterate_succ_apply'] using hk⟩)
      have hinf := hf (nhdsKer {x}) (nhdsKer {x}) isOpen_nhdsKer
        ⟨x, subset_nhdsKer (Set.mem_singleton x)⟩ isOpen_nhdsKer
        ⟨x, subset_nhdsKer (Set.mem_singleton x)⟩
      rcases Set.infinite_iff_exists_gt.mp hinf 0 with ⟨k, hk, hkpos⟩
      rw [hker_eq, Dynamics.mem_hittingTimes_iff] at hk
      rcases hk with ⟨_, ⟨z, hzx, rfl⟩, hfz⟩; rw [Set.mem_singleton_iff] at hzx hfz; subst hzx
      obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hkpos.ne'
      rw [Function.iterate_succ_apply'] at hfz; exact hnr ⟨f^[j] z, hfz⟩
    · by_contra hnot; push Not at hnot
      have hinf := hf (nhdsKer {x}) (nhdsKer {y}) isOpen_nhdsKer
        ⟨x, subset_nhdsKer (Set.mem_singleton x)⟩ isOpen_nhdsKer
        ⟨y, subset_nhdsKer (Set.mem_singleton y)⟩
      rcases Set.infinite_iff_exists_gt.mp hinf 0 with ⟨k, hk, _⟩
      rw [Dynamics.mem_hittingTimes_iff] at hk; rcases hk with ⟨_, ⟨z, hzx, rfl⟩, hzy⟩
      rcases mem_nhdsKer_singleton_primalTopology.mp hzx with ⟨a, rfl⟩
      rcases mem_nhdsKer_singleton_primalTopology.mp hzy with ⟨b, hb⟩
      rw [← Function.iterate_add_apply] at hb; rcases le_total a (b + k) with hab | hba
      · exact hnot.1 (nhdsKer_subset_iff_primalTopology.mpr
          ⟨b + k - a, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hab]; exact hb⟩)
      · exact hnot.2 (nhdsKer_subset_iff_primalTopology.mpr
          ⟨a - (b + k), by rw [← hb, ← Function.iterate_add_apply, Nat.sub_add_cancel hba]⟩)
  · rintro ⟨hsurj, htot⟩ U V hU hUne hV hVne
    rw [hittingTimes_eq_univ_of_surjective_nhdsKer_total hsurj htot hU hUne hV hVne]
    exact Set.infinite_univ

private lemma iterate_applyNat_add {f : X → X} {x : X} (p : Preorbit f x) (hp : p.IsInfinite)
    (j r : ℕ) : f^[r] (p.applyNat hp (j + r)) = p.applyNat hp j := by
  induction r generalizing j with
  | zero => simp
  | succ r ih => rw [Function.iterate_succ_apply, ← add_assoc, p.applyNat_succ hp (j + r), ih]

private lemma iterate_applyNat_eq_root {f : X → X} {x : X} (p : Preorbit f x) (hp : p.IsInfinite)
    (k : ℕ) : f^[k] (p.applyNat hp k) = x := by
  simpa only [zero_add, p.applyNat_zero hp] using iterate_applyNat_add p hp 0 k

/-- On nonempty $X$, $f$ is topologically ergodic in `primalTopology` $f$ iff $X = \mathcal{O}_f(x)
\cup \hat{x}(\mathbb{N})$ for some $x \in X$ and infinite preorbit $\hat{x}$ of $x$. -/
theorem isTopologicallyErgodic_primalTopology_iff_orbit_union_preorbit [Nonempty X] (f : X → X) :
    @IsTopologicallyErgodic X (primalTopology f) f ↔
      ∃ (x : X) (p : Preorbit f x), p.IsInfinite ∧ orbit f x ∪ p.range = Set.univ := by
  rw [isTopologicallyErgodic_primalTopology_iff_surjective_nhdsKer_total]; constructor
  · rintro ⟨hsurj, htot⟩
    by_cases hper : ∃ x : X, x ∈ Function.periodicPts f ∧ orbit f x = Set.univ
    · rcases hper with ⟨x, _, huniv⟩
      rcases Preorbit.exists_isComplete_isInfinite_of_surjective hsurj x with ⟨p, _, hp⟩
      exact ⟨x, p, hp, by rw [huniv, Set.univ_union]⟩
    · have hex_noper : ∃ x : X, x ∉ Function.periodicPts f := by
        by_contra hall; push Not at hall; obtain ⟨x₀⟩ := ‹Nonempty X›
        refine hper ⟨x₀, hall x₀, Set.eq_univ_of_forall fun y ↦ (htot x₀ y).elim
          nhdsKer_subset_iff_mem_orbit_primalTopology.mp fun hyx ↦ ?_⟩
        rcases nhdsKer_subset_iff_primalTopology.mp hyx with ⟨k, hk⟩
        rcases hall y with ⟨p, hp, hyp⟩; refine ⟨k * p - k, ?_⟩; dsimp only
        rw [← hk, ← Function.iterate_add_apply,
          Nat.sub_add_cancel (Nat.le_mul_of_pos_right k hp), (hyp.const_mul k).eq]
      rcases hex_noper with ⟨x, hx_noper⟩
      rcases Preorbit.exists_isComplete_isInfinite_of_surjective hsurj x with ⟨p, _, hp⟩
      refine ⟨x, p, hp, Set.eq_univ_of_forall fun y ↦ ?_⟩
      by_contra hy; rw [Set.mem_union] at hy; push Not at hy; rcases hy with ⟨hy_orb, hy_rng⟩
      have hex_k : ∃ k : ℕ, f^[k] y = x := nhdsKer_subset_iff_primalTopology.mp
        ((htot y x).resolve_right (by rwa [nhdsKer_subset_iff_mem_orbit_primalTopology]))
      classical
      let m := Nat.find hex_k; have hm_spec : f^[m] y = x := Nat.find_spec hex_k
      rcases htot y (p.applyNat hp m) with hyp | hpy
      · rcases nhdsKer_subset_iff_primalTopology.mp hyp with ⟨r, hr⟩; cases r with
        | zero =>
          rw [Function.iterate_zero_apply] at hr; exact hy_rng (hr ▸ p.applyNat_mem_range hp m)
        | succ r =>
          refine hx_noper ⟨r + 1, Nat.succ_pos r, ?_⟩; change f^[r + 1] x = x
          conv_lhs => rw [← hm_spec]
          rw [← Function.iterate_add_apply, add_comm (r + 1) m, Function.iterate_add_apply, hr,
            iterate_applyNat_eq_root p hp m]
      · rcases nhdsKer_subset_iff_primalTopology.mp hpy with ⟨r, hr⟩
        rcases le_or_gt r m with hrm | hmr
        · rw [show m = (m - r) + r by omega, iterate_applyNat_add p hp (m - r) r] at hr
          exact hy_rng (hr ▸ p.applyNat_mem_range hp (m - r))
        · rw [show r = (r - m) + m by omega, Function.iterate_add_apply,
            iterate_applyNat_eq_root p hp m] at hr; exact hy_orb ⟨r - m, hr⟩
  · rintro ⟨x, p, hp, huniv⟩
    have hin : ∀ z : X, z ∈ orbit f x ∨ z ∈ p.range :=
      fun z ↦ by rw [← Set.mem_union, huniv]; trivial
    refine ⟨fun y ↦ ?_, fun a b ↦ ?_⟩
    · rcases hin y with hy | hy_rng
      · rcases mem_orbit_iff.mp hy with ⟨k, rfl⟩; cases k with
        | zero => exact ⟨p.applyNat hp 1, by simpa [p.applyNat_zero hp] using p.applyNat_succ hp 0⟩
        | succ k => exact ⟨f^[k] x, (Function.iterate_succ_apply' f k x).symm⟩
      · rw [p.range_eq_range_applyNat hp] at hy_rng; rcases hy_rng with ⟨k, rfl⟩
        exact ⟨p.applyNat hp (k + 1), p.applyNat_succ hp k⟩
    · have hpair : ∀ u v : X, (∃ k : ℕ, f^[k] u = v) ∨ (∃ k : ℕ, f^[k] v = u) := fun u v ↦ by
        rcases hin u with hu | hu <;> rcases hin v with hv | hv
        · rcases mem_orbit_iff.mp hu with ⟨m₁, rfl⟩; rcases mem_orbit_iff.mp hv with ⟨m₂, rfl⟩
          exact (le_total m₁ m₂).elim
            (fun h ↦ Or.inl ⟨m₂ - m₁, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩)
            (fun h ↦ Or.inr ⟨m₁ - m₂, by rw [← Function.iterate_add_apply, Nat.sub_add_cancel h]⟩)
        · rcases mem_orbit_iff.mp hu with ⟨m₁, rfl⟩
          rw [p.range_eq_range_applyNat hp] at hv; rcases hv with ⟨k, rfl⟩
          exact Or.inr ⟨m₁ + k, by rw [Function.iterate_add_apply, iterate_applyNat_eq_root p hp k]⟩
        · rw [p.range_eq_range_applyNat hp] at hu; rcases hu with ⟨k, rfl⟩
          rcases mem_orbit_iff.mp hv with ⟨m₂, rfl⟩
          exact Or.inl ⟨m₂ + k, by rw [Function.iterate_add_apply, iterate_applyNat_eq_root p hp k]⟩
        · rw [p.range_eq_range_applyNat hp] at hu hv
          rcases hu with ⟨k₁, rfl⟩; rcases hv with ⟨k₂, rfl⟩; rcases le_total k₁ k₂ with h | h
          · exact Or.inr ⟨k₂ - k₁, by
              have hadd := iterate_applyNat_add p hp k₁ (k₂ - k₁)
              rwa [← (by omega : k₂ = k₁ + (k₂ - k₁))] at hadd⟩
          · exact Or.inl ⟨k₁ - k₂, by
              have hadd := iterate_applyNat_add p hp k₂ (k₁ - k₂)
              rwa [← (by omega : k₁ = k₂ + (k₁ - k₂))] at hadd⟩
      exact (hpair a b).elim (fun h ↦ Or.inl (nhdsKer_subset_iff_primalTopology.mpr h))
        (fun h ↦ Or.inr (nhdsKer_subset_iff_primalTopology.mpr h))

/-- The canonical carrier $\mathbb{Z}^- \cup \mathbb{Z}_m = \{i \in \mathbb{Z} \mid i < m\}$. -/
abbrev ZNegUnionFin (m : ℕ) : Type := {i : ℤ // i < (m : ℤ)}

/-- Extensionality for `ZNegUnionFin`. -/
@[ext]
lemma ZNegUnionFin.ext {m : ℕ} {x y : ZNegUnionFin m} (h : x.1 = y.1) : x = y := Subtype.ext h

/-- Canonical self-map on `ZNegUnionFin` $m$: $i \mapsto i + 1$ for $i < 0$, $(i + 1) \bmod m$
for $0 \le i < m$. -/
def tailCycleMap (m : ℕ) (hm : 0 < m) (x : ZNegUnionFin m) : ZNegUnionFin m :=
  if _ : x.1 < 0 then ⟨x.1 + 1, by omega⟩
  else ⟨(x.1 + 1) % (m : ℤ), Int.emod_lt_of_pos _ (by omega)⟩

/-- Evaluation of `tailCycleMap` on negative integers. -/
lemma tailCycleMap_of_neg {m : ℕ} (hm : 0 < m) {x : ZNegUnionFin m} (hx : x.1 < 0) :
    (tailCycleMap m hm x).1 = x.1 + 1 := by dsimp only [tailCycleMap]; split_ifs; rfl

/-- Evaluation of `tailCycleMap` on nonnegative elements of `ZNegUnionFin` $m$. -/
lemma tailCycleMap_of_nonneg {m : ℕ} (hm : 0 < m) {x : ZNegUnionFin m} (hx : 0 ≤ x.1) :
    (tailCycleMap m hm x).1 = (x.1 + 1) % (m : ℤ) := by
  dsimp only [tailCycleMap]; split_ifs with h <;> first | omega | rfl

/-- The shift $i \mapsto i + 1$ on $\mathbb{Z}$ is topologically ergodic in its primal topology. -/
theorem isTopologicallyErgodic_primalTopology_add_one_int :
    @IsTopologicallyErgodic ℤ (primalTopology (· + 1)) (· + 1) := by
  rw [isTopologicallyErgodic_primalTopology_iff_surjective_nhdsKer_total]
  have hiter : ∀ (k : ℕ) (a : ℤ), ((fun n : ℤ ↦ n + 1)^[k]) a = a + (k : ℤ) := fun k a ↦ by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', ih]; omega
  refine ⟨fun y ↦ ⟨y - 1, by dsimp only; omega⟩, fun a b ↦ (le_total a b).elim
    (fun h ↦ Or.inl (nhdsKer_subset_iff_primalTopology.mpr ⟨(b - a).toNat, by rw [hiter]; omega⟩))
    (fun h ↦ Or.inr (nhdsKer_subset_iff_primalTopology.mpr ⟨(a - b).toNat, by rw [hiter]; omega⟩))⟩

/-- The shift $i \mapsto i + 1$ on $\mathbb{Z}$ is not transitive in its primal topology. -/
theorem not_isMartinsTransitive_primalTopology_add_one_int :
    ¬ @IsMartinsTransitive ℤ (primalTopology (· + 1)) (· + 1) := by
  rw [isMartinsTransitive_primalTopology_iff]; exact fun ⟨x, hx, _⟩ ↦
    Dynamics.not_hasPeriodicPoint_succ_int ⟨x, hx⟩

/-- For $m > 0$, $z \mapsto z + 1$ on $\mathrm{ZMod}\;m$ is transitive in its primal topology. -/
theorem isMartinsTransitive_primalTopology_add_one_zmod {m : ℕ} (hm : 0 < m) :
    @IsMartinsTransitive (ZMod m) (primalTopology (· + 1)) (· + 1) :=
  (isMartinsTransitive_primalTopology_iff_exists_equiv_zmod (· + 1)).mpr
    ⟨m, hm, Equiv.refl _, fun _ ↦ rfl⟩

/-- For $m > 0$, $z \mapsto z + 1$ on $\mathrm{ZMod}\;m$ is topologically ergodic in primal
topology. -/
theorem isTopologicallyErgodic_primalTopology_add_one_zmod {m : ℕ} (hm : 0 < m) :
    @IsTopologicallyErgodic (ZMod m) (primalTopology (· + 1)) (· + 1) :=
  let : TopologicalSpace (ZMod m) := primalTopology (· + 1)
  (isMartinsTransitive_primalTopology_add_one_zmod hm).isTopologicallyErgodic

private lemma tailCycleMap_iterate_zero {m : ℕ} (hm : 0 < m) (k : ℕ) :
    ((tailCycleMap m hm)^[k] (⟨0, by omega⟩ : ZNegUnionFin m)).1 = ((k % m : ℕ) : ℤ) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', tailCycleMap_of_nonneg hm (by rw [ih]; omega), ih,
      show ((k % m : ℕ) : ℤ) + 1 = ((k % m + 1 : ℕ) : ℤ) by omega,
      ← Int.natCast_emod, Nat.mod_add_mod]

/-- For $m > 0$, `tailCycleMap` $m$ is topologically ergodic in its primal topology. -/
theorem isTopologicallyErgodic_primalTopology_tailCycleMap {m : ℕ} (hm : 0 < m) :
    @IsTopologicallyErgodic (ZNegUnionFin m) (primalTopology (tailCycleMap m hm))
      (tailCycleMap m hm) := by
  let : Nonempty (ZNegUnionFin m) := ⟨⟨0, by omega⟩⟩
  rw [isTopologicallyErgodic_primalTopology_iff_orbit_union_preorbit]
  let s : ℕ → ZNegUnionFin m := fun k ↦ ⟨-(k : ℤ), by omega⟩
  have hsucc : ∀ k : ℕ, tailCycleMap m hm (s (k + 1)) = s k := fun k ↦
    ZNegUnionFin.ext (by rw [tailCycleMap_of_neg hm (by dsimp [s]; omega)]; dsimp [s]; omega)
  refine ⟨⟨0, by omega⟩, Preorbit.infiniteOfSeq s rfl hsucc,
    Preorbit.isInfinite_infiniteOfSeq s rfl hsucc, Set.eq_univ_of_forall fun u ↦ ?_⟩
  by_cases hu : u.1 < 0
  · refine Or.inr ?_; rw [Preorbit.range_infiniteOfSeq]
    exact ⟨(-u.1).toNat, ZNegUnionFin.ext (by dsimp [s]; omega)⟩
  · refine Or.inl ⟨u.1.toNat, ZNegUnionFin.ext ?_⟩; dsimp only
    rw [tailCycleMap_iterate_zero hm, Nat.mod_eq_of_lt (by have := u.2; omega)]; omega

/-- For $m > 0$, `tailCycleMap` $m$ is not transitive in its primal topology. -/
theorem not_isMartinsTransitive_primalTopology_tailCycleMap {m : ℕ} (hm : 0 < m) :
    ¬ @IsMartinsTransitive (ZNegUnionFin m) (primalTopology (tailCycleMap m hm))
      (tailCycleMap m hm) := by
  rw [isMartinsTransitive_primalTopology_iff]; rintro ⟨x, hx, huniv⟩
  have hfin : Finite (ZNegUnionFin m) :=
    Set.finite_univ_iff.mp (huniv ▸ finite_orbit_of_mem_periodicPts hx)
  have hinf : Infinite (ZNegUnionFin m) :=
    Infinite.of_injective (fun k : ℕ ↦ (⟨-(k : ℤ), by omega⟩ : ZNegUnionFin m))
      fun a b hab ↦ by have hval := congrArg Subtype.val hab; dsimp only at hval; omega
  exact hinf.not_finite hfin

/-- A map conjugate to $i \mapsto i + 1$ on $\mathbb{Z}$ is not transitive in primal topology. -/
theorem not_isMartinsTransitive_of_conj_add_one_int {f : X → X}
    (e : X ≃ ℤ) (hconj : ∀ x, e (f x) = e x + 1) : ¬ @IsMartinsTransitive X (primalTopology f) f :=
  fun h ↦ not_isMartinsTransitive_primalTopology_add_one_int
    ((@isMartinsTransitive_conj X ℤ (primalTopology f) (primalTopology (· + 1)) f (· + 1)
      (homeomorph_primalTopology_of_conj e hconj) hconj).mpr h)

/-- A map conjugate to `tailCycleMap` $m$ ($m > 0$) is not transitive in its primal topology. -/
theorem not_isMartinsTransitive_of_conj_tailCycleMap {f : X → X} {m : ℕ} (hm : 0 < m)
    (e : X ≃ ZNegUnionFin m) (hconj : ∀ x, e (f x) = tailCycleMap m hm (e x)) :
    ¬ @IsMartinsTransitive X (primalTopology f) f :=
  fun h ↦ not_isMartinsTransitive_primalTopology_tailCycleMap hm
    ((@isMartinsTransitive_conj X (ZNegUnionFin m) (primalTopology f)
      (primalTopology (tailCycleMap m hm)) f (tailCycleMap m hm)
      (homeomorph_primalTopology_of_conj e hconj) hconj).mpr h)

private lemma exists_equiv_int_of_surjective_nhdsKer_total_no_periodicPts [Nonempty X] {f : X → X}
    (hsurj : Function.Surjective f)
    (htot : ∀ x y : X, @nhdsKer X (primalTopology f) {x} ⊆ @nhdsKer X (primalTopology f) {y} ∨
      @nhdsKer X (primalTopology f) {y} ⊆ @nhdsKer X (primalTopology f) {x})
    (hper : ¬ (Function.periodicPts f).Nonempty) : ∃ e : X ≃ ℤ, ∀ x, e (f x) = e x + 1 := by
  have hstep : ∀ a b : X, f a = f b → (∃ k : ℕ, f^[k] a = b) → a = b := by
    rintro a b hab ⟨k, hk⟩; cases k with
    | zero => exact hk
    | succ k =>
      exfalso; refine hper ⟨f a, k + 1, Nat.succ_pos k, ?_⟩; change f^[k + 1] (f a) = f a
      rw [Function.iterate_succ_apply] at hk; rw [Function.iterate_succ_apply', hk]; exact hab.symm
  have hinj : Function.Injective f := fun a b hab ↦
    (htot a b).elim (fun h ↦ hstep a b hab (nhdsKer_subset_iff_primalTopology.mp h))
      (fun h ↦ (hstep b a hab.symm (nhdsKer_subset_iff_primalTopology.mp h)).symm)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hall : ∀ x : X, x ∈ Dynamics.funcGraphComp f x₀ := fun x ↦
    (htot x₀ x).elim (fun h ↦ let ⟨k, hk⟩ := nhdsKer_subset_iff_primalTopology.mp h; ⟨k, 0, hk⟩)
      (fun h ↦ let ⟨k, hk⟩ := nhdsKer_subset_iff_primalTopology.mp h; ⟨0, k, hk.symm⟩)
  rcases Dynamics.funcGraphComp_cycle_or_intChain_of_bijective ⟨hinj, hsurj⟩ x₀ with
    ⟨i₀, _, k, hk0, hk, _⟩ | ⟨_, _, eC, heC⟩
  · exact False.elim (hper ⟨i₀, k, hk0, hk⟩)
  · let eUniv : X ≃ Dynamics.funcGraphComp f x₀ :=
      ⟨fun x ↦ ⟨x, hall x⟩, fun u ↦ u.1, fun _ ↦ rfl, fun _ ↦ rfl⟩
    let e : X ≃ ℤ := eUniv.trans eC.symm; refine ⟨e, fun x ↦ ?_⟩; apply eC.injective
    have he1 := heC (eC.symm (eUniv x)); rw [eC.apply_symm_apply] at he1; apply Subtype.ext
    simpa only [e, Equiv.trans_apply, eC.apply_symm_apply, eUniv, Equiv.coe_fn_mk] using he1

private lemma exists_equiv_zNegUnionFin_of_ergodic_periodic_ne_univ {f : X → X}
    (hsurj : Function.Surjective f)
    (htot : ∀ x y : X, @nhdsKer X (primalTopology f) {x} ⊆ @nhdsKer X (primalTopology f) {y} ∨
      @nhdsKer X (primalTopology f) {y} ⊆ @nhdsKer X (primalTopology f) {x})
    {z : X} (hz : z ∈ Function.periodicPts f) (huniv : orbit f z ≠ Set.univ) :
    ∃ (m : ℕ) (hm : 0 < m) (e : X ≃ ZNegUnionFin m), ∀ x, e (f x) = tailCycleMap m hm (e x) := by
  have hex_hit : ∀ u : X, ∃ k : ℕ, f^[k] u ∈ orbit f z := fun u ↦ (htot u z).elim
    (fun h ↦ let ⟨k, hk⟩ := nhdsKer_subset_iff_primalTopology.mp h; ⟨k, hk ▸ mem_orbit_self f z⟩)
    (fun h ↦ let ⟨k, hk⟩ := nhdsKer_subset_iff_primalTopology.mp h; ⟨0, k, hk⟩)
  classical
  let d : X → ℕ := fun u ↦ Nat.find (hex_hit u)
  have hd_spec : ∀ u, f^[d u] u ∈ orbit f z := fun u ↦ Nat.find_spec (hex_hit u)
  have hd_zero : ∀ u, d u = 0 ↔ u ∈ orbit f z := fun u ↦ Nat.find_eq_zero (hex_hit u)
  have hd_iter : ∀ {u j}, j ≤ d u → d (f^[j] u) = d u - j := fun {u j} hj ↦
    le_antisymm (Nat.find_min' (hex_hit (f^[j] u))
      (by rw [← Function.iterate_add_apply, Nat.sub_add_cancel hj]; exact hd_spec u))
      (by by_contra hlt; have hlt' : d (f^[j] u) + j < d u := by omega
          exact Nat.find_min (hex_hit _) hlt'
            (by rw [Function.iterate_add_apply]; exact hd_spec (f^[j] u)))
  have hd_step : ∀ {a b : X}, b ∉ orbit f z → d a = d b → (∃ k : ℕ, f^[k] a = b) → a = b := by
    rintro a b hb hab ⟨k, rfl⟩
    have hk_lt : k < d a := by
      by_contra hge
      rw [← Nat.sub_add_cancel (by omega : d a ≤ k), Function.iterate_add_apply] at hb
      exact hb ((orbit_mapsTo f z).iterate (k - d a) (hd_spec a))
    have hd_eq := hd_iter (le_of_lt hk_lt); rw [hab] at hd_eq
    have hk0 : k = 0 := by omega
    subst hk0; rfl
  have hd_injOn : Set.InjOn d (orbit f z)ᶜ := fun u hu v hv huv ↦
    (htot u v).elim (fun h ↦ hd_step hv huv (nhdsKer_subset_iff_primalTopology.mp h))
      (fun h ↦ (hd_step hu huv.symm (nhdsKer_subset_iff_primalTopology.mp h)).symm)
  rcases (by by_contra hall; push Not at hall; exact huniv (Set.eq_univ_of_forall hall) :
    ∃ w, w ∉ orbit f z) with ⟨w, hw⟩
  have hdw_pos : 0 < d w := Nat.pos_of_ne_zero fun h0 ↦ hw ((hd_zero w).mp h0)
  let u₀ : X := f^[d w - 1] w
  have hdu₀ : d u₀ = 1 := by dsimp [u₀]; rw [hd_iter (Nat.sub_le (d w) 1)]; omega
  let z₀ : X := f u₀
  have hz₀_orb : z₀ ∈ orbit f z := by
    have hs := hd_spec w
    rwa [← Nat.sub_add_cancel hdw_pos, Nat.add_comm _ 1, Function.iterate_add_apply] at hs
  rcases mem_orbit_iff.mp hz₀_orb with ⟨r, hr_orb⟩
  have hz₀_per : z₀ ∈ Function.periodicPts f :=
    let ⟨p, hp, hzp⟩ := hz; ⟨p, hp, hr_orb ▸ hzp.apply_iterate r⟩
  have horb_eq : orbit f z₀ = orbit f z := hr_orb ▸ orbit_iterate_eq_of_mem_periodicPts hz r
  let m := Function.minimalPeriod f z₀
  have hm : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hz₀_per
  let seq : ℕ → X := Nat.rec u₀ fun _ prev ↦ (hsurj prev).choose
  have hseq_succ : ∀ k, f (seq (k + 1)) = seq k := fun k ↦ (hsurj (seq k)).choose_spec
  have hseq_d : ∀ k, d (seq k) = k + 1 := fun k ↦ by
    induction k with
    | zero => exact hdu₀
    | succ k ih =>
      have hnot : seq (k + 1) ∉ orbit f z := fun hm ↦ by
        have := (hd_zero (seq k)).mpr (hseq_succ k ▸ orbit_mapsTo f z hm); omega
      have hstep := hd_iter (j := 1) (Nat.pos_of_ne_zero fun h0 ↦ hnot ((hd_zero _).mp h0))
      rw [Function.iterate_one, hseq_succ k, ih] at hstep; omega
  have hseq_not : ∀ k, seq k ∉ orbit f z := fun k hm ↦ by
    have := (hd_zero (seq k)).mpr hm; have := hseq_d k; omega
  let φ : ZNegUnionFin m → X := fun i ↦
    if i.1 < 0 then seq ((-i.1 - 1).toNat) else f^[i.1.toNat] z₀
  have hφ_conj : ∀ i, f (φ i) = φ (tailCycleMap m hm i) := fun i ↦ by
    by_cases hi : i.1 < 0
    · rw [show φ i = seq ((-i.1 - 1).toNat) from ite_eq_left hi]
      by_cases hi1 : i.1 = -1
      · have htc : tailCycleMap m hm i = ⟨0, by omega⟩ :=
          ZNegUnionFin.ext (by rw [tailCycleMap_of_neg hm hi, hi1]; ring)
        rw [show (-i.1 - 1).toNat = 0 by omega, htc]; change f u₀ = φ ⟨0, by omega⟩
        dsimp only [φ]; rw [ite_eq_right (by omega : ¬ (0 : ℤ) < 0)]; rfl
      · dsimp only [φ]; rw [tailCycleMap_of_neg hm hi, ite_eq_left (by omega : i.1 + 1 < 0),
          show (-i.1 - 1).toNat = (-(i.1 + 1) - 1).toNat + 1 by omega, hseq_succ]
    · have htc_val := tailCycleMap_of_nonneg hm (by omega : 0 ≤ i.1)
      have htc_nn : ¬ (tailCycleMap m hm i).1 < 0 := by
        rw [htc_val]; have := Int.emod_nonneg (i.1 + 1) (by omega : (m : ℤ) ≠ 0); omega
      have hmod : ((i.1 + 1) % (m : ℤ)).toNat = (i.1.toNat + 1) % m := by
        rw [show i.1 + 1 = ((i.1.toNat + 1 : ℕ) : ℤ) by omega, ← Int.natCast_emod,
          Int.toNat_natCast]
      dsimp only [φ]; rw [ite_eq_right hi, ite_eq_right htc_nn, htc_val, hmod,
        Function.iterate_mod_minimalPeriod_eq, Function.iterate_succ_apply']
  have hφ_mem : ∀ {i : ZNegUnionFin m}, 0 ≤ i.1 → φ i ∈ orbit f z := fun {i} hi ↦ by
    rw [← horb_eq]; dsimp only [φ]; rw [ite_eq_right (by omega : ¬ i.1 < 0)]; exact ⟨_, rfl⟩
  have hφ_not : ∀ {i : ZNegUnionFin m}, i.1 < 0 → φ i ∉ orbit f z := fun {i} hi ↦ by
    dsimp only [φ]; rw [ite_eq_left hi]; exact hseq_not _
  have hφ_bij : Function.Bijective φ := ⟨fun i j hij ↦ by
    by_cases hi : i.1 < 0 <;> by_cases hj : j.1 < 0
    · have hij' : seq ((-i.1 - 1).toNat) = seq ((-j.1 - 1).toNat) := by
        simpa only [φ, ite_eq_left hi, ite_eq_left hj] using hij
      have hd_eq : (-i.1 - 1).toNat + 1 = (-j.1 - 1).toNat + 1 := by rw [← hseq_d, ← hseq_d, hij']
      exact ZNegUnionFin.ext (by omega)
    · exact False.elim (hφ_not hi (hij ▸ hφ_mem (by omega)))
    · exact False.elim (hφ_not hj (hij.symm ▸ hφ_mem (by omega)))
    · have hij' : f^[i.1.toNat] z₀ = f^[j.1.toNat] z₀ := by
        simpa only [φ, ite_eq_right hi, ite_eq_right hj] using hij
      exact ZNegUnionFin.ext (by
        have := Function.iterate_injOn_Iio_minimalPeriod
          (by have := i.2; omega : i.1.toNat < m) (by have := j.2; omega : j.1.toNat < m) hij'
        omega), fun x ↦ by
    by_cases hx : x ∈ orbit f z
    · rcases mem_orbit_iff.mp (horb_eq.symm ▸ hx) with ⟨k, rfl⟩
      refine ⟨⟨((k % m : ℕ) : ℤ), by exact_mod_cast Nat.mod_lt k hm⟩, ?_⟩; dsimp only [φ]
      rw [ite_eq_right (by omega : ¬ (((k % m : ℕ) : ℤ) < 0)), Int.toNat_natCast,
        Function.iterate_mod_minimalPeriod_eq]
    · have hdx_pos : 0 < d x := Nat.pos_of_ne_zero fun h0 ↦ hx ((hd_zero x).mp h0)
      have hseq_eq : seq (d x - 1) = x := hd_injOn (hseq_not _) hx (by rw [hseq_d]; omega)
      refine ⟨⟨-(d x - 1 : ℤ) - 1, by omega⟩, ?_⟩; dsimp only [φ]
      rw [ite_eq_left (by omega : -(d x - 1 : ℤ) - 1 < 0),
        show (-(-(d x - 1 : ℤ) - 1) - 1).toNat = d x - 1 by omega, hseq_eq]⟩
  let e : X ≃ ZNegUnionFin m := (Equiv.ofBijective φ hφ_bij).symm; refine ⟨m, hm, e, fun x ↦ ?_⟩
  have hx : φ (e x) = x := (Equiv.ofBijective φ hφ_bij).apply_symm_apply x
  have hfx : f x = φ (tailCycleMap m hm (e x)) := by rw [← hφ_conj (e x), hx]
  rw [hfx]; exact (Equiv.ofBijective φ hφ_bij).symm_apply_apply (tailCycleMap m hm (e x))

/-- Three-kind classification of topologically ergodic self-maps in `primalTopology` $f$. -/
theorem isTopologicallyErgodic_primalTopology_classification [Nonempty X] (f : X → X) :
    @IsTopologicallyErgodic X (primalTopology f) f ↔
      (∃ e : X ≃ ℤ, ∀ x, e (f x) = e x + 1) ∨
      (∃ (m : ℕ), 0 < m ∧ ∃ e : X ≃ ZMod m, ∀ x, e (f x) = e x + 1) ∨
      (∃ (m : ℕ) (hm : 0 < m) (e : X ≃ ZNegUnionFin m),
        ∀ x, e (f x) = tailCycleMap m hm (e x)) := by
  constructor
  · intro hf; rcases (isTopologicallyErgodic_primalTopology_iff_surjective_nhdsKer_total f).mp hf
      with ⟨hsurj, htot⟩
    by_cases hper : (Function.periodicPts f).Nonempty
    · rcases hper with ⟨z, hz⟩; by_cases huniv : orbit f z = Set.univ
      · exact Or.inr (Or.inl ((isMartinsTransitive_primalTopology_iff_exists_equiv_zmod f).mp
          ((isMartinsTransitive_primalTopology_iff f).mpr ⟨z, hz, huniv⟩)))
      · exact Or.inr (Or.inr
          (exists_equiv_zNegUnionFin_of_ergodic_periodic_ne_univ hsurj htot hz huniv))
    · exact Or.inl (exists_equiv_int_of_surjective_nhdsKer_total_no_periodicPts hsurj htot hper)
  · rintro (⟨e, hc⟩ | ⟨m, hm, e, hc⟩ | ⟨m, hm, e, hc⟩)
    · exact (@isTopologicallyErgodic_conj X ℤ (primalTopology f) (primalTopology (· + 1)) f
        (· + 1) (homeomorph_primalTopology_of_conj e hc) hc).mp
        isTopologicallyErgodic_primalTopology_add_one_int
    · exact (@isTopologicallyErgodic_conj X (ZMod m) (primalTopology f) (primalTopology (· + 1)) f
        (· + 1) (homeomorph_primalTopology_of_conj e hc) hc).mp
        (isTopologicallyErgodic_primalTopology_add_one_zmod hm)
    · exact (@isTopologicallyErgodic_conj X (ZNegUnionFin m) (primalTopology f)
        (primalTopology (tailCycleMap m hm)) f (tailCycleMap m hm)
        (homeomorph_primalTopology_of_conj e hc) hc).mp
        (isTopologicallyErgodic_primalTopology_tailCycleMap hm)

/-- In `primalTopology` $f$, `IsTopologicallyErgodic` is equivalent to `IsStronglyMixing`. -/
theorem isTopologicallyErgodic_iff_isStronglyMixing_primalTopology (f : X → X) :
    @IsTopologicallyErgodic X (primalTopology f) f ↔ @IsStronglyMixing X (primalTopology f) f := by
  let : TopologicalSpace X := primalTopology f
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.isWeaklyMixing.isTopologicallyErgodic⟩
  rw [isTopologicallyErgodic_primalTopology_iff_surjective_nhdsKer_total] at hf
  rw [isStronglyMixing_iff]; intro U V hU hUne hV hVne
  rw [hittingTimes_eq_univ_of_surjective_nhdsKer_total hf.1 hf.2 hU hUne hV hVne, Set.compl_univ]
  exact Set.finite_empty

/-- In `primalTopology` $f$, `IsTopologicallyErgodic` is equivalent to `IsWeaklyMixing`. -/
theorem isTopologicallyErgodic_iff_isWeaklyMixing_primalTopology (f : X → X) :
    @IsTopologicallyErgodic X (primalTopology f) f ↔ @IsWeaklyMixing X (primalTopology f) f :=
  let : TopologicalSpace X := primalTopology f
  ⟨fun hf ↦ ((isTopologicallyErgodic_iff_isStronglyMixing_primalTopology f).mp hf).isWeaklyMixing,
   fun hf ↦ hf.isTopologicallyErgodic⟩

/-- In `primalTopology` $f$, `IsWeaklyMixing` is equivalent to `IsStronglyMixing`. -/
theorem isWeaklyMixing_iff_isStronglyMixing_primalTopology (f : X → X) :
    @IsWeaklyMixing X (primalTopology f) f ↔ @IsStronglyMixing X (primalTopology f) f :=
  let : TopologicalSpace X := primalTopology f
  ⟨fun hf ↦ (isTopologicallyErgodic_iff_isStronglyMixing_primalTopology f).mp
    hf.isTopologicallyErgodic, fun hf ↦ hf.isWeaklyMixing⟩

end TransitivityErgodicityAndMixing

section ProximalRelationAndConnectedComponents

variable {X : Type*}

/-- Preorder $x \triangleleft y$: $\exists m, n \in \mathbb{N},\, m \le n \land f^{[m]}(x) =
f^{[n]}(y)$. -/
def triRel (f : X → X) (x y : X) : Prop := ∃ m n : ℕ, m ≤ n ∧ f^[m] x = f^[n] y

/-- Definitional unfolding of `triRel`. -/
lemma triRel_def (f : X → X) (x y : X) :
    triRel f x y = (∃ m n : ℕ, m ≤ n ∧ f^[m] x = f^[n] y) := rfl

/-- Membership characterization of `triRel`. -/
@[simp, grind =]
lemma triRel_iff {f : X → X} {x y : X} : triRel f x y ↔ ∃ m n : ℕ, m ≤ n ∧ f^[m] x = f^[n] y :=
  Iff.rfl

/-- Reflexivity of `triRel`. -/
theorem triRel_refl (f : X → X) (x : X) : triRel f x x := ⟨0, 0, le_rfl, rfl⟩

/-- Transitivity of `triRel`. -/
theorem triRel_trans {f : X → X} {x y z : X} (hxy : triRel f x y) (hyz : triRel f y z) :
    triRel f x z := by
  rcases hxy with ⟨m₁, n₁, _, h1⟩; rcases hyz with ⟨m₂, n₂, _, h2⟩
  exact ⟨m₂ + m₁, n₁ + n₂, by omega, by
    rw [Function.iterate_add_apply, h1, ← Function.iterate_add_apply, add_comm m₂ n₁,
      Function.iterate_add_apply, h2, ← Function.iterate_add_apply]⟩

/-- As relations on $X$, `Dynamics.FuncGraphRel` $f$ equals `triRel` $f$ union its converse. -/
theorem funcGraphRel_iff_triRel_or_symm (f : X → X) (x y : X) :
    Dynamics.FuncGraphRel f x y ↔ triRel f x y ∨ triRel f y x := by
  rw [Dynamics.funcGraphRel_iff, triRel_iff, triRel_iff]
  exact ⟨fun ⟨m, n, hmn⟩ ↦ (le_total m n).elim (fun h ↦ Or.inl ⟨m, n, h, hmn⟩)
    (fun h ↦ Or.inr ⟨n, m, h, hmn.symm⟩), fun h ↦ h.elim (fun ⟨m, n, _, e⟩ ↦ ⟨m, n, e⟩)
    (fun ⟨m, n, _, e⟩ ↦ ⟨n, m, e.symm⟩)⟩

/-- In `primalQuasiUniformity` $f$, the set of proximal pairs coincides with `triRel` $f$. -/
theorem proximalSet_primalQuasiUniformity_eq_triRel (f : X → X) :
    proximalSet (primalQuasiUniformity f) f = {p : X × X | triRel f p.1 p.2} := by
  let : TopologicalSpace X := primalTopology f
  ext ⟨x, y⟩; rw [mem_proximalSet_iff_forall_ge, Set.mem_ofPred_eq, triRel_iff]; constructor
  · intro hp
    rcases hp (QuasiUniformity.specializationEntourage X)
      (QuasiUniformity.mem_specializationQuasiUniformity.mpr Set.Subset.rfl) 0 with ⟨m, _, hm⟩
    rw [specializationEntourage_eq_nhdsKer] at hm
    rcases mem_nhdsKer_singleton_primalTopology.mp hm with ⟨k, hk⟩
    exact ⟨m, k + m, Nat.le_add_left m k, (Function.iterate_add_apply f k m y ▸ hk).symm⟩
  · rintro ⟨m, n, hmn, hxy⟩ U hU N
    refine ⟨max m N, le_max_right m N, mem_primalQuasiUniformity_iff.mp hU _ _ ⟨n - m, ?_⟩⟩
    rw [← Function.iterate_add_apply, (by omega : n - m + max m N = max m N - m + n),
      Function.iterate_add_apply, ← hxy, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (le_max_left m N)]

/-- In `primalQuasiUniformity` $f$, asymptotic pairs coincide with `triRel` $f$. -/
theorem asymptoticSet_primalQuasiUniformity_eq_triRel (f : X → X) :
    asymptoticSet (primalQuasiUniformity f) f = {p : X × X | triRel f p.1 p.2} :=
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f
  (proximalSet_eq_asymptoticSet_specialization (continuous_self_primalTopology f)).symm.trans
    (proximalSet_primalQuasiUniformity_eq_triRel f)

/-- In `primalQuasiUniformity` $f$, syndetically proximal pairs equal `triRel` $f$. -/
theorem syProximalSet_primalQuasiUniformity_eq_triRel (f : X → X) :
    syProximalSet (primalQuasiUniformity f) f = {p : X × X | triRel f p.1 p.2} :=
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f
  (syProximalSet_eq_proximalSet_specialization (continuous_self_primalTopology f)).trans
    (proximalSet_primalQuasiUniformity_eq_triRel f)

/-- Asymptotic, syndetically proximal, and proximal sets in `primalQuasiUniformity` $f$ coincide
with `triRel` $f$. -/
theorem asymptotic_syProximal_proximal_primalQuasiUniformity_eq (f : X → X) :
    asymptoticSet (primalQuasiUniformity f) f = syProximalSet (primalQuasiUniformity f) f ∧
      syProximalSet (primalQuasiUniformity f) f = proximalSet (primalQuasiUniformity f) f ∧
      proximalSet (primalQuasiUniformity f) f = {p : X × X | triRel f p.1 p.2} := by
  rw [asymptoticSet_primalQuasiUniformity_eq_triRel,
    syProximalSet_primalQuasiUniformity_eq_triRel, proximalSet_primalQuasiUniformity_eq_triRel]
  exact ⟨rfl, rfl, rfl⟩

/-- On a component $C$ of $(X, \tau_f)$, `Dynamics.FuncGraphRel` on $C$ is $C \times C$. -/
theorem funcGraphRel_inter_prod_eq_of_mem_range_connectedComponent (f : X → X) {C : Set X}
    (hC : C ∈ Set.range (@connectedComponent X (primalTopology f))) :
    {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ Dynamics.FuncGraphRel f p.1 p.2} = C ×ˢ C := by
  rw [range_connectedComponent_primalTopology_eq_range_funcGraphComp] at hC
  rcases hC with ⟨x₀, rfl⟩; ext ⟨a, b⟩
  simp only [Set.mem_ofPred_eq, Set.mem_prod, Dynamics.mem_funcGraphComp_iff]
  exact ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨ha, hb⟩ ↦
    ⟨ha, hb, Dynamics.funcGraphRel_trans (Dynamics.funcGraphRel_symm ha) hb⟩⟩

/-- On a component $C$ of $(X, \tau_f)$, `triRel` on $C$ is $C \times C$ iff $C$ meets
`Function.periodicPts` $f$. -/
theorem triRel_inter_prod_eq_iff_exists_periodicPts (f : X → X) {C : Set X}
    (hC : C ∈ Set.range (@connectedComponent X (primalTopology f))) :
    {p : X × X | p.1 ∈ C ∧ p.2 ∈ C ∧ triRel f p.1 p.2} = C ×ˢ C ↔
      ∃ z ∈ C, z ∈ Function.periodicPts f := by
  rw [range_connectedComponent_primalTopology_eq_range_funcGraphComp] at hC
  have hCf := funcGraphComp_mapsTo_of_mem_range hC; constructor
  · intro heq; by_contra hnot; push Not at hnot; rcases hC with ⟨x, rfl⟩
    have hxC := Dynamics.self_mem_funcGraphComp f x
    have hmem : (x, f x) ∈ {p : X × X | p.1 ∈ Dynamics.funcGraphComp f x ∧
        p.2 ∈ Dynamics.funcGraphComp f x ∧ triRel f p.1 p.2} := heq ▸ ⟨hxC, hCf hxC⟩
    rcases hmem.2.2 with ⟨m, n, _, h⟩
    exact hnot (f^[m] x) (hCf.iterate m hxC) ⟨n + 1 - m, by omega, by
      change f^[n + 1 - m] (f^[m] x) = f^[m] x
      rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), Function.iterate_succ_apply,
        ← h]⟩
  · rintro ⟨z, hzC, hzper⟩; ext ⟨a, b⟩; simp only [Set.mem_ofPred_eq, Set.mem_prod]
    refine ⟨fun h ↦ ⟨h.1, h.2.1⟩, fun ⟨haC, hbC⟩ ↦ ⟨haC, hbC, ?_⟩⟩
    rcases exists_iterate_eq_of_mem_funcGraphComp_of_mem_periodicPts hC hzC hzper a haC with ⟨m, hm⟩
    rcases exists_iterate_eq_of_mem_funcGraphComp_of_mem_periodicPts hC hzC hzper b hbC with ⟨n, hn⟩
    rcases hzper with ⟨p, hp, hzp⟩
    exact ⟨m, n + m * p, by have := Nat.le_mul_of_pos_right m hp; omega, by
      rw [hm, add_comm n (m * p), Function.iterate_add_apply, hn, (hzp.const_mul m).eq]⟩

/-- For any compatible quasi-uniformity $\mathcal{U}$ on $(X, \tau_f)$, `triRel` $f \subseteq
\mathrm{proximalSet}\;\mathcal{U}\;f$. -/
theorem triRel_subset_proximalSet_of_isCompatibleQuasiUniformity (f : X → X)
    {𝒰 : Set (Set (X × X))}
    (h𝒰 : @QuasiUniformity.IsCompatibleQuasiUniformity X (primalTopology f) 𝒰) :
    {p : X × X | triRel f p.1 p.2} ⊆ proximalSet 𝒰 f := by
  let : TopologicalSpace X := primalTopology f
  let : AlexandrovDiscrete X := alexandrovDiscrete_primalTopology f
  have hsub := isCompatibleQuasiUniformity_subset_specializationQuasiUniformity h𝒰
  rw [← proximalSet_primalQuasiUniformity_eq_triRel f]; exact fun _ hp U hU ↦ hp U (hsub hU)

end ProximalRelationAndConnectedComponents

end Papers.arxiv_2601_15264
