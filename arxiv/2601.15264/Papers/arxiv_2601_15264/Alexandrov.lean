module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José C. Martín, "Dynamics of self-maps in
   their primal topologies", arXiv:2601.15264, https://arxiv.org/abs/2601.15264. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Topology.UniformSpace.UniversalQuasiUniformity
public import Mathlib.Topology.AlexandrovDiscrete
public import Papers.arxiv_2601_15264.Preliminaries

/-!
# Dynamics in Alexandroff Spaces

This module formalizes Section 3 (`sec-alex`, lines 144–195) of José C. Martín,
*"Dynamics of self-maps in their primal topologies"* (`arXiv:2601.15264`), in Lean with standard
axioms.

## Main declarations

- **Minimal open neighborhoods and continuity**: `mem_nhds_iff_nhdsKer_singleton_subset`,
  `image_nhdsKer_singleton_subset`, `iterate_image_nhdsKer_singleton_subset`,
  `iterate_mul_image_nhdsKer_subset`, and `iterate_mem_nhdsKer_of_mem_nhdsKer`.
- **Quasi-periodic and eventually periodic points**: `isQuasiPeriodicPt_of_iterate_mem_nhdsKer`,
  `mem_singlePreperiodicSet_of_iterate_mem_nhdsKer`, `isQuasiPeriodicPt_of_isRecurrentPt`, and
  `mem_singlePreperiodicSet_of_isRecurrentPt`.
- **Specialization quasi-uniformity**: `specializationEntourage_eq_nhdsKer`,
  `entouragePointBall_specializationEntourage`, `inducedTopology_specializationQuasiUniformity`,
  `isCompatibleQuasiUniformity_specializationQuasiUniformity`,
  `isCompatibleQuasiUniformity_subset_specializationQuasiUniformity`,
  `specializationQuasiUniformity_eq_sUnion_compatible`, and
  `specializationQuasiUniformity_eq_universalQuasiUniformity`.
- **Lyapunov stability and absence of chaos**: `isLyapunovStablePt_of_alexandrovDiscrete`,
  `isLyapunovStable_of_alexandrovDiscrete`,
  `not_isSensitiveToInitialConditions_of_alexandrovDiscrete`,
  `not_isAYChaotic_of_alexandrovDiscrete`, and `not_isDChaotic_of_alexandrovDiscrete`.
- **Asymptotic and proximal pairs**: `proximalSet_subset_asymptoticSet_specialization`,
  `asymptoticSet_eq_syProximalSet_specialization`, `syProximalSet_eq_proximalSet_specialization`,
  `proximalSet_eq_asymptoticSet_specialization`, and
  `asymptotic_syProximal_proximal_eq_specialization`.
- **Non-vacuity on Sierpiński space**: `sierpinskiTopology`, `sierpinskiTopology_isOpen_iff`,
  `sierpinski_alexandrov_nonDiscrete`, and `sierpinski_const_lyapunovStable_and_asymptotic`.

## Source correspondence

- Line 146: `nhdsKer {x}` models $V(x)$ via `mem_nhds_iff_nhdsKer_singleton_subset`,
  `image_nhdsKer_singleton_subset`, `iterate_image_nhdsKer_singleton_subset`,
  `iterate_mul_image_nhdsKer_subset`, and `iterate_mem_nhdsKer_of_mem_nhdsKer`.
- Lines 151–159 (`it-1`–`it-4`): `isQuasiPeriodicPt_of_iterate_mem_nhdsKer`,
  `mem_singlePreperiodicSet_of_iterate_mem_nhdsKer`, `isQuasiPeriodicPt_of_isRecurrentPt`, and
  `mem_singlePreperiodicSet_of_isRecurrentPt`.
- Lines 164–175 (`pro-1`): `specializationEntourage_eq_nhdsKer`,
  `entouragePointBall_specializationEntourage`, `inducedTopology_specializationQuasiUniformity`,
  `isCompatibleQuasiUniformity_specializationQuasiUniformity`,
  `isCompatibleQuasiUniformity_subset_specializationQuasiUniformity`,
  `specializationQuasiUniformity_eq_sUnion_compatible`, and
  `specializationQuasiUniformity_eq_universalQuasiUniformity`.
- Lines 178–187 (`the-3` and Remark): `isLyapunovStablePt_of_alexandrovDiscrete`,
  `isLyapunovStable_of_alexandrovDiscrete`,
  `not_isSensitiveToInitialConditions_of_alexandrovDiscrete`,
  `not_isAYChaotic_of_alexandrovDiscrete`, and `not_isDChaotic_of_alexandrovDiscrete`.
- Lines 189–194 (`the-2`): `proximalSet_subset_asymptoticSet_specialization`,
  `asymptoticSet_eq_syProximalSet_specialization`, `syProximalSet_eq_proximalSet_specialization`,
  `proximalSet_eq_asymptoticSet_specialization`, and
  `asymptotic_syProximal_proximal_eq_specialization`.
-/

@[expose] public section

namespace Papers.arxiv_2601_15264

open Set Function Filter
open scoped Topology

section SmallestNeighborhoodAndContinuity

variable {X Y : Type*}

/-- In an Alexandroff space, $U$ is a neighborhood of $x$ if and only if the minimal open set
`nhdsKer {x}` is contained in $U$. -/
theorem mem_nhds_iff_nhdsKer_singleton_subset [TopologicalSpace X] [AlexandrovDiscrete X]
    {x : X} {U : Set X} :
    U ∈ 𝓝 x ↔ nhdsKer {x} ⊆ U :=
  nhdsKer_singleton_subset_iff_mem_nhds.symm

/-- Every continuous map $f : X \to Y$ satisfies $f(\mathrm{nhdsKer}\;\{x\}) \subseteq
\mathrm{nhdsKer}\;\{f(x)\}$. -/
theorem image_nhdsKer_singleton_subset [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} (hf : Continuous f) (x : X) :
    f '' nhdsKer {x} ⊆ nhdsKer {f x} := by
  rintro _ ⟨y, hy, rfl⟩
  exact mem_nhdsKer_singleton.mpr ((mem_nhdsKer_singleton.mp hy).map hf)

/-- Every continuous self-map $f : X \to X$ satisfies $f^{[k]}(\mathrm{nhdsKer}\;\{x\}) \subseteq
\mathrm{nhdsKer}\;\{f^{[k]}(x)\}$ for all $k \in \mathbb{N}$. -/
theorem iterate_image_nhdsKer_singleton_subset [TopologicalSpace X]
    {f : X → X} (hf : Continuous f) (k : ℕ) (x : X) :
    f^[k] '' nhdsKer {x} ⊆ nhdsKer {f^[k] x} :=
  image_nhdsKer_singleton_subset (hf.iterate k) x

/-- In an Alexandroff space, if $f : X \to X$ is continuous and $f^{[k]}(x) \in
\mathrm{nhdsKer}\;\{x\}$, then $f^{[m k]}(\mathrm{nhdsKer}\;\{x\}) \subseteq
\mathrm{nhdsKer}\;\{x\}$ for every $m \in \mathbb{N}$. -/
theorem iterate_mul_image_nhdsKer_subset [TopologicalSpace X] [AlexandrovDiscrete X]
    {f : X → X} (hf : Continuous f) {x : X} {k : ℕ} (hk : f^[k] x ∈ nhdsKer {x}) (m : ℕ) :
    f^[m * k] '' nhdsKer {x} ⊆ nhdsKer {x} := by
  have hstep : f^[k] '' nhdsKer {x} ⊆ nhdsKer {x} := by
    refine (iterate_image_nhdsKer_singleton_subset hf k x).trans ?_
    exact isOpen_nhdsKer.nhdsKer_subset.mpr (Set.singleton_subset_iff.mpr hk)
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_mul, Function.iterate_add, Set.image_comp]
    exact (Set.image_mono hstep).trans ih

/-- In an Alexandroff space, if $f : X \to X$ is continuous and $f^{[k]}(x) \in
\mathrm{nhdsKer}\;\{x\}$, then $f^{[m k]}(x) \in \mathrm{nhdsKer}\;\{x\}$ for every
$m \in \mathbb{N}$. -/
theorem iterate_mem_nhdsKer_of_mem_nhdsKer [TopologicalSpace X] [AlexandrovDiscrete X]
    {f : X → X} (hf : Continuous f) {x : X} {k : ℕ} (hk : f^[k] x ∈ nhdsKer {x}) (m : ℕ) :
    f^[m * k] x ∈ nhdsKer {x} :=
  iterate_mul_image_nhdsKer_subset hf hk m
    (Set.mem_image_of_mem _ (subset_nhdsKer (Set.mem_singleton x)))

end SmallestNeighborhoodAndContinuity

section AlexandrovQuasiPeriodicAndEventuallyPeriodic

variable {X : Type*} [TopologicalSpace X] [AlexandrovDiscrete X]

/-- In an Alexandroff space, if a continuous self-map $f$ satisfies $f^{[k]}(x) \in
\mathrm{nhdsKer}\;\{x\}$ for some $k > 0$, then $x$ is quasi-periodic for $f$. -/
theorem isQuasiPeriodicPt_of_iterate_mem_nhdsKer {f : X → X} (hf : Continuous f) {x : X}
    (hx : ∃ k : ℕ, 0 < k ∧ f^[k] x ∈ nhdsKer {x}) :
    IsQuasiPeriodicPt f x := by
  rcases hx with ⟨k, hkpos, hk⟩
  rw [isQuasiPeriodicPt_iff]
  intro U hU
  refine ⟨k, hkpos, fun m ↦ ?_⟩
  rw [Dynamics.mem_returnTimes_iff, Nat.mul_comm]
  exact mem_nhds_iff_nhdsKer_singleton_subset.mp hU (iterate_mem_nhdsKer_of_mem_nhdsKer hf hk m)

/-- In an Alexandroff space, if a continuous self-map $f$ satisfies $f^{[k]}(x) \in
\mathrm{nhdsKer}\;\{x\}$ for some $k > 0$ and $\mathrm{nhdsKer}\;\{x\}$ is finite, then $x$ is
eventually periodic (`Dynamics.singlePreperiodicSet`). -/
theorem mem_singlePreperiodicSet_of_iterate_mem_nhdsKer {f : X → X} (hf : Continuous f) {x : X}
    (hx : ∃ k : ℕ, 0 < k ∧ f^[k] x ∈ nhdsKer {x}) (hfin : (nhdsKer {x}).Finite) :
    x ∈ Dynamics.singlePreperiodicSet f := by
  rcases hx with ⟨k, hkpos, hk⟩
  rw [← Dynamics.singlePreperiodicSet_iterate f hkpos,
    Dynamics.mem_singlePreperiodicSet_iff_finite_range]
  refine hfin.subset ?_
  rintro _ ⟨m, rfl⟩
  dsimp only
  rw [← Function.iterate_mul, Nat.mul_comm]
  exact iterate_mem_nhdsKer_of_mem_nhdsKer hf hk m

/-- Every recurrent point of a continuous self-map on an Alexandroff space is quasi-periodic. -/
theorem isQuasiPeriodicPt_of_isRecurrentPt {f : X → X} (hf : Continuous f) {x : X}
    (hx : Dynamics.IsRecurrentPt f x) :
    IsQuasiPeriodicPt f x := by
  have hnhds : nhdsKer {x} ∈ 𝓝 x := isOpen_nhdsKer.mem_nhds (subset_nhdsKer (Set.mem_singleton x))
  rcases Dynamics.isRecurrentPt_iff_forall_nhds.mp hx (nhdsKer {x}) hnhds 1 with ⟨k, hk1, hfk⟩
  exact isQuasiPeriodicPt_of_iterate_mem_nhdsKer hf ⟨k, hk1, hfk⟩

/-- Every recurrent point $x$ of a continuous self-map on an Alexandroff space whose minimal open
neighborhood $\mathrm{nhdsKer}\;\{x\}$ is finite is eventually periodic. -/
theorem mem_singlePreperiodicSet_of_isRecurrentPt {f : X → X} (hf : Continuous f) {x : X}
    (hx : Dynamics.IsRecurrentPt f x) (hfin : (nhdsKer {x}).Finite) :
    x ∈ Dynamics.singlePreperiodicSet f := by
  have hnhds : nhdsKer {x} ∈ 𝓝 x := isOpen_nhdsKer.mem_nhds (subset_nhdsKer (Set.mem_singleton x))
  rcases Dynamics.isRecurrentPt_iff_forall_nhds.mp hx (nhdsKer {x}) hnhds 1 with ⟨k, hk1, hfk⟩
  exact mem_singlePreperiodicSet_of_iterate_mem_nhdsKer hf ⟨k, hk1, hfk⟩ hfin

end AlexandrovQuasiPeriodicAndEventuallyPeriodic

section SpecializationQuasiUniformityCompatibility

variable {X : Type*} [TopologicalSpace X]

/-- The specialization entourage on $X$ equals $\{(x, y) \in X \times X \mid y \in
\mathrm{nhdsKer}\;\{x\}\}$. -/
theorem specializationEntourage_eq_nhdsKer :
    QuasiUniformity.specializationEntourage X = {p : X × X | p.2 ∈ nhdsKer {p.1}} := by
  ext ⟨x, y⟩
  rw [QuasiUniformity.mem_specializationEntourage_iff_specializes, Set.mem_ofPred_eq,
    mem_nhdsKer_singleton]

/-- The point ball of `QuasiUniformity.specializationEntourage` at $x$ equals `nhdsKer {x}`. -/
@[simp]
theorem entouragePointBall_specializationEntourage (x : X) :
    entouragePointBall (QuasiUniformity.specializationEntourage X) x = nhdsKer {x} := by
  ext y
  rw [mem_entouragePointBall, QuasiUniformity.mem_specializationEntourage_iff_specializes,
    mem_nhdsKer_singleton]

/-- On an Alexandroff space, the topology induced by `QuasiUniformity.specializationQuasiUniformity`
coincides with the ambient topology. -/
@[simp]
theorem inducedTopology_specializationQuasiUniformity [AlexandrovDiscrete X] :
    QuasiUniformity.inducedTopology
        (QuasiUniformity.isPreUniformity_specializationQuasiUniformity X) =
      ‹TopologicalSpace X› := by
  ext W
  rw [QuasiUniformity.isOpen_inducedTopology_iff, isOpen_iff_mem_nhds]
  refine forall₂_congr fun x _ ↦ ?_
  rw [mem_nhds_iff_nhdsKer_singleton_subset]
  constructor
  · rintro ⟨U, hU, hUW⟩
    rw [QuasiUniformity.mem_specializationQuasiUniformity] at hU
    rw [← entouragePointBall_specializationEntourage x]
    exact (entouragePointBall_mono hU x).trans hUW
  · intro hW
    refine ⟨QuasiUniformity.specializationEntourage X,
      QuasiUniformity.mem_specializationQuasiUniformity.mpr Set.Subset.rfl, ?_⟩
    rwa [entouragePointBall_specializationEntourage]

/-- On an Alexandroff space, `QuasiUniformity.specializationQuasiUniformity` is a compatible
quasi-uniformity. -/
theorem isCompatibleQuasiUniformity_specializationQuasiUniformity [AlexandrovDiscrete X] :
    QuasiUniformity.IsCompatibleQuasiUniformity (QuasiUniformity.specializationQuasiUniformity X) :=
  QuasiUniformity.isCompatibleQuasiUniformity_iff.mpr
    ⟨QuasiUniformity.isQuasiUniformity_specializationQuasiUniformity X,
      inducedTopology_specializationQuasiUniformity⟩

/-- On an Alexandroff space, every compatible quasi-uniformity is contained in
`QuasiUniformity.specializationQuasiUniformity`. -/
theorem isCompatibleQuasiUniformity_subset_specializationQuasiUniformity [AlexandrovDiscrete X]
    {𝒰 : Set (Set (X × X))} (h𝒰 : QuasiUniformity.IsCompatibleQuasiUniformity 𝒰) :
    𝒰 ⊆ QuasiUniformity.specializationQuasiUniformity X := by
  intro U hU
  rw [QuasiUniformity.mem_specializationQuasiUniformity, specializationEntourage_eq_nhdsKer]
  rintro ⟨x, y⟩ hy
  have hmem : entouragePointBall U x ∈ 𝓝 x :=
    QuasiUniformity.isNeighborhoodAssignment_iff.mp
      (QuasiUniformity.mem_universalPreUniformity_iff.mp
        (h𝒰.subset_universalPreUniformity hU)) x
  exact mem_entouragePointBall.mp ((mem_nhds_iff_nhdsKer_singleton_subset.mp hmem) hy)

/-- On an Alexandroff space, `QuasiUniformity.specializationQuasiUniformity` equals the union of all
compatible quasi-uniformities on $X$ (and is thus their supremum). -/
theorem specializationQuasiUniformity_eq_sUnion_compatible [AlexandrovDiscrete X] :
    QuasiUniformity.specializationQuasiUniformity X =
      ⋃₀ {𝒰 : Set (Set (X × X)) | QuasiUniformity.IsCompatibleQuasiUniformity 𝒰} := by
  refine Set.Subset.antisymm ?_ ?_
  · intro U hU
    exact Set.mem_sUnion.mpr
      ⟨QuasiUniformity.specializationQuasiUniformity X,
        isCompatibleQuasiUniformity_specializationQuasiUniformity, hU⟩
  · rintro U ⟨𝒰, h𝒰, hU⟩
    exact isCompatibleQuasiUniformity_subset_specializationQuasiUniformity h𝒰 hU

/-- On an Alexandroff space, `QuasiUniformity.specializationQuasiUniformity` coincides with
`QuasiUniformity.universalQuasiUniformity`. -/
theorem specializationQuasiUniformity_eq_universalQuasiUniformity [AlexandrovDiscrete X] :
    QuasiUniformity.specializationQuasiUniformity X = QuasiUniformity.universalQuasiUniformity X :=
  Set.Subset.antisymm
    isCompatibleQuasiUniformity_specializationQuasiUniformity.subset_universalQuasiUniformity
    (isCompatibleQuasiUniformity_subset_specializationQuasiUniformity
      QuasiUniformity.isCompatibleQuasiUniformity_universalQuasiUniformity)

end SpecializationQuasiUniformityCompatibility

section AlexandrovLyapunovStabilityAndChaos

variable {X : Type*} [TopologicalSpace X] [AlexandrovDiscrete X]

/-- Every continuous self-map on an Alexandroff space is Lyapunov stable at every point $x$ under
any compatible quasi-uniformity $\mathcal{U}$. -/
theorem isLyapunovStablePt_of_alexandrovDiscrete {f : X → X} (hf : Continuous f)
    {𝒰 : Set (Set (X × X))} (h𝒰 : QuasiUniformity.IsCompatibleQuasiUniformity 𝒰) (x : X) :
    IsLyapunovStablePt 𝒰 f x := by
  rw [isLyapunovStablePt_iff_mem_nhds]
  intro U hU
  have hU_spec : U ∈ QuasiUniformity.specializationQuasiUniformity X :=
    isCompatibleQuasiUniformity_subset_specializationQuasiUniformity h𝒰 hU
  have hnhds : nhdsKer {x} ∈ 𝓝 x := isOpen_nhdsKer.mem_nhds (subset_nhdsKer (Set.mem_singleton x))
  refine Filter.mem_of_superset hnhds fun y hy ↦ ?_
  rw [mem_orbitStaySet_iff]
  intro k
  have hfk_mem : f^[k] y ∈ nhdsKer {f^[k] x} :=
    iterate_image_nhdsKer_singleton_subset hf k x (Set.mem_image_of_mem _ hy)
  have hspec : (f^[k] x, f^[k] y) ∈ QuasiUniformity.specializationEntourage X := by
    rw [specializationEntourage_eq_nhdsKer]
    exact hfk_mem
  exact QuasiUniformity.mem_specializationQuasiUniformity.mp hU_spec hspec

/-- Every continuous self-map on an Alexandroff space is Lyapunov stable under any compatible
quasi-uniformity $\mathcal{U}$. -/
theorem isLyapunovStable_of_alexandrovDiscrete {f : X → X} (hf : Continuous f)
    {𝒰 : Set (Set (X × X))} (h𝒰 : QuasiUniformity.IsCompatibleQuasiUniformity 𝒰) :
    IsLyapunovStable 𝒰 f :=
  isLyapunovStable_iff.mpr fun x ↦ isLyapunovStablePt_of_alexandrovDiscrete hf h𝒰 x

/-- On a nonempty Alexandroff space, no continuous self-map is sensitive to initial conditions with
respect to any compatible quasi-uniformity. -/
theorem not_isSensitiveToInitialConditions_of_alexandrovDiscrete [Nonempty X]
    {f : X → X} (hf : Continuous f) {𝒰 : Set (Set (X × X))}
    (h𝒰 : QuasiUniformity.IsCompatibleQuasiUniformity 𝒰) :
    ¬ IsSensitiveToInitialConditions 𝒰 f :=
  (isLyapunovStable_of_alexandrovDiscrete hf h𝒰).not_isSensitiveToInitialConditions

/-- No continuous self-map on an Alexandroff space is Auslander--Yorke chaotic with respect to any
compatible quasi-uniformity. -/
theorem not_isAYChaotic_of_alexandrovDiscrete {f : X → X} (hf : Continuous f)
    {𝒰 : Set (Set (X × X))} (h𝒰 : QuasiUniformity.IsCompatibleQuasiUniformity 𝒰) :
    ¬ IsAYChaotic 𝒰 f :=
  (isLyapunovStable_of_alexandrovDiscrete hf h𝒰).not_isAYChaotic

/-- No continuous self-map on an Alexandroff space is Devaney chaotic with respect to any compatible
quasi-uniformity. -/
theorem not_isDChaotic_of_alexandrovDiscrete {f : X → X} (hf : Continuous f)
    {𝒰 : Set (Set (X × X))} (h𝒰 : QuasiUniformity.IsCompatibleQuasiUniformity 𝒰) :
    ¬ IsDChaotic 𝒰 f :=
  fun h ↦ not_isAYChaotic_of_alexandrovDiscrete hf h𝒰 h.isAYChaotic

end AlexandrovLyapunovStabilityAndChaos

section AlexandrovAsymptoticAndProximal

variable {X : Type*} [TopologicalSpace X] [AlexandrovDiscrete X]

/-- For a continuous self-map on an Alexandroff space, every proximal pair with respect to
`QuasiUniformity.specializationQuasiUniformity` is asymptotic. -/
theorem proximalSet_subset_asymptoticSet_specialization {f : X → X} (hf : Continuous f) :
    proximalSet (QuasiUniformity.specializationQuasiUniformity X) f ⊆
      asymptoticSet (QuasiUniformity.specializationQuasiUniformity X) f := by
  intro p hp
  rw [mem_asymptoticSet_iff]
  intro U hU
  rcases mem_proximalSet_iff_forall_ge.mp hp (QuasiUniformity.specializationEntourage X)
      (QuasiUniformity.mem_specializationQuasiUniformity.mpr Set.Subset.rfl) 0 with
    ⟨n, -, hn⟩
  rw [specializationEntourage_eq_nhdsKer] at hn
  change f^[n] p.2 ∈ nhdsKer {f^[n] p.1} at hn
  refine ⟨n, fun k hk ↦ ?_⟩
  have hsub : k - n + n = k := Nat.sub_add_cancel hk
  have hsub' : f^[k - n] (f^[n] p.1) = f^[k] p.1 := by
    rw [← Function.iterate_add_apply, hsub]
  have hopen : nhdsKer {f^[k] p.1} ∈ 𝓝 (f^[k] p.1) :=
    isOpen_nhdsKer.mem_nhds (subset_nhdsKer (Set.mem_singleton _))
  have hcont : ContinuousAt (f^[k - n]) (f^[n] p.1) := (hf.iterate (k - n)).continuousAt
  have hpre : (f^[k - n]) ⁻¹' nhdsKer {f^[k] p.1} ∈ 𝓝 (f^[n] p.1) :=
    hcont.preimage_mem_nhds (by rw [hsub']; exact hopen)
  have hmem : f^[k] p.2 ∈ nhdsKer {f^[k] p.1} := by
    have hker := mem_nhds_iff_nhdsKer_singleton_subset.mp hpre hn
    rwa [Set.mem_preimage, ← Function.iterate_add_apply, hsub] at hker
  refine QuasiUniformity.mem_specializationQuasiUniformity.mp hU ?_
  rw [specializationEntourage_eq_nhdsKer]
  exact hmem

/-- For a continuous self-map on an Alexandroff space, the asymptotic and syndetically proximal
sets coincide with respect to `QuasiUniformity.specializationQuasiUniformity`. -/
theorem asymptoticSet_eq_syProximalSet_specialization {f : X → X} (hf : Continuous f) :
    asymptoticSet (QuasiUniformity.specializationQuasiUniformity X) f =
      syProximalSet (QuasiUniformity.specializationQuasiUniformity X) f :=
  Set.Subset.antisymm (asymptoticSet_subset_syProximalSet _ f)
    ((syProximalSet_subset_proximalSet _ f).trans
      (proximalSet_subset_asymptoticSet_specialization hf))

/-- For a continuous self-map on an Alexandroff space, the syndetically proximal and proximal sets
coincide with respect to `QuasiUniformity.specializationQuasiUniformity`. -/
theorem syProximalSet_eq_proximalSet_specialization {f : X → X} (hf : Continuous f) :
    syProximalSet (QuasiUniformity.specializationQuasiUniformity X) f =
      proximalSet (QuasiUniformity.specializationQuasiUniformity X) f :=
  Set.Subset.antisymm (syProximalSet_subset_proximalSet _ f)
    ((proximalSet_subset_asymptoticSet_specialization hf).trans
      (asymptoticSet_subset_syProximalSet _ f))

/-- For a continuous self-map on an Alexandroff space, the proximal and asymptotic sets coincide
with respect to `QuasiUniformity.specializationQuasiUniformity`. -/
theorem proximalSet_eq_asymptoticSet_specialization {f : X → X} (hf : Continuous f) :
    proximalSet (QuasiUniformity.specializationQuasiUniformity X) f =
      asymptoticSet (QuasiUniformity.specializationQuasiUniformity X) f :=
  Set.Subset.antisymm (proximalSet_subset_asymptoticSet_specialization hf)
    ((asymptoticSet_subset_syProximalSet _ f).trans (syProximalSet_subset_proximalSet _ f))

/-- For a continuous self-map on an Alexandroff space, the asymptotic, syndetically proximal, and
proximal pair sets with respect to `QuasiUniformity.specializationQuasiUniformity` all coincide. -/
theorem asymptotic_syProximal_proximal_eq_specialization {f : X → X} (hf : Continuous f) :
    asymptoticSet (QuasiUniformity.specializationQuasiUniformity X) f =
        syProximalSet (QuasiUniformity.specializationQuasiUniformity X) f ∧
      syProximalSet (QuasiUniformity.specializationQuasiUniformity X) f =
        proximalSet (QuasiUniformity.specializationQuasiUniformity X) f :=
  ⟨asymptoticSet_eq_syProximalSet_specialization hf,
    syProximalSet_eq_proximalSet_specialization hf⟩

end AlexandrovAsymptoticAndProximal

section AlexandrovNonVacuity

/-- The Sierpiński topology on `Bool`, whose open sets are $\emptyset$, $\{\mathrm{true}\}$, and
$\mathrm{Set.univ}$. -/
@[instance_reducible]
def sierpinskiTopology : TopologicalSpace Bool where
  IsOpen s := false ∈ s → s = Set.univ
  isOpen_univ _ := rfl
  isOpen_inter s t hs ht hst := by rw [hs hst.1, ht hst.2, Set.inter_univ]
  isOpen_sUnion S hS := by
    rintro ⟨t, htS, hft⟩
    exact Set.eq_univ_of_univ_subset (by rw [← hS t htS hft]; exact Set.subset_sUnion_of_mem htS)

/-- A subset of `Bool` is open in `sierpinskiTopology` if and only if it is $\emptyset$,
$\{\mathrm{true}\}$, or $\mathrm{Set.univ}$. -/
theorem sierpinskiTopology_isOpen_iff {s : Set Bool} :
    @IsOpen Bool sierpinskiTopology s ↔ s = ∅ ∨ s = {true} ∨ s = Set.univ := by
  constructor
  · intro hs
    by_cases hf : false ∈ s
    · exact Or.inr (Or.inr (hs hf))
    · by_cases ht : true ∈ s
      · refine Or.inr (Or.inl ?_)
        ext b
        cases b with
        | false => simp [hf]
        | true => simp [ht]
      · refine Or.inl ?_
        ext b
        cases b with
        | false => simp [hf]
        | true => simp [ht]
  · rintro (rfl | rfl | rfl)
    · intro h; cases h
    · intro h; cases h
    · intro _; rfl

/-- The Sierpiński topology on `Bool` is a non-discrete Alexandroff space whose specialization
quasi-uniformity is compatible with the topology. -/
theorem sierpinski_alexandrov_nonDiscrete :
    let : TopologicalSpace Bool := sierpinskiTopology
    AlexandrovDiscrete Bool ∧ ¬ DiscreteTopology Bool ∧
      QuasiUniformity.IsCompatibleQuasiUniformity
        (QuasiUniformity.specializationQuasiUniformity Bool) := by
  let : TopologicalSpace Bool := sierpinskiTopology
  refine ⟨inferInstance, fun hdisc ↦ ?_, isCompatibleQuasiUniformity_specializationQuasiUniformity⟩
  have hopen : IsOpen ({false} : Set Bool) := @isOpen_discrete _ _ hdisc _
  have huniv : ({false} : Set Bool) = Set.univ := hopen (Set.mem_singleton false)
  have htrue : true ∈ ({false} : Set Bool) := huniv ▸ Set.mem_univ true
  cases htrue

/-- On the Sierpiński space `Bool`, the constant map `fun _ ↦ true` is continuous and Lyapunov
stable for the specialization quasi-uniformity, with nontrivial asymptotic and proximal pair
`(false, true)`. -/
theorem sierpinski_const_lyapunovStable_and_asymptotic :
    let : TopologicalSpace Bool := sierpinskiTopology
    let f : Bool → Bool := fun _ ↦ true
    Continuous f ∧
      IsLyapunovStable (QuasiUniformity.specializationQuasiUniformity Bool) f ∧
      ((false, true) ∈ asymptoticSet (QuasiUniformity.specializationQuasiUniformity Bool) f ∧
        (false, true) ∈ proximalSet (QuasiUniformity.specializationQuasiUniformity Bool) f) := by
  let : TopologicalSpace Bool := sierpinskiTopology
  let f : Bool → Bool := fun _ ↦ true
  have hcont : Continuous f := continuous_const
  have hstab : IsLyapunovStable (QuasiUniformity.specializationQuasiUniformity Bool) f :=
    isLyapunovStable_of_alexandrovDiscrete hcont
      isCompatibleQuasiUniformity_specializationQuasiUniformity
  have hasym :
      (false, true) ∈ asymptoticSet (QuasiUniformity.specializationQuasiUniformity Bool) f := by
    rw [mem_asymptoticSet_iff]
    intro U hU
    refine ⟨1, fun k hk ↦ ?_⟩
    have hk0 : k ≠ 0 := by omega
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk0
    have hfk1 : f^[j + 1] false = true := by rw [Function.iterate_succ_apply']
    have hfk2 : f^[j + 1] true = true := by rw [Function.iterate_succ_apply']
    rw [hfk1, hfk2]
    exact QuasiUniformity.mem_specializationQuasiUniformity.mp hU
      ((QuasiUniformity.isEntourage_specializationEntourage Bool).refl true)
  have hprox :
      (false, true) ∈ proximalSet (QuasiUniformity.specializationQuasiUniformity Bool) f := by
    rw [proximalSet_eq_asymptoticSet_specialization hcont]
    exact hasym
  exact ⟨hcont, hstab, hasym, hprox⟩

end AlexandrovNonVacuity

end Papers.arxiv_2601_15264
