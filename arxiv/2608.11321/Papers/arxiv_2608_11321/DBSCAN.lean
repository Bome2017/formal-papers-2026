module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantin Avrachenkov, Lucas S. Sibemberg,
   Alexander Van Werde, "Spectral graph clustering with inhomogeneous latent geometry",
   arXiv:2608.11321 (v1), https://arxiv.org/abs/2608.11321. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Logic.Relation

/-!
# DBSCAN and Density-Based Spectral Clustering (DBSPEC)

Formalization of the density-based clustering definitions (`epsNeighborhood`, `IsCorePoint`,
`DirectlyDensityReachable`, `DensityReachable`, `DensityConnected`), the DBSCAN partition
characterization (`DBSCANPartition`, `IsDBSCANOutput`, `lem_dbscan_exists`), and the
density-based spectral clustering algorithm (`IsSpectralEmbedding`, `IsDBSPECOutput`,
`exists_isDBSPECOutput`) for Avrachenkov, Sibemberg, and Van Werde, *Spectral graph clustering
with inhomogeneous latent geometry* (`arXiv:2608.11321v1`).

All results in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_11321

/-! ### 1. Neighborhoods, Core Points, Density Reachability, and Density Connectivity -/

section Density

variable {ι E : Type*} [Fintype ι] [SeminormedAddCommGroup E]

/-- The `ε`-neighborhood of a point `p` under an embedding `V`. -/
noncomputable def epsNeighborhood (V : ι → E) (ε : ℝ) (p : ι) : Finset ι :=
  have := Classical.decPred fun q : ι ↦ ‖V p - V q‖ ≤ ε
  Finset.univ.filter fun q ↦ ‖V p - V q‖ ≤ ε

@[simp]
theorem mem_epsNeighborhood {V : ι → E} {ε : ℝ} {p q : ι} :
    q ∈ epsNeighborhood V ε p ↔ ‖V p - V q‖ ≤ ε := by
  simp [epsNeighborhood]

theorem epsNeighborhood_eq_filter (V : ι → E) (ε : ℝ) (p : ι)
    [DecidablePred fun q : ι ↦ ‖V p - V q‖ ≤ ε] :
    epsNeighborhood V ε p = Finset.univ.filter fun q ↦ ‖V p - V q‖ ≤ ε := by
  ext q; simp

theorem self_mem_epsNeighborhood (V : ι → E) {ε : ℝ} (hε : 0 ≤ ε) (p : ι) :
    p ∈ epsNeighborhood V ε p := by
  simpa using hε

theorem mem_epsNeighborhood_symm {V : ι → E} {ε : ℝ} {p q : ι} :
    q ∈ epsNeighborhood V ε p ↔ p ∈ epsNeighborhood V ε q := by
  simp only [mem_epsNeighborhood, norm_sub_rev]

/-- A point `p` is a core point if its `ε`-neighborhood contains at least `minPts` points. -/
def IsCorePoint (V : ι → E) (ε minPts : ℝ) (p : ι) : Prop :=
  minPts ≤ ((epsNeighborhood V ε p).card : ℝ)

@[simp]
theorem isCorePoint_iff {V : ι → E} {ε minPts : ℝ} {p : ι} :
    IsCorePoint V ε minPts p ↔ minPts ≤ ((epsNeighborhood V ε p).card : ℝ) := by rfl

/-- `p` is directly density reachable from `c` if `c` is a core point and `p` lies in the
`ε`-neighborhood of `c`. -/
def DirectlyDensityReachable (V : ι → E) (ε minPts : ℝ) (c p : ι) : Prop :=
  IsCorePoint V ε minPts c ∧ p ∈ epsNeighborhood V ε c

@[simp]
theorem directlyDensityReachable_iff {V : ι → E} {ε minPts : ℝ} {c p : ι} :
    DirectlyDensityReachable V ε minPts c p ↔
      IsCorePoint V ε minPts c ∧ p ∈ epsNeighborhood V ε c := by rfl

theorem directlyDensityReachable_self {V : ι → E} {ε minPts : ℝ} (hε : 0 ≤ ε) {c : ι}
    (hc : IsCorePoint V ε minPts c) : DirectlyDensityReachable V ε minPts c c :=
  ⟨hc, self_mem_epsNeighborhood V hε c⟩

theorem directlyDensityReachable_symm_of_isCorePoint {V : ι → E} {ε minPts : ℝ} {c₁ c₂ : ι}
    (hc₂ : IsCorePoint V ε minPts c₂) (h : DirectlyDensityReachable V ε minPts c₁ c₂) :
    DirectlyDensityReachable V ε minPts c₂ c₁ :=
  ⟨hc₂, mem_epsNeighborhood_symm.mp h.2⟩

/-- `p` is density reachable from `c` if there is a nonempty finite chain of directly density
reachable steps from `c` to `p`. -/
def DensityReachable (V : ι → E) (ε minPts : ℝ) (c p : ι) : Prop :=
  Relation.TransGen (DirectlyDensityReachable V ε minPts) c p

theorem densityReachable_def {V : ι → E} {ε minPts : ℝ} {c p : ι} :
    DensityReachable V ε minPts c p ↔
      Relation.TransGen (DirectlyDensityReachable V ε minPts) c p := by rfl

theorem DensityReachable.single {V : ι → E} {ε minPts : ℝ} {c p : ι}
    (h : DirectlyDensityReachable V ε minPts c p) : DensityReachable V ε minPts c p :=
  Relation.TransGen.single h

theorem DensityReachable.trans {V : ι → E} {ε minPts : ℝ} {c₁ c₂ p : ι}
    (h₁ : DensityReachable V ε minPts c₁ c₂) (h₂ : DensityReachable V ε minPts c₂ p) :
    DensityReachable V ε minPts c₁ p :=
  Relation.TransGen.trans h₁ h₂

theorem DensityReachable.isCorePoint_left {V : ι → E} {ε minPts : ℝ} {c p : ι}
    (h : DensityReachable V ε minPts c p) : IsCorePoint V ε minPts c := by
  induction h with
  | single h1 => exact h1.1
  | tail _ _ ih => exact ih

theorem densityReachable_self {V : ι → E} {ε minPts : ℝ} (hε : 0 ≤ ε) {c : ι}
    (hc : IsCorePoint V ε minPts c) : DensityReachable V ε minPts c c :=
  DensityReachable.single (directlyDensityReachable_self hε hc)

theorem densityReachable_symm_of_isCorePoint {V : ι → E} {ε minPts : ℝ} {c₁ c₂ : ι}
    (h : DensityReachable V ε minPts c₁ c₂) (hc₂ : IsCorePoint V ε minPts c₂) :
    DensityReachable V ε minPts c₂ c₁ := by
  induction h with
  | single hab =>
      exact DensityReachable.single (directlyDensityReachable_symm_of_isCorePoint hc₂ hab)
  | tail _ hbc ih =>
      exact DensityReachable.trans
        (DensityReachable.single (directlyDensityReachable_symm_of_isCorePoint hc₂ hbc)) (ih hbc.1)

/-- Two points `p` and `q` are density connected if both are density reachable from a common
core point `c`. -/
def DensityConnected (V : ι → E) (ε minPts : ℝ) (p q : ι) : Prop :=
  ∃ c : ι, DensityReachable V ε minPts c p ∧ DensityReachable V ε minPts c q

theorem densityConnected_iff {V : ι → E} {ε minPts : ℝ} {p q : ι} :
    DensityConnected V ε minPts p q ↔
      ∃ c : ι, DensityReachable V ε minPts c p ∧ DensityReachable V ε minPts c q := by rfl

theorem densityConnected_core_refl {V : ι → E} {ε minPts : ℝ} (hε : 0 ≤ ε) {c : ι}
    (hc : IsCorePoint V ε minPts c) : DensityConnected V ε minPts c c :=
  ⟨c, densityReachable_self hε hc, densityReachable_self hε hc⟩

theorem densityConnected_symm {V : ι → E} {ε minPts : ℝ} {p q : ι}
    (h : DensityConnected V ε minPts p q) : DensityConnected V ε minPts q p :=
  let ⟨c, hcp, hcq⟩ := h; ⟨c, hcq, hcp⟩

theorem densityConnected_core_iff_densityReachable {V : ι → E} {ε minPts : ℝ} (hε : 0 ≤ ε)
    {c₁ p : ι} (hc₁ : IsCorePoint V ε minPts c₁) :
    DensityConnected V ε minPts c₁ p ↔ DensityReachable V ε minPts c₁ p :=
  ⟨fun ⟨_, hc1, hcp⟩ ↦ (densityReachable_symm_of_isCorePoint hc1 hc₁).trans hcp,
    fun h ↦ ⟨c₁, densityReachable_self hε hc₁, h⟩⟩

theorem densityConnected_core_trans {V : ι → E} {ε minPts : ℝ} {p c q : ι}
    (hc : IsCorePoint V ε minPts c) (h₁ : DensityConnected V ε minPts p c)
    (h₂ : DensityConnected V ε minPts c q) : DensityConnected V ε minPts p q := by
  rcases h₁ with ⟨_, hap, hac⟩
  rcases h₂ with ⟨_, hbc, hbq⟩
  exact ⟨c, (densityReachable_symm_of_isCorePoint hac hc).trans hap,
    (densityReachable_symm_of_isCorePoint hbc hc).trans hbq⟩

/-- Two core points are density connected if and only if they are joined by a finite chain of
core points with consecutive distances at most `ε`. -/
theorem densityConnected_core_iff_chain {V : ι → E} {ε minPts : ℝ} (hε : 0 ≤ ε) {c₁ c₂ : ι}
    (hc₁ : IsCorePoint V ε minPts c₁) (hc₂ : IsCorePoint V ε minPts c₂) :
    DensityConnected V ε minPts c₁ c₂ ↔
      Relation.ReflTransGen
        (fun a b ↦ IsCorePoint V ε minPts a ∧ IsCorePoint V ε minPts b ∧ ‖V a - V b‖ ≤ ε)
        c₁ c₂ := by
  rw [densityConnected_core_iff_densityReachable hε hc₁]
  constructor
  · intro h
    induction h with
    | single hab => exact Relation.ReflTransGen.single ⟨hab.1, hc₂, mem_epsNeighborhood.mp hab.2⟩
    | tail _ hbc ih => exact (ih hbc.1).tail ⟨hbc.1, hc₂, mem_epsNeighborhood.mp hbc.2⟩
  · intro h
    induction h with
    | refl => exact densityReachable_self hε hc₁
    | tail _ hbc ih =>
        exact (ih hbc.1).trans
          (DensityReachable.single ⟨hbc.1, mem_epsNeighborhood.mpr hbc.2.2⟩)

/-- If two sets `R₁, R₂` are separated by distance strictly greater than `ε` and every core point
maps into `R₁ ∪ R₂`, then no core point in `R₁` is density connected to a core point in `R₂`. -/
theorem not_densityConnected_of_separated_regions {V : ι → E} {ε minPts : ℝ} (hε : 0 ≤ ε)
    {R₁ R₂ : Set E} (hsep : ∀ x ∈ R₁, ∀ y ∈ R₂, ε < ‖x - y‖)
    (hcover : ∀ c : ι, IsCorePoint V ε minPts c → V c ∈ R₁ ∪ R₂)
    {c₁ c₂ : ι} (hc₁ : IsCorePoint V ε minPts c₁) (hc₂ : IsCorePoint V ε minPts c₂)
    (h₁ : V c₁ ∈ R₁) (h₂ : V c₂ ∈ R₂) : ¬ DensityConnected V ε minPts c₁ c₂ := by
  intro hconn
  have hchain := (densityConnected_core_iff_chain hε hc₁ hc₂).mp hconn
  have hstay : ∀ {a b : ι},
      Relation.ReflTransGen
        (fun x y ↦ IsCorePoint V ε minPts x ∧ IsCorePoint V ε minPts y ∧ ‖V x - V y‖ ≤ ε) a b →
      V a ∈ R₁ → V b ∈ R₁ := by
    intro a b hab ha
    induction hab with
    | refl => exact ha
    | tail _ hxy ih =>
        rcases hcover _ hxy.2.1 with hy₁ | hy₂
        · exact hy₁
        · exact (not_lt_of_ge hxy.2.2 (hsep _ ih _ hy₂)).elim
  have hlt : ε < ‖V c₂ - V c₂‖ := hsep _ (hstay hchain h₁) _ h₂
  rw [sub_self, norm_zero] at hlt
  linarith

end Density

/-! ### 2. DBSCAN Partitions and Output Characterization -/

/-- A partition of a finite index set `ι` into nonempty pairwise-disjoint clusters and a disjoint
noise set covering all of `ι`. -/
structure DBSCANPartition (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- Nonempty cluster parts. -/
  clusters : Finset (Finset ι)
  /-- Noise points not assigned to any cluster. -/
  noise : Finset ι
  /-- Every cluster is nonempty. -/
  clusters_nonempty : ∀ C ∈ clusters, C.Nonempty
  /-- Distinct clusters are pairwise disjoint. -/
  clusters_pairwiseDisjoint : Set.PairwiseDisjoint (clusters : Set (Finset ι)) id
  /-- Every cluster is disjoint from the noise set. -/
  disjoint_noise : ∀ C ∈ clusters, Disjoint C noise
  /-- Clusters and noise together cover all vertices. -/
  cover : (clusters.biUnion id) ∪ noise = Finset.univ

namespace DBSCANPartition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem mem_clusters_or_noise (P : DBSCANPartition ι) (p : ι) :
    (∃ C ∈ P.clusters, p ∈ C) ∨ p ∈ P.noise := by
  have hp : p ∈ (P.clusters.biUnion id) ∪ P.noise := P.cover ▸ Finset.mem_univ p
  simpa only [Finset.mem_union, Finset.mem_biUnion, id_eq] using hp

theorem eq_of_mem_clusters (P : DBSCANPartition ι) {C₁ C₂ : Finset ι}
    (hC₁ : C₁ ∈ P.clusters) (hC₂ : C₂ ∈ P.clusters) {p : ι} (hp₁ : p ∈ C₁) (hp₂ : p ∈ C₂) :
    C₁ = C₂ := by
  by_contra hne
  exact Finset.disjoint_left.mp (P.clusters_pairwiseDisjoint hC₁ hC₂ hne) hp₁ hp₂

theorem notMem_noise_of_mem_cluster (P : DBSCANPartition ι) {C : Finset ι}
    (hC : C ∈ P.clusters) {p : ι} (hp : p ∈ C) : p ∉ P.noise :=
  Finset.disjoint_left.mp (P.disjoint_noise C hC) hp

end DBSCANPartition

section DBSCANOutput

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [SeminormedAddCommGroup E]

/-- Characteristic specification of a valid DBSCAN clustering output for `(V, ε, minPts)`,
including Ester et al. (1996, Definition 6 & Lemma 2) cluster reachability. -/
def IsDBSCANOutput (V : ι → E) (ε minPts : ℝ) (P : DBSCANPartition ι) : Prop :=
  (∀ p : ι, p ∈ P.noise ↔
      ¬ ∃ c : ι, IsCorePoint V ε minPts c ∧ DensityReachable V ε minPts c p) ∧
  (∀ c₁ c₂ : ι, IsCorePoint V ε minPts c₁ → IsCorePoint V ε minPts c₂ →
      ((∃ C ∈ P.clusters, c₁ ∈ C ∧ c₂ ∈ C) ↔ DensityConnected V ε minPts c₁ c₂)) ∧
  (∀ C ∈ P.clusters, ∀ p ∈ C,
      ∃ c ∈ C, IsCorePoint V ε minPts c ∧ DensityReachable V ε minPts c p)

theorem isDBSCANOutput_iff {V : ι → E} {ε minPts : ℝ} {P : DBSCANPartition ι} :
    IsDBSCANOutput V ε minPts P ↔
      (∀ p : ι, p ∈ P.noise ↔
          ¬ ∃ c : ι, IsCorePoint V ε minPts c ∧ DensityReachable V ε minPts c p) ∧
      (∀ c₁ c₂ : ι, IsCorePoint V ε minPts c₁ → IsCorePoint V ε minPts c₂ →
          ((∃ C ∈ P.clusters, c₁ ∈ C ∧ c₂ ∈ C) ↔ DensityConnected V ε minPts c₁ c₂)) ∧
      (∀ C ∈ P.clusters, ∀ p ∈ C,
          ∃ c ∈ C, IsCorePoint V ε minPts c ∧ DensityReachable V ε minPts c p) := by rfl

/-- Existence of a valid DBSCAN partition for any finite point cloud and radius `ε ≥ 0`. -/
theorem lem_dbscan_exists (V : ι → E) (ε minPts : ℝ) (hε : 0 ≤ ε) :
    ∃ P : DBSCANPartition ι, IsDBSCANOutput V ε minPts P := by
  classical
  let coreClass : ι → Finset ι := fun c ↦
    Finset.univ.filter fun c' ↦ IsCorePoint V ε minPts c' ∧ DensityConnected V ε minPts c c'
  have hcoreClass_eq : ∀ {c₁ c₂ : ι}, IsCorePoint V ε minPts c₁ → IsCorePoint V ε minPts c₂ →
      (coreClass c₁ = coreClass c₂ ↔ DensityConnected V ε minPts c₁ c₂) := by
    intro c₁ c₂ hc₁ hc₂
    refine ⟨fun heq ↦ ?_, fun hconn ↦ ?_⟩
    · have hmem : c₂ ∈ coreClass c₁ := heq ▸ Finset.mem_filter.mpr
        ⟨Finset.mem_univ c₂, hc₂, densityConnected_core_refl hε hc₂⟩
      exact (Finset.mem_filter.mp hmem).2.2
    · ext x
      simp only [coreClass, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨hx, h1x⟩ ↦
          ⟨hx, densityConnected_core_trans hc₁ (densityConnected_symm hconn) h1x⟩,
        fun ⟨hx, h2x⟩ ↦ ⟨hx, densityConnected_core_trans hc₂ hconn h2x⟩⟩
  let hasCore : ι → Prop := fun p ↦
    ∃ c : ι, IsCorePoint V ε minPts c ∧ DensityReachable V ε minPts c p
  have hcore_hasCore : ∀ {c : ι}, IsCorePoint V ε minPts c → hasCore c :=
    fun hc ↦ ⟨_, hc, densityReachable_self hε hc⟩
  have hchoose_eq : ∀ {c : ι} (hc : IsCorePoint V ε minPts c) (h : hasCore c),
      coreClass (Classical.choose h) = coreClass c := fun hc h ↦
    (hcoreClass_eq (Classical.choose_spec h).1 hc).mpr
      ⟨_, densityReachable_self hε (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
  let fullCluster : Finset ι → Finset ι := fun K ↦
    Finset.univ.filter fun p ↦ ∃ hp : hasCore p, coreClass (Classical.choose hp) = K
  let clusters : Finset (Finset ι) :=
    ((Finset.univ.filter fun c ↦ IsCorePoint V ε minPts c).image coreClass).image fullCluster
  let noise : Finset ι := Finset.univ.filter fun p ↦ ¬ hasCore p
  have hmem_clusters : ∀ {c : ι}, IsCorePoint V ε minPts c →
      fullCluster (coreClass c) ∈ clusters := fun {c} hc ↦
    Finset.mem_image.mpr ⟨coreClass c, Finset.mem_image.mpr
      ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩, rfl⟩, rfl⟩
  have hcore_mem_full : ∀ {c : ι}, IsCorePoint V ε minPts c → c ∈ fullCluster (coreClass c) :=
    fun hc ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcore_hasCore hc, hchoose_eq hc _⟩
  refine ⟨{
    clusters := clusters
    noise := noise
    clusters_nonempty := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨K, hK, rfl⟩
      rcases Finset.mem_image.mp hK with ⟨c, hc, rfl⟩
      exact ⟨c, hcore_mem_full (Finset.mem_filter.mp hc).2⟩
    clusters_pairwiseDisjoint := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp hC₁ with ⟨K₁, _, rfl⟩
      rcases Finset.mem_image.mp hC₂ with ⟨K₂, _, rfl⟩
      refine Finset.disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
      rcases (Finset.mem_filter.mp hp₁).2 with ⟨_, hK₁⟩
      rcases (Finset.mem_filter.mp hp₂).2 with ⟨_, hK₂⟩
      exact hne (congrArg fullCluster (hK₁.symm.trans hK₂))
    disjoint_noise := by
      intro C hC
      rcases Finset.mem_image.mp hC with ⟨K, _, rfl⟩
      exact Finset.disjoint_left.mpr fun p hpC hpN ↦
        (Finset.mem_filter.mp hpN).2 (Finset.mem_filter.mp hpC).2.1
    cover := by
      ext p
      simp only [Finset.mem_union, Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      by_cases hp : hasCore p
      · exact Or.inl ⟨fullCluster (coreClass (Classical.choose hp)),
          hmem_clusters (Classical.choose_spec hp).1,
          Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp, rfl⟩⟩
      · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ p, hp⟩)
  }, fun p ↦ by simp only [noise, hasCore, Finset.mem_filter, Finset.mem_univ, true_and], ?_, ?_⟩
  · intro c₁ c₂ hc₁ hc₂
    refine ⟨?_, fun hconn ↦ ⟨fullCluster (coreClass c₁), hmem_clusters hc₁, hcore_mem_full hc₁,
      (hcoreClass_eq hc₁ hc₂).mpr hconn ▸ hcore_mem_full hc₂⟩⟩
    rintro ⟨C, hC, h1C, h2C⟩
    rcases Finset.mem_image.mp hC with ⟨K, _, rfl⟩
    rcases (Finset.mem_filter.mp h1C).2 with ⟨hp₁, hK₁⟩
    rcases (Finset.mem_filter.mp h2C).2 with ⟨hp₂, hK₂⟩
    exact (hcoreClass_eq hc₁ hc₂).mp
      (((hchoose_eq hc₁ hp₁).symm.trans hK₁).trans ((hchoose_eq hc₂ hp₂).symm.trans hK₂).symm)
  · intro C hC p hp
    rcases Finset.mem_image.mp hC with ⟨K, _, rfl⟩
    rcases (Finset.mem_filter.mp hp).2 with ⟨hp_core, rfl⟩
    let c := Classical.choose hp_core
    obtain ⟨hc_core, hc_reach⟩ := Classical.choose_spec hp_core
    exact ⟨c, hcore_mem_full hc_core, hc_core, hc_reach⟩

theorem IsDBSCANOutput.existsUnique_cluster_of_isCorePoint {V : ι → E} {ε minPts : ℝ}
    {P : DBSCANPartition ι} (hP : IsDBSCANOutput V ε minPts P) (hε : 0 ≤ ε)
    {c : ι} (hc : IsCorePoint V ε minPts c) : ∃! C, C ∈ P.clusters ∧ c ∈ C := by
  have hnotNoise : c ∉ P.noise := by
    rw [hP.1]; push Not; exact ⟨c, hc, densityReachable_self hε hc⟩
  rcases P.mem_clusters_or_noise c with ⟨C, hC, hcC⟩ | hnoise
  · exact ⟨C, ⟨hC, hcC⟩, fun C' ⟨hC', hcC'⟩ ↦ P.eq_of_mem_clusters hC' hC hcC' hcC⟩
  · exact (hnotNoise hnoise).elim

theorem IsDBSCANOutput.densityConnected_of_mem_cluster {V : ι → E} {ε minPts : ℝ}
    {P : DBSCANPartition ι} (hP : IsDBSCANOutput V ε minPts P)
    {C : Finset ι} (hC : C ∈ P.clusters) {p q : ι} (hp : p ∈ C) (hq : q ∈ C) :
    DensityConnected V ε minPts p q := by
  obtain ⟨cp, hcpC, hcp_core, hcp_reach⟩ := hP.2.2 C hC p hp
  obtain ⟨cq, hcqC, hcq_core, hcq_reach⟩ := hP.2.2 C hC q hq
  have hconn : DensityConnected V ε minPts cp cq :=
    (hP.2.1 cp cq hcp_core hcq_core).mp ⟨C, hC, hcpC, hcqC⟩
  have hreach_pq : DensityReachable V ε minPts cp cq := by
    rcases hconn with ⟨r, hrp, hrq⟩
    exact (densityReachable_symm_of_isCorePoint hrp hcp_core).trans hrq
  exact ⟨cp, hcp_reach, hreach_pq.trans hcq_reach⟩

/-- Pairwise density-separated nonempty families of mutually density-connected core points are
contained in pairwise distinct clusters of any valid DBSCAN output. -/
theorem IsDBSCANOutput.exists_distinct_clusters_superset {κ : Type*} {V : ι → E} {ε minPts : ℝ}
    {P : DBSCANPartition ι} (hP : IsDBSCANOutput V ε minPts P) (hε : 0 ≤ ε) (S : κ → Finset ι)
    (hS_nonempty : ∀ i, (S i).Nonempty)
    (hS_core : ∀ i, ∀ p ∈ S i, IsCorePoint V ε minPts p)
    (hS_conn : ∀ i, ∀ p ∈ S i, ∀ q ∈ S i, DensityConnected V ε minPts p q)
    (hS_sep : ∀ i j, i ≠ j → ∀ p ∈ S i, ∀ q ∈ S j, ¬ DensityConnected V ε minPts p q) :
    ∃ C : κ → Finset ι, (∀ i, C i ∈ P.clusters) ∧ Function.Injective C ∧ ∀ i, S i ⊆ C i := by
  have hrep : ∀ i : κ, ∃ p ∈ S i, ∃ C ∈ P.clusters, p ∈ C := fun i ↦ by
    rcases hS_nonempty i with ⟨p, hp⟩
    rcases (hP.existsUnique_cluster_of_isCorePoint hε (hS_core i p hp)).exists with ⟨C, hC, hpC⟩
    exact ⟨p, hp, C, hC, hpC⟩
  choose p hp C hC hpC using hrep
  refine ⟨C, hC, ?_, fun i q hq ↦ ?_⟩
  · intro i j hij
    by_contra hne
    have hconn : DensityConnected V ε minPts (p i) (p j) :=
      (hP.2.1 (p i) (p j) (hS_core i (p i) (hp i)) (hS_core j (p j) (hp j))).mp
        ⟨C i, hC i, hpC i, hij ▸ hpC j⟩
    exact hS_sep i j hne (p i) (hp i) (p j) (hp j) hconn
  · rcases (hP.2.1 (p i) q (hS_core i (p i) (hp i)) (hS_core i q hq)).mpr
        (hS_conn i (p i) (hp i) q hq) with ⟨C', hC', hpiC', hqC'⟩
    exact (P.eq_of_mem_clusters hC' (hC i) hpiC' (hpC i)) ▸ hqC'

theorem isDBSCANOutput_of_norm_sub_eq {F : Type*} [SeminormedAddCommGroup F]
    {V : ι → E} {V' : ι → F} {ε minPts : ℝ} {P : DBSCANPartition ι}
    (hdist : ∀ p q : ι, ‖V' p - V' q‖ = ‖V p - V q‖) :
    IsDBSCANOutput V' ε minPts P ↔ IsDBSCANOutput V ε minPts P := by
  have hnb : ∀ p, epsNeighborhood V' ε p = epsNeighborhood V ε p := fun p ↦ by
    ext q; simp [hdist]
  have hcore : ∀ p, IsCorePoint V' ε minPts p ↔ IsCorePoint V ε minPts p := fun p ↦ by
    simp [IsCorePoint, hnb]
  have hdir : ∀ c p, DirectlyDensityReachable V' ε minPts c p ↔
      DirectlyDensityReachable V ε minPts c p := fun c p ↦ by
    simp [DirectlyDensityReachable, hnb]
  have hreach_mp : ∀ {c p}, DensityReachable V' ε minPts c p →
      DensityReachable V ε minPts c p := by
    intro c p h
    induction h with
    | single hab => exact DensityReachable.single ((hdir _ _).mp hab)
    | tail _ hbc ih => exact ih.trans (DensityReachable.single ((hdir _ _).mp hbc))
  have hreach_mpr : ∀ {c p}, DensityReachable V ε minPts c p →
      DensityReachable V' ε minPts c p := by
    intro c p h
    induction h with
    | single hab => exact DensityReachable.single ((hdir _ _).mpr hab)
    | tail _ hbc ih => exact ih.trans (DensityReachable.single ((hdir _ _).mpr hbc))
  have hreach : ∀ c p, DensityReachable V' ε minPts c p ↔ DensityReachable V ε minPts c p :=
    fun c p ↦ ⟨hreach_mp, hreach_mpr⟩
  have hconn : ∀ p q, DensityConnected V' ε minPts p q ↔ DensityConnected V ε minPts p q :=
    fun p q ↦ exists_congr fun c ↦ and_congr (hreach c p) (hreach c q)
  simp only [isDBSCANOutput_iff]
  refine and_congr (forall_congr' fun p ↦ iff_congr Iff.rfl (not_congr (exists_congr fun c ↦
    and_congr (hcore c) (hreach c p)))) (and_congr ?_ ?_)
  · refine forall_congr' fun c₁ ↦ forall_congr' fun c₂ ↦ ?_
    exact imp_congr (hcore c₁) (imp_congr (hcore c₂) (iff_congr Iff.rfl (hconn c₁ c₂)))
  · refine forall_congr' fun C ↦ forall_congr' fun _ ↦ forall_congr' fun p ↦
      forall_congr' fun _ ↦ ?_
    exact exists_congr fun c ↦ and_congr Iff.rfl (and_congr (hcore c) (hreach c p))

theorem isDBSCANOutput_comp_linearIsometryEquiv {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
    (e : E' ≃ₗᵢ[ℝ] F) (V : ι → E') {ε minPts : ℝ} {P : DBSCANPartition ι} :
    IsDBSCANOutput (fun p ↦ e (V p)) ε minPts P ↔ IsDBSCANOutput V ε minPts P :=
  isDBSCANOutput_of_norm_sub_eq fun p q ↦ by rw [← map_sub, e.norm_map]

end DBSCANOutput

/-! ### 3. Spectral Embedding and DBSPEC Algorithm -/

section DBSPEC

variable {n : ℕ}

/-- `V_hat` is a spectral embedding of a real symmetric matrix `A` on the eigenvalue set `Λ` if its
columns form an orthonormal family of eigenvectors of `A` corresponding to all eigenvalues of `A`
in `Λ` (counted with multiplicity). -/
def IsSpectralEmbedding (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Λ : Set ℝ) (m : ℕ) (V_hat : Fin n → EuclideanSpace ℝ (Fin m)) : Prop :=
  ∃ (e : Fin m ↪ Fin n) (u : Fin m → EuclideanSpace ℝ (Fin n)),
    Set.range e = {j : Fin n | (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ} ∧
    Orthonormal ℝ u ∧
    (∀ i : Fin m,
      A.toEuclideanLin (u i) = (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues (e i) • u i) ∧
    ∀ (w : Fin n) (i : Fin m), V_hat w i = u i w

theorem isSpectralEmbedding_iff {A : Matrix (Fin n) (Fin n) ℝ} {hA : A.IsSymm}
    {Λ : Set ℝ} {m : ℕ} {V_hat : Fin n → EuclideanSpace ℝ (Fin m)} :
    IsSpectralEmbedding A hA Λ m V_hat ↔
      ∃ (e : Fin m ↪ Fin n) (u : Fin m → EuclideanSpace ℝ (Fin n)),
        Set.range e = {j : Fin n | (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ} ∧
        Orthonormal ℝ u ∧
        (∀ i : Fin m, A.toEuclideanLin (u i) =
          (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues (e i) • u i) ∧
        ∀ (w : Fin n) (i : Fin m), V_hat w i = u i w := by rfl

theorem IsSpectralEmbedding.card_eq {A : Matrix (Fin n) (Fin n) ℝ} {hA : A.IsSymm}
    {Λ : Set ℝ} [DecidablePred (· ∈ Λ)] {m : ℕ} {V_hat : Fin n → EuclideanSpace ℝ (Fin m)}
    (hV : IsSpectralEmbedding A hA Λ m V_hat) :
    m = (Finset.univ.filter fun j : Fin n ↦
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ).card := by
  rcases hV with ⟨e, _, hrange, _, _, _⟩
  have himg : Finset.univ.map e = Finset.univ.filter fun j : Fin n ↦
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ := by
    ext j
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    have hj : j ∈ Set.range e ↔ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ := by
      rw [hrange]; rfl
    simpa only [Set.mem_range] using hj
  rw [← himg, Finset.card_map, Finset.card_fin]

/-- Any real symmetric matrix `A` admits a spectral embedding of dimension equal to the number of
eigenvalues of `A` in `Λ` (counted with multiplicity). -/
theorem exists_isSpectralEmbedding (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Λ : Set ℝ) [DecidablePred (· ∈ Λ)] {m : ℕ}
    (hm : (Finset.univ.filter fun j : Fin n ↦
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ).card = m) :
    ∃ V_hat : Fin n → EuclideanSpace ℝ (Fin m), IsSpectralEmbedding A hA Λ m V_hat := by
  let hH : A.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hA
  let S : Finset (Fin n) := Finset.univ.filter fun j : Fin n ↦ hH.eigenvalues j ∈ Λ
  let e : Fin m ↪ Fin n :=
    (S.equivFinOfCardEq hm).symm.toEmbedding.trans (Function.Embedding.subtype _)
  let u : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ hH.eigenvectorBasis (e i)
  refine ⟨fun w ↦ WithLp.toLp 2 fun i ↦ u i w, e, u, ?_, ?_, ?_, fun _ _ ↦ rfl⟩
  · ext j
    refine ⟨?_, fun hj ↦ ?_⟩
    · rintro ⟨i, rfl⟩
      exact (Finset.mem_filter.mp ((S.equivFinOfCardEq hm).symm i).2).2
    · refine ⟨S.equivFinOfCardEq hm ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩, ?_⟩
      simp [e]
  · exact hH.eigenvectorBasis.orthonormal.comp e e.injective
  · intro i
    apply PiLp.ext
    intro w
    have hmv := congrFun (hH.mulVec_eigenvectorBasis (e i)) w
    simpa [u, Matrix.toLpLin_apply] using hmv

/-- `P` is a valid DBSPEC clustering output for `(A, Λ, ε, minPts)` if it is a valid DBSCAN output
applied to a spectral embedding of `A` on the eigenvalue set `Λ`. -/
def IsDBSPECOutput (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Λ : Set ℝ) (ε minPts : ℝ) (P : DBSCANPartition (Fin n)) : Prop :=
  ∃ (m : ℕ) (V_hat : Fin n → EuclideanSpace ℝ (Fin m)),
    IsSpectralEmbedding A hA Λ m V_hat ∧ IsDBSCANOutput V_hat ε minPts P

theorem isDBSPECOutput_iff {A : Matrix (Fin n) (Fin n) ℝ} {hA : A.IsSymm}
    {Λ : Set ℝ} {ε minPts : ℝ} {P : DBSCANPartition (Fin n)} :
    IsDBSPECOutput A hA Λ ε minPts P ↔
      ∃ (m : ℕ) (V_hat : Fin n → EuclideanSpace ℝ (Fin m)),
        IsSpectralEmbedding A hA Λ m V_hat ∧ IsDBSCANOutput V_hat ε minPts P := by rfl

/-- Existence of a valid DBSPEC clustering output for any symmetric matrix `A`, eigenvalue set `Λ`,
and radius `ε ≥ 0`. -/
theorem exists_isDBSPECOutput (A : Matrix (Fin n) (Fin n) ℝ) (hA : A.IsSymm)
    (Λ : Set ℝ) (ε minPts : ℝ) (hε : 0 ≤ ε) :
    ∃ P : DBSCANPartition (Fin n), IsDBSPECOutput A hA Λ ε minPts P := by
  classical
  let m : ℕ := (Finset.univ.filter fun j : Fin n ↦
    (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues j ∈ Λ).card
  rcases exists_isSpectralEmbedding A hA Λ (m := m) rfl with ⟨V_hat, hV⟩
  rcases lem_dbscan_exists V_hat ε minPts hε with ⟨P, hP⟩
  exact ⟨P, m, V_hat, hV, hP⟩

end DBSPEC

end Papers.arxiv_2608_11321
