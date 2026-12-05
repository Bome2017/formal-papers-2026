module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiahui Chen, Sebastian Wilcox,
   "Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes", arXiv:2607.18692v1,
   https://arxiv.org/abs/2607.18692v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

/-!
# Dowker, Dowker--Rips, Closed Vietoris--Rips, and `k`-Flagification Complexes

Formalization of Section 2 ("Background: Dowker and Dowker--Rips Complexes") of Chen and Wilcox
(*Geometry-Induced Hodge Stars on Rips and Dowker--Rips Complexes*, `arXiv:2607.18692`), built
directly on Mathlib's `PreAbstractSimplicialComplex`, `AbstractSimplicialComplex`, `SimpleGraph`,
and `SimpleGraph.cliqueComplex` / `AbstractSimplicialComplex.flagClosure`.

## Main declarations

- **Definition 2.1 (Dowker complex and witness set)**:
  `PreDowker.witnessSet`, `PreDowker.dowker`, `PreDowker.metricRel`, `PreDowker.metricDowker`,
  `dowker`, `metricDowker`, `selfMetricDowker`.
- **Definition 2.2 (Dowker--Rips complex and closed Vietoris--Rips complex)**:
  `PreDowker.dowkerRips`, `dowkerRips`, `metricDowkerRips`, `selfMetricDowkerRips`,
  `closedVietorisRips`, `dowker_le_dowkerRips`, `oneSkeleton_dowkerRips`,
  `isFlag_dowkerRips`, `eq_dowkerRips_of_isFlag_of_oneSkeleton_eq`,
  `exists_mem_dowkerRips_notMem_dowker`.
- **Definition 2.3 (`k`-flagification)**:
  `kFlagClosure`, `le_kFlagClosure`, `kFlagClosure_anti`, `kFlagClosure_two_eq_flagClosure`,
  `kFlagClosure_kFlagClosure`, `skeleton_kFlagClosure_eq`, `mem_kFlagClosure_iff_faces`.

## Source correspondence

- `paper_hodge_star.tex`, Section 2, Definitions 2.1–2.3.
-/

@[expose] public section

namespace Papers.arxiv_2607_18692

namespace PreDowker

open PreAbstractSimplicialComplex

section Dowker

variable {X Y : Type*}

/-- The common witness set `W_R(\sigma) = {y \in Y : \forall x \in \sigma, (x, y) \in R}` for a
relation `R : X → Y → Prop` and a finite subset `σ : Finset X`. -/
def witnessSet (R : X → Y → Prop) (σ : Finset X) : Set Y :=
  {y : Y | ∀ x ∈ σ, R x y}

/-- Definitional equation for `PreDowker.witnessSet`. -/
theorem witnessSet_def (R : X → Y → Prop) (σ : Finset X) :
    witnessSet R σ = {y : Y | ∀ x ∈ σ, R x y} := rfl

/-- Membership in `witnessSet R σ`: `y` witnesses all elements of `σ`. -/
@[simp, grind =]
theorem mem_witnessSet_iff {R : X → Y → Prop} {σ : Finset X} {y : Y} :
    y ∈ witnessSet R σ ↔ ∀ x ∈ σ, R x y := Iff.rfl

/-- Witness sets are antitone in the simplex `σ`. -/
theorem witnessSet_anti {R : X → Y → Prop} {τ σ : Finset X} (h : τ ⊆ σ) :
    witnessSet R σ ⊆ witnessSet R τ :=
  fun _ hy x hx ↦ hy x (h hx)

/-- Witness sets are monotone in the relation `R`. -/
theorem witnessSet_mono_rel {R S : X → Y → Prop} (hRS : ∀ x y, R x y → S x y) (σ : Finset X) :
    witnessSet R σ ⊆ witnessSet S σ :=
  fun _ hy x hx ↦ hRS x _ (hy x hx)

/-- The witness set of a singleton `{x}` is `{y | R x y}`. -/
@[simp]
theorem witnessSet_singleton (R : X → Y → Prop) (x : X) :
    witnessSet R {x} = {y : Y | R x y} := by
  ext y; simp

/-- The Dowker simplicial precomplex `D_R(X, Y)` of a relation `R : X → Y → Prop`:
a nonempty finite subset `σ ⊆ X` is a face iff its witness set `W_R(\sigma)` is nonempty. Using
`PreAbstractSimplicialComplex` handles arbitrary relations where some `x \in X` may lack a
witness. -/
def dowker (R : X → Y → Prop) : PreAbstractSimplicialComplex X where
  faces := {σ : Finset X | σ.Nonempty ∧ (witnessSet R σ).Nonempty}
  isRelLowerSet_faces := fun {_} ⟨hσne, y, hy⟩ ↦
    ⟨hσne, fun _ hτσ hτne ↦ ⟨hτne, y, witnessSet_anti hτσ hy⟩⟩

/-- Definitional equation for `PreDowker.dowker`. -/
theorem dowker_def (R : X → Y → Prop) :
    dowker R =
      { faces := {σ : Finset X | σ.Nonempty ∧ (witnessSet R σ).Nonempty}
        isRelLowerSet_faces := fun {_} ⟨hσne, y, hy⟩ ↦
          ⟨hσne, fun _ hτσ hτne ↦ ⟨hτne, y, witnessSet_anti hτσ hy⟩⟩ } := rfl

/-- Membership characterization for `PreDowker.dowker`. -/
@[simp, grind =]
theorem mem_dowker_iff {R : X → Y → Prop} {σ : Finset X} :
    σ ∈ dowker R ↔ σ.Nonempty ∧ (witnessSet R σ).Nonempty := Iff.rfl

/-- `PreDowker.dowker` is monotone in the relation `R`. -/
theorem dowker_mono {R S : X → Y → Prop} (hRS : ∀ x y, R x y → S x y) :
    dowker R ≤ dowker S :=
  fun _ ⟨hσne, y, hy⟩ ↦ ⟨hσne, y, witnessSet_mono_rel hRS _ hy⟩

/-- The `1`-skeleton of `dowker R`: vertices `u ≠ v` are adjacent iff they share a witness. -/
@[simp]
theorem oneSkeleton_dowker_adj {R : X → Y → Prop} {u v : X} :
    (dowker R).oneSkeleton.Adj u v ↔ u ≠ v ∧ ∃ y : Y, R u y ∧ R v y := by
  classical
  rw [oneSkeleton_adj, mem_dowker_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Set.Nonempty, mem_witnessSet_iff, Finset.insert_nonempty, true_and,
    Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]

/-- The metric relation `R_\epsilon(x, y) : dist (x i) (y j) ≤ \epsilon` at scale `\epsilon`. -/
def metricRel {Z : Type*} [PseudoMetricSpace Z] (x : X → Z) (y : Y → Z) (ε : ℝ) :
    X → Y → Prop :=
  fun i j ↦ dist (x i) (y j) ≤ ε

/-- Definitional equation for `PreDowker.metricRel`. -/
theorem metricRel_def {Z : Type*} [PseudoMetricSpace Z] (x : X → Z) (y : Y → Z) (ε : ℝ) :
    metricRel x y ε = fun i j ↦ dist (x i) (y j) ≤ ε := rfl

/-- Membership characterization for `PreDowker.metricRel`. -/
@[simp, grind =]
theorem metricRel_iff {Z : Type*} [PseudoMetricSpace Z] {x : X → Z} {y : Y → Z} {ε : ℝ}
    {i : X} {j : Y} :
    metricRel x y ε i j ↔ dist (x i) (y j) ≤ ε := Iff.rfl

/-- The metric Dowker precomplex `D_\epsilon(X, Y)` associated with `x : X → Z`, `y : Y → Z`, and
scale `\epsilon`. -/
abbrev metricDowker {Z : Type*} [PseudoMetricSpace Z] (x : X → Z) (y : Y → Z) (ε : ℝ) :
    PreAbstractSimplicialComplex X :=
  dowker (metricRel x y ε)

/-- The metric Dowker precomplex is monotone in the scale parameter `\epsilon`. -/
theorem metricDowker_mono {Z : Type*} [PseudoMetricSpace Z] (x : X → Z) (y : Y → Z)
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    metricDowker x y ε₁ ≤ metricDowker x y ε₂ :=
  dowker_mono fun _ _ h ↦ h.trans hε

/-- The Dowker--Rips simplicial precomplex `DR_R(X, Y) = F(D_R(X, Y))` for a general relation `R`,
retaining active vertices `{x | ∃ y, R x y}`. -/
def dowkerRips (R : X → Y → Prop) : PreAbstractSimplicialComplex X :=
  (dowker R).oneSkeleton.supportedCliqueComplex {x : X | ∃ y : Y, R x y}

/-- Definitional equation for `PreDowker.dowkerRips`. -/
theorem dowkerRips_def (R : X → Y → Prop) :
    dowkerRips R =
      (dowker R).oneSkeleton.supportedCliqueComplex {x : X | ∃ y : Y, R x y} := rfl

/-- Membership characterization for `PreDowker.dowkerRips`. -/
@[simp, grind =]
theorem mem_dowkerRips_iff {R : X → Y → Prop} {σ : Finset X} :
    σ ∈ dowkerRips R ↔
      σ.Nonempty ∧ (∀ u ∈ σ, ∃ y : Y, R u y) ∧
        ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → ∃ y : Y, R u y ∧ R v y := by
  rw [dowkerRips_def, SimpleGraph.mem_supportedCliqueComplex_iff]
  refine and_congr_right fun _ ↦ ?_
  simp only [Set.subset_def, Finset.mem_coe, Set.mem_ofPred_eq, SimpleGraph.isClique_iff,
    Set.Pairwise, oneSkeleton_dowker_adj]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv hne ↦ (h hu hv hne).2,
    fun h u hu v hv hne ↦ ⟨hne, h u hu v hv hne⟩⟩

/-- Every simplex in `dowker R` belongs to `dowkerRips R`. -/
theorem dowker_le_dowkerRips (R : X → Y → Prop) : dowker R ≤ dowkerRips R := by
  intro σ hσ
  obtain ⟨hσne, y, hy⟩ := mem_dowker_iff.mp hσ
  exact mem_dowkerRips_iff.mpr
    ⟨hσne, fun u hu ↦ ⟨y, hy u hu⟩, fun u hu v hv _ ↦ ⟨y, hy u hu, hy v hv⟩⟩

/-- `dowkerRips R` has the same `1`-skeleton as `dowker R`. -/
@[simp]
theorem oneSkeleton_dowkerRips (R : X → Y → Prop) :
    (dowkerRips R).oneSkeleton = (dowker R).oneSkeleton := by
  classical
  ext u v
  rw [oneSkeleton_adj, oneSkeleton_dowker_adj]
  simp only [mem_dowkerRips_iff, Finset.insert_nonempty, true_and]
  refine and_congr_right fun huv ↦ ⟨fun ⟨_, hpair⟩ ↦ ?_, fun ⟨y, hyu, hyv⟩ ↦ ?_⟩
  · exact hpair u (Finset.mem_insert_self u {v}) v
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self v)) huv
  · refine ⟨fun w hw ↦ ?_, fun a ha b hb _ ↦ ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> exact ⟨y, ‹_›⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> exact ⟨y, ‹_›, ‹_›⟩

end Dowker

end PreDowker

section DowkerAndDowkerRips

open AbstractSimplicialComplex

variable {X Y : Type*}

/-- The Dowker abstract simplicial complex `D_R(X, Y)` for a vertex-covered relation
`∀ x : X, ∃ y : Y, R x y`, so that every vertex `{x}` is a simplex. -/
def dowker (R : X → Y → Prop) (hcov : ∀ x : X, ∃ y : Y, R x y) :
    AbstractSimplicialComplex X where
  toPreAbstractSimplicialComplex := PreDowker.dowker R
  singleton_mem x :=
    PreDowker.mem_dowker_iff.mpr
      ⟨Finset.singleton_nonempty x,
        let ⟨y, hy⟩ := hcov x
        ⟨y, by simp [hy]⟩⟩

/-- Definitional equation for `dowker`. -/
theorem dowker_def (R : X → Y → Prop) (hcov : ∀ x : X, ∃ y : Y, R x y) :
    dowker R hcov =
      { toPreAbstractSimplicialComplex := PreDowker.dowker R
        singleton_mem := fun x ↦
          PreDowker.mem_dowker_iff.mpr
            ⟨Finset.singleton_nonempty x,
              let ⟨y, hy⟩ := hcov x
              ⟨y, by simp [hy]⟩⟩ } := rfl

/-- Underlying precomplex of `dowker`. -/
@[simp]
theorem toPreAbstractSimplicialComplex_dowker (R : X → Y → Prop)
    (hcov : ∀ x : X, ∃ y : Y, R x y) :
    (dowker R hcov).toPreAbstractSimplicialComplex = PreDowker.dowker R := rfl

/-- Membership characterization for `dowker`. -/
@[simp, grind =]
theorem mem_dowker_iff {R : X → Y → Prop} {hcov : ∀ x : X, ∃ y : Y, R x y} {σ : Finset X} :
    σ ∈ dowker R hcov ↔ σ.Nonempty ∧ (PreDowker.witnessSet R σ).Nonempty := Iff.rfl

/-- Adjacency in the `1`-skeleton of `dowker R hcov`. -/
@[simp]
theorem oneSkeleton_dowker_adj {R : X → Y → Prop} {hcov : ∀ x : X, ∃ y : Y, R x y} {u v : X} :
    (dowker R hcov).oneSkeleton.Adj u v ↔ u ≠ v ∧ ∃ y : Y, R u y ∧ R v y :=
  PreDowker.oneSkeleton_dowker_adj

/-- `dowker` is monotone in the relation `R`. -/
theorem dowker_mono {R S : X → Y → Prop} (hRS : ∀ x y, R x y → S x y)
    (hcovR : ∀ x : X, ∃ y : Y, R x y) (hcovS : ∀ x : X, ∃ y : Y, S x y) :
    dowker R hcovR ≤ dowker S hcovS :=
  PreDowker.dowker_mono hRS

/-- The Dowker--Rips abstract simplicial complex `DR_R(X, Y) = F(D_R(X, Y))` defined as the flag
closure of the Dowker complex for a vertex-covered relation. -/
def dowkerRips (R : X → Y → Prop) (hcov : ∀ x : X, ∃ y : Y, R x y) :
    AbstractSimplicialComplex X :=
  (dowker R hcov).flagClosure

/-- Definitional equation for `dowkerRips`. -/
theorem dowkerRips_def (R : X → Y → Prop) (hcov : ∀ x : X, ∃ y : Y, R x y) :
    dowkerRips R hcov = (dowker R hcov).flagClosure := rfl

/-- For a vertex-covered relation, `dowkerRips` agrees with `PreDowker.dowkerRips`. -/
@[simp]
theorem toPreAbstractSimplicialComplex_dowkerRips (R : X → Y → Prop)
    (hcov : ∀ x : X, ∃ y : Y, R x y) :
    (dowkerRips R hcov).toPreAbstractSimplicialComplex = PreDowker.dowkerRips R := by
  apply SetLike.ext
  intro σ
  rw [mem_toPreAbstractSimplicialComplex, dowkerRips_def, mem_flagClosure_iff,
    PreDowker.mem_dowkerRips_iff, SimpleGraph.isClique_iff, Set.Pairwise]
  simp only [Finset.mem_coe, oneSkeleton_dowker_adj]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ⟨fun u _ ↦ hcov u, fun u hu v hv hne ↦ (h hu hv hne).2⟩,
    fun h u hu v hv hne ↦ ⟨hne, h.2 u hu v hv hne⟩⟩

/-- Membership characterization for `dowkerRips`: a nonempty finite set belongs to `DR_R(X, Y)` iff
every distinct pair of its vertices has a pairwise witness. -/
@[simp, grind =]
theorem mem_dowkerRips_iff {R : X → Y → Prop} {hcov : ∀ x : X, ∃ y : Y, R x y} {σ : Finset X} :
    σ ∈ dowkerRips R hcov ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, u ≠ v → ∃ y : Y, R u y ∧ R v y := by
  rw [← mem_toPreAbstractSimplicialComplex, toPreAbstractSimplicialComplex_dowkerRips,
    PreDowker.mem_dowkerRips_iff]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨fun u _ ↦ hcov u, h⟩⟩

/-- Every simplex of `dowker R hcov` lies in `dowkerRips R hcov`. -/
theorem dowker_le_dowkerRips (R : X → Y → Prop) (hcov : ∀ x : X, ∃ y : Y, R x y) :
    dowker R hcov ≤ dowkerRips R hcov :=
  le_flagClosure _

/-- `dowkerRips R hcov` has the same `1`-skeleton as `dowker R hcov`. -/
@[simp]
theorem oneSkeleton_dowkerRips (R : X → Y → Prop) (hcov : ∀ x : X, ∃ y : Y, R x y) :
    (dowkerRips R hcov).oneSkeleton = (dowker R hcov).oneSkeleton :=
  oneSkeleton_flagClosure _

/-- Every Dowker--Rips complex is a flag complex. -/
theorem isFlag_dowkerRips (R : X → Y → Prop) (hcov : ∀ x : X, ∃ y : Y, R x y) :
    (dowkerRips R hcov).IsFlag :=
  isFlag_flagClosure _

/-- Maximality among complexes sharing the `1`-skeleton of `D_R(X, Y)`: any complex `L` whose
`1`-skeleton is contained in that of `D_R(X, Y)` satisfies `L ≤ DR_R(X, Y)`. -/
theorem le_dowkerRips_iff_oneSkeleton_le {R : X → Y → Prop} {hcov : ∀ x : X, ∃ y : Y, R x y}
    {L : AbstractSimplicialComplex X} :
    L ≤ dowkerRips R hcov ↔ L.oneSkeleton ≤ (dowker R hcov).oneSkeleton :=
  oneSkeleton_le_iff_le_cliqueComplex.symm

/-- Uniqueness of the maximal flag complex sharing the `1`-skeleton of `D_R(X, Y)`: any flag
complex with the same `1`-skeleton as `D_R(X, Y)` equals `DR_R(X, Y)`. -/
theorem eq_dowkerRips_of_isFlag_of_oneSkeleton_eq {R : X → Y → Prop}
    {hcov : ∀ x : X, ∃ y : Y, R x y} {L : AbstractSimplicialComplex X}
    (hflag : L.IsFlag) (hskel : L.oneSkeleton = (dowker R hcov).oneSkeleton) :
    L = dowkerRips R hcov := by
  rw [← flagClosure_eq_self_iff.mpr hflag, flagClosure_def, hskel]
  rfl

/-- `dowkerRips` is monotone in the relation `R`. -/
theorem dowkerRips_mono {R S : X → Y → Prop} (hRS : ∀ x y, R x y → S x y)
    (hcovR : ∀ x : X, ∃ y : Y, R x y) (hcovS : ∀ x : X, ∃ y : Y, S x y) :
    dowkerRips R hcovR ≤ dowkerRips S hcovS :=
  flagClosure_mono (dowker_mono hRS hcovR hcovS)

end DowkerAndDowkerRips

section MetricDowkerAndRips

variable {X Y Z : Type*} [PseudoMetricSpace Z]

/-- The vertex-covered metric Dowker complex `D_\epsilon(X, Y)` at scale `\epsilon`. -/
abbrev metricDowker (x : X → Z) (y : Y → Z) (ε : ℝ)
    (hcov : ∀ i : X, ∃ j : Y, dist (x i) (y j) ≤ ε) : AbstractSimplicialComplex X :=
  dowker (PreDowker.metricRel x y ε) hcov

/-- The metric Dowker--Rips complex `DR_\epsilon(X, Y) = F(D_\epsilon(X, Y))` at scale
`\epsilon`. -/
abbrev metricDowkerRips (x : X → Z) (y : Y → Z) (ε : ℝ)
    (hcov : ∀ i : X, ∃ j : Y, dist (x i) (y j) ≤ ε) : AbstractSimplicialComplex X :=
  dowkerRips (PreDowker.metricRel x y ε) hcov

/-- Edge condition for the metric Dowker--Rips complex: `u ≠ v` are adjacent iff
there exists `y_j` with `dist (x_u, y_j) ≤ \epsilon` and `dist (x_v, y_j) ≤ \epsilon`. -/
theorem oneSkeleton_metricDowkerRips_adj_iff (x : X → Z) (y : Y → Z) (ε : ℝ)
    (hcov : ∀ i : X, ∃ j : Y, dist (x i) (y j) ≤ ε) (u v : X) :
    (metricDowkerRips x y ε hcov).oneSkeleton.Adj u v ↔
      u ≠ v ∧ ∃ j : Y, dist (x u) (y j) ≤ ε ∧ dist (x v) (y j) ≤ ε := by
  have hcov' : ∀ i : X, ∃ j : Y, PreDowker.metricRel x y ε i j := hcov
  change (dowkerRips (PreDowker.metricRel x y ε) hcov').oneSkeleton.Adj u v ↔ _
  rw [oneSkeleton_dowkerRips, oneSkeleton_dowker_adj]
  rfl

/-- Self-witness coverage lemma: for `Y = X` and `\epsilon ≥ 0`, every vertex witnesses itself. -/
theorem selfMetric_cov (x : X → Z) {ε : ℝ} (hε : 0 ≤ ε) (i : X) :
    ∃ j : X, dist (x i) (x j) ≤ ε :=
  ⟨i, by simpa only [dist_self] using hε⟩

/-- The self-witness metric Dowker complex `D_\epsilon(X, X)` for `\epsilon ≥ 0`. -/
abbrev selfMetricDowker (x : X → Z) {ε : ℝ} (hε : 0 ≤ ε) : AbstractSimplicialComplex X :=
  metricDowker x x ε (selfMetric_cov x hε)

/-- The self-witness metric Dowker--Rips complex `DR_\epsilon(X, X)` for `\epsilon ≥ 0`. -/
abbrev selfMetricDowkerRips (x : X → Z) {ε : ℝ} (hε : 0 ≤ ε) : AbstractSimplicialComplex X :=
  metricDowkerRips x x ε (selfMetric_cov x hε)

/-- The closed Vietoris--Rips complex `VR_\epsilon(X)` at scale `\epsilon`: a nonempty finite
subset `σ` is a simplex iff every distinct pair of its vertices lies at distance `≤ \epsilon`. -/
def closedVietorisRips (x : X → Z) (ε : ℝ) : AbstractSimplicialComplex X :=
  (SimpleGraph.fromRel (fun u v : X ↦ dist (x u) (x v) ≤ ε)).cliqueComplex

/-- Definitional equation for `closedVietorisRips`. -/
theorem closedVietorisRips_def (x : X → Z) (ε : ℝ) :
    closedVietorisRips x ε =
      (SimpleGraph.fromRel (fun u v : X ↦ dist (x u) (x v) ≤ ε)).cliqueComplex := rfl

/-- Pairwise membership characterization for `closedVietorisRips`. -/
@[simp, grind =]
theorem mem_closedVietorisRips_iff_pairwise {x : X → Z} {ε : ℝ} {σ : Finset X} :
    σ ∈ closedVietorisRips x ε ↔
      σ.Nonempty ∧ Set.Pairwise (σ : Set X) (fun u v ↦ dist (x u) (x v) ≤ ε) := by
  rw [closedVietorisRips_def, SimpleGraph.mem_cliqueComplex_iff, SimpleGraph.isClique_iff]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h u hu v hv huv
    exact (h hu hv huv).2.elim id (fun hvu ↦ dist_comm (x v) (x u) ▸ hvu)
  · intro h u hu v hv huv
    exact ⟨huv, Or.inl (h hu hv huv)⟩

/-- Membership characterization for `closedVietorisRips` at nonnegative scale `\epsilon ≥ 0`. -/
theorem mem_closedVietorisRips_iff {x : X → Z} {ε : ℝ} (hε : 0 ≤ ε) {σ : Finset X} :
    σ ∈ closedVietorisRips x ε ↔
      σ.Nonempty ∧ ∀ u ∈ σ, ∀ v ∈ σ, dist (x u) (x v) ≤ ε := by
  rw [mem_closedVietorisRips_iff_pairwise]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv ↦ ?_, fun h u hu v hv _ ↦ h u hu v hv⟩
  by_cases huv : u = v
  · subst huv; simpa only [dist_self] using hε
  · exact h hu hv huv

/-- Every closed Vietoris--Rips complex is a flag complex. -/
theorem isFlag_closedVietorisRips (x : X → Z) (ε : ℝ) :
    (closedVietorisRips x ε).IsFlag :=
  SimpleGraph.isFlag_cliqueComplex _

/-- Closed Vietoris--Rips complexes are monotone in `\epsilon`. -/
theorem closedVietorisRips_mono (x : X → Z) {ε₁ ε₂ : ℝ} (hle : ε₁ ≤ ε₂) :
    closedVietorisRips x ε₁ ≤ closedVietorisRips x ε₂ :=
  fun _ hσ ↦ mem_closedVietorisRips_iff_pairwise.mpr
    ⟨(mem_closedVietorisRips_iff_pairwise.mp hσ).1,
      fun _ hu _ hv huv ↦ ((mem_closedVietorisRips_iff_pairwise.mp hσ).2 hu hv huv).trans hle⟩

/-- For self-witnesses `Y = X` at `\epsilon ≥ 0`, `VR_\epsilon(X) ≤ DR_\epsilon(X, X)`. -/
theorem closedVietorisRips_le_selfMetricDowkerRips (x : X → Z) {ε : ℝ} (hε : 0 ≤ ε) :
    closedVietorisRips x ε ≤ selfMetricDowkerRips x hε := by
  intro σ hσ
  obtain ⟨hσne, hdist⟩ := (mem_closedVietorisRips_iff hε).mp hσ
  refine mem_dowkerRips_iff.mpr ⟨hσne, fun u hu v hv _ ↦ ⟨u, ?_, ?_⟩⟩
  · simp only [PreDowker.metricRel_iff, dist_self]; exact hε
  · simpa only [PreDowker.metricRel_iff, dist_comm] using hdist v hv u hu

/-- Conversely, by the triangle inequality, `DR_\epsilon(X, X) ≤ VR_{2\epsilon}(X)`. -/
theorem selfMetricDowkerRips_le_closedVietorisRips_two_mul (x : X → Z) {ε : ℝ} (hε : 0 ≤ ε) :
    selfMetricDowkerRips x hε ≤ closedVietorisRips x (2 * ε) := by
  intro σ hσ
  obtain ⟨hσne, hpair⟩ := mem_dowkerRips_iff.mp hσ
  refine (mem_closedVietorisRips_iff (mul_nonneg zero_le_two hε)).mpr ⟨hσne, fun u hu v hv ↦ ?_⟩
  by_cases huv : u = v
  · subst huv; simp only [dist_self]; exact mul_nonneg zero_le_two hε
  · obtain ⟨w, hw⟩ := hpair u hu v hv huv
    simp only [PreDowker.metricRel_iff] at hw
    calc
      dist (x u) (x v) ≤ dist (x u) (x w) + dist (x w) (x v) := dist_triangle _ _ _
      _ = dist (x u) (x w) + dist (x v) (x w) := by rw [dist_comm (x w) (x v)]
      _ ≤ ε + ε := add_le_add hw.1 hw.2
      _ = 2 * ε := (two_mul ε).symm

end MetricDowkerAndRips

section WitnessLossSeparation

/-- Concrete witness separation example: for the cyclic adjacency relation
`R i j ↔ i ≠ j` on `Fin 3`, all pairs have common witnesses so the full triangle lies in `DR_R`,
yet no single witness sees all three vertices (`PreDowker.witnessSet R Finset.univ = ∅`). -/
theorem exists_mem_dowkerRips_notMem_dowker :
    ∃ (R : Fin 3 → Fin 3 → Prop) (hcov : ∀ x : Fin 3, ∃ y : Fin 3, R x y)
      (σ : Finset (Fin 3)),
      σ ∈ dowkerRips R hcov ∧ σ ∉ dowker R hcov ∧
        PreDowker.witnessSet R σ = ∅ := by
  let R : Fin 3 → Fin 3 → Prop := fun x y ↦ x ≠ y
  have hcov : ∀ x : Fin 3, ∃ y : Fin 3, R x y := by
    intro x
    fin_cases x
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩
    · exact ⟨0, by decide⟩
  refine ⟨R, hcov, Finset.univ, ?_, ?_, ?_⟩
  · refine mem_dowkerRips_iff.mpr ⟨Finset.univ_nonempty, fun u _ v _ huv ↦ ?_⟩
    fin_cases u <;> fin_cases v <;> first
      | exact absurd rfl huv
      | exact ⟨0, by decide, by decide⟩
      | exact ⟨1, by decide, by decide⟩
      | exact ⟨2, by decide, by decide⟩
  · intro hmem
    obtain ⟨_, y, hy⟩ := mem_dowker_iff.mp hmem
    exact hy y (Finset.mem_univ y) rfl
  · ext y
    simp only [PreDowker.mem_witnessSet_iff, Set.mem_empty_iff_false,
      iff_false, not_forall]
    exact ⟨y, Finset.mem_univ y, fun h ↦ h rfl⟩

end WitnessLossSeparation

section KFlagification

open AbstractSimplicialComplex

variable {ι : Type*}

/-- The `k`-flagification `F_k(K)` of an abstract simplicial complex `K`: for
`k ≥ 1`, `F_k(K)` fills a nonempty simplex `\sigma` whenever all of its nonempty faces of
cardinality at most `k` (equivalently, for `|\sigma| \ge k`, all `(k - 1)`-dimensional faces)
belong to `K`. -/
def kFlagClosure (K : AbstractSimplicialComplex ι) (k : ℕ) :
    AbstractSimplicialComplex ι where
  faces := {σ : Finset ι | σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ.card ≤ k → τ ∈ K}
  isRelLowerSet_faces := fun {_} ⟨hσne, hσ⟩ ↦
    ⟨hσne, fun _ hρσ hρne ↦ ⟨hρne, fun τ hτρ hτne hτcard ↦ hσ τ (hτρ.trans hρσ) hτne hτcard⟩⟩
  singleton_mem v := ⟨Finset.singleton_nonempty v, fun τ hτ hτne _ ↦ by
    obtain rfl := (Finset.subset_singleton_iff.mp hτ).resolve_left hτne.ne_empty
    exact K.singleton_mem v⟩

/-- Definitional equation for `kFlagClosure`. -/
theorem kFlagClosure_def (K : AbstractSimplicialComplex ι) (k : ℕ) :
    kFlagClosure K k =
      { faces := {σ : Finset ι | σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ.card ≤ k → τ ∈ K}
        isRelLowerSet_faces := fun {_} ⟨hσne, hσ⟩ ↦
          ⟨hσne, fun _ hρσ hρne ↦
            ⟨hρne, fun τ hτρ hτne hτcard ↦ hσ τ (hτρ.trans hρσ) hτne hτcard⟩⟩
        singleton_mem := fun v ↦ ⟨Finset.singleton_nonempty v, fun τ hτ hτne _ ↦ by
          obtain rfl := (Finset.subset_singleton_iff.mp hτ).resolve_left hτne.ne_empty
          exact K.singleton_mem v⟩ } := rfl

/-- Membership characterization for `kFlagClosure`. -/
@[simp, grind =]
theorem mem_kFlagClosure_iff {K : AbstractSimplicialComplex ι} {k : ℕ} {σ : Finset ι} :
    σ ∈ kFlagClosure K k ↔ σ.Nonempty ∧ ∀ τ ⊆ σ, τ.Nonempty → τ.card ≤ k → τ ∈ K := Iff.rfl

/-- Every abstract simplicial complex is contained in its `k`-flagification. -/
theorem le_kFlagClosure (K : AbstractSimplicialComplex ι) (k : ℕ) : K ≤ kFlagClosure K k :=
  fun _ hσ ↦ mem_kFlagClosure_iff.mpr
    ⟨(K.isRelLowerSet_faces hσ).1, fun _ hτσ hτne _ ↦ K.isRelLowerSet_faces.mem_of_le hσ hτσ hτne⟩

/-- Taking `k`-flagification is monotone in `K`. -/
theorem kFlagClosure_mono {K L : AbstractSimplicialComplex ι} (hKL : K ≤ L) (k : ℕ) :
    kFlagClosure K k ≤ kFlagClosure L k :=
  fun _ ⟨hσne, hσ⟩ ↦ ⟨hσne, fun τ hτσ hτne hτcard ↦ hKL (hσ τ hτσ hτne hτcard)⟩

/-- Anti-monotonicity tradeoff in `k`: smaller `k` fills more aggressively, so
`k₁ ≤ k₂` implies `F_{k₂}(K) ≤ F_{k₁}(K)`. -/
theorem kFlagClosure_anti (K : AbstractSimplicialComplex ι) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    kFlagClosure K k₂ ≤ kFlagClosure K k₁ :=
  fun _ ⟨hσne, hσ⟩ ↦ ⟨hσne, fun τ hτσ hτne hτcard ↦ hσ τ hτσ hτne (hτcard.trans hk)⟩

/-- Taking `k`-flagification is idempotent (`F_k(F_k(K)) = F_k(K)`). -/
@[simp]
theorem kFlagClosure_kFlagClosure (K : AbstractSimplicialComplex ι) (k : ℕ) :
    kFlagClosure (kFlagClosure K k) k = kFlagClosure K k := by
  refine le_antisymm (fun σ hσ ↦ ?_) (le_kFlagClosure _ k)
  obtain ⟨hσne, hσ⟩ := mem_kFlagClosure_iff.mp hσ
  exact mem_kFlagClosure_iff.mpr ⟨hσne, fun τ hτσ hτne hτcard ↦
    (mem_kFlagClosure_iff.mp (hσ τ hτσ hτne hτcard)).2 τ Finset.Subset.rfl hτne hτcard⟩

/-- Ordinary flagification corresponds to `k = 2`: `kFlagClosure K 2 = K.flagClosure`. -/
@[simp]
theorem kFlagClosure_two_eq_flagClosure (K : AbstractSimplicialComplex ι) :
    kFlagClosure K 2 = K.flagClosure := by
  classical
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_kFlagClosure_iff, mem_flagClosure_iff]
  refine and_congr_right fun _ ↦ ⟨fun h u hu v hv huv ↦ ?_, fun h τ hτσ hτne hτcard ↦ ?_⟩
  · rw [oneSkeleton_adj]
    refine ⟨huv, h {u, v} (Finset.insert_subset_iff.mpr ⟨hu, Finset.singleton_subset_iff.mpr hv⟩)
      (Finset.insert_nonempty u {v}) ?_⟩
    rw [Finset.card_pair huv]
  · have hpos : 0 < τ.card := Finset.card_pos.mpr hτne
    rcases (by omega : τ.card = 1 ∨ τ.card = 2) with h1 | h2
    · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
      exact K.singleton_mem v
    · obtain ⟨u, v, huv, rfl⟩ := Finset.card_eq_two.mp h2
      have hu : u ∈ σ := hτσ (Finset.mem_insert_self u {v})
      have hv : v ∈ σ := hτσ (Finset.mem_insert_of_mem (Finset.mem_singleton_self v))
      exact (oneSkeleton_adj.mp (h hu hv huv)).2

/-- Taking `k = 1` fills every nonempty finite vertex subset (`kFlagClosure K 1 = ⊤`). -/
@[simp]
theorem kFlagClosure_one_eq_top (K : AbstractSimplicialComplex ι) :
    kFlagClosure K 1 = ⊤ := by
  refine SetLike.ext fun σ ↦ ?_
  rw [mem_kFlagClosure_iff, TauCeti.AbstractSimplicialComplex.mem_top_iff]
  refine ⟨fun h ↦ h.1, fun hσne ↦ ⟨hσne, fun τ _ hτne hτcard ↦ ?_⟩⟩
  have h1 : τ.card = 1 := le_antisymm hτcard (Finset.card_pos.mpr hτne)
  obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp h1
  exact K.singleton_mem v

/-- For every `k ≥ 1`, `k`-flagification preserves the `(k - 1)`-skeleton of `K`. -/
theorem skeleton_kFlagClosure_eq (K : AbstractSimplicialComplex ι) {k : ℕ} (hk : 1 ≤ k) :
    (kFlagClosure K k).skeleton (k - 1) = K.skeleton (k - 1) := by
  refine SetLike.ext fun σ ↦ ?_
  simp only [mem_skeleton, mem_kFlagClosure_iff]
  refine ⟨fun ⟨⟨hσne, hσ⟩, hcard⟩ ↦ ⟨hσ σ Finset.Subset.rfl hσne (by omega), hcard⟩,
    fun ⟨hσK, hcard⟩ ↦ ⟨⟨(K.isRelLowerSet_faces hσK).1,
      fun _ hτσ hτne _ ↦ K.isRelLowerSet_faces.mem_of_le hσK hτσ hτne⟩, hcard⟩⟩

/-- A simplex of cardinality `≥ k` (with `k ≥ 1`) belongs to `kFlagClosure K k` iff all of its
`(k - 1)`-dimensional faces (cardinality `k` subsets) belong to `K`. -/
theorem mem_kFlagClosure_iff_faces {K : AbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    {σ : Finset ι} (hcard : k ≤ σ.card) :
    σ ∈ kFlagClosure K k ↔ ∀ τ ⊆ σ, τ.card = k → τ ∈ K := by
  classical
  rw [mem_kFlagClosure_iff]
  constructor
  · intro ⟨_, hσ⟩ τ hτσ hτcard
    exact hσ τ hτσ (Finset.card_pos.mp (hτcard ▸ hk)) hτcard.le
  · intro hfaces
    refine ⟨Finset.card_pos.mp (hk.trans hcard), fun τ hτσ _ hτcard ↦ ?_⟩
    have hdiff_card : k - τ.card ≤ (σ \ τ).card := by
      rw [Finset.card_sdiff_of_subset hτσ]
      omega
    obtain ⟨η, hηsub, hηcard⟩ := Finset.exists_subset_card_eq hdiff_card
    have hdisj : Disjoint τ η := disjoint_sdiff_self_right.mono_right hηsub
    have hsub : τ ∪ η ⊆ σ := Finset.union_subset hτσ (hηsub.trans Finset.sdiff_subset)
    have hcard_un : (τ ∪ η).card = k := by
      rw [Finset.card_union_of_disjoint hdisj, hηcard]
      omega
    exact K.isRelLowerSet_faces.mem_of_le (hfaces (τ ∪ η) hsub hcard_un)
      Finset.subset_union_left ‹_›

/-- For a simplex `\sigma` of cardinality `k + 1` (dimension `k`, with `k ≥ 1`), `\sigma ∈ F_k(K)`
iff every nonempty proper face of `\sigma` belongs to `K` (equivalently all `(k - 1)`-faces). -/
theorem mem_kFlagClosure_iff_properFaces {K : AbstractSimplicialComplex ι} {k : ℕ} (hk : 1 ≤ k)
    {σ : Finset ι} (hcard : σ.card = k + 1) :
    σ ∈ kFlagClosure K k ↔ ∀ τ ⊂ σ, τ.Nonempty → τ ∈ K := by
  rw [mem_kFlagClosure_iff]
  refine (and_iff_right (Finset.card_pos.mp (by omega))).trans ?_
  constructor
  · intro h τ hτσ hτne
    have hlt : τ.card < σ.card := Finset.card_lt_card hτσ
    exact h τ hτσ.subset hτne (by omega)
  · intro h τ hτσ hτne hτcard
    exact h τ (Finset.ssubset_iff_subset_ne.mpr ⟨hτσ, fun heq ↦ by rw [heq] at hτcard; omega⟩) hτne

end KFlagification

end Papers.arxiv_2607_18692
