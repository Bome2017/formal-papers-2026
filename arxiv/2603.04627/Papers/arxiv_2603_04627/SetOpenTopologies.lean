module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Topology.CompactOpen
public import Papers.arxiv_2603_04627.FunctionTopologies

import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-!
# Set-Open Topologies, Ball-Like Topologies, and Uniform Comparison

Formalization of the set-open topologies, ball-like $u$-space subbases, and comparisons with
$\mathcal{Z}$-uniform convergence in Section 5 (`\label{TpUnfCnvDfn}`, and
`\label{BodyQuest3}`, lines 683–706) of Earnest Akofor, *Completeness of topological spaces: An
induction-free review* (`arXiv:2603.04627v1`, `Completeness.tex`),
verified under standard Lean axioms.

## Main declarations

- **Set-open topologies**:
  `BaseSpace.setOpenTube`, `BaseSpace.setOpenSubbase`, `BaseSpace.setOpenTopology`,
  `BaseSpace.compactOpenSetTopology`, `BaseSpace.completeOpenSetTopology`,
  `BaseSpace.induced_compactOpenSetTopology_eq_compactOpen`.
- **Ball-like $u$-space topologies (`\label{BallTopRmk}` (1))**:
  `BaseSpace.uBallTube`, `BaseSpace.uBallTube_eq_homTube`, `BaseSpace.uBallTube_eq_image_subset`,
  `BaseSpace.uBallTube_eq_biInter`, `BaseSpace.uBallSubbase`, `BaseSpace.uBallTopology`,
  `BaseSpace.uBallTopology_eq_homUniformOnTopology`, `BaseSpace.metricBallGradedBase`,
  `BaseSpace.uBallTopology_metricUStructure_eq_homUniformOnTopology`.
- **Comparison of $\tau_{\mathcal{Z} o}$ and $\tau_{uc|_{\mathcal{Z}}}$**:
  `BaseSpace.setOpenTopology_singletonFamily_eq_pi`,
  `BaseSpace.setOpenTopology_singletonFamily_eq_homPointwiseTopology`,
  `BaseSpace.boxUniformOnTopology_le_setOpenTopology`,
  `BaseSpace.homUniformOnTopology_le_setOpenTopology_of_finite`,
  `BaseSpace.not_homUniformTopology_le_setOpenTopology_cantor`,
  `BaseSpace.induced_homUniformOnTopology_le_setOpenTopology_of_isCompact`,
  `BaseSpace.induced_homCompactConvTopology_eq_compactOpen`,
  `BaseSpace.induced_homCompactConvTopology_equivEntourage_eq_compactOpen`.

## Source correspondence

- `Completeness.tex` (`arXiv:2603.04627v1`):
  - `\label{TpUnfCnvDfn}` (lines 683–688): `setOpenTube`, `setOpenTopology`,
    `compactOpenSetTopology`, `completeOpenSetTopology`,
    `induced_compactOpenSetTopology_eq_compactOpen`.
  - `\label{BallTopRmk}` item (1) (lines 691–696): `uBallTube`, `uBallSubbase`, `uBallTopology`,
    `uBallTopology_eq_homUniformOnTopology`, `metricBallGradedBase`.
  - `\label{BodyQuest3}` (lines 702–706): `setOpenTopology_singletonFamily_eq_homPointwiseTopology`,
    `boxUniformOnTopology_le_setOpenTopology`,
    `homUniformOnTopology_le_setOpenTopology_of_finite`,
    `induced_homUniformOnTopology_le_setOpenTopology_of_isCompact`,
    `induced_homCompactConvTopology_eq_compactOpen`.

## Formalization notes

- In `\label{TpUnfCnvDfn}` / `\label{BodyQuest3}` (lines 683 & 705), the inclusion
  $\tau_{\mathcal{Z} o} \subseteq \tau_{uc|_{\mathcal{Z}}}$ holds unconditionally for the literal
  box-type topology (`boxUniformOnTopology_le_setOpenTopology`), for finite families $Z \in
  \mathcal{Z}$ (`homUniformOnTopology_le_setOpenTopology_of_finite`), and on $C(Y, X)$ for
  compact families into an `lsb`-space
  (`induced_homUniformOnTopology_le_setOpenTopology_of_isCompact`), but fails for infinite
  non-compact $Z$ in the homogeneous uniform topology even on
  $C(\mathbb{N}, 2^{\mathbb{N}})$ (`not_homUniformTopology_le_setOpenTopology_cantor`).
-/

public section

namespace Papers.arxiv_2603_04627

open Filter Set Topology
open scoped NNReal Uniformity

universe u v

namespace BaseSpace

/-! ### Set-open topologies $\tau_{\mathcal{Z} o}$, $\tau_{co}$, and $\tau_{c_p o}$ -/

section SetOpenTopologies

variable {Y X : Type u} {EY : Type v}

/-- Set-open subbasic tube `{f : Y → X | Set.MapsTo f Z O}` sending `Z` into `O`. -/
def setOpenTube (Z : Set Y) (O : Set X) : Set (Y → X) :=
  {f : Y → X | Set.MapsTo f Z O}

theorem setOpenTube_def (Z : Set Y) (O : Set X) :
    setOpenTube Z O = {f : Y → X | Set.MapsTo f Z O} := by rfl

@[simp, grind =]
theorem mem_setOpenTube_iff {Z : Set Y} {O : Set X} {f : Y → X} :
    f ∈ setOpenTube Z O ↔ Set.MapsTo f Z O := by exact Iff.rfl

/-- Subbase of the `𝔖`-open topology on `Y → X`. -/
def setOpenSubbase [TopologicalSpace X] (𝔖 : Set (Set Y)) : Set (Set (Y → X)) :=
  {s : Set (Y → X) | ∃ Z ∈ 𝔖, ∃ O : Set X, IsOpen O ∧ s = setOpenTube Z O}

theorem setOpenSubbase_def [TopologicalSpace X] (𝔖 : Set (Set Y)) :
    setOpenSubbase (X := X) 𝔖 =
      {s : Set (Y → X) | ∃ Z ∈ 𝔖, ∃ O : Set X, IsOpen O ∧ s = setOpenTube Z O} := by rfl

@[simp, grind =]
theorem mem_setOpenSubbase_iff [TopologicalSpace X] {𝔖 : Set (Set Y)} {s : Set (Y → X)} :
    s ∈ setOpenSubbase (X := X) 𝔖 ↔
      ∃ Z ∈ 𝔖, ∃ O : Set X, IsOpen O ∧ s = setOpenTube Z O := by exact Iff.rfl

/-- The `𝔖`-open topology generated on `Y → X` by `{setOpenTube Z O | Z ∈ 𝔖, IsOpen O}`. -/
@[instance_reducible]
def setOpenTopology [TopologicalSpace X] (𝔖 : Set (Set Y)) : TopologicalSpace (Y → X) :=
  TopologicalSpace.generateFrom (setOpenSubbase 𝔖)

theorem setOpenTopology_def [TopologicalSpace X] (𝔖 : Set (Set Y)) :
    setOpenTopology (X := X) 𝔖 = TopologicalSpace.generateFrom (setOpenSubbase 𝔖) := by rfl

/-- The compact-open topology defined on all maps `Y → X` via `compactFamily Y`. -/
@[instance_reducible]
def compactOpenSetTopology (Y X : Type u) [TopologicalSpace Y] [TopologicalSpace X] :
    TopologicalSpace (Y → X) :=
  setOpenTopology (compactFamily Y)

theorem compactOpenSetTopology_def (Y X : Type u) [TopologicalSpace Y] [TopologicalSpace X] :
    compactOpenSetTopology Y X = setOpenTopology (compactFamily Y) := by rfl

/-- The complete-open topology defined on `Y → X` via `completeFamily BY`. -/
@[instance_reducible]
def completeOpenSetTopology [TopologicalSpace Y] [TopologicalSpace X] (BY : GradedBase Y EY) :
    TopologicalSpace (Y → X) :=
  setOpenTopology (completeFamily BY)

theorem completeOpenSetTopology_def [TopologicalSpace Y] [TopologicalSpace X]
    (BY : GradedBase Y EY) :
    completeOpenSetTopology (X := X) BY = setOpenTopology (completeFamily BY) := by rfl

/-- On continuous maps `C(Y, X)`, the subspace topology induced by `compactOpenSetTopology Y X`
coincides with `ContinuousMap.compactOpen`. -/
theorem induced_compactOpenSetTopology_eq_compactOpen [TopologicalSpace Y] [TopologicalSpace X] :
    (compactOpenSetTopology Y X).induced (DFunLike.coe : C(Y, X) → (Y → X)) =
      ContinuousMap.compactOpen := by
  rw [compactOpenSetTopology_def, setOpenTopology_def, induced_generateFrom_eq,
    ContinuousMap.compactOpen_eq]
  congr 1
  ext W
  simp only [Set.mem_image, setOpenSubbase_def, Set.mem_ofPred_eq, mem_compactFamily_iff,
    Set.mem_image2]
  refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨K, hK, O, hO, rfl⟩, rfl⟩
    exact ⟨K, hK, O, hO, rfl⟩
  · rintro ⟨K, hK, O, hO, rfl⟩
    exact ⟨setOpenTube K O, ⟨K, hK, O, hO, rfl⟩, rfl⟩

end SetOpenTopologies

/-! ### Ball-like convergence topologies on $u$-spaces and set-open comparison -/

section BallTopologyAndSetOpenComparison

variable {Y X : Type u} {Z_u E : Type v}

/-- Ball-like tube `{g : Y → X | ∀ y ∈ S, g y ∈ U.uBall ε (f y)}` around `f : Y → X` on `S : Set Y`
for a $u$-structure `U : UStructure X Z_u` and radius `ε : Set Z_u`. -/
def uBallTube [TopologicalSpace X] [TopologicalSpace Z_u] (U : UStructure X Z_u) (ε : Set Z_u)
    (S : Set Y) (f : Y → X) : Set (Y → X) :=
  {g : Y → X | ∀ y ∈ S, g y ∈ U.uBall ε (f y)}

theorem uBallTube_def [TopologicalSpace X] [TopologicalSpace Z_u] (U : UStructure X Z_u)
    (ε : Set Z_u) (S : Set Y) (f : Y → X) :
    uBallTube U ε S f = {g : Y → X | ∀ y ∈ S, g y ∈ U.uBall ε (f y)} := by rfl

@[simp, grind =]
theorem mem_uBallTube_iff [TopologicalSpace X] [TopologicalSpace Z_u] {U : UStructure X Z_u}
    {ε : Set Z_u} {S : Set Y} {f g : Y → X} :
    g ∈ uBallTube U ε S f ↔ ∀ y ∈ S, g y ∈ U.uBall ε (f y) := by exact Iff.rfl

/-- `uBallTube` is a special case of `homTube` with pointwise $u$-balls around `f`. -/
theorem uBallTube_eq_homTube [TopologicalSpace X] [TopologicalSpace Z_u] (U : UStructure X Z_u)
    (ε : Set Z_u) (S : Set Y) (f : Y → X) :
    uBallTube U ε S f = homTube S (fun y ↦ U.uBall ε (f y)) := by
  ext g; simp only [mem_uBallTube_iff, mem_homTube_iff]

/-- `uBallTube` expressed directly via image inclusion `{u (f y, g y) | y ∈ S} ⊆ ε`. -/
theorem uBallTube_eq_image_subset [TopologicalSpace X] [TopologicalSpace Z_u]
    (U : UStructure X Z_u) (ε : Set Z_u) (S : Set Y) (f : Y → X) :
    uBallTube U ε S f = {g : Y → X | (fun y ↦ U.u (f y, g y)) '' S ⊆ ε} := by
  ext g
  simp only [mem_uBallTube_iff, UStructure.mem_uBall_iff, Set.mem_ofPred_eq, Set.image_subset_iff]
  rfl

/-- `uBallTube` expressed as the pointwise intersection over `y ∈ S` of coordinate $u$-ball
cylinders. -/
theorem uBallTube_eq_biInter [TopologicalSpace X] [TopologicalSpace Z_u] (U : UStructure X Z_u)
    (ε : Set Z_u) (S : Set Y) (f : Y → X) :
    uBallTube U ε S f = ⋂ y ∈ S, {g : Y → X | g y ∈ U.uBall ε (f y)} := by
  ext g; simp only [mem_uBallTube_iff, Set.mem_iInter, Set.mem_ofPred_eq]

/-- Subbase of ball-like sets `{uBallTube U ε S f | ε ∈ ℰ, S ∈ 𝔖, f : Y → X}`. -/
def uBallSubbase [TopologicalSpace X] [TopologicalSpace Z_u] (U : UStructure X Z_u)
    (ℰ : Set (Set Z_u)) (𝔖 : Set (Set Y)) : Set (Set (Y → X)) :=
  {s : Set (Y → X) | ∃ ε ∈ ℰ, ∃ S ∈ 𝔖, ∃ f : Y → X, s = uBallTube U ε S f}

theorem uBallSubbase_def [TopologicalSpace X] [TopologicalSpace Z_u] (U : UStructure X Z_u)
    (ℰ : Set (Set Z_u)) (𝔖 : Set (Set Y)) :
    uBallSubbase U ℰ 𝔖 =
      {s : Set (Y → X) | ∃ ε ∈ ℰ, ∃ S ∈ 𝔖, ∃ f : Y → X, s = uBallTube U ε S f} := by rfl

/-- The topology of ball-like convergence generated on `Y → X` by `uBallSubbase U ℰ 𝔖`. -/
@[instance_reducible]
def uBallTopology [TopologicalSpace X] [TopologicalSpace Z_u] (U : UStructure X Z_u)
    (ℰ : Set (Set Z_u)) (𝔖 : Set (Set Y)) : TopologicalSpace (Y → X) :=
  TopologicalSpace.generateFrom (uBallSubbase U ℰ 𝔖)

theorem uBallTopology_def [TopologicalSpace X] [TopologicalSpace Z_u] (U : UStructure X Z_u)
    (ℰ : Set (Set Z_u)) (𝔖 : Set (Set Y)) :
    uBallTopology U ℰ 𝔖 = TopologicalSpace.generateFrom (uBallSubbase U ℰ 𝔖) := by rfl

/-- When a graded base `BX : GradedBase X ℰ` has each grade cover equal to `{U.uBall ε.1 x | x}`,
`uBallTopology U ℰ 𝔖` coincides with `homUniformOnTopology BX 𝔖`. -/
theorem uBallTopology_eq_homUniformOnTopology [TopologicalSpace X] [TopologicalSpace Z_u]
    (U : UStructure X Z_u) (ℰ : Set (Set Z_u)) (𝔖 : Set (Set Y)) (BX : GradedBase X ℰ)
    (hcover : ∀ ε : ℰ, BX.cover ε = Set.range (U.uBall ε.1)) :
    uBallTopology U ℰ 𝔖 = homUniformOnTopology BX 𝔖 := by
  classical
  by_cases hne : Nonempty (Y → X)
  · obtain ⟨f₀⟩ := hne
    rw [uBallTopology_def, homUniformOnTopology_def]
    congr 1
    ext s
    simp only [uBallSubbase_def, homUniformOnSubbase_def, Set.mem_ofPred_eq]
    refine ⟨?_, ?_⟩
    · rintro ⟨ε, hε, S, hS, f, rfl⟩
      exact ⟨S, hS, ⟨ε, hε⟩, fun y ↦ U.uBall ε (f y),
        fun y _ ↦ by rw [hcover]; exact ⟨f y, rfl⟩, uBallTube_eq_homTube U ε S f⟩
    · rintro ⟨S, hS, ε, O, hO, rfl⟩
      have hex : ∀ y ∈ S, ∃ x : X, U.uBall ε.1 x = O y := fun y hy ↦ by
        rw [hcover] at hO; exact hO y hy
      let f : Y → X := fun y ↦ if hy : y ∈ S then (hex y hy).choose else f₀ y
      refine ⟨ε.1, ε.2, S, hS, f, ?_⟩
      ext g
      simp only [mem_homTube_iff, mem_uBallTube_iff]
      refine forall₂_congr fun y hy ↦ ?_
      simp only [f, hy, ↓reduceDIte, (hex y hy).choose_spec]
  · rw [not_nonempty_iff] at hne
    refine TopologicalSpace.ext_iff.mpr fun s ↦ ?_
    have hs : s = ∅ := Set.eq_empty_of_isEmpty s
    subst hs
    simp only [isOpen_empty]

/-- Canonical graded base on a pseudometric space `X` whose grade-`ε` cover consists of open
$u$-balls `{(metricUStructure X).uBall ε.1 x | x : X}` (`\label{BallTopRmk}` (1)). -/
def metricBallGradedBase (X : Type u) [PseudoMetricSpace X] : GradedBase X metricBallSets where
  cover ε := Set.range ((metricUStructure X).uBall ε.1)
  isOpen_mem ε _ hs := by
    obtain ⟨x, rfl⟩ := hs
    obtain ⟨r, _, hr⟩ := ε.2
    rw [hr, uBall_metricUStructure]
    exact Metric.isOpen_ball
  isCover ε x := by
    refine ⟨(metricUStructure X).uBall ε.1 x, ⟨x, rfl⟩, ?_⟩
    obtain ⟨r, hr, hε⟩ := ε.2
    rw [hε, uBall_metricUStructure]
    exact Metric.mem_ball_self hr
  isSubbasis := by
    refine le_antisymm ?_ (le_generateFrom ?_)
    · intro O hO
      rw [@isOpen_iff_forall_mem_open X (TopologicalSpace.generateFrom _) O]
      intro x hx
      obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hO x hx
      let r' : ℝ≥0 := ⟨r, hr.le⟩
      let ε : metricBallSets := ⟨Set.Iio r', r', hr, rfl⟩
      refine ⟨Metric.ball x r', hsub, ?_, Metric.mem_ball_self hr⟩
      exact @TopologicalSpace.isOpen_generateFrom_of_mem X _ (Metric.ball x r')
        (Set.mem_iUnion.mpr ⟨ε, x, uBall_metricUStructure r' x⟩)
    · rintro _ ⟨_, ⟨ε, rfl⟩, x, rfl⟩
      obtain ⟨r, _, hε⟩ := ε.2
      rw [hε, uBall_metricUStructure]
      exact Metric.isOpen_ball

theorem metricBallGradedBase_cover (X : Type u) [PseudoMetricSpace X] (ε : metricBallSets) :
    (metricBallGradedBase X).cover ε = Set.range ((metricUStructure X).uBall ε.1) := by rfl

/-- On any pseudometric space `X`, `uBallTopology (metricUStructure X) metricBallSets 𝔖` coincides
with `homUniformOnTopology (metricBallGradedBase X) 𝔖` (`\label{BallTopRmk}` (1)). -/
theorem uBallTopology_metricUStructure_eq_homUniformOnTopology [PseudoMetricSpace X]
    (𝔖 : Set (Set Y)) :
    uBallTopology (metricUStructure X) metricBallSets 𝔖 =
      homUniformOnTopology (metricBallGradedBase X) 𝔖 :=
  uBallTopology_eq_homUniformOnTopology (metricUStructure X) metricBallSets 𝔖
    (metricBallGradedBase X) (metricBallGradedBase_cover X)

/-- The singleton-open topology `setOpenTopology (singletonFamily Y)` equals the product topology
`Pi.topologicalSpace` on `Y → X`. -/
theorem setOpenTopology_singletonFamily_eq_pi [TopologicalSpace X] :
    setOpenTopology (X := X) (singletonFamily Y) = Pi.topologicalSpace := by
  refine le_antisymm ?_ ?_
  · rw [← @continuous_id_iff_le (Y → X) (setOpenTopology (singletonFamily Y)) Pi.topologicalSpace,
      @continuous_pi_iff _ _ _ (setOpenTopology (singletonFamily Y))]
    intro y
    rw [@continuous_def _ _ (setOpenTopology (singletonFamily Y)) _]
    intro O hO
    have heq : (fun f : Y → X ↦ id f y) ⁻¹' O = setOpenTube ({y} : Set Y) O := by
      ext f; simp [setOpenTube_def]
    rw [heq, setOpenTopology_def]
    exact @TopologicalSpace.isOpen_generateFrom_of_mem (Y → X) (setOpenSubbase (singletonFamily Y))
      (setOpenTube ({y} : Set Y) O) (mem_setOpenSubbase_iff.mpr
        ⟨{y}, mem_singletonFamily_iff.mpr ⟨y, rfl⟩, O, hO, rfl⟩)
  · rw [setOpenTopology_def]
    refine le_generateFrom ?_
    rintro _ hs
    obtain ⟨_, hy, O, hO, rfl⟩ := mem_setOpenSubbase_iff.mp hs
    obtain ⟨y, rfl⟩ := mem_singletonFamily_iff.mp hy
    have heq : setOpenTube ({y} : Set Y) O = (fun f : Y → X ↦ f y) ⁻¹' O := by
      ext f; simp [setOpenTube_def]
    rw [heq]
    exact hO.preimage (continuous_apply y)

/-- The singleton-open topology equals `homPointwiseTopology BX` for every graded base `BX`. -/
theorem setOpenTopology_singletonFamily_eq_homPointwiseTopology [TopologicalSpace X]
    (BX : GradedBase X E) :
    setOpenTopology (X := X) (singletonFamily Y) = homPointwiseTopology (Y := Y) BX := by
  rw [setOpenTopology_singletonFamily_eq_pi, homPointwiseTopology_eq_pi]

/-- Every `𝔖`-open set is open in the literal box-type topology `boxUniformOnTopology 𝔖`. -/
theorem boxUniformOnTopology_le_setOpenTopology [TopologicalSpace X] (𝔖 : Set (Set Y)) :
    boxUniformOnTopology (X := X) 𝔖 ≤ setOpenTopology 𝔖 := by
  rw [setOpenTopology_def, boxUniformOnTopology_def]
  refine le_generateFrom ?_
  rintro _ hs
  obtain ⟨Z, hZ, O, hO, rfl⟩ := mem_setOpenSubbase_iff.mp hs
  exact @TopologicalSpace.isOpen_generateFrom_of_mem (Y → X) _ (setOpenTube Z O)
    (mem_boxUniformOnSubbase_iff.mpr ⟨Z, hZ, fun _ ↦ O, fun _ _ ↦ hO, by
      ext f; simp only [mem_setOpenTube_iff, mem_homTube_iff, Set.MapsTo]⟩)

/-- Whenever every `Z ∈ 𝔖` is finite, `homUniformOnTopology BX 𝔖` refines `setOpenTopology 𝔖` on
all maps `Y → X`. -/
theorem homUniformOnTopology_le_setOpenTopology_of_finite [TopologicalSpace X]
    (BX : GradedBase X E) {𝔖 : Set (Set Y)} (hfin : ∀ Z ∈ 𝔖, Z.Finite) :
    homUniformOnTopology BX 𝔖 ≤ setOpenTopology 𝔖 := by
  classical
  rw [setOpenTopology_def]
  refine le_generateFrom ?_
  rintro _ hs
  obtain ⟨Z, hZ, O, hO, rfl⟩ := mem_setOpenSubbase_iff.mp hs
  let t := homUniformOnTopology BX 𝔖
  rw [@isOpen_iff_forall_mem_open (Y → X) t]
  intro f hf
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis (t := ‹TopologicalSpace X›)
    BX.isSubbasis.symm
  have hpoint : ∀ y ∈ Z, ∃ F : Set (Set X), F.Finite ∧ F ⊆ BX.total ∧ f y ∈ ⋂₀ F ∧ ⋂₀ F ⊆ O := by
    intro y hy
    obtain ⟨_, ⟨F, ⟨hFf, hFsub⟩, rfl⟩, hfy, hFO⟩ := hbasis.isOpen_iff.mp hO (f y) (hf hy)
    exact ⟨F, hFf, hFsub, hfy, hFO⟩
  choose! F hFf hFsub hfy hFO using hpoint
  let tubeFor : Y → Set X → Set (Y → X) := fun y₀ s ↦
    if hs : s ∈ BX.total then
      let ε := (GradedBase.mem_total_iff.mp hs).choose
      homTube Z (fun y ↦ if y = y₀ then s else (BX.isCover ε (f y)).choose)
    else Set.univ
  let W : Set (Y → X) := ⋂ y ∈ Z, ⋂ s ∈ F y, tubeFor y s
  refine ⟨W, ?_, ?_, ?_⟩
  · intro g hg y hy
    apply hFO y hy
    intro s hs
    have hmem := Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hg y hy) s hs
    have hs_tot : s ∈ BX.total := hFsub y hy hs
    simp only [tubeFor, hs_tot, ↓reduceDIte, mem_homTube_iff] at hmem
    simpa only [↓reduceIte] using hmem y hy
  · refine @Set.Finite.isOpen_biInter (Y → X) Y t Z (fun y ↦ ⋂ s ∈ F y, tubeFor y s)
        (hfin Z hZ) fun y hy ↦
      @Set.Finite.isOpen_biInter (Y → X) (Set X) t (F y) (tubeFor y) (hFf y hy) fun s hs ↦ ?_
    have hs_tot : s ∈ BX.total := hFsub y hy hs
    let ε := (GradedBase.mem_total_iff.mp hs_tot).choose
    have hε : s ∈ BX.cover ε := (GradedBase.mem_total_iff.mp hs_tot).choose_spec
    simp only [tubeFor, hs_tot, ↓reduceDIte]
    rw [show t = TopologicalSpace.generateFrom (homUniformOnSubbase BX 𝔖) from
      homUniformOnTopology_def BX 𝔖]
    refine @TopologicalSpace.isOpen_generateFrom_of_mem (Y → X) (homUniformOnSubbase BX 𝔖)
      (homTube Z (fun z ↦ if z = y then s else (BX.isCover ε (f z)).choose))
      (mem_homUniformOnSubbase_iff.mpr ⟨Z, hZ, ε, _, fun z _ ↦ ?_, rfl⟩)
    by_cases hzy : z = y <;> simp only [hzy, ↓reduceIte]
    exacts [hε, (BX.isCover ε (f z)).choose_spec.1]
  · refine Set.mem_iInter₂.mpr fun y hy ↦ Set.mem_iInter₂.mpr fun s hs ↦ ?_
    have hs_tot : s ∈ BX.total := hFsub y hy hs
    let ε := (GradedBase.mem_total_iff.mp hs_tot).choose
    simp only [tubeFor, hs_tot, ↓reduceDIte, mem_homTube_iff]
    intro z _
    by_cases hzy : z = y <;> simp only [hzy, ↓reduceIte]
    exacts [hfy y hy s hs, (BX.isCover ε (f z)).choose_spec.2]

/-- Counterexample showing that for infinite non-compact `Z = Set.univ` on `Y = ℕ`,
`setOpenTopology {Set.univ}` is not coarser than `homUniformTopology cantorGradedBase` (even on
continuous functions `C(ℕ, ℕ → Bool)`). -/
theorem not_homUniformTopology_le_setOpenTopology_cantor :
    ¬ ((homUniformTopology (Y := ℕ) cantorGradedBase).induced
        (DFunLike.coe : C(ℕ, ℕ → Bool) → (ℕ → (ℕ → Bool))) ≤
      (setOpenTopology {Set.univ}).induced
        (DFunLike.coe : C(ℕ, ℕ → Bool) → (ℕ → (ℕ → Bool)))) := by
  intro hle
  let z₀ : ℕ → Bool := fun _ ↦ false
  let O : Set (ℕ → Bool) := ({z₀} : Set (ℕ → Bool))ᶜ
  have hO : IsOpen O := isClosed_singleton.isOpen_compl
  let S : Set C(ℕ, ℕ → Bool) := DFunLike.coe ⁻¹' setOpenTube Set.univ O
  have hS_setOpen : @IsOpen C(ℕ, ℕ → Bool)
      ((setOpenTopology {Set.univ}).induced DFunLike.coe) S := by
    rw [setOpenTopology_def]
    exact ⟨setOpenTube Set.univ O,
      @TopologicalSpace.isOpen_generateFrom_of_mem (ℕ → (ℕ → Bool)) _
        (setOpenTube Set.univ O) (mem_setOpenSubbase_iff.mpr ⟨Set.univ, rfl, O, hO, rfl⟩), rfl⟩
  have hS_unif : @IsOpen C(ℕ, ℕ → Bool)
      ((homUniformTopology cantorGradedBase).induced DFunLike.coe) S := hle S hS_setOpen
  let f : C(ℕ, ℕ → Bool) := ⟨fun n m ↦ decide (m = n), continuous_of_discreteTopology⟩
  let g : ℕ → C(ℕ, ℕ → Bool) := fun k ↦
    ⟨fun n m ↦ decide (n ≤ k ∧ m = n), continuous_of_discreteTopology⟩
  have hfS : f ∈ S := fun n _ hfn ↦ by
    have h1 : f n n = false := congrFun hfn n
    change decide (n = n) = false at h1
    simp at h1
  have hg_not_S : ∀ k : ℕ, g k ∉ S := fun k hgk ↦ by
    have hmem : (g k : ℕ → (ℕ → Bool)) (k + 1) ∈ O := hgk (Set.mem_univ (k + 1))
    refine hmem ?_
    ext m
    change decide (k + 1 ≤ k ∧ m = k + 1) = false
    simp
  have hconv : @DirectedNet.Tendsto C(ℕ, ℕ → Bool)
      ((homUniformTopology cantorGradedBase).induced DFunLike.coe) (DirectedNet.ofSeq g) f := by
    rw [@DirectedNet.tendsto_iff_netFilter_le C(ℕ, ℕ → Bool)
      ((homUniformTopology cantorGradedBase).induced DFunLike.coe),
      @nhds_induced (ℕ → (ℕ → Bool)) C(ℕ, ℕ → Bool)
        (homUniformTopology cantorGradedBase) DFunLike.coe f,
      ← Filter.map_le_iff_le_comap, ← DirectedNet.netFilter_comp,
      ← @DirectedNet.tendsto_iff_netFilter_le (ℕ → (ℕ → Bool))
        (homUniformTopology cantorGradedBase),
      homUniformTopology_def, tendsto_homUniformOnTopology_iff,
      ← tendstoUniformlyBase_iff_singleton_univ, tendstoUniformlyBase_iff]
    intro ε P hP
    refine ⟨ULift.up ε, fun i hi n ↦ ?_⟩
    obtain ⟨p, hp⟩ := mem_cantorGradedBase_cover_iff.mp (hP n).1
    rw [← hp, mem_cantorCylinder_iff]
    intro m
    have hpm : p m = decide (m.1 = n) := (mem_cantorCylinder_iff.mp (hp ▸ (hP n).2) m).symm
    have hge : ε ≤ i.down := hi
    change decide (n ≤ i.down ∧ m.1 = n) = p m
    by_cases hni : n ≤ i.down
    · simp [hni, hpm]
    · have hmn : m.1 ≠ n := by omega
      simp [hni, hmn, hpm]
  obtain ⟨i₀, hi₀⟩ := (@DirectedNet.tendsto_iff C(ℕ, ℕ → Bool)
    ((homUniformTopology cantorGradedBase).induced DFunLike.coe)).mp hconv S
    (@IsOpen.mem_nhds C(ℕ, ℕ → Bool)
      ((homUniformTopology cantorGradedBase).induced DFunLike.coe) f S hS_unif hfS)
  exact hg_not_S i₀.down (hi₀ i₀ (Nat.le_refl i₀.down))

/-- On continuous maps `C(Y, X)` into an `lsb`-space `BX`, whenever `𝔖` consists of compact sets
and is closed under compact subsets (`L ⊆ Z ∈ 𝔖` compact implies `L ∈ 𝔖`), the induced
`𝔖`-uniform topology refines the induced `𝔖`-open topology. -/
theorem induced_homUniformOnTopology_le_setOpenTopology_of_isCompact
    [TopologicalSpace Y] [TopologicalSpace X] {BX : GradedBase X E}
    (hBX : BX.IsLocallySymmetric) {𝔖 : Set (Set Y)} (hcomp : ∀ Z ∈ 𝔖, IsCompact Z)
    (hclosed_inter : ∀ ⦃Z : Set Y⦄, Z ∈ 𝔖 → ∀ ⦃K : Set Y⦄, IsCompact K → K ⊆ Z → K ∈ 𝔖) :
    (homUniformOnTopology BX 𝔖).induced (DFunLike.coe : C(Y, X) → (Y → X)) ≤
      (setOpenTopology 𝔖).induced (DFunLike.coe : C(Y, X) → (Y → X)) := by
  classical
  rw [setOpenTopology_def, induced_generateFrom_eq]
  refine le_generateFrom ?_
  rintro _ ⟨_, hs, rfl⟩
  obtain ⟨Z, hZ, O, hO, rfl⟩ := mem_setOpenSubbase_iff.mp hs
  let tC := (homUniformOnTopology BX 𝔖).induced (DFunLike.coe : C(Y, X) → (Y → X))
  rw [@isOpen_iff_forall_mem_open C(Y, X) tC]
  intro f hf
  rw [Set.mem_preimage, mem_setOpenTube_iff] at hf
  have hbasis := TopologicalSpace.isTopologicalBasis_of_subbasis (t := ‹TopologicalSpace X›)
    BX.isSubbasis.symm
  have hpoint : ∀ x ∈ O, ∃ F : Set (Set X), F.Finite ∧ F ⊆ BX.total ∧ x ∈ ⋂₀ F ∧ ⋂₀ F ⊆ O := by
    intro x hx
    obtain ⟨_, ⟨F, ⟨hFf, hFsub⟩, rfl⟩, hxF, hFO⟩ := hbasis.isOpen_iff.mp hO x hx
    exact ⟨F, hFf, hFsub, hxF, hFO⟩
  choose! F hFf hFsub hxF hFO using hpoint
  have hclopen : ∀ y ∈ Z, IsClopen (f ⁻¹' (⋂₀ F (f y))) := fun y hy ↦ by
    refine IsClopen.preimage ?_ f.continuous
    refine ⟨@isClosed_sInter X _ _ fun s hs ↦ ?_,
      (hFf (f y) (hf hy)).isOpen_sInter fun s hs ↦ ?_⟩
    · obtain ⟨ε, hε⟩ := GradedBase.mem_total_iff.mp (hFsub (f y) (hf hy) hs)
      exact (hBX.isClopen_of_mem_cover hε).isClosed
    · exact BX.isOpen_of_mem_total (hFsub (f y) (hf hy) hs)
  obtain ⟨A, hcover⟩ := (hcomp Z hZ).elim_finite_subcover
    (fun y : Z ↦ f ⁻¹' (⋂₀ F (f y.1)))
    (fun y ↦ (hclopen y.1 y.2).isOpen)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxF (f y) (hf hy)⟩)
  let K : Z → Set Y := fun y ↦ Z ∩ f ⁻¹' (⋂₀ F (f y.1))
  have hK_mem : ∀ y : Z, K y ∈ 𝔖 := fun y ↦
    hclosed_inter hZ ((hcomp Z hZ).inter_right (hclopen y.1 y.2).isClosed) Set.inter_subset_left
  let U : Set C(Y, X) :=
    ⋂ y ∈ A, ⋂ s ∈ F (f y.1), DFunLike.coe ⁻¹' homTube (K y) (fun _ ↦ s)
  refine ⟨U, ?_, ?_, ?_⟩
  · intro g hg z hz
    obtain ⟨y, hyA, hzy⟩ := Set.mem_iUnion₂.mp (hcover hz)
    apply hFO (f y.1) (hf y.2)
    intro s hs
    exact mem_homTube_iff.mp (Set.mem_iInter₂.mp (Set.mem_iInter₂.mp hg y hyA) s hs) z ⟨hz, hzy⟩
  · refine @Set.Finite.isOpen_biInter C(Y, X) Z tC (A : Set Z) _ A.finite_toSet fun y _ ↦
      @Set.Finite.isOpen_biInter C(Y, X) (Set X) tC (F (f y.1)) _ (hFf (f y.1) (hf y.2))
        fun s hs ↦ ?_
    obtain ⟨ε, hε⟩ := GradedBase.mem_total_iff.mp (hFsub (f y.1) (hf y.2) hs)
    refine ⟨homTube (K y) (fun _ ↦ s), ?_, rfl⟩
    rw [homUniformOnTopology_def]
    exact @TopologicalSpace.isOpen_generateFrom_of_mem (Y → X) _ (homTube (K y) (fun _ ↦ s))
      (mem_homUniformOnSubbase_iff.mpr ⟨K y, hK_mem y, ε, _, fun _ _ ↦ hε, rfl⟩)
  · refine Set.mem_iInter₂.mpr fun y _ ↦ Set.mem_iInter₂.mpr fun s hs ↦ ?_
    rw [Set.mem_preimage, mem_homTube_iff]
    exact fun z hzK ↦ hzK.2 s hs

/-- Positive answer to `\label{BodyQuest3}`: when `BX` is a partition graded base, the induced
topology of compact convergence `homCompactConvTopology BX` on `C(Y, X)` equals
`ContinuousMap.compactOpen` (and `compactOpenSetTopology Y X`). -/
theorem induced_homCompactConvTopology_eq_compactOpen
    [TopologicalSpace Y] [TopologicalSpace X] {BX : GradedBase X E} (hBX : BX.IsPartitionBase) :
    (homCompactConvTopology (Y := Y) BX).induced (DFunLike.coe : C(Y, X) → (Y → X)) =
      ContinuousMap.compactOpen := by
  rw [← induced_compactOpenSetTopology_eq_compactOpen, compactOpenSetTopology_def,
    homCompactConvTopology_def]
  refine le_antisymm
    (induced_homUniformOnTopology_le_setOpenTopology_of_isCompact hBX.isLocallySymmetric
      (fun _ hK ↦ mem_compactFamily_iff.mp hK)
      (fun _ _ _ hK _ ↦ mem_compactFamily_iff.mpr hK)) ?_
  rw [homUniformOnTopology_def, induced_generateFrom_eq]
  refine le_generateFrom ?_
  rintro _ ⟨_, hs, rfl⟩
  obtain ⟨K, hK, ε, O, hO, rfl⟩ := mem_homUniformOnSubbase_iff.mp hs
  rw [mem_compactFamily_iff] at hK
  let tCO := (setOpenTopology (compactFamily Y)).induced (DFunLike.coe : C(Y, X) → (Y → X))
  rw [@isOpen_iff_forall_mem_open C(Y, X) tCO]
  intro f hf
  rw [Set.mem_preimage, mem_homTube_iff] at hf
  have hclopen : ∀ y : K, IsClopen (f ⁻¹' O y.1) := fun y ↦
    (hBX.isLocallySymmetric.isClopen_of_mem_cover (hO y.1 y.2)).preimage f.continuous
  obtain ⟨A, hcover⟩ := hK.elim_finite_subcover (fun y : K ↦ f ⁻¹' O y.1)
    (fun y ↦ (hclopen y).isOpen)
    (fun y hy ↦ Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hf y hy⟩)
  let V : Set C(Y, X) :=
    ⋂ y ∈ A, DFunLike.coe ⁻¹' setOpenTube (K ∩ f ⁻¹' O y.1) (O y.1)
  refine ⟨V, ?_, ?_, ?_⟩
  · intro g hg
    rw [Set.mem_preimage, mem_homTube_iff]
    intro z hz
    obtain ⟨y, hyA, hzy⟩ := Set.mem_iUnion₂.mp (hcover hz)
    have hgz : g z ∈ O y.1 := mem_setOpenTube_iff.mp (Set.mem_iInter₂.mp hg y hyA) ⟨hz, hzy⟩
    have hOeq : O y.1 = O z :=
      hBX ε (O y.1) (O z) (f z) (hO y.1 y.2) (hO z hz) hzy (hf z hz)
    rwa [← hOeq]
  · refine @Set.Finite.isOpen_biInter C(Y, X) K tCO (A : Set K) _ A.finite_toSet fun y _ ↦ ?_
    refine ⟨setOpenTube (K ∩ f ⁻¹' O y.1) (O y.1), ?_, rfl⟩
    rw [setOpenTopology_def]
    exact @TopologicalSpace.isOpen_generateFrom_of_mem (Y → X) _
      (setOpenTube (K ∩ f ⁻¹' O y.1) (O y.1))
      (mem_setOpenSubbase_iff.mpr
        ⟨K ∩ f ⁻¹' O y.1, mem_compactFamily_iff.mpr (hK.inter_right (hclopen y).isClosed),
          O y.1, BX.isOpen_mem ε (O y.1) (hO y.1 y.2), rfl⟩)
  · refine Set.mem_iInter₂.mpr fun y _ ↦ ?_
    rw [Set.mem_preimage, mem_setOpenTube_iff]
    exact fun z hz ↦ hz.2

/-- Specialization of `induced_homCompactConvTopology_eq_compactOpen` to any uniform space
admitting a basis of equivalence-relation entourages. -/
theorem induced_homCompactConvTopology_equivEntourage_eq_compactOpen
    [TopologicalSpace Y] [UniformSpace X]
    (hEquiv : ∀ V ∈ 𝓤 X, ∃ U ∈ 𝓤 X, U ⊆ V ∧ Equivalence (fun x y : X ↦ (x, y) ∈ U)) :
    (homCompactConvTopology (Y := Y) (equivEntourageGradedBase X hEquiv)).induced
        (DFunLike.coe : C(Y, X) → (Y → X)) =
      ContinuousMap.compactOpen :=
  induced_homCompactConvTopology_eq_compactOpen (isPartitionBase_equivEntourageGradedBase X hEquiv)

end BallTopologyAndSetOpenComparison

end BaseSpace

end Papers.arxiv_2603_04627
