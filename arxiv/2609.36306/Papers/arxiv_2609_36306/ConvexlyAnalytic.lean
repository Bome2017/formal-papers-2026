module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Preiss, "A note on Rainwater's
   Theorem", arXiv:2609.36306, https://arxiv.org/abs/2609.36306v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BaireCompactBox
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.Semicontinuity.Defs
public import Papers.arxiv_2609_36306.BaireBarycenter

import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Topology.MetricSpace.Polish

/-!
# Convexly Analytic Sets of Signed Baire Measures and Barycenters

Formalizes the descriptive-set-theoretic and convex-analytic machinery from Section 2
(*"Convexly analytic sets of measures"*) of David Preiss's note *"A note on Rainwater's Theorem"*
(`arXiv:2609.36306`):

- Finite-prefix cylinder sets `baireCylPrefix` ($\mathcal{N}_{\sigma_1,\dots,\sigma_k}$) and
  compact infinite boxes `baireCylBox` ($\mathcal{N}_\sigma$) in Baire space
  $\mathbb{N}^{\mathbb{N}}$, together with open-neighborhood shrinking
  (`exists_baireCylPrefix_subset`).
- Upper semicontinuous compact-valued multi-maps (`IsUsco`), equivalence with Mathlib
  `UpperHemicontinuous` (`isUsco_iff_upperHemicontinuous`), multi-map images (`uscoImage`),
  analytic sets (`IsAnalyticUsco`), Polish-space usco equivalence
  (`isAnalyticUsco_iff_exists_polishSpace`), Mathlib `AnalyticSet` bridge
  (`IsAnalyticUsco.of_analyticSet`), and Holický's convexly analytic sets (`IsConvexlyAnalytic`,
  `IsConvexlyAnalytic.of_polishSpace`).
- Barycenters of probability (and norm-integrable finite) Baire measures on subsets of
  `WeakSignedMeasure X` (`baireMeasureBarycenter`, `baireBarycenter`), weak* compactness of
  `probMeasures K` on compact Hausdorff spaces (`isCompact_probMeasures`), and the Hahn–Banach
  identification and compactness of `closure (convexHull ℝ M)` for compact
  $M \subseteq \mathcal{M}_s(X)$ (`closure_convexHull_eq_baireBarycenter`,
  `isCompact_closure_convexHull_weakSignedMeasure`).
- Observation `a1` (`obs_a1`): for any usco map $\varphi : \mathbb{N}^{\mathbb{N}} \to
  \mathcal{M}_s(X)$, the map $\sigma \mapsto \overline{\mathrm{conv}}\,\varphi(\mathcal{N}_\sigma)$
  is usco, and its union over $\mathbb{N}^{\mathbb{N}}$ is convexly analytic.

Everything in this module is proved under standard Lean axioms.

## Main declarations

- `baireCylPrefix`, `baireCylBox`, `isCompact_baireCylBox`,
  `exists_le_of_isCompact_baireCylBox`, `exists_baireCylPrefix_subset`: Baire space boxes.
- `IsUsco`, `isUsco_iff_upperHemicontinuous`, `uscoImage`, `IsUsco.isCompact_uscoImage`,
  `IsUsco.uscoImage_baireCylBox`, `IsAnalyticUsco`, `isAnalyticUsco_iff_exists_polishSpace`,
  `IsAnalyticUsco.of_analyticSet`: usco multi-maps and analytic sets.
- `IsConvexlyAnalytic`, `IsConvexlyAnalytic.isAnalyticUsco`,
  `IsConvexlyAnalytic.of_polishSpace`, `IsConvexlyAnalytic.of_isCompact_convex`,
  `IsConvexlyAnalytic.image_continuousLinearMap`,
  `IsConvexlyAnalytic.image_withDensityBaire`: convexly analytic sets.
- `baireMeasureBarycenter`, `baireBarycenter`, `closure_convexHull_eq_baireBarycenter`,
  `isCompact_closure_convexHull_weakSignedMeasure`: Baire barycenters and closed convex hulls.
- `obs_a1`, `isConvexlyAnalytic_uscoImage_closure_convexHull`: convex hull enlargement of usco
  maps into $\mathcal{M}_s(X)$.

## Source correspondence

- `Remark_on_Rainwaters_Theorem.tex:207-229`: `baireCylPrefix`, `baireCylBox`, `IsUsco`,
  `isUsco_iff_upperHemicontinuous`, `uscoImage`, `IsUsco.isCompact_uscoImage`,
  `IsUsco.uscoImage_baireCylBox`, `IsAnalyticUsco`, `isAnalyticUsco_iff_exists_polishSpace`.
- `Remark_on_Rainwaters_Theorem.tex:231-241` (Definition `ca0`): `IsConvexlyAnalytic`,
  `IsConvexlyAnalytic.isAnalyticUsco`, `IsConvexlyAnalytic.of_polishSpace`,
  `IsConvexlyAnalytic.of_isCompact_convex`.
- `Remark_on_Rainwaters_Theorem.tex:243-254`: `baireMeasureBarycenter`, `baireBarycenter`,
  `closure_convexHull_eq_baireBarycenter`, `isCompact_closure_convexHull_weakSignedMeasure`.
- `Remark_on_Rainwaters_Theorem.tex:258-271` (Observation `a1`): `obs_a1`,
  `isConvexlyAnalytic_uscoImage_closure_convexHull`.

## Formalization Notes

None in this module.
-/

public section

open Filter MeasureTheory Set TopologicalSpace
open scoped ENNReal BoundedContinuousFunction Pointwise Topology

namespace Papers.arxiv_2609_36306

/-! ### 1. Cylinder boxes in Baire space $\mathbb{N}^{\mathbb{N}}$ -/

section BaireBoxes

/-- The finite-prefix bounded cylinder
$\mathcal{N}_{\sigma_0,\dots,\sigma_{k-1}} = \{\tau \in \mathbb{N}^{\mathbb{N}} \mid
\forall i < k,\, \tau(i) \le \sigma(i)\}$. -/
def baireCylPrefix (σ : ℕ → ℕ) (k : ℕ) : Set (ℕ → ℕ) :=
  {τ : ℕ → ℕ | ∀ i < k, τ i ≤ σ i}

theorem baireCylPrefix_def (σ : ℕ → ℕ) (k : ℕ) :
    baireCylPrefix σ k = {τ : ℕ → ℕ | ∀ i < k, τ i ≤ σ i} := by
  rfl

@[simp, grind =]
theorem mem_baireCylPrefix_iff {σ τ : ℕ → ℕ} {k : ℕ} :
    τ ∈ baireCylPrefix σ k ↔ ∀ i < k, τ i ≤ σ i := by
  rfl

@[simp]
theorem baireCylPrefix_zero (σ : ℕ → ℕ) : baireCylPrefix σ 0 = Set.univ := by
  ext τ; simp

theorem baireCylPrefix_succ (σ : ℕ → ℕ) (k : ℕ) :
    baireCylPrefix σ (k + 1) = baireCylPrefix σ k ∩ {τ : ℕ → ℕ | τ k ≤ σ k} := by
  ext τ
  simp only [mem_baireCylPrefix_iff, mem_inter_iff, mem_ofPred_eq, Nat.lt_succ_iff]
  exact ⟨fun h ↦ ⟨fun i hi ↦ h i hi.le, h k le_rfl⟩,
    fun ⟨h₁, h₂⟩ i hi ↦ hi.lt_or_eq.elim (h₁ i) fun heq ↦ heq ▸ h₂⟩

theorem self_mem_baireCylPrefix (σ : ℕ → ℕ) (k : ℕ) : σ ∈ baireCylPrefix σ k :=
  fun _ _ ↦ le_rfl

theorem baireCylPrefix_antitone (σ : ℕ → ℕ) : Antitone (baireCylPrefix σ) :=
  fun _ _ hkl _ hτ i hi ↦ hτ i (hi.trans_le hkl)

theorem baireCylPrefix_congr {σ₁ σ₂ : ℕ → ℕ} {k : ℕ} (h : ∀ i < k, σ₁ i = σ₂ i) :
    baireCylPrefix σ₁ k = baireCylPrefix σ₂ k := by
  ext τ
  simp only [mem_baireCylPrefix_iff]
  exact forall₂_congr fun i hi ↦ by rw [h i hi]

theorem iUnion_baireCylPrefix_update_succ (σ : ℕ → ℕ) (k : ℕ) :
    (⋃ m : ℕ, baireCylPrefix (Function.update σ k m) (k + 1)) = baireCylPrefix σ k := by
  ext τ
  simp only [mem_iUnion, mem_baireCylPrefix_iff]
  constructor
  · rintro ⟨m, hm⟩ i hi
    have hlt : i < k + 1 := hi.trans (Nat.lt_succ_self k)
    have hle := hm i hlt
    rwa [Function.update_of_ne hi.ne] at hle
  · intro hτ
    refine ⟨τ k, fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hik | rfl
    · rw [Function.update_of_ne hik.ne]
      exact hτ i hik
    · simp

/-- Each finite-prefix cylinder `baireCylPrefix σ k` is open in the product topology on
`ℕ → ℕ`. -/
theorem isOpen_baireCylPrefix (σ : ℕ → ℕ) (k : ℕ) : IsOpen (baireCylPrefix σ k) := by
  have heq : baireCylPrefix σ k =
      ⋂ i ∈ Finset.range k, (fun τ : ℕ → ℕ ↦ τ i) ⁻¹' {n : ℕ | n ≤ σ i} := by
    ext τ; simp
  rw [heq]
  exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)

/-- The compact coordinatewise box $\mathcal{N}_\sigma = \{\tau \in \mathbb{N}^{\mathbb{N}} \mid
\tau \le \sigma\}$. -/
def baireCylBox (σ : ℕ → ℕ) : Set (ℕ → ℕ) :=
  Set.Iic σ

theorem baireCylBox_def (σ : ℕ → ℕ) : baireCylBox σ = Set.Iic σ := by
  rfl

@[simp, grind =]
theorem mem_baireCylBox_iff {σ τ : ℕ → ℕ} : τ ∈ baireCylBox σ ↔ τ ≤ σ := by
  rfl

theorem self_mem_baireCylBox (σ : ℕ → ℕ) : σ ∈ baireCylBox σ := by
  simp

theorem baireCylBox_mono : Monotone baireCylBox :=
  fun _ _ h _ hτ ↦ hτ.trans h

theorem baireCylBox_subset_baireCylPrefix (σ : ℕ → ℕ) (k : ℕ) :
    baireCylBox σ ⊆ baireCylPrefix σ k :=
  fun _ hτ i _ ↦ hτ i

theorem baireCylBox_subset_baireCylPrefix_of_mem {σ τ : ℕ → ℕ} {k : ℕ}
    (hτ : τ ∈ baireCylPrefix σ k) :
    baireCylBox τ ⊆ baireCylPrefix σ k :=
  fun _ hη i hi ↦ (hη i).trans (hτ i hi)

theorem iInter_baireCylPrefix (σ : ℕ → ℕ) :
    (⋂ k : ℕ, baireCylPrefix σ k) = baireCylBox σ := by
  ext τ
  simp only [mem_iInter, mem_baireCylPrefix_iff, mem_baireCylBox_iff, Pi.le_def]
  exact ⟨fun h i ↦ h (i + 1) i (Nat.lt_succ_self i), fun h _ i _ ↦ h i⟩

/-- Every coordinatewise box $\mathcal{N}_\sigma$ is compact in $\mathbb{N}^{\mathbb{N}}$. -/
theorem isCompact_baireCylBox (σ : ℕ → ℕ) : IsCompact (baireCylBox σ) :=
  Descriptive.isCompact_Iic_baire σ

/-- Every compact subset of $\mathbb{N}^{\mathbb{N}}$ is contained in some box
$\mathcal{N}_\sigma$. -/
theorem exists_le_of_isCompact_baireCylBox {K : Set (ℕ → ℕ)} (hK : IsCompact K) :
    ∃ σ : ℕ → ℕ, K ⊆ baireCylBox σ :=
  Descriptive.exists_le_of_isCompact_baire hK

/-- Any open neighborhood $G$ of the compact box $\mathcal{N}_\sigma$ in $\mathbb{N}^{\mathbb{N}}$
contains a finite-prefix cylinder $\mathcal{N}_{\sigma_0,\dots,\sigma_{k-1}}$. -/
theorem exists_baireCylPrefix_subset {σ : ℕ → ℕ} {G : Set (ℕ → ℕ)} (hG : IsOpen G)
    (hsub : baireCylBox σ ⊆ G) :
    ∃ k : ℕ, baireCylPrefix σ k ⊆ G := by
  classical
  have hpoint : ∀ τ : baireCylBox σ, ∃ k : ℕ, {η : ℕ → ℕ | ∀ i < k, η i = τ.1 i} ⊆ G := by
    intro τ
    have hmem : G ∈ 𝓝 τ.1 := hG.mem_nhds (hsub τ.2)
    rw [nhds_pi, Filter.mem_pi'] at hmem
    obtain ⟨I, t, ht, hIt⟩ := hmem
    refine ⟨I.sup Nat.succ, fun η hη ↦ hIt fun i hi ↦ ?_⟩
    have hik : i < I.sup Nat.succ :=
      (Nat.lt_succ_self i).trans_le (Finset.le_sup (f := Nat.succ) hi)
    rw [hη i hik]
    exact mem_of_mem_nhds (ht i)
  choose k_of hk_of using hpoint
  let U : baireCylBox σ → Set (ℕ → ℕ) := fun τ ↦ {η : ℕ → ℕ | ∀ i < k_of τ, η i = τ.1 i}
  have hU_open : ∀ τ : baireCylBox σ, IsOpen (U τ) := fun τ ↦ by
    have heq : U τ = ⋂ i ∈ Finset.range (k_of τ), (fun η : ℕ → ℕ ↦ η i) ⁻¹' {τ.1 i} := by
      ext η; simp [U]
    rw [heq]
    exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)
  have hcov : baireCylBox σ ⊆ ⋃ τ : baireCylBox σ, U τ :=
    fun τ hτ ↦ mem_iUnion.mpr ⟨⟨τ, hτ⟩, fun _ _ ↦ rfl⟩
  obtain ⟨F, hF_cov⟩ := (isCompact_baireCylBox σ).elim_finite_subcover U hU_open hcov
  refine ⟨F.sup k_of, fun η hη ↦ ?_⟩
  let η' : ℕ → ℕ := fun i ↦ if i < F.sup k_of then η i else σ i
  have hη'_box : η' ∈ baireCylBox σ := fun i ↦ by
    dsimp only [η']
    split_ifs with hi
    · exact hη i hi
    · exact le_rfl
  obtain ⟨τ, hτF, hη'U⟩ := mem_iUnion₂.mp (hF_cov hη'_box)
  refine hk_of τ fun i hi ↦ ?_
  have hi_sup : i < F.sup k_of := hi.trans_le (Finset.le_sup hτF)
  have h1 : η' i = τ.1 i := hη'U i hi
  simpa only [η', hi_sup, ↓reduceIte] using h1

end BaireBoxes

/-! ### 2. Usco multi-valued maps and analytic sets -/

section UscoAndAnalytic

/-- A multi-valued map $\varphi : S \to \mathcal{P}(T)$ is *usco* (upper semicontinuous and
compact-valued) if every $\varphi(s)$ is compact and $\{s \in S \mid \varphi(s) \subseteq G\}$ is
open for every open $G \subseteq T$. -/
def IsUsco {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (φ : S → Set T) : Prop :=
  (∀ s, IsCompact (φ s)) ∧ ∀ G : Set T, IsOpen G → IsOpen {s : S | φ s ⊆ G}

theorem isUsco_def {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] (φ : S → Set T) :
    IsUsco φ ↔ (∀ s, IsCompact (φ s)) ∧ ∀ G : Set T, IsOpen G → IsOpen {s : S | φ s ⊆ G} := by
  rfl

@[simp, grind =]
theorem isUsco_iff {S T : Type*} [TopologicalSpace S] [TopologicalSpace T] {φ : S → Set T} :
    IsUsco φ ↔ (∀ s, IsCompact (φ s)) ∧ ∀ G : Set T, IsOpen G → IsOpen {s : S | φ s ⊆ G} := by
  rfl

/-- Equivalence between `IsUsco` and compact-valued Mathlib `UpperHemicontinuous`. -/
theorem isUsco_iff_upperHemicontinuous {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {φ : S → Set T} :
    IsUsco φ ↔ (∀ s, IsCompact (φ s)) ∧ UpperHemicontinuous φ := by
  refine and_congr_right fun _ ↦ ⟨fun hG s t ht ↦ ?_, fun huhc G hG ↦ ?_⟩
  · obtain ⟨G, hG_open, hsG, hGt⟩ := mem_nhdsSet_iff_exists.mp ht
    filter_upwards [(hG G hG_open).mem_nhds hsG] with s' hs'
    exact mem_nhdsSet_iff_exists.mpr ⟨G, hG_open, hs', hGt⟩
  · rw [isOpen_iff_mem_nhds]
    intro s hs
    filter_upwards [huhc s G (hG.mem_nhdsSet.mpr hs)] with s' hs'
    exact subset_of_mem_nhdsSet hs'

/-- Multi-map image $\varphi(U) = \bigcup_{u \in U} \varphi(u)$. -/
def uscoImage {S T : Type*} (φ : S → Set T) (U : Set S) : Set T :=
  ⋃ u ∈ U, φ u

theorem uscoImage_def {S T : Type*} (φ : S → Set T) (U : Set S) :
    uscoImage φ U = ⋃ u ∈ U, φ u := by
  rfl

@[simp, grind =]
theorem mem_uscoImage_iff {S T : Type*} {φ : S → Set T} {U : Set S} {t : T} :
    t ∈ uscoImage φ U ↔ ∃ u ∈ U, t ∈ φ u := by
  simp [uscoImage_def]

@[simp]
theorem uscoImage_empty {S T : Type*} (φ : S → Set T) : uscoImage φ ∅ = ∅ := by
  simp [uscoImage_def]

@[simp]
theorem uscoImage_singleton {S T : Type*} (φ : S → Set T) (s : S) :
    uscoImage φ {s} = φ s := by
  simp [uscoImage_def]

theorem subset_uscoImage_of_mem {S T : Type*} {φ : S → Set T} {U : Set S} {u : S} (hu : u ∈ U) :
    φ u ⊆ uscoImage φ U :=
  subset_biUnion_of_mem hu

theorem uscoImage_mono {S T : Type*} (φ : S → Set T) {U₁ U₂ : Set S} (h : U₁ ⊆ U₂) :
    uscoImage φ U₁ ⊆ uscoImage φ U₂ :=
  biUnion_mono h fun _ _ ↦ Subset.rfl

theorem uscoImage_iUnion {S T ι : Type*} (φ : S → Set T) (U : ι → Set S) :
    uscoImage φ (⋃ i, U i) = ⋃ i, uscoImage φ (U i) :=
  biUnion_iUnion U φ

/-- The image of a compact set under an usco multi-map is compact. -/
theorem IsUsco.isCompact_uscoImage {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {φ : S → Set T} (hφ : IsUsco φ) {K : Set S} (hK : IsCompact K) :
    IsCompact (uscoImage φ K) := by
  rw [isCompact_iff_finite_subcover]
  intro ι U hU_open hcov
  have hsub : ∀ s ∈ K, ∃ F : Finset ι, φ s ⊆ ⋃ i ∈ F, U i := fun s hs ↦
    (hφ.1 s).elim_finite_subcover U hU_open ((subset_uscoImage_of_mem hs).trans hcov)
  choose F_of hF_of using hsub
  let V : Finset ι → Set S := fun F ↦ {s : S | φ s ⊆ ⋃ i ∈ F, U i}
  have hV_open : ∀ F : Finset ι, IsOpen (V F) := fun F ↦
    hφ.2 _ (isOpen_biUnion fun i _ ↦ hU_open i)
  have hK_cov : K ⊆ ⋃ F : Finset ι, V F := fun s hs ↦ mem_iUnion.mpr ⟨F_of s hs, hF_of s hs⟩
  obtain ⟨𝒜, h𝒜⟩ := hK.elim_finite_subcover V hV_open hK_cov
  classical
  refine ⟨𝒜.biUnion id, ?_⟩
  rw [uscoImage_def, iUnion₂_subset_iff]
  intro s hs
  obtain ⟨F, hF𝒜, hsF⟩ := mem_iUnion₂.mp (h𝒜 hs)
  exact hsF.trans (biUnion_mono (Finset.subset_biUnion_of_mem id hF𝒜) fun _ _ ↦ Subset.rfl)

/-- Enlarging an usco map $\varphi : \mathbb{N}^{\mathbb{N}} \to \mathcal{P}(T)$ to
$\sigma \mapsto \varphi(\mathcal{N}_\sigma)$ preserves the usco property. -/
theorem IsUsco.uscoImage_baireCylBox {T : Type*} [TopologicalSpace T]
    {φ : (ℕ → ℕ) → Set T} (hφ : IsUsco φ) :
    IsUsco (fun σ ↦ uscoImage φ (baireCylBox σ)) := by
  refine ⟨fun σ ↦ hφ.isCompact_uscoImage (isCompact_baireCylBox σ), fun G hG ↦ ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  have hbox_sub : baireCylBox σ ⊆ {τ : ℕ → ℕ | φ τ ⊆ G} :=
    fun τ hτ ↦ (subset_uscoImage_of_mem hτ).trans hσ
  obtain ⟨k, hk⟩ := exists_baireCylPrefix_subset (hφ.2 G hG) hbox_sub
  refine ⟨baireCylPrefix σ k, fun τ hτ ↦ ?_, isOpen_baireCylPrefix σ k,
    self_mem_baireCylPrefix σ k⟩
  change uscoImage φ (baireCylBox τ) ⊆ G
  rw [uscoImage_def, iUnion₂_subset_iff]
  intro η hη
  exact hk (baireCylBox_subset_baireCylPrefix_of_mem hτ hη)

@[simp]
theorem uscoImage_baireCylBox_univ {T : Type*} (φ : (ℕ → ℕ) → Set T) :
    uscoImage (fun σ ↦ uscoImage φ (baireCylBox σ)) Set.univ = uscoImage φ Set.univ := by
  ext t
  simp only [mem_uscoImage_iff, mem_univ, true_and, mem_baireCylBox_iff]
  exact ⟨fun ⟨_, τ, _, hτ⟩ ↦ ⟨τ, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨τ, τ, le_rfl, hτ⟩⟩

/-- A subset $U \subseteq T$ is analytic if it is the full image of Baire space
$\mathbb{N}^{\mathbb{N}}$ under an usco multi-valued map. -/
def IsAnalyticUsco {T : Type*} [TopologicalSpace T] (U : Set T) : Prop :=
  ∃ φ : (ℕ → ℕ) → Set T, IsUsco φ ∧ uscoImage φ Set.univ = U

theorem isAnalyticUsco_def {T : Type*} [TopologicalSpace T] (U : Set T) :
    IsAnalyticUsco U ↔ ∃ φ : (ℕ → ℕ) → Set T, IsUsco φ ∧ uscoImage φ Set.univ = U := by
  rfl

@[simp, grind =]
theorem isAnalyticUsco_iff {T : Type*} [TopologicalSpace T] {U : Set T} :
    IsAnalyticUsco U ↔ ∃ φ : (ℕ → ℕ) → Set T, IsUsco φ ∧ uscoImage φ Set.univ = U := by
  rfl

/-- Any usco image of an arbitrary Polish space is an usco image of $\mathbb{N}^{\mathbb{N}}$. -/
theorem IsAnalyticUsco.of_polishSpace {P T : Type*} [TopologicalSpace P] [PolishSpace P]
    [TopologicalSpace T] {φ : P → Set T} (hφ : IsUsco φ) :
    IsAnalyticUsco (uscoImage φ Set.univ) := by
  by_cases hne : Nonempty P
  · obtain ⟨f, hf_cont, hf_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
    refine ⟨φ ∘ f, ⟨fun σ ↦ hφ.1 (f σ), fun G hG ↦ ?_⟩, ?_⟩
    · change IsOpen (f ⁻¹' {p : P | φ p ⊆ G})
      exact (hφ.2 G hG).preimage hf_cont
    · ext y
      simp only [mem_uscoImage_iff, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨σ, hy⟩ ↦ ⟨f σ, hy⟩, fun ⟨p, hy⟩ ↦
        let ⟨σ, hσ⟩ := hf_surj p; ⟨σ, hσ.symm ▸ hy⟩⟩
  · have hempty : uscoImage φ Set.univ = ∅ := by
      ext y; simp only [mem_uscoImage_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩; exact hne ⟨p⟩
    rw [hempty]
    refine ⟨fun _ ↦ ∅, ⟨fun _ ↦ isCompact_empty, fun G _ ↦ ?_⟩, by ext y; simp⟩
    have heq : {σ : ℕ → ℕ | (∅ : Set T) ⊆ G} = Set.univ := by ext _; simp
    rw [heq]; exact isOpen_univ

/-- A subset $U \subseteq T$ satisfies `IsAnalyticUsco U` if and only if it is the usco image of
some Polish space. -/
theorem isAnalyticUsco_iff_exists_polishSpace {T : Type*} [TopologicalSpace T] {U : Set T} :
    IsAnalyticUsco U ↔
      ∃ (P : Type) (_ : TopologicalSpace P), PolishSpace P ∧
        ∃ φ : P → Set T, IsUsco φ ∧ uscoImage φ Set.univ = U := by
  constructor
  · rintro ⟨φ, hφ, hU⟩
    exact ⟨ℕ → ℕ, inferInstance, inferInstance, φ, hφ, hU⟩
  · rintro ⟨P, _, _, φ, hφ, rfl⟩
    exact IsAnalyticUsco.of_polishSpace hφ

/-- Every Mathlib analytic set (`MeasureTheory.AnalyticSet`) satisfies `IsAnalyticUsco`. -/
theorem IsAnalyticUsco.of_analyticSet {T : Type*} [TopologicalSpace T] {U : Set T}
    (hU : MeasureTheory.AnalyticSet U) :
    IsAnalyticUsco U := by
  obtain ⟨P, _, _, f, hf_cont, rfl⟩ :=
    MeasureTheory.analyticSet_iff_exists_polishSpace_range.mp hU
  let φ : P → Set T := fun p ↦ {f p}
  have hφ : IsUsco φ := ⟨fun _ ↦ isCompact_singleton, fun G hG ↦ by
    have heq : {p : P | {f p} ⊆ G} = f ⁻¹' G := by ext p; simp
    rw [heq]; exact hG.preimage hf_cont⟩
  have himg : uscoImage φ Set.univ = Set.range f := by
    ext y; simp [φ, eq_comm]
  rw [← himg]
  exact IsAnalyticUsco.of_polishSpace hφ

end UscoAndAnalytic

/-! ### 3. Convexly analytic sets -/

section ConvexlyAnalyticDefs

/-- A subset $U$ of a real topological vector space $T$ is *convexly analytic* if there is an
usco map $\varphi : \mathbb{N}^{\mathbb{N}} \to \mathcal{P}(T)$ with
$\varphi(\mathbb{N}^{\mathbb{N}}) = U$ such that
$\overline{\mathrm{conv}}\,\varphi(K) \subseteq U$ for every compact
$K \subseteq \mathbb{N}^{\mathbb{N}}$. -/
def IsConvexlyAnalytic {T : Type*} [TopologicalSpace T] [AddCommMonoid T] [Module ℝ T]
    (U : Set T) : Prop :=
  ∃ φ : (ℕ → ℕ) → Set T, IsUsco φ ∧ uscoImage φ Set.univ = U ∧
    ∀ K : Set (ℕ → ℕ), IsCompact K → closure (convexHull ℝ (uscoImage φ K)) ⊆ U

theorem isConvexlyAnalytic_def {T : Type*} [TopologicalSpace T] [AddCommMonoid T] [Module ℝ T]
    (U : Set T) :
    IsConvexlyAnalytic U ↔
      ∃ φ : (ℕ → ℕ) → Set T, IsUsco φ ∧ uscoImage φ Set.univ = U ∧
        ∀ K : Set (ℕ → ℕ), IsCompact K → closure (convexHull ℝ (uscoImage φ K)) ⊆ U := by
  rfl

@[simp, grind =]
theorem isConvexlyAnalytic_iff {T : Type*} [TopologicalSpace T] [AddCommMonoid T] [Module ℝ T]
    {U : Set T} :
    IsConvexlyAnalytic U ↔
      ∃ φ : (ℕ → ℕ) → Set T, IsUsco φ ∧ uscoImage φ Set.univ = U ∧
        ∀ K : Set (ℕ → ℕ), IsCompact K → closure (convexHull ℝ (uscoImage φ K)) ⊆ U := by
  rfl

/-- Every convexly analytic set is analytic. -/
theorem IsConvexlyAnalytic.isAnalyticUsco {T : Type*} [TopologicalSpace T] [AddCommMonoid T]
    [Module ℝ T] {U : Set T} (hU : IsConvexlyAnalytic U) :
    IsAnalyticUsco U :=
  let ⟨φ, hφ, huniv, _⟩ := hU
  ⟨φ, hφ, huniv⟩

/-- A subset $U \subseteq T$ is convexly analytic whenever it is the image of a Polish space
$P$ under an usco map $\varphi : P \to \mathcal{P}(T)$ such that
$\overline{\mathrm{conv}}\,\varphi(K) \subseteq U$ for every compact $K \subseteq P$. -/
theorem IsConvexlyAnalytic.of_polishSpace {P T : Type*} [TopologicalSpace P] [PolishSpace P]
    [TopologicalSpace T] [AddCommMonoid T] [Module ℝ T] {φ : P → Set T} (hφ : IsUsco φ)
    (hconv : ∀ K : Set P, IsCompact K →
      closure (convexHull ℝ (uscoImage φ K)) ⊆ uscoImage φ Set.univ) :
    IsConvexlyAnalytic (uscoImage φ Set.univ) := by
  by_cases hne : Nonempty P
  · obtain ⟨f, hf_cont, hf_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective P
    have huniv : uscoImage (φ ∘ f) Set.univ = uscoImage φ Set.univ := by
      ext y
      simp only [mem_uscoImage_iff, mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨σ, hy⟩ ↦ ⟨f σ, hy⟩, fun ⟨p, hy⟩ ↦
        let ⟨σ, hσ⟩ := hf_surj p; ⟨σ, hσ.symm ▸ hy⟩⟩
    refine ⟨φ ∘ f, ⟨fun σ ↦ hφ.1 (f σ), fun G hG ↦ ?_⟩, huniv, fun K hK ↦ ?_⟩
    · change IsOpen (f ⁻¹' {p : P | φ p ⊆ G})
      exact (hφ.2 G hG).preimage hf_cont
    · have himg : uscoImage (φ ∘ f) K = uscoImage φ (f '' K) := by
        ext y
        simp only [mem_uscoImage_iff, Function.comp_apply, mem_image]
        exact ⟨fun ⟨σ, hσ, hy⟩ ↦ ⟨f σ, ⟨σ, hσ, rfl⟩, hy⟩,
          fun ⟨p, ⟨σ, hσ, hpf⟩, hy⟩ ↦ ⟨σ, hσ, hpf ▸ hy⟩⟩
      rw [himg]
      exact hconv (f '' K) (hK.image hf_cont)
  · have hempty : uscoImage φ Set.univ = ∅ := by
      ext y; simp only [mem_uscoImage_iff, mem_univ, true_and, mem_empty_iff_false, iff_false]
      rintro ⟨p, _⟩; exact hne ⟨p⟩
    rw [hempty]
    refine ⟨fun _ ↦ ∅, ⟨fun _ ↦ isCompact_empty, fun G _ ↦ ?_⟩, by ext y; simp, fun K _ ↦ ?_⟩
    · have heq : {σ : ℕ → ℕ | (∅ : Set T) ⊆ G} = Set.univ := by ext _; simp
      rw [heq]; exact isOpen_univ
    · have hk_emp : uscoImage (fun _ : ℕ → ℕ ↦ (∅ : Set T)) K = ∅ := by ext y; simp
      simp [hk_emp]

/-- Every compact convex subset of a Hausdorff real topological vector space is convexly
analytic. -/
theorem IsConvexlyAnalytic.of_isCompact_convex {T : Type*} [TopologicalSpace T] [T2Space T]
    [AddCommMonoid T] [Module ℝ T] {M : Set T} (hM_comp : IsCompact M) (hM_conv : Convex ℝ M) :
    IsConvexlyAnalytic M := by
  refine ⟨fun _ ↦ M, ⟨fun _ ↦ hM_comp, fun G _ ↦ ?_⟩, ?_, fun K _ ↦ ?_⟩
  · by_cases h : M ⊆ G
    · have heq : {s : ℕ → ℕ | M ⊆ G} = Set.univ := by ext _; simp [h]
      rw [heq]; exact isOpen_univ
    · have heq : {s : ℕ → ℕ | M ⊆ G} = ∅ := by ext _; simp [h]
      rw [heq]; exact isOpen_empty
  · ext x
    simp only [mem_uscoImage_iff, mem_univ, true_and]
    exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨0, hx⟩⟩
  · have hsub : uscoImage (fun _ : ℕ → ℕ ↦ M) K ⊆ M := by
      rw [uscoImage_def, iUnion₂_subset_iff]
      exact fun _ _ ↦ Subset.rfl
    exact closure_minimal (convexHull_min hsub hM_conv) hM_comp.isClosed

/-- Continuous linear images preserve convex analyticity whenever compact subsets of the domain
have compact closed convex hulls and the codomain is Hausdorff. -/
theorem IsConvexlyAnalytic.image_continuousLinearMap_of_isCompact_closure_convexHull
    {T₁ T₂ : Type*} [TopologicalSpace T₁] [AddCommMonoid T₁] [Module ℝ T₁]
    [TopologicalSpace T₂] [T2Space T₂] [AddCommMonoid T₂] [Module ℝ T₂]
    (hc : ∀ C : Set T₁, IsCompact C → IsCompact (closure (convexHull ℝ C)))
    (L : T₁ →L[ℝ] T₂) {U : Set T₁} (hU : IsConvexlyAnalytic U) :
    IsConvexlyAnalytic (L '' U) := by
  obtain ⟨φ, hφ, rfl, hconv⟩ := hU
  refine ⟨fun σ ↦ L '' φ σ, ⟨fun σ ↦ (hφ.1 σ).image L.continuous, fun G hG ↦ ?_⟩, ?_,
    fun K hK ↦ ?_⟩
  · have heq : {σ : ℕ → ℕ | L '' φ σ ⊆ G} = {σ : ℕ → ℕ | φ σ ⊆ L ⁻¹' G} := by
      ext σ; exact image_subset_iff
    rw [heq]
    exact hφ.2 _ (hG.preimage L.continuous)
  · ext y
    simp only [mem_uscoImage_iff, mem_univ, true_and, mem_image]
    exact ⟨fun ⟨σ, x, hx, hxy⟩ ↦ ⟨x, ⟨σ, hx⟩, hxy⟩,
      fun ⟨x, ⟨σ, hx⟩, hxy⟩ ↦ ⟨σ, x, hx, hxy⟩⟩
  · have himg : uscoImage (fun σ ↦ L '' φ σ) K = L '' uscoImage φ K := by
      ext y
      simp only [mem_uscoImage_iff, mem_image]
      exact ⟨fun ⟨σ, hσ, x, hx, hxy⟩ ↦ ⟨x, ⟨σ, hσ, hx⟩, hxy⟩,
        fun ⟨x, ⟨σ, hσ, hx⟩, hxy⟩ ↦ ⟨σ, hσ, x, hx, hxy⟩⟩
    have hconv_img : convexHull ℝ (L '' uscoImage φ K) = L '' convexHull ℝ (uscoImage φ K) :=
      (L.toLinearMap.image_convexHull (uscoImage φ K)).symm
    rw [himg, hconv_img]
    have hK_cl : IsCompact (closure (convexHull ℝ (uscoImage φ K))) :=
      hc _ (hφ.isCompact_uscoImage hK)
    have hL_closed : IsClosed (L '' closure (convexHull ℝ (uscoImage φ K))) :=
      (hK_cl.image L.continuous).isClosed
    exact (closure_minimal (image_mono subset_closure) hL_closed).trans
      (image_mono (hconv K hK))

end ConvexlyAnalyticDefs

section WeakMeasureImages

variable {X : Type*} [TopologicalSpace X]

/-- Continuous linear images of convexly analytic subsets of `WeakSignedMeasure X` into any
Hausdorff real topological vector space are convexly analytic. -/
theorem IsConvexlyAnalytic.image_continuousLinearMap {T : Type*} [TopologicalSpace T] [T2Space T]
    [AddCommMonoid T] [Module ℝ T] (L : WeakSignedMeasure X →L[ℝ] T)
    {U : Set (WeakSignedMeasure X)} (hU : IsConvexlyAnalytic U) :
    IsConvexlyAnalytic (L '' U) :=
  hU.image_continuousLinearMap_of_isCompact_closure_convexHull
    (fun _ ↦ isCompact_closure_convexHull_weakSignedMeasure) L

/-- Multiplication by a bounded continuous function $h \in C_b(X, \mathbb{R})$ preserves convex
analyticity in `WeakSignedMeasure X`. -/
theorem IsConvexlyAnalytic.image_withDensityBaire (h : X →ᵇ ℝ)
    {N : Set (WeakSignedMeasure X)} (hN : IsConvexlyAnalytic N) :
    IsConvexlyAnalytic (withDensityBaire h '' N) :=
  hN.image_continuousLinearMap ⟨withDensityBaire h, continuous_withDensityBaire h⟩


end WeakMeasureImages

/-! ### 5. Convex-hull enlargement of usco maps into $\mathcal{M}_s(X)$ -/

section ObsA1

variable {X : Type*} [TopologicalSpace X]

private lemma exists_open_convex_zero_mem_closure_add_subset
    {K G : Set (WeakSignedMeasure X)} (hK : IsCompact K) (hG : IsOpen G) (hKG : K ⊆ G) :
    ∃ V : Set (WeakSignedMeasure X), IsOpen V ∧ Convex ℝ V ∧ (0 : WeakSignedMeasure X) ∈ V ∧
      closure (V + K) ⊆ G := by
  have : LocallyConvexSpace ℝ (WeakSignedMeasure X) :=
    (LinearMap.weakBilin_withSeminorms (bairePairing X)).toLocallyConvexSpace
  have hpoint : ∀ x : K, ∃ W : Set (WeakSignedMeasure X),
      IsOpen W ∧ Convex ℝ W ∧ (0 : WeakSignedMeasure X) ∈ W ∧
        ∀ w₁ ∈ W, ∀ w₂ ∈ W, w₁ + w₂ + x.1 ∈ G := by
    intro x
    have hGx : {y : WeakSignedMeasure X | y + x.1 ∈ G} ∈ 𝓝 (0 : WeakSignedMeasure X) :=
      (hG.preimage (continuous_id.add continuous_const)).mem_nhds (by simpa using hKG x.2)
    obtain ⟨S, hS_nhds, hS_conv, hS_sub⟩ :=
      (locallyConvexSpace_iff_exists_convex_subset_zero ℝ (WeakSignedMeasure X)).mp ‹_› _ hGx
    let U : Set (WeakSignedMeasure X) := interior S
    have hU_open : IsOpen U := isOpen_interior
    have hU_conv : Convex ℝ U := hS_conv.interior
    have hU_zero : (0 : WeakSignedMeasure X) ∈ U := mem_interior_iff_mem_nhds.mpr hS_nhds
    let W : Set (WeakSignedMeasure X) := (fun y : WeakSignedMeasure X ↦ (2 : ℝ) • y) ⁻¹' U
    refine ⟨W, hU_open.preimage (continuous_const_smul 2),
      hU_conv.linear_preimage (LinearMap.lsmul ℝ (WeakSignedMeasure X) 2),
      by simpa [W] using hU_zero, fun w₁ hw₁ w₂ hw₂ ↦ ?_⟩
    have hsum : w₁ + w₂ ∈ U := by
      have heq : w₁ + w₂ = (1 / 2 : ℝ) • ((2 : ℝ) • w₁) + (1 / 2 : ℝ) • ((2 : ℝ) • w₂) := by
        rw [smul_smul, smul_smul]; norm_num
      rw [heq]
      exact hU_conv hw₁ hw₂ (by positivity) (by positivity) (by norm_num)
    exact hS_sub (interior_subset hsum)
  choose W_of hW_open hW_conv hW_zero hW_add using hpoint
  let O : K → Set (WeakSignedMeasure X) := fun x ↦ {z : WeakSignedMeasure X | z - x.1 ∈ W_of x}
  have hO_open : ∀ x : K, IsOpen (O x) := fun x ↦
    (hW_open x).preimage (continuous_id.sub continuous_const)
  have hcov : K ⊆ ⋃ x : K, O x := fun x hx ↦
    mem_iUnion.mpr ⟨⟨x, hx⟩, by simpa [O] using hW_zero ⟨x, hx⟩⟩
  obtain ⟨F, hF_cov⟩ := hK.elim_finite_subcover O hO_open hcov
  let U_tot : Set (WeakSignedMeasure X) := ⋂ x ∈ F, W_of x
  have hU_open : IsOpen U_tot := isOpen_biInter_finset fun x _ ↦ hW_open x
  have hU_conv : Convex ℝ U_tot := convex_iInter₂ fun x _ ↦ hW_conv x
  have hU_zero : (0 : WeakSignedMeasure X) ∈ U_tot := mem_iInter₂.mpr fun x _ ↦ hW_zero x
  have hUK : U_tot + K ⊆ G := by
    rintro _ ⟨u, hu, k, hk, rfl⟩
    obtain ⟨x, hxF, hkO⟩ := mem_iUnion₂.mp (hF_cov hk)
    have hu_x : u ∈ W_of x := mem_iInter₂.mp hu x hxF
    have heq : u + k = u + (k - x.1) + x.1 := by abel
    change u + k ∈ G
    rw [heq]
    exact hW_add x u hu_x (k - x.1) hkO
  let V : Set (WeakSignedMeasure X) := (fun y : WeakSignedMeasure X ↦ (2 : ℝ) • y) ⁻¹' U_tot
  have hV_open : IsOpen V := hU_open.preimage (continuous_const_smul 2)
  have hV_conv : Convex ℝ V :=
    hU_conv.linear_preimage (LinearMap.lsmul ℝ (WeakSignedMeasure X) 2)
  have hV_zero : (0 : WeakSignedMeasure X) ∈ V := by simpa [V] using hU_zero
  refine ⟨V, hV_open, hV_conv, hV_zero, fun y hy ↦ ?_⟩
  have hsub_y : {z : WeakSignedMeasure X | y - z ∈ V} ∈ 𝓝 y :=
    (hV_open.preimage (continuous_const.sub continuous_id)).mem_nhds (by simpa using hV_zero)
  obtain ⟨z, ⟨hzV, hzVK⟩⟩ := mem_closure_iff_nhds.mp hy _ hsub_y
  rcases hzVK with ⟨v, hvV, k, hkK, rfl⟩
  have hv_sum : (y - (v + k)) + v ∈ U_tot := by
    have heq : (y - (v + k)) + v =
        (1 / 2 : ℝ) • ((2 : ℝ) • (y - (v + k))) + (1 / 2 : ℝ) • ((2 : ℝ) • v) := by
      rw [smul_smul, smul_smul]; norm_num
    rw [heq]
    exact hU_conv hzV hvV (by positivity) (by positivity) (by norm_num)
  have hy_eq : y = ((y - (v + k)) + v) + k := by abel
  rw [hy_eq]
  exact hUK ⟨_, hv_sum, k, hkK, rfl⟩

/-- If $\varphi : \mathbb{N}^{\mathbb{N}} \to \mathcal{P}(\mathcal{M}_s(X))$ is usco, then the map
assigning to each $\sigma \in \mathbb{N}^{\mathbb{N}}$ the weak*-closed convex hull
$\overline{\mathrm{conv}}\,\varphi(\mathcal{N}_\sigma)$ is also usco. -/
theorem obs_a1 {φ : (ℕ → ℕ) → Set (WeakSignedMeasure X)} (hφ : IsUsco φ) :
    IsUsco (fun σ ↦ closure (convexHull ℝ (uscoImage φ (baireCylBox σ)))) := by
  let ψ : (ℕ → ℕ) → Set (WeakSignedMeasure X) :=
    fun σ ↦ closure (convexHull ℝ (uscoImage φ (baireCylBox σ)))
  have hψ_comp : ∀ σ, IsCompact (ψ σ) := fun σ ↦
    isCompact_closure_convexHull_weakSignedMeasure
      (hφ.isCompact_uscoImage (isCompact_baireCylBox σ))
  refine ⟨hψ_comp, fun G hG ↦ ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro σ hσ
  obtain ⟨V, hV_open, hV_conv, hV_zero, hV_cl⟩ :=
    exists_open_convex_zero_mem_closure_add_subset (hψ_comp σ) hG hσ
  have hVψ_open : IsOpen (V + ψ σ) := hV_open.add_right
  have hbox_sub : baireCylBox σ ⊆ {τ : ℕ → ℕ | φ τ ⊆ V + ψ σ} := fun τ hτ y hy ↦ by
    have hy_ψ : y ∈ ψ σ := subset_closure (subset_convexHull ℝ _ (subset_uscoImage_of_mem hτ hy))
    exact ⟨0, hV_zero, y, hy_ψ, zero_add y⟩
  obtain ⟨k, hk⟩ := exists_baireCylPrefix_subset (hφ.2 _ hVψ_open) hbox_sub
  refine ⟨baireCylPrefix σ k, fun τ hτ ↦ ?_, isOpen_baireCylPrefix σ k,
    self_mem_baireCylPrefix σ k⟩
  have himg_sub : uscoImage φ (baireCylBox τ) ⊆ closure (V + ψ σ) := by
    rw [uscoImage_def, iUnion₂_subset_iff]
    intro η hη
    exact (hk (baireCylBox_subset_baireCylPrefix_of_mem hτ hη)).trans subset_closure
  have hcl_conv : Convex ℝ (closure (V + ψ σ)) :=
    (hV_conv.add (convex_convexHull ℝ _).closure).closure
  exact (closure_minimal (convexHull_min himg_sub hcl_conv) isClosed_closure).trans hV_cl

/-- Enlarging any usco map $\varphi : \mathbb{N}^{\mathbb{N}} \to \mathcal{P}(\mathcal{M}_s(X))$
via $\sigma \mapsto \overline{\mathrm{conv}}\,\varphi(\mathcal{N}_\sigma)$ produces a convexly
analytic set containing $\varphi(\mathbb{N}^{\mathbb{N}})$. -/
theorem isConvexlyAnalytic_uscoImage_closure_convexHull
    {φ : (ℕ → ℕ) → Set (WeakSignedMeasure X)} (hφ : IsUsco φ) :
    IsConvexlyAnalytic
      (uscoImage (fun σ ↦ closure (convexHull ℝ (uscoImage φ (baireCylBox σ)))) Set.univ) := by
  let ψ : (ℕ → ℕ) → Set (WeakSignedMeasure X) :=
    fun σ ↦ closure (convexHull ℝ (uscoImage φ (baireCylBox σ)))
  refine ⟨ψ, obs_a1 hφ, rfl, fun K hK ↦ ?_⟩
  obtain ⟨σ₀, hσ₀⟩ := exists_le_of_isCompact_baireCylBox hK
  have hsub : uscoImage ψ K ⊆ ψ σ₀ := by
    rw [uscoImage_def, iUnion₂_subset_iff]
    intro τ hτ
    exact closure_mono (convexHull_mono (uscoImage_mono φ (baireCylBox_mono (hσ₀ hτ))))
  exact (closure_minimal (convexHull_min hsub (convex_convexHull ℝ _).closure)
    isClosed_closure).trans (subset_uscoImage_of_mem (mem_univ σ₀))

end ObsA1

end Papers.arxiv_2609_36306
