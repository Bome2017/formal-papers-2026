module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Earnest Akofor, "Completeness of topological spaces: An induction-free review",
arXiv:2603.04627v1 (2026-03-04), https://arxiv.org/abs/2603.04627. Original paper copyright (c)
2026 Earnest Akofor, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2603_04627.FunctionTopologies

/-!
# Function Graded Bases and Pointwise Evaluation Approach

Formalization of the function-space graded bases (`\label{BallTopRmk}` (2)) and pointwise
evaluation lemmas (`\label{FxnNetApp1}`, lines 698–700 and 799–819) of
Earnest Akofor, *Completeness of topological spaces: An induction-free review*
(`arXiv:2603.04627v1`, `Completeness.tex`), verified under standard
Lean axioms.

## Main declarations

- **Function graded bases**:
  `BaseSpace.homUniformGradedBase`, `BaseSpace.mem_homUniformGradedBase_cover_iff`,
  `BaseSpace.listTubeInter`, `BaseSpace.homUniformOnGradedBase`,
  `BaseSpace.mem_homUniformOnGradedBase_cover_iff`,
  `BaseSpace.isPartitionBase_homUniformGradedBase`,
  `BaseSpace.isPartitionBase_homUniformOnGradedBase`.
- **Evaluation maps and pointwise behavior**:
  `BaseSpace.evalUniform`, `BaseSpace.evalUniformOn`, `BaseSpace.isUniformMap_evalUniform`,
  `BaseSpace.approaches_evalUniform`, `BaseSpace.isUniformMap_evalUniformOn`,
  `BaseSpace.approaches_evalUniformOn`, `BaseSpace.isCauchy_evalUniform`,
  `BaseSpace.tendsto_evalUniform`, `BaseSpace.isCauchy_evalUniformOn`,
  `BaseSpace.tendsto_evalUniformOn`.

## Source correspondence

- `Completeness.tex` (`arXiv:2603.04627v1`):
  - `\label{BallTopRmk}` item (2) (lines 698–700): `homUniformGradedBase`,
    `homUniformOnGradedBase`, `isPartitionBase_homUniformGradedBase`,
    `isPartitionBase_homUniformOnGradedBase`.
  - `\label{FxnNetApp1}` (lines 799–809): `isUniformMap_evalUniform`, `approaches_evalUniform`,
    `isUniformMap_evalUniformOn`, `approaches_evalUniformOn`.
  - `\label{PtWTcchCrl}` (lines 817–819): `isCauchy_evalUniform`, `tendsto_evalUniform`,
    `isCauchy_evalUniformOn`, `tendsto_evalUniformOn`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2603_04627

open Filter Set Topology

universe u v

namespace BaseSpace

section FunctionGradedBasesAndEval

variable {Y X : Type u} {E : Type v}

/-- Canonical graded base on `UniformSpaceFn BX` (`(Y → X, τ_{uc})`) graded by `ε : E`, with
grade-`ε` cover given by homogeneous global tubes `homTube Set.univ O`. -/
def homUniformGradedBase [TopologicalSpace X] (BX : GradedBase X E) :
    GradedBase (UniformSpaceFn (Y := Y) BX) E where
  cover ε := {s : Set (UniformSpaceFn (Y := Y) BX) |
    ∃ O : Y → Set X, (∀ y : Y, O y ∈ BX.cover ε) ∧
      s = WithTopology.toTopology (homUniformTopology BX) '' homTube Set.univ O}
  isOpen_mem ε _ hs := by
    obtain ⟨O, hO, rfl⟩ := hs
    rw [WithTopology.isOpen_iff, WithTopology.image_toTopology, WithTopology.preimage_ofTopology,
      Set.preimage_image_eq _ (WithTopology.toTopology_injective _), homUniformTopology_def,
      homUniformOnTopology_def]
    exact @TopologicalSpace.isOpen_generateFrom_of_mem (Y → X) (homUniformOnSubbase BX {Set.univ})
      (homTube Set.univ O) (mem_homUniformOnSubbase_iff.mpr
        ⟨Set.univ, rfl, ε, O, fun y _ ↦ hO y, rfl⟩)
  isCover ε f := by
    classical
    let O : Y → Set X := fun y ↦ (BX.isCover ε (WithTopology.ofTopology f y)).choose
    have hO : ∀ y : Y, O y ∈ BX.cover ε := fun y ↦
      (BX.isCover ε (WithTopology.ofTopology f y)).choose_spec.1
    refine ⟨WithTopology.toTopology (homUniformTopology BX) '' homTube Set.univ O,
      ⟨O, hO, rfl⟩, ⟨WithTopology.ofTopology f, mem_homTube_iff.mpr fun y _ ↦
        (BX.isCover ε (WithTopology.ofTopology f y)).choose_spec.2,
        WithTopology.toTopology_ofTopology (homUniformTopology BX) f⟩⟩
  isSubbasis := by
    refine le_antisymm ?_ ?_
    · let t_gen : TopologicalSpace (UniformSpaceFn (Y := Y) BX) :=
        TopologicalSpace.generateFrom (⋃ ε : E, {s : Set (UniformSpaceFn (Y := Y) BX) |
          ∃ O : Y → Set X, (∀ y : Y, O y ∈ BX.cover ε) ∧
            s = WithTopology.toTopology (homUniformTopology BX) '' homTube Set.univ O})
      let t_sub : TopologicalSpace (Y → X) :=
        TopologicalSpace.generateFrom (homUniformOnSubbase BX {Set.univ})
      have hcont : @Continuous (UniformSpaceFn (Y := Y) BX) (Y → X) t_gen t_sub
          WithTopology.ofTopology := by
        rw [continuous_generateFrom_iff]
        rintro s hs
        obtain ⟨_, rfl, ε, O, hO, rfl⟩ := mem_homUniformOnSubbase_iff.mp hs
        rw [WithTopology.preimage_ofTopology]
        exact @TopologicalSpace.isOpen_generateFrom_of_mem (UniformSpaceFn (Y := Y) BX) _ _
          (Set.mem_iUnion.mpr ⟨ε, O, fun y ↦ hO y trivial, rfl⟩)
      rw [TopologicalSpace.le_def]
      intro U hU
      have hV : (TopologicalSpace.generateFrom (homUniformOnSubbase BX {Set.univ})).IsOpen
          (WithTopology.toTopology (homUniformTopology BX) ⁻¹' U) := by
        rw [← homUniformOnTopology_def, ← homUniformTopology_def]
        exact (WithTopology.isOpen_iff (homUniformTopology BX)).mp hU
      have hU' := @Continuous.isOpen_preimage _ _ t_gen t_sub WithTopology.ofTopology hcont _ hV
      have heq : WithTopology.ofTopology ⁻¹'
          (WithTopology.toTopology (homUniformTopology BX) ⁻¹' U) = U := by
        ext x; simp
      rwa [heq] at hU'
    · refine le_generateFrom ?_
      rintro _ ⟨_, ⟨ε, rfl⟩, O, hO, rfl⟩
      rw [WithTopology.isOpen_iff, WithTopology.image_toTopology, WithTopology.preimage_ofTopology,
        Set.preimage_image_eq _ (WithTopology.toTopology_injective _), homUniformTopology_def,
        homUniformOnTopology_def]
      exact @TopologicalSpace.isOpen_generateFrom_of_mem (Y → X)
        (homUniformOnSubbase BX {Set.univ}) (homTube Set.univ O)
        (mem_homUniformOnSubbase_iff.mpr ⟨Set.univ, rfl, ε, O, fun y _ ↦ hO y, rfl⟩)

@[simp, grind =]
theorem mem_homUniformGradedBase_cover_iff [TopologicalSpace X] {BX : GradedBase X E} {ε : E}
    {s : Set (UniformSpaceFn (Y := Y) BX)} :
    s ∈ (homUniformGradedBase (Y := Y) BX).cover ε ↔
      ∃ O : Y → Set X, (∀ y : Y, O y ∈ BX.cover ε) ∧
        s = WithTopology.toTopology (homUniformTopology BX) '' homTube Set.univ O := by
  exact Iff.rfl

/-- Finite intersections of homogeneous `Z`-tubes indexed by `L : List (𝔖 × E)`, forming the
grade-`L` cover of `homUniformOnGradedBase BX 𝔖`. -/
def listTubeInter {Y X : Type u} [TopologicalSpace X] {BX : GradedBase X E}
    (𝔖 : Set (Set Y)) : List (𝔖 × E) → Set (Set (UniformOnSpace (Y := Y) BX 𝔖))
  | [] => {Set.univ}
  | p :: ps => {s | ∃ (O : Y → Set X) (t : Set (UniformOnSpace BX 𝔖)),
      (∀ y ∈ p.1.1, O y ∈ BX.cover p.2) ∧ t ∈ listTubeInter 𝔖 ps ∧
      s = (WithTopology.toTopology (homUniformOnTopology BX 𝔖) '' homTube p.1.1 O) ∩ t}

@[simp]
theorem listTubeInter_nil {Y X : Type u} [TopologicalSpace X] {BX : GradedBase X E}
    (𝔖 : Set (Set Y)) :
    listTubeInter (X := X) (BX := BX) 𝔖 [] = {Set.univ} := by rfl

@[simp]
theorem listTubeInter_cons {Y X : Type u} [TopologicalSpace X] {BX : GradedBase X E}
    (𝔖 : Set (Set Y)) (p : 𝔖 × E) (ps : List (𝔖 × E)) :
    listTubeInter (X := X) (BX := BX) 𝔖 (p :: ps) =
      {s | ∃ (O : Y → Set X) (t : Set (UniformOnSpace BX 𝔖)),
        (∀ y ∈ p.1.1, O y ∈ BX.cover p.2) ∧ t ∈ listTubeInter 𝔖 ps ∧
        s = (WithTopology.toTopology (homUniformOnTopology BX 𝔖) '' homTube p.1.1 O) ∩ t} := by
  rfl

private theorem isOpen_of_mem_listTubeInter [TopologicalSpace X] {BX : GradedBase X E}
    {𝔖 : Set (Set Y)} (L : List (𝔖 × E)) {s : Set (UniformOnSpace (Y := Y) BX 𝔖)}
    (hs : s ∈ listTubeInter (X := X) 𝔖 L) : IsOpen s := by
  induction L generalizing s with
  | nil => rw [Set.mem_singleton_iff.mp hs]; exact isOpen_univ
  | cons p ps ih =>
    obtain ⟨O, t, hO, ht, rfl⟩ := hs
    refine IsOpen.inter ?_ (ih ht)
    rw [WithTopology.isOpen_iff, WithTopology.image_toTopology, WithTopology.preimage_ofTopology,
      Set.preimage_image_eq _ (WithTopology.toTopology_injective _), homUniformOnTopology_def]
    exact @TopologicalSpace.isOpen_generateFrom_of_mem (Y → X) (homUniformOnSubbase BX 𝔖)
      (homTube p.1.1 O) (mem_homUniformOnSubbase_iff.mpr ⟨p.1.1, p.1.2, p.2, O, hO, rfl⟩)

private theorem exists_mem_listTubeInter [TopologicalSpace X] (BX : GradedBase X E)
    {𝔖 : Set (Set Y)} (L : List (𝔖 × E)) (f : UniformOnSpace (Y := Y) BX 𝔖) :
    ∃ s ∈ listTubeInter (X := X) 𝔖 L, f ∈ s := by
  classical
  induction L with
  | nil => exact ⟨Set.univ, rfl, trivial⟩
  | cons p ps ih =>
    obtain ⟨t, ht, hft⟩ := ih
    let O : Y → Set X := fun y ↦ (BX.isCover p.2 (WithTopology.ofTopology f y)).choose
    have hO : ∀ y ∈ p.1.1, O y ∈ BX.cover p.2 := fun y _ ↦
      (BX.isCover p.2 (WithTopology.ofTopology f y)).choose_spec.1
    have hfO : WithTopology.ofTopology f ∈ homTube p.1.1 O := mem_homTube_iff.mpr fun y _ ↦
      (BX.isCover p.2 (WithTopology.ofTopology f y)).choose_spec.2
    exact ⟨(WithTopology.toTopology (homUniformOnTopology BX 𝔖) '' homTube p.1.1 O) ∩ t,
      ⟨O, t, hO, ht, rfl⟩,
      ⟨WithTopology.ofTopology f, hfO,
        WithTopology.toTopology_ofTopology (homUniformOnTopology BX 𝔖) f⟩,
      hft⟩

/-- Canonical graded base on `UniformOnSpace BX 𝔖` (`(Y → X, τ_{uc|_𝔖})`), graded by finite
lists `L : List (𝔖 × E)` representing finite intersections of homogeneous `Z`-tubes. -/
def homUniformOnGradedBase [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y)) :
    GradedBase (UniformOnSpace (Y := Y) BX 𝔖) (List (𝔖 × E)) where
  cover L := listTubeInter (BX := BX) 𝔖 L
  isOpen_mem L _ hs := isOpen_of_mem_listTubeInter L hs
  isCover L f := exists_mem_listTubeInter BX L f
  isSubbasis := by
    refine le_antisymm ?_ ?_
    · let t_gen : TopologicalSpace (UniformOnSpace (Y := Y) BX 𝔖) :=
        TopologicalSpace.generateFrom (⋃ L, listTubeInter (BX := BX) 𝔖 L)
      let t_sub : TopologicalSpace (Y → X) :=
        TopologicalSpace.generateFrom (homUniformOnSubbase BX 𝔖)
      have hcont : @Continuous (UniformOnSpace (Y := Y) BX 𝔖) (Y → X) t_gen t_sub
          WithTopology.ofTopology := by
        rw [continuous_generateFrom_iff]
        rintro s hs
        obtain ⟨Z, hZ, ε, O, hO, rfl⟩ := mem_homUniformOnSubbase_iff.mp hs
        rw [WithTopology.preimage_ofTopology]
        let p : 𝔖 × E := ⟨⟨Z, hZ⟩, ε⟩
        have heq : (WithTopology.toTopology (homUniformOnTopology BX 𝔖) '' homTube Z O) ∩
            Set.univ = WithTopology.toTopology (homUniformOnTopology BX 𝔖) '' homTube Z O :=
          Set.inter_univ _
        rw [← heq]
        exact @TopologicalSpace.isOpen_generateFrom_of_mem (UniformOnSpace (Y := Y) BX 𝔖) _ _
          (Set.mem_iUnion.mpr ⟨[p], O, Set.univ, hO, rfl, rfl⟩)
      rw [TopologicalSpace.le_def]
      intro U hU
      have hV : (TopologicalSpace.generateFrom (homUniformOnSubbase BX 𝔖)).IsOpen
          (WithTopology.toTopology (homUniformOnTopology BX 𝔖) ⁻¹' U) := by
        rw [← homUniformOnTopology_def]
        exact (WithTopology.isOpen_iff (homUniformOnTopology BX 𝔖)).mp hU
      have hU' := @Continuous.isOpen_preimage _ _ t_gen t_sub WithTopology.ofTopology hcont _ hV
      have heq : WithTopology.ofTopology ⁻¹'
          (WithTopology.toTopology (homUniformOnTopology BX 𝔖) ⁻¹' U) = U := by
        ext x; simp
      rwa [heq] at hU'
    · refine le_generateFrom ?_
      rintro _ ⟨_, ⟨L, rfl⟩, hs⟩
      exact isOpen_of_mem_listTubeInter L hs

@[simp, grind =]
theorem mem_homUniformOnGradedBase_cover_iff [TopologicalSpace X] {BX : GradedBase X E}
    {𝔖 : Set (Set Y)} {L : List (𝔖 × E)} {s : Set (UniformOnSpace (Y := Y) BX 𝔖)} :
    s ∈ (homUniformOnGradedBase (Y := Y) BX 𝔖).cover L ↔ s ∈ listTubeInter 𝔖 L := by
  exact Iff.rfl

/-- If `BX` is a partition graded base (`IsPartitionBase`), then `homUniformGradedBase BX` is also
a partition graded base (hence symmetric, Cauchy symmetric, and locally symmetric). -/
theorem isPartitionBase_homUniformGradedBase [TopologicalSpace X] {BX : GradedBase X E}
    (hBX : BX.IsPartitionBase) : (homUniformGradedBase (Y := Y) BX).IsPartitionBase := by
  intro ε s₁ s₂ f hs₁ hs₂ hf₁ hf₂
  obtain ⟨O₁, hO₁, rfl⟩ := mem_homUniformGradedBase_cover_iff.mp hs₁
  obtain ⟨O₂, hO₂, rfl⟩ := mem_homUniformGradedBase_cover_iff.mp hs₂
  rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hf₁ hf₂
  congr 1; ext g
  simp only [mem_homTube_iff]
  refine forall_congr' fun y ↦ ?_
  rw [hBX ε (O₁ y) (O₂ y) (WithTopology.ofTopology f y) (hO₁ y) (hO₂ y) (hf₁ y trivial)
    (hf₂ y trivial)]

/-- If `BX` is a partition graded base, then `homUniformOnGradedBase BX 𝔖` is a partition graded
base for every family `𝔖 : Set (Set Y)`. -/
theorem isPartitionBase_homUniformOnGradedBase [TopologicalSpace X] {BX : GradedBase X E}
    (hBX : BX.IsPartitionBase) (𝔖 : Set (Set Y)) :
    (homUniformOnGradedBase (Y := Y) BX 𝔖).IsPartitionBase := by
  intro L
  induction L with
  | nil =>
    intro s₁ s₂ _ hs₁ hs₂ _ _
    rw [mem_homUniformOnGradedBase_cover_iff, listTubeInter_nil] at hs₁ hs₂
    exact (Set.mem_singleton_iff.mp hs₁).trans (Set.mem_singleton_iff.mp hs₂).symm
  | cons p ps ih =>
    intro s₁ s₂ f hs₁ hs₂ hfs₁ hfs₂
    rw [mem_homUniformOnGradedBase_cover_iff, listTubeInter_cons] at hs₁ hs₂
    obtain ⟨O₁, t₁, hO₁, ht₁, rfl⟩ := hs₁
    obtain ⟨O₂, t₂, hO₂, ht₂, rfl⟩ := hs₂
    obtain ⟨hfO₁, hft₁⟩ := hfs₁
    obtain ⟨hfO₂, hft₂⟩ := hfs₂
    rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hfO₁ hfO₂
    have ht_eq : t₁ = t₂ := ih t₁ t₂ f ht₁ ht₂ hft₁ hft₂
    have htube_eq : homTube p.1.1 O₁ = homTube p.1.1 O₂ := by
      ext g
      simp only [mem_homTube_iff]
      refine forall₂_congr fun y hy ↦ ?_
      rw [hBX p.2 (O₁ y) (O₂ y) (WithTopology.ofTopology f y) (hO₁ y hy) (hO₂ y hy)
        (hfO₁ y hy) (hfO₂ y hy)]
    rw [htube_eq, ht_eq]

/-- Evaluation at `y : Y` on `UniformSpaceFn BX`. -/
def evalUniform [TopologicalSpace X] (BX : GradedBase X E) (y : Y)
    (f : UniformSpaceFn (Y := Y) BX) : X :=
  WithTopology.ofTopology f y

@[simp, grind =]
theorem evalUniform_apply [TopologicalSpace X] (BX : GradedBase X E) (y : Y)
    (f : UniformSpaceFn (Y := Y) BX) :
    evalUniform BX y f = WithTopology.ofTopology f y := by rfl

/-- Evaluation at `y : Y` on `UniformOnSpace BX 𝔖`. -/
def evalUniformOn [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y)) (y : Y)
    (f : UniformOnSpace (Y := Y) BX 𝔖) : X :=
  WithTopology.ofTopology f y

@[simp, grind =]
theorem evalUniformOn_apply [TopologicalSpace X] (BX : GradedBase X E) (𝔖 : Set (Set Y))
    (y : Y) (f : UniformOnSpace (Y := Y) BX 𝔖) :
    evalUniformOn BX 𝔖 y f = WithTopology.ofTopology f y := by rfl

/-- Evaluation at `y : Y` is a uniform map `(UniformSpaceFn BX, homUniformGradedBase BX) → BX`. -/
theorem isUniformMap_evalUniform [TopologicalSpace X] (BX : GradedBase X E) (y : Y) :
    (homUniformGradedBase (Y := Y) BX).IsUniformMap BX (evalUniform BX y) := by
  classical
  intro u v huv ε O
  let O_at : v.index → Set X := fun j ↦ O.toFun j
  let P_fun : v.index → Y → Set X := fun j z ↦
    if z = y then O_at j else (BX.isCover ε (WithTopology.ofTopology (v.toFun j) z)).choose
  let P : GradedBase.HomogeneousSelection (homUniformGradedBase BX) ε v :=
    { toFun := fun j ↦ WithTopology.toTopology (homUniformTopology BX) '' homTube Set.univ (P_fun j)
      mem_cover := fun j ↦ mem_homUniformGradedBase_cover_iff.mpr ⟨P_fun j, fun z ↦ by
        by_cases hz : z = y <;> simp only [P_fun, hz, ↓reduceIte]
        exacts [O.mem_cover j,
          (BX.isCover ε (WithTopology.ofTopology (v.toFun j) z)).choose_spec.1], rfl⟩
      mem_toFun := fun j ↦ by
        rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
        intro z _
        by_cases hz : z = y <;> simp only [P_fun, hz, ↓reduceIte]
        · have hm : evalUniform BX y (v.toFun j) ∈ O_at j := O.mem_toFun j
          rwa [evalUniform_apply] at hm
        · exact (BX.isCover ε (WithTopology.ofTopology (v.toFun j) z)).choose_spec.2 }
  obtain ⟨j₀, hj₀⟩ := huv ε P
  refine ⟨j₀, fun (j : v.index) hj ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
  refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun (i : u.index) hi ↦ ?_⟩
  have hmem : u.toFun i ∈
      WithTopology.toTopology (homUniformTopology BX) '' homTube Set.univ (P_fun j) := hi₀ i hi
  rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hmem
  have hy_mem := hmem y trivial
  simp only [P_fun, ↓reduceIte] at hy_mem
  change evalUniform BX y (u.toFun i) ∈ O_at j
  rwa [evalUniform_apply]

/-- Lemma 5.8: net-approach in `(Y → X, τ_{uc})` implies pointwise
net-approach in `X` at every `y : Y`. -/
theorem approaches_evalUniform [TopologicalSpace X] (BX : GradedBase X E)
    {u v : DirectedNet (UniformSpaceFn (Y := Y) BX)}
    (huv : (homUniformGradedBase BX).Approaches u v) (y : Y) :
    BX.Approaches (u.comp (evalUniform BX y)) (v.comp (evalUniform BX y)) :=
  isUniformMap_evalUniform BX y huv

/-- Whenever `𝔖` covers `Y` (`⋃₀ 𝔖 = Set.univ`), evaluation at `y : Y` is a uniform map from
`(UniformOnSpace BX 𝔖, homUniformOnGradedBase BX 𝔖)` to `BX`. -/
theorem isUniformMap_evalUniformOn [TopologicalSpace X] (BX : GradedBase X E)
    {𝔖 : Set (Set Y)} (hcov : ⋃₀ 𝔖 = Set.univ) (y : Y) :
    (homUniformOnGradedBase (Y := Y) BX 𝔖).IsUniformMap BX (evalUniformOn BX 𝔖 y) := by
  classical
  obtain ⟨Z, hZ, hyZ⟩ := Set.sUnion_eq_univ_iff.mp hcov y
  intro u v huv ε O
  let O_at : v.index → Set X := fun j ↦ O.toFun j
  let P_fun : v.index → Y → Set X := fun j z ↦
    if z = y then O_at j else (BX.isCover ε (WithTopology.ofTopology (v.toFun j) z)).choose
  let L : List (𝔖 × E) := [⟨⟨Z, hZ⟩, ε⟩]
  let P : GradedBase.HomogeneousSelection (homUniformOnGradedBase BX 𝔖) L v :=
    { toFun := fun j ↦
        (WithTopology.toTopology (homUniformOnTopology BX 𝔖) '' homTube Z (P_fun j)) ∩ Set.univ
      mem_cover := fun j ↦ by
        rw [mem_homUniformOnGradedBase_cover_iff, listTubeInter_cons, listTubeInter_nil]
        refine ⟨P_fun j, Set.univ, fun z _ ↦ ?_, rfl, rfl⟩
        by_cases hz : z = y <;> simp only [P_fun, hz, ↓reduceIte]
        exacts [O.mem_cover j,
          (BX.isCover ε (WithTopology.ofTopology (v.toFun j) z)).choose_spec.1]
      mem_toFun := fun j ↦ by
        refine ⟨?_, trivial⟩
        rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff]
        intro z _
        by_cases hz : z = y <;> simp only [P_fun, hz, ↓reduceIte]
        · have hm : evalUniformOn BX 𝔖 y (v.toFun j) ∈ O_at j := O.mem_toFun j
          rwa [evalUniformOn_apply] at hm
        · exact (BX.isCover ε (WithTopology.ofTopology (v.toFun j) z)).choose_spec.2 }
  obtain ⟨j₀, hj₀⟩ := huv L P
  refine ⟨j₀, fun (j : v.index) hj ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := DirectedNet.eventuallyIn_iff_forall.mp (hj₀ j hj)
  refine DirectedNet.eventuallyIn_iff_forall.mpr ⟨i₀, fun (i : u.index) hi ↦ ?_⟩
  have hmem : u.toFun i ∈
      WithTopology.toTopology (homUniformOnTopology BX 𝔖) '' homTube Z (P_fun j) :=
    (hi₀ i hi).1
  rw [WithTopology.image_toTopology, Set.mem_preimage, mem_homTube_iff] at hmem
  have hy_mem := hmem y hyZ
  simp only [P_fun, ↓reduceIte] at hy_mem
  change evalUniformOn BX 𝔖 y (u.toFun i) ∈ O_at j
  rwa [evalUniformOn_apply]

/-- Net-approach in `homUniformOnGradedBase BX 𝔖` implies pointwise net-approach whenever
`⋃₀ 𝔖 = Set.univ`. -/
theorem approaches_evalUniformOn [TopologicalSpace X] (BX : GradedBase X E)
    {𝔖 : Set (Set Y)} (hcov : ⋃₀ 𝔖 = Set.univ)
    {u v : DirectedNet (UniformOnSpace (Y := Y) BX 𝔖)}
    (huv : (homUniformOnGradedBase BX 𝔖).Approaches u v) (y : Y) :
    BX.Approaches (u.comp (evalUniformOn BX 𝔖 y)) (v.comp (evalUniformOn BX 𝔖 y)) :=
  isUniformMap_evalUniformOn BX hcov y huv

/-- Corollary 5.9 (`\label{PtWTcchCrl}`, Cauchy part): a Cauchy net in `UniformSpaceFn BX` is
pointwise Cauchy in `BX`. -/
theorem isCauchy_evalUniform [TopologicalSpace X] (BX : GradedBase X E)
    {u : DirectedNet (UniformSpaceFn (Y := Y) BX)} (hu : (homUniformGradedBase BX).IsCauchy u)
    (y : Y) : BX.IsCauchy (u.comp (evalUniform BX y)) :=
  (isUniformMap_evalUniform BX y).isCauchyContinuousMap hu

/-- Corollary 5.9 (`\label{PtWTcchCrl}`, convergence part): a convergent net in `UniformSpaceFn BX`
is pointwise convergent in `X`. -/
theorem tendsto_evalUniform [TopologicalSpace X] (BX : GradedBase X E)
    {u : DirectedNet (UniformSpaceFn (Y := Y) BX)} {f : UniformSpaceFn (Y := Y) BX}
    (hu : u.Tendsto f) (y : Y) :
    (u.comp (evalUniform BX y)).Tendsto (evalUniform BX y f) := by
  rw [← BX.approaches_const_iff_tendsto, ← DirectedNet.comp_const]
  exact approaches_evalUniform BX
    (((homUniformGradedBase BX).approaches_const_iff_tendsto u f).mpr hu) y

/-- Pointwise Cauchyness of Cauchy nets in `homUniformOnGradedBase BX 𝔖` when `⋃₀ 𝔖 = Set.univ`. -/
theorem isCauchy_evalUniformOn [TopologicalSpace X] (BX : GradedBase X E)
    {𝔖 : Set (Set Y)} (hcov : ⋃₀ 𝔖 = Set.univ)
    {u : DirectedNet (UniformOnSpace (Y := Y) BX 𝔖)}
    (hu : (homUniformOnGradedBase BX 𝔖).IsCauchy u) (y : Y) :
    BX.IsCauchy (u.comp (evalUniformOn BX 𝔖 y)) :=
  (isUniformMap_evalUniformOn BX hcov y).isCauchyContinuousMap hu

/-- Pointwise convergence of convergent nets in `UniformOnSpace BX 𝔖` when `⋃₀ 𝔖 = Set.univ`. -/
theorem tendsto_evalUniformOn [TopologicalSpace X] (BX : GradedBase X E)
    {𝔖 : Set (Set Y)} (hcov : ⋃₀ 𝔖 = Set.univ)
    {u : DirectedNet (UniformOnSpace (Y := Y) BX 𝔖)} {f : UniformOnSpace (Y := Y) BX 𝔖}
    (hu : u.Tendsto f) (y : Y) :
    (u.comp (evalUniformOn BX 𝔖 y)).Tendsto (evalUniformOn BX 𝔖 y f) := by
  rw [← BX.approaches_const_iff_tendsto, ← DirectedNet.comp_const]
  exact approaches_evalUniformOn BX hcov
    (((homUniformOnGradedBase BX 𝔖).approaches_const_iff_tendsto u f).mpr hu) y

end FunctionGradedBasesAndEval

end BaseSpace

end Papers.arxiv_2603_04627
