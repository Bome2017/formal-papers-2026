module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naoto Morikawa, "A novel mathematical model
   of protein interactions (2): The mathematics behind the model", arXiv:2608.29086,
   https://arxiv.org/abs/2608.29086. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29086.Flow
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Analysis.Normed.Affine.Isometry

/-!
# Molecule, Loop, and Region Categories, Integral Closures, Rigid Motions, and Spectra

Formalizes Section 3.1 of Morikawa (`arXiv:2608.29086`): the categories $\mathbf{Mol}$,
$\mathbf{Loop}$, and $\mathbf{Reg}$; the hexagonal tiling $A$ and $|A|$; integral molecules
`INT(Mol)`, unique hexagonal supports `Supp(m)`, and integral defining systems; Euclidean rigid
motions `RM(Obj(Mol))` and their induced actions on mesh objects; partitions `Part(m)` and
`Part(λ, m)`, integral closures `Cl(m)`, rational molecules `RAT(Mol)`, spectra `Spec(m)`,
monochromatic spectra, and the four rational defining-system cases.

## Main declarations

* `MolOnM0`, `LoopOnM0`, `RegOnM0`, `MolComplex`, `LoopComplex`, `RegComplex`: molecules, loops,
  regions on $M_0$ and their complex wrapper types with `Preorder` and `CategoryTheory.Category`
  instances via `molArrow`, `loopArrow`, and `regArrow`.
* `hexTilingA`, `hexTilingRegA`, `lemma_categories`: the canonical hexagonal tiling $A$, $|A|$,
  and Lemma `categories`.
* `IsIntMol`, `IsIntLoop`, `IsIntReg`, `IsSingleIntMol`, `molSupport`,
  `existsUnique_support_of_isIntMol`, `intMolIn`, `IntDefiningSystem`,
  `SatisfiesIntDefiningSystem`: integral molecules, unique finite supports, and defining systems.
* `RigidMotion`, `dist_toSpace3_sq`, `isMeshEdge_iff_dist_sq`, `RigidMotion.onVertex`,
  `RigidMotion.onEdge`, `RigidMotion.onTriangle`, `RigidMotion.onSubmesh`,
  `RigidMotion.onTrajectory`, `RigidMotion.onMol`, `RigidMotion.onMolComplex`,
  `RigidMotion.neg`: Euclidean rigid motions preserving $H$ and $\mathrm{Ver}(H_0)$.
* `Claim1_IntDefiningSystemUnique`, `Claim2_RatEqObj`, `Claim2_FiniteSingleMol`: the paper's
  unproved claims stated as `Prop` predicates.
* `IsPartition`, `Part`, `PartConsistent`, `integralClosure`, `IsRatMol`, `IsRatLoop`,
  `IsRatReg`, `intSingleMol_subset_ratMol`, `IsMinimalClosureLiteral`, `SpecLiteral`,
  `IsMinimalClosure`, `Spec`, `exists_spec_add_int_of_mem_cl`, `IsMonochromaticSpec`,
  `SpecEqModRM`, `RatShapeEquation`, `RatShapeCase1`, `RatShapeCase2`, `RatShapeCase3`,
  `RatShapeCase4`: partitions, closures, spectra, repaired Lemma `INT_RAT_Obj`, repaired
  Lemma 4, and the four rational defining-system cases.

## Source correspondence

* `manu2_Morikawa_2026.tex` (`arXiv:2608.29086`):
  * Section 3.1.1 (`$A$ and $|A|$`, `Obj(Mol)`, `Obj(Loop)`, `Obj(Reg)`, Lemma `categories`),
  * Section 3.1.2 (`INT(Mol)`, `Supp(m)`, `INT(U)`, `def_eq_for_int`, Claim 1),
  * Section 3.1.3 (`Part(m)`, `Part(λ, m)`, `Cl(m)`, `RAT(Mol)`, Lemma `INT_RAT_Obj`, Claim 2,
    `Spec(m)`, Lemma 4, `def_RM`, monochromatic spectrum, `def_shape1`–`def_shape4`).

## Formalization Notes

* Lemma `INT_RAT_Obj` (Section 3.1.3) requires restricting to single integral molecules
  (`intSingleMol_subset_ratMol`), as the infinite tiling $A$ has no finite single integral closure.
* Lemma 4 (Section 3.1.3) requires region-minimal spectra `Spec m` rather than literal
  trajectory-equality minimality `SpecLiteral m` (`exists_spec_add_int_of_mem_cl`).
-/

@[expose] public section

namespace Papers.arxiv_2608_29086

/-! ### Section 3.1.1: Molecule, Loop, and Region Complexes and Categories -/

/-- A single molecule on the full mesh $M_0 = H_0$ (`MOL(M₀)`). -/
abbrev MolOnM0 : Type := { ψ : Trajectory fullMesh // ψ.IsMolecule }

/-- A single loop on the full mesh $M_0 = H_0$ (`LOOP(M₀)`). -/
abbrev LoopOnM0 : Type := { ψ : Trajectory fullMesh // ψ.IsLoop }

/-- A region on the full mesh $M_0 = H_0$ (`REG(M₀)`): the geometric realization of a submesh. -/
abbrev RegOnM0 : Type := { R : Set Space3 // ∃ S : Submesh, R = geomRegion S }

/-- Embeds a molecule on $M_0$ as a loop on $M_0$. -/
def MolOnM0.toLoop (φ : MolOnM0) : LoopOnM0 := ⟨φ.1, φ.2.1.1⟩

/-- The extended region $|\varphi| \in \mathrm{REG}(M_0)$ of a molecule $\varphi$. -/
noncomputable def MolOnM0.toReg (φ : MolOnM0) : RegOnM0 :=
  ⟨φ.1.extendedRegion, φ.1.extendedSubmesh, rfl⟩

/-- The extended region $|\psi| \in \mathrm{REG}(M_0)$ of a loop $\psi$. -/
noncomputable def LoopOnM0.toReg (ψ : LoopOnM0) : RegOnM0 :=
  ⟨ψ.1.extendedRegion, ψ.1.extendedSubmesh, rfl⟩

/-- A molecule complex $m \in \mathrm{Obj}(\mathbf{Mol}) = \mathcal{P}(\mathrm{MOL}(M_0))$. -/
@[ext] structure MolComplex where
  /-- Underlying set of molecules on $M_0$. -/
  toSet : Set MolOnM0

/-- A loop complex $l \in \mathrm{Obj}(\mathbf{Loop}) = \mathcal{P}(\mathrm{LOOP}(M_0))$. -/
@[ext] structure LoopComplex where
  /-- Underlying set of loops on $M_0$. -/
  toSet : Set LoopOnM0

/-- A region complex $s \in \mathrm{Obj}(\mathbf{Reg}) = \mathcal{P}(\mathrm{REG}(M_0))$. -/
@[ext] structure RegComplex where
  /-- Underlying set of regions on $M_0$. -/
  toSet : Set RegOnM0

/-- The submesh $\bigcup_{\varphi \in m} \mathrm{extendedSubmesh}(\varphi)$ of `m`. -/
def MolComplex.submesh (m : MolComplex) : Submesh := ⋃ φ ∈ m.toSet, φ.1.extendedSubmesh

/-- The region $|m| := \bigcup_{\varphi \in m} |\varphi|$ of a molecule complex `m`. -/
noncomputable def MolComplex.region (m : MolComplex) : Set Space3 :=
  ⋃ φ ∈ m.toSet, φ.1.extendedRegion

/-- The region $|l| := \bigcup_{\psi \in l} |\psi|$ of a loop complex `l`. -/
noncomputable def LoopComplex.region (l : LoopComplex) : Set Space3 :=
  ⋃ ψ ∈ l.toSet, ψ.1.extendedRegion

/-- The region $|s| := \bigcup_{r \in s} r$ of a region complex `s`. -/
def RegComplex.region (s : RegComplex) : Set Space3 := ⋃ r ∈ s.toSet, r.1

lemma MolComplex.region_eq_geomRegion (m : MolComplex) : m.region = geomRegion m.submesh := by
  ext p
  simp only [MolComplex.region, MolComplex.submesh, geomRegion_def, Set.mem_iUnion, exists_prop]
  refine ⟨fun ⟨φ, hφ, hp⟩ => ?_, fun ⟨t, ⟨φ, hφ, ht⟩, hpt⟩ => ⟨φ, hφ, ?_⟩⟩
  · rw [show φ.1.extendedRegion = geomRegion φ.1.extendedSubmesh from rfl, geomRegion_def] at hp
    rcases Set.mem_iUnion₂.mp hp with ⟨t, ht, hpt⟩
    exact ⟨t, ⟨φ, hφ, ht⟩, hpt⟩
  · rw [show φ.1.extendedRegion = geomRegion φ.1.extendedSubmesh from rfl, geomRegion_def]
    exact Set.mem_iUnion₂.mpr ⟨t, ht, hpt⟩

lemma MolComplex.singleton_region (φ : MolOnM0) :
    (MolComplex.mk {φ}).region = φ.1.extendedRegion := by simp [MolComplex.region]

lemma MolComplex.singleton_submesh (φ : MolOnM0) :
    (MolComplex.mk {φ}).submesh = φ.1.extendedSubmesh := by simp [MolComplex.submesh]

/-- The empty molecule complex $Z = \emptyset \in \mathrm{Obj}(\mathbf{Mol})$. -/
def zeroMol : MolComplex := ⟨∅⟩

/-- The empty loop complex $Z = \emptyset \in \mathrm{Obj}(\mathbf{Loop})$. -/
def zeroLoop : LoopComplex := ⟨∅⟩

/-- The empty region complex $|Z| = \emptyset \in \mathrm{Obj}(\mathbf{Reg})$. -/
def zeroReg : RegComplex := ⟨∅⟩

@[simp] lemma zeroMol_region : zeroMol.region = ∅ := by simp [zeroMol, MolComplex.region]
@[simp] lemma zeroLoop_region : zeroLoop.region = ∅ := by simp [zeroLoop, LoopComplex.region]
@[simp] lemma zeroReg_region : zeroReg.region = ∅ := by simp [zeroReg, RegComplex.region]

/-- Canonical embedding $\mathrm{Obj}(\mathbf{Mol}) \hookrightarrow \mathrm{Obj}(\mathbf{Loop})$. -/
def MolComplex.toLoopComplex (m : MolComplex) : LoopComplex := ⟨MolOnM0.toLoop '' m.toSet⟩

/-- Canonical map $\mathrm{Obj}(\mathbf{Mol}) \to \mathrm{Obj}(\mathbf{Reg})$. -/
noncomputable def MolComplex.toRegComplex (m : MolComplex) : RegComplex :=
  ⟨MolOnM0.toReg '' m.toSet⟩

/-- Canonical map $\mathrm{Obj}(\mathbf{Loop}) \to \mathrm{Obj}(\mathbf{Reg})$. -/
noncomputable def LoopComplex.toRegComplex (l : LoopComplex) : RegComplex :=
  ⟨LoopOnM0.toReg '' l.toSet⟩

lemma MolComplex.toLoopComplex_injective : Function.Injective MolComplex.toLoopComplex := by
  intro m₁ m₂ h
  apply MolComplex.ext
  have hinj : Function.Injective MolOnM0.toLoop := fun φ₁ φ₂ hab =>
    Subtype.ext (congrArg (fun x : LoopOnM0 => x.1) hab)
  exact Set.image_injective.mpr hinj (congrArg LoopComplex.toSet h)

@[simp] lemma MolComplex.toLoopComplex_region (m : MolComplex) :
    m.toLoopComplex.region = m.region := by
  ext p
  simp only [MolComplex.toLoopComplex, LoopComplex.region, MolComplex.region, Set.biUnion_image,
    MolOnM0.toLoop]

@[simp] lemma MolComplex.toRegComplex_region (m : MolComplex) :
    m.toRegComplex.region = m.region := by
  ext p
  simp only [MolComplex.toRegComplex, RegComplex.region, MolComplex.region, Set.biUnion_image,
    MolOnM0.toReg]

/-- The canonical $6$-triangle hexagon molecule centered at `v : FlatVertex`. -/
def hexMol (v : FlatVertex) : MolOnM0 := ⟨hexLoop v, hexLoop_isMolecule v⟩

lemma hexMol_injective : Function.Injective hexMol := by
  intro u v h
  have hsub : (hexLoop u).extendedSubmesh = (hexLoop v).extendedSubmesh :=
    congrArg (fun φ : MolOnM0 => φ.1.extendedSubmesh) h
  rw [hexLoop_extendedSubmesh, hexLoop_extendedSubmesh] at hsub
  have hv0 := mem_hexAround_iff.mp (hsub ▸
    (by simp [hexAround_def] : (⟨u.x, u.y, true⟩ : FlatTriangle) ∈ (hexAround u : Submesh)))
  have hv1 := mem_hexAround_iff.mp (hsub ▸ (by simp [hexAround_def] :
    (⟨u.x - 1, u.y - 1, false⟩ : FlatTriangle) ∈ (hexAround u : Submesh)))
  simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
    FlatVertex.ext_iff] at hv0 hv1
  exact FlatVertex.ext (by omega) (by omega)

/-- The canonical hexagonal tiling $A = \{o_i \in \mathrm{MOL}(M_0)\}$ covering $M_0$. -/
def hexTilingA : MolComplex :=
  ⟨{ φ : MolOnM0 | ∃ v : FlatVertex, IsTilingCenter v ∧ φ = hexMol v }⟩

/-- The region complex $|A| = \{|o| \mid o \in A\} \in \mathrm{Obj}(\mathbf{Reg})$. -/
noncomputable def hexTilingRegA : RegComplex := hexTilingA.toRegComplex

lemma mem_hexTilingA_iff {φ : MolOnM0} :
    φ ∈ hexTilingA.toSet ↔ ∃ v : FlatVertex, IsTilingCenter v ∧ φ = hexMol v := Iff.rfl

/-- Property (1) of $A$: every hexagon in $A$ has trajectory length $6$. -/
lemma hexTilingA_len₀ {o : MolOnM0} (ho : o ∈ hexTilingA.toSet) : o.1.len₀ = 6 := by
  rcases ho with ⟨v, _, rfl⟩; exact hexLoop_len₀ v

/-- Property (2) of $A$: distinct hexagons in $A$ have disjoint extended submeshes. -/
lemma hexTilingA_disjoint_extendedSubmesh {o₁ o₂ : MolOnM0}
    (h₁ : o₁ ∈ hexTilingA.toSet) (h₂ : o₂ ∈ hexTilingA.toSet) (hne : o₁ ≠ o₂) :
    Disjoint o₁.1.extendedSubmesh o₂.1.extendedSubmesh := by
  rcases h₁ with ⟨u, hu, rfl⟩; rcases h₂ with ⟨v, hv, rfl⟩
  change Disjoint (hexLoop u).extendedSubmesh (hexLoop v).extendedSubmesh
  rw [hexLoop_extendedSubmesh, hexLoop_extendedSubmesh]
  exact Finset.disjoint_coe.mpr
    (hexAround_disjoint_of_tilingCenter hu hv (fun h => hne (congrArg hexMol h)))

/-- Property (2) of $A$ on trajectory triangles `tris`. -/
lemma hexTilingA_disjoint_tris {o₁ o₂ : MolOnM0}
    (h₁ : o₁ ∈ hexTilingA.toSet) (h₂ : o₂ ∈ hexTilingA.toSet) (hne : o₁ ≠ o₂) :
    Disjoint o₁.1.tris o₂.1.tris :=
  (hexTilingA_disjoint_extendedSubmesh h₁ h₂ hne).mono (subset_fillHoles _) (subset_fillHoles _)

/-- Property (3) of $A$: the extended submeshes of $A$ partition the full mesh $M_0$. -/
lemma hexTilingA_submesh_eq_fullMesh : hexTilingA.submesh = fullMesh := by
  ext t
  simp only [MolComplex.submesh, fullMesh_eq_univ, Set.mem_univ, iff_true, Set.mem_iUnion,
    exists_prop]
  rcases (existsUnique_tilingCenter t).exists with ⟨v, hv, htv⟩
  refine ⟨hexMol v, ⟨v, hv, rfl⟩, ?_⟩
  change t ∈ (hexLoop v).extendedSubmesh
  rw [hexLoop_extendedSubmesh]; exact htv

/-- Property (3) of $A$: the region $|A|$ equals $|M_0|$. -/
lemma hexTilingA_region_eq_fullMesh : hexTilingA.region = geomRegion fullMesh := by
  rw [MolComplex.region_eq_geomRegion, hexTilingA_submesh_eq_fullMesh]

private def regionCoverRel {α : Type} (reg : α → Set Space3) (S₁ S₂ : Set α) : Prop :=
  ∀ φ ∈ S₂, ∃ B ⊆ S₁, reg φ = ⋃ ψ ∈ B, reg ψ

private lemma regionCoverRel_refl {α : Type} (reg : α → Set Space3) (S : Set α) :
    regionCoverRel reg S S :=
  fun φ hφ => ⟨{φ}, Set.singleton_subset_iff.mpr hφ, by simp⟩

private lemma regionCoverRel_trans {α : Type} (reg : α → Set Space3) {S₁ S₂ S₃ : Set α}
    (h₁₂ : regionCoverRel reg S₁ S₂) (h₂₃ : regionCoverRel reg S₂ S₃) :
    regionCoverRel reg S₁ S₃ := by
  classical
  intro φ hφ
  rcases h₂₃ φ hφ with ⟨B, hB, hφeq⟩
  choose f hfsub hfeq using fun ψ : B => h₁₂ ψ.1 (hB ψ.2)
  refine ⟨⋃ ψ : B, f ψ, Set.iUnion_subset hfsub, ?_⟩
  rw [hφeq]; ext p; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨ψ, hψB, hpψ⟩ =>
      let ⟨χ, hχ, hpχ⟩ := Set.mem_iUnion₂.mp ((hfeq ⟨ψ, hψB⟩) ▸ hpψ)
      ⟨χ, ⟨⟨ψ, hψB⟩, hχ⟩, hpχ⟩,
    fun ⟨χ, ⟨⟨ψ, hψB⟩, hχ⟩, hpχ⟩ =>
      ⟨ψ, hψB, (hfeq ⟨ψ, hψB⟩).symm ▸ Set.mem_iUnion₂.mpr ⟨χ, hχ, hpχ⟩⟩⟩

/-- The binary relation $m_1 \to_M m_2$ on molecule complexes (`Obj(Mol)`). -/
def molArrow (m₁ m₂ : MolComplex) : Prop :=
  ∀ φ ∈ m₂.toSet, ∃ B ⊆ m₁.toSet, φ.1.extendedRegion = ⋃ ψ ∈ B, ψ.1.extendedRegion

/-- The binary relation $l_1 \to_L l_2$ on loop complexes (`Obj(Loop)`). -/
def loopArrow (l₁ l₂ : LoopComplex) : Prop :=
  ∀ φ ∈ l₂.toSet, ∃ B ⊆ l₁.toSet, φ.1.extendedRegion = ⋃ ψ ∈ B, ψ.1.extendedRegion

/-- The binary relation $s_1 \to s_2$ on region complexes (`Obj(Reg)`): $|s_1| \subseteq |s_2|$. -/
def regArrow (s₁ s₂ : RegComplex) : Prop := s₁.region ⊆ s₂.region

lemma molArrow_refl (m : MolComplex) : molArrow m m :=
  regionCoverRel_refl (fun φ : MolOnM0 => φ.1.extendedRegion) m.toSet

lemma molArrow_trans {m₁ m₂ m₃ : MolComplex}
    (h₁₂ : molArrow m₁ m₂) (h₂₃ : molArrow m₂ m₃) : molArrow m₁ m₃ :=
  regionCoverRel_trans (fun φ : MolOnM0 => φ.1.extendedRegion) h₁₂ h₂₃

lemma loopArrow_refl (l : LoopComplex) : loopArrow l l :=
  regionCoverRel_refl (fun φ : LoopOnM0 => φ.1.extendedRegion) l.toSet

lemma loopArrow_trans {l₁ l₂ l₃ : LoopComplex}
    (h₁₂ : loopArrow l₁ l₂) (h₂₃ : loopArrow l₂ l₃) : loopArrow l₁ l₃ :=
  regionCoverRel_trans (fun φ : LoopOnM0 => φ.1.extendedRegion) h₁₂ h₂₃

lemma regArrow_refl (s : RegComplex) : regArrow s s := Set.Subset.rfl

lemma regArrow_trans {s₁ s₂ s₃ : RegComplex}
    (h₁₂ : regArrow s₁ s₂) (h₂₃ : regArrow s₂ s₃) : regArrow s₁ s₃ := h₁₂.trans h₂₃

/-- Preorder on `MolComplex` via `molArrow` ($\to_M$), inducing the category $\mathbf{Mol}$. -/
instance instPreorderMolComplex : Preorder MolComplex where
  le := molArrow
  le_refl := molArrow_refl
  le_trans _ _ _ := molArrow_trans

/-- Preorder on `LoopComplex` via `loopArrow` ($\to_L$), inducing the category $\mathbf{Loop}$. -/
instance instPreorderLoopComplex : Preorder LoopComplex where
  le := loopArrow
  le_refl := loopArrow_refl
  le_trans _ _ _ := loopArrow_trans

/-- Preorder on `RegComplex` via `regArrow` ($\to$), inducing the category $\mathbf{Reg}$. -/
instance instPreorderRegComplex : Preorder RegComplex where
  le := regArrow
  le_refl := regArrow_refl
  le_trans _ _ _ := regArrow_trans

lemma molArrow_iff_le {m₁ m₂ : MolComplex} : molArrow m₁ m₂ ↔ m₁ ≤ m₂ := Iff.rfl
lemma loopArrow_iff_le {l₁ l₂ : LoopComplex} : loopArrow l₁ l₂ ↔ l₁ ≤ l₂ := Iff.rfl
lemma regArrow_iff_le {s₁ s₂ : RegComplex} : regArrow s₁ s₂ ↔ s₁ ≤ s₂ := Iff.rfl

lemma molArrow_iff_loopArrow {m₁ m₂ : MolComplex} :
    molArrow m₁ m₂ ↔ loopArrow m₁.toLoopComplex m₂.toLoopComplex := by
  constructor
  · rintro h _ ⟨φ₀, hφ₀, rfl⟩
    rcases h φ₀ hφ₀ with ⟨B, hB, hBeq⟩
    exact ⟨MolOnM0.toLoop '' B, Set.image_mono hB, by rw [Set.biUnion_image]; exact hBeq⟩
  · intro h φ hφ
    rcases h φ.toLoop ⟨φ, hφ, rfl⟩ with ⟨B, hB, hBeq⟩
    refine ⟨MolOnM0.toLoop ⁻¹' B, fun ψ hψ => ?_, ?_⟩
    · rcases hB hψ with ⟨χ, hχ, hχeq⟩
      have hEq : χ = ψ := Subtype.ext (congrArg (fun x : LoopOnM0 => x.1) hχeq)
      exact hEq ▸ hχ
    · rw [show φ.1.extendedRegion = φ.toLoop.1.extendedRegion from rfl, hBeq]
      ext p; simp only [Set.mem_iUnion, Set.mem_preimage, exists_prop]
      refine ⟨fun ⟨ψ, hψB, hp⟩ => ?_, fun ⟨ψ₀, hψ₀, hp⟩ => ⟨ψ₀.toLoop, hψ₀, hp⟩⟩
      rcases hB hψB with ⟨ψ₀, _, hψeq⟩
      exact ⟨ψ₀, hψeq ▸ hψB, by simpa [← hψeq, MolOnM0.toLoop] using hp⟩

/-- Arrows in $\mathbf{Mol}$ reverse region inclusion:
$m_1 \to_M m_2 \implies |m_2| \subseteq |m_1|$. -/
lemma molArrow_region_anti {m₁ m₂ : MolComplex} (h : molArrow m₁ m₂) :
    m₂.region ⊆ m₁.region := by
  intro p hp
  rcases Set.mem_iUnion₂.mp hp with ⟨φ, hφ, hpφ⟩
  rcases h φ hφ with ⟨B, hB, hBeq⟩
  rcases Set.mem_iUnion₂.mp (hBeq ▸ hpφ) with ⟨ψ, hψB, hpψ⟩
  exact Set.mem_iUnion₂.mpr ⟨ψ, hB hψB, hpψ⟩

/-- **Lemma `categories`** (Section 3.1.1): the five basic categorical properties of `MolComplex`,
`LoopComplex`, `RegComplex`, `hexTilingA`, `zeroMol`, `zeroLoop`, `hexTilingRegA`, and `zeroReg`. -/
lemma lemma_categories :
    (∀ m₁ m₂ : MolComplex, molArrow m₁ m₂ ↔ loopArrow m₁.toLoopComplex m₂.toLoopComplex) ∧
    (hexTilingA.toLoopComplex.region = hexTilingRegA.region ∧
      zeroMol.toLoopComplex = zeroLoop) ∧
    (∀ l : LoopComplex, loopArrow l zeroLoop) ∧
    (∀ m : MolComplex, molArrow m zeroMol) ∧
    (∀ s : RegComplex, regArrow zeroReg s ∧ regArrow s hexTilingRegA) := by
  refine ⟨fun _ _ => molArrow_iff_loopArrow,
    ⟨by simp [hexTilingRegA], by ext ψ; simp [zeroMol, zeroLoop, MolComplex.toLoopComplex]⟩,
    fun _ _ hφ => absurd hφ (Set.notMem_empty _),
    fun _ _ hφ => absurd hφ (Set.notMem_empty _), fun s => ⟨by simp [regArrow], fun p hp => ?_⟩⟩
  rw [hexTilingRegA, MolComplex.toRegComplex_region, hexTilingA_region_eq_fullMesh]
  rcases Set.mem_iUnion₂.mp hp with ⟨⟨R, S, rfl⟩, _, hpS⟩
  exact geomRegion_mono (Set.subset_univ S) hpS

/-! ### Section 3.1.2: Integral Molecules, Supports, and Defining Systems -/

/-- A molecule complex $m$ is integral (`INT(Mol)`) if $A \to_M m$. -/
def IsIntMol (m : MolComplex) : Prop := molArrow hexTilingA m

/-- A loop complex $l$ is integral (`INT(Loop)`) if $A \to_L l$. -/
def IsIntLoop (l : LoopComplex) : Prop := loopArrow hexTilingA.toLoopComplex l

/-- A region complex $s$ is integral (`INT(Reg)`) if $s = |m|$ for some integral `m`. -/
def IsIntReg (s : RegComplex) : Prop := ∃ m : MolComplex, IsIntMol m ∧ s = m.toRegComplex

/-- A single molecule $\varphi \in \mathrm{MOL}(M_0)$ is integral (`INT(Mol) ∩ MOL(M₀)`). -/
def IsSingleIntMol (φ : MolOnM0) : Prop := IsIntMol ⟨{φ}⟩

lemma isSingleIntMol_iff {φ : MolOnM0} :
    IsSingleIntMol φ ↔ ∃ B ⊆ hexTilingA.toSet,
      φ.1.extendedRegion = ⋃ h ∈ B, h.1.extendedRegion :=
  ⟨fun h => h φ (Set.mem_singleton φ), fun h _ hψ => (Set.mem_singleton_iff.mp hψ).symm ▸ h⟩

/-- Explicit hexagonal support $\mathrm{Supp}(m) \subseteq A$ of a molecule complex `m`. -/
def molSupport (m : MolComplex) : Set MolOnM0 :=
  { h ∈ hexTilingA.toSet | h.1.extendedSubmesh ⊆ m.submesh }

lemma molSupport_subset_hexTilingA (m : MolComplex) : molSupport m ⊆ hexTilingA.toSet :=
  fun _ h => h.1

lemma mem_molSupport_iff {m : MolComplex} {h : MolOnM0} :
    h ∈ molSupport m ↔ h ∈ hexTilingA.toSet ∧ h.1.extendedSubmesh ⊆ m.submesh := Iff.rfl

private lemma region_eq_biUnion_iff_submesh {m : MolComplex} {U : Set MolOnM0} :
    m.region = (⋃ h ∈ U, h.1.extendedRegion) ↔ m.submesh = ⋃ h ∈ U, h.1.extendedSubmesh := by
  have hU : (⋃ h ∈ U, h.1.extendedRegion) = geomRegion (⋃ h ∈ U, h.1.extendedSubmesh) :=
    MolComplex.region_eq_geomRegion ⟨U⟩
  rw [MolComplex.region_eq_geomRegion, hU, geomRegion_eq_iff]

private lemma eq_molSupport_of_biUnion_eq {m : MolComplex} {U : Set MolOnM0}
    (hUsub : U ⊆ hexTilingA.toSet) (hUeq : m.region = ⋃ h ∈ U, h.1.extendedRegion) :
    U = molSupport m := by
  rw [region_eq_biUnion_iff_submesh] at hUeq
  ext h; simp only [mem_molSupport_iff]
  refine ⟨fun hhU => ⟨hUsub hhU, ?_⟩, fun ⟨hhA, hhsub⟩ => ?_⟩
  · rw [hUeq]; exact Set.subset_biUnion_of_mem (u := fun x : MolOnM0 => x.1.extendedSubmesh) hhU
  · rcases h.1.nonempty with ⟨t, ht⟩
    have htext : t ∈ h.1.extendedSubmesh := subset_fillHoles _ ht
    rcases Set.mem_iUnion₂.mp (hUeq ▸ hhsub htext) with ⟨h', hh'U, hth'⟩
    by_cases heq : h = h'
    · exact heq ▸ hh'U
    · exact absurd hth' (Set.disjoint_left.mp
        (hexTilingA_disjoint_extendedSubmesh hhA (hUsub hh'U) heq) htext)

/-- Every integral molecule complex `m` admits a unique subset `U ⊆ A` with
$|m| = \bigcup_{h \in U} |h|$, namely `molSupport m`. -/
lemma existsUnique_support_of_isIntMol {m : MolComplex} (hm : IsIntMol m) :
    ∃! U : Set MolOnM0, U ⊆ hexTilingA.toSet ∧ m.region = ⋃ h ∈ U, h.1.extendedRegion := by
  classical
  choose f hfsub hfeq using fun φ : m.toSet => hm φ.1 φ.2
  have hU₀sub : (⋃ φ : m.toSet, f φ) ⊆ hexTilingA.toSet := Set.iUnion_subset hfsub
  have hU₀eq : m.region = ⋃ h ∈ ⋃ φ : m.toSet, f φ, h.1.extendedRegion := by
    ext p; simp only [MolComplex.region, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨φ, hφ, hpφ⟩ =>
        let ⟨h, hh, hph⟩ := Set.mem_iUnion₂.mp ((hfeq ⟨φ, hφ⟩) ▸ hpφ)
        ⟨h, ⟨⟨φ, hφ⟩, hh⟩, hph⟩,
      fun ⟨h, ⟨⟨φ, hφ⟩, hh⟩, hph⟩ =>
        ⟨φ, hφ, (hfeq ⟨φ, hφ⟩).symm ▸ Set.mem_iUnion₂.mpr ⟨h, hh, hph⟩⟩⟩
  have hU₀_eq := eq_molSupport_of_biUnion_eq hU₀sub hU₀eq
  exact ⟨molSupport m, ⟨molSupport_subset_hexTilingA m, hU₀_eq ▸ hU₀eq⟩,
    fun _ ⟨hUsub, hUeq⟩ => eq_molSupport_of_biUnion_eq hUsub hUeq⟩

lemma molSupport_region_eq {m : MolComplex} (hm : IsIntMol m) :
    m.region = ⋃ h ∈ molSupport m, h.1.extendedRegion := by
  rcases (existsUnique_support_of_isIntMol hm).exists with ⟨U, hUsub, hUeq⟩
  exact (eq_molSupport_of_biUnion_eq hUsub hUeq) ▸ hUeq

lemma molSupport_submesh_eq {m : MolComplex} (hm : IsIntMol m) :
    m.submesh = ⋃ h ∈ molSupport m, h.1.extendedSubmesh :=
  region_eq_biUnion_iff_submesh.mp (molSupport_region_eq hm)

lemma molSupport_mono {m₁ m₂ : MolComplex} (h : m₁.region ⊆ m₂.region) :
    molSupport m₁ ⊆ molSupport m₂ := fun _ ⟨h₀A, h₀sub⟩ =>
  ⟨h₀A, fun _ ht => barycenter_mem_geomRegion_iff.mp ((MolComplex.region_eq_geomRegion m₂) ▸
    h ((MolComplex.region_eq_geomRegion m₁).symm ▸ barycenter_mem_geomRegion_iff.mpr (h₀sub ht)))⟩

lemma molSupport_singleton_finite (φ : MolOnM0) : (molSupport ⟨{φ}⟩).Finite := by
  classical
  have hinj : Set.InjOn (fun h : MolOnM0 => h.1.nonempty.choose) (molSupport ⟨{φ}⟩) := by
    intro h₁ hh₁ h₂ hh₂ hchoose
    change h₁.1.nonempty.choose = h₂.1.nonempty.choose at hchoose
    by_contra hne
    have hm1 : h₁.1.nonempty.choose ∈ h₁.1.extendedSubmesh :=
      subset_fillHoles _ h₁.1.nonempty.choose_spec
    have hm2 : h₁.1.nonempty.choose ∈ h₂.1.extendedSubmesh := by
      rw [hchoose]; exact subset_fillHoles _ h₂.1.nonempty.choose_spec
    exact Set.disjoint_left.mp (hexTilingA_disjoint_extendedSubmesh hh₁.1 hh₂.1 hne) hm1 hm2
  have himg : (fun h : MolOnM0 => h.1.nonempty.choose) '' molSupport ⟨{φ}⟩ ⊆
      φ.1.extendedSubmesh := by
    rintro _ ⟨h, hh, rfl⟩
    exact (by simpa [MolComplex.singleton_submesh] using hh.2 :
      h.1.extendedSubmesh ⊆ φ.1.extendedSubmesh) (subset_fillHoles _ h.1.nonempty.choose_spec)
  exact (φ.2.2.subset himg).of_finite_image hinj

/-- The collection `INT(U)` of single integral molecules whose support is contained in `U ⊆ A`. -/
def intMolIn (U : Set MolOnM0) : Set MolOnM0 :=
  { φ : MolOnM0 | IsSingleIntMol φ ∧ molSupport ⟨{φ}⟩ ⊆ U }

/-- Remark (Section 3.1.2): every single integral molecule $\varphi$ lies in
$\mathrm{INT}(\mathrm{Supp}(\varphi))$. -/
lemma mem_intMolIn_self {φ : MolOnM0} (hφ : IsSingleIntMol φ) :
    φ ∈ intMolIn (molSupport ⟨{φ}⟩) := ⟨hφ, Set.Subset.rfl⟩

/-- The defining system of equations (`def_eq_for_int`) of a single integral molecule `lam`,
indexing the formal equations $y_\varphi = \sum_{h \in \mathrm{Supp}(\varphi)} x_h$. -/
def IntDefiningSystem (lam : MolOnM0) : Set (Set MolOnM0) :=
  { S | ∃ φ ∈ intMolIn (molSupport ⟨{lam}⟩), S = molSupport ⟨{φ}⟩ }

/-- A solution `(x, lam')` to the defining system of equations of a single integral molecule
`lam`. -/
def SatisfiesIntDefiningSystem (lam : MolOnM0)
    (x : molSupport ⟨{lam}⟩ → MolOnM0) (lam' : MolOnM0) : Prop :=
  (∀ h : molSupport ⟨{lam}⟩, x h ∈ hexTilingA.toSet) ∧
  Function.Injective x ∧
  (∀ φ ∈ intMolIn (molSupport ⟨{lam}⟩),
    ∃ y : MolOnM0, y.1.extendedRegion =
      ⋃ (h : molSupport ⟨{lam}⟩) (_ : h.1 ∈ molSupport ⟨{φ}⟩), (x h).1.extendedRegion) ∧
  lam'.1.extendedRegion = ⋃ h : molSupport ⟨{lam}⟩, (x h).1.extendedRegion

lemma satisfiesIntDefiningSystem_self {lam : MolOnM0} (hlam : IsSingleIntMol lam) :
    SatisfiesIntDefiningSystem lam Subtype.val lam := by
  refine ⟨fun h => h.2.1, Subtype.val_injective, fun φ hφ => ⟨φ, ?_⟩, ?_⟩
  · have hreg := molSupport_region_eq hφ.1
    rw [MolComplex.singleton_region] at hreg
    rw [hreg]; ext p; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨h, hhφ, hp⟩ => ⟨⟨h, hφ.2 hhφ⟩, hhφ, hp⟩, fun ⟨⟨h, _⟩, hhφ, hp⟩ => ⟨h, hhφ, hp⟩⟩
  · have hreg := molSupport_region_eq hlam
    rw [MolComplex.singleton_region] at hreg
    rw [hreg]; ext p; simp only [Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨h, hh, hp⟩ => ⟨⟨h, hh⟩, hp⟩, fun ⟨⟨h, hh⟩, hp⟩ => ⟨h, hh, hp⟩⟩

/-! ### Rigid Motions `RM(Obj(Mol))` (Section 3.1.3, Definition `def_RM`) -/

private lemma flatVertex_toSpace3_coords (w : FlatVertex) :
    w.toSpace3 = vec3 ((2 * (w.x : ℝ) - w.y) / 3)
      ((-(w.x : ℝ) + 2 * w.y) / 3) ((-(w.x : ℝ) - w.y) / 3) := by
  have h0 : (toGrid2 w.toSpace3).1 = w.x := congrArg Prod.fst (toGrid2_toSpace3 w)
  have h1 : (toGrid2 w.toSpace3).2 = w.y := congrArg Prod.snd (toGrid2_toSpace3 w)
  have hH : w.toSpace3 ∈ HyperplaneH := w.toSpace3_mem_H
  rw [toGrid2_apply] at h0 h1; rw [mem_hyperplaneH_iff] at hH
  apply space3_ext <;> simp only [vec3_zero, vec3_one, vec3_two] <;> linarith

/-- Exact squared Euclidean distance between two flat lattice vertices in
$H \subset \mathbb{R}^3$. -/
lemma dist_toSpace3_sq (u v : FlatVertex) :
    dist u.toSpace3 v.toSpace3 ^ 2 =
      (2 / 3 : ℝ) * (((v.x - u.x : ℤ) : ℝ) ^ 2 + ((v.y - u.y : ℤ) : ℝ) ^ 2 -
        ((v.x - u.x : ℤ) : ℝ) * ((v.y - u.y : ℤ) : ℝ)) := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_three,
    flatVertex_toSpace3_coords u, flatVertex_toSpace3_coords v]
  simp only [Real.dist_eq, sq_abs, vec3_zero, vec3_one, vec3_two]; push_cast; ring

/-- Mesh adjacency coincides with unit-edge distance $\sqrt{2/3}$ between lattice vertices
in $H$. -/
lemma isMeshEdge_iff_dist_sq {u v : FlatVertex} :
    IsMeshEdge u v ↔ dist u.toSpace3 v.toSpace3 ^ 2 = 2 / 3 := by
  rw [dist_toSpace3_sq, isMeshEdge_iff]
  set dx : ℤ := v.x - u.x; set dy : ℤ := v.y - u.y
  constructor
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      rw [h1, h2] <;> norm_num
  · intro h
    have hq_int : dx ^ 2 + dy ^ 2 - dx * dy = 1 := by
      exact_mod_cast (by linarith : (dx : ℝ) ^ 2 + (dy : ℝ) ^ 2 - (dx : ℝ) * (dy : ℝ) = 1)
    have hdx_bound : -1 ≤ dx ∧ dx ≤ 1 := by
      have hsq : 3 * dx ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * dy - dx)]
      constructor <;> nlinarith
    have hdy_bound : -1 ≤ dy ∧ dy ≤ 1 := by
      have hsq : 3 * dy ^ 2 ≤ 4 := by nlinarith [sq_nonneg (2 * dx - dy)]
      constructor <;> nlinarith
    have hdx_cases : dx = -1 ∨ dx = 0 ∨ dx = 1 := by omega
    have hdy_cases : dy = -1 ∨ dy = 0 ∨ dy = 1 := by omega
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    rcases hdx_cases with hdx | hdx | hdx <;> rcases hdy_cases with hdy | hdy | hdy <;>
      simp [hdx, hdy] at hq_int ⊢

/-- A rigid motion $\tau \in \mathrm{RM}(\mathrm{Obj}(\mathbf{Mol}))$: an ambient Euclidean affine
isometry of $\mathbb{R}^3$ preserving $H$ and the projected vertex lattice $\mathrm{Ver}(H_0)$. -/
structure RigidMotion where
  /-- Ambient Euclidean affine isometry $\tau : \mathbb{R}^3 \simeq \mathbb{R}^3$. -/
  iso : Space3 ≃ᵃⁱ[ℝ] Space3
  /-- $\tau$ preserves the hyperplane $H$. -/
  maps_H : ∀ p : Space3, p ∈ HyperplaneH ↔ iso p ∈ HyperplaneH
  /-- $\tau$ preserves the lattice vertex set $\mathrm{Ver}(H_0)$ bijectively. -/
  maps_vertices : Set.range FlatVertex.toSpace3 = iso '' Set.range FlatVertex.toSpace3

/-- Identity rigid motion on $H_0$. -/
noncomputable def RigidMotion.refl : RigidMotion where
  iso := AffineIsometryEquiv.refl ℝ Space3
  maps_H _ := Iff.rfl
  maps_vertices := by simp

/-- Inverse rigid motion $\tau^{-1}$. -/
noncomputable def RigidMotion.symm (τ : RigidMotion) : RigidMotion where
  iso := τ.iso.symm
  maps_H p := by simpa using (τ.maps_H (τ.iso.symm p)).symm
  maps_vertices := by
    ext p
    constructor
    · intro hp
      refine ⟨τ.iso p, ?_, τ.iso.symm_apply_apply p⟩
      rw [τ.maps_vertices]
      exact ⟨p, hp, rfl⟩
    · rintro ⟨q, hq, rfl⟩
      rw [τ.maps_vertices] at hq
      rcases hq with ⟨r, hr, rfl⟩
      simpa using hr

/-- Composition $\tau_2 \circ \tau_1$ of rigid motions. -/
noncomputable def RigidMotion.trans (τ₁ τ₂ : RigidMotion) : RigidMotion where
  iso := τ₁.iso.trans τ₂.iso
  maps_H p := (τ₁.maps_H p).trans (τ₂.maps_H (τ₁.iso p))
  maps_vertices := by
    calc Set.range FlatVertex.toSpace3
        = τ₂.iso '' Set.range FlatVertex.toSpace3 := τ₂.maps_vertices
      _ = τ₂.iso '' (τ₁.iso '' Set.range FlatVertex.toSpace3) := by rw [← τ₁.maps_vertices]
      _ = (τ₁.iso.trans τ₂.iso) '' Set.range FlatVertex.toSpace3 := by rw [← Set.image_comp]; rfl

private lemma neg_toSpace3 (v : FlatVertex) :
    -v.toSpace3 = (⟨-v.x, -v.y⟩ : FlatVertex).toSpace3 := by
  rw [flatVertex_toSpace3_coords v, flatVertex_toSpace3_coords ⟨-v.x, -v.y⟩]
  apply space3_ext <;> simp only [PiLp.neg_apply, vec3_zero, vec3_one, vec3_two, Int.cast_neg] <;>
    ring

/-- Concrete nontrivial rigid motion: $180^\circ$ rotation $p \mapsto -p$ in
$H \subset \mathbb{R}^3$. -/
noncomputable def RigidMotion.neg : RigidMotion where
  iso := (LinearIsometryEquiv.neg ℝ : Space3 ≃ₗᵢ[ℝ] Space3).toAffineIsometryEquiv
  maps_H p := by
    have hneg : ((LinearIsometryEquiv.neg ℝ : Space3 ≃ₗᵢ[ℝ] Space3).toAffineIsometryEquiv) p =
        -p := rfl
    rw [hneg, mem_hyperplaneH_iff, mem_hyperplaneH_iff]
    simp only [PiLp.neg_apply]
    constructor <;> intro h <;> linarith
  maps_vertices := by
    ext p
    have hneg : ∀ q : Space3,
        ((LinearIsometryEquiv.neg ℝ : Space3 ≃ₗᵢ[ℝ] Space3).toAffineIsometryEquiv) q = -q :=
      fun _ => rfl
    simp only [Set.mem_image, Set.mem_range, hneg]
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨-v.toSpace3, ⟨⟨-v.x, -v.y⟩, (neg_toSpace3 v).symm⟩, neg_neg _⟩
    · rintro ⟨_, ⟨v, rfl⟩, rfl⟩
      exact ⟨⟨-v.x, -v.y⟩, (neg_toSpace3 v).symm⟩

lemma RigidMotion.neg_ne_refl : RigidMotion.neg ≠ RigidMotion.refl := by
  intro h
  have h1 := congrArg (fun τ : RigidMotion => (toGrid2 (τ.iso (⟨1, 0⟩ : FlatVertex).toSpace3)).1) h
  have hneg : RigidMotion.neg.iso (⟨1, 0⟩ : FlatVertex).toSpace3 =
      -(⟨1, 0⟩ : FlatVertex).toSpace3 := rfl
  have hrefl : RigidMotion.refl.iso (⟨1, 0⟩ : FlatVertex).toSpace3 =
      (⟨1, 0⟩ : FlatVertex).toSpace3 := rfl
  rw [hneg, hrefl, neg_toSpace3, toGrid2_toSpace3, toGrid2_toSpace3] at h1
  norm_num at h1

lemma RigidMotion.exists_vertex_image (τ : RigidMotion) (v : FlatVertex) :
    ∃ w : FlatVertex, τ.iso v.toSpace3 = w.toSpace3 := by
  have hmem : τ.iso v.toSpace3 ∈ Set.range FlatVertex.toSpace3 :=
    τ.maps_vertices.symm ▸ ⟨v.toSpace3, ⟨v, rfl⟩, rfl⟩
  rcases hmem with ⟨w, hw⟩; exact ⟨w, hw.symm⟩

/-- Induced bijection `FlatVertex ≃ FlatVertex` of a rigid motion `τ`. -/
noncomputable def RigidMotion.onVertex (τ : RigidMotion) : FlatVertex ≃ FlatVertex where
  toFun v := (τ.exists_vertex_image v).choose
  invFun v := (τ.symm.exists_vertex_image v).choose
  left_inv v := by
    apply FlatVertex.toSpace3_injective
    have h1 := (τ.exists_vertex_image v).choose_spec
    have h2 := (τ.symm.exists_vertex_image (τ.exists_vertex_image v).choose).choose_spec
    change (τ.symm.exists_vertex_image (τ.exists_vertex_image v).choose).choose.toSpace3 = _
    rw [← h2]; change τ.iso.symm _ = _; rw [← h1]; simp
  right_inv v := by
    apply FlatVertex.toSpace3_injective
    have h1 := (τ.symm.exists_vertex_image v).choose_spec
    have h2 := (τ.exists_vertex_image (τ.symm.exists_vertex_image v).choose).choose_spec
    rw [← h2, ← h1]; change τ.iso (τ.iso.symm v.toSpace3) = _; simp

lemma RigidMotion.onVertex_toSpace3 (τ : RigidMotion) (v : FlatVertex) :
    (τ.onVertex v).toSpace3 = τ.iso v.toSpace3 := (τ.exists_vertex_image v).choose_spec.symm

lemma RigidMotion.onVertex_symm (τ : RigidMotion) : τ.onVertex.symm = τ.symm.onVertex := by
  apply Equiv.ext; intro v
  apply FlatVertex.toSpace3_injective
  have h1 : τ.iso (τ.onVertex.symm v).toSpace3 = v.toSpace3 := by
    rw [← τ.onVertex_toSpace3, Equiv.apply_symm_apply]
  rw [τ.symm.onVertex_toSpace3]
  change (τ.onVertex.symm v).toSpace3 = τ.iso.symm v.toSpace3
  rw [← h1]; simp

lemma RigidMotion.isMeshEdge_onVertex_iff (τ : RigidMotion) {u v : FlatVertex} :
    IsMeshEdge (τ.onVertex u) (τ.onVertex v) ↔ IsMeshEdge u v := by
  rw [isMeshEdge_iff_dist_sq, isMeshEdge_iff_dist_sq, τ.onVertex_toSpace3, τ.onVertex_toSpace3,
    τ.iso.dist_map]

/-- Induced bijection `FlatEdge ≃ FlatEdge` of a rigid motion `τ`. -/
noncomputable def RigidMotion.onEdge (τ : RigidMotion) : FlatEdge ≃ FlatEdge where
  toFun e := ⟨e.pair.map τ.onVertex, by
    rcases e with ⟨⟨u, v⟩, huv⟩
    exact Sym2.fromRel_prop.mpr ((τ.isMeshEdge_onVertex_iff).mpr (Sym2.fromRel_prop.mp huv))⟩
  invFun e := ⟨e.pair.map τ.onVertex.symm, by
    rcases e with ⟨⟨u, v⟩, huv⟩
    rw [Sym2.fromRel_prop] at huv
    exact Sym2.fromRel_prop.mpr (by
      rw [τ.onVertex_symm]; exact (τ.symm.isMeshEdge_onVertex_iff).mpr huv)⟩
  left_inv e := by
    apply FlatEdge.ext
    change (e.pair.map τ.onVertex).map τ.onVertex.symm = e.pair
    rw [Sym2.map_map]
    have hcomp : τ.onVertex.symm ∘ τ.onVertex = id := funext τ.onVertex.symm_apply_apply
    rw [hcomp, Sym2.map_id]; rfl
  right_inv e := by
    apply FlatEdge.ext
    change (e.pair.map τ.onVertex.symm).map τ.onVertex = e.pair
    rw [Sym2.map_map]
    have hcomp : τ.onVertex ∘ τ.onVertex.symm = id := funext τ.onVertex.apply_symm_apply
    rw [hcomp, Sym2.map_id]; rfl

lemma RigidMotion.onEdge_vertexSet (τ : RigidMotion) (e : FlatEdge) :
    (τ.onEdge e).vertexSet = e.vertexSet.image τ.onVertex := by
  rcases e with ⟨⟨u, v⟩, _⟩
  change (Sym2.map τ.onVertex s(u, v)).toFinset = (s(u, v)).toFinset.image τ.onVertex
  simp [Sym2.toFinset_mk_eq]

private lemma exists_flatTriangle_of_pairwise_edges {a b c : FlatVertex}
    (hab : IsMeshEdge a b) (hbc : IsMeshEdge b c) (hca : IsMeshEdge c a) :
    ∃ t : FlatTriangle, t.vertexSet = {a, b, c} := by
  rw [isMeshEdge_iff] at hab hbc hca
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hab hbc hca
  rcases a with ⟨ax, ay⟩; rcases b with ⟨bx, by'⟩; rcases c with ⟨cx, cy⟩
  simp only at hab hbc hca
  rcases hab with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases hca with ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ | ⟨h3, h4⟩ <;>
    (try omega)
  · refine ⟨⟨ax, ay - 1, false⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax, ay, true⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax - 1, ay, true⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax - 1, ay - 1, false⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax - 1, ay, true⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax, ay, false⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax, ay - 1, false⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax - 1, ay - 1, true⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax, ay, true⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax, ay, false⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax - 1, ay - 1, false⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, Bool.false_eq_true, ↓reduceIte,
      Finset.mem_insert, Finset.mem_singleton, FlatVertex.ext_iff]; omega
  · refine ⟨⟨ax - 1, ay - 1, true⟩, ?_⟩
    ext v; simp only [FlatTriangle.mem_vertexSet_iff, ↓reduceIte, Finset.mem_insert,
      Finset.mem_singleton, FlatVertex.ext_iff]; omega

lemma RigidMotion.exists_triangle_image (τ : RigidMotion) (t : FlatTriangle) :
    ∃ t' : FlatTriangle, t'.vertexSet = t.vertexSet.image τ.onVertex := by
  have h01 : IsMeshEdge (t.vertices 0) (t.vertices 1) := by
    rcases t with ⟨x, y, (_ | _)⟩ <;> simp [isMeshEdge_iff]
  have h12 : IsMeshEdge (t.vertices 1) (t.vertices 2) := by
    rcases t with ⟨x, y, (_ | _)⟩ <;> simp [isMeshEdge_iff]
  have h20 : IsMeshEdge (t.vertices 2) (t.vertices 0) := by
    rcases t with ⟨x, y, (_ | _)⟩ <;> simp [isMeshEdge_iff]
  rcases exists_flatTriangle_of_pairwise_edges ((τ.isMeshEdge_onVertex_iff).mpr h01)
      ((τ.isMeshEdge_onVertex_iff).mpr h12) ((τ.isMeshEdge_onVertex_iff).mpr h20) with ⟨t', ht'⟩
  exact ⟨t', by rw [ht', FlatTriangle.vertexSet_def]; simp [Finset.image_insert]⟩

/-- Induced bijection `FlatTriangle ≃ FlatTriangle` of a rigid motion `τ`. -/
noncomputable def RigidMotion.onTriangle (τ : RigidMotion) : FlatTriangle ≃ FlatTriangle where
  toFun t := (τ.exists_triangle_image t).choose
  invFun t := (τ.symm.exists_triangle_image t).choose
  left_inv t := by
    apply FlatTriangle.vertexSet_inj
    rw [(τ.symm.exists_triangle_image _).choose_spec, (τ.exists_triangle_image t).choose_spec,
      Finset.image_image]
    ext v; simp [← τ.onVertex_symm]
  right_inv t := by
    apply FlatTriangle.vertexSet_inj
    rw [(τ.exists_triangle_image _).choose_spec, (τ.symm.exists_triangle_image t).choose_spec,
      Finset.image_image]
    ext v; simp [← τ.onVertex_symm]

lemma RigidMotion.onTriangle_vertexSet (τ : RigidMotion) (t : FlatTriangle) :
    (τ.onTriangle t).vertexSet = t.vertexSet.image τ.onVertex :=
  (τ.exists_triangle_image t).choose_spec

lemma RigidMotion.onTriangle_edges (τ : RigidMotion) (t : FlatTriangle) :
    (τ.onTriangle t).edges = t.edges.image τ.onEdge := by
  ext e; simp only [Finset.mem_image]
  constructor
  · intro he
    refine ⟨τ.onEdge.symm e, ?_, τ.onEdge.apply_symm_apply e⟩
    rw [FlatTriangle.mem_edges_iff] at he ⊢
    intro v hv
    have hmem : τ.onVertex v ∈ (τ.onTriangle t).vertexSet :=
      he (by rw [show e = τ.onEdge (τ.onEdge.symm e) from (τ.onEdge.apply_symm_apply e).symm,
        τ.onEdge_vertexSet]; exact Finset.mem_image_of_mem _ hv)
    rcases Finset.mem_image.mp (τ.onTriangle_vertexSet t ▸ hmem) with ⟨w, hw, hwv⟩
    exact (τ.onVertex.injective hwv) ▸ hw
  · rintro ⟨e₀, he₀, rfl⟩
    rw [FlatTriangle.mem_edges_iff, τ.onEdge_vertexSet, τ.onTriangle_vertexSet]
    exact Finset.image_subset_image (FlatTriangle.mem_edges_iff.mp he₀)

lemma RigidMotion.mem_onTriangle_edges_iff (τ : RigidMotion) {t : FlatTriangle} {e : FlatEdge} :
    τ.onEdge e ∈ (τ.onTriangle t).edges ↔ e ∈ t.edges := by
  rw [τ.onTriangle_edges, Finset.mem_image]
  exact ⟨fun ⟨_, he', heq⟩ => (τ.onEdge.injective heq) ▸ he', fun h => ⟨e, h, rfl⟩⟩

lemma RigidMotion.dualAdj_onTriangle_iff (τ : RigidMotion) {t₁ t₂ : FlatTriangle} :
    dualGraph.Adj (τ.onTriangle t₁) (τ.onTriangle t₂) ↔ dualGraph.Adj t₁ t₂ := by
  simp only [dualAdj_iff, ne_eq, τ.onTriangle.injective.eq_iff]
  exact ⟨fun ⟨hne, e, h1, h2⟩ => ⟨hne, τ.onEdge.symm e,
      (τ.mem_onTriangle_edges_iff).mp (by simpa using h1),
      (τ.mem_onTriangle_edges_iff).mp (by simpa using h2)⟩,
    fun ⟨hne, e, h1, h2⟩ => ⟨hne, τ.onEdge e,
      (τ.mem_onTriangle_edges_iff).mpr h1, (τ.mem_onTriangle_edges_iff).mpr h2⟩⟩

lemma RigidMotion.onTriangle_geom (τ : RigidMotion) (t : FlatTriangle) :
    (τ.onTriangle t).geom = τ.iso '' t.geom := by
  change convexHull ℝ (FlatVertex.toSpace3 '' ((τ.onTriangle t).vertexSet : Set FlatVertex)) =
    τ.iso '' convexHull ℝ (FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex))
  have himg := AffineMap.image_convexHull (f := τ.iso.toAffineMap)
    (s := FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex))
  change τ.iso '' convexHull ℝ (FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex)) =
    convexHull ℝ (τ.iso '' (FlatVertex.toSpace3 '' (t.vertexSet : Set FlatVertex))) at himg
  rw [himg]; congr 1
  rw [τ.onTriangle_vertexSet, Finset.coe_image]; ext p; simp only [Set.mem_image, Finset.mem_coe]
  constructor
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨v.toSpace3, ⟨v, hv, rfl⟩, (τ.onVertex_toSpace3 v).symm⟩
  · rintro ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨τ.onVertex v, ⟨v, hv, rfl⟩, τ.onVertex_toSpace3 v⟩

/-- Induced bijection `Submesh ≃ Submesh` of a rigid motion `τ`. -/
noncomputable def RigidMotion.onSubmesh (τ : RigidMotion) : Submesh ≃ Submesh where
  toFun S := τ.onTriangle '' S
  invFun S := τ.onTriangle.symm '' S
  left_inv S := by simp [Set.image_image]
  right_inv S := by simp [Set.image_image]

lemma RigidMotion.mem_onSubmesh_iff (τ : RigidMotion) {S : Submesh} {t : FlatTriangle} :
    τ.onTriangle t ∈ τ.onSubmesh S ↔ t ∈ S := τ.onTriangle.injective.mem_set_image

lemma RigidMotion.onSubmesh_geomRegion (τ : RigidMotion) (S : Submesh) :
    geomRegion (τ.onSubmesh S) = τ.iso '' geomRegion S := by
  rw [geomRegion_def, geomRegion_def, Set.image_iUnion₂]
  ext p; simp only [Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, hp⟩ => ⟨t, ht, τ.onTriangle_geom t ▸ hp⟩,
    fun ⟨t, ht, hp⟩ => ⟨τ.onTriangle t, ⟨t, ht, rfl⟩, (τ.onTriangle_geom t).symm ▸ hp⟩⟩

lemma RigidMotion.onSubmesh_edgeSet (τ : RigidMotion) (S : Submesh) :
    edgeSet (τ.onSubmesh S) = τ.onEdge '' edgeSet S := by
  ext e; simp only [mem_edgeSet_iff, Set.mem_image]
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, he⟩
    exact ⟨τ.onEdge.symm e, ⟨t, ht, (τ.mem_onTriangle_edges_iff).mp (by simpa using he)⟩,
      τ.onEdge.apply_symm_apply e⟩
  · rintro ⟨e₀, ⟨t, ht, he₀⟩, rfl⟩
    exact ⟨τ.onTriangle t, ⟨t, ht, rfl⟩, (τ.mem_onTriangle_edges_iff).mpr he₀⟩

lemma RigidMotion.onSubmesh_boundaryEdges (τ : RigidMotion) (S : Submesh) :
    boundaryEdges (τ.onSubmesh S) = τ.onEdge '' boundaryEdges S := by
  ext e; simp only [mem_boundaryEdges_iff, τ.onSubmesh_edgeSet, Set.mem_image]
  exact ⟨fun ⟨⟨e₀, he₀, h⟩, t', ht'not, he'⟩ => h ▸ ⟨e₀, ⟨he₀, τ.onTriangle.symm t',
      fun hmem => ht'not ⟨τ.onTriangle.symm t', hmem, τ.onTriangle.apply_symm_apply t'⟩,
      (τ.mem_onTriangle_edges_iff).mp (by simpa [h] using he')⟩, rfl⟩,
    fun ⟨e₀, ⟨he₀, t, htnot, het⟩, h⟩ => h ▸ ⟨⟨e₀, he₀, rfl⟩, τ.onTriangle t,
      fun hmem => htnot ((τ.mem_onSubmesh_iff).mp hmem), (τ.mem_onTriangle_edges_iff).mpr het⟩⟩

lemma RigidMotion.onSubmesh_compl (τ : RigidMotion) (S : Submesh) :
    (τ.onSubmesh S)ᶜ = τ.onSubmesh Sᶜ := by
  ext t; change t ∉ τ.onTriangle '' S ↔ t ∈ τ.onTriangle '' Sᶜ
  exact ⟨fun h => ⟨τ.onTriangle.symm t,
      fun hmem => h ⟨τ.onTriangle.symm t, hmem, τ.onTriangle.apply_symm_apply t⟩,
      τ.onTriangle.apply_symm_apply t⟩,
    fun ⟨_, ht₀, heq⟩ hmem => ht₀ ((τ.mem_onSubmesh_iff).mp (heq ▸ hmem))⟩

lemma RigidMotion.dualReachableIn_onSubmesh (τ : RigidMotion) {S : Submesh}
    {t₁ t₂ : FlatTriangle} :
    dualReachableIn (τ.onSubmesh S) (τ.onTriangle t₁) (τ.onTriangle t₂) ↔
      dualReachableIn S t₁ t₂ := by
  constructor
  · intro h
    have hgen : ∀ x y, dualReachableIn (τ.onSubmesh S) x y →
        dualReachableIn S (τ.onTriangle.symm x) (τ.onTriangle.symm y) := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | @tail _ _ _ hbc ih =>
        exact Relation.ReflTransGen.tail ih
          ⟨(τ.mem_onSubmesh_iff).mp (by simpa using hbc.1),
            (τ.mem_onSubmesh_iff).mp (by simpa using hbc.2.1),
            (τ.dualAdj_onTriangle_iff).mp (by simpa using hbc.2.2)⟩
    simpa using hgen _ _ h
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail _ _ _ hbc ih =>
      exact Relation.ReflTransGen.tail ih
        ⟨(τ.mem_onSubmesh_iff).mpr hbc.1, (τ.mem_onSubmesh_iff).mpr hbc.2.1,
          (τ.dualAdj_onTriangle_iff).mpr hbc.2.2⟩

lemma RigidMotion.dualCompIn_onSubmesh (τ : RigidMotion) (S : Submesh) (t : FlatTriangle) :
    dualCompIn (τ.onSubmesh S) (τ.onTriangle t) = τ.onSubmesh (dualCompIn S t) := by
  ext x
  obtain ⟨y, rfl⟩ : ∃ y, τ.onTriangle y = x :=
    ⟨τ.onTriangle.symm x, τ.onTriangle.apply_symm_apply x⟩
  change (τ.onTriangle y ∈ τ.onSubmesh S ∧
      dualReachableIn (τ.onSubmesh S) (τ.onTriangle t) (τ.onTriangle y)) ↔
    τ.onTriangle y ∈ τ.onSubmesh (dualCompIn S t)
  rw [τ.mem_onSubmesh_iff, τ.mem_onSubmesh_iff, τ.dualReachableIn_onSubmesh]; rfl

lemma RigidMotion.holesOf_onSubmesh (τ : RigidMotion) (S : Submesh) :
    holesOf (τ.onSubmesh S) = τ.onSubmesh '' holesOf S := by
  ext U
  constructor
  · rintro ⟨hUfin, t, ht, rfl⟩
    rw [τ.onSubmesh_compl] at hUfin ht ⊢
    obtain ⟨t₀, rfl⟩ : ∃ t₀, τ.onTriangle t₀ = t :=
      ⟨τ.onTriangle.symm t, τ.onTriangle.apply_symm_apply t⟩
    rw [τ.dualCompIn_onSubmesh] at hUfin ⊢
    exact ⟨dualCompIn Sᶜ t₀,
      ⟨hUfin.of_finite_image τ.onTriangle.injective.injOn, t₀, (τ.mem_onSubmesh_iff).mp ht, rfl⟩,
      rfl⟩
  · rintro ⟨V, ⟨hVfin, t₀, ht₀, rfl⟩, rfl⟩
    exact ⟨hVfin.image τ.onTriangle, τ.onTriangle t₀,
      by rw [τ.onSubmesh_compl]; exact (τ.mem_onSubmesh_iff).mpr ht₀,
      by rw [τ.onSubmesh_compl, τ.dualCompIn_onSubmesh]⟩

lemma RigidMotion.fillHoles_onSubmesh (τ : RigidMotion) (S : Submesh) :
    fillHoles (τ.onSubmesh S) = τ.onSubmesh (fillHoles S) := by
  change τ.onSubmesh S ∪ (⋃ U ∈ holesOf (τ.onSubmesh S), U) =
    τ.onTriangle '' (S ∪ ⋃ V ∈ holesOf S, V)
  rw [τ.holesOf_onSubmesh, Set.biUnion_image, Set.image_union, Set.image_iUnion₂]; rfl

private lemma RigidMotion.symm_onTriangle (τ : RigidMotion) :
    τ.symm.onTriangle = τ.onTriangle.symm := by
  apply Equiv.ext; intro t; apply FlatTriangle.vertexSet_inj
  have heq : (τ.onTriangle.symm t).vertexSet.image τ.onVertex = t.vertexSet := by
    rw [← τ.onTriangle_vertexSet, Equiv.apply_symm_apply]
  rw [τ.symm.onTriangle_vertexSet, ← heq, Finset.image_image]
  ext v; simp [← τ.onVertex_symm]

private lemma RigidMotion.symm_onEdge (τ : RigidMotion) : τ.symm.onEdge = τ.onEdge.symm := by
  apply Equiv.ext; intro e; apply FlatEdge.ext_vertexSet
  have heq : (τ.onEdge.symm e).vertexSet.image τ.onVertex = e.vertexSet := by
    rw [← τ.onEdge_vertexSet, Equiv.apply_symm_apply]
  rw [τ.symm.onEdge_vertexSet, ← heq, Finset.image_image]
  ext v; simp [← τ.onVertex_symm]

/-- Map a trajectory on $M_0$ forward by a rigid motion `τ`. -/
noncomputable def RigidMotion.mapTrajectory (τ : RigidMotion) (ψ : Trajectory fullMesh) :
    Trajectory fullMesh where
  tris := τ.onSubmesh ψ.tris
  tris_subset := Set.subset_univ _
  nonempty := ψ.nonempty.image τ.onTriangle
  normalEdges := τ.onEdge '' ψ.normalEdges
  normalEdges_subset := by rw [τ.onSubmesh_edgeSet]; exact Set.image_mono ψ.normalEdges_subset
  connected := by
    rintro _ ⟨t₁, ht₁, rfl⟩ _ ⟨t₂, ht₂, rfl⟩
    have hreach := ψ.connected t₁ ht₁ t₂ ht₂
    clear ht₁ ht₂
    induction hreach with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      rcases hbc with ⟨hb, hc, hne, e, hbe, hce, hnot⟩
      exact Relation.ReflTransGen.tail ih
        ⟨⟨b, hb, rfl⟩, ⟨c, hc, rfl⟩, τ.onTriangle.injective.ne hne, τ.onEdge e,
          (τ.mem_onTriangle_edges_iff).mpr hbe, (τ.mem_onTriangle_edges_iff).mpr hce,
          fun hmem => hnot ((τ.onEdge.injective.mem_set_image).mp hmem)⟩

/-- Induced bijection `Trajectory fullMesh ≃ Trajectory fullMesh` of a rigid motion `τ`. -/
noncomputable def RigidMotion.onTrajectory (τ : RigidMotion) :
    Trajectory fullMesh ≃ Trajectory fullMesh where
  toFun := τ.mapTrajectory
  invFun := τ.symm.mapTrajectory
  left_inv ψ := Trajectory.ext
    (by change τ.symm.onTriangle '' (τ.onTriangle '' ψ.tris) = ψ.tris
        rw [τ.symm_onTriangle, Set.image_image]; simp)
    (by change τ.symm.onEdge '' (τ.onEdge '' ψ.normalEdges) = ψ.normalEdges
        rw [τ.symm_onEdge, Set.image_image]; simp)
  right_inv ψ := Trajectory.ext
    (by change τ.onTriangle '' (τ.symm.onTriangle '' ψ.tris) = ψ.tris
        rw [τ.symm_onTriangle, Set.image_image]; simp)
    (by change τ.onEdge '' (τ.symm.onEdge '' ψ.normalEdges) = ψ.normalEdges
        rw [τ.symm_onEdge, Set.image_image]; simp)

lemma RigidMotion.onTrajectory_extendedSubmesh (τ : RigidMotion) (ψ : Trajectory fullMesh) :
    (τ.onTrajectory ψ).extendedSubmesh = τ.onSubmesh ψ.extendedSubmesh :=
  τ.fillHoles_onSubmesh ψ.tris

lemma RigidMotion.onTrajectory_extendedRegion (τ : RigidMotion) (ψ : Trajectory fullMesh) :
    (τ.onTrajectory ψ).extendedRegion = τ.iso '' ψ.extendedRegion := by
  change geomRegion (τ.onTrajectory ψ).extendedSubmesh = τ.iso '' geomRegion ψ.extendedSubmesh
  rw [τ.onTrajectory_extendedSubmesh, τ.onSubmesh_geomRegion]

lemma RigidMotion.onTrajectory_isLoop (τ : RigidMotion) {ψ : Trajectory fullMesh}
    (hψ : ψ.IsLoop) : (τ.onTrajectory ψ).IsLoop := by
  refine ⟨hψ.1.image τ.onTriangle, fun _ ⟨t, ht, h⟩ => ?_, fun e he => ?_⟩
  · subst h
    rcases hψ.2.1 t ht with ⟨e₀, ⟨he₀t, he₀N⟩, huniq⟩
    exact ⟨τ.onEdge e₀, ⟨(τ.mem_onTriangle_edges_iff).mpr he₀t, ⟨e₀, he₀N, rfl⟩⟩,
      fun _ ⟨het, ⟨e', he'N, h'⟩⟩ => h' ▸ congrArg τ.onEdge
        (huniq e' ⟨(τ.mem_onTriangle_edges_iff).mp (h' ▸ het), he'N⟩)⟩
  · change e ∈ boundaryEdges (τ.onSubmesh ψ.tris) at he
    rw [τ.onSubmesh_boundaryEdges] at he
    rcases he with ⟨e₀, he₀, rfl⟩; exact ⟨e₀, hψ.2.2 e₀ he₀, rfl⟩

lemma RigidMotion.onSubmesh_isLoopDecomposable (τ : RigidMotion) {U : Submesh}
    (hU : IsLoopDecomposable fullMesh U) : IsLoopDecomposable fullMesh (τ.onSubmesh U) := by
  rcases hU with ⟨_, k, hk, ψ, hloop, hdisj, hUeq⟩
  refine ⟨Set.subset_univ _, k, hk, fun i => τ.onTrajectory (ψ i),
    fun i => τ.onTrajectory_isLoop (hloop i),
    fun i j hij => Set.disjoint_image_of_injective τ.onTriangle.injective (hdisj hij), ?_⟩
  change τ.onTriangle '' U = ⋃ i, τ.onTriangle '' (ψ i).tris
  rw [hUeq, Set.image_iUnion]

lemma RigidMotion.onTrajectory_isMolecule (τ : RigidMotion) {ψ : Trajectory fullMesh}
    (hψ : ψ.IsMolecule) : (τ.onTrajectory ψ).IsMolecule := by
  refine ⟨⟨τ.onTrajectory_isLoop hψ.1.1, fun U hU => ?_⟩, ?_⟩
  · change U ∈ holesOf (τ.onSubmesh ψ.tris) at hU
    rw [τ.holesOf_onSubmesh] at hU
    rcases hU with ⟨V, hV, rfl⟩; exact τ.onSubmesh_isLoopDecomposable (hψ.1.2 V hV)
  · rw [τ.onTrajectory_extendedSubmesh]; exact hψ.2.image τ.onTriangle

/-- Induced bijection `MolOnM0 ≃ MolOnM0` of a rigid motion `τ`. -/
noncomputable def RigidMotion.onMol (τ : RigidMotion) : MolOnM0 ≃ MolOnM0 where
  toFun φ := ⟨τ.onTrajectory φ.1, τ.onTrajectory_isMolecule φ.2⟩
  invFun φ := ⟨τ.symm.onTrajectory φ.1, τ.symm.onTrajectory_isMolecule φ.2⟩
  left_inv φ := Subtype.ext (τ.onTrajectory.left_inv φ.1)
  right_inv φ := Subtype.ext (τ.onTrajectory.right_inv φ.1)

/-- Induced bijection `MolComplex ≃ MolComplex` of a rigid motion `τ`. -/
noncomputable def RigidMotion.onMolComplex (τ : RigidMotion) : MolComplex ≃ MolComplex where
  toFun m := ⟨τ.onMol '' m.toSet⟩
  invFun m := ⟨τ.onMol.symm '' m.toSet⟩
  left_inv m := MolComplex.ext (by simp [Set.image_image])
  right_inv m := MolComplex.ext (by simp [Set.image_image])

lemma RigidMotion.onMol_extendedRegion (τ : RigidMotion) (φ : MolOnM0) :
    (τ.onMol φ).1.extendedRegion = τ.iso '' φ.1.extendedRegion :=
  τ.onTrajectory_extendedRegion φ.1

/-- **Claim 1** (Section 3.1.2, unproved in the paper): the defining system of equations of a
single integral molecule `lam` uniquely determines its shape modulo rigid motions. -/
def Claim1_IntDefiningSystemUnique : Prop :=
  ∀ (lam : MolOnM0), IsSingleIntMol lam →
    ∀ (x : molSupport ⟨{lam}⟩ → MolOnM0) (lam' : MolOnM0),
      SatisfiesIntDefiningSystem lam x lam' →
      ∃ τ : RigidMotion, lam'.1.extendedRegion = τ.iso '' lam.1.extendedRegion

/-! ### Section 3.1.3: Partitions, Integral Closures, Rational Molecules, and Spectra -/

/-- A molecule complex `P` is a partition of `m` (`P ∈ Part(m)`) if $P \to_M m$ and $|P| = |m|$. -/
def IsPartition (P m : MolComplex) : Prop := molArrow P m ∧ P.region = m.region

/-- The set `Part(m)` of all partitions of a molecule complex `m`. -/
def Part (m : MolComplex) : Set MolComplex := { P : MolComplex | IsPartition P m }

/-- Remark (Section 3.1.3): if $P \in \mathrm{Part}(m)$ and $P \to_M m'$, then
$|m'| \subseteq |m|$. -/
lemma region_subset_of_mem_part_arrow {P m m' : MolComplex}
    (hP : P ∈ Part m) (harr : molArrow P m') : m'.region ⊆ m.region :=
  (molArrow_region_anti harr).trans hP.2.subset

/-- The set `Part(lam, m)` of partitions of `lam` consistent with `m`. -/
def PartConsistent (lam m : MolComplex) : Set MolComplex := { P ∈ Part lam | molArrow P m }

/-- Consequence of Definition `Part(λ, m)`: $\mathrm{Part}(\lambda, m) \neq \emptyset \implies
|m| \subseteq |\lambda|$. -/
lemma region_subset_of_partConsistent_nonempty {lam m : MolComplex}
    (h : (PartConsistent lam m).Nonempty) : m.region ⊆ lam.region :=
  let ⟨_, hP, harr⟩ := h; region_subset_of_mem_part_arrow hP harr

/-- The integral closure `Cl(m)` of a molecule complex `m`. -/
def integralClosure (m : MolComplex) : Set MolOnM0 :=
  { φ : MolOnM0 | IsSingleIntMol φ ∧ (PartConsistent ⟨{φ}⟩ m).Nonempty }

/-- A molecule complex `m` is rational (`RAT(Mol)`) if `Cl(m)` is nonempty. -/
def IsRatMol (m : MolComplex) : Prop := (integralClosure m).Nonempty

/-- A loop complex `l` is rational (`RAT(Loop)`) if some single integral molecule has a loop
partition mapping to `l`. -/
def IsRatLoop (l : LoopComplex) : Prop :=
  ∃ φ : MolOnM0, IsSingleIntMol φ ∧
    ∃ P : LoopComplex, loopArrow P (MolComplex.mk {φ}).toLoopComplex ∧
      P.region = φ.1.extendedRegion ∧ loopArrow P l

/-- A region complex `s` is rational (`RAT(Reg)`) if $s = |m|$ for some rational `m`. -/
def IsRatReg (s : RegComplex) : Prop := ∃ m : MolComplex, IsRatMol m ∧ s = m.toRegComplex

/-- **Repaired Lemma `INT_RAT_Obj`** (Section 3.1.3): every single integral molecule is rational
(as a singleton molecule complex). -/
lemma intSingleMol_subset_ratMol (φ : MolOnM0) (hφ : IsSingleIntMol φ) : IsRatMol ⟨{φ}⟩ :=
  ⟨φ, hφ, ⟨⟨{φ}⟩, ⟨molArrow_refl _, rfl⟩, molArrow_refl _⟩⟩

/-- **Claim 2** (Section 3.1.3, literal statement `RAT(Mol) = Obj(Mol)`). -/
def Claim2_RatEqObj : Prop := ∀ m : MolComplex, IsRatMol m

/-- **Claim 2 (finite single-molecule form)**: every single molecule $\varphi \in \mathrm{MOL}(M_0)$
is rational. -/
def Claim2_FiniteSingleMol : Prop := ∀ φ : MolOnM0, IsRatMol ⟨{φ}⟩

/-- Literal minimal integral closure from Section 3.1.3: $|\lambda'| \subseteq |\lambda| \implies
\lambda' = \lambda$. -/
def IsMinimalClosureLiteral (m : MolComplex) (φ : MolOnM0) : Prop :=
  φ ∈ integralClosure m ∧
    ∀ φ' ∈ integralClosure m, φ'.1.extendedRegion ⊆ φ.1.extendedRegion → φ' = φ

/-- Literal spectrum `Spec(m)` using trajectory-equality minimality. -/
def SpecLiteral (m : MolComplex) : Set MolOnM0 := { φ : MolOnM0 | IsMinimalClosureLiteral m φ }

/-- Region-minimal integral closure: $|\lambda'| \subseteq |\lambda| \implies
|\lambda'| = |\lambda|$. -/
def IsMinimalClosure (m : MolComplex) (φ : MolOnM0) : Prop :=
  φ ∈ integralClosure m ∧
    ∀ φ' ∈ integralClosure m, φ'.1.extendedRegion ⊆ φ.1.extendedRegion →
      φ'.1.extendedRegion = φ.1.extendedRegion

/-- The spectrum `Spec(m)` of region-minimal integral closures of `m`. -/
def Spec (m : MolComplex) : Set MolOnM0 := { φ : MolOnM0 | IsMinimalClosure m φ }

lemma specLiteral_subset_spec (m : MolComplex) : SpecLiteral m ⊆ Spec m :=
  fun _ h => ⟨h.1, fun φ' hφ' hsub => congrArg (fun ψ : MolOnM0 => ψ.1.extendedRegion)
    (h.2 φ' hφ' hsub)⟩

/-- **Repaired Lemma 4** (Section 3.1.3): for any `m` and any `κ ∈ Cl(m)`, there exist
`φ ∈ Spec m` and an integral molecule complex `b` with `molArrow ⟨insert φ b.toSet⟩ ⟨{κ}⟩` and
$|\kappa| = |\varphi| \cup |b|$. -/
lemma exists_spec_add_int_of_mem_cl {m : MolComplex} {κ : MolOnM0}
    (hκ : κ ∈ integralClosure m) :
    ∃ φ ∈ Spec m, ∃ b : MolComplex, IsIntMol b ∧
      molArrow ⟨insert φ b.toSet⟩ ⟨{κ}⟩ ∧
      κ.1.extendedRegion = φ.1.extendedRegion ∪ b.region := by
  have hex_min : ∀ n : ℕ, ∀ ψ : MolOnM0, ψ ∈ integralClosure m →
      ψ.1.extendedSubmesh.ncard = n →
      ∃ φ ∈ Spec m, φ.1.extendedRegion ⊆ ψ.1.extendedRegion := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro ψ hψ hcard
      by_cases hmin : IsMinimalClosure m ψ
      · exact ⟨ψ, hmin, Set.Subset.rfl⟩
      · have hnot : ¬ ∀ φ' ∈ integralClosure m,
            φ'.1.extendedRegion ⊆ ψ.1.extendedRegion →
            φ'.1.extendedRegion = ψ.1.extendedRegion := fun hall => hmin ⟨hψ, hall⟩
        push Not at hnot
        rcases hnot with ⟨φ', hφ', hsub, hne⟩
        have hsub_mesh : φ'.1.extendedSubmesh ⊆ ψ.1.extendedSubmesh := fun t ht =>
          barycenter_mem_geomRegion_iff.mp (hsub (barycenter_mem_geomRegion_iff.mpr ht))
        have hssub : φ'.1.extendedSubmesh ⊂ ψ.1.extendedSubmesh :=
          LE.le.ssubset_of_ne hsub_mesh (fun h => hne (congrArg geomRegion h))
        have hlt : φ'.1.extendedSubmesh.ncard < n := hcard ▸ Set.ncard_lt_ncard hssub ψ.2.2
        rcases ih φ'.1.extendedSubmesh.ncard hlt φ' hφ' rfl with ⟨φ, hφspec, hφsub⟩
        exact ⟨φ, hφspec, hφsub.trans hsub⟩
  rcases hex_min κ.1.extendedSubmesh.ncard κ hκ rfl with ⟨φ, hφspec, hφsub⟩
  let b : MolComplex := ⟨molSupport ⟨{κ}⟩ \ molSupport ⟨{φ}⟩⟩
  have hb_int : IsIntMol b := fun h hh => ⟨{h}, Set.singleton_subset_iff.mpr hh.1.1, by simp⟩
  have hsupp_sub : molSupport ⟨{φ}⟩ ⊆ molSupport ⟨{κ}⟩ :=
    molSupport_mono (by simpa [MolComplex.singleton_region] using hφsub)
  have hreg : κ.1.extendedRegion = φ.1.extendedRegion ∪ b.region := by
    have hκreg := molSupport_region_eq hκ.1
    have hφreg := molSupport_region_eq hφspec.1.1
    rw [MolComplex.singleton_region] at hκreg hφreg
    rw [hκreg, hφreg]; ext p
    simp only [b, MolComplex.region, Set.mem_union, Set.mem_iUnion, Set.mem_sdiff, exists_prop]
    exact ⟨fun ⟨h, hhκ, hp⟩ => by
        by_cases hhφ : h ∈ molSupport ⟨{φ}⟩
        · exact Or.inl ⟨h, hhφ, hp⟩
        · exact Or.inr ⟨h, ⟨hhκ, hhφ⟩, hp⟩,
      fun h => h.elim (fun ⟨h, hhφ, hp⟩ => ⟨h, hsupp_sub hhφ, hp⟩)
        (fun ⟨h, ⟨hhκ, _⟩, hp⟩ => ⟨h, hhκ, hp⟩)⟩
  refine ⟨φ, hφspec, b, hb_int, ?_, hreg⟩
  intro ψ hψ
  rw [Set.mem_singleton_iff.mp hψ]
  refine ⟨insert φ b.toSet, Set.Subset.rfl, ?_⟩
  simpa [MolComplex.region, Set.biUnion_insert] using hreg

/-- Every rational molecule complex has a nonempty region-minimal spectrum `Spec(m)`. -/
lemma spec_nonempty_of_isRatMol {m : MolComplex} (hm : IsRatMol m) : (Spec m).Nonempty := by
  rcases hm with ⟨κ, hκ⟩
  rcases exists_spec_add_int_of_mem_cl hκ with ⟨φ, hφ, _⟩
  exact ⟨φ, hφ⟩

/-- A spectrum `Spec(m)` is monochromatic if any two minimal closures are rigid-motion images. -/
def IsMonochromaticSpec (m : MolComplex) : Prop :=
  ∀ φ₁ ∈ Spec m, ∀ φ₂ ∈ Spec m, ∃ τ : RigidMotion, τ.onMol φ₁ = φ₂

/-- Predicate for $\mathrm{Spec}(m) = \{\lambda\} \bmod \mathrm{RM}(\mathrm{Obj}(\mathbf{Mol}))$. -/
def SpecEqModRM (m : MolComplex) (lam : MolOnM0) : Prop :=
  lam ∈ Spec m ∧ IsMonochromaticSpec m

lemma specEqModRM_iff {m : MolComplex} {lam : MolOnM0} :
    SpecEqModRM m lam ↔ lam ∈ Spec m ∧ ∀ φ ∈ Spec m, ∃ τ : RigidMotion, τ.onMol lam = φ := by
  constructor
  · rintro ⟨hlam, hmono⟩; exact ⟨hlam, fun φ hφ => hmono lam hlam φ hφ⟩
  · rintro ⟨hlam, hall⟩
    refine ⟨hlam, fun φ₁ hφ₁ φ₂ hφ₂ => ?_⟩
    rcases hall φ₁ hφ₁ with ⟨τ₁, rfl⟩; rcases hall φ₂ hφ₂ with ⟨τ₂, rfl⟩
    have hv : ∀ v : FlatVertex,
        (τ₁.symm.trans τ₂).onVertex (τ₁.onVertex v) = τ₂.onVertex v := fun v => by
      apply FlatVertex.toSpace3_injective
      rw [(τ₁.symm.trans τ₂).onVertex_toSpace3, τ₁.onVertex_toSpace3, τ₂.onVertex_toSpace3]
      change τ₂.iso (τ₁.iso.symm (τ₁.iso v.toSpace3)) = τ₂.iso v.toSpace3; simp
    refine ⟨τ₁.symm.trans τ₂, Subtype.ext (Trajectory.ext ?_ ?_)⟩
    · change (τ₁.symm.trans τ₂).onTriangle '' (τ₁.onTriangle '' lam.1.tris) =
        τ₂.onTriangle '' lam.1.tris
      rw [Set.image_image]
      refine Set.image_congr fun x _ => FlatTriangle.vertexSet_inj ?_
      rw [(τ₁.symm.trans τ₂).onTriangle_vertexSet, τ₁.onTriangle_vertexSet,
        τ₂.onTriangle_vertexSet, Finset.image_image]
      exact Finset.image_congr fun v _ => hv v
    · change (τ₁.symm.trans τ₂).onEdge '' (τ₁.onEdge '' lam.1.normalEdges) =
        τ₂.onEdge '' lam.1.normalEdges
      rw [Set.image_image]
      refine Set.image_congr fun e _ => FlatEdge.ext_vertexSet ?_
      rw [(τ₁.symm.trans τ₂).onEdge_vertexSet, τ₁.onEdge_vertexSet,
        τ₂.onEdge_vertexSet, Finset.image_image]
      exact Finset.image_congr fun v _ => hv v

/-- The components `Comp(m)` of a molecule complex `m` (Remark, Section 3.1.3). -/
def Comp (m : MolComplex) : Set MolComplex := { c : MolComplex | molArrow m c }

/-! #### Rational Defining Systems (`def_shape1`–`def_shape4`, Section 3.1.3) -/

/-- A rational defining-equation datum associated to a single molecule `m` via a spectrum element
`lam ∈ Spec ⟨{m}⟩` and a consistent partition `P ∈ PartConsistent ⟨{lam}⟩ ⟨{m}⟩` containing `m`. -/
structure RatShapeEquation (m : MolOnM0) where
  /-- Ambient minimal integral closure $\lambda \in \mathrm{Spec}(m)$. -/
  lam : MolOnM0
  /-- Witness that $\lambda \in \mathrm{Spec}(m)$. -/
  lam_mem_spec : lam ∈ Spec ⟨{m}⟩
  /-- Partition $P \in \mathrm{Part}(\lambda, m)$ witnessing $m \in P$. -/
  part : MolComplex
  /-- Witness that $P \in \mathrm{Part}(\lambda, m)$. -/
  part_consistent : part ∈ PartConsistent ⟨{lam}⟩ ⟨{m}⟩
  /-- Witness that $m$ appears directly as a factor of $P$. -/
  mem_part : m ∈ part.toSet

/-- Complementary molecules $P \setminus \{m\}$ in a rational shape equation for `m`. -/
def RatShapeEquation.cofactors {m : MolOnM0} (eq : RatShapeEquation m) : Set MolOnM0 :=
  eq.part.toSet \ {m}

/-- The region identity $|\lambda| = |m| \cup \bigcup_{\varphi \in P \setminus \{m\}} |\varphi|$
underlying the formal quotient $|m| = |\lambda| / |\prod_{k \neq l} \varphi_k|$. -/
lemma RatShapeEquation.region_union {m : MolOnM0} (eq : RatShapeEquation m) :
    eq.lam.1.extendedRegion =
      m.1.extendedRegion ∪ ⋃ φ ∈ eq.cofactors, φ.1.extendedRegion := by
  have hreg : eq.part.region = eq.lam.1.extendedRegion := by
    simpa [MolComplex.singleton_region] using eq.part_consistent.1.2
  rw [← hreg]; ext p
  simp only [MolComplex.region, RatShapeEquation.cofactors, Set.mem_union, Set.mem_iUnion,
    Set.mem_sdiff, Set.mem_singleton_iff, exists_prop]
  exact ⟨fun ⟨φ, hφ, hp⟩ => by
      by_cases hφm : φ = m
      · exact Or.inl (hφm ▸ hp)
      · exact Or.inr ⟨φ, ⟨hφ, hφm⟩, hp⟩,
    fun h => h.elim (fun hp => ⟨m, eq.mem_part, hp⟩) (fun ⟨φ, ⟨hφ, _⟩, hp⟩ => ⟨φ, hφ, hp⟩)⟩

/-- **Case 1 (`def_shape1`)**: all factors of $P$ share the same spectrum $\mathrm{Spec}(m)$,
yielding the symmetric power equation $|x^{|P|}| = |\lambda|$. -/
def RatShapeCase1 {m : MolOnM0} (eq : RatShapeEquation m) : Prop :=
  ∀ φ ∈ eq.part.toSet, Spec ⟨{φ}⟩ = Spec ⟨{m}⟩

/-- **Case 2 (`def_shape2`)**: every cofactor $\varphi \in P \setminus \{m\}$ has a monochromatic
spectrum, yielding $|x| = |\lambda| / |\prod \lambda_\varphi|$. -/
def RatShapeCase2 {m : MolOnM0} (eq : RatShapeEquation m) : Prop :=
  ∀ φ ∈ eq.cofactors, (Spec ⟨{φ}⟩).Nonempty ∧ IsMonochromaticSpec ⟨{φ}⟩

/-- **Case 3 (`def_shape3`)**: $\mathrm{Spec}(m)$ is monochromatic, with equations indexed by
choices $\sigma \in \prod_{\varphi \in P \setminus \{m\}} \mathrm{Spec}(\varphi)$. -/
def RatShapeCase3 {m : MolOnM0} (eq : RatShapeEquation m) : Prop :=
  SpecEqModRM ⟨{m}⟩ eq.lam ∧
    ∃ choice : eq.cofactors → MolOnM0, ∀ φ : eq.cofactors, choice φ ∈ Spec ⟨{φ.1}⟩

/-- **Case 4 (`def_shape4`)**: general case — for each $\lambda \in \mathrm{Spec}(m)$ and each
choice $\sigma \in \prod_{\varphi \in P \setminus \{m\}} \mathrm{Spec}(\varphi)$, an equation
for $m$. -/
def RatShapeCase4 {m : MolOnM0} (eq : RatShapeEquation m)
    (choice : eq.cofactors → MolOnM0) : Prop :=
  ∀ φ : eq.cofactors, choice φ ∈ Spec ⟨{φ.1}⟩

lemma ratShapeCase2_implies_exists_case4 {m : MolOnM0} {eq : RatShapeEquation m}
    (h : RatShapeCase2 eq) :
    ∃ choice : eq.cofactors → MolOnM0, RatShapeCase4 eq choice := by
  classical
  exact ⟨fun φ => (h φ.1 φ.2).1.choose, fun φ => (h φ.1 φ.2).1.choose_spec⟩

lemma ratShapeCase3_implies_exists_case4 {m : MolOnM0} {eq : RatShapeEquation m}
    (h : RatShapeCase3 eq) :
    ∃ choice : eq.cofactors → MolOnM0, RatShapeCase4 eq choice := h.2

end Papers.arxiv_2608_29086
