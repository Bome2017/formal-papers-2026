module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerhard Schindl, "On convolved weight
   matrices and local solvability with controlled loss of regularity", arXiv:2607.28112,
   https://arxiv.org/abs/2607.28112. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_28112.UltradiffDefs
public import PaperLib.Analysis.Distribution.SmoothMap

/-!
# Locally Convex Ultradifferentiable Function Spaces on Open Subsets

Complex locally convex ultradifferentiable spaces `ℰ_{[W]}(U)`, `ℰ_{[Ω]}(U)`, `ℰ_{[m]}(U)`,
and `ℰ_{[ω]}(U)` on `SmoothMap U ℂ`, along with step-domination continuous inclusions and
matrix equivalence `ContinuousLinearEquiv`s.

## Main declarations

- `CompactUltraStep`, `compactUltraSeminorm`, `CompactUltraRoumieu`.
- `UltraSmoothBeurlingSpace`, `CompactUltraFamilyRoumieu`, `UltraSmoothRoumieuSpace`.
- `UltradiffRoumieuSpace`, `UltradiffBeurlingSpace`, `WeightFunMatrixRoumieuSpace`,
  `WeightFunMatrixBeurlingSpace`, `UltradiffSeqRoumieu`, `UltradiffSeqBeurling`,
  `BMTWeightRoumieuSpace`, `BMTWeightBeurlingSpace`.
- `hasContinuousInclusion_ultraSmoothRoumieu`, `hasContinuousInclusion_ultraSmoothBeurling`,
  `MatrixRoumieuLe1D.continuousInclusion`, `MatrixBeurlingLe1D.continuousInclusion`,
  `MatrixRoumieuEquiv1D.toCLE`, `MatrixBeurlingEquiv1D.toCLE`.

## Source correspondence & errata

- `Convolvedweights.tex`: Section 3.2.
- Errata: None.
-/

public section
namespace Papers.arxiv_2607_28112
open Filter Finset Function Metric Set TopologicalSpace WithSeminorms
open scoped ContDiff NNReal Topology

noncomputable section UltradiffSpacesImpl
variable {d : ℕ}

/-- Smoothness of `SmoothMap.extend` on compact subsets of `U`. -/
theorem smCD {U : Opens (Fin d → ℝ)} (K : Compacts U) (f : SmoothMap U ℂ) :
    ∀ x ∈ Subtype.val '' (K : Set U), ContDiffAt ℝ ∞ f.extend x :=
  fun _ ⟨y, _, hy⟩ ↦ hy ▸ f.contDiffAt_extend y.2
/-- `ℂ`-linear extension map `SmoothMap U ℂ →ₗ[ℂ] (Fin d → ℝ) → ℂ`. -/
abbrev smExtLM (U : Opens (Fin d → ℝ)) : SmoothMap U ℂ →ₗ[ℂ] ((Fin d → ℝ) → ℂ) :=
  ⟨⟨SmoothMap.extend, SmoothMap.extend_add⟩, SmoothMap.extend_smul⟩
/-- Compact-stage step submodule of `SmoothMap U ℂ` for weight `w` on `K`. -/
abbrev smStepSub (U : Opens (Fin d → ℝ)) (K : Compacts U) (w : ℕ → ℝ) :
    Submodule ℂ (SmoothMap U ℂ) :=
  { carrier := {f | HasUltraWeightBound w (Subtype.val '' (K : Set U)) f.extend},
    zero_mem' := by dsimp only [Set.mem_ofPred_eq]; rw [SmoothMap.extend_zero]; exact .zero w _,
    add_mem' := fun {f g} hf hg ↦ by
      dsimp only [Set.mem_ofPred_eq]; rw [SmoothMap.extend_add]
      exact hf.add (smCD K f) (smCD K g) hg,
    smul_mem' := fun c {f} hf ↦ by
      dsimp only [Set.mem_ofPred_eq]; rw [SmoothMap.extend_smul]; exact hf.smul (smCD K f) c }
/-- Beurling ultradifferentiable submodule of `SmoothMap U ℂ`. -/
abbrev smBeurlSub (U : Opens (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) : Submodule ℂ (SmoothMap U ℂ) :=
  { carrier := {f | ∀ (K : Compacts U), ∀ {ι : ℝ}, 0 < ι → ∀ {h : ℝ}, 0 < h →
      HasUltraWeightBound (Φ ι h) (Subtype.val '' (K : Set U)) f.extend},
    zero_mem' := fun _ _ _ _ _ ↦ by rw [SmoothMap.extend_zero]; exact .zero _ _,
    add_mem' := fun {f g} hf hg K _ hι _ hh ↦ by
      rw [SmoothMap.extend_add]; exact (hf K hι hh).add (smCD K f) (smCD K g) (hg K hι hh),
    smul_mem' := fun c {f} hf K _ hι _ hh ↦ by
      rw [SmoothMap.extend_smul]; exact (hf K hι hh).smul (smCD K f) c }
/-- Roumieu ultradifferentiable submodule of `SmoothMap U ℂ`. -/
abbrev smRoumSub (U : Opens (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) : Submodule ℂ (SmoothMap U ℂ) :=
  { carrier := {f | ∀ K : Compacts U, f ∈ ⨆ p : PosParam2, smStepSub U K (Φ p.1.1 p.2.1)},
    zero_mem' := fun _ ↦ Submodule.zero_mem _,
    add_mem' := fun hf hg K ↦ Submodule.add_mem _ (hf K) (hg K),
    smul_mem' := fun c _ hf K ↦ Submodule.smul_mem _ c (hf K) }
/-- Compact-stage seminormed space of smooth maps on `U` with `HasUltraWeightBound w` on `K`. -/
abbrev CompactUltraStep (U : Opens (Fin d → ℝ)) (K : Compacts U) (w : ℕ → ℝ) :=
  UltraSubspace (UltraSubspace.WeightStepTag (UltraSubspace.subSeminorm (smStepSub U K w)
    (smExtLM U) w (Subtype.val '' (K : Set U)) (fun f _ ↦ smCD K f) fun _ hf ↦ hf) True)
    (smStepSub U K w)
/-- Weighted seminorm on `CompactUltraStep U K w`. -/
def compactUltraSeminorm (U : Opens (Fin d → ℝ)) (K : Compacts U) (w : ℕ → ℝ) :
    Seminorm ℂ (CompactUltraStep U K w) := UltraSubspace.stepSeminorm
theorem compactUltraSeminorm_def (U : Opens (Fin d → ℝ)) (K : Compacts U) (w : ℕ → ℝ) :
    compactUltraSeminorm U K w = UltraSubspace.stepSeminorm := by rfl
@[simp, grind =] theorem compactUltraSeminorm_apply (U : Opens (Fin d → ℝ)) (K : Compacts U)
    (w : ℕ → ℝ) (f : CompactUltraStep U K w) : compactUltraSeminorm U K w f =
      ultraWeightNorm w (Subtype.val '' (K : Set U)) f.val.extend := by rfl

/-- General two-parameter Beurling ultradifferentiable space `ℰ_{(Φ)}(U)` on `SmoothMap U ℂ`. -/
abbrev UltraSmoothBeurlingSpace (U : Opens (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) :=
  UltraSubspace (UltraSubspace.SeminormFamilyTag (fun p : Compacts U × PosParam2 ↦
    UltraSubspace.subSeminorm (smBeurlSub U Φ) (smExtLM U) (Φ p.2.1.1 p.2.2.1)
      (Subtype.val '' (p.1 : Set U)) (fun f _ ↦ smCD p.1 f)
      fun _ hf ↦ hf p.1 p.2.1.2 p.2.2.2) True) (smBeurlSub U Φ)
/-- Indexed family of Beurling seminorms on `UltraSmoothBeurlingSpace U Φ`. -/
def UltraSmoothBeurlingSpace.seminormFamily (U : Opens (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) :
    SeminormFamily ℂ (UltraSmoothBeurlingSpace U Φ) (Compacts U × PosParam2) :=
  UltraSubspace.famSeminorms
theorem UltraSmoothBeurlingSpace.seminormFamily_def (U : Opens (Fin d → ℝ))
    (Φ : ℝ → ℝ → ℕ → ℝ) : seminormFamily U Φ = UltraSubspace.famSeminorms := by rfl
@[simp, grind =] theorem UltraSmoothBeurlingSpace.seminormFamily_apply (U : Opens (Fin d → ℝ))
    (Φ : ℝ → ℝ → ℕ → ℝ) (p : Compacts U × PosParam2) (f : UltraSmoothBeurlingSpace U Φ) :
    seminormFamily U Φ p f =
      ultraWeightNorm (Φ p.2.1.1 p.2.2.1) (Subtype.val '' (p.1 : Set U)) f.val.extend := by rfl
theorem UltraSmoothBeurlingSpace.withSeminorms {U : Opens (Fin d → ℝ)} {Φ : ℝ → ℝ → ℕ → ℝ} :
    WithSeminorms (seminormFamily U Φ) := UltraSubspace.famWithSeminorms

/-- Compact-stage inductive space `ℰ_{\{Φ\}}(K)` on `SmoothMap U ℂ`. -/
abbrev CompactUltraFamilyRoumieu (U : Opens (Fin d → ℝ)) (K : Compacts U) (Φ : ℝ → ℝ → ℕ → ℝ) :=
  UltraFinalSpace (fun p : PosParam2 ↦ UltraSubspace.WeightStepTag
    (UltraSubspace.subSeminorm (smStepSub U K (Φ p.1.1 p.2.1)) (smExtLM U) (Φ p.1.1 p.2.1)
      (Subtype.val '' (K : Set U)) (fun f _ ↦ smCD K f) fun _ hf ↦ hf) True)
    (fun p : PosParam2 ↦ smStepSub U K (Φ p.1.1 p.2.1))
/-- General two-parameter Roumieu ultradifferentiable space `ℰ_{\{Φ\}}(U)`. -/
abbrev UltraSmoothRoumieuSpace (U : Opens (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) :=
  UltraSubspace (UltraSubspace.ProjTag (fun K ↦ CompactUltraFamilyRoumieu U K Φ) (smRoumSub U Φ)
    (fun K ↦ ⟨⟨fun f ↦ ⟨f.1, f.2 K⟩, fun _ _ ↦ rfl⟩, fun (_ : ℂ) _ ↦ rfl⟩)) (smRoumSub U Φ)
/-- Canonical continuous projection onto `CompactUltraFamilyRoumieu U K Φ`. -/
def UltraSmoothRoumieuSpace.toCompact {U : Opens (Fin d → ℝ)} {Φ : ℝ → ℝ → ℕ → ℝ}
    (K : Compacts U) : UltraSmoothRoumieuSpace U Φ →L[ℂ] CompactUltraFamilyRoumieu U K Φ :=
  ⟨UltraSubspace.projStepLM K, continuous_iInf_dom continuous_induced_dom⟩
theorem UltraSmoothRoumieuSpace.toCompact_def {U : Opens (Fin d → ℝ)} {Φ : ℝ → ℝ → ℕ → ℝ}
    (K : Compacts U) : toCompact (U := U) (Φ := Φ) K =
      ⟨UltraSubspace.projStepLM K, continuous_iInf_dom continuous_induced_dom⟩ := by rfl
@[simp, grind =] theorem UltraSmoothRoumieuSpace.toCompact_apply {U : Opens (Fin d → ℝ)}
    {Φ : ℝ → ℝ → ℕ → ℝ} (K : Compacts U) (f : UltraSmoothRoumieuSpace U Φ) :
    (toCompact K f : SmoothMap U ℂ) = f.val := by rfl
/-- Continuity into `UltraSmoothRoumieuSpace` is equivalent to compact-stage continuity. -/
theorem UltraSmoothRoumieuSpace.continuous_iff_comp_compact {U : Opens (Fin d → ℝ)}
    {Φ : ℝ → ℝ → ℕ → ℝ} {X : Type*} [TopologicalSpace X] (g : X → UltraSmoothRoumieuSpace U Φ) :
    Continuous g ↔ ∀ K : Compacts U, Continuous (toCompact K ∘ g) := by
  simp only [toCompact, ContinuousLinearMap.coe_mk', continuous_iInf_rng, continuous_induced_rng]

/-- Compact-stage Roumieu matrix space `ℰ_{\{W\}}(K)`. -/
abbrev CompactUltraRoumieu (U : Opens (Fin d → ℝ)) (K : Compacts U) (W : ℝ → ℕ → ℝ) :=
  CompactUltraFamilyRoumieu U K (fun ι h ↦ seqWeight (W ι) h)
/-- Roumieu matrix space `ℰ_{\{W\}}(U)`. -/
abbrev UltradiffRoumieuSpace (U : Opens (Fin d → ℝ)) (W : ℝ → ℕ → ℝ) :=
  UltraSmoothRoumieuSpace U (fun ι h ↦ seqWeight (W ι) h)
/-- Beurling matrix space `ℰ_{(W)}(U)`. -/
abbrev UltradiffBeurlingSpace (U : Opens (Fin d → ℝ)) (W : ℝ → ℕ → ℝ) :=
  UltraSmoothBeurlingSpace U (fun ι h ↦ seqWeight (W ι) h)
/-- Roumieu weight-function matrix space `ℰ_{\{Ω\}}(U)`. -/
abbrev WeightFunMatrixRoumieuSpace (U : Opens (Fin d → ℝ)) (Ω : ℝ → ℝ → ℝ) :=
  UltraSmoothRoumieuSpace U (fun ι ℓ ↦ bmtMatrixWeight (Ω ι) ℓ)
/-- Beurling weight-function matrix space `ℰ_{(Ω)}(U)`. -/
abbrev WeightFunMatrixBeurlingSpace (U : Opens (Fin d → ℝ)) (Ω : ℝ → ℝ → ℝ) :=
  UltraSmoothBeurlingSpace U (fun ι ℓ ↦ bmtMatrixWeight (Ω ι) ℓ)
/-- Single-sequence Roumieu space `ℰ_{\{m\}}(U)`. -/
abbrev UltradiffSeqRoumieu (U : Opens (Fin d → ℝ)) (m : ℕ → ℝ) :=
  UltradiffRoumieuSpace U (constMatrix1D m)
/-- Single-sequence Beurling space `ℰ_{(m)}(U)`. -/
abbrev UltradiffSeqBeurling (U : Opens (Fin d → ℝ)) (m : ℕ → ℝ) :=
  UltradiffBeurlingSpace U (constMatrix1D m)
/-- Single BMT-weight Roumieu space `ℰ_{\{ω\}}(U)`. -/
abbrev BMTWeightRoumieuSpace (U : Opens (Fin d → ℝ)) (wfn : ℝ → ℝ) :=
  WeightFunMatrixRoumieuSpace U (constWeightMatrix wfn)
/-- Single BMT-weight Beurling space `ℰ_{(ω)}(U)`. -/
abbrev BMTWeightBeurlingSpace (U : Opens (Fin d → ℝ)) (wfn : ℝ → ℝ) :=
  WeightFunMatrixBeurlingSpace U (constWeightMatrix wfn)

/-- General Roumieu step-domination inclusion for `UltraSmoothRoumieuSpace`. -/
theorem hasContinuousInclusion_ultraSmoothRoumieu {U : Opens (Fin d → ℝ)}
    {Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ} (hdom : StepDomRoumieu Φ₁ Φ₂) : HasContinuousInclusion
      (UltraSmoothRoumieuSpace U Φ₁) (UltraSmoothRoumieuSpace U Φ₂) (A := SmoothMap U ℂ) := by
  classical
  let mapK : ∀ K : Compacts U, ContinuousInclusion (CompactUltraFamilyRoumieu U K Φ₁)
      (CompactUltraFamilyRoumieu U K Φ₂) (A := SmoothMap U ℂ) :=
    fun K ↦ UltraFinalSpace.continuousInclusion fun p ↦ by
      rcases (stepDomRoumieu_iff.mp hdom) p.1.1 p.1.2 p.2.1 p.2.2 with
        ⟨ι₂, hι₂, h₂, hh₂, C, hC, hle⟩
      exact ⟨(⟨ι₂, hι₂⟩, ⟨h₂, hh₂⟩), LinearMap.mkContinuous ⟨⟨fun f ↦ ⟨f.val,
        f.mem.mono_weight hC hle⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ C
        fun f ↦ ultraWeightNorm_le_of_weight_le hC hle f.mem, fun _ ↦ rfl⟩
  refine hasContinuousInclusion_iff.mpr ⟨⟨
    { toFun := fun f ↦ ⟨f.val, fun K ↦ by
        let g : CompactUltraFamilyRoumieu U K Φ₁ := ⟨f.val, f.mem K⟩
        have heq : ((mapK K).toCLM g).val = f.val := (mapK K).coe_toCLM g
        exact heq ▸ ((mapK K).toCLM g).mem⟩,
      map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl, cont := ?_ }, fun _ ↦ rfl⟩⟩
  rw [UltraSmoothRoumieuSpace.continuous_iff_comp_compact]; intro K
  convert (mapK K).toCLM.continuous.comp (UltraSmoothRoumieuSpace.toCompact K).continuous using 1
  ext1 x
  exact UltraSubspace.ext ((mapK K).coe_toCLM (UltraSmoothRoumieuSpace.toCompact K x)).symm

/-- General Beurling step-domination inclusion for `UltraSmoothBeurlingSpace`. -/
theorem hasContinuousInclusion_ultraSmoothBeurling {U : Opens (Fin d → ℝ)}
    {Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ} (hdom : StepDomBeurling Φ₁ Φ₂) : HasContinuousInclusion
      (UltraSmoothBeurlingSpace U Φ₁) (UltraSmoothBeurlingSpace U Φ₂) (A := SmoothMap U ℂ) := by
  let L : UltraSmoothBeurlingSpace U Φ₁ →ₗ[ℂ] UltraSmoothBeurlingSpace U Φ₂ :=
    ⟨⟨fun f ↦ ⟨f.val, fun K _ hι₂ _ hh₂ ↦ by
        rcases (stepDomBeurling_iff.mp hdom) _ hι₂ _ hh₂ with ⟨ι₁, hι₁, h₁, hh₁, C, hC, hle⟩
        exact (f.mem K hι₁ hh₁).mono_weight hC hle⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine hasContinuousInclusion_iff.mpr ⟨⟨⟨L, WithSeminorms.continuous_of_isBounded
    UltraSmoothBeurlingSpace.withSeminorms UltraSmoothBeurlingSpace.withSeminorms L fun p ↦ ?_⟩,
    fun _ ↦ rfl⟩⟩
  rcases (stepDomBeurling_iff.mp hdom) p.2.1.1 p.2.1.2 p.2.2.1 p.2.2.2 with
    ⟨ι₁, hι₁, h₁, hh₁, C, hC, hle⟩
  let c : ℝ≥0 := ⟨C, hC⟩
  refine ⟨{(p.1, (⟨ι₁, hι₁⟩, ⟨h₁, hh₁⟩))}, c, Seminorm.le_def.mpr fun f ↦ ?_⟩
  simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul,
    UltraSmoothBeurlingSpace.seminormFamily_apply]
  exact ultraWeightNorm_le_of_weight_le hC hle (f.mem p.1 hι₁ hh₁)

/-- `MatrixRoumieuLe1D W V` yields a continuous inclusion `ℰ_{\{W\}}(U) →L[ℂ] ℰ_{\{V\}}(U)`. -/
def MatrixRoumieuLe1D.continuousInclusion {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixRoumieuLe1D W V) : ContinuousInclusion
      (UltradiffRoumieuSpace U W) (UltradiffRoumieuSpace U V) (A := SmoothMap U ℂ) :=
  Classical.choice (hasContinuousInclusion_iff.mp
    (hasContinuousInclusion_ultraSmoothRoumieu hWV.stepDom))
theorem MatrixRoumieuLe1D.continuousInclusion_def {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixRoumieuLe1D W V) : hWV.continuousInclusion (U := U) =
      Classical.choice (hasContinuousInclusion_iff.mp
        (hasContinuousInclusion_ultraSmoothRoumieu hWV.stepDom)) := by rfl
@[simp, grind =] theorem MatrixRoumieuLe1D.continuousInclusion_apply {U : Opens (Fin d → ℝ)}
    {W V : ℝ → ℕ → ℝ} (hWV : MatrixRoumieuLe1D W V) (f : UltradiffRoumieuSpace U W) :
    ((hWV.continuousInclusion.toCLM f : UltradiffRoumieuSpace U V) : SmoothMap U ℂ) = f.val :=
  hWV.continuousInclusion.coe_toCLM f
/-- `MatrixBeurlingLe1D W V` yields a continuous inclusion `ℰ_{(W)}(U) →L[ℂ] ℰ_{(V)}(U)`. -/
def MatrixBeurlingLe1D.continuousInclusion {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixBeurlingLe1D W V) : ContinuousInclusion
      (UltradiffBeurlingSpace U W) (UltradiffBeurlingSpace U V) (A := SmoothMap U ℂ) :=
  Classical.choice (hasContinuousInclusion_iff.mp
    (hasContinuousInclusion_ultraSmoothBeurling hWV.stepDom))
theorem MatrixBeurlingLe1D.continuousInclusion_def {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixBeurlingLe1D W V) : hWV.continuousInclusion (U := U) =
      Classical.choice (hasContinuousInclusion_iff.mp
        (hasContinuousInclusion_ultraSmoothBeurling hWV.stepDom)) := by rfl
@[simp, grind =] theorem MatrixBeurlingLe1D.continuousInclusion_apply {U : Opens (Fin d → ℝ)}
    {W V : ℝ → ℕ → ℝ} (hWV : MatrixBeurlingLe1D W V) (f : UltradiffBeurlingSpace U W) :
    ((hWV.continuousInclusion.toCLM f : UltradiffBeurlingSpace U V) : SmoothMap U ℂ) = f.val :=
  hWV.continuousInclusion.coe_toCLM f
/-- `MatrixRoumieuEquiv1D W V` yields `ℰ_{\{W\}}(U) ≃L[ℂ] ℰ_{\{V\}}(U)`. -/
def MatrixRoumieuEquiv1D.toCLE {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixRoumieuEquiv1D W V) :
    UltradiffRoumieuSpace U W ≃L[ℂ] UltradiffRoumieuSpace U V :=
  (hasContinuousInclusion_ultraSmoothRoumieu (matrixRoumieuEquiv1D_iff.mp hWV).1.stepDom).toCLE
    (hasContinuousInclusion_ultraSmoothRoumieu (matrixRoumieuEquiv1D_iff.mp hWV).2.stepDom)
    UltraSubspace.val_injective UltraSubspace.val_injective
theorem MatrixRoumieuEquiv1D.toCLE_def {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixRoumieuEquiv1D W V) : hWV.toCLE (U := U) =
      (hasContinuousInclusion_ultraSmoothRoumieu
        (matrixRoumieuEquiv1D_iff.mp hWV).1.stepDom).toCLE
        (hasContinuousInclusion_ultraSmoothRoumieu (matrixRoumieuEquiv1D_iff.mp hWV).2.stepDom)
        UltraSubspace.val_injective UltraSubspace.val_injective := by rfl
@[simp, grind =] theorem MatrixRoumieuEquiv1D.toCLE_apply {U : Opens (Fin d → ℝ)}
    {W V : ℝ → ℕ → ℝ} (hWV : MatrixRoumieuEquiv1D W V) (f : UltradiffRoumieuSpace U W) :
    ((hWV.toCLE f : UltradiffRoumieuSpace U V) : SmoothMap U ℂ) = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f
/-- `MatrixBeurlingEquiv1D W V` yields `ℰ_{(W)}(U) ≃L[ℂ] ℰ_{(V)}(U)`. -/
def MatrixBeurlingEquiv1D.toCLE {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixBeurlingEquiv1D W V) :
    UltradiffBeurlingSpace U W ≃L[ℂ] UltradiffBeurlingSpace U V :=
  (hasContinuousInclusion_ultraSmoothBeurling (matrixBeurlingEquiv1D_iff.mp hWV).1.stepDom).toCLE
    (hasContinuousInclusion_ultraSmoothBeurling (matrixBeurlingEquiv1D_iff.mp hWV).2.stepDom)
    UltraSubspace.val_injective UltraSubspace.val_injective
theorem MatrixBeurlingEquiv1D.toCLE_def {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixBeurlingEquiv1D W V) : hWV.toCLE (U := U) =
      (hasContinuousInclusion_ultraSmoothBeurling
        (matrixBeurlingEquiv1D_iff.mp hWV).1.stepDom).toCLE
        (hasContinuousInclusion_ultraSmoothBeurling (matrixBeurlingEquiv1D_iff.mp hWV).2.stepDom)
        UltraSubspace.val_injective UltraSubspace.val_injective := by rfl
@[simp, grind =] theorem MatrixBeurlingEquiv1D.toCLE_apply {U : Opens (Fin d → ℝ)}
    {W V : ℝ → ℕ → ℝ} (hWV : MatrixBeurlingEquiv1D W V) (f : UltradiffBeurlingSpace U W) :
    ((hWV.toCLE f : UltradiffBeurlingSpace U V) : SmoothMap U ℂ) = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f
end UltradiffSpacesImpl
end Papers.arxiv_2607_28112
