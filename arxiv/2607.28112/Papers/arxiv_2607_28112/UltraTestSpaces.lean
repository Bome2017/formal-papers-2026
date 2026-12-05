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
public import Mathlib.Analysis.Distribution.Distribution

/-!
# Ultradifferentiable Test Function Spaces and Ultradistributions

Complex locally convex test function spaces `𝒟_{[W]}(U)`, `𝒟_{[Ω]}(U)`, `𝒟_{[m]}(U)`,
`𝒟_{[ω]}(U)`, ultradistribution spaces `𝒟'_{[m]}(U)`, and global estimates `ℬ_{M,h}(ℝ^d)` on
`TestFunction U ℂ ⊤`.

## Main declarations

- `CompactInOpen`, `tfStepSub`, `tfFrechSub`, `UltraTestCompactStep`, `UltraTestCompactFrechet`.
- `UltraTestParamRoumieuSpace`, `UltraTestParamBeurlingSpace`, `UltraTestRoumieuSpace`,
  `UltraTestBeurlingSpace`, `UltraTestWeightRoumieuSpace`, `UltraTestWeightBeurlingSpace`,
  `UltraTestSeqRoumieu`, `UltraTestSeqBeurling`, `UltraTestBMTRoumieu`, `UltraTestBMTBeurling`.
- `ultraTestRoumieuToTestFunction`, `ultraTestBeurlingToTestFunction`,
  `hasContinuousInclusion_ultraTestRoumieu`, `hasContinuousInclusion_ultraTestBeurling`,
  `MatrixRoumieuLe1D.continuousInclusion_ultraTest`,
  `MatrixBeurlingLe1D.continuousInclusion_ultraTest`,
  `MatrixRoumieuEquiv1D.toCLE_ultraTest`, `MatrixBeurlingEquiv1D.toCLE_ultraTest`.
- `UltraDistributionSeqRoumieu`, `UltraDistributionSeqBeurling`, `IsGlobalUltraBound`,
  `UltraDistributionSeqRoumieu.ofFun`, `UltraDistributionSeqBeurling.ofFun`.

## Source correspondence & errata

- `Convolvedweights.tex`: Sections 3.2, 4.2, and 4.3.
- Errata: None.
-/

public section
namespace Papers.arxiv_2607_28112
open Filter Finset Function Metric Set TopologicalSpace WithSeminorms
open scoped ContDiff Distributions NNReal Topology

noncomputable section UltraTestSpacesImpl
variable {d : ℕ}

/-- Compact subsets of `Fin d → ℝ` contained in `U`. -/
abbrev CompactInOpen (U : Opens (Fin d → ℝ)) :=
  {K : Compacts (Fin d → ℝ) // (K : Set (Fin d → ℝ)) ⊆ U}
/-- `ℂ`-linear coercion `TestFunction U ℂ ⊤ →ₗ[ℂ] (Fin d → ℝ) → ℂ`. -/
abbrev tfCoeLM (U : Opens (Fin d → ℝ)) : TestFunction U ℂ ⊤ →ₗ[ℂ] ((Fin d → ℝ) → ℂ) :=
  ⟨⟨DFunLike.coe, fun _ _ ↦ by ext; simp⟩, fun _ _ ↦ by ext; simp⟩
/-- Compact-support test-function step submodule of `TestFunction U ℂ ⊤`. -/
abbrev tfStepSub (U : Opens (Fin d → ℝ)) (K : Compacts (Fin d → ℝ)) (w : ℕ → ℝ) :
    Submodule ℂ (TestFunction U ℂ ⊤) :=
  { carrier := {f | EqOn f 0 (K : Set (Fin d → ℝ))ᶜ ∧
      HasUltraWeightBound w (K : Set (Fin d → ℝ)) f},
    zero_mem' := ⟨fun _ _ ↦ rfl, .zero w _⟩,
    add_mem' := fun {f g} hf hg ↦ ⟨fun _ hx ↦ by simp [hf.1 hx, hg.1 hx],
      hf.2.add (fun _ _ ↦ f.contDiff.contDiffAt) (fun _ _ ↦ g.contDiff.contDiffAt) hg.2⟩,
    smul_mem' := fun c {f} hf ↦ ⟨fun _ hx ↦ by simp [hf.1 hx],
      hf.2.smul (fun _ _ ↦ f.contDiff.contDiffAt) c⟩ }
/-- Compact-support Fréchet test-function submodule of `TestFunction U ℂ ⊤`. -/
abbrev tfFrechSub (U : Opens (Fin d → ℝ)) (K : Compacts (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) :
    Submodule ℂ (TestFunction U ℂ ⊤) :=
  { carrier := {f | EqOn f 0 (K : Set (Fin d → ℝ))ᶜ ∧ ∀ {ι : ℝ}, 0 < ι → ∀ {h : ℝ}, 0 < h →
      HasUltraWeightBound (Φ ι h) (K : Set (Fin d → ℝ)) f},
    zero_mem' := ⟨fun _ _ ↦ rfl, fun {_} _ {_} _ ↦ .zero _ _⟩,
    add_mem' := fun {f g} hf hg ↦ ⟨fun _ hx ↦ by simp [hf.1 hx, hg.1 hx], fun {_} hι {_} hh ↦
      (hf.2 hι hh).add (fun _ _ ↦ f.contDiff.contDiffAt) (fun _ _ ↦ g.contDiff.contDiffAt)
        (hg.2 hι hh)⟩,
    smul_mem' := fun c {f} hf ↦ ⟨fun _ hx ↦ by simp [hf.1 hx], fun {_} hι {_} hh ↦
      (hf.2 hι hh).smul (fun _ _ ↦ f.contDiff.contDiffAt) c⟩ }
private lemma cdSupp_le {U : Opens (Fin d → ℝ)} {K : Compacts (Fin d → ℝ)} {w : ℕ → ℝ} (n : ℕ)
    (f : TestFunction U ℂ ⊤) (hsupp : EqOn f 0 (K : Set (Fin d → ℝ))ᶜ)
    (hb : HasUltraWeightBound w (K : Set (Fin d → ℝ)) f) :
    ContDiffMapSupportedIn.seminorm ℂ (Fin d → ℝ) ℂ ⊤ K n ⟨f, f.contDiff, hsupp⟩ ≤
      (d : ℝ) ^ n * max (w n) 0 * ultraWeightNorm w (K : Set (Fin d → ℝ)) f := by
  rw [ContDiffMapSupportedIn.seminorm_top_le_iff ℂ (mul_nonneg (mul_nonneg
    (pow_nonneg (Nat.cast_nonneg d) n) (le_max_right _ _)) (ultraWeightNorm_nonneg hb))]
  exact fun x hx ↦ norm_iteratedFDeriv_le_of_ultraWeightNorm hx f.contDiff.contDiffAt hb n
private abbrev toTestSuppLM {U : Opens (Fin d → ℝ)} {K : Compacts (Fin d → ℝ)} {Tag : Type*}
    {S : Submodule ℂ (TestFunction U ℂ ⊤)}
    (hsupp : ∀ f : UltraSubspace Tag S, EqOn f.val 0 (K : Set (Fin d → ℝ))ᶜ) :
    UltraSubspace Tag S →ₗ[ℂ] 𝓓_{K}(Fin d → ℝ, ℂ) :=
  ⟨⟨fun f ↦ ⟨f.val, f.val.contDiff, hsupp f⟩, fun _ _ ↦ by ext a; rfl⟩, fun _ _ ↦ by ext a; rfl⟩

/-- Compact-support step `𝒟_{w}(K)` inside `TestFunction U ℂ ⊤`. -/
abbrev UltraTestCompactStep (U : Opens (Fin d → ℝ)) (K : Compacts (Fin d → ℝ))
    (hK : (K : Set (Fin d → ℝ)) ⊆ U) (w : ℕ → ℝ) :=
  UltraSubspace (UltraSubspace.WeightStepTag (UltraSubspace.subSeminorm (tfStepSub U K w)
    (tfCoeLM U) w (K : Set (Fin d → ℝ)) (fun f _ _ _ ↦ f.contDiff.contDiffAt)
    fun _ hf ↦ hf.2) (hK = hK)) (tfStepSub U K w)
private theorem cont_step_toTF {U : Opens (Fin d → ℝ)} {K : Compacts (Fin d → ℝ)}
    {hK : (K : Set (Fin d → ℝ)) ⊆ U} {w : ℕ → ℝ} :
    Continuous (fun f : UltraTestCompactStep U K hK w ↦ f.val) := by
  let toSupp : UltraTestCompactStep U K hK w →ₗ[ℂ] 𝓓_{K}(Fin d → ℝ, ℂ) :=
    toTestSuppLM fun f ↦ f.mem.1
  convert ((TestFunction.ofSupportedInCLM ℂ hK).continuous.comp
    (WithSeminorms.continuous_normedSpace_dom _
      (ContDiffMapSupportedIn.withSeminorms ℂ (Fin d → ℝ) ℂ ⊤ K) toSupp fun n ↦
      ⟨⟨(d : ℝ) ^ n * max (w n) 0, by positivity⟩,
        fun f ↦ cdSupp_le n f.val f.mem.1 f.mem.2⟩)) using 1
  ext1 f; ext x; rfl

/-- Compact-support Fréchet step `𝒟_{(Φ)}(K)` inside `TestFunction U ℂ ⊤`. -/
abbrev UltraTestCompactFrechet (U : Opens (Fin d → ℝ)) (K : Compacts (Fin d → ℝ))
    (hK : (K : Set (Fin d → ℝ)) ⊆ U) (Φ : ℝ → ℝ → ℕ → ℝ) :=
  UltraSubspace (UltraSubspace.SeminormFamilyTag (fun p : PosParam2 ↦
    UltraSubspace.subSeminorm (tfFrechSub U K Φ) (tfCoeLM U) (Φ p.1.1 p.2.1)
      (K : Set (Fin d → ℝ)) (fun f _ _ _ ↦ f.contDiff.contDiffAt)
      fun _ hf ↦ hf.2 p.1.2 p.2.2) (hK = hK)) (tfFrechSub U K Φ)
/-- Indexed family of Fréchet test-function seminorms. -/
def UltraTestCompactFrechet.seminormFamily (U : Opens (Fin d → ℝ)) (K : Compacts (Fin d → ℝ))
    (hK : (K : Set (Fin d → ℝ)) ⊆ U) (Φ : ℝ → ℝ → ℕ → ℝ) :
    SeminormFamily ℂ (UltraTestCompactFrechet U K hK Φ) PosParam2 := UltraSubspace.famSeminorms
theorem UltraTestCompactFrechet.seminormFamily_def (U : Opens (Fin d → ℝ))
    (K : Compacts (Fin d → ℝ)) (hK : (K : Set (Fin d → ℝ)) ⊆ U) (Φ : ℝ → ℝ → ℕ → ℝ) :
    seminormFamily U K hK Φ = UltraSubspace.famSeminorms := by rfl
@[simp, grind =] theorem UltraTestCompactFrechet.seminormFamily_apply (U : Opens (Fin d → ℝ))
    (K : Compacts (Fin d → ℝ)) (hK : (K : Set (Fin d → ℝ)) ⊆ U) (Φ : ℝ → ℝ → ℕ → ℝ)
    (p : PosParam2) (f : UltraTestCompactFrechet U K hK Φ) :
    seminormFamily U K hK Φ p f =
      ultraWeightNorm (Φ p.1.1 p.2.1) (K : Set (Fin d → ℝ)) f.val := by rfl
theorem UltraTestCompactFrechet.withSeminorms {U : Opens (Fin d → ℝ)}
    {K : Compacts (Fin d → ℝ)} {hK : (K : Set (Fin d → ℝ)) ⊆ U} {Φ : ℝ → ℝ → ℕ → ℝ} :
    WithSeminorms (seminormFamily U K hK Φ) := UltraSubspace.famWithSeminorms
private theorem cont_frech_toTF {U : Opens (Fin d → ℝ)} {K : Compacts (Fin d → ℝ)}
    {hK : (K : Set (Fin d → ℝ)) ⊆ U} {Φ : ℝ → ℝ → ℕ → ℝ} :
    Continuous (fun f : UltraTestCompactFrechet U K hK Φ ↦ f.val) := by
  let toSupp : UltraTestCompactFrechet U K hK Φ →ₗ[ℂ] 𝓓_{K}(Fin d → ℝ, ℂ) :=
    toTestSuppLM fun f ↦ f.mem.1
  let p₀ : PosParam2 := (⟨1, zero_lt_one⟩, ⟨1, zero_lt_one⟩)
  refine ((TestFunction.ofSupportedInCLM ℂ hK).continuous.comp
    (WithSeminorms.continuous_of_isBounded (UltraTestCompactFrechet.withSeminorms (hK := hK))
      (ContDiffMapSupportedIn.withSeminorms ℂ (Fin d → ℝ) ℂ ⊤ K) toSupp fun n ↦
      let c : ℝ≥0 := ⟨(d : ℝ) ^ n * max (Φ 1 1 n) 0, by positivity⟩
      ⟨{p₀}, c, Seminorm.le_def.mpr fun f ↦ ?_⟩)).congr fun f ↦ by ext x; rfl
  simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul,
    UltraTestCompactFrechet.seminormFamily_apply]
  exact cdSupp_le n f.val f.mem.1 (f.mem.2 zero_lt_one zero_lt_one)

/-- General Roumieu test function space `𝒟_{\{Φ\}}(U)` with LF topology. -/
abbrev UltraTestParamRoumieuSpace (U : Opens (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) :=
  UltraFinalSpace (fun s : CompactInOpen U × PosParam2 ↦ UltraSubspace.WeightStepTag
    (UltraSubspace.subSeminorm (tfStepSub U s.1.1 (Φ s.2.1.1 s.2.2.1)) (tfCoeLM U)
      (Φ s.2.1.1 s.2.2.1) (s.1.1 : Set (Fin d → ℝ)) (fun f _ _ _ ↦ f.contDiff.contDiffAt)
      fun _ hf ↦ hf.2) (s.1.2 = s.1.2))
    (fun s : CompactInOpen U × PosParam2 ↦ tfStepSub U s.1.1 (Φ s.2.1.1 s.2.2.1))
/-- Continuity of the canonical map `𝒟_{\{Φ\}}(U) → 𝓓(U, ℂ)`. -/
theorem UltraTestParamRoumieuSpace.continuous_val (U : Opens (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) :
    Continuous (UltraSubspace.val : UltraTestParamRoumieuSpace U Φ → TestFunction U ℂ ⊤) := by
  refine (UltraSubspace.finalLift (UltraSubspace.valLM :
    UltraTestParamRoumieuSpace U Φ →ₗ[ℂ] TestFunction U ℂ ⊤) fun s ↦
    cont_step_toTF (U := U) (K := s.1.1) (hK := s.1.2)
      (w := Φ s.2.1.1 s.2.2.1)).continuous.congr fun f ↦
    UltraSubspace.finalLift_apply (UltraSubspace.valLM :
      UltraTestParamRoumieuSpace U Φ →ₗ[ℂ] TestFunction U ℂ ⊤) _ f

/-- General Beurling test function space `𝒟_{(Φ)}(U)` with LF topology. -/
abbrev UltraTestParamBeurlingSpace (U : Opens (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) :=
  UltraFinalSpace (fun s : CompactInOpen U ↦ UltraSubspace.SeminormFamilyTag
    (fun p : PosParam2 ↦ UltraSubspace.subSeminorm (tfFrechSub U s.1 Φ) (tfCoeLM U)
      (Φ p.1.1 p.2.1) (s.1 : Set (Fin d → ℝ)) (fun f _ _ _ ↦ f.contDiff.contDiffAt)
      fun _ hf ↦ hf.2 p.1.2 p.2.2) (s.2 = s.2))
    (fun s : CompactInOpen U ↦ tfFrechSub U s.1 Φ)
/-- Continuity of the canonical map `𝒟_{(Φ)}(U) → 𝓓(U, ℂ)`. -/
theorem UltraTestParamBeurlingSpace.continuous_val (U : Opens (Fin d → ℝ)) (Φ : ℝ → ℝ → ℕ → ℝ) :
    Continuous (UltraSubspace.val : UltraTestParamBeurlingSpace U Φ → TestFunction U ℂ ⊤) := by
  refine (UltraSubspace.finalLift (UltraSubspace.valLM :
    UltraTestParamBeurlingSpace U Φ →ₗ[ℂ] TestFunction U ℂ ⊤) fun s ↦
    cont_frech_toTF (U := U) (K := s.1) (hK := s.2) (Φ := Φ)).continuous.congr fun f ↦
    UltraSubspace.finalLift_apply (UltraSubspace.valLM :
      UltraTestParamBeurlingSpace U Φ →ₗ[ℂ] TestFunction U ℂ ⊤) _ f

/-- Roumieu matrix test function space `𝒟_{\{W\}}(U)`. -/
abbrev UltraTestRoumieuSpace (U : Opens (Fin d → ℝ)) (W : ℝ → ℕ → ℝ) :=
  UltraTestParamRoumieuSpace U (fun ι h ↦ seqWeight (W ι) h)
/-- Beurling matrix test function space `𝒟_{(W)}(U)`. -/
abbrev UltraTestBeurlingSpace (U : Opens (Fin d → ℝ)) (W : ℝ → ℕ → ℝ) :=
  UltraTestParamBeurlingSpace U (fun ι h ↦ seqWeight (W ι) h)
/-- Roumieu weight-function matrix test space `𝒟_{\{Ω\}}(U)`. -/
abbrev UltraTestWeightRoumieuSpace (U : Opens (Fin d → ℝ)) (Ω : ℝ → ℝ → ℝ) :=
  UltraTestParamRoumieuSpace U (fun ι ℓ ↦ bmtMatrixWeight (Ω ι) ℓ)
/-- Beurling weight-function matrix test space `𝒟_{(Ω)}(U)`. -/
abbrev UltraTestWeightBeurlingSpace (U : Opens (Fin d → ℝ)) (Ω : ℝ → ℝ → ℝ) :=
  UltraTestParamBeurlingSpace U (fun ι ℓ ↦ bmtMatrixWeight (Ω ι) ℓ)
/-- Single-sequence Roumieu test space `𝒟_{\{m\}}(U)`. -/
abbrev UltraTestSeqRoumieu (U : Opens (Fin d → ℝ)) (m : ℕ → ℝ) :=
  UltraTestRoumieuSpace U (constMatrix1D m)
/-- Single-sequence Beurling test space `𝒟_{(m)}(U)`. -/
abbrev UltraTestSeqBeurling (U : Opens (Fin d → ℝ)) (m : ℕ → ℝ) :=
  UltraTestBeurlingSpace U (constMatrix1D m)
/-- Single BMT-weight Roumieu test space `𝒟_{\{ω\}}(U)`. -/
abbrev UltraTestBMTRoumieu (U : Opens (Fin d → ℝ)) (wfn : ℝ → ℝ) :=
  UltraTestWeightRoumieuSpace U (constWeightMatrix wfn)
/-- Single BMT-weight Beurling test space `𝒟_{(ω)}(U)`. -/
abbrev UltraTestBMTBeurling (U : Opens (Fin d → ℝ)) (wfn : ℝ → ℝ) :=
  UltraTestWeightBeurlingSpace U (constWeightMatrix wfn)

/-- Canonical continuous inclusion `𝒟_{\{W\}}(U) →L[ℂ] 𝓓(U, ℂ)`. -/
def ultraTestRoumieuToTestFunction (U : Opens (Fin d → ℝ)) (W : ℝ → ℕ → ℝ) :
    UltraTestRoumieuSpace U W →L[ℂ] TestFunction U ℂ ⊤ :=
  ⟨UltraSubspace.valLM, UltraTestParamRoumieuSpace.continuous_val U (fun ι h ↦ seqWeight (W ι) h)⟩
theorem ultraTestRoumieuToTestFunction_def (U : Opens (Fin d → ℝ)) (W : ℝ → ℕ → ℝ) :
    ultraTestRoumieuToTestFunction U W = ⟨UltraSubspace.valLM,
      UltraTestParamRoumieuSpace.continuous_val U (fun ι h ↦ seqWeight (W ι) h)⟩ := by rfl
@[simp, grind =] theorem ultraTestRoumieuToTestFunction_apply (U : Opens (Fin d → ℝ))
    (W : ℝ → ℕ → ℝ) (f : UltraTestRoumieuSpace U W) :
    ultraTestRoumieuToTestFunction U W f = f.val := by rfl
/-- Canonical continuous inclusion `𝒟_{(W)}(U) →L[ℂ] 𝓓(U, ℂ)`. -/
def ultraTestBeurlingToTestFunction (U : Opens (Fin d → ℝ)) (W : ℝ → ℕ → ℝ) :
    UltraTestBeurlingSpace U W →L[ℂ] TestFunction U ℂ ⊤ :=
  ⟨UltraSubspace.valLM,
    UltraTestParamBeurlingSpace.continuous_val U (fun ι h ↦ seqWeight (W ι) h)⟩
theorem ultraTestBeurlingToTestFunction_def (U : Opens (Fin d → ℝ)) (W : ℝ → ℕ → ℝ) :
    ultraTestBeurlingToTestFunction U W = ⟨UltraSubspace.valLM,
      UltraTestParamBeurlingSpace.continuous_val U (fun ι h ↦ seqWeight (W ι) h)⟩ := by rfl
@[simp, grind =] theorem ultraTestBeurlingToTestFunction_apply (U : Opens (Fin d → ℝ))
    (W : ℝ → ℕ → ℝ) (f : UltraTestBeurlingSpace U W) :
    ultraTestBeurlingToTestFunction U W f = f.val := by rfl

/-- General Roumieu step-domination inclusion on test function spaces `𝒟_{\{Φ\}}(U)`. -/
theorem hasContinuousInclusion_ultraTestRoumieu {U : Opens (Fin d → ℝ)}
    {Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ} (hdom : StepDomRoumieu Φ₁ Φ₂) : HasContinuousInclusion
      (UltraTestParamRoumieuSpace U Φ₁) (UltraTestParamRoumieuSpace U Φ₂)
      (A := TestFunction U ℂ ⊤) := by
  classical
  refine hasContinuousInclusion_iff.mpr ⟨UltraFinalSpace.continuousInclusion fun s ↦ ?_⟩
  rcases (stepDomRoumieu_iff.mp hdom) s.2.1.1 s.2.1.2 s.2.2.1 s.2.2.2 with
    ⟨ι₂, hι₂, h₂, hh₂, C, hC, hle⟩
  exact ⟨(s.1, (⟨ι₂, hι₂⟩, ⟨h₂, hh₂⟩)), LinearMap.mkContinuous ⟨⟨fun f ↦ ⟨f.val, f.mem.1,
    f.mem.2.mono_weight hC hle⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ C
    fun f ↦ ultraWeightNorm_le_of_weight_le hC hle f.mem.2, fun _ ↦ rfl⟩

/-- General Beurling step-domination inclusion on test function spaces `𝒟_{(Φ)}(U)`. -/
theorem hasContinuousInclusion_ultraTestBeurling {U : Opens (Fin d → ℝ)}
    {Φ₁ Φ₂ : ℝ → ℝ → ℕ → ℝ} (hdom : StepDomBeurling Φ₁ Φ₂) : HasContinuousInclusion
      (UltraTestParamBeurlingSpace U Φ₁) (UltraTestParamBeurlingSpace U Φ₂)
      (A := TestFunction U ℂ ⊤) := by
  classical
  refine hasContinuousInclusion_iff.mpr ⟨UltraFinalSpace.continuousInclusion fun s ↦ ?_⟩
  let jL : UltraTestCompactFrechet U s.1 s.2 Φ₁ →ₗ[ℂ] UltraTestCompactFrechet U s.1 s.2 Φ₂ :=
    ⟨⟨fun f ↦ ⟨f.val, f.mem.1, fun {_} hι₂ {_} hh₂ ↦ by
        rcases (stepDomBeurling_iff.mp hdom) _ hι₂ _ hh₂ with ⟨ι₁, hι₁, h₁, hh₁, C, hC, hle⟩
        exact (f.mem.2 hι₁ hh₁).mono_weight hC hle⟩, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩
  refine ⟨s, ⟨jL, WithSeminorms.continuous_of_isBounded
    (UltraTestCompactFrechet.withSeminorms (hK := s.2))
    (UltraTestCompactFrechet.withSeminorms (hK := s.2)) jL fun p ↦ ?_⟩, fun _ ↦ rfl⟩
  rcases (stepDomBeurling_iff.mp hdom) p.1.1 p.1.2 p.2.1 p.2.2 with
    ⟨ι₁, hι₁, h₁, hh₁, C, hC, hle⟩
  let c : ℝ≥0 := ⟨C, hC⟩
  refine ⟨{(⟨ι₁, hι₁⟩, ⟨h₁, hh₁⟩)}, c, Seminorm.le_def.mpr fun f ↦ ?_⟩
  simp only [Seminorm.comp_apply, Finset.sup_singleton, smul_apply, NNReal.smul_def, smul_eq_mul,
    UltraTestCompactFrechet.seminormFamily_apply]
  exact ultraWeightNorm_le_of_weight_le hC hle (f.mem.2 hι₁ hh₁)

/-- `MatrixRoumieuLe1D W V` yields a continuous inclusion `𝒟_{\{W\}}(U) →L[ℂ] 𝒟_{\{V\}}(U)`. -/
def MatrixRoumieuLe1D.continuousInclusion_ultraTest {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixRoumieuLe1D W V) : ContinuousInclusion
      (UltraTestRoumieuSpace U W) (UltraTestRoumieuSpace U V) (A := TestFunction U ℂ ⊤) :=
  Classical.choice (hasContinuousInclusion_iff.mp
    (hasContinuousInclusion_ultraTestRoumieu hWV.stepDom))
theorem MatrixRoumieuLe1D.continuousInclusion_ultraTest_def {U : Opens (Fin d → ℝ)}
    {W V : ℝ → ℕ → ℝ} (hWV : MatrixRoumieuLe1D W V) :
    hWV.continuousInclusion_ultraTest (U := U) =
      Classical.choice (hasContinuousInclusion_iff.mp
        (hasContinuousInclusion_ultraTestRoumieu hWV.stepDom)) := by rfl
@[simp, grind =] theorem MatrixRoumieuLe1D.continuousInclusion_ultraTest_apply
    {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ} (hWV : MatrixRoumieuLe1D W V)
    (f : UltraTestRoumieuSpace U W) :
    ((hWV.continuousInclusion_ultraTest.toCLM f : UltraTestRoumieuSpace U V) :
      TestFunction U ℂ ⊤) = f.val := hWV.continuousInclusion_ultraTest.coe_toCLM f
/-- `MatrixBeurlingLe1D W V` yields a continuous inclusion `𝒟_{(W)}(U) →L[ℂ] 𝒟_{(V)}(U)`. -/
def MatrixBeurlingLe1D.continuousInclusion_ultraTest {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixBeurlingLe1D W V) : ContinuousInclusion
      (UltraTestBeurlingSpace U W) (UltraTestBeurlingSpace U V) (A := TestFunction U ℂ ⊤) :=
  Classical.choice (hasContinuousInclusion_iff.mp
    (hasContinuousInclusion_ultraTestBeurling hWV.stepDom))
theorem MatrixBeurlingLe1D.continuousInclusion_ultraTest_def {U : Opens (Fin d → ℝ)}
    {W V : ℝ → ℕ → ℝ} (hWV : MatrixBeurlingLe1D W V) :
    hWV.continuousInclusion_ultraTest (U := U) =
      Classical.choice (hasContinuousInclusion_iff.mp
        (hasContinuousInclusion_ultraTestBeurling hWV.stepDom)) := by rfl
@[simp, grind =] theorem MatrixBeurlingLe1D.continuousInclusion_ultraTest_apply
    {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ} (hWV : MatrixBeurlingLe1D W V)
    (f : UltraTestBeurlingSpace U W) :
    ((hWV.continuousInclusion_ultraTest.toCLM f : UltraTestBeurlingSpace U V) :
      TestFunction U ℂ ⊤) = f.val := hWV.continuousInclusion_ultraTest.coe_toCLM f
/-- `MatrixRoumieuEquiv1D W V` yields `𝒟_{\{W\}}(U) ≃L[ℂ] 𝒟_{\{V\}}(U)`. -/
def MatrixRoumieuEquiv1D.toCLE_ultraTest {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixRoumieuEquiv1D W V) :
    UltraTestRoumieuSpace U W ≃L[ℂ] UltraTestRoumieuSpace U V :=
  (hasContinuousInclusion_ultraTestRoumieu (matrixRoumieuEquiv1D_iff.mp hWV).1.stepDom).toCLE
    (hasContinuousInclusion_ultraTestRoumieu (matrixRoumieuEquiv1D_iff.mp hWV).2.stepDom)
    UltraSubspace.val_injective UltraSubspace.val_injective
theorem MatrixRoumieuEquiv1D.toCLE_ultraTest_def {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixRoumieuEquiv1D W V) : hWV.toCLE_ultraTest (U := U) =
      (hasContinuousInclusion_ultraTestRoumieu (matrixRoumieuEquiv1D_iff.mp hWV).1.stepDom).toCLE
        (hasContinuousInclusion_ultraTestRoumieu (matrixRoumieuEquiv1D_iff.mp hWV).2.stepDom)
        UltraSubspace.val_injective UltraSubspace.val_injective := by rfl
@[simp, grind =] theorem MatrixRoumieuEquiv1D.toCLE_ultraTest_apply {U : Opens (Fin d → ℝ)}
    {W V : ℝ → ℕ → ℝ} (hWV : MatrixRoumieuEquiv1D W V) (f : UltraTestRoumieuSpace U W) :
    ((hWV.toCLE_ultraTest f : UltraTestRoumieuSpace U V) : TestFunction U ℂ ⊤) = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f
/-- `MatrixBeurlingEquiv1D W V` yields `𝒟_{(W)}(U) ≃L[ℂ] 𝒟_{(V)}(U)`. -/
def MatrixBeurlingEquiv1D.toCLE_ultraTest {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixBeurlingEquiv1D W V) :
    UltraTestBeurlingSpace U W ≃L[ℂ] UltraTestBeurlingSpace U V :=
  (hasContinuousInclusion_ultraTestBeurling (matrixBeurlingEquiv1D_iff.mp hWV).1.stepDom).toCLE
    (hasContinuousInclusion_ultraTestBeurling (matrixBeurlingEquiv1D_iff.mp hWV).2.stepDom)
    UltraSubspace.val_injective UltraSubspace.val_injective
theorem MatrixBeurlingEquiv1D.toCLE_ultraTest_def {U : Opens (Fin d → ℝ)} {W V : ℝ → ℕ → ℝ}
    (hWV : MatrixBeurlingEquiv1D W V) : hWV.toCLE_ultraTest (U := U) =
      (hasContinuousInclusion_ultraTestBeurling
        (matrixBeurlingEquiv1D_iff.mp hWV).1.stepDom).toCLE
        (hasContinuousInclusion_ultraTestBeurling (matrixBeurlingEquiv1D_iff.mp hWV).2.stepDom)
        UltraSubspace.val_injective UltraSubspace.val_injective := by rfl
@[simp, grind =] theorem MatrixBeurlingEquiv1D.toCLE_ultraTest_apply {U : Opens (Fin d → ℝ)}
    {W V : ℝ → ℕ → ℝ} (hWV : MatrixBeurlingEquiv1D W V) (f : UltraTestBeurlingSpace U W) :
    ((hWV.toCLE_ultraTest f : UltraTestBeurlingSpace U V) : TestFunction U ℂ ⊤) = f.val :=
  HasContinuousInclusion.toCLE_coe _ _ UltraSubspace.val_injective UltraSubspace.val_injective f

/-- Roumieu ultradistribution space `𝒟'_{\{m\}}(U) := (𝒟_{\{m\}}(U))'`. -/
abbrev UltraDistributionSeqRoumieu (U : Opens (Fin d → ℝ)) (m : ℕ → ℝ) :=
  (UltraTestSeqRoumieu U m) →L[ℂ] ℂ
/-- Beurling ultradistribution space `𝒟'_{(m)}(U) := (𝒟_{(m)}(U))'`. -/
abbrev UltraDistributionSeqBeurling (U : Opens (Fin d → ℝ)) (m : ℕ → ℝ) :=
  (UltraTestSeqBeurling U m) →L[ℂ] ℂ
/-- Global ultradifferentiable class `ℬ_{M, h}(ℝ^d)` on `Fin d → ℝ`. -/
def IsGlobalUltraBound (M : ℕ → ℝ) (h : ℝ) (f : (Fin d → ℝ) → ℂ) : Prop :=
  ContDiff ℝ ∞ f ∧ HasUltraWeightBound (seqWeight M h) Set.univ f
theorem isGlobalUltraBound_def (M : ℕ → ℝ) (h : ℝ) (f : (Fin d → ℝ) → ℂ) :
    IsGlobalUltraBound M h f =
      (ContDiff ℝ ∞ f ∧ HasUltraWeightBound (seqWeight M h) Set.univ f) := by rfl
@[simp, grind =] theorem isGlobalUltraBound_iff {M : ℕ → ℝ} {h : ℝ} {f : (Fin d → ℝ) → ℂ} :
    IsGlobalUltraBound M h f ↔
      ContDiff ℝ ∞ f ∧ HasUltraWeightBound (seqWeight M h) Set.univ f := Iff.rfl

private lemma regDist_apply {U : Opens (Fin d → ℝ)} {X : Type*} [AddCommGroup X] [Module ℂ X]
    [TopologicalSpace X] (inc : X →L[ℂ] TestFunction U ℂ ⊤) (coeFn : X → TestFunction U ℂ ⊤)
    (hcoe : ∀ φ, inc φ = coeFn φ) {u : (Fin d → ℝ) → ℂ}
    (hu : MeasureTheory.LocallyIntegrableOn u U MeasureTheory.volume) (φ : X) :
    (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
      MeasureTheory.volume u).comp inc φ = ∫ x, u x * coeFn φ x := by
  simp only [ContinuousLinearMap.comp_apply, hcoe,
    TestFunction.integralAgainstBilinCLM_eq_integral hu, ContinuousLinearMap.mul_apply', mul_comm]

/-- Regular Roumieu ultradistribution induced by `u` via `φ ↦ ∫ x, u x * φ x`. -/
def UltraDistributionSeqRoumieu.ofFun {U : Opens (Fin d → ℝ)} {m : ℕ → ℝ}
    (u : (Fin d → ℝ) → ℂ) : UltraDistributionSeqRoumieu U m :=
  (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
    MeasureTheory.volume u).comp (ultraTestRoumieuToTestFunction U (constMatrix1D m))
theorem UltraDistributionSeqRoumieu.ofFun_def {U : Opens (Fin d → ℝ)} {m : ℕ → ℝ}
    (u : (Fin d → ℝ) → ℂ) : UltraDistributionSeqRoumieu.ofFun (U := U) (m := m) u =
      (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
        MeasureTheory.volume u).comp (ultraTestRoumieuToTestFunction U (constMatrix1D m)) := by
  rfl
@[simp, grind =] theorem UltraDistributionSeqRoumieu.ofFun_apply {U : Opens (Fin d → ℝ)}
    {m : ℕ → ℝ} {u : (Fin d → ℝ) → ℂ}
    (hu : MeasureTheory.LocallyIntegrableOn u U MeasureTheory.volume)
    (φ : UltraTestSeqRoumieu U m) :
    UltraDistributionSeqRoumieu.ofFun u φ = ∫ x, u x * φ.val x :=
  regDist_apply _ UltraSubspace.val
    (fun _ ↦ ultraTestRoumieuToTestFunction_apply U (constMatrix1D m) _) hu φ
theorem UltraDistributionSeqRoumieu.ofContDiff_apply {U : Opens (Fin d → ℝ)} {m : ℕ → ℝ}
    {u : (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (φ : UltraTestSeqRoumieu U m) :
    UltraDistributionSeqRoumieu.ofFun u φ = ∫ x, u x * φ.val x :=
  ofFun_apply (hu.continuous.locallyIntegrable.locallyIntegrableOn U) φ
theorem UltraDistributionSeqRoumieu.ofUltraGlobal_apply {U : Opens (Fin d → ℝ)} {m M : ℕ → ℝ}
    {h : ℝ} {u : (Fin d → ℝ) → ℂ} (hu : IsGlobalUltraBound M h u)
    (φ : UltraTestSeqRoumieu U m) :
    UltraDistributionSeqRoumieu.ofFun u φ = ∫ x, u x * φ.val x :=
  ofContDiff_apply (isGlobalUltraBound_iff.mp hu).1 φ

/-- Regular Beurling ultradistribution induced by `u` via `φ ↦ ∫ x, u x * φ x`. -/
def UltraDistributionSeqBeurling.ofFun {U : Opens (Fin d → ℝ)} {m : ℕ → ℝ}
    (u : (Fin d → ℝ) → ℂ) : UltraDistributionSeqBeurling U m :=
  (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
    MeasureTheory.volume u).comp (ultraTestBeurlingToTestFunction U (constMatrix1D m))
theorem UltraDistributionSeqBeurling.ofFun_def {U : Opens (Fin d → ℝ)} {m : ℕ → ℝ}
    (u : (Fin d → ℝ) → ℂ) : UltraDistributionSeqBeurling.ofFun (U := U) (m := m) u =
      (TestFunction.integralAgainstBilinCLM (ContinuousLinearMap.mul ℂ ℂ)
        MeasureTheory.volume u).comp (ultraTestBeurlingToTestFunction U (constMatrix1D m)) := by
  rfl
@[simp, grind =] theorem UltraDistributionSeqBeurling.ofFun_apply {U : Opens (Fin d → ℝ)}
    {m : ℕ → ℝ} {u : (Fin d → ℝ) → ℂ}
    (hu : MeasureTheory.LocallyIntegrableOn u U MeasureTheory.volume)
    (φ : UltraTestSeqBeurling U m) :
    UltraDistributionSeqBeurling.ofFun u φ = ∫ x, u x * φ.val x :=
  regDist_apply _ UltraSubspace.val
    (fun _ ↦ ultraTestBeurlingToTestFunction_apply U (constMatrix1D m) _) hu φ
theorem UltraDistributionSeqBeurling.ofContDiff_apply {U : Opens (Fin d → ℝ)} {m : ℕ → ℝ}
    {u : (Fin d → ℝ) → ℂ} (hu : ContDiff ℝ ∞ u) (φ : UltraTestSeqBeurling U m) :
    UltraDistributionSeqBeurling.ofFun u φ = ∫ x, u x * φ.val x :=
  ofFun_apply (hu.continuous.locallyIntegrable.locallyIntegrableOn U) φ
theorem UltraDistributionSeqBeurling.ofUltraGlobal_apply {U : Opens (Fin d → ℝ)} {m M : ℕ → ℝ}
    {h : ℝ} {u : (Fin d → ℝ) → ℂ} (hu : IsGlobalUltraBound M h u)
    (φ : UltraTestSeqBeurling U m) :
    UltraDistributionSeqBeurling.ofFun u φ = ∫ x, u x * φ.val x :=
  ofContDiff_apply (isGlobalUltraBound_iff.mp hu).1 φ
end UltraTestSpacesImpl
end Papers.arxiv_2607_28112
