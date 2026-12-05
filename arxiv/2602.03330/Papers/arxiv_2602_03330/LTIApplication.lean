module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Kennerberg, "An Extremal
   Reconstruction Principle under Covariance Domination", arXiv:2602.03330v2,
   https://arxiv.org/abs/2602.03330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03330.ExtremalPrinciple
public import Papers.arxiv_2602_03330.Minimizer
public import Papers.arxiv_2602_03330.StationarySpectral
public import TauCeti.Analysis.Convolution.Young
public import Mathlib.Analysis.Normed.Operator.Mul
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator

/-!
# Linear Time-Invariant Representation Systems and Extremal Reconstruction
Formalizes the operator-theoretic LTI construction, environment covariance domination transfer,
and stationarity-free extremal principle of Example 3.3 (`ex:LTI`, `SIMA__11_.tex`) of
`arXiv:2602.03330v2` under standard Lean axioms:
1. **Windowed $L^1$-convolution and LTI `RepresentationSystem`** (`separableSpace_windowSpace`,
   `windowedConvOp`, `windowedConvOp_ae`, `norm_windowedConvOp_le`, `ltiRepSystem`,
   `norm_ltiRepSystem_S₁_le`, `norm_ltiRepSystem_S₂_le`).
2. **Environment covariance transfer and LTI extremal principle** (`jointOut`,
   `covOp_fullOp_compLp`, `covOp_add_baseline_eq`, `covOp_jointOut_eq`,
   `covOp_jointOut_le_of_covOp_le`, `lti_envelope_extremal_principle`,
   `lti_envelope_extremal_principle_of_mem`, `lti_isEnvelopeCostMinimizer_iff_normalEq`,
   `lti_existsUnique_minNorm_minimizer`, `covOp_jointOut_restrictWSS_le_of_ae_posSemidef`,
   `lti_covOp_jointOut_restrictWSS_le_of_ae_posSemidef`, `lti_wss_envelope_extremal_principle`).

Spectral block factorization and filtered WSS processes live in
`Papers.«arxiv-2602.03330».LTISpectral`; Plancherel symbol minimization and the conjugation
witness live in `Papers.«arxiv-2602.03330».LTISymbolMinimizer`; full-line non-Hilbert–Schmidt
results and the connected witness live in `Papers.«arxiv-2602.03330».LTINonHilbertSchmidt`.
-/

public section
noncomputable section
namespace Papers.arxiv_2602_03330
open Filter MeasureTheory Set Topology TopologicalSpace
open TauCeti (HilbertSchmidtOp)
open scoped ComplexOrder Convolution ENNReal InnerProduct InnerProductSpace
  InnerProductSpace.StrongDual lp

/-! ### Part 1: Windowed $L^1$-convolution operator and LTI `RepresentationSystem` -/

/-- Separability of $\mathbb{H}_o = L^2([t_1, t_2]; \mathbb{R})$. -/
theorem separableSpace_windowSpace (t₁ t₂ : ℝ) : SeparableSpace (WindowSpace t₁ t₂) := by
  have : Fact ((2 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.ofNat_ne_top⟩; infer_instance

private lemma opENorm_mul_real_le_one : ‖ContinuousLinearMap.mul ℝ ℝ‖ₑ ≤ 1 := by
  rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr <|
    ContinuousLinearMap.opNorm_le_bound₂ (.mul ℝ ℝ) zero_le_one fun _ _ ↦ by simp

private lemma memLp_conv_zeroExtendWindow (t₁ t₂ : ℝ) {h : ℝ → ℝ} (hh : Integrable h volume)
    (u : WindowSpace t₁ t₂) :
    MemLp (convolution h (zeroExtendWindow u) (.mul ℝ ℝ) volume) 2 (volume.restrict (Icc t₁ t₂)) ∧
    eLpNorm (convolution h (zeroExtendWindow u) (.mul ℝ ℝ) volume) 2
      (volume.restrict (Icc t₁ t₂)) ≤
      eLpNorm h 1 volume * eLpNorm u 2 (volume.restrict (Icc t₁ t₂)) := by
  let L := ContinuousLinearMap.mul ℝ ℝ; have hu₂ := memLp_zeroExtendWindow_two u
  have hze : eLpNorm (zeroExtendWindow u) 2 volume = eLpNorm u 2 (volume.restrict (Icc t₁ t₂)) := by
    rw [zeroExtendWindow_def]
    exact eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Icc.nullMeasurableSet
  have hle : eLpNorm (convolution h (zeroExtendWindow u) L volume) 2
      (volume.restrict (Icc t₁ t₂)) ≤
      eLpNorm h 1 volume * eLpNorm u 2 (volume.restrict (Icc t₁ t₂)) :=
    (eLpNorm_restrict_le _ _ _ _).trans <|
      (eLpNorm_convolution_le L hh.aestronglyMeasurable hu₂.aestronglyMeasurable one_le_two).trans
      <| (by gcongr; exact opENorm_mul_real_le_one :
          ‖L‖ₑ * eLpNorm h 1 volume * eLpNorm (zeroExtendWindow u) 2 volume ≤
            1 * eLpNorm h 1 volume * eLpNorm (zeroExtendWindow u) 2 volume).trans_eq
        (by rw [one_mul, hze])
  exact ⟨memLp_iff.mpr (hle.trans_lt (ENNReal.mul_lt_top
    (memLp_iff.mp (memLp_one_iff_integrable.mpr hh)) (memLp_iff.mp (Lp.memLp u)))), hle⟩

private lemma zeroExtendWindow_add_ae (t₁ t₂ : ℝ) (u₁ u₂ : WindowSpace t₁ t₂) :
    zeroExtendWindow (u₁ + u₂) =ᵐ[volume] zeroExtendWindow u₁ + zeroExtendWindow u₂ := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_add u₁ u₂)] with x hx
  simp only [Pi.add_apply, zeroExtendWindow_apply]
  by_cases hmem : x ∈ Icc t₁ t₂
  · rw [indicator_of_mem hmem, indicator_of_mem hmem, indicator_of_mem hmem]; exact hx hmem
  · simp [hmem]

private lemma zeroExtendWindow_smul_ae (t₁ t₂ : ℝ) (c : ℝ) (u : WindowSpace t₁ t₂) :
    zeroExtendWindow (c • u) =ᵐ[volume] c • zeroExtendWindow u := by
  filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp (Lp.coeFn_smul c u)] with x hx
  simp only [Pi.smul_apply, zeroExtendWindow_apply]
  by_cases hmem : x ∈ Icc t₁ t₂
  · rw [indicator_of_mem hmem, indicator_of_mem hmem]; exact hx hmem
  · simp [hmem]

private lemma toReal_eLpNorm_one_eq_integral_norm {h : ℝ → ℝ} (hh : Integrable h volume) :
    (eLpNorm h 1 volume).toReal = ∫ τ : ℝ, ‖h τ‖ := by
  rw [eLpNorm_one_eq_lintegral_eNorm hh.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hh,
    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ norm_nonneg _)]

/-- Bounded linear windowed $L^1$-convolution operator $u \mapsto (h * u)|_{[t_1, t_2]}$ on
$\mathbb{H}_o = L^2([t_1, t_2]; \mathbb{R})$ induced by $h \in L^1(\mathbb{R})$. -/
def windowedConvOp (t₁ t₂ : ℝ) (h : ℝ → ℝ) (hh : Integrable h volume) :
    WindowSpace t₁ t₂ →L[ℝ] WindowSpace t₁ t₂ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ (memLp_conv_zeroExtendWindow t₁ t₂ hh u).1.toLp
        (MeasureTheory.convolution h (zeroExtendWindow u) (ContinuousLinearMap.mul ℝ ℝ) volume)
      map_add' := fun u₁ u₂ ↦ by
        let L := ContinuousLinearMap.mul ℝ ℝ; rw [Lp.ext_iff]
        let f (u : WindowSpace t₁ t₂) := (memLp_conv_zeroExtendWindow t₁ t₂ hh u).1.toLp
          (convolution h (zeroExtendWindow u) L volume)
        have hc := convolution_congr L (EventuallyEq.rfl (f := h))
          (zeroExtendWindow_add_ae t₁ t₂ u₁ u₂)
        have hex (u : WindowSpace t₁ t₂) := ae_restrict_of_ae (s := Icc t₁ t₂)
          (hh.ae_convolution_exists L (integrable_zeroExtendWindow u))
        filter_upwards [(memLp_conv_zeroExtendWindow t₁ t₂ hh (u₁ + u₂)).1.coeFn_toLp,
          Lp.coeFn_add (f u₁) (f u₂), (memLp_conv_zeroExtendWindow t₁ t₂ hh u₁).1.coeFn_toLp,
          (memLp_conv_zeroExtendWindow t₁ t₂ hh u₂).1.coeFn_toLp, hex u₁, hex u₂] with
          x h12 hadd h1 h2 hc1 hc2
        have hadd' : ((f u₁ + f u₂) : WindowSpace t₁ t₂) x = f u₁ x + f u₂ x := hadd
        rw [h12, hc, hc1.distrib_add hc2, hadd', h1, h2]
      map_smul' := fun c u ↦ by
        let L := ContinuousLinearMap.mul ℝ ℝ; rw [Lp.ext_iff]
        let f v := (memLp_conv_zeroExtendWindow t₁ t₂ hh v).1.toLp
          (convolution h (zeroExtendWindow v) L volume)
        have hc := convolution_congr L (EventuallyEq.rfl (f := h))
          (zeroExtendWindow_smul_ae t₁ t₂ c u)
        filter_upwards [(memLp_conv_zeroExtendWindow t₁ t₂ hh (c • u)).1.coeFn_toLp,
          Lp.coeFn_smul c (f u), (memLp_conv_zeroExtendWindow t₁ t₂ hh u).1.coeFn_toLp] with
          x hcu hsmul hu
        have hsmul' : ((c • f u) : WindowSpace t₁ t₂) x = c • f u x := hsmul
        rw [hcu, hc, convolution_smul, RingHom.id_apply, hsmul', hu, Pi.smul_apply] }
    (∫ τ : ℝ, ‖h τ‖) fun u ↦ by
      change ‖(memLp_conv_zeroExtendWindow t₁ t₂ hh u).1.toLp _‖ ≤ _; rw [Lp.norm_toLp]
      have hfin := ENNReal.mul_ne_top (memLp_iff.mp (memLp_one_iff_integrable.mpr hh)).ne
        (memLp_iff.mp (Lp.memLp u)).ne
      exact (ENNReal.toReal_mono hfin (memLp_conv_zeroExtendWindow t₁ t₂ hh u).2).trans_eq <| by
        rw [ENNReal.toReal_mul, toReal_eLpNorm_one_eq_integral_norm hh, Lp.norm_def]

/-- Almost-everywhere evaluation of `windowedConvOp` on $[t_1, t_2]$. -/
theorem windowedConvOp_ae (t₁ t₂ : ℝ) (h : ℝ → ℝ) (hh : Integrable h volume)
    (u : WindowSpace t₁ t₂) :
    (windowedConvOp t₁ t₂ h hh u : ℝ → ℝ) =ᵐ[volume.restrict (Set.Icc t₁ t₂)]
      MeasureTheory.convolution h (zeroExtendWindow u) (ContinuousLinearMap.mul ℝ ℝ) volume :=
  (memLp_conv_zeroExtendWindow t₁ t₂ hh u).1.coeFn_toLp

/-- Sharp Young operator-norm bound `‖windowedConvOp t₁ t₂ h hh‖ ≤ ∫ τ, ‖h τ‖`. -/
theorem norm_windowedConvOp_le (t₁ t₂ : ℝ) (h : ℝ → ℝ) (hh : Integrable h volume) :
    ‖windowedConvOp t₁ t₂ h hh‖ ≤ ∫ τ : ℝ, ‖h τ‖ :=
  LinearMap.mkContinuous_norm_le _ (integral_nonneg fun _ ↦ norm_nonneg _) _

section LTIRepSystem
variable (t₁ t₂ : ℝ) {H V₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] (h : ℝ → ℝ) (hh : Integrable h volume)
  (φ : ℝ → ℝ) (hφ : Integrable φ volume) (Ψ : WindowSpace t₁ t₂ →L[ℝ] V₂)
  (J : V₂ →L[ℝ] StrongDual ℝ H)

/-- Two-channel LTI `RepresentationSystem` on $\mathbb{H}_o = L^2([t_1, t_2]; \mathbb{R})$
with impulse responses $h, \phi \in L^1(\mathbb{R})$. -/
def ltiRepSystem : RepresentationSystem (WindowSpace t₁ t₂) H V₂ 2 where
  S₁ := (windowedConvOp t₁ t₂ h hh).comp (coordProj (WindowSpace t₁ t₂) 2 0)
  S₂ := Ψ.comp ((windowedConvOp t₁ t₂ φ hφ).comp (coordProj (WindowSpace t₁ t₂) 2 1))
  J := J

@[simp] theorem ltiRepSystem_S₁_apply (U : WithLp 2 (Fin 2 → WindowSpace t₁ t₂)) :
    (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J).S₁ U = windowedConvOp t₁ t₂ h hh (U 0) := by
  rw [ltiRepSystem, ContinuousLinearMap.comp_apply, coordProj_apply]

@[simp] theorem ltiRepSystem_S₂_apply (U : WithLp 2 (Fin 2 → WindowSpace t₁ t₂)) :
    (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J).S₂ U = Ψ (windowedConvOp t₁ t₂ φ hφ (U 1)) := by
  rw [ltiRepSystem, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, coordProj_apply]

@[simp] theorem ltiRepSystem_J : (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J).J = J := by rfl

/-- Target channel operator-norm bound $\|\mathcal{S}_1\| \le \|h\|_{L^1(\mathbb{R})}$. -/
theorem norm_ltiRepSystem_S₁_le : ‖(ltiRepSystem t₁ t₂ h hh φ hφ Ψ J).S₁‖ ≤ ∫ τ : ℝ, ‖h τ‖ := by
  change ‖(windowedConvOp t₁ t₂ h hh).comp (coordProj (WindowSpace t₁ t₂) 2 0)‖ ≤ _
  exact ((ContinuousLinearMap.opNorm_comp_le _ _).trans <|
    mul_le_mul (norm_windowedConvOp_le t₁ t₂ h hh) (norm_coordProj_le (WindowSpace t₁ t₂) 2 0)
      (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)).trans_eq (mul_one _)

/-- Auxiliary channel operator-norm bound $\|\mathcal{S}_2\| \le \|\Psi\|\,\|\phi\|_{L^1}$. -/
theorem norm_ltiRepSystem_S₂_le :
    ‖(ltiRepSystem t₁ t₂ h hh φ hφ Ψ J).S₂‖ ≤ ‖Ψ‖ * ∫ τ : ℝ, ‖φ τ‖ := by
  change ‖Ψ.comp ((windowedConvOp t₁ t₂ φ hφ).comp (coordProj (WindowSpace t₁ t₂) 2 1))‖ ≤ _
  have hinner := ((ContinuousLinearMap.opNorm_comp_le (windowedConvOp t₁ t₂ φ hφ)
      (coordProj (WindowSpace t₁ t₂) 2 1)).trans <|
    mul_le_mul (norm_windowedConvOp_le t₁ t₂ φ hφ) (norm_coordProj_le (WindowSpace t₁ t₂) 2 1)
      (norm_nonneg _) (integral_nonneg fun _ ↦ norm_nonneg _)).trans_eq (mul_one _)
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left hinner (norm_nonneg Ψ))

end LTIRepSystem

/-! ### Part 2: Environment covariance domination transfer and LTI Extremal Principle -/

section EnvironmentDominationAndExtremal
variable {Ω Ho H V₂ : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
  [NormedAddCommGroup Ho] [InnerProductSpace ℝ Ho] [CompleteSpace Ho]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup V₂] [NormedSpace ℝ V₂] {d : ℕ}

/-- Joint observed output $(Y^A, X^A) = \tilde{\mathcal{S}}(A + \xi)$. -/
def jointOut (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    Lp (WithLp 2 (Ho × StrongDual ℝ H)) 2 μ := sys.fullOp.compLp (A + ξ)

theorem jointOut_def (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    jointOut μ sys A ξ = sys.fullOp.compLp (A + ξ) := by rfl

theorem jointOut_ae (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    ∀ᵐ ω ∂μ, jointOut μ sys A ξ ω = sys.fullOp ((A + ξ) ω) := sys.fullOp.coeFn_compLp (A + ξ)

/-- Almost-everywhere componentwise agreement of `jointOut` with `(targetOut, auxOut)`. -/
theorem jointOut_coords_ae (sys : RepresentationSystem Ho H V₂ d) (A ξ : SourceSpace Ω Ho μ d) :
    ∀ᵐ ω ∂μ, (jointOut μ sys A ξ ω).fst = targetOut μ sys A ξ ω ∧
      (jointOut μ sys A ξ ω).snd = auxOut μ sys A ξ ω := by
  filter_upwards [jointOut_ae μ sys A ξ, targetOut_ae μ sys A ξ, auxOut_ae μ sys A ξ] with
    _ hJ hY hX
  rw [hJ, hY, hX]; exact ⟨sys.fullOp_fst _, sys.fullOp_snd _⟩

/-- Exact covariance congruence $\Sigma_{\tilde{\mathcal{S}} U} = \tilde{\mathcal{S}} \Sigma_U
\tilde{\mathcal{S}}^*$. -/
theorem covOp_fullOp_compLp (sys : RepresentationSystem Ho H V₂ d) (U : SourceSpace Ω Ho μ d) :
    MeasureTheory.covOp μ (sys.fullOp.compLp U) =
      sys.fullOp.comp ((MeasureTheory.covOp μ U).comp sys.fullOp.adjoint) :=
  MeasureTheory.covOp_compLp μ sys.fullOp U

/-- Combined source-plus-baseline covariance $\Sigma_{U + \xi^U} = \Sigma_U + \Sigma_\xi$. -/
theorem covOp_add_baseline_eq {𝒮 : Set (SourceSpace Ω Ho μ d)}
    {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
    {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d}
    (hξ : IsAdmissibleBaseline μ 𝒮 covξ ξ) {U : SourceSpace Ω Ho μ d} (hU : U ∈ 𝒮) :
    MeasureTheory.covOp μ (U + ξ U) = MeasureTheory.covOp μ U + covξ := by
  obtain ⟨hcov, hcross⟩ := (isAdmissibleBaseline_iff μ).mp hξ U hU
  have hsymm : secondMomentOp μ (ξ U) U = 0 :=
    ContinuousLinearMap.ext fun y ↦ ext_inner_left ℝ fun x ↦ by
      have hyx := congrArg (fun L : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho) ↦
        ⟪y, L x⟫_ℝ) hcross
      simp only [inner_secondMomentOp, zero_apply, inner_zero_right] at hyx ⊢
      rw [← hyx]; exact integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [real_inner_comm x (ξ U ω), real_inner_comm (U ω) y, mul_comm])
  rw [covOp_add, hcov, hcross, hsymm, add_zero, add_zero]

/-- Environment covariance formula $\Sigma_{(Y^U, X^U)} = \tilde{\mathcal{S}} (\Sigma_U +
\Sigma_\xi) \tilde{\mathcal{S}}^*$. -/
theorem covOp_jointOut_eq (sys : RepresentationSystem Ho H V₂ d) {𝒮 : Set (SourceSpace Ω Ho μ d)}
    {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
    {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d}
    (hξ : IsAdmissibleBaseline μ 𝒮 covξ ξ) {U : SourceSpace Ω Ho μ d} (hU : U ∈ 𝒮) :
    MeasureTheory.covOp μ (jointOut μ sys U (ξ U)) =
      sys.fullOp.comp ((MeasureTheory.covOp μ U + covξ).comp sys.fullOp.adjoint) := by
  rw [jointOut_def, covOp_fullOp_compLp, covOp_add_baseline_eq μ hξ hU]

/-- **Environment covariance domination transfer**: under an admissible baseline,
$\Sigma_{A'} \preceq \Sigma_A$ implies $\Sigma_{(Y^{A'}, X^{A'})} \preceq \Sigma_{(Y^A, X^A)}$. -/
theorem covOp_jointOut_le_of_covOp_le (sys : RepresentationSystem Ho H V₂ d)
    {𝒮 : Set (SourceSpace Ω Ho μ d)} {covξ : WithLp 2 (Fin d → Ho) →L[ℝ] WithLp 2 (Fin d → Ho)}
    {ξ : SourceSpace Ω Ho μ d → SourceSpace Ω Ho μ d} (hξ : IsAdmissibleBaseline μ 𝒮 covξ ξ)
    {A' A : SourceSpace Ω Ho μ d} (hA' : A' ∈ 𝒮) (hA : A ∈ 𝒮)
    (hle : MeasureTheory.covOp μ A' ≤ MeasureTheory.covOp μ A) :
    MeasureTheory.covOp μ (jointOut μ sys A' (ξ A')) ≤
      MeasureTheory.covOp μ (jointOut μ sys A (ξ A)) := by
  rw [jointOut_def, jointOut_def]; refine covOp_compLp_le_of_le μ sys.fullOp ?_
  rw [covOp_add_baseline_eq μ hξ hA', covOp_add_baseline_eq μ hξ hA, ContinuousLinearMap.le_def]
  rw [ContinuousLinearMap.le_def] at hle; simpa only [add_sub_add_right_eq_sub] using hle

section LTIExtremal
variable (t₁ t₂ : ℝ) (h : ℝ → ℝ) (hh : Integrable h volume) (φ : ℝ → ℝ) (hφ : Integrable φ volume)
  (Ψ : WindowSpace t₁ t₂ →L[ℝ] V₂) (J : V₂ →L[ℝ] StrongDual ℝ H)
  {𝒜 : Set (SourceSpace Ω (WindowSpace t₁ t₂) μ 2)} {A : SourceSpace Ω (WindowSpace t₁ t₂) μ 2}
  {covξ : WithLp 2 (Fin 2 → WindowSpace t₁ t₂) →L[ℝ] WithLp 2 (Fin 2 → WindowSpace t₁ t₂)}
  {ξ : SourceSpace Ω (WindowSpace t₁ t₂) μ 2 → SourceSpace Ω (WindowSpace t₁ t₂) μ 2}

/-- **Stationarity-free LTI Envelope Extremal Principle**. -/
theorem lti_envelope_extremal_principle (hA : A ∈ closure (stabilitySet μ A 𝒜))
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) (WindowSpace t₁ t₂)) :
    sSup ((fun A' ↦ costFunctional μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) A' (ξ A') T) ''
        stabilitySet μ A 𝒜) =
      costFunctional μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) A (ξ A) T := by
  have := separableSpace_windowSpace t₁ t₂
  exact envelope_extremal_principle μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) T hA hξ

/-- Specialization of `lti_envelope_extremal_principle` when $A \in \mathcal{A}$. -/
theorem lti_envelope_extremal_principle_of_mem (hA : A ∈ 𝒜)
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) (WindowSpace t₁ t₂)) :
    sSup ((fun A' ↦ costFunctional μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) A' (ξ A') T) ''
        stabilitySet μ A 𝒜) =
      costFunctional μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) A (ξ A) T := by
  have := separableSpace_windowSpace t₁ t₂
  exact envelope_extremal_principle_of_mem μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) T hA hξ

/-- Normal-equation characterization for LTI envelope cost minimizers. -/
theorem lti_isEnvelopeCostMinimizer_iff_normalEq (hA : A ∈ closure (stabilitySet μ A 𝒜))
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    (T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) (WindowSpace t₁ t₂)) :
    IsEnvelopeCostMinimizer μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) 𝒜 A ξ T₀ ↔
      normalOpDual μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) A (ξ A) T₀ =
        crossDual μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) A (ξ A) := by
  have := separableSpace_windowSpace t₁ t₂
  exact isEnvelopeCostMinimizer_iff_normalEq μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) hA hξ T₀

/-- Unique minimal-Hilbert–Schmidt-norm LTI envelope cost minimizer. -/
theorem lti_existsUnique_minNorm_minimizer (hA : A ∈ closure (stabilitySet μ A 𝒜))
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    (hrange : crossDual μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) A (ξ A) ∈
      Set.range (normalOpDual μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) A (ξ A))) :
    ∃! T₀ : HilbertSchmidtOp ℝ (StrongDual ℝ H) (WindowSpace t₁ t₂),
      IsEnvelopeCostMinimizer μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) 𝒜 A ξ T₀ ∧
        ∀ T, IsEnvelopeCostMinimizer μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) 𝒜 A ξ T → ‖T₀‖ ≤ ‖T‖ := by
  have := separableSpace_windowSpace t₁ t₂
  exact existsUnique_minNorm_envelopeMinimizer_of_mem_range μ
    (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) hA hξ hrange

/-- **WSS spectral domination to LTI environment covariance domination**: if
$\widehat{K}_Z(\omega) - \widehat{K}_{Z'}(\omega) \succeq 0$ for Lebesgue-a.e. $\omega$, then
under any admissible baseline $\xi$ the observed joint output covariances of `Z'` and `Z`
satisfy $\Sigma_{(Y^{Z'}, X^{Z'})} \preceq \Sigma_{(Y^Z, X^Z)}$ on $[t_1, t_2]$. -/
theorem covOp_jointOut_restrictWSS_le_of_ae_posSemidef [SigmaFinite μ]
    (sys : RepresentationSystem (WindowSpace t₁ t₂) H V₂ 2)
    (Z Z' : WSSProcess Ω μ 2)
    {𝒮 : Set (SourceSpace Ω (WindowSpace t₁ t₂) μ 2)}
    {covξ : WithLp 2 (Fin 2 → WindowSpace t₁ t₂) →L[ℝ] WithLp 2 (Fin 2 → WindowSpace t₁ t₂)}
    {ξ : SourceSpace Ω (WindowSpace t₁ t₂) μ 2 → SourceSpace Ω (WindowSpace t₁ t₂) μ 2}
    (hξ : IsAdmissibleBaseline μ 𝒮 covξ ξ)
    (hZ' : restrictWSS Z' t₁ t₂ ∈ 𝒮) (hZ : restrictWSS Z t₁ t₂ ∈ 𝒮)
    (hpsd : ∀ᵐ ω ∂volume, (matrixFourierTransform Z.K ω -
      matrixFourierTransform Z'.K ω).PosSemidef) :
    MeasureTheory.covOp μ (jointOut μ sys (restrictWSS Z' t₁ t₂) (ξ (restrictWSS Z' t₁ t₂))) ≤
      MeasureTheory.covOp μ (jointOut μ sys (restrictWSS Z t₁ t₂) (ξ (restrictWSS Z t₁ t₂))) :=
  covOp_jointOut_le_of_covOp_le μ sys hξ hZ' hZ
    (covOp_restrictWSS_le_of_ae_posSemidef Z Z' t₁ t₂ hpsd)

/-- Specialization of `covOp_jointOut_restrictWSS_le_of_ae_posSemidef` to `ltiRepSystem`. -/
theorem lti_covOp_jointOut_restrictWSS_le_of_ae_posSemidef [SigmaFinite μ]
    (Z Z' : WSSProcess Ω μ 2)
    {𝒮 : Set (SourceSpace Ω (WindowSpace t₁ t₂) μ 2)}
    (hξ : IsAdmissibleBaseline μ 𝒮 covξ ξ)
    (hZ' : restrictWSS Z' t₁ t₂ ∈ 𝒮) (hZ : restrictWSS Z t₁ t₂ ∈ 𝒮)
    (hpsd : ∀ᵐ ω ∂volume, (matrixFourierTransform Z.K ω -
      matrixFourierTransform Z'.K ω).PosSemidef) :
    let sys := ltiRepSystem t₁ t₂ h hh φ hφ Ψ J
    MeasureTheory.covOp μ (jointOut μ sys (restrictWSS Z' t₁ t₂) (ξ (restrictWSS Z' t₁ t₂))) ≤
      MeasureTheory.covOp μ (jointOut μ sys (restrictWSS Z t₁ t₂) (ξ (restrictWSS Z t₁ t₂))) :=
  covOp_jointOut_restrictWSS_le_of_ae_posSemidef μ t₁ t₂
    (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) Z Z' hξ hZ' hZ hpsd

/-- **WSS-driven LTI extremal inequality and worst-case principle**: if
$Z|_{[t_1, t_2]} \in \mathcal{A}$ and $Z'|_{[t_1, t_2]} \in \mathcal{A}$ with
$\widehat{K}_Z - \widehat{K}_{Z'} \succeq 0$ a.e., then `Z'` lies in the LTI stability set of `Z`
and its LTI reconstruction cost is bounded by that of `Z`, while the supremum over the stability
set equals the cost at `Z`. -/
theorem lti_wss_envelope_extremal_principle [SigmaFinite μ]
    (Z Z' : WSSProcess Ω μ 2) (hZ : restrictWSS Z t₁ t₂ ∈ 𝒜) (hZ' : restrictWSS Z' t₁ t₂ ∈ 𝒜)
    (hξ : IsAdmissibleBaseline μ (closure 𝒜) covξ ξ)
    (hpsd : ∀ᵐ ω ∂volume, (matrixFourierTransform Z.K ω -
      matrixFourierTransform Z'.K ω).PosSemidef)
    (T : HilbertSchmidtOp ℝ (StrongDual ℝ H) (WindowSpace t₁ t₂)) :
    let sys := ltiRepSystem t₁ t₂ h hh φ hφ Ψ J
    restrictWSS Z' t₁ t₂ ∈ stabilitySet μ (restrictWSS Z t₁ t₂) 𝒜 ∧
      costFunctional μ sys (restrictWSS Z' t₁ t₂) (ξ (restrictWSS Z' t₁ t₂)) T ≤
        costFunctional μ sys (restrictWSS Z t₁ t₂) (ξ (restrictWSS Z t₁ t₂)) T ∧
      sSup ((fun A' ↦ costFunctional μ sys A' (ξ A') T) ''
          stabilitySet μ (restrictWSS Z t₁ t₂) 𝒜) =
        costFunctional μ sys (restrictWSS Z t₁ t₂) (ξ (restrictWSS Z t₁ t₂)) T := by
  have := separableSpace_windowSpace t₁ t₂
  have hmem := mem_stabilitySet_wss_of_ae_posSemidef Z Z' t₁ t₂ hZ' hpsd
  have hsup := lti_envelope_extremal_principle_of_mem μ t₁ t₂ h hh φ hφ Ψ J hZ hξ T
  have hle := costFunctional_le_of_mem_stabilitySet μ (ltiRepSystem t₁ t₂ h hh φ hφ Ψ J) T
    (IsAdmissibleBaseline.mono μ hξ (Set.insert_subset_iff.mpr
      ⟨subset_closure hZ, (stabilitySet_subset μ _ _).trans subset_closure⟩)) hmem
  exact ⟨hmem, hle, hsup⟩

end LTIExtremal
end EnvironmentDominationAndExtremal
end Papers.arxiv_2602_03330
end
