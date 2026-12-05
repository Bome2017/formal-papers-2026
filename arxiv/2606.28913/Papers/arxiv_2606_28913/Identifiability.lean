module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Guo, Ji-Feng Zhang, "Distributed
   recursive binary identification under tampering and non-persistent excitation",
   arXiv:2606.28913, https://arxiv.org/abs/2606.28913. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticApproximation.MartingaleDifference
public import Papers.arxiv_2606_28913.Defs

/-!
# Local Identifiability Analysis and Martingale-Difference Noise Bounds

This module formalizes the local identifiability analysis for binary measurements under Byzantine
tampering (`\eqref{eq:multi_dist0}`, `\eqref{eq:multi_dist1}`, and the necessary condition
`p_i + q_i ≠ 1`) together with the bounded martingale-difference properties of the componentwise
measurement noise `ε_{k+1,i}` (`epsNoise`) and stacked noise vector `Ξ_{k+1}` (`stackedXi`),
under standard Lean axioms.
-/

namespace Papers.arxiv_2606_28913

open MeasureTheory ProbabilityTheory

public section

/-! ### Conditional Measurement Laws and Local Identifiability -/

private lemma integrable_s
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (i : Fin n) :
    Integrable (plant.s k i) μ := by
  refine Integrable.of_bound
    ((assump.hs_meas k i).mono (ℱ.le (k + 1))).aestronglyMeasurable 1 (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  rcases plant.hs_bit k i ω with hs | hs <;> simp [hs]

/-- Conditional expectation of the complementary tampered measurement `1 - s_{k+1,i}` given `ℱ_k`,
corresponding to `\Pr\{s_{k+1,i} = 0 \mid \mathcal{F}_k\} = (p_i + q_i - 1) F_{k,i}(C -
\theta^\top \varphi_{k,i}) + 1 - q_i` (`\eqref{eq:multi_dist0}`). -/
theorem condExp_one_sub_s_ae_eq
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (i : Fin n) :
    μ[(fun ω ↦ 1 - plant.s k i ω) | ℱ k] =ᵐ[μ] fun ω ↦
      (tp.p i + tp.q i - 1) * assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ) +
        1 - tp.q i := by
  have hsub : μ[(fun _ : Ω ↦ (1 : ℝ)) - plant.s k i | ℱ k] =ᵐ[μ]
      μ[(fun _ : Ω ↦ (1 : ℝ)) | ℱ k] - μ[plant.s k i | ℱ k] :=
    condExp_sub (integrable_const (1 : ℝ)) (integrable_s assump k i) (ℱ k)
  change μ[(fun _ : Ω ↦ (1 : ℝ)) - plant.s k i | ℱ k] =ᵐ[μ] _
  filter_upwards [hsub, assump.hs_condExp k i] with ω hω hsω
  rw [condExp_const (ℱ.le k) (1 : ℝ)] at hω
  simp only [Pi.sub_apply] at hω
  rw [hω, hsω]
  ring

/-- Conditional expectation of the tampered binary measurement `s_{k+1,i}` given `ℱ_k`,
corresponding to `\Pr\{s_{k+1,i} = 1 \mid \mathcal{F}_k\} = (1 - (p_i + q_i)) F_{k,i}(C -
\theta^\top \varphi_{k,i}) + q_i` (`\eqref{eq:multi_dist1}`). -/
theorem condExp_s_ae_eq
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (i : Fin n) :
    μ[(fun ω ↦ plant.s k i ω) | ℱ k] =ᵐ[μ] fun ω ↦
      (1 - (tp.p i + tp.q i)) * assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ) +
        tp.q i :=
  assump.hs_condExp k i

/-- Necessity of `p_i + q_i ≠ 1` for local identifiability: when `p_i + q_i = 1`, the conditional
success probability `(1 - (p_i + q_i)) F_{k,i}(C - \langle \varphi_{k,i}, \theta \rangle) + q_i`
reduces identically to `q_i` and carries no dependence on `θ`. -/
theorem condExp_s_independent_of_theta_of_add_eq_one {p : ℕ}
    {p_i q_i C : ℝ} {F_ki : ℝ → ℝ} (hpq : p_i + q_i = 1)
    (φ_ki θ : EuclideanSpace ℝ (Fin p)) :
    (1 - (p_i + q_i)) * F_ki (C - inner ℝ φ_ki θ) + q_i = q_i := by
  rw [hpq]
  ring

/-! ### Pathwise Bounds and Martingale-Difference Properties of `epsNoise` and `stackedXi` -/

/-- Almost-everywhere (in fact, everywhere under the model assumptions) unit bound
`|\varepsilon_{k+1,i}| \le 1` on the scalar measurement-noise innovation. -/
theorem abs_epsNoise_le_one
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (i : Fin n) (ω : Ω) :
    |epsNoise tp plant assump.F ω k i| ≤ 1 := by
  rw [epsNoise_def]
  obtain ⟨hp0, hp1⟩ := tp.hp i
  obtain ⟨hq0, hq1⟩ := tp.hq i
  obtain ⟨hF0, hF1⟩ := assump.hF_range k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ)
  rcases plant.hs_bit k i ω with hs | hs <;> rw [hs] <;>
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩

/-- Coordinatewise `ℓ^∞` bound `|\Xi_{k+1,i}| \le 1` on the stacked measurement-noise vector. -/
theorem abs_stackedXi_apply_le_one
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (ω : Ω) (i : Fin n) :
    |(stackedXi tp plant assump.F ω k).ofLp i| ≤ 1 := by
  rw [stackedXi_apply]
  exact abs_epsNoise_le_one assump k i ω

/-- Euclidean norm bound `\|\Xi_{k+1}\|_2 \le \sqrt{n}` on the stacked measurement-noise
vector. -/
theorem norm_stackedXi_le
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (ω : Ω) :
    ‖stackedXi tp plant assump.F ω k‖ ≤ Real.sqrt (n : ℝ) := by
  refine Real.le_sqrt_of_sq_le ?_
  rw [EuclideanSpace.norm_sq_eq]
  have hterm : ∀ i : Fin n, ‖(stackedXi tp plant assump.F ω k).ofLp i‖ ^ 2 ≤ (1 : ℝ) := by
    intro i
    rw [Real.norm_eq_abs]
    have hi := abs_stackedXi_apply_le_one assump k ω i
    nlinarith [abs_nonneg ((stackedXi tp plant assump.F ω k).ofLp i)]
  calc
    ∑ i : Fin n, ‖(stackedXi tp plant assump.F ω k).ofLp i‖ ^ 2
      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ ↦ hterm i
    _ = (n : ℝ) := by simp

private lemma stronglyMeasurable_uncurry_real {Ω : Type*} (m : MeasurableSpace Ω)
    {u : ℝ → Ω → ℝ} (hu_cont : ∀ ω : Ω, Continuous fun x : ℝ ↦ u x ω)
    (h : ∀ x : ℝ, StronglyMeasurable[m] (u x)) :
    StronglyMeasurable[(inferInstance : MeasurableSpace ℝ).prod m] (Function.uncurry u) :=
  @stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable Ω ℝ ℝ _ _ _ _ _ _ _ m u hu_cont h

private lemma stronglyMeasurable_predictable_mean
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ k] (fun ω ↦
      (1 - (tp.p i + tp.q i)) * assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ) +
        tp.q i) := by
  have hjoint := stronglyMeasurable_uncurry_real (ℱ k)
    (fun ω ↦ continuous_iff_continuousAt.mpr fun x ↦ (assump.hF_deriv k i ω x).continuousAt)
    (fun x ↦ assump.hF_meas k i x)
  have harg : StronglyMeasurable[ℱ k] (fun ω ↦ plant.C - inner ℝ (plant.φ k i ω) plant.θ) :=
    (continuous_const.sub (continuous_id.inner continuous_const)).comp_stronglyMeasurable
      (assump.hφ_meas k i)
  have hcomp : StronglyMeasurable[ℱ k]
      (fun ω ↦ assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ)) :=
    hjoint.comp_measurable (harg.measurable.prodMk measurable_id)
  exact (hcomp.const_mul (1 - (tp.p i + tp.q i))).add stronglyMeasurable_const

/-- Strong `ℱ_{k+1}`-measurability of the scalar measurement-noise innovation `ε_{k+1,i}`. -/
theorem stronglyMeasurable_epsNoise
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (i : Fin n) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ epsNoise tp plant assump.F ω k i) := by
  have hpred := (stronglyMeasurable_predictable_mean assump k i).mono (ℱ.mono (Nat.le_succ k))
  have hfn : (fun ω ↦ epsNoise tp plant assump.F ω k i) =
      (fun ω ↦ (1 - (tp.p i + tp.q i)) *
        assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ) + tp.q i) -
        plant.s k i := by
    ext ω
    rfl
  rw [hfn]
  exact hpred.sub (assump.hs_meas k i)

/-- `μ`-integrability of the scalar measurement-noise innovation `ε_{k+1,i}`. -/
theorem integrable_epsNoise
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (i : Fin n) :
    Integrable (fun ω ↦ epsNoise tp plant assump.F ω k i) μ := by
  refine Integrable.of_bound
    ((stronglyMeasurable_epsNoise assump k i).mono (ℱ.le (k + 1))).aestronglyMeasurable 1
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_epsNoise_le_one assump k i ω

/-- Zero conditional expectation `\mathbb{E}[\varepsilon_{k+1,i} \mid \mathcal{F}_k] = 0`
almost everywhere. -/
theorem condExp_epsNoise_ae_eq_zero
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) (i : Fin n) :
    μ[(fun ω ↦ epsNoise tp plant assump.F ω k i) | ℱ k] =ᵐ[μ] 0 := by
  let g : Ω → ℝ := fun ω ↦
    (1 - (tp.p i + tp.q i)) * assump.F k i ω (plant.C - inner ℝ (plant.φ k i ω) plant.θ) +
      tp.q i
  have hg_meas : StronglyMeasurable[ℱ k] g := stronglyMeasurable_predictable_mean assump k i
  have hg_int : Integrable g μ := by
    have heq : g = (fun ω ↦ epsNoise tp plant assump.F ω k i) + plant.s k i := by
      ext ω
      simp only [g, epsNoise_def, Pi.add_apply]
      ring
    rw [heq]
    exact (integrable_epsNoise assump k i).add (integrable_s assump k i)
  have hsub : μ[g - plant.s k i | ℱ k] =ᵐ[μ] μ[g | ℱ k] - μ[plant.s k i | ℱ k] :=
    condExp_sub hg_int (integrable_s assump k i) (ℱ k)
  have hcond_g : μ[g | ℱ k] = g := condExp_of_stronglyMeasurable (ℱ.le k) hg_meas hg_int
  have hfn : (fun ω ↦ epsNoise tp plant assump.F ω k i) = g - plant.s k i := by
    ext ω
    rfl
  rw [hfn]
  filter_upwards [hsub, assump.hs_condExp k i] with ω hω hsω
  rw [hcond_g] at hω
  simp only [Pi.sub_apply, Pi.zero_apply] at hω ⊢
  rw [hω, hsω, sub_self]

/-- The componentwise measurement noise `k \mapsto \varepsilon_{k+1,i}` is a real
martingale-difference sequence with respect to `(ℱ, μ)`. -/
theorem isMartingaleDifference_epsNoise
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (i : Fin n) :
    MeasureTheory.IsMartingaleDifference (fun k ω ↦ epsNoise tp plant assump.F ω k i) ℱ μ :=
  isMartingaleDifference_iff.mpr
    ⟨fun k ↦ stronglyMeasurable_epsNoise assump k i,
      fun k ↦ integrable_epsNoise assump k i,
      fun k ↦ condExp_epsNoise_ae_eq_zero assump k i⟩

private lemma stackedXi_eq_sum_single {Ω : Type*} {n p : ℕ}
    (tp : TamperingParams n) (plant : LinearBinaryPlant Ω n p)
    (F : ℕ → Fin n → Ω → ℝ → ℝ) (ω : Ω) (k : ℕ) :
    stackedXi tp plant F ω k =
      ∑ i : Fin n, epsNoise tp plant F ω k i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [stackedXi_apply, Pi.single_apply, Finset.sum_apply]

/-- Strong `ℱ_{k+1}`-measurability of the stacked measurement-noise vector `\Xi_{k+1}`. -/
theorem stronglyMeasurable_stackedXi
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) :
    StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ stackedXi tp plant assump.F ω k) := by
  have hsum : (fun ω ↦ stackedXi tp plant assump.F ω k) =
      ∑ i : Fin n, fun ω ↦ epsNoise tp plant assump.F ω k i • EuclideanSpace.single i (1 : ℝ) := by
    ext ω
    simp [stackedXi_eq_sum_single]
  rw [hsum]
  exact Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦
    (stronglyMeasurable_epsNoise assump k i).smul_const (EuclideanSpace.single i (1 : ℝ))

/-- `μ`-integrability of the stacked measurement-noise vector `\Xi_{k+1}`. -/
theorem integrable_stackedXi
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) :
    Integrable (fun ω ↦ stackedXi tp plant assump.F ω k) μ := by
  refine Integrable.of_bound
    ((stronglyMeasurable_stackedXi assump k).mono (ℱ.le (k + 1))).aestronglyMeasurable
    (Real.sqrt (n : ℝ)) (ae_of_all _ fun ω ↦ ?_)
  exact norm_stackedXi_le assump k ω

/-- Zero conditional expectation `\mathbb{E}[\Xi_{k+1} \mid \mathcal{F}_k] = 0` almost
everywhere. -/
theorem condExp_stackedXi_ae_eq_zero
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant)
    (k : ℕ) :
    μ[(fun ω ↦ stackedXi tp plant assump.F ω k) | ℱ k] =ᵐ[μ] 0 := by
  have hsum : (fun ω ↦ stackedXi tp plant assump.F ω k) =
      ∑ i : Fin n, fun ω ↦ epsNoise tp plant assump.F ω k i • EuclideanSpace.single i (1 : ℝ) := by
    ext ω
    simp [stackedXi_eq_sum_single]
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      Integrable (fun ω ↦ epsNoise tp plant assump.F ω k i • EuclideanSpace.single i (1 : ℝ)) μ :=
    fun i _ ↦ (integrable_epsNoise assump k i).smul_const (EuclideanSpace.single i (1 : ℝ))
  have hterm : ∀ i : Fin n,
      μ[(fun ω ↦ epsNoise tp plant assump.F ω k i • EuclideanSpace.single i (1 : ℝ)) | ℱ k]
        =ᵐ[μ] 0 := by
    intro i
    let L : ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) :=
      ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single i (1 : ℝ))
    have hL : (fun ω ↦ L (epsNoise tp plant assump.F ω k i)) =
        fun ω ↦ epsNoise tp plant assump.F ω k i • EuclideanSpace.single i (1 : ℝ) := rfl
    rw [← hL]
    filter_upwards [(L.comp_condExp_comm (m := ℱ k) (integrable_epsNoise assump k i)).symm,
      condExp_epsNoise_ae_eq_zero assump k i] with ω h1 h2
    change μ[⇑L ∘ fun ω' ↦ epsNoise tp plant assump.F ω' k i | ℱ k] ω = 0
    simp only [Pi.zero_apply] at h1 h2
    rw [h1, Function.comp_apply, h2, map_zero]
  rw [hsum]
  filter_upwards [condExp_finsetSum hint (ℱ k), ae_all_iff.mpr hterm] with ω hcsum hterms
  simp only [Pi.zero_apply] at hcsum hterms ⊢
  rw [hcsum, Finset.sum_apply, Finset.sum_eq_zero fun i _ ↦ hterms i]

/-- The stacked measurement-noise sequence `k \mapsto \Xi_{k+1}` is an `ℝ^n`-valued
martingale-difference sequence with respect to `(ℱ, μ)`. -/
theorem isMartingaleDifference_stackedXi
    {Ω : Type*} [m₀ : MeasurableSpace Ω] [StandardBorelSpace Ω] {n p : ℕ}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m₀}
    {comm : CommunicationGraph n} {tp : TamperingParams n}
    {paramSet : ParameterSet p} {plant : LinearBinaryPlant Ω n p}
    (assump : StochasticModelAssumptions μ ℱ comm tp paramSet plant) :
    MeasureTheory.IsMartingaleDifference
      (fun k ω ↦ stackedXi tp plant assump.F ω k) ℱ μ :=
  isMartingaleDifference_iff.mpr
    ⟨fun k ↦ stronglyMeasurable_stackedXi assump k,
      fun k ↦ integrable_stackedXi assump k,
      fun k ↦ condExp_stackedXi_ae_eq_zero assump k⟩

end

end Papers.arxiv_2606_28913
