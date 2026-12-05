module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Platon Promyslov, "Smoothness of the
   survival probability in models with a random environment: the annuity and mixed cases",
   arXiv:2608.06565, https://arxiv.org/abs/2608.06565. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_06565.AnnuityMixed
public import Papers.arxiv_2608_06565.Counterexample
public import PaperLib.Probability.Diffusion.AffineResolvent.Wronskian
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Fundamental Eigenfunction Asymptotics, $L^\infty$ Resolvent Regularity, and Corollaries

This module completes the formalization of Platon Promyslov's paper (`arXiv:2608.06565`) under
standard Lean axioms:

1. **Lemma `lem:asymptotics` (`lem_asymptotics`)**: 1-to-1 assembly of the $C^2(0, \infty)$ ODE
   properties, strict positivity and monotonicity, negative Wronskian and Liouville identity,
   infinity asymptotics `ψ_↓(v) ~ C_↓ v^{ρ_-}`, and boundary asymptotics at `0⁺` across the drift
   regimes `c < 0`, `c ≥ 0`, `c > 0`, and `c = 0`.
2. **Literal $L^\infty(0, \infty)$ resolvent mapping (`lem:LtoC`)**:
   `contDiffOn_one_resolvent_of_memLp`, `contDiffOn_two_resolvent_of_memLp`, and
   `affineDiffOp_resolvent_eq_of_memLp` formulated directly in terms of
   `MemLp f ⊤ (volume.restrict (Ioi 0))`.
3. **Strict-positivity ruin-time equivalence and `Φ_i(0+)` limit characterization**:
   `survivalProb_eq_probReal_forall_gt_zero` and `tendsto_survivalProb_zero_iff`.
4. **Non-life order reduction, non-constant annuity witness, and positive-drift counterexample**:
   `survivalProb_orderReduction_nonlife`, `exists_nonconstant_annuity_orderReduction_witness`, and
   `prop_counterexample_of_pos_drift`.
-/

public section

noncomputable section

namespace Papers.arxiv_2608_06565

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Asymptotics

/-! ### 1. Asymptotics and Wronskian Properties of Fundamental Solutions (`lem:asymptotics`) -/

section FundamentalAsymptotics

universe u

/-- **Lemma `lem:asymptotics`**: complete properties of the fundamental solutions `ψ_↑`
(`affineEigenUp`) and `ψ_↓` (`affineEigenDown`) of `(L^0 - λ) ψ = 0` on `(0, ∞)` for `σ > 0` and
`λ > 0`, covering `C^2(0, ∞)` regularity, fundamental system spanning and linear independence,
strict positivity and monotonicity, negative Wronskian and Liouville formula, characteristic
equation roots, infinity asymptotics `ψ_↓(v) ~ C_↓ v^{ρ_-}` (`ψ_↓(v) → 0` and boundedness at
infinity), and boundary asymptotics at `0⁺` across all drift regimes (`c < 0`, `c ≥ 0`, `c > 0`,
and `c = 0`). -/
theorem lem_asymptotics (a c σ lam : ℝ) (hσ : 0 < σ) (hlam : 0 < lam) :
    (ContDiffOn ℝ 2 (affineEigenUp a c σ lam) (Ioi 0) ∧
      ContDiffOn ℝ 2 (affineEigenDown a c σ lam) (Ioi 0) ∧
      (∀ u ∈ Ioi (0 : ℝ),
        affineDiffOp a c σ (affineEigenUp a c σ lam) u - lam * affineEigenUp a c σ lam u = 0) ∧
      (∀ u ∈ Ioi (0 : ℝ),
        affineDiffOp a c σ (affineEigenDown a c σ lam) u -
          lam * affineEigenDown a c σ lam u = 0) ∧
      (∀ {ψ : ℝ → ℝ}, ContDiffOn ℝ 2 ψ (Ioi 0) →
        (∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0) →
        ∃ α β : ℝ, ∀ u ∈ Ioi (0 : ℝ),
          ψ u = α * affineEigenUp a c σ lam u + β * affineEigenDown a c σ lam u) ∧
      (∀ {α β : ℝ},
        (∀ u ∈ Ioi (0 : ℝ),
          α * affineEigenUp a c σ lam u + β * affineEigenDown a c σ lam u = 0) →
        α = 0 ∧ β = 0)) ∧
    ((∀ u ∈ Ioi (0 : ℝ), 0 < affineEigenUp a c σ lam u ∧ 0 < affineEigenDown a c σ lam u) ∧
      StrictMonoOn (affineEigenUp a c σ lam) (Ioi 0) ∧
      StrictAntiOn (affineEigenDown a c σ lam) (Ioi 0)) ∧
    ((∀ v ∈ Ioi (0 : ℝ),
        affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) v < 0) ∧
      affineWronskianConst a c σ lam < 0 ∧
      (∀ v ∈ Ioi (0 : ℝ),
        affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) v =
          affineWronskianConst a c σ lam * v ^ (-2 * a / σ ^ 2) *
            Real.exp (affineDriftParam c σ / v))) ∧
    (Tendsto (fun v ↦ affineEigenDown a c σ lam v / v ^ affineCharRootNeg a σ lam) atTop
        (𝓝 (affineDownConst a c σ lam)) ∧
      Tendsto (affineEigenDown a c σ lam) atTop (𝓝 0) ∧
      (∃ M : ℝ, ∀ v ∈ Ici (1 : ℝ), |affineEigenDown a c σ lam v| ≤ M) ∧
      0 < affineDownConst a c σ lam ∧
      affineCharPoly a σ lam (affineCharRootNeg a σ lam) = 0 ∧
      affineCharPoly a σ lam (affineCharRootPos a σ lam) = 0 ∧
      affineCharRootNeg a σ lam < 0 ∧
      affineCharRootNeg a σ lam < affineCharRootPos a σ lam) ∧
    (c < 0 →
      0 < affineUpConst a c σ lam ∧
      0 < affineZeroLimitConst a c σ lam ∧
      ((fun u ↦ affineEigenUp a c σ lam u /
          (affineUpConst a c σ lam * u ^ affineBoundaryExp a σ *
            Real.exp (-affineDriftScale c σ / u)) - 1) =O[𝓝[>] 0] id ∧
        Tendsto (affineEigenUp a c σ lam) (𝓝[>] 0) (𝓝 0)) ∧
      Tendsto (affineEigenDown a c σ lam) (𝓝[>] 0) (𝓝 (affineZeroLimitConst a c σ lam))) ∧
    (0 ≤ c →
      Tendsto (affineEigenDown a c σ lam) (𝓝[>] 0) atTop ∧
      ∀ (Ω : Type u) (W : ℝ≥0 → Ω → ℝ) {u : ℝ}, 0 < u → ∀ ω,
        affineKillingTime a c σ u W ω = ⊤) ∧
    (0 < c →
      0 < affineZeroLimitConst a c σ lam ∧
      Tendsto (affineEigenUp a c σ lam) (𝓝[>] 0) (𝓝 (affineZeroLimitConst a c σ lam)) ∧
      (∀ {ψ : ℝ → ℝ}, ContDiffOn ℝ 2 ψ (Ioi 0) →
        (∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0) →
        (∃ M, ∀ u ∈ Ioo (0 : ℝ) 1, |ψ u| ≤ M) →
        ∃ α : ℝ, ∀ u ∈ Ioi (0 : ℝ), ψ u = α * affineEigenUp a c σ lam u) ∧
      (∀ {ψ : ℝ → ℝ}, ContDiffOn ℝ 2 ψ (Ioi 0) →
        (∀ u ∈ Ioi (0 : ℝ), affineDiffOp a c σ ψ u - lam * ψ u = 0) →
        (¬ ∃ α : ℝ, ∀ u ∈ Ioi (0 : ℝ), ψ u = α * affineEigenUp a c σ lam u) →
        ∃ C : ℝ, C ≠ 0 ∧ Tendsto (fun u : ℝ ↦
          ψ u / (u ^ affineBoundaryExp a σ * Real.exp (2 * c / (σ ^ 2 * u))))
          (𝓝[>] 0) (𝓝 C))) ∧
    (c = 0 →
      0 < affineCharRootPos a σ lam ∧
      ∀ u : ℝ,
        affineEigenUp a 0 σ lam u = u ^ affineCharRootPos a σ lam ∧
        affineEigenDown a 0 σ lam u = u ^ affineCharRootNeg a σ lam) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨contDiffOn_affineEigenUp a c σ lam hσ hlam,
      contDiffOn_affineEigenDown a c σ lam hσ hlam,
      fun _ hu ↦ affineDiffOp_affineEigenUp a c σ lam hσ hlam hu,
      fun _ hu ↦ affineDiffOp_affineEigenDown a c σ lam hσ hlam hu,
      fun hcd hode ↦ exists_eq_add_smul_of_ode a c σ lam hσ hlam hcd hode, ?_⟩
    intro α β hlin
    have hu₁ : (1 : ℝ) ∈ Ioi (0 : ℝ) := zero_lt_one
    have hd_up : HasDerivAt (affineEigenUp a c σ lam)
        (deriv (affineEigenUp a c σ lam) 1) 1 :=
      (((contDiffOn_affineEigenUp a c σ lam hσ hlam).contDiffAt
        (isOpen_Ioi.mem_nhds hu₁)).differentiableAt (by norm_num)).hasDerivAt
    have hd_dn : HasDerivAt (affineEigenDown a c σ lam)
        (deriv (affineEigenDown a c σ lam) 1) 1 :=
      (((contDiffOn_affineEigenDown a c σ lam hσ hlam).contDiffAt
        (isOpen_Ioi.mem_nhds hu₁)).differentiableAt (by norm_num)).hasDerivAt
    have hev0 : (fun u ↦ α * affineEigenUp a c σ lam u + β * affineEigenDown a c σ lam u) =ᶠ[𝓝 1]
        fun _ ↦ (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hu₁) fun u hu ↦ hlin u hu
    have hval0 : α * affineEigenUp a c σ lam 1 + β * affineEigenDown a c σ lam 1 = 0 := hlin 1 hu₁
    have hder0 : α * deriv (affineEigenUp a c σ lam) 1 +
        β * deriv (affineEigenDown a c σ lam) 1 = 0 := by
      have hd := (hd_up.const_mul α).fun_add (hd_dn.const_mul β)
      rw [← hd.deriv, hev0.deriv_eq, deriv_const]
    have hW1 : affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) 1 ≠ 0 :=
      (affineWronskian_neg a c σ lam hσ hlam hu₁).ne
    have hαW : α * affineWronskian (affineEigenUp a c σ lam) (affineEigenDown a c σ lam) 1 = 0 := by
      rw [affineWronskian_apply]
      calc α * (affineEigenUp a c σ lam 1 * deriv (affineEigenDown a c σ lam) 1 -
              deriv (affineEigenUp a c σ lam) 1 * affineEigenDown a c σ lam 1)
          = (α * affineEigenUp a c σ lam 1) * deriv (affineEigenDown a c σ lam) 1 -
              (α * deriv (affineEigenUp a c σ lam) 1) * affineEigenDown a c σ lam 1 := by ring
        _ = (-(β * affineEigenDown a c σ lam 1)) * deriv (affineEigenDown a c σ lam) 1 -
              (-(β * deriv (affineEigenDown a c σ lam) 1)) *
                affineEigenDown a c σ lam 1 := by
              rw [eq_neg_of_add_eq_zero_left hval0, eq_neg_of_add_eq_zero_left hder0]
        _ = 0 := by ring
    have hα : α = 0 := (mul_eq_zero.mp hαW).resolve_right hW1
    rw [hα, zero_mul, zero_add] at hval0
    exact ⟨hα, (mul_eq_zero.mp hval0).resolve_right
      (affineEigenDown_pos a c σ lam hσ hlam hu₁).ne'⟩
  · exact ⟨fun _ hu ↦
        ⟨affineEigenUp_pos a c σ lam hσ hlam hu, affineEigenDown_pos a c σ lam hσ hlam hu⟩,
      strictMonoOn_affineEigenUp a c σ lam hσ hlam,
      strictAntiOn_affineEigenDown a c σ lam hσ hlam⟩
  · exact ⟨fun _ hv ↦ affineWronskian_neg a c σ lam hσ hlam hv,
      affineWronskianConst_neg a c σ lam hσ hlam,
      fun _ hv ↦ affineWronskian_eq_liouville a c σ lam hσ hlam hv⟩
  · exact ⟨tendsto_affineEigenDown_atTop a c σ lam hσ hlam,
      tendsto_affineEigenDown_atTop_zero a c σ lam hσ hlam,
      ⟨affineEigenDown a c σ lam 1, fun v hv ↦ by
        have hv0 : (0 : ℝ) < v := lt_of_lt_of_le zero_lt_one hv
        rw [abs_of_pos (affineEigenDown_pos a c σ lam hσ hlam hv0)]
        rcases eq_or_lt_of_le hv with rfl | hv1
        · exact le_rfl
        · exact (strictAntiOn_affineEigenDown a c σ lam hσ hlam zero_lt_one hv0 hv1).le⟩,
      (affineConsts_pos a c σ lam hσ hlam).2.1,
      affineCharPoly_rootNeg a hσ hlam,
      affineCharPoly_rootPos a hσ hlam,
      affineCharRootNeg_lt_zero a hσ hlam,
      (affineCharRootNeg_lt_rootStar_lt_rootPos a hσ hlam).1.trans
        (affineCharRootNeg_lt_rootStar_lt_rootPos a hσ hlam).2⟩
  · intro hc
    exact ⟨(affineConsts_pos a c σ lam hσ hlam).1 hc.ne,
      (affineConsts_pos a c σ lam hσ hlam).2.2 hc.ne,
      isBigO_affineEigenUp_zero_of_neg a c σ lam hσ hlam hc,
      tendsto_affineEigenDown_zero_of_neg a c σ lam hσ hlam hc⟩
  · intro hc
    exact ⟨tendsto_affineEigenDown_zero_of_nonneg a c σ lam hσ hlam hc,
      fun Ω W {u} hu ω ↦ affineKillingTime_eq_top_of_nonneg hc σ hu W ω⟩
  · intro hc
    exact ⟨(affineConsts_pos a c σ lam hσ hlam).2.2 hc.ne',
      tendsto_affineEigenUp_zero_of_pos a c σ lam hσ hlam hc,
      fun hcd hode hbdd ↦ eq_smul_affineEigenUp_of_bounded_zero a c σ lam hσ hlam hc hcd hode hbdd,
      fun hcd hode hnon ↦ tendsto_nonproportional_zero_of_pos a c σ lam hσ hlam hc hcd hode hnon⟩
  · intro _
    exact ⟨affineCharRootPos_pos a hσ hlam,
      fun u ↦ ⟨affineEigenUp_zero_drift a σ lam u, affineEigenDown_zero_drift a σ lam u⟩⟩

end FundamentalAsymptotics

/-! ### 2. Literal $L^\infty(0, \infty)$ Mapping Properties of the Resolvent (`lem:LtoC`) -/

section MemLpResolvent

variable {E : Type*} [Fintype E] [DecidableEq E]

private lemma ae_abs_le_of_memLp_top {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioi 0))) :
    ∃ M : ℝ, ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M := by
  have hlt : eLpNormEssSup f (volume.restrict (Ioi 0)) < ⊤ := by
    have h1 := hf.eLpNorm_lt_top
    rw [eLpNorm_exponent_top] at h1
    · exact h1
    · exact hf.aestronglyMeasurable
  refine ⟨(eLpNormEssSup f (volume.restrict (Ioi 0))).toReal, ?_⟩
  filter_upwards [ae_le_eLpNormEssSup (f := f) (μ := volume.restrict (Ioi 0))] with v hv
  rw [Real.eNorm_eq_ofReal_abs] at hv
  exact (ENNReal.ofReal_le_iff_le_toReal hlt.ne).mp hv

private lemma forall_abs_le_of_continuousOn_of_ae {f : ℝ → ℝ} {M : ℝ}
    (hf_cont : ContinuousOn f (Ioi 0))
    (hae : ∀ᵐ v ∂(volume.restrict (Ioi 0)), |f v| ≤ M) :
    ∀ v ∈ Ioi (0 : ℝ), |f v| ≤ M := by
  intro v hv
  by_contra hlt; push Not at hlt
  have hcont_at : ContinuousAt (fun x : ℝ ↦ |f x|) v :=
    (hf_cont.continuousAt (isOpen_Ioi.mem_nhds hv)).norm
  have hU_nhds : Ioi (0 : ℝ) ∩ {x : ℝ | M < |f x|} ∈ 𝓝 v :=
    Filter.inter_mem (isOpen_Ioi.mem_nhds hv) (hcont_at.preimage_mem_nhds (Ioi_mem_nhds hlt))
  have hpos :
      volume (interior (Ioi (0 : ℝ) ∩ {x : ℝ | M < |f x|})) ≠ 0 :=
    isOpen_interior.measure_ne_zero volume ⟨v, mem_interior_iff_mem_nhds.mpr hU_nhds⟩
  have hnull : (volume.restrict (Ioi 0)) {x : ℝ | ¬ |f x| ≤ M} = 0 := ae_iff.mp hae
  rw [Measure.restrict_apply' measurableSet_Ioi] at hnull
  have hsub : interior (Ioi (0 : ℝ) ∩ {x : ℝ | M < |f x|}) ⊆
      {x : ℝ | ¬ |f x| ≤ M} ∩ Ioi 0 := fun x hx ↦ by
    have hmem := interior_subset hx
    exact ⟨not_le.mpr hmem.2, hmem.1⟩
  exact hpos (measure_mono_null hsub hnull)

/-- **Lemma `lem:LtoC` (first part)**: for any `f ∈ L^∞(0, ∞)`
(`MemLp f ⊤ (volume.restrict (Ioi 0))`), `K_i[f]` belongs to `C^1(0, ∞)`. -/
theorem contDiffOn_one_resolvent_of_memLp (env : RegimeEnv E) (i : E) {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioi 0))) :
    ContDiffOn ℝ 1
      (affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f)
      (Ioi 0) :=
  contDiffOn_one_resolvent env i hf.aestronglyMeasurable (ae_abs_le_of_memLp_top hf)

/-- **Lemma `lem:LtoC` (second part, regularity)**: if `f ∈ L^∞(0, ∞)` is continuous on `(0, ∞)`,
then `K_i[f]` belongs to `C^2(0, ∞)`. -/
theorem contDiffOn_two_resolvent_of_memLp (env : RegimeEnv E) (i : E) {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioi 0))) (hf_cont : ContinuousOn f (Ioi 0)) :
    ContDiffOn ℝ 2
      (affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f)
      (Ioi 0) := by
  obtain ⟨M, hae⟩ := ae_abs_le_of_memLp_top hf
  exact contDiffOn_two_resolvent env i hf_cont ⟨M, forall_abs_le_of_continuousOn_of_ae hf_cont hae⟩

/-- **Lemma `lem:LtoC` (second part, ODE identity)**: if `f ∈ L^∞(0, ∞)` is continuous on `(0, ∞)`,
then `(L_i^0 - λ̃_i) K_i[f](u) = -f(u)` for every `u > 0`. -/
theorem affineDiffOp_resolvent_eq_of_memLp (env : RegimeEnv E) (i : E) {f : ℝ → ℝ}
    (hf : MemLp f ⊤ (volume.restrict (Ioi 0))) (hf_cont : ContinuousOn f (Ioi 0))
    {u : ℝ} (hu : 0 < u) :
    affineDiffOp (env.a i) (env.c i) (env.sigma i)
        (affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f) u -
      totalEventRate env i *
        affineResolventOp (env.a i) (env.c i) (env.sigma i) (totalEventRate env i) f u =
      -f u := by
  obtain ⟨M, hae⟩ := ae_abs_le_of_memLp_top hf
  exact affineDiffOp_resolvent_eq env i hf_cont
    ⟨M, forall_abs_le_of_continuousOn_of_ae hf_cont hae⟩ hu

end MemLpResolvent

/-! ### 3. Strict-Positivity Ruin-Time Equivalence and Zero-Limit Characterization -/

section RuinAndZeroLimit

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- Equivalence between `Φ_i(u) = P(τ^{i, u} = ∞)` (defined via `t ≥ 0`) and
`P(∀ t > 0, X^{i, u}_t > 0)` for `u > 0`, since `X^{i, u}_0 = u > 0` almost surely. -/
theorem survivalProb_eq_probReal_forall_gt_zero (m : RandomEnvModel E Ω) (i : E) {u : ℝ}
    (hu : 0 < u) :
    m.survivalProb i u =
      m.P.real {ω | ∀ t : ℝ≥0, 0 < t → 0 < m.capitalProcess i u t ω} := by
  have heq_set : {ω | m.ruinTime i u ω = ⊤} =
      {ω | ∀ t : ℝ≥0, 0 < m.capitalProcess i u t ω} := by
    ext ω; exact m.ruinTime_eq_top_iff i u ω
  have hae_set : {ω | ∀ t : ℝ≥0, 0 < m.capitalProcess i u t ω} =ᵐ[m.P]
      {ω | ∀ t : ℝ≥0, 0 < t → 0 < m.capitalProcess i u t ω} := by
    filter_upwards [m.ae_pos_firstEventTime i] with ω hT
    refine ⟨fun h t _ ↦ h t, fun h t ↦ ?_⟩
    rcases eq_or_lt_of_le (zero_le (a := t)) with rfl | ht
    · rw [m.capitalProcess_preEvent i u (by simpa using hT),
        affineDiffusionPath_zero _ _ _ _ (m.W_zero ω)]
      exact hu
    · exact h t ht
  rw [m.survivalProb_apply, heq_set, measureReal_congr hae_set]

/-- Characterization of `lim_{u → 0⁺} Φ_i(u) = L` via `m.survZeroLimit i = L`. -/
theorem tendsto_survivalProb_zero_iff (m : RandomEnvModel E Ω) (i : E) (L : ℝ) :
    Tendsto (m.survivalProb i) (𝓝[>] 0) (𝓝 L) ↔ m.survZeroLimit i = L :=
  ⟨fun hL ↦ tendsto_nhds_unique (m.tendsto_survivalProb_zero i) hL,
   fun hL ↦ hL ▸ m.tendsto_survivalProb_zero i⟩

end RuinAndZeroLimit

/-! ### 4. Order-Reduction and Positive-Drift Counterexample Completions -/

section OrderReductionAndCounterexample

variable {E Ω : Type*} [Fintype E] [DecidableEq E] [MeasurableSpace E]
  [MeasurableSingletonClass E] [MeasurableSpace Ω]

/-- Scalar order-reduction corollary in the non-life exponential model
(`jumpDist i = negExpMeasure μ`): `m.survivalProb i` belongs to `C^3(0, ∞)` and satisfies
`nonlifeThirdOrderLHS = 0` on `(0, ∞)`. -/
theorem survivalProb_orderReduction_nonlife [Subsingleton E] (m : RandomEnvModel E Ω) (i : E)
    {μ : ℝ} (hμ : 0 < μ) (hF : m.env.jumpDist i = negExpMeasure μ) :
    ContDiffOn ℝ 3 (m.survivalProb i) (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ),
        nonlifeThirdOrderLHS (m.env.a i) (m.env.c i) (m.env.sigma i) (m.env.alpha i) μ
          (m.survivalProb i) u = 0 := by
  have hno_atom : ∀ z : ℝ, m.env.jumpDist i {z} = 0 := fun z ↦ by
    rw [hF, negExpMeasure_def, Measure.map_apply measurable_neg (measurableSet_singleton z),
      show (Neg.neg : ℝ → ℝ) ⁻¹' {z} = {-z} by ext x; simp, measure_singleton]
  have hΦ2 := contDiffOn_two_survivalProb_of_no_neg_atom_or_zero_limit m i
    (Or.inl fun z _ ↦ hno_atom z)
  have hbdd : ∀ x ∈ Ioi (0 : ℝ), |m.survivalProb i x| ≤ 1 := fun x _ ↦ by
    rw [abs_of_nonneg (m.bounds_survivalProb i x).1]; exact (m.bounds_survivalProb i x).2
  have hIDE : ∀ u ∈ Ioi (0 : ℝ),
      scalarIDELHS (m.env.a i) (m.env.c i) (m.env.sigma i) (m.env.alpha i) (negExpMeasure μ)
        (m.survivalProb i) u = 0 := fun u hu ↦ by
    rw [← hF]
    exact survivalProb_satisfies_scalarIDELHS m i hu
      (continuousAt_couplingOperator_of_no_atom m i (hno_atom (-u)) hu)
  exact orderReduction_nonlife (m.env.sigma_pos i) hμ hΦ2 hbdd hIDE

private def annuityExpWitnessEnv : RegimeEnv Unit where
  qMatrix := 0
  isMarkovGenerator := Matrix.isMarkovGenerator_zero
  a _ := 2
  sigma _ := 1
  sigma_pos _ := zero_lt_one
  c _ := -1
  alpha _ := 1
  alpha_pos _ := zero_lt_one
  jumpDist _ := expMeasure 1
  isProb_jumpDist _ := isProbabilityMeasure_expMeasure zero_lt_one
  jumpDist_zero _ := by
    have hsub : ({0} : Set ℝ) ⊆ (Ioi (0 : ℝ))ᶜ := fun x hx ↦ by
      simp only [mem_singleton_iff, mem_compl_iff, mem_Ioi] at hx ⊢
      linarith
    exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))

/-- Genuine non-constant annuity order-reduction witness: a single-regime (`Unit`) model with
negative drift `c = -1 < 0` and upward exponential jumps `expMeasure 1` satisfying `Φ(0+) = 0`,
strict positivity `Φ(u₀) > 0` for some `u₀ > 0`, strictly positive derivative `Φ'(u) > 0` at some
`u > 0` (by Lagrange's Mean Value Theorem), `C^3(0, ∞)` regularity, and `annuityThirdOrderLHS = 0`.
-/
theorem exists_nonconstant_annuity_orderReduction_witness :
    ∃ m : RandomEnvModel Unit (PathSpace Unit),
      m.env.c () < 0 ∧
      m.env.jumpDist () = expMeasure 1 ∧
      m.survZeroLimit () = 0 ∧
      (∃ u₀ > 0, 0 < m.survivalProb () u₀) ∧
      (∃ u > 0, 0 < deriv (m.survivalProb ()) u) ∧
      ContDiffOn ℝ 3 (m.survivalProb ()) (Ioi 0) ∧
      ∀ u ∈ Ioi (0 : ℝ),
        annuityThirdOrderLHS (m.env.a ()) (m.env.c ()) (m.env.sigma ()) (m.env.alpha ()) 1
          (m.survivalProb ()) u = 0 := by
  let m := canonicalRandomEnvModel annuityExpWitnessEnv
  have hc : m.env.c () < 0 := by simp [m, annuityExpWitnessEnv]
  have hF : m.env.jumpDist () = expMeasure 1 := by simp [m, annuityExpWitnessEnv]
  have hzero : m.survZeroLimit () = 0 := survZeroLimit_eq_zero_of_neg_drift m () hc
  have hnt : ∃ u₀ > 0, 0 < m.survivalProb () u₀ := by
    refine scalar_nontrivial_of_bdd_below m () (by norm_num [m, annuityExpWitnessEnv]) ⟨0, le_rfl,
      ?_⟩
    rw [hF, neg_zero]
    have hsub : Iio (0 : ℝ) ⊆ (Ioi (0 : ℝ))ᶜ := fun x hx ↦ by
      simp only [mem_Iio, mem_compl_iff, mem_Ioi] at hx ⊢
      linarith
    exact measure_mono_null hsub (ae_iff.mp (TauCeti.Probability.ae_pos_expMeasure 1))
  obtain ⟨u₀, hu₀, hΦ₀⟩ := hnt
  have hderiv_pos : ∃ u > 0, 0 < deriv (m.survivalProb ()) u := by
    have hlim : Tendsto (m.survivalProb ()) (𝓝[>] 0) (𝓝 0) :=
      hzero ▸ m.tendsto_survivalProb_zero ()
    have hne : (Ioo (0 : ℝ) u₀ ∩ {x : ℝ | m.survivalProb () x < m.survivalProb () u₀}).Nonempty :=
      Filter.nonempty_of_mem
        (Filter.inter_mem (Ioo_mem_nhdsGT hu₀) (hlim.eventually (Iio_mem_nhds hΦ₀)))
    obtain ⟨u₁, hu₁_mem, hΦ_lt⟩ := hne
    have hcont : ContinuousOn (m.survivalProb ()) (Icc u₁ u₀) :=
      (continuousOn_survivalProb m ()).mono fun _ hx ↦ lt_of_lt_of_le hu₁_mem.1 hx.1
    have hderiv : ∀ x ∈ Ioo u₁ u₀,
        HasDerivAt (m.survivalProb ()) (deriv (m.survivalProb ()) x) x := fun x hx ↦
      (differentiableAt_survivalProb m () (lt_trans hu₁_mem.1 hx.1)).hasDerivAt
    obtain ⟨u, hu_mem, hslope⟩ :=
      exists_hasDerivAt_eq_slope (m.survivalProb ()) (deriv (m.survivalProb ()))
        hu₁_mem.2 hcont hderiv
    refine ⟨u, lt_trans hu₁_mem.1 hu_mem.1, ?_⟩
    rw [hslope]
    exact div_pos (sub_pos.mpr hΦ_lt) (sub_pos.mpr hu₁_mem.2)
  obtain ⟨hC3, hODE⟩ := survivalProb_orderReduction_annuity m () zero_lt_one hF
  exact ⟨m, hc, hF, hzero, ⟨u₀, hu₀, hΦ₀⟩, hderiv_pos, hC3, hODE⟩

/-- Positive-drift corollary of `prop_counterexample`: in a single-regime (`[Subsingleton E]`)
non-trivial model with `c_i > 0` and an isolated negative jump atom `-b < 0` (`F_i.real {-b} > 0`),
`Φ_i` belongs to `C^1(0, ∞)`, `Φ_i''` has a strictly negative jump at `b`, and `Φ_i ∉ C^2(0, ∞)`.
-/
theorem prop_counterexample_of_pos_drift [Subsingleton E] (m : RandomEnvModel E Ω) (i : E)
    (hc : 0 < m.env.c i) (hnt : ∃ u₁ > 0, 0 < m.survivalProb i u₁) {b : ℝ} (hb : 0 < b)
    (hκ : 0 < (m.env.jumpDist i).real {-b})
    (hnoAtoms : ∀ᶠ z in 𝓝[≠] (-b), m.env.jumpDist i {z} = 0) :
    ContDiffOn ℝ 1 (m.survivalProb i) (Ioi 0) ∧ (∃ L_left L_right : ℝ,
      Tendsto (deriv (deriv (m.survivalProb i))) (𝓝[<] b) (𝓝 L_left) ∧
      Tendsto (deriv (deriv (m.survivalProb i))) (𝓝[>] b) (𝓝 L_right) ∧
      L_right - L_left = -(2 * m.env.alpha i * (m.env.jumpDist i).real {-b} *
        m.survZeroLimit i / (m.env.sigma i ^ 2 * b ^ 2)) ∧ L_right - L_left < 0) ∧
      Tendsto (fun h : ℝ ↦
        deriv (deriv (m.survivalProb i)) (b + h) - deriv (deriv (m.survivalProb i)) (b - h))
        (𝓝[>] 0) (𝓝 (-(2 * m.env.alpha i * (m.env.jumpDist i).real {-b} * m.survZeroLimit i /
          (m.env.sigma i ^ 2 * b ^ 2)))) ∧
      ¬ ContDiffOn ℝ 2 (m.survivalProb i) (Ioi 0) :=
  prop_counterexample m i hb hκ hnoAtoms (survZeroLimit_pos_of_pos_drift m i hc hnt)

end OrderReductionAndCounterexample

end Papers.arxiv_2608_06565
