module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mickaël D. Chekroun, Valerio Lucarini,
   "Ruelle--Pollicott Theory for Metastable Systems: A Unified Framework for Tipping
   Transitions", arXiv:2609.02614 (v1), https://arxiv.org/abs/2609.02614. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02614.FrequencyCorrelation
import Mathlib.Analysis.Complex.RealDeriv
import TauCeti.Analysis.Normed.Operator.Resolvent.Perturbation
import TauCeti.Analysis.Semigroups.BoundedGenerator.Basic
import TauCeti.Analysis.Semigroups.Generator.Uniqueness
import TauCeti.Probability.Density

/-!
# Frequency-Resolved Susceptibility, Pairwise Interference, and Order-2 Jordan Witness

Formalizes the perturbation-response part of Sections 2.3 and 2.4 of Chekroun and Lucarini
(`arXiv:2609.02614v1`):

1. **Resolvent derivatives & correlation response (Eqs. 39--42)**: `resolventDerivTerm`, bounded
   (`hasDerivAt_resolvent_vadd`) and unbounded (`hasDerivAt_resolvent_apply_of_pert`) resolvent
   derivatives, full frequency-resolved linear response `hasDerivAt_corrTransform_resolvent`,
   `freqResponseResidue`, `freqResidualResolvent`, and `resolventDerivTerm_eq_blocks`.
2. **Pairwise interference & resonance collisions (Eqs. 43--45)**: `partialFraction_two_poles`,
   `semisimple_cross_pole_regrouping`, `resolventDerivTerm_semisimple_pole_resolved`, and
   `orderTwo_susceptibility_vs_orderOne_ratio`.
3. **Order-2 Jordan non-vacuity witness**: `exists_orderTwo_jordan_rpWindow` on `Fin 3` (`λ = -1`,
   pole order `2` with `N ≠ 0`, `N² = 0`, `𝒜_{0,1}^f = 0`, and `ℛ_{0,1}^f(B) = 2`).

All statements and proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology TauCeti TauCeti.Contour TauCeti.Semigroups
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2609_02614

section FrequencySensitivity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Resolvent derivative term** `𝒢_{f,g}^B(z) = μ(f^c R(z; K) B R(z; K) g^c)` (Eq. 40). -/
def resolventDerivTerm (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (f g : Lp ℂ 2 μ) (z : ℂ) (hRz : W.generator.resolvent z (centeredObs μ g) ∈ B.domain) : ℂ :=
  pairL2 μ (centeredObs μ f)
    (W.generator.resolvent z (B ⟨W.generator.resolvent z (centeredObs μ g), hRz⟩))

theorem resolventDerivTerm_def (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (f g : Lp ℂ 2 μ) (z : ℂ) (hRz : W.generator.resolvent z (centeredObs μ g) ∈ B.domain) :
    resolventDerivTerm W B f g z hRz =
      pairL2 μ (centeredObs μ f)
        (W.generator.resolvent z (B ⟨W.generator.resolvent z (centeredObs μ g), hRz⟩)) := by
  rw [resolventDerivTerm]

/-- **First-order resolvent derivative identity (Eq. 39)** for bounded perturbations
`K + ε B`: `∂_ε R(z; K + ε B) |_{ε=0} = R(z; K) B R(z; K)`. -/
theorem hasDerivAt_resolvent_vadd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [CompleteSpace E] (A : E →ₗ.[ℂ] E) (B : E →L[ℂ] E) {z : ℂ} (hz : z ∈ A.resolventSet) :
    HasDerivAt
      (fun ε : ℝ ↦ ((((ε : ℂ) • B : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ A).resolvent z)
      (A.resolvent z * B * A.resolvent z) 0 := by
  let M : E →L[ℂ] E := B * A.resolvent z
  let r : ℝ := ‖A.resolvent z‖
  have hnorm_inv : ∀ ε : ℝ, |ε| * ‖M‖ ≤ 1 / 2 → ‖Ring.inverse (1 - (ε : ℂ) • M)‖ ≤ 2 :=
    fun ε hε ↦ by
      have hlt : ‖(ε : ℂ) • M‖ < 1 := by
        rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; linarith
      have hid : (1 - (ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) = 1 :=
        Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one hlt)
      have hsplit : Ring.inverse (1 - (ε : ℂ) • M) =
          1 + ((ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) := by
        calc Ring.inverse (1 - (ε : ℂ) • M)
            = (1 - (ε : ℂ) • M + (ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) := by simp
          _ = (1 - (ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) +
                ((ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) := add_mul _ _ _
          _ = 1 + ((ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) := by rw [hid]
      have hle : ‖Ring.inverse (1 - (ε : ℂ) • M)‖ ≤
          1 + (1 / 2 : ℝ) * ‖Ring.inverse (1 - (ε : ℂ) • M)‖ := by
        calc ‖Ring.inverse (1 - (ε : ℂ) • M)‖
            = ‖1 + ((ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M)‖ := by
              conv_lhs => rw [hsplit]
          _ ≤ ‖(1 : E →L[ℂ] E)‖ + ‖((ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M)‖ :=
              norm_add_le _ _
          _ ≤ 1 + ‖(ε : ℂ) • M‖ * ‖Ring.inverse (1 - (ε : ℂ) • M)‖ :=
              add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _)
          _ ≤ 1 + (1 / 2 : ℝ) * ‖Ring.inverse (1 - (ε : ℂ) • M)‖ := by
              gcongr; rwa [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      linarith
  have hderiv_inv : HasDerivAt (fun ε : ℝ ↦ Ring.inverse (1 - (ε : ℂ) • M)) M 0 := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have hbound : ∃ δ : ℝ, 0 < δ ∧ ∀ ε : ℝ, |ε| < δ → |ε| * ‖M‖ ≤ 1 / 2 := by
      rcases eq_or_lt_of_le (norm_nonneg M) with h0 | hpos
      · exact ⟨1, zero_lt_one, fun ε _ ↦ by rw [← h0, mul_zero]; norm_num⟩
      · exact ⟨(2 * ‖M‖)⁻¹, by positivity, fun ε hε ↦
          (mul_le_mul_of_nonneg_right hε.le hpos.le).trans_eq (by field_simp [hpos.ne'])⟩
    obtain ⟨δ, hδ0, hδ⟩ := hbound
    refine Asymptotics.IsLittleO.of_bound fun c hc ↦ ?_
    have hδ' : 0 < min δ (c / (2 * (‖M‖ * ‖M‖) + 1)) :=
      lt_min hδ0 (div_pos hc (by positivity))
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ'] with ε hε
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hε
    have hεM : |ε| * ‖M‖ ≤ 1 / 2 := hδ ε (hε.trans_le (min_le_left _ _))
    have hlt : ‖(ε : ℂ) • M‖ < 1 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]; linarith
    have hid : (1 - (ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) = 1 :=
      Ring.mul_inverse_cancel _ (isUnit_one_sub_of_norm_lt_one hlt)
    have h1 : Ring.inverse (1 - (ε : ℂ) • M) - 1 =
        ((ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) := by
      calc Ring.inverse (1 - (ε : ℂ) • M) - 1
          = 1 * Ring.inverse (1 - (ε : ℂ) • M) -
              (1 - (ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) := by
            rw [one_mul, hid]
        _ = (1 - (1 - (ε : ℂ) • M)) * Ring.inverse (1 - (ε : ℂ) • M) := (sub_mul _ _ _).symm
        _ = ((ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) := by simp
    have hrem : Ring.inverse (1 - (ε : ℂ) • M) - 1 - (ε : ℂ) • M =
        ((ε : ℂ) * (ε : ℂ)) • (M * M * Ring.inverse (1 - (ε : ℂ) • M)) := by
      calc Ring.inverse (1 - (ε : ℂ) • M) - 1 - (ε : ℂ) • M
          = ((ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M) - ((ε : ℂ) • M) * 1 := by
            rw [h1, mul_one]
        _ = ((ε : ℂ) • M) * (Ring.inverse (1 - (ε : ℂ) • M) - 1) := (mul_sub _ _ _).symm
        _ = ((ε : ℂ) • M) * (((ε : ℂ) • M) * Ring.inverse (1 - (ε : ℂ) • M)) := by rw [h1]
        _ = ((ε : ℂ) * (ε : ℂ)) • (M * M * Ring.inverse (1 - (ε : ℂ) • M)) := by
            simp only [M, smul_mul_assoc, mul_smul_comm, smul_smul, mul_assoc]
    rw [zero_add, Complex.ofReal_zero, zero_smul, sub_zero, Ring.inverse_one,
      ← algebraMap_smul ℂ ε M, Complex.coe_algebraMap, hrem, norm_smul, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, mul_assoc]
    calc |ε| * (|ε| * ‖M * M * Ring.inverse (1 - (ε : ℂ) • M)‖)
        ≤ |ε| * (|ε| * (‖M‖ * ‖M‖ * 2)) := by
          gcongr
          exact (norm_mul_le _ _).trans
            (mul_le_mul (norm_mul_le _ _) (hnorm_inv ε hεM) (norm_nonneg _) (by positivity))
      _ ≤ |ε| * c := by
          gcongr
          have h1' : |ε| ≤ c / (2 * (‖M‖ * ‖M‖) + 1) := (hε.trans_le (min_le_right _ _)).le
          calc |ε| * (‖M‖ * ‖M‖ * 2)
              ≤ (c / (2 * (‖M‖ * ‖M‖) + 1)) * (2 * (‖M‖ * ‖M‖)) := by
                rw [mul_comm (‖M‖ * ‖M‖) 2]; gcongr
            _ ≤ c := by
                rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
                nlinarith [norm_nonneg M]
      _ = c * ‖ε‖ := by rw [Real.norm_eq_abs, mul_comm]
  have hev : (fun ε : ℝ ↦ A.resolvent z * Ring.inverse (1 - (ε : ℂ) • M)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ((((ε : ℂ) • B : E →L[ℂ] E) : E →ₗ[ℂ] E) +ᵥ A).resolvent z := by
    have hsmall : ∀ᶠ ε : ℝ in 𝓝 (0 : ℝ), ‖(ε : ℂ) • B‖ * r < 1 :=
      (((Complex.continuous_ofReal.smul continuous_const).norm).mul continuous_const).continuousAt
        |>.eventually_lt continuousAt_const (by simp)
    filter_upwards [hsmall] with ε hε
    have hres := ContinuousLinearMap.resolvent_vadd ((ε : ℂ) • B) hz (r := r) le_rfl hε
    simpa [M, smul_mul_assoc] using hres.symm
  have hcomp := ((hasDerivAt_const (0 : ℝ) (A.resolvent z)).mul hderiv_inv).congr_of_eventuallyEq
    hev.symm
  simpa [mul_assoc, M] using hcomp

/-- **Unbounded resolvent derivative identity (Eq. 39)** for a one-parameter family of generators
`genFam ε` differentiable at `x = R(z; K) y` with strong resolvent continuity. -/
theorem hasDerivAt_resolvent_apply_of_pert {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : E →ₗ.[ℂ] E) (genFam : ℝ → E →ₗ.[ℂ] E) {z : ℂ}
    (hz : z ∈ A.resolventSet) {y : E} (hxB : A.resolvent z y ∈ B.domain)
    (hgen0 : genFam 0 = A)
    (hres_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), z ∈ (genFam ε).resolventSet)
    (hdom_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), A.resolvent z y ∈ (genFam ε).domain)
    (hbd_ev : ∃ C : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ‖(genFam ε).resolvent z‖ ≤ C)
    (hderiv : HasDerivAt (fun ε : ℝ ↦ evalPMap (genFam ε) (A.resolvent z y))
      (B ⟨A.resolvent z y, hxB⟩) 0)
    (hstrong : Tendsto (fun ε : ℝ ↦ (genFam ε).resolvent z (B ⟨A.resolvent z y, hxB⟩))
      (𝓝 0) (𝓝 (A.resolvent z (B ⟨A.resolvent z y, hxB⟩)))) :
    HasDerivAt (fun ε : ℝ ↦ (genFam ε).resolvent z y)
      (A.resolvent z (B ⟨A.resolvent z y, hxB⟩)) 0 := by
  let x := A.resolvent z y; let Bx := B ⟨x, hxB⟩
  rw [hasDerivAt_iff_tendsto_slope]
  have h0 : (genFam 0).resolvent z y = x := by rw [hgen0]
  have hsl : Tendsto (fun ε : ℝ ↦ slope (fun s ↦ evalPMap (genFam s) x) 0 ε) (𝓝[≠] 0) (𝓝 Bx) :=
    hasDerivAt_iff_tendsto_slope.mp hderiv
  obtain ⟨C, hC⟩ := hbd_ev
  have hev :
      (fun ε : ℝ ↦ (genFam ε).resolvent z (slope (fun s ↦ evalPMap (genFam s) x) 0 ε)) =ᶠ[𝓝[≠] 0]
      slope (fun s ↦ (genFam s).resolvent z y) 0 := by
    filter_upwards [nhdsWithin_le_nhds hres_ev, nhdsWithin_le_nhds hdom_ev,
      self_mem_nhdsWithin] with ε hε hdom _
    have hidA : z • x - A ⟨x, LinearPMap.resolvent_mem_domain hz y⟩ = y :=
      LinearPMap.smul_sub_apply_resolvent hz y
    have hdiff : evalPMap (genFam ε) x - evalPMap (genFam 0) x =
        (genFam ε) ⟨x, hdom⟩ - A ⟨x, LinearPMap.resolvent_mem_domain hz y⟩ := by
      have h0dom : x ∈ (genFam 0).domain := hgen0 ▸ LinearPMap.resolvent_mem_domain hz y
      rw [evalPMap_of_mem _ hdom, evalPMap_of_mem _ h0dom]
      congr 1; cases hgen0; rfl
    have heq : (genFam ε).resolvent z y - x =
        (genFam ε).resolvent z (evalPMap (genFam ε) x - evalPMap (genFam 0) x) := by
      rw [hdiff]
      have hsub : (genFam ε) ⟨x, hdom⟩ - A ⟨x, LinearPMap.resolvent_mem_domain hz y⟩ =
          y - (z • x - (genFam ε) ⟨x, hdom⟩) := by
        conv_rhs => rw [← hidA]
        abel
      rw [hsub, map_sub, LinearPMap.resolvent_smul_sub_apply hε ⟨x, hdom⟩]
    rw [slope_def_module, slope_def_module, h0, heq, ← algebraMap_smul ℂ, map_smul,
      algebraMap_smul]
  refine Tendsto.congr' hev ?_
  have h1 : Tendsto (fun ε : ℝ ↦ (genFam ε).resolvent z
      (slope (fun s ↦ evalPMap (genFam s) x) 0 ε - Bx)) (𝓝[≠] 0) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm0 : Tendsto (fun ε : ℝ ↦
        C * ‖slope (fun s ↦ evalPMap (genFam s) x) 0 ε - Bx‖) (𝓝[≠] 0) (𝓝 0) := by
      simpa using (hsl.sub (tendsto_const_nhds (x := Bx))).norm.const_mul C
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hnorm0
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [nhdsWithin_le_nhds hC] with ε hεC
    exact (ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hεC (norm_nonneg _))
  have h2 : Tendsto (fun ε : ℝ ↦ (genFam ε).resolvent z Bx) (𝓝[≠] 0) (𝓝 (A.resolvent z Bx)) :=
    hstrong.mono_left nhdsWithin_le_nhds
  simpa [map_sub] using h1.add h2

end FrequencySensitivity

section MulBddHelper

variable {α : Type*} [MeasurableSpace α]

private lemma memLp_mul_bdd {μ : Measure α} (φ v : Lp ℂ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ x ∂μ, ‖(φ : α → ℂ) x‖ ≤ C) :
    MemLp (fun x ↦ (φ : α → ℂ) x * (v : α → ℂ) x) 2 μ := by
  have hm : AEStronglyMeasurable (fun x ↦ (φ : α → ℂ) x * (v : α → ℂ) x) μ :=
    (Lp.aestronglyMeasurable φ).mul (Lp.aestronglyMeasurable v)
  have hle : eLpNorm (fun x ↦ (φ : α → ℂ) x * (v : α → ℂ) x) 2 μ ≤
      eLpNorm ((C : ℂ) • (v : α → ℂ)) 2 μ := by
    refine eLpNorm_mono_ae hm ?_
    filter_upwards [hbd] with x hx
    rw [Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hC]
    exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)
  exact hle.trans_lt ((Lp.memLp v).const_smul (C : ℂ)).eLpNorm_lt_top

private def mulBddLp (μ : Measure α) (φ : Lp ℂ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ x ∂μ, ‖(φ : α → ℂ) x‖ ≤ C) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  let L : Lp ℂ 2 μ →ₗ[ℂ] Lp ℂ 2 μ :=
    { toFun := fun v ↦ (memLp_mul_bdd φ v hC hbd).toLp _
      map_add' := fun v₁ v₂ ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_bdd φ (v₁ + v₂) hC hbd).coeFn_toLp,
          Lp.coeFn_add ((memLp_mul_bdd φ v₁ hC hbd).toLp _)
            ((memLp_mul_bdd φ v₂ hC hbd).toLp _),
          (memLp_mul_bdd φ v₁ hC hbd).coeFn_toLp,
          (memLp_mul_bdd φ v₂ hC hbd).coeFn_toLp, Lp.coeFn_add v₁ v₂] with
          x hxs ha hx1 hx2 hv
        simp only [Pi.add_apply] at hxs ha hx1 hx2 hv; rw [hxs, ha, hx1, hx2, hv, mul_add]
      map_smul' := fun c v ↦ by
        apply Lp.ext
        filter_upwards [(memLp_mul_bdd φ (c • v) hC hbd).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_mul_bdd φ v hC hbd).toLp _),
          (memLp_mul_bdd φ v hC hbd).coeFn_toLp,
          Lp.coeFn_smul c v] with x hxs hsm hx1 hv
        simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul] at hxs hsm hx1 hv ⊢
        rw [hxs, hsm, hx1, hv]; ring }
  L.mkContinuous C fun v ↦ by
    change ‖(memLp_mul_bdd φ v hC hbd).toLp _‖ ≤ C * ‖v‖
    rw [Lp.norm_def, Lp.norm_def]
    have h1 : eLpNorm ((memLp_mul_bdd φ v hC hbd).toLp _ : α → ℂ) 2 μ ≤
        eLpNorm ((C : ℂ) • (v : α → ℂ)) 2 μ := by
      refine eLpNorm_mono_ae (Lp.aestronglyMeasurable _) ?_
      filter_upwards [(memLp_mul_bdd φ v hC hbd).coeFn_toLp, hbd] with x hx hφ
      rw [hx, Pi.smul_apply, smul_eq_mul, norm_mul, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg hC]
      exact mul_le_mul_of_nonneg_right hφ (norm_nonneg _)
    have h2 : (eLpNorm ((C : ℂ) • (v : α → ℂ)) 2 μ).toReal =
        C * (eLpNorm (v : α → ℂ) 2 μ).toReal := by
      rw [eLpNorm_const_smul, ENNReal.toReal_mul, eNorm_eq_nnNorm, ENNReal.coe_toReal,
        coe_nnNorm, Complex.norm_real, Real.norm_of_nonneg hC]
    exact (ENNReal.toReal_mono ((Lp.memLp v).const_smul (C : ℂ)).eLpNorm_lt_top.ne h1).trans_eq h2

private lemma mulBddLp_coeFn {μ : Measure α} (φ : Lp ℂ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ x ∂μ, ‖(φ : α → ℂ) x‖ ≤ C) (v : Lp ℂ 2 μ) :
    (mulBddLp μ φ hC hbd v : α → ℂ) =ᵐ[μ] fun x ↦ (φ : α → ℂ) x * (v : α → ℂ) x :=
  (memLp_mul_bdd φ v hC hbd).coeFn_toLp

end MulBddHelper

section FrequencySensitivity

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

private lemma l2Mean_mulBddLp (φ : Lp ℂ 2 μ) {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ᵐ x ∂μ, ‖(φ : α → ℂ) x‖ ≤ C) (v : Lp ℂ 2 μ) :
    l2Mean μ (mulBddLp μ φ hC hbd v) = pairL2 μ φ v := by
  rw [l2Mean_apply, pairL2_def]; exact integral_congr_ae (mulBddLp_coeFn φ hC hbd v)

/-- **Frequency-resolved linear response derivative (Eq. 41)**: for a perturbed curve `(μ_ε, K_ε)`
with resolvent stability and `R(z; K) g^c ∈ P.core`, differentiating
`ε ↦ ∫ (f - μ_ε(f)) R(z; K_ε)(g - μ_ε(g)) dμ_ε` at `ε = 0` equals
`-ℒ_B(u_{h_{f,g,z}}) + 𝒢_{f,g}^B(z)`, where `h_{f,g,z} = f^c R(z; K) g^c`.
Derives `∂_ε R(z; K_ε) g^c |_{ε=0} = R(z; K) B R(z; K) g^c` via
`hasDerivAt_resolvent_apply_of_pert`. -/
theorem PerturbedInvariantCurve.hasDerivAt_corrTransform_resolvent {W : RPWindow α μ}
    (P : PerturbedInvariantCurve W) {f g : Lp ℂ 2 μ} {z : ℂ}
    (hz : z ∈ W.generator.resolventSet)
    {Cf : ℝ} (hCf0 : 0 ≤ Cf) (hf_bd : ∀ᵐ x ∂μ, ‖(f : α → ℂ) x‖ ≤ Cf)
    (hRz_core : W.generator.resolvent z (centeredObs μ g) ∈ P.core)
    (huh : ∀ hfg : Lp ℂ 2 μ,
      ((hfg : α → ℂ) =ᵐ[μ] fun x ↦
        (centeredObs μ f : α → ℂ) x * (W.generator.resolvent z (centeredObs μ g) : α → ℂ) x) →
      W.poissonCorrector hfg ∈ P.core)
    (hres_ev : ∀ᶠ ε in 𝓝 (0 : ℝ), z ∈ (P.genFam ε).resolventSet)
    (hbd_ev : ∃ C : ℝ, ∀ᶠ ε in 𝓝 (0 : ℝ), ‖(P.genFam ε).resolvent z‖ ≤ C)
    (hstrong : ∀ y : Lp ℂ 2 μ,
      Tendsto (fun ε : ℝ ↦ (P.genFam ε).resolvent z y)
        (𝓝 0) (𝓝 (W.generator.resolvent z y))) :
    ∃ hfg : Lp ℂ 2 μ,
      ((hfg : α → ℂ) =ᵐ[μ] fun x ↦
        (centeredObs μ f : α → ℂ) x * (W.generator.resolvent z (centeredObs μ g) : α → ℂ) x) ∧
      ∃ hu : W.poissonCorrector hfg ∈ P.pertOp.domain,
        HasDerivAt
          (fun ε : ℝ ↦
            let mf := ∫ x, (f : α → ℂ) x ∂(P.measure ε)
            let mg := ∫ x, (g : α → ℂ) x ∂(P.measure ε)
            let rε := (P.genFam ε).resolvent z (g - Lp.const 2 μ mg)
            ∫ x, ((f : α → ℂ) x - mf) * (rε : α → ℂ) x ∂(P.measure ε))
          (-perturbationFunctional μ P.pertOp (W.poissonCorrector hfg) hu +
            resolventDerivTerm W P.pertOp f g z (P.core_le_dom hRz_core).2) 0 := by
  have hRz : W.generator.resolvent z (centeredObs μ g) ∈ P.pertOp.domain :=
    (P.core_le_dom hRz_core).2
  have hres_g : HasDerivAt (fun ε : ℝ ↦ (P.genFam ε).resolvent z (centeredObs μ g))
      (W.generator.resolvent z (P.pertOp ⟨W.generator.resolvent z (centeredObs μ g), hRz⟩)) 0 :=
    hasDerivAt_resolvent_apply_of_pert W.generator P.pertOp P.genFam hz hRz P.genFam_zero
      hres_ev (P.core_mem_genFam_dom _ hRz_core) hbd_ev (P.hasDerivAt_genFam _ hRz_core)
      (hstrong _)
  have hres_const : Tendsto (fun ε : ℝ ↦ (P.genFam ε).resolvent z (Lp.const 2 μ (1 : ℂ)))
      (𝓝 0) (𝓝 (W.generator.resolvent z (Lp.const 2 μ (1 : ℂ)))) :=
    hstrong (Lp.const 2 μ (1 : ℂ))
  have hfc_bd : ∀ᵐ x ∂μ, ‖(centeredObs μ f : α → ℂ) x‖ ≤ Cf + ‖l2Mean μ f‖ := by
    filter_upwards [hf_bd, Lp.coeFn_sub f (centeringProj μ f),
      Lp.coeFn_const 2 μ (l2Mean μ f)] with x hfx hxsub hxconst
    rw [centeredObs_def]; simp only [Pi.sub_apply] at hxsub
    rw [hxsub, centeringProj_apply, hxconst]
    exact (norm_sub_le _ _).trans (add_le_add hfx le_rfl)
  let Mfc := mulBddLp μ (centeredObs μ f) (add_nonneg hCf0 (norm_nonneg _)) hfc_bd
  let hfg : Lp ℂ 2 μ := Mfc (W.generator.resolvent z (centeredObs μ g))
  have hhfg_ae : (hfg : α → ℂ) =ᵐ[μ] fun x ↦
      (centeredObs μ f : α → ℂ) x * (W.generator.resolvent z (centeredObs μ g) : α → ℂ) x :=
    mulBddLp_coeFn (centeredObs μ f) (add_nonneg hCf0 (norm_nonneg _)) hfc_bd _
  have hu_core := huh hfg hhfg_ae
  refine ⟨hfg, hhfg_ae, (P.core_le_dom hu_core).2, ?_⟩
  let mf : ℝ → ℂ := fun ε ↦ ∫ x, (f : α → ℂ) x ∂(P.measure ε)
  let mg : ℝ → ℂ := fun ε ↦ ∫ x, (g : α → ℂ) x ∂(P.measure ε)
  have hdmf : HasDerivAt mf (P.responseFunctional f) 0 := P.hasDerivAt_integral f
  have hdmg : HasDerivAt mg (P.responseFunctional g) 0 := P.hasDerivAt_integral g
  have hmf0 : mf 0 = l2Mean μ f := by
    dsimp [mf]; rw [(P.integral_measure_eq_pairL2 f).self_of_nhds, P.relDensityLp_zero,
      pairL2_const_one_left]
  have hmg0 : mg 0 = l2Mean μ g := by
    dsimp [mg]; rw [(P.integral_measure_eq_pairL2 g).self_of_nhds, P.relDensityLp_zero,
      pairL2_const_one_left]
  have hconst_c : ∀ c : ℂ, Lp.const 2 μ c = c • Lp.const 2 μ (1 : ℂ) := fun c ↦ by
    change (Lp.constL 2 μ ℂ) c = c • (Lp.constL 2 μ ℂ) 1; rw [← map_smul, smul_eq_mul, mul_one]
  let rε : ℝ → Lp ℂ 2 μ := fun ε ↦ (P.genFam ε).resolvent z (g - Lp.const 2 μ (mg ε))
  have hr_eq : ∀ ε : ℝ, rε ε = (P.genFam ε).resolvent z (centeredObs μ g) -
      (mg ε - l2Mean μ g) • (P.genFam ε).resolvent z (Lp.const 2 μ (1 : ℂ)) := fun ε ↦ by
    have hg_eq : g - Lp.const 2 μ (mg ε) =
        centeredObs μ g - (mg ε - l2Mean μ g) • Lp.const 2 μ (1 : ℂ) := by
      rw [centeredObs_def, centeringProj_apply, hconst_c (l2Mean μ g), hconst_c (mg ε)]; module
    dsimp [rε]; rw [hg_eq, map_sub, map_smul]
  have hdr_sub : HasDerivAt
      (fun ε : ℝ ↦ (mg ε - l2Mean μ g) • (P.genFam ε).resolvent z (Lp.const 2 μ (1 : ℂ)))
      (P.responseFunctional g • W.generator.resolvent z (Lp.const 2 μ (1 : ℂ))) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hd_mg : Tendsto (fun ε : ℝ ↦ ((ε⁻¹ : ℂ) * (mg ε - l2Mean μ g))) (𝓝[≠] 0)
        (𝓝 (P.responseFunctional g)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hdmg.sub_const (l2Mean μ g))).congr fun ε ↦ by
        simp [slope_def_module, hmg0, Complex.real_smul]
    have hev : slope (fun ε : ℝ ↦
        (mg ε - l2Mean μ g) • (P.genFam ε).resolvent z (Lp.const 2 μ (1 : ℂ))) 0 =
        fun ε : ℝ ↦ ((ε⁻¹ : ℂ) * (mg ε - l2Mean μ g)) •
          (P.genFam ε).resolvent z (Lp.const 2 μ (1 : ℂ)) := funext fun ε ↦ by
      rw [slope_def_module, hmg0, sub_self, zero_smul, sub_zero, sub_zero, ← algebraMap_smul ℂ,
        smul_smul, Complex.coe_algebraMap, Complex.ofReal_inv]
    rw [hev]; exact hd_mg.smul (hres_const.mono_left nhdsWithin_le_nhds)
  have hdr : HasDerivAt rε
      (W.generator.resolvent z (P.pertOp ⟨W.generator.resolvent z (centeredObs μ g), hRz⟩) -
        P.responseFunctional g • W.generator.resolvent z (Lp.const 2 μ (1 : ℂ))) 0 :=
    (hres_g.sub hdr_sub).congr_of_eventuallyEq (Eventually.of_forall fun ε ↦ by
      simp only [Pi.sub_apply]; exact hr_eq ε)
  let u : ℝ → Lp ℂ 2 μ := fun ε ↦ Mfc (rε ε) - (mf ε - l2Mean μ f) • rε ε
  have hdu_sub : HasDerivAt (fun ε : ℝ ↦ (mf ε - l2Mean μ f) • rε ε)
      (P.responseFunctional f • W.generator.resolvent z (centeredObs μ g)) 0 := by
    rw [hasDerivAt_iff_tendsto_slope]
    have hd_mf : Tendsto (fun ε : ℝ ↦ ((ε⁻¹ : ℂ) * (mf ε - l2Mean μ f))) (𝓝[≠] 0)
        (𝓝 (P.responseFunctional f)) :=
      (hasDerivAt_iff_tendsto_slope.mp (hdmf.sub_const (l2Mean μ f))).congr fun ε ↦ by
        simp [slope_def_module, hmf0, Complex.real_smul]
    have hr0 : rε 0 = W.generator.resolvent z (centeredObs μ g) := by
      rw [hr_eq 0, hmg0, sub_self, zero_smul, sub_zero, P.genFam_zero]
    have hev : slope (fun ε : ℝ ↦ (mf ε - l2Mean μ f) • rε ε) 0 =
        fun ε : ℝ ↦ ((ε⁻¹ : ℂ) * (mf ε - l2Mean μ f)) • rε ε := funext fun ε ↦ by
      rw [slope_def_module, hmf0, sub_self, zero_smul, sub_zero, sub_zero, ← algebraMap_smul ℂ,
        smul_smul, Complex.coe_algebraMap, Complex.ofReal_inv]
    rw [hev]; exact hd_mf.smul (hr0 ▸ hdr.continuousAt.continuousWithinAt)
  have hdu := (((Mfc.restrictScalars ℝ).hasFDerivAt (x := rε 0)).comp_hasDerivAt 0 hdr).sub
    hdu_sub
  let pBL : Lp ℂ 2 μ →L[ℝ] (Lp ℂ 2 μ →L[ℝ] ℂ) := LinearMap.mkContinuous
    { toFun := fun v ↦ (pairL2BL μ v).restrictScalars ℝ,
      map_add' := fun _ _ ↦ by ext w; simp,
      map_smul' := fun _ _ ↦ by ext w; simp } 1 fun v ↦ ContinuousLinearMap.opNorm_le_bound _
      (mul_nonneg zero_le_one (norm_nonneg v)) fun w ↦ by
        simpa [pairL2BL_apply, one_mul] using norm_pairL2_le μ v w
  have hu0 : u 0 = hfg := by
    have hr0 : rε 0 = W.generator.resolvent z (centeredObs μ g) := by
      rw [hr_eq 0, hmg0, sub_self, zero_smul, sub_zero, P.genFam_zero]
    simp [u, hmf0, hr0, hfg]
  have hev_int : (fun ε : ℝ ↦ pBL (P.relDensityLp ε) (u ε)) =ᶠ[𝓝 (0 : ℝ)]
      fun ε : ℝ ↦ ∫ x, ((f : α → ℂ) x - mf ε) * (rε ε : α → ℂ) x ∂(P.measure ε) := by
    filter_upwards [P.relDensity_nonneg, P.measure_eq_withDensity, P.relDensityLp_ae] with
      ε hnn hm hae
    have hae_u : (u ε : α → ℂ) =ᵐ[μ] fun x ↦ ((f : α → ℂ) x - mf ε) * (rε ε : α → ℂ) x := by
      have hc_obs : (centeredObs μ f : α → ℂ) =ᵐ[μ] fun x ↦ (f : α → ℂ) x - l2Mean μ f := by
        rw [centeredObs_def]
        filter_upwards [Lp.coeFn_sub f (centeringProj μ f),
          Lp.coeFn_const 2 μ (l2Mean μ f)] with x hfc hc
        simp only [Pi.sub_apply] at hfc
        rw [hfc, centeringProj_apply, hc, Function.const_apply]
      filter_upwards [Lp.coeFn_sub (Mfc (rε ε)) ((mf ε - l2Mean μ f) • rε ε),
        mulBddLp_coeFn (centeredObs μ f) (add_nonneg hCf0 (norm_nonneg _)) hfc_bd (rε ε),
        Lp.coeFn_smul (mf ε - l2Mean μ f) (rε ε), hc_obs] with x hsub hM hsm hfc
      simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hsub hsm
      rw [hsub, hM, hsm, hfc]; ring
    have hae_meas := (hm ▸ withDensity_absolutelyContinuous _ _).ae_eq hae_u
    rw [← integral_congr_ae hae_meas]
    change pairL2BL μ (P.relDensityLp ε) (u ε) = _
    rw [pairL2BL_apply]
    have hme : AEMeasurable (P.relDensity ε) μ :=
      (Complex.continuous_re.comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable (P.relDensityLp ε))).aemeasurable.congr
        (hae.mono fun x hx ↦ by simp [hx])
    rw [hm, TauCeti.Probability.integral_withDensity_ofReal hme (ae_of_all μ hnn), pairL2_def]
    exact integral_congr_ae
      (hae.mono fun x hx ↦ by dsimp only at hx ⊢; rw [Complex.real_smul, ← hx])
  have hprod := (pBL.hasFDerivAt.comp_hasDerivAt 0 P.hasDerivAt_relDensityLp).clm_apply hdu
  dsimp only [Function.comp_def] at hprod
  rw [show (((fun x ↦ (Mfc.restrictScalars ℝ) (rε x)) -
      fun ε ↦ (mf ε - l2Mean μ f) • rε ε) 0) = u 0 from rfl] at hprod
  have h1 : pBL P.relDensityDot (u 0) =
      -perturbationFunctional μ P.pertOp (W.poissonCorrector hfg) (P.core_le_dom hu_core).2 := by
    rw [hu0]; change pairL2BL μ P.relDensityDot hfg = _
    rw [pairL2BL_apply, ← P.responseFunctional_def]
    exact linear_response_poisson_of_stationarity W P.pertOp P.responseFunctional
      P.responseFunctional_const_one hfg (P.core_le_dom hu_core).2
      (P.linearized_stationarity (W.poissonCorrector hfg) hu_core)
  have h2 : pBL (P.relDensityLp 0)
      ((Mfc.restrictScalars ℝ)
        (W.generator.resolvent z (P.pertOp ⟨W.generator.resolvent z (centeredObs μ g), hRz⟩) -
          P.responseFunctional g • W.generator.resolvent z (Lp.const 2 μ (1 : ℂ))) -
        P.responseFunctional f • W.generator.resolvent z (centeredObs μ g)) =
      resolventDerivTerm W P.pertOp f g z hRz := by
    change pairL2BL μ (P.relDensityLp 0) _ = _
    dsimp only [ContinuousLinearMap.coe_restrictScalars', Mfc]
    rw [P.relDensityLp_zero, pairL2BL_const_one]
    simp only [map_sub]
    rw [l2Mean_mulBddLp, l2Mean_mulBddLp, pairL2_smul_right,
      show W.generator.resolvent z (Lp.const 2 μ (1 : ℂ)) = z⁻¹ • Lp.const 2 μ (1 : ℂ) from by
        have := W.resolvent_centeringProj_eq hz (Lp.const 2 μ (1 : ℂ))
        simpa [centeringProj_const] using this,
      pairL2_smul_right, pairL2_const_one_right, l2Mean_centeredObs, mul_zero, mul_zero,
      sub_zero, map_smul, W.l2Mean_resolvent_centeredObs hz g, smul_zero, sub_zero,
      resolventDerivTerm_def]
  rw [h1, h2] at hprod
  exact hprod.congr_of_eventuallyEq hev_int.symm

/-- **Measure-contribution RP block expansion for `corrTransform` derivative (Eq. 41b,
`eq:measure_contribution_RP_frequency`)**: under `W.generator.domain ≤ P.pertOp.domain`,
the invariant-measure term `-ℒ_B(u_{h_{f,g,z}})` expands in the single-block RP sensitivity series
plus remainder. -/
theorem PerturbedInvariantCurve.corrTransform_deriv_measure_rp_expansion {W : RPWindow α μ}
    (P : PerturbedInvariantCurve W) (hdom : W.generator.domain ≤ P.pertOp.domain)
    (hfg : Lp ℂ 2 μ) :
    -perturbationFunctional μ P.pertOp (W.poissonCorrector hfg)
        (hdom (W.poissonCorrector_mem_domain hfg)) =
      (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        ((1 : ℂ) / (-W.resonance j) ^ (k + 1)) *
          rpResponseResidue W P.pertOp hfg j k
            (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ hfg) j k))) -
      perturbationFunctional μ P.pertOp (W.poissonRemainder (centeredObs μ hfg))
        (hdom (W.poissonRemainder_centeredObs_mem_domain hfg)) :=
  rp_sensitivity_residue_formula W P.pertOp hdom hfg

/-- **Frequency-resolved block-bilinear residue**
`𝔰_{j,k;ℓ,r}^{f,g}(B) = μ(f^c N_j^k Π_j B N_ℓ^r Π_ℓ g^c)` (Eq. 42c). -/
def freqResponseResidue (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (f g : Lp ℂ 2 μ) (j : Fin W.numBlocks) (k : ℕ) (ℓ : Fin W.numBlocks) (r : ℕ)
    (hlr : (W.nilp ℓ ^ r * W.proj ℓ) (centeredObs μ g) ∈ B.domain) : ℂ :=
  pairL2 μ (centeredObs μ f)
    ((W.nilp j ^ k * W.proj j) (B ⟨(W.nilp ℓ ^ r * W.proj ℓ) (centeredObs μ g), hlr⟩))

theorem freqResponseResidue_def (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (f g : Lp ℂ 2 μ) (j : Fin W.numBlocks) (k : ℕ) (ℓ : Fin W.numBlocks) (r : ℕ)
    (hlr : (W.nilp ℓ ^ r * W.proj ℓ) (centeredObs μ g) ∈ B.domain) :
    freqResponseResidue W B f g j k ℓ r hlr =
      pairL2 μ (centeredObs μ f)
        ((W.nilp j ^ k * W.proj j) (B ⟨(W.nilp ℓ ^ r * W.proj ℓ) (centeredObs μ g), hlr⟩)) := by
  rw [freqResponseResidue]

/-- **Residual frequency resolvent** `R_{N,res}(z; K) = R(z; K) (I - Π₀ - ∑_j Π_j)`. -/
def freqResidualResolvent (W : RPWindow α μ) (z : ℂ) : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ :=
  W.generator.resolvent z ∘L (1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j)

theorem freqResidualResolvent_def (W : RPWindow α μ) (z : ℂ) :
    freqResidualResolvent W z =
      W.generator.resolvent z ∘L (1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) := by
  rw [freqResidualResolvent]

/-- **Finite RP principal-part block sum** `∑_j ∑_k (z - λ_j)^{-(k+1)} N_j^k Π_j y`. -/
def freqBlockPart (W : RPWindow α μ) (z : ℂ) (y : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
    (((z - W.resonance j) ^ (k + 1))⁻¹) • ((W.nilp j ^ k * W.proj j) y)

theorem freqBlockPart_def (W : RPWindow α μ) (z : ℂ) (y : Lp ℂ 2 μ) :
    freqBlockPart W z y = ∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
      (((z - W.resonance j) ^ (k + 1))⁻¹) • ((W.nilp j ^ k * W.proj j) y) := by
  rw [freqBlockPart]

theorem freqBlockPart_add (W : RPWindow α μ) (z : ℂ) (y₁ y₂ : Lp ℂ 2 μ) :
    freqBlockPart W z (y₁ + y₂) = freqBlockPart W z y₁ + freqBlockPart W z y₂ := by
  simp only [freqBlockPart_def, map_add, smul_add, Finset.sum_add_distrib]

theorem freqBlockPart_centeredObs (W : RPWindow α μ) (z : ℂ) (y : Lp ℂ 2 μ) :
    freqBlockPart W z (centeredObs μ y) = freqBlockPart W z y := by
  simp only [freqBlockPart_def]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  have hkill : (W.nilp j ^ k * W.proj j) (centeringProj μ y) = 0 := by
    change (W.nilp j ^ k) (W.proj j (centeringProj μ y)) = 0
    rw [W.proj_centeringProj, map_zero]
  rw [centeredObs_def, map_sub, hkill, sub_zero]

theorem freqBlockPart_mem_domain (W : RPWindow α μ) (z : ℂ) (y : Lp ℂ 2 μ) :
    freqBlockPart W z y ∈ W.generator.domain :=
  W.generator.domain.sum_mem fun j _ ↦ W.generator.domain.sum_mem fun k _ ↦
    W.generator.domain.smul_mem _ (W.nilp_pow_mul_proj_mem_domain y j k)

/-- Exact splitting `R(z; K) g^c = freqBlockPart W z g^c + R_{N,res}(z) g^c`. -/
theorem RPWindow.resolvent_centeredObs_rp_split (W : RPWindow α μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (hzj : ∀ j : Fin W.numBlocks, z ≠ W.resonance j)
    (g : Lp ℂ 2 μ) :
    W.generator.resolvent z (centeredObs μ g) =
      (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        (((z - W.resonance j) ^ (k + 1))⁻¹) • ((W.nilp j ^ k * W.proj j) (centeredObs μ g))) +
      freqResidualResolvent W z (centeredObs μ g) := by
  let gc := centeredObs μ g
  have h1 : gc = (∑ j : Fin W.numBlocks, W.proj j gc) +
      (1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j) gc := by
    simp only [_root_.sub_apply, one_apply_eq_self, _root_.sum_apply]
    dsimp [gc]; rw [centeringProj_centeredObs, sub_zero]; abel
  conv_lhs => arg 2; change gc; rw [h1]
  rw [map_add, map_sum, freqResidualResolvent_def, ContinuousLinearMap.comp_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcp := congrArg (fun T : Lp ℂ 2 μ →L[ℂ] Lp ℂ 2 μ ↦ T gc) (W.resolvent_comp_proj j hz (hzj j))
  simpa [ContinuousLinearMap.comp_apply, _root_.sum_apply, _root_.smul_apply] using hcp

theorem freqResidualResolvent_centeredObs_mem_domain (W : RPWindow α μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (hzj : ∀ j : Fin W.numBlocks, z ≠ W.resonance j)
    (g : Lp ℂ 2 μ) :
    freqResidualResolvent W z (centeredObs μ g) ∈ W.generator.domain := by
  have heq : freqResidualResolvent W z (centeredObs μ g) =
      W.generator.resolvent z (centeredObs μ g) - freqBlockPart W z (centeredObs μ g) := by
    rw [eq_sub_iff_add_eq', freqBlockPart_def]
    exact (W.resolvent_centeredObs_rp_split hz hzj g).symm
  rw [heq]
  exact W.generator.domain.sub_mem (LinearPMap.resolvent_mem_domain hz _)
    (freqBlockPart_mem_domain W z _)

/-- **Residual frequency-sensitivity remainder `𝒢_{f,g,N}^B(z)` (Eqs. 42b, 44)**:
collects the three bilinear terms involving at least one residual resolvent `R_{N,res}(z)`. -/
def freqDerivRemainder (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (hzj : ∀ j : Fin W.numBlocks, z ≠ W.resonance j) : ℂ :=
  let rpR := freqBlockPart W z (centeredObs μ g)
  let remR := freqResidualResolvent W z (centeredObs μ g)
  have hrpR : rpR ∈ B.domain := hdom (freqBlockPart_mem_domain W z (centeredObs μ g))
  have hremR : remR ∈ B.domain := hdom (freqResidualResolvent_centeredObs_mem_domain W hz hzj g)
  pairL2 μ (centeredObs μ f) (freqBlockPart W z (B ⟨remR, hremR⟩)) +
    pairL2 μ (centeredObs μ f) (freqResidualResolvent W z (centeredObs μ (B ⟨rpR, hrpR⟩))) +
    pairL2 μ (centeredObs μ f) (freqResidualResolvent W z (centeredObs μ (B ⟨remR, hremR⟩)))

theorem freqDerivRemainder_def (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (hzj : ∀ j : Fin W.numBlocks, z ≠ W.resonance j) :
    freqDerivRemainder W B hdom f g hz hzj =
      pairL2 μ (centeredObs μ f) (freqBlockPart W z (B ⟨freqResidualResolvent W z (centeredObs μ g),
        hdom (freqResidualResolvent_centeredObs_mem_domain W hz hzj g)⟩)) +
      pairL2 μ (centeredObs μ f) (freqResidualResolvent W z (centeredObs μ
        (B ⟨freqBlockPart W z (centeredObs μ g),
          hdom (freqBlockPart_mem_domain W z (centeredObs μ g))⟩))) +
      pairL2 μ (centeredObs μ f) (freqResidualResolvent W z (centeredObs μ
        (B ⟨freqResidualResolvent W z (centeredObs μ g),
          hdom (freqResidualResolvent_centeredObs_mem_domain W hz hzj g)⟩))) := by
  rw [freqDerivRemainder]

/-- When an RP window is exact (`1 - Π₀ - ∑_j Π_j = 0`), `freqDerivRemainder` vanishes. -/
theorem freqDerivRemainder_eq_zero_of_exact (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain)
    (hexact : 1 - centeringProj μ - ∑ j : Fin W.numBlocks, W.proj j = 0)
    (f g : Lp ℂ 2 μ) {z : ℂ} (hz : z ∈ W.generator.resolventSet)
    (hzj : ∀ j : Fin W.numBlocks, z ≠ W.resonance j) :
    freqDerivRemainder W B hdom f g hz hzj = 0 := by
  have hrem0 : ∀ y : Lp ℂ 2 μ, freqResidualResolvent W z y = 0 := fun y ↦ by
    rw [freqResidualResolvent_def, hexact, ContinuousLinearMap.comp_zero, _root_.zero_apply]
  have hsub0 : (⟨freqResidualResolvent W z (centeredObs μ g),
      hdom (freqResidualResolvent_centeredObs_mem_domain W hz hzj g)⟩ : B.domain) = 0 :=
    Subtype.ext (hrem0 _)
  have hB0 : B ⟨freqResidualResolvent W z (centeredObs μ g),
      hdom (freqResidualResolvent_centeredObs_mem_domain W hz hzj g)⟩ = 0 := by
    rw [hsub0, B.map_zero]
  have hz_right : ∀ u : Lp ℂ 2 μ, pairL2 μ u 0 = 0 := fun u ↦ by
    rw [← pairL2BL_apply, map_zero]
  rw [freqDerivRemainder_def, hB0, hrem0, hrem0]
  simp only [freqBlockPart_def, smul_zero, map_zero, Finset.sum_const_zero, hz_right, add_zero]

/-- **Full block-bilinear decomposition of `𝒢_{f,g}^B(z)` (Eq. 42b)** for general RP windows
at any `z ∈ K.resolventSet \ {λ_j}`, retaining the exact residual `freqDerivRemainder`. -/
theorem resolventDerivTerm_eq_blocks (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (hzj : ∀ j : Fin W.numBlocks, z ≠ W.resonance j) :
    resolventDerivTerm W B f g z (hdom (LinearPMap.resolvent_mem_domain hz (centeredObs μ g))) =
      (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        ∑ ℓ : Fin W.numBlocks, ∑ r ∈ Finset.range (W.order ℓ),
          (((z - W.resonance j) ^ (k + 1))⁻¹ * ((z - W.resonance ℓ) ^ (r + 1))⁻¹) *
            freqResponseResidue W B f g j k ℓ r
              (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ g) ℓ r))) +
      freqDerivRemainder W B hdom f g hz hzj := by
  let gc := centeredObs μ g
  let rpR := freqBlockPart W z gc
  let remR := freqResidualResolvent W z gc
  have hrpR : rpR ∈ B.domain := hdom (freqBlockPart_mem_domain W z gc)
  have hremR : remR ∈ B.domain := hdom (freqResidualResolvent_centeredObs_mem_domain W hz hzj g)
  have hRg_split : (⟨W.generator.resolvent z gc,
      hdom (LinearPMap.resolvent_mem_domain hz gc)⟩ : B.domain) =
      ⟨rpR, hrpR⟩ + ⟨remR, hremR⟩ :=
    Subtype.ext (by
      change W.generator.resolvent z gc = rpR + remR
      dsimp only [rpR, remR]
      rw [freqBlockPart_def]
      exact W.resolvent_centeredObs_rp_split hz hzj g)
  have hB_split : B ⟨W.generator.resolvent z gc, hdom (LinearPMap.resolvent_mem_domain hz gc)⟩ =
      B ⟨rpR, hrpR⟩ + B ⟨remR, hremR⟩ := by
    rw [hRg_split, B.map_add]
  have hleft : ∀ y : Lp ℂ 2 μ,
      pairL2 μ (centeredObs μ f) (W.generator.resolvent z y) =
        pairL2 μ (centeredObs μ f) (freqBlockPart W z y) +
          pairL2 μ (centeredObs μ f) (freqResidualResolvent W z (centeredObs μ y)) := fun y ↦ by
    have hsplit : W.generator.resolvent z y =
        W.generator.resolvent z (centeringProj μ y) +
          (freqBlockPart W z (centeredObs μ y) + freqResidualResolvent W z (centeredObs μ y)) := by
      rw [W.resolvent_eq_inv_centeringProj_add_reducedResolvent hz y, reducedResolvent_apply,
        W.resolvent_centeredObs_rp_split hz hzj y, freqBlockPart_def,
        W.resolvent_centeringProj_eq hz]
    have hzero_c : pairL2 μ (centeredObs μ f) (W.generator.resolvent z (centeringProj μ y)) = 0 :=
      by
      rw [W.resolvent_centeringProj_eq hz, pairL2_smul_right, centeringProj_apply,
        show Lp.const 2 μ (l2Mean μ y) = l2Mean μ y • Lp.const 2 μ 1 from by
          change (Lp.constL 2 μ ℂ) _ = _ • (Lp.constL 2 μ ℂ) 1
          rw [← map_smul, smul_eq_mul, mul_one],
        pairL2_smul_right, pairL2_const_one_right, l2Mean_centeredObs, mul_zero, mul_zero]
    rw [hsplit, pairL2_add_right, hzero_c, zero_add, pairL2_add_right, freqBlockPart_centeredObs]
  have hmain : pairL2 μ (centeredObs μ f) (freqBlockPart W z (B ⟨rpR, hrpR⟩)) =
      ∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
        ∑ ℓ : Fin W.numBlocks, ∑ r ∈ Finset.range (W.order ℓ),
          (((z - W.resonance j) ^ (k + 1))⁻¹ * ((z - W.resonance ℓ) ^ (r + 1))⁻¹) *
            freqResponseResidue W B f g j k ℓ r
              (hdom (W.nilp_pow_mul_proj_mem_domain gc ℓ r)) := by
    let bℓ : Fin W.numBlocks → ℕ → B.domain := fun ℓ r ↦
      ⟨(W.nilp ℓ ^ r * W.proj ℓ) gc, hdom (W.nilp_pow_mul_proj_mem_domain gc ℓ r)⟩
    let cℓ : Fin W.numBlocks → ℕ → ℂ := fun ℓ r ↦ ((z - W.resonance ℓ) ^ (r + 1))⁻¹
    have hrp_dom : (⟨rpR, hrpR⟩ : B.domain) =
        ∑ ℓ : Fin W.numBlocks, ∑ r ∈ Finset.range (W.order ℓ), cℓ ℓ r • bℓ ℓ r :=
      Subtype.ext (by simp [rpR, freqBlockPart_def, bℓ, cℓ])
    have hB_rp : B ⟨rpR, hrpR⟩ =
        ∑ ℓ : Fin W.numBlocks, ∑ r ∈ Finset.range (W.order ℓ), cℓ ℓ r • B (bℓ ℓ r) := by
      rw [hrp_dom]; change B.toFun _ = _; rw [map_sum]
      refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      change B (cℓ ℓ r • bℓ ℓ r) = cℓ ℓ r • B (bℓ ℓ r); rw [B.map_smul]
    have hmap_pair : ∀ u : Lp ℂ 2 μ,
        pairL2 μ (centeredObs μ f) u = pairL2BL μ (centeredObs μ f) u :=
      fun u ↦ (pairL2BL_apply μ (centeredObs μ f) u).symm
    rw [freqBlockPart_def, hmap_pair, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, hB_rp, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
    rw [map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [map_smul, map_smul, smul_eq_mul, ← mul_assoc, pairL2BL_apply]
    dsimp [cℓ, bℓ, freqResponseResidue]
  have hcent_add : centeredObs μ (B ⟨rpR, hrpR⟩ + B ⟨remR, hremR⟩) =
      centeredObs μ (B ⟨rpR, hrpR⟩) + centeredObs μ (B ⟨remR, hremR⟩) := by
    simp only [centeredObs_def, map_add]; abel
  rw [resolventDerivTerm_def, hB_split, hleft, freqBlockPart_add, pairL2_add_right,
    hcent_add, map_add, pairL2_add_right, hmain, freqDerivRemainder_def]
  ring

end FrequencySensitivity

section InterferenceAndCollision

variable {α : Type*} [MeasurableSpace α] {μ : Measure α} [IsProbabilityMeasure μ]

/-- **Two-pole partial-fraction identity (Eq. 43)**:
`((z - λ_j)(z - λ_ℓ))⁻¹ = (λ_j - λ_ℓ)⁻¹ * ((z - λ_j)⁻¹ - (z - λ_ℓ)⁻¹)`. -/
theorem partialFraction_two_poles {z lam₁ lam₂ : ℂ} (h12 : lam₁ ≠ lam₂)
    (hz1 : z ≠ lam₁) (hz2 : z ≠ lam₂) :
    ((z - lam₁) * (z - lam₂))⁻¹ =
      (lam₁ - lam₂)⁻¹ * ((z - lam₁)⁻¹ - (z - lam₂)⁻¹) := by
  have h1 : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr h12
  have h2 : z - lam₁ ≠ 0 := sub_ne_zero.mpr hz1
  have h3 : z - lam₂ ≠ 0 := sub_ne_zero.mpr hz2
  field_simp [h1, h2, h3]; ring

/-- **Pole-resolved semisimple susceptibility decomposition (Eq. 44)**: separating diagonal
second-order poles `(z - λ_j)⁻²` and symmetrized cross-pole residues
`(s_{j,ℓ} + s_{ℓ,j}) / (λ_j - λ_ℓ)`. -/
theorem semisimple_cross_pole_regrouping {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (lam : ι → ℂ) (res : ι → ι → ℂ) (z : ℂ)
    (hinj : ∀ j ∈ s, ∀ ℓ ∈ s, j ≠ ℓ → lam j ≠ lam ℓ) (hz : ∀ j ∈ s, z ≠ lam j) :
    (∑ j ∈ s, ∑ ℓ ∈ s, ((z - lam j)⁻¹ * (z - lam ℓ)⁻¹) * res j ℓ) =
      (∑ j ∈ s, res j j / (z - lam j) ^ 2) +
      ∑ j ∈ s, (∑ ℓ ∈ s.erase j, (res j ℓ + res ℓ j) / (lam j - lam ℓ)) / (z - lam j) := by
  have hdiag : ∀ j ∈ s, (∑ ℓ ∈ s, ((z - lam j)⁻¹ * (z - lam ℓ)⁻¹) * res j ℓ) =
      res j j / (z - lam j) ^ 2 +
        ∑ ℓ ∈ s.erase j, ((z - lam j) * (z - lam ℓ))⁻¹ * res j ℓ := fun j hj ↦ by
    rw [← Finset.add_sum_erase s _ hj]
    exact congrArg₂ (· + ·) (by rw [sq, div_eq_mul_inv, mul_inv]; ring)
      (Finset.sum_congr rfl fun ℓ _ ↦ by rw [mul_inv])
  rw [Finset.sum_congr rfl hdiag, Finset.sum_add_distrib]; congr 1
  have hpf : ∑ j ∈ s, ∑ ℓ ∈ s.erase j, ((z - lam j) * (z - lam ℓ))⁻¹ * res j ℓ =
      ∑ j ∈ s, ∑ ℓ ∈ s.erase j, (res j ℓ / (lam j - lam ℓ)) * (z - lam j)⁻¹ -
      ∑ j ∈ s, ∑ ℓ ∈ s.erase j, (res j ℓ / (lam j - lam ℓ)) * (z - lam ℓ)⁻¹ := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun ℓ hℓ ↦ ?_
    have hℓm := Finset.mem_erase.mp hℓ
    rw [partialFraction_two_poles (hinj j hj ℓ hℓm.2 hℓm.1.symm) (hz j hj) (hz ℓ hℓm.2)]; ring
  have hswap : ∑ j ∈ s, ∑ ℓ ∈ s.erase j, (res j ℓ / (lam j - lam ℓ)) * (z - lam ℓ)⁻¹ =
      ∑ ℓ ∈ s, ∑ j ∈ s.erase ℓ, (res j ℓ / (lam j - lam ℓ)) * (z - lam ℓ)⁻¹ := by
    have hfil : ∀ F : ι → ι → ℂ,
        (∑ j ∈ s, ∑ ℓ ∈ s.erase j, F j ℓ) =
          ∑ j ∈ s, ∑ ℓ ∈ s, if j = ℓ then 0 else F j ℓ := fun F ↦
      Finset.sum_congr rfl fun j _ ↦ by
        rw [← Finset.filter_ne' s j, Finset.sum_filter]
        refine Finset.sum_congr rfl fun ℓ _ ↦ by by_cases h : j = ℓ <;> simp [h, eq_comm]
    rw [hfil _, Finset.sum_comm]
    symm
    calc ∑ ℓ ∈ s, ∑ j ∈ s.erase ℓ, (res j ℓ / (lam j - lam ℓ)) * (z - lam ℓ)⁻¹
        = ∑ ℓ ∈ s, ∑ j ∈ s, if ℓ = j then 0 else
            (res j ℓ / (lam j - lam ℓ)) * (z - lam ℓ)⁻¹ :=
          Finset.sum_congr rfl fun ℓ _ ↦ by
            rw [← Finset.filter_ne' s ℓ, Finset.sum_filter]
            refine Finset.sum_congr rfl fun j _ ↦ by by_cases h : ℓ = j <;> simp [h, eq_comm]
      _ = ∑ ℓ ∈ s, ∑ j ∈ s, if j = ℓ then 0 else
            (res j ℓ / (lam j - lam ℓ)) * (z - lam ℓ)⁻¹ :=
          Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun j _ ↦ by simp [eq_comm]
  rw [hpf, hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← sub_mul, ← Finset.sum_sub_distrib, div_eq_mul_inv]
  congr 1
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  rw [← neg_sub (lam j) (lam ℓ), div_neg, sub_neg_eq_add, add_div]

/-- Application of `semisimple_cross_pole_regrouping` to `resolventDerivTerm_eq_blocks` when every
block is semisimple (`W.order j = 1`, Eq. 44), retaining `freqDerivRemainder`. -/
theorem resolventDerivTerm_semisimple_pole_resolved (W : RPWindow α μ)
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (hdom : W.generator.domain ≤ B.domain)
    (hsimple : ∀ j : Fin W.numBlocks, W.order j = 1)
    (hinj : Function.Injective W.resonance) (f g : Lp ℂ 2 μ) {z : ℂ}
    (hz : z ∈ W.generator.resolventSet) (hzj : ∀ j : Fin W.numBlocks, z ≠ W.resonance j) :
    let res : Fin W.numBlocks → Fin W.numBlocks → ℂ := fun j ℓ ↦
      freqResponseResidue W B f g j 0 ℓ 0
        (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ g) ℓ 0))
    resolventDerivTerm W B f g z (hdom (LinearPMap.resolvent_mem_domain hz (centeredObs μ g))) =
      (∑ j : Fin W.numBlocks, res j j / (z - W.resonance j) ^ 2) +
      (∑ j : Fin W.numBlocks,
        (∑ ℓ ∈ Finset.univ.erase j, (res j ℓ + res ℓ j) / (W.resonance j - W.resonance ℓ)) /
          (z - W.resonance j)) +
      freqDerivRemainder W B hdom f g hz hzj := by
  intro res
  rw [resolventDerivTerm_eq_blocks W B hdom f g hz hzj]
  have hsum : (∑ j : Fin W.numBlocks, ∑ k ∈ Finset.range (W.order j),
      ∑ ℓ : Fin W.numBlocks, ∑ r ∈ Finset.range (W.order ℓ),
        (((z - W.resonance j) ^ (k + 1))⁻¹ * ((z - W.resonance ℓ) ^ (r + 1))⁻¹) *
          freqResponseResidue W B f g j k ℓ r
            (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ g) ℓ r))) =
      ∑ j : Fin W.numBlocks, ∑ ℓ : Fin W.numBlocks,
        ((z - W.resonance j)⁻¹ * (z - W.resonance ℓ)⁻¹) * res j ℓ :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hsimple j, Finset.sum_range_one]
      exact Finset.sum_congr rfl fun ℓ _ ↦ by rw [hsimple ℓ, Finset.sum_range_one]; simp [res]
  rw [hsum, semisimple_cross_pole_regrouping Finset.univ W.resonance res z
    (fun j _ ℓ _ hne heq ↦ hne (hinj heq)) (fun j _ ↦ hzj j)]

/-- **Order-2 susceptibility vs order-1 spectrum scaling (Eq. 45)**: at `z = 0`, a diagonal
second-order term `|s / λ_*²|` exceeds `|a / λ_*|` by `|λ_*|⁻¹` as `λ_* → 0⁻`. -/
theorem orderTwo_susceptibility_vs_orderOne_ratio (s a : ℂ) {lam : ℂ} (hlam : lam ≠ 0)
    (ha : a ≠ 0) :
    ‖s / lam ^ 2‖ / ‖a / lam‖ = (‖s‖ / ‖a‖) * ‖lam‖⁻¹ := by
  rw [norm_div, norm_div, norm_pow, sq]
  field_simp [norm_ne_zero_iff.mpr hlam, norm_ne_zero_iff.mpr ha]

private lemma poissonCorrector_add (W : RPWindow α μ) (g₁ g₂ : Lp ℂ 2 μ) :
    W.poissonCorrector (g₁ + g₂) = W.poissonCorrector g₁ + W.poissonCorrector g₂ := by
  have heq : (fun t : ℝ ↦ W.op t.toNNReal (centeredObs μ (g₁ + g₂))) =
      fun t : ℝ ↦ W.op t.toNNReal (centeredObs μ g₁) + W.op t.toNNReal (centeredObs μ g₂) :=
    funext fun t ↦ by simp only [centeredObs_def, map_add]; rw [← sub_add_sub_comm, map_add]
  simp only [RPWindow.poissonCorrector_def, heq]
  rw [MeasureTheory.integral_add (W.integrableOn_op_centeredObs g₁)
    (W.integrableOn_op_centeredObs g₂), neg_add]

private lemma poissonCorrector_smul (W : RPWindow α μ) (c : ℂ) (g : Lp ℂ 2 μ) :
    W.poissonCorrector (c • g) = c • W.poissonCorrector g := by
  have heq : (fun t : ℝ ↦ W.op t.toNNReal (centeredObs μ (c • g))) =
      fun t : ℝ ↦ c • W.op t.toNNReal (centeredObs μ g) :=
    funext fun t ↦ by simp only [centeredObs_def, map_smul]; rw [← smul_sub, map_smul]
  simp only [RPWindow.poissonCorrector_def, heq]
  rw [MeasureTheory.integral_smul, smul_neg]

/-- **Zero-frequency reduced-resolvent derivative term (Eqs. 40, 45)**:
`𝒢_{f,g}^{B,c}(0) = μ(f^c R_c(0; K) B R_c(0; K) g^c)` evaluated on `CenteredSubspace μ` via
`R_c(0; K) y = -u_y` (`-W.poissonCorrector y`), avoiding the isolated `0`-eigenvalue on constants.
-/
def resolventDerivTermZero (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f g : Lp ℂ 2 μ) : ℂ :=
  pairL2 μ (centeredObs μ f) (-W.poissonCorrector (B ⟨-W.poissonCorrector g,
    hdom (W.generator.domain.neg_mem (W.poissonCorrector_mem_domain g))⟩))

theorem resolventDerivTermZero_def (W : RPWindow α μ) (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ)
    (hdom : W.generator.domain ≤ B.domain) (f g : Lp ℂ 2 μ) :
    resolventDerivTermZero W B hdom f g = pairL2 μ (centeredObs μ f) (-W.poissonCorrector
      (B ⟨-W.poissonCorrector g,
        hdom (W.generator.domain.neg_mem (W.poissonCorrector_mem_domain g))⟩)) := by
  rw [resolventDerivTermZero]

/-- **Spectral-susceptibility vs correlation pole-order separation (Eq. 45)** at `z = 0`:
for any single semisimple RP block (`numBlocks = 1`, `order 0 = 1`), `corrTransform W f f (η : ℂ)`
converges as `η ↓ 0` to `corrTransform W f f 0 = 𝒜_{0,0}^f / (-λ₀) + corrRem` and
`resolventDerivTermZero W B hdom f f = 𝔰_{0,0;0,0}^{f,f}(B) / λ₀² + derRem`, whose leading pole
ratio scales as `(‖s‖ / ‖a‖) * ‖λ₀‖⁻¹`. -/
theorem singleBlock_corrTransform_vs_resolventDerivTerm_at_zero (W : RPWindow α μ)
    (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (hdom : W.generator.domain ≤ B.domain)
    (hN1 : W.numBlocks = 1) (hord : ∀ j : Fin W.numBlocks, W.order j = 1) (f : Lp ℂ 2 μ) :
    let j0 : Fin W.numBlocks := ⟨0, by omega⟩
    let lam : ℂ := W.resonance j0
    let a : ℂ := corrResidue W f j0 0
    let s : ℂ := freqResponseResidue W B f f j0 0 j0 0
      (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j0 0))
    let corrRem : ℂ := -pairL2 μ (centeredObs μ f) (W.poissonRemainder (centeredObs μ f))
    let P0f : Lp ℂ 2 μ := (W.nilp j0 ^ 0 * W.proj j0) (centeredObs μ f)
    let rem0f : Lp ℂ 2 μ := -W.poissonRemainder (centeredObs μ f)
    let B_P0f : Lp ℂ 2 μ :=
      B ⟨P0f, hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j0 0)⟩
    let B_rem0f : Lp ℂ 2 μ := B ⟨rem0f,
      hdom (W.generator.domain.neg_mem (W.poissonRemainder_centeredObs_mem_domain f))⟩
    let derRem : ℂ :=
      (-lam)⁻¹ * (-pairL2 μ (centeredObs μ f) (W.poissonRemainder (centeredObs μ B_P0f))) +
        pairL2 μ (centeredObs μ f) (-W.poissonCorrector B_rem0f)
    Tendsto (fun η : ℝ ↦ corrTransform W f f (η : ℂ)) (𝓝[>] (0 : ℝ))
        (𝓝 (corrTransform W f f 0)) ∧
      corrTransform W f f 0 = a / (-lam) + corrRem ∧
      resolventDerivTermZero W B hdom f f = s / lam ^ 2 + derRem ∧
      (a ≠ 0 →
        ‖resolventDerivTermZero W B hdom f f - derRem‖ /
          ‖corrTransform W f f 0 - corrRem‖ = (‖s‖ / ‖a‖) * ‖lam‖⁻¹) := by
  intro j0 lam a s corrRem P0f rem0f B_P0f B_rem0f derRem
  have huniq : ∀ j : Fin W.numBlocks, j = j0 := fun j ↦ Fin.ext (by omega)
  have hsum_single : ∀ F : Fin W.numBlocks → ℂ, (∑ j : Fin W.numBlocks, F j) = F j0 := fun F ↦
    Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (huniq j) hj)
      (fun h ↦ absurd (Finset.mem_univ j0) h)
  have hsum_single_lp : ∀ F : Fin W.numBlocks → Lp ℂ 2 μ, (∑ j : Fin W.numBlocks, F j) = F j0 :=
    fun F ↦ Finset.sum_eq_single j0 (fun j _ hj ↦ absurd (huniq j) hj)
      (fun h ↦ absurd (Finset.mem_univ j0) h)
  have hcorr0_eq : corrTransform W f f 0 = integratedAutocorr W f := by
    rw [corrTransform_def, integratedAutocorr_def]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [autocorrRP_def, zero_mul, neg_zero, Complex.exp_zero, one_mul]
  have hcorr0 : corrTransform W f f 0 = a / (-lam) + corrRem := by
    rw [hcorr0_eq, integratedAutocorr_rp_expansion W f, hsum_single, hord j0,
      Finset.sum_range_one, zero_add, pow_one]
    simp [a, lam, corrRem, sub_eq_add_neg]
  have htend : Tendsto (fun η : ℝ ↦ corrTransform W f f (η : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (corrTransform W f f 0)) := by
    let fc := centeredObs μ f
    let F0 : ℝ → ℂ := fun t ↦ pairL2 μ fc (W.op t.toNNReal fc)
    have hF0_int : Integrable F0 (volume.restrict (Set.Ioi (0 : ℝ))) := by
      simpa only [F0, fc, pairL2BL_apply] using
        (pairL2BL μ fc).integrable_comp (W.integrableOn_op_centeredObs f).integrable
    have hF0_cont : Continuous F0 := by
      have heq : F0 = fun t ↦ pairL2BL μ fc (W.semigroup.realOperator t fc) := funext fun t ↦ by
        simp only [F0, pairL2BL_apply, W.op_def,
          StronglyContinuousSemigroup.complexLinearOperator_apply,
          StronglyContinuousSemigroup.realOperator_def]
      rw [heq]; exact (pairL2BL μ fc).continuous.comp (W.semigroup.continuous_realOperator_apply _)
    have hF_meas : ∀ᶠ η : ℝ in 𝓝[>] 0, AEStronglyMeasurable
        (fun t : ℝ ↦ Complex.exp (-((η : ℂ) * (t : ℂ))) * F0 t)
        (volume.restrict (Set.Ioi (0 : ℝ))) := .of_forall fun η ↦
      ((Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal).neg).mul
          hF0_cont).aestronglyMeasurable
    have hbound : ∀ᶠ η : ℝ in 𝓝[>] 0, ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
        ‖Complex.exp (-((η : ℂ) * (t : ℂ))) * F0 t‖ ≤ ‖F0 t‖ := by
      filter_upwards [self_mem_nhdsWithin] with η (hη : 0 < η)
      rw [ae_restrict_iff' measurableSet_Ioi]
      refine ae_of_all _ fun (t : ℝ) (ht : 0 < t) ↦ ?_
      rw [norm_mul, Complex.norm_exp,
        show (-((η : ℂ) * (t : ℂ))).re = -(η * t) by simp [Complex.mul_re]]
      exact mul_le_of_le_one_left (norm_nonneg _)
        (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hη.le ht.le)))
    have hlim : ∀ᵐ (t : ℝ) ∂volume.restrict (Set.Ioi (0 : ℝ)),
        Tendsto (fun η : ℝ ↦ Complex.exp (-((η : ℂ) * (t : ℂ))) * F0 t)
          (𝓝[>] 0) (𝓝 (F0 t)) := ae_of_all _ fun (t : ℝ) ↦ by
      have h1 : Tendsto (fun η : ℝ ↦ Complex.exp (-((η : ℂ) * (t : ℂ))) * F0 t) (𝓝 0)
          (𝓝 (Complex.exp (-((0 : ℂ) * (t : ℂ))) * F0 t)) :=
        ((Complex.continuous_exp.comp
          (Complex.continuous_ofReal.mul continuous_const).neg).mul_const
            (F0 t)).continuousAt.tendsto
      simpa only [Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero, one_mul] using
        h1.mono_left nhdsWithin_le_nhds
    have hdc := tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖F0 t‖)
      hF_meas hbound hF0_int.norm hlim
    simpa only [corrTransform_def, Complex.ofReal_zero, zero_mul, neg_zero, Complex.exp_zero,
      one_mul] using hdc
  have hder0 : resolventDerivTermZero W B hdom f f = s / lam ^ 2 + derRem := by
    have hneg_pc : ∀ y : Lp ℂ 2 μ, -W.poissonCorrector y =
        (-lam)⁻¹ • ((W.nilp j0 ^ 0 * W.proj j0) (centeredObs μ y)) -
          W.poissonRemainder (centeredObs μ y) := fun y ↦ by
      rw [W.poissonCorrector_rp_expansion y, hsum_single_lp, neg_add, rpBlockInverse_def, hord j0]
      simp only [Finset.sum_range_one, _root_.smul_apply, pow_zero, one_div, zero_add, pow_one,
        ← neg_smul, ← inv_neg, sub_eq_add_neg, W.nilp_def, W.proj_def]; rfl
    have hf_split : -W.poissonCorrector f = (-lam)⁻¹ • P0f + rem0f := by
      rw [hneg_pc f, sub_eq_add_neg]
    have hB_dom_eq : (⟨-W.poissonCorrector f,
        hdom (W.generator.domain.neg_mem (W.poissonCorrector_mem_domain f))⟩ : B.domain) =
        (-lam)⁻¹ • ⟨P0f, hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j0 0)⟩ +
        ⟨rem0f, hdom (W.generator.domain.neg_mem
          (W.poissonRemainder_centeredObs_mem_domain f))⟩ := Subtype.ext hf_split
    have hB_split : B ⟨-W.poissonCorrector f,
        hdom (W.generator.domain.neg_mem (W.poissonCorrector_mem_domain f))⟩ =
        (-lam)⁻¹ • B_P0f + B_rem0f := by rw [hB_dom_eq, B.map_add, B.map_smul]
    have hproj_c : (W.nilp j0 ^ 0 * W.proj j0) (centeredObs μ B_P0f) =
        (W.nilp j0 ^ 0 * W.proj j0) B_P0f := by
      rw [pow_zero, one_mul, centeredObs_def, map_sub, W.proj_centeringProj, sub_zero]
    have hneg_pair : ∀ u v : Lp ℂ 2 μ, pairL2 μ u (-v) = -pairL2 μ u v := fun u v ↦ by
      rw [← neg_one_smul ℂ v, pairL2_smul_right, neg_one_mul]
    rw [resolventDerivTermZero_def, hB_split, poissonCorrector_add, poissonCorrector_smul,
      neg_add, ← neg_smul, pairL2_add_right, pairL2_smul_right, neg_mul, ← mul_neg,
      ← hneg_pair, hneg_pc B_P0f, hproj_c, sub_eq_add_neg, pairL2_add_right, pairL2_smul_right,
      hneg_pair (centeredObs μ f) (W.poissonRemainder (centeredObs μ B_P0f)),
      ← freqResponseResidue_def]
    have hlam2 : (-lam)⁻¹ * ((-lam)⁻¹ * s) = s / lam ^ 2 := by
      field_simp [W.resonance_ne_zero j0]
    dsimp only [derRem, s]; rw [mul_add, hlam2, add_assoc]
  refine ⟨htend, hcorr0, hder0, fun ha ↦ ?_⟩
  rw [hder0, hcorr0, add_sub_cancel_right, add_sub_cancel_right]
  rw [norm_div, norm_div, norm_pow, norm_neg, sq]
  field_simp [norm_ne_zero_iff.mpr (W.resonance_ne_zero j0), norm_ne_zero_iff.mpr ha]

end InterferenceAndCollision

section OrderTwoJordanWitness

private abbrev unifFin3 : Measure (Fin 3) := (1 / 3 : ℝ≥0∞) • Measure.count
private lemma unifFin3_prob : IsProbabilityMeasure unifFin3 :=
  ⟨by simp [unifFin3, ENNReal.inv_mul_cancel]⟩
private local instance instUnifFin3Prob : IsProbabilityMeasure unifFin3 := unifFin3_prob
private lemma unifFin3_singleton_ne_zero (i : Fin 3) : unifFin3 {i} ≠ 0 := by simp [unifFin3]
private lemma memLp_fin3 (g : Fin 3 → ℂ) : MemLp g 2 unifFin3 :=
  MemLp.of_bound Measurable.of_discrete.aestronglyMeasurable (∑ i : Fin 3, ‖g i‖)
    (Eventually.of_forall fun i ↦ Finset.single_le_sum (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ i))
private def mkFin3Lp (g : Fin 3 → ℂ) : Lp ℂ 2 unifFin3 := (memLp_fin3 g).toLp g
private lemma eq_of_ae_fin3 {f g : Fin 3 → ℂ} (h : f =ᵐ[unifFin3] g) (i : Fin 3) : f i = g i :=
  by_contra fun hne ↦ unifFin3_singleton_ne_zero i
    (measure_mono_null (fun x hx ↦ by simpa [Set.mem_singleton_iff.mp hx] using hne) (ae_iff.mp h))
private lemma mkFin3Lp_apply (g : Fin 3 → ℂ) (i : Fin 3) : (mkFin3Lp g : Fin 3 → ℂ) i = g i :=
  eq_of_ae_fin3 (memLp_fin3 g).coeFn_toLp i
private lemma fin3_ext {f g : Lp ℂ 2 unifFin3} (h : ∀ i : Fin 3, f i = g i) : f = g :=
  Lp.ext (ae_of_all _ h)

private lemma norm_fin3_apply_le (g : Lp ℂ 2 unifFin3) (i : Fin 3) : ‖g i‖ ≤ √3 * ‖g‖ := by
  have hsq : (1 / 3 : ℝ) * ‖g i‖ ^ 2 ≤ ‖g‖ ^ 2 := by
    have hin : (∫ j : Fin 3, inner ℂ (g j) (g j) ∂unifFin3).re = ‖g‖ ^ 2 := by
      rw [← L2.inner_def g g]
      simpa [RCLike.re_to_complex] using (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) g).symm
    rw [← hin, MeasureTheory.integral_fintype (L2.integrable_inner (𝕜 := ℂ) g g)]
    have heq : (∑ j : Fin 3, unifFin3.real {j} • inner ℂ (g j) (g j) : ℂ).re =
        ∑ j : Fin 3, (1 / 3 : ℝ) * ‖g j‖ ^ 2 := by
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi : (inner ℂ (g j) (g j)).re = ‖g j‖ ^ 2 := by
        simpa [RCLike.re_to_complex] using
          (InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ) (g j)).symm
      rw [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hi]
      simp [unifFin3, measureReal_def]
    rw [heq]
    exact Finset.single_le_sum (f := fun j : Fin 3 ↦ (1 / 3 : ℝ) * ‖g j‖ ^ 2)
      (fun j _ ↦ by positivity) (Finset.mem_univ i)
  exact le_of_sq_le_sq (by rw [mul_pow, Real.sq_sqrt (by norm_num)]; linarith) (by positivity)

private def fin3MatCLM (A : Matrix (Fin 3) (Fin 3) ℂ) : Lp ℂ 2 unifFin3 →L[ℂ] Lp ℂ 2 unifFin3 :=
  let L : Lp ℂ 2 unifFin3 →ₗ[ℂ] Lp ℂ 2 unifFin3 :=
    { toFun := fun f ↦ mkFin3Lp (Matrix.mulVec A (fun i ↦ f i))
      map_add' := fun f g ↦ fin3_ext fun i ↦ by
        rw [mkFin3Lp_apply, eq_of_ae_fin3 (Lp.coeFn_add (mkFin3Lp _) (mkFin3Lp _)) i,
          Pi.add_apply, mkFin3Lp_apply, mkFin3Lp_apply, Matrix.mulVec, Matrix.mulVec,
          Matrix.mulVec, dotProduct, dotProduct, dotProduct, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [eq_of_ae_fin3 (Lp.coeFn_add f g) j, Pi.add_apply, mul_add]
      map_smul' := fun c f ↦ fin3_ext fun i ↦ by
        rw [RingHom.id_apply, mkFin3Lp_apply,
          eq_of_ae_fin3 (Lp.coeFn_smul c (mkFin3Lp _)) i, Pi.smul_apply, smul_eq_mul,
          mkFin3Lp_apply, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [eq_of_ae_fin3 (Lp.coeFn_smul c f) j, Pi.smul_apply, smul_eq_mul]; ring }
  L.mkContinuous (√3 * ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖) fun f ↦ by
    change ‖mkFin3Lp (Matrix.mulVec A (fun j ↦ f j))‖ ≤ _
    have hbd : ∀ᵐ i ∂unifFin3,
        ‖(mkFin3Lp (Matrix.mulVec A (fun j ↦ f j)) : Fin 3 → ℂ) i‖ ≤
          (√3 * ∑ i : Fin 3, ∑ j : Fin 3, ‖A i j‖) * ‖f‖ := ae_of_all _ fun i ↦ by
      rw [mkFin3Lp_apply]
      have hpt : ‖Matrix.mulVec A (fun j ↦ f j) i‖ ≤ (∑ j : Fin 3, ‖A i j‖) * (√3 * ‖f‖) := by
        calc ‖∑ j : Fin 3, A i j * f j‖ ≤ ∑ j : Fin 3, ‖A i j * f j‖ := norm_sum_le _ _
          _ ≤ ∑ j : Fin 3, ‖A i j‖ * (√3 * ‖f‖) := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]
              exact mul_le_mul_of_nonneg_left (norm_fin3_apply_le f j) (norm_nonneg _)
          _ = (∑ j : Fin 3, ‖A i j‖) * (√3 * ‖f‖) := (Finset.sum_mul _ _ _).symm
      calc ‖Matrix.mulVec A (fun j ↦ f j) i‖
          ≤ (∑ j : Fin 3, ‖A i j‖) * (√3 * ‖f‖) := hpt
        _ ≤ (∑ i' : Fin 3, ∑ j : Fin 3, ‖A i' j‖) * (√3 * ‖f‖) :=
            mul_le_mul_of_nonneg_right
              (Finset.single_le_sum (f := fun i' : Fin 3 ↦ ∑ j : Fin 3, ‖A i' j‖)
                (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (Finset.mem_univ i))
              (by positivity)
        _ = _ := by ring
    have hmu : measureUnivNNReal unifFin3 = 1 :=
      ENNReal.coe_injective
        (by rw [coe_measureUnivNNReal, unifFin3_prob.measure_univ, ENNReal.coe_one])
    exact (Lp.norm_le_of_ae_bound (by positivity) hbd).trans_eq
      (by rw [hmu, NNReal.coe_one, Real.one_rpow, one_mul])

private lemma fin3MatCLM_apply (A : Matrix (Fin 3) (Fin 3) ℂ) (f : Lp ℂ 2 unifFin3) (i : Fin 3) :
    fin3MatCLM A f i = (Matrix.mulVec A (fun j ↦ f j)) i := mkFin3Lp_apply _ i

private def toRealFin3CLM (T : Lp ℂ 2 unifFin3 →L[ℂ] Lp ℂ 2 unifFin3) :
    @ContinuousLinearMap ℝ ℝ _ _ (RingHom.id ℝ) (Lp ℂ 2 unifFin3) _ _ (Lp ℂ 2 unifFin3) _ _
      NormedSpace.complexToReal.toModule NormedSpace.complexToReal.toModule :=
  ⟨{ toFun := fun x ↦ T x, map_add' := T.map_add,
      map_smul' := fun r x ↦ T.map_smul (algebraMap ℝ ℂ r) x }, T.continuous⟩

private lemma realOperator_eq_of_hasDerivAt_fin3 {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] (S : StronglyContinuousSemigroup E) {g : ℝ → E}
    {t : ℝ} (ht : 0 ≤ t) (hcont : Continuous g) (hmem : ∀ u, g u ∈ S.domain)
    (hderiv : ∀ u, HasDerivAt g (S.generator ⟨g u, by rw [S.generator_domain]; exact hmem u⟩) u) :
    S.realOperator t (g 0) = g t := by
  have hd : ∀ u ∈ Set.Ico (0 : ℝ) t,
      HasDerivWithinAt (fun v : ℝ ↦ S.realOperator (t - v) (g v)) 0 (Set.Ici u) u := fun u hu ↦ by
    have h1 := (S.realOperator_hasDerivWithinAt_Ici ⟨g u, hmem u⟩ (sub_pos.mpr hu.2).le).hasDerivAt
      (Ici_mem_nhds (sub_pos.mpr hu.2))
    rw [S.realOperator_generator_map ⟨g u, hmem u⟩] at h1
    have hslope_g : Tendsto (fun v : ℝ ↦ (v - u)⁻¹ • (g v - g u)) (𝓝[>] u)
        (𝓝 (S.generator ⟨g u, by rw [S.generator_domain]; exact hmem u⟩)) :=
      ((hasDerivAt_iff_tendsto_slope.mp (hderiv u)).mono_left
        (nhdsWithin_mono u fun _ hv ↦ ne_of_gt hv)).congr fun v ↦ slope_def_module g u v
    have hs1 := S.tendsto_realOperator_apply
      (((continuous_sub_left t).tendsto u).mono_left nhdsWithin_le_nhds) hslope_g
    have hs2 : Tendsto (fun v : ℝ ↦
        (v - u)⁻¹ • (S.realOperator (t - v) (g u) - S.realOperator (t - u) (g u))) (𝓝[>] u)
        (𝓝 (-S.realOperator (t - u)
          (S.generator ⟨g u, by rw [S.generator_domain]; exact hmem u⟩))) :=
      ((hasDerivAt_iff_tendsto_slope.mp (HasDerivAt.comp_const_sub t u h1)).mono_left
        (nhdsWithin_mono u fun _ hv ↦ ne_of_gt hv)).congr fun v ↦
        slope_def_module (fun s ↦ S.realOperator (t - s) (g u)) u v
    have hsum := hs1.add hs2; rw [add_neg_cancel] at hsum
    have hIoi : (𝓝[>] u) = 𝓝[Set.Ici u \ {u}] u := by congr 1; ext v; simp [lt_iff_le_and_ne]
    refine hasDerivWithinAt_iff_tendsto_slope.mpr (hIoi ▸ hsum.congr fun v ↦ ?_)
    simp only [slope_def_module, map_sub, map_smul, smul_sub, sub_add_sub_cancel]
  simpa [S.realOperator_zero_apply] using (S.realOperator_apply_eq_of_hasDerivWithinAt_zero
    (continuous_sub_left t).continuousOn hcont.continuousOn hd t (Set.right_mem_Icc.mpr ht)).symm

private def jorP0M : Matrix (Fin 3) (Fin 3) ℂ :=
  (1 / 3 : ℂ) • Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]]
private def jorP1M : Matrix (Fin 3) (Fin 3) ℂ := 1 - jorP0M
private def jorNM : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![0, 1, -1], ![0, -1 / 2, 1 / 2], ![0, -1 / 2, 1 / 2]]
private def jorKM : Matrix (Fin 3) (Fin 3) ℂ := -jorP1M + jorNM

private def jorP0 : Lp ℂ 2 unifFin3 →L[ℂ] Lp ℂ 2 unifFin3 := fin3MatCLM jorP0M
private def jorP1 : Lp ℂ 2 unifFin3 →L[ℂ] Lp ℂ 2 unifFin3 := fin3MatCLM jorP1M
private def jorN : Lp ℂ 2 unifFin3 →L[ℂ] Lp ℂ 2 unifFin3 := fin3MatCLM jorNM
private def jorK : Lp ℂ 2 unifFin3 →L[ℂ] Lp ℂ 2 unifFin3 := fin3MatCLM jorKM

private lemma jorP0_eq : jorP0 = centeringProj unifFin3 := by
  ext1 x; refine fin3_ext fun i ↦ ?_
  rw [jorP0, fin3MatCLM_apply, centeringProj_apply,
    eq_of_ae_fin3 (Lp.coeFn_const 2 unifFin3 (l2Mean unifFin3 x)),
    l2Mean_apply, integral_fintype ((Lp.memLp x).integrable one_le_two)]
  fin_cases i <;>
    simp [jorP0M, unifFin3, measureReal_def, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
private lemma fin3MatCLM_mul (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    fin3MatCLM A * fin3MatCLM B = fin3MatCLM (A * B) :=
  ContinuousLinearMap.ext fun x ↦ fin3_ext fun i ↦ by
    change fin3MatCLM A (fin3MatCLM B x) i = fin3MatCLM (A * B) x i
    simp [fin3MatCLM_apply, Matrix.mulVec_mulVec]
private lemma fin3MatCLM_zero : (0 : Lp ℂ 2 unifFin3 →L[ℂ] Lp ℂ 2 unifFin3) = fin3MatCLM 0 :=
  ContinuousLinearMap.ext fun _ ↦ fin3_ext fun _ ↦ by
    rw [zero_apply, eq_of_ae_fin3 (Lp.coeFn_zero ℂ 2 unifFin3), fin3MatCLM_apply,
      Matrix.zero_mulVec, Pi.zero_apply]
private lemma fin3MatCLM_add (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    fin3MatCLM A + fin3MatCLM B = fin3MatCLM (A + B) :=
  ContinuousLinearMap.ext fun x ↦ fin3_ext fun i ↦ by
    rw [add_apply, eq_of_ae_fin3 (Lp.coeFn_add (fin3MatCLM A x) (fin3MatCLM B x)), Pi.add_apply,
      fin3MatCLM_apply, fin3MatCLM_apply, fin3MatCLM_apply, Matrix.add_mulVec, Pi.add_apply]
private lemma fin3MatCLM_neg (A : Matrix (Fin 3) (Fin 3) ℂ) : -fin3MatCLM A = fin3MatCLM (-A) :=
  ContinuousLinearMap.ext fun x ↦ fin3_ext fun i ↦ by
    rw [neg_apply, eq_of_ae_fin3 (Lp.coeFn_neg (fin3MatCLM A x)), Pi.neg_apply,
      fin3MatCLM_apply, fin3MatCLM_apply, Matrix.neg_mulVec, Pi.neg_apply]
private lemma fin3MatCLM_one : (1 : Lp ℂ 2 unifFin3 →L[ℂ] Lp ℂ 2 unifFin3) = fin3MatCLM 1 :=
  ContinuousLinearMap.ext fun x ↦ fin3_ext fun i ↦ by
    rw [one_apply_eq_self, fin3MatCLM_apply, Matrix.one_mulVec]

private lemma jorKP0 : jorK * jorP0 = 0 := by
  rw [jorK, jorP0, fin3MatCLM_mul, fin3MatCLM_zero]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jorKM, jorP1M, jorP0M, jorNM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
private lemma jorP0K : jorP0 * jorK = 0 := by
  rw [jorP0, jorK, fin3MatCLM_mul, fin3MatCLM_zero]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jorKM, jorP1M, jorP0M, jorNM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
private lemma jorKP1 : jorK * jorP1 = -jorP1 + jorN := by
  rw [jorK, jorP1, jorN, fin3MatCLM_mul, fin3MatCLM_neg, fin3MatCLM_add]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jorKM, jorP1M, jorP0M, jorNM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
private lemma jorP1K : jorP1 * jorK = -jorP1 + jorN := by
  rw [jorP1, jorK, jorN, fin3MatCLM_mul, fin3MatCLM_neg, fin3MatCLM_add]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jorKM, jorP1M, jorP0M, jorNM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
private lemma jorKN : jorK * jorN = -jorN := by
  rw [jorK, jorN, fin3MatCLM_mul, fin3MatCLM_neg]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jorKM, jorP1M, jorP0M, jorNM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
private lemma jorNK : jorN * jorK = -jorN := by
  rw [jorN, jorK, fin3MatCLM_mul, fin3MatCLM_neg]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jorKM, jorP1M, jorP0M, jorNM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
private lemma jorN2 : jorN * jorN = 0 := by
  rw [jorN, fin3MatCLM_mul, fin3MatCLM_zero]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jorNM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
private lemma jorNP1 : jorN * jorP1 = jorN := by
  rw [jorN, jorP1, fin3MatCLM_mul]; congr 1; ext i j
  fin_cases i <;> fin_cases j <;>
    simp [jorP1M, jorP0M, jorNM, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
private lemma jor_sumP (x : Lp ℂ 2 unifFin3) : jorP0 x + jorP1 x = x := by
  have hsumOp : jorP0 + jorP1 = 1 := by
    rw [jorP0, jorP1, fin3MatCLM_add, fin3MatCLM_one]; congr 1; ext i j
    fin_cases i <;> fin_cases j <;> simp [jorP1M, jorP0M]
  exact congrArg (fun T : _ →L[ℂ] _ ↦ T x) hsumOp
private def jorKr := toRealFin3CLM jorK
private def jorS : @StronglyContinuousSemigroup (Lp ℂ 2 unifFin3) _ NormedSpace.complexToReal :=
  @StronglyContinuousSemigroup.ofBounded _ _ NormedSpace.complexToReal _ jorKr
private lemma jorS_dom : jorS.domain = ⊤ :=
  @StronglyContinuousSemigroup.ofBounded_domain_eq_top _ _ _ _ jorKr
private lemma jorS_gen (u : Lp ℂ 2 unifFin3) (hu : u ∈ jorS.generator.domain) :
    jorS.generator ⟨u, hu⟩ = jorK u := by
  have h := @StronglyContinuousSemigroup.ofBounded_generator (Lp ℂ 2 unifFin3) _ _ _ jorKr
  have hcongr : ∀ {G₁ G₂ : Lp ℂ 2 unifFin3 →ₗ.[ℝ] Lp ℂ 2 unifFin3},
      G₁ = G₂ → ∀ h1 h2, G₁ ⟨u, h1⟩ = G₂ ⟨u, h2⟩ := by rintro G _ rfl _ _; rfl
  exact hcongr h hu trivial

private lemma jorS_eq (t : ℝ) (ht : 0 ≤ t) (x : Lp ℂ 2 unifFin3) :
    jorS.realOperator t x = jorP0 x + Real.exp (-t) • (jorP1 x + t • jorN x) := by
  let g : ℝ → Lp ℂ 2 unifFin3 := fun s ↦ jorP0 x + Real.exp (-s) • (jorP1 x + s • jorN x)
  have hcont : Continuous g :=
    continuous_const.add ((Real.continuous_exp.comp continuous_neg).smul
      (continuous_const.add (continuous_id.smul continuous_const)))
  have hderiv : ∀ s, HasDerivAt g
      (jorS.generator ⟨g s, by rw [jorS.generator_domain, jorS_dom]; trivial⟩) s := fun s ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ Real.exp (-v)) (-Real.exp (-s)) s := by
      simpa using (hasDerivAt_neg s).exp
    have h2 : HasDerivAt (fun v : ℝ ↦ jorP1 x + v • jorN x) (jorN x) s := by
      simpa using ((hasDerivAt_id s).smul_const (jorN x)).const_add (jorP1 x)
    convert (h1.smul h2).const_add (jorP0 x) using 1
    rw [jorS_gen]; dsimp [g]
    rw [jorK.map_add, jorK.map_smul_of_tower, jorK.map_add, jorK.map_smul_of_tower]
    have hk0 : jorK (jorP0 x) = 0 := congrArg (fun T : _ →L[ℂ] _ ↦ T x) jorKP0
    have hk1 : jorK (jorP1 x) = -jorP1 x + jorN x :=
      congrArg (fun T : _ →L[ℂ] _ ↦ T x) jorKP1
    have hkn : jorK (jorN x) = -jorN x := congrArg (fun T : _ →L[ℂ] _ ↦ T x) jorKN
    rw [hk0, hk1, hkn, zero_add]; module
  simpa [g, jor_sumP x] using realOperator_eq_of_hasDerivAt_fin3 jorS ht hcont
    (fun _ ↦ jorS_dom.symm ▸ Set.mem_univ _) hderiv

private lemma jorS_isComplexLinear : jorS.IsComplexLinear :=
  jorS.isComplexLinear_iff.mpr fun t z x ↦ by
    rw [← jorS.realOperator_coe, jorS_eq t t.2 (z • x), jorS_eq t t.2 x, jorP0.map_smul,
      jorP1.map_smul, jorN.map_smul]
    simp only [smul_add]
    rw [smul_comm (Real.exp (-(t : ℝ))) z, smul_comm (t : ℝ) z, smul_comm (Real.exp (-(t : ℝ))) z]

private lemma jorA_dom : (jorS.complexGenerator jorS_isComplexLinear).domain = ⊤ := by
  rw [jorS.complexGenerator_domain]; ext x; simp [jorS.mem_complexDomain_iff, jorS_dom]
private lemma jorA_apply (x : Lp ℂ 2 unifFin3)
    (hx : x ∈ (jorS.complexGenerator jorS_isComplexLinear).domain) :
    (jorS.complexGenerator jorS_isComplexLinear) ⟨x, hx⟩ = jorK x := by
  rw [jorS.complexGenerator_apply jorS_isComplexLinear, jorS_gen]
private lemma jorA_res {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ -1) :
    z ∈ (jorS.complexGenerator jorS_isComplexLinear).resolventSet ∧
      (jorS.complexGenerator jorS_isComplexLinear).resolvent z =
        z⁻¹ • jorP0 + (z + 1)⁻¹ • jorP1 + ((z + 1) ^ 2)⁻¹ • jorN := by
  let A := jorS.complexGenerator jorS_isComplexLinear
  have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (eq_neg_of_add_eq_zero_left h)
  have hm1 : z * (z + 1)⁻¹ + (z + 1)⁻¹ = 1 := by field_simp [hz1']
  have hm2 : z * ((z + 1) ^ 2)⁻¹ - (z + 1)⁻¹ + ((z + 1) ^ 2)⁻¹ = 0 := by field_simp [hz1']; ring
  let R := z⁻¹ • jorP0 + (z + 1)⁻¹ • jorP1 + ((z + 1) ^ 2)⁻¹ • jorN
  have hk0 : ∀ y, jorK (jorP0 y) = 0 := fun y ↦ congrArg (fun T : _ →L[ℂ] _ ↦ T y) jorKP0
  have hk1 : ∀ y, jorK (jorP1 y) = -jorP1 y + jorN y := fun y ↦
    congrArg (fun T : _ →L[ℂ] _ ↦ T y) jorKP1
  have hkn : ∀ y, jorK (jorN y) = -jorN y := fun y ↦ congrArg (fun T : _ →L[ℂ] _ ↦ T y) jorKN
  have hp0k : ∀ y, jorP0 (jorK y) = 0 := fun y ↦ congrArg (fun T : _ →L[ℂ] _ ↦ T y) jorP0K
  have hp1k : ∀ y, jorP1 (jorK y) = -jorP1 y + jorN y := fun y ↦
    congrArg (fun T : _ →L[ℂ] _ ↦ T y) jorP1K
  have hnk : ∀ y, jorN (jorK y) = -jorN y := fun y ↦ congrArg (fun T : _ →L[ℂ] _ ↦ T y) jorNK
  have hR : A.IsResolventAt z R :=
    { mem_domain := fun _ ↦ by rw [jorA_dom]; trivial
      smul_sub_apply := fun y ↦ by
        rw [jorA_apply]; dsimp [R]
        simp only [_root_.add_apply, _root_.smul_apply, jorK.map_add, jorK.map_smul, hk0, hk1, hkn,
          smul_zero, zero_add]
        rw [show z • (z⁻¹ • jorP0 y + (z + 1)⁻¹ • jorP1 y + ((z + 1) ^ 2)⁻¹ • jorN y) -
            ((z + 1)⁻¹ • (-jorP1 y + jorN y) + ((z + 1) ^ 2)⁻¹ • (-jorN y)) =
            (z * z⁻¹) • jorP0 y + (z * (z + 1)⁻¹ + (z + 1)⁻¹) • jorP1 y +
            (z * ((z + 1) ^ 2)⁻¹ - (z + 1)⁻¹ + ((z + 1) ^ 2)⁻¹) • jorN y by module,
          mul_inv_cancel₀ hz0, hm1, hm2, one_smul, one_smul, zero_smul, add_zero, jor_sumP y]
      apply_smul_sub := fun x ↦ by
        rw [jorA_apply]; dsimp [R]
        simp only [_root_.add_apply, _root_.smul_apply, map_sub, map_smul, hp0k, hp1k, hnk,
          smul_zero, zero_add]
        rw [show z • (z⁻¹ • jorP0 x.1 + (z + 1)⁻¹ • jorP1 x.1 + ((z + 1) ^ 2)⁻¹ • jorN x.1) -
            ((z + 1)⁻¹ • (-jorP1 x.1 + jorN x.1) + ((z + 1) ^ 2)⁻¹ • (-jorN x.1)) =
            (z * z⁻¹) • jorP0 x.1 + (z * (z + 1)⁻¹ + (z + 1)⁻¹) • jorP1 x.1 +
            (z * ((z + 1) ^ 2)⁻¹ - (z + 1)⁻¹ + ((z + 1) ^ 2)⁻¹) • jorN x.1 by module,
          mul_inv_cancel₀ hz0, hm1, hm2, one_smul, one_smul, zero_smul, add_zero, jor_sumP x.1] }
  exact ⟨hR.mem_resolventSet, LinearPMap.resolvent_eq_of_isResolventAt hR⟩

private lemma jorA_ball :
    Metric.ball (-1 : ℂ) 1 ∩ (jorS.complexGenerator jorS_isComplexLinear).spectrum = {-1} := by
  let A := jorS.complexGenerator jorS_isComplexLinear
  have hspec_neg1 : (-1 : ℂ) ∈ A.spectrum := by
    rw [LinearPMap.mem_spectrum_iff]; intro hmem
    let v0 : Lp ℂ 2 unifFin3 := mkFin3Lp ![2, -1, -1]
    have hv0_ne : v0 ≠ 0 := fun h ↦ by
      have hz0 := congrArg (fun x : Lp ℂ 2 unifFin3 ↦ x 0) h
      rw [mkFin3Lp_apply, eq_of_ae_fin3 (Lp.coeFn_zero ℂ 2 unifFin3)] at hz0; norm_num at hz0
    have hKv0 : A ⟨v0, by rw [jorA_dom]; trivial⟩ = (-1 : ℂ) • v0 := by
      rw [jorA_apply]; apply fin3_ext; intro i
      rw [jorK, fin3MatCLM_apply, eq_of_ae_fin3 (Lp.coeFn_smul (-1 : ℂ) v0), Pi.smul_apply,
        smul_eq_mul]
      dsimp only [v0]
      fin_cases i <;> simp [jorKM, jorP1M, jorP0M, jorNM, Matrix.mulVec, dotProduct,
        Fin.sum_univ_three, mkFin3Lp_apply] <;> norm_num
    exact hv0_ne (congrArg Subtype.val (LinearPMap.eq_zero_of_apply_eq_smul hmem _ hKv0))
  ext z; refine ⟨fun ⟨hzb, hzs⟩ ↦ ?_, fun hz ↦ ?_⟩
  · rw [Set.mem_singleton_iff]; by_contra hne
    have hz0 : z ≠ 0 := fun h ↦ by subst h; simp [Metric.mem_ball] at hzb
    exact ((LinearPMap.mem_spectrum_iff A z).mp hzs) (jorA_res hz0 hne).1
  · rw [Set.mem_singleton_iff.mp hz]; exact ⟨Metric.mem_ball_self zero_lt_one, hspec_neg1⟩

private lemma jorA_iso :
    (jorS.complexGenerator jorS_isComplexLinear).IsIsolatedSpectralPoint (-1) :=
  LinearPMap.isIsolatedSpectralPoint_iff.mpr ⟨1, zero_lt_one, jorA_ball⟩

private lemma jorP_eq :
    (jorS.complexGenerator jorS_isComplexLinear).pointRieszProjection (-1) = jorP1 := by
  let A := jorS.complexGenerator jorS_isComplexLinear
  ext1 x
  rw [LinearPMap.pointRieszProjection_eq_circleCycle jorA_ball (by norm_num : (0 : ℝ) < 1 / 2)
    (by norm_num), LinearPMap.rieszProjection_def]
  have htr0 : ∀ s ∈ Cycle.trace (circleCycle (-1) (1 / 2)), s ≠ 0 ∧ s - (-1) ≠ 0 := fun s hs ↦ by
    rw [Cycle.trace_circleCycle, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2),
      Metric.mem_sphere] at hs
    exact ⟨fun h ↦ by subst h; norm_num at hs, fun h ↦ by
      rw [sub_eq_zero.mp h, dist_self] at hs; norm_num at hs⟩
  have hCin : (circleCycle (-1) (1 / 2)).IsIn A.resolventSet := Cycle.isIn_iff.mpr fun s hs ↦
    (jorA_res (htr0 s hs).1 fun h ↦ (htr0 s hs).2 (by rw [h, sub_self])).1
  rw [LinearPMap.rieszIntegral_apply hCin continuousOn_const]
  have hcongr : Cycle.integral (fun s ↦ (1 : ℂ) • A.resolvent s x) (circleCycle (-1) (1 / 2)) =
      Cycle.integral (fun s ↦
        (s⁻¹ • jorP0 x + (s - (-1))⁻¹ • jorP1 x) + ((s - (-1)) ^ (-2 : ℤ)) • jorN x)
        (circleCycle (-1) (1 / 2)) :=
    Cycle.integral_congr fun s hs ↦ by
      rw [one_smul, (jorA_res (htr0 s hs).1 fun h ↦ (htr0 s hs).2 (by rw [h, sub_self])).2,
        _root_.add_apply, _root_.add_apply, _root_.smul_apply, _root_.smul_apply,
        _root_.smul_apply, sub_neg_eq_add,
        show (s + 1) ^ (-2 : ℤ) = ((s + 1) ^ 2)⁻¹ by norm_cast]
  have hc1 : ContinuousOn (fun s : ℂ ↦ s⁻¹ • jorP0 x) (Cycle.trace (circleCycle (-1) (1 / 2))) :=
    (continuousOn_id.inv₀ fun s hs ↦ (htr0 s hs).1).smul continuousOn_const
  have hc2 : ContinuousOn (fun s ↦ (s - (-1))⁻¹ • jorP1 x)
      (Cycle.trace (circleCycle (-1) (1 / 2))) :=
    ((continuousOn_id.sub continuousOn_const).inv₀ fun s hs ↦
      (htr0 s hs).2).smul continuousOn_const
  have hc3 : ContinuousOn (fun s ↦ ((s - (-1)) ^ (-2 : ℤ)) • jorN x)
      (Cycle.trace (circleCycle (-1) (1 / 2))) :=
    ((continuousOn_id.sub continuousOn_const).zpow₀ _ fun s hs ↦
      Or.inl (htr0 s hs).2).smul continuousOn_const
  have hI0' : Cycle.integral (fun s : ℂ ↦ s⁻¹) (circleCycle (-1) (1 / 2)) = 0 := by
    have hz0 : (0 : ℂ) ∉ Cycle.trace (circleCycle (-1) (1 / 2)) := fun h ↦ (htr0 0 h).1 rfl
    have hcau := Cycle.cauchyIntegralFormula_nullHomologous (f := fun _ : ℂ ↦ (1 : ℂ)) isOpen_univ
      (differentiableOn_const 1) (Cycle.isIn_iff.mpr (subset_univ _))
      (Cycle.isNullHomologous_univ _) hz0
    rw [Cycle.windingNumber_circleCycle_eq_zero_of_lt_dist (by norm_num)
      (by norm_num [dist_eq_norm])] at hcau
    simpa using hcau
  have hI1 : Cycle.integral (fun s ↦ (s - (-1))⁻¹) (circleCycle (-1) (1 / 2)) =
      2 * (Real.pi : ℂ) * Complex.I := by
    rw [Cycle.integral_circleCycle]
    simpa using circleIntegral.integral_sub_center_inv (-1 : ℂ) (by norm_num : (1 / 2 : ℝ) ≠ 0)
  have hI2 : Cycle.integral (fun s ↦ (s - (-1)) ^ (-2 : ℤ)) (circleCycle (-1) (1 / 2)) =
      0 := by
    rw [Cycle.integral_circleCycle]
    exact circleIntegral.integral_sub_zpow_of_ne (by decide : (-2 : ℤ) ≠ -1) (-1) (-1) (1 / 2)
  rw [hcongr, Cycle.integral_add (f := fun s ↦ s⁻¹ • jorP0 x + (s - (-1))⁻¹ • jorP1 x)
      (g := fun s ↦ ((s - (-1)) ^ (-2 : ℤ)) • jorN x) (hc1.add hc2) hc3,
    Cycle.integral_add (f := fun s ↦ s⁻¹ • jorP0 x) (g := fun s ↦ (s - (-1))⁻¹ • jorP1 x) hc1 hc2,
    Cycle.integral_smul_const, Cycle.integral_smul_const, Cycle.integral_smul_const,
    hI0', hI1, hI2, zero_smul, zero_add, zero_smul, add_zero, smul_smul,
    inv_mul_cancel₀ (by simp [Real.pi_ne_zero, Complex.I_ne_zero]), one_smul]

private lemma jorN_eq :
    (jorS.complexGenerator jorS_isComplexLinear).pointRieszNilpotent (-1) = jorN := by
  ext1 x
  have hrel := LinearPMap.apply_pointRieszProjection_eq_smul_add_nilpotent jorA_iso x
  have hsub : (⟨(jorS.complexGenerator jorS_isComplexLinear).pointRieszProjection (-1) x,
      LinearPMap.pointRieszProjection_mem_domain jorA_iso x⟩ :
      (jorS.complexGenerator jorS_isComplexLinear).domain) =
      ⟨jorP1 x, by rw [jorA_dom]; trivial⟩ :=
    Subtype.ext (congrArg (fun T : _ →L[ℂ] _ ↦ T x) jorP_eq)
  have hkp : jorK (jorP1 x) = -jorP1 x + jorN x :=
    congrArg (fun T : _ →L[ℂ] _ ↦ T x) jorKP1
  rw [hsub, jorA_apply, hkp, jorP_eq, neg_one_smul] at hrel
  exact (add_left_cancel hrel).symm
private def jorRPWindow : RPWindow (Fin 3) unifFin3 :=
  { semigroup := jorS
    isComplexLinear := jorS_isComplexLinear
    numBlocks := 1
    resonance := fun _ ↦ -1
    order := fun _ ↦ 2
    remConst := 1
    remRate := 1
    map_const_one := fun t ↦ by
      rw [← jorS.realOperator_coe, jorS_eq t t.2 _, jorP0_eq, centeringProj_const]
      have hP1c : jorP1 (Lp.const 2 unifFin3 1) = 0 := fin3_ext fun i ↦ by
        rw [jorP1, fin3MatCLM_apply, eq_of_ae_fin3 (Lp.coeFn_zero ℂ 2 unifFin3)]
        fin_cases i <;> simp [jorP1M, jorP0M, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
          norm_num
      have hNc : jorN (Lp.const 2 unifFin3 1) = 0 := fin3_ext fun i ↦ by
        rw [jorN, fin3MatCLM_apply, eq_of_ae_fin3 (Lp.coeFn_zero ℂ 2 unifFin3)]
        fin_cases i <;> simp [jorNM, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;>
          norm_num
      simp [hP1c, hNc]
    l2Mean_map := fun t g ↦ by
      rw [← jorS.realOperator_coe, jorS_eq t t.2 g, jorP0_eq, map_add,
        ← algebraMap_smul ℂ (Real.exp (-t : ℝ)), map_smul, map_add,
        ← algebraMap_smul ℂ (t : ℝ), map_smul, l2Mean_centeringProj]
      have hm1 : l2Mean unifFin3 (jorP1 g) = 0 := by
        rw [l2Mean_apply, integral_fintype ((Lp.memLp _).integrable one_le_two)]
        simp [jorP1, fin3MatCLM_apply, jorP1M, jorP0M, unifFin3, measureReal_def, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three, Complex.real_smul]; ring
      have hmn : l2Mean unifFin3 (jorN g) = 0 := by
        rw [l2Mean_apply, integral_fintype ((Lp.memLp _).integrable one_le_two)]
        simp [jorN, fin3MatCLM_apply, jorNM, unifFin3, measureReal_def, Matrix.mulVec, dotProduct,
          Fin.sum_univ_three, Complex.real_smul]; ring
      simp [hm1, hmn]
    resonance_re_lt_zero := fun _ ↦ by norm_num
    isFinitePole := fun _ ↦ ⟨by norm_num, jorA_iso, by rw [jorN_eq, sq, jorN2]⟩
    remConst_pos := zero_lt_one
    remRate_pos := zero_lt_one
    rem_norm_le := fun t ht ↦ by
      have hrem_zero : jorS.complexLinearOperator jorS_isComplexLinear t.toNNReal -
          centeringProj unifFin3 -
          ∑ _ : Fin 1, rpBlockExp (jorS.complexGenerator jorS_isComplexLinear) (-1) 2 (t : ℂ) =
          0 := by
        ext1 x
        simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, _root_.sub_apply,
          _root_.zero_apply, rpBlockExp_def, Finset.sum_range_succ, Finset.sum_range_zero,
          zero_add, pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one,
          div_one, one_mul, jorP_eq, jorN_eq, _root_.smul_apply, _root_.add_apply]
        rw [congrArg (fun T : _ →L[ℂ] _ ↦ T x) jorNP1,
          jorS.complexLinearOperator_apply jorS_isComplexLinear, ← jorS.realOperator_coe,
          Real.coe_toNNReal t ht, jorS_eq t ht x, jorP0_eq,
          ← algebraMap_smul ℂ (Real.exp (-t)) _,
          ← algebraMap_smul ℂ t (jorN x), Complex.coe_algebraMap, Complex.ofReal_exp]
        simp [smul_add]
      rw [hrem_zero, norm_zero]; positivity }

private lemma jorRPWindow_generator_eq :
    jorRPWindow.generator = jorS.complexGenerator jorS_isComplexLinear := by
  rw [RPWindow.generator_def]; rfl

/-- **Concrete `Fin 3` order-2 Jordan witness**: constructs an `RPWindow` at `λ = -1` of order
`2` (`N ≠ 0`, `N² = 0`, not a pole of order `1`), and an observable `f` whose nilpotent correlation
residue `𝒜_{0,1}^f = 0` vanishes while its nilpotent response residue `ℛ_{0,1}^f(B) = 2 ≠ 0`
scales at `(-λ)⁻² = 1`. -/
theorem exists_orderTwo_jordan_rpWindow :
    ∃ (μ : Measure (Fin 3)) (_ : IsProbabilityMeasure μ) (W : RPWindow (Fin 3) μ)
      (B : Lp ℂ 2 μ →ₗ.[ℂ] Lp ℂ 2 μ) (hdom : W.generator.domain ≤ B.domain) (f : Lp ℂ 2 μ),
      W.numBlocks = 1 ∧ (∀ j : Fin W.numBlocks, W.resonance j = -1 ∧ W.order j = 2 ∧
        ¬ W.generator.IsFiniteSpectralPole (W.resonance j) 1 ∧ W.nilp j ≠ 0 ∧
        corrResidue W f j 1 = 0 ∧
        rpResponseResidue W B f j 1
          (hdom (W.nilp_pow_mul_proj_mem_domain (centeredObs μ f) j 1)) = 2) := by
  let e0 : Lp ℂ 2 unifFin3 := mkFin3Lp ![2, -1, -1]
  let f : Lp ℂ 2 unifFin3 := mkFin3Lp ![0, 1, -1]
  let Bop : Lp ℂ 2 unifFin3 →L[ℂ] Lp ℂ 2 unifFin3 :=
    (pairL2BL unifFin3 e0).smulRight (Lp.const 2 unifFin3 (1 : ℂ))
  let B : Lp ℂ 2 unifFin3 →ₗ.[ℂ] Lp ℂ 2 unifFin3 := Bop.toLinearMap.toPMap ⊤
  have hfc : centeredObs unifFin3 f = f := by
    have hm : l2Mean unifFin3 f = 0 := by
      rw [l2Mean_apply, integral_fintype ((Lp.memLp f).integrable one_le_two)]
      dsimp [f]
      simp [unifFin3, measureReal_def, mkFin3Lp_apply, Fin.sum_univ_three]
    rw [centeredObs_def, centeringProj_apply, hm, map_zero, sub_zero]
  have hNf : jorN f = e0 := fin3_ext fun i ↦ by
    rw [jorN, fin3MatCLM_apply]; dsimp [f, e0]
    fin_cases i <;> simp [jorNM, Matrix.mulVec, dotProduct, Fin.sum_univ_three, mkFin3Lp_apply] <;>
      norm_num
  have hNe : jorN ≠ 0 := fun h0 ↦ by
    have hz0 := congrArg (fun x : Lp ℂ 2 unifFin3 ↦ x 0)
      (hNf.symm.trans (congrArg (fun T : _ →L[ℂ] _ ↦ T f) h0))
    rw [zero_apply, mkFin3Lp_apply,
      eq_of_ae_fin3 (Lp.coeFn_zero ℂ 2 unifFin3)] at hz0
    norm_num at hz0
  refine ⟨unifFin3, unifFin3_prob, jorRPWindow, B, fun _ _ ↦ trivial, f, rfl, fun j ↦ ?_⟩
  have hW_nilp : jorRPWindow.nilp j = jorN := by
    rw [RPWindow.nilp_def, jorRPWindow_generator_eq]; exact jorN_eq
  have hW_proj : jorRPWindow.proj j = jorP1 := by
    rw [RPWindow.proj_def, jorRPWindow_generator_eq]; exact jorP_eq
  have hnot1 : ¬ jorRPWindow.generator.IsFiniteSpectralPole (jorRPWindow.resonance j) 1 := by
    intro h1
    have hnil1 : jorRPWindow.nilp j ^ 1 = 0 := by
      rw [RPWindow.nilp_def]; exact h1.nilpotent_pow
    rw [pow_one, hW_nilp] at hnil1
    exact hNe hnil1
  have hblock : (jorRPWindow.nilp j ^ 1 * jorRPWindow.proj j) (centeredObs unifFin3 f) = e0 := by
    rw [hfc, pow_one, hW_nilp, hW_proj]
    exact (congrArg (fun T : _ →L[ℂ] _ ↦ T f) jorNP1).trans hNf
  have hcorr : corrResidue jorRPWindow f j 1 = 0 := by
    rw [corrResidue_def, hblock, hfc, pairL2_def,
      integral_fintype (integrable_pairL2 unifFin3 f e0)]
    dsimp [f, e0]
    simp [unifFin3, measureReal_def, mkFin3Lp_apply, Fin.sum_univ_three]
  have hmemB : (jorRPWindow.nilp j ^ 1 * jorRPWindow.proj j) (centeredObs unifFin3 f) ∈
      B.domain := by
    dsimp [B]; exact Submodule.mem_top
  have hme0 : e0 ∈ B.domain := by dsimp [B]; exact Submodule.mem_top
  have hresp : rpResponseResidue jorRPWindow B f j 1 hmemB = 2 := by
    rw [rpResponseResidue_def, perturbationFunctional_def]
    have hsub : (⟨(jorRPWindow.nilp j ^ 1 * jorRPWindow.proj j) (centeredObs unifFin3 f),
        hmemB⟩ : B.domain) = ⟨e0, hme0⟩ := Subtype.ext hblock
    rw [hsub]
    change l2Mean unifFin3 (Bop e0) = 2
    simp only [Bop, ContinuousLinearMap.smulRight_apply, pairL2BL_apply, map_smul,
      l2Mean_const, smul_eq_mul, mul_one]
    rw [pairL2_def, integral_fintype (integrable_pairL2 unifFin3 e0 e0)]
    dsimp [e0]
    simp [unifFin3, measureReal_def, mkFin3Lp_apply, Fin.sum_univ_three]
    norm_num
  exact ⟨rfl, rfl, hnot1, hW_nilp ▸ hNe, hcorr, hresp⟩

end OrderTwoJordanWitness

end Papers.arxiv_2609_02614

end
