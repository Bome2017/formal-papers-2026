module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dan Cristofaro-Gardiner, "The symplectic
   Hadamard question", arXiv:2607.12940, https://arxiv.org/abs/2607.12940. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_12940.WeinsteinLiouville
public import Papers.arxiv_2607_12940.WeinsteinLocal

import TauCeti.Geometry.Manifold.IntegralCurve.Basic
import TauCeti.Geometry.Manifold.IntegralCurve.GlobalFlow
import TauCeti.Geometry.Manifold.IntegralCurve.Monotone
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.MFDeriv
import TauCeti.Geometry.Symplectic.Liouville.Scaling

/-!
# Globalizing a locally radial complete Liouville flow

This module proves the flow-globalization step for Proposition 2.2.1 (`prop:weinstein`) of Dan
Cristofaro-Gardiner's *The symplectic Hadamard question* (`arXiv:2607.12940`, single staged
version): given a smooth symplectic two-form `Ω` on `M`, a centered standard Euclidean Darboux chart
`chart : M → V = ℝⁿ × ℝⁿ` around `p ∈ M` (`chart p = 0`), and a complete `C^∞` Liouville vector
field `Z̃` (`L_{Z̃} Ω = Ω`) that:

1. is `chart.symm`-related on `B_a = {z | euclNormSq z < a²}` to the standard radial Liouville
   field `Z₀(z) = (1 / 2) • z`,
2. vanishes at `p` and satisfies `d(r²)_x(Z̃ x) > 0` for all `x ≠ p`, where `r² = distSq p` is
   smooth and has compact closed metric balls,

there exists a global symplectomorphism `Φ : M ≃ₘ V` pulling `stdSymplecticForm.constSmooth` back
to `Ω`.

The proof defines `Ψ : V → M` by contracting `z ∈ V` into `B_a` via `exp(-T / 2) • z`, applying
`ψ = chart.symm`, and flowing forward for time `T` under `Z̃`. Independence of `T` follows from the
agreement of the backward flow of `Z̃` with radial contraction on `B_a`; local diffeomorphism and
symplecticity `Ψ^* Ω = ω₀` follow from `IsLiouvilleVectorField.mpullback_globalFlow_eq_exp_smul`
and quadratic scaling of `ω₀`; injectivity follows by picking a common `T`; and surjectivity
follows from compactness of `closedBall p (dist p x) \ ψ '' B_a` forcing every backward flow line
into `ψ '' B_a`.

## Main declarations

* `Papers.arxiv_2607_12940.exists_symplectomorphism_of_modified_liouville`: flow globalization
  from a locally radial complete Liouville vector field with strict radial Lyapunov function.

## Source correspondence

* Realization of the Weinstein-manifold globalization cited in Section 2.2.1 (L603 of
  `hadamard_arxiv.tex`), Proposition `prop:weinstein`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Bundle Filter Function Metric Real Set TauCeti TauCeti.Manifold Topology
open scoped ContDiff InnerProductSpace Manifold Topology

namespace Papers.arxiv_2607_12940

/-- **Flow globalization lemma.** Given a complete `C^∞` Liouville vector field `Z̃` of a smooth
two-form `Ω` on `M` (`L_{Z̃} Ω = Ω`), a centered standard Darboux chart `chart : M → V` with
`p ∈ chart.source`, `chart p = 0`, and radius `a > 0` such that:
- `B_a = {z | euclNormSq z < a²} ⊆ chart.target`,
- on `B_a`, `ψ = chart.symm` intertwines the radial field `z ↦ (1/2) • z` with `Z̃`,
- `r² = distSq p` is smooth, `Z̃ p = 0`, and `dr²_x(Z̃ x) > 0` for all `x ≠ p`,
- closed distance balls `closedBall p R` are compact,
there exists a global symplectomorphism `Φ : M ≃ₘ V` pulling `ω₀.constSmooth` back to `Ω`. -/
theorem exists_symplectomorphism_of_modified_liouville
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (Ω : SmoothTwoForm I M) (p : M) {n : ℕ}
    (hdistSq_smooth : ContMDiff I 𝓘(ℝ) ∞ (distSq p))
    (hcompact_ball : ∀ r : ℝ, IsCompact (Metric.closedBall p r))
    (chart : PartialDiffeomorph I
      𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) M
      (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ∞)
    (hp_src : p ∈ chart.source) (hchart_p : chart p = 0)
    (hchart_symp : ∀ x ∈ chart.source, ∀ v w : TangentSpace I x,
      Ω.eval₂ x v w = stdSymplecticForm (mvfderiv I chart x v) (mvfderiv I chart x w))
    {a : ℝ} (ha : 0 < a)
    (hBa_sub : {z | euclNormSq z < a ^ 2} ⊆ chart.target)
    (Ztilde : (x : M) → TangentSpace I x)
    (hZtilde_smooth : ContMDiff I I.tangent ∞ (fun x ↦ (⟨x, Ztilde x⟩ : TangentBundle I M)))
    (hZtilde_liouville : IsLiouvilleVectorField Ω.1 Ztilde)
    (hZtilde_complete : IsCompleteVectorField Ztilde)
    (hZtilde_p : Ztilde p = 0)
    (hZtilde_radial : ∀ z, euclNormSq z < a ^ 2 →
      mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) I chart.symm z
        ((2⁻¹ : ℝ) • z) = Ztilde (chart.symm z))
    (hZtilde_pos : ∀ x : M, x ≠ p → 0 < mvfderiv I (distSq p) x (Ztilde x)) :
    ∃ Φ : M ≃ₘ⟮I, 𝓘(ℝ, EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))⟯
        (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
      SmoothForm.mpullback Φ Φ.contMDiff
        (stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))).constSmooth = Ω := by
  let _ : IsManifold I 1 M := IsManifold.of_le (n := ∞) (by simp)
  let _ : IsManifold I 2 M := IsManifold.of_le (n := ∞) (by simp)
  let V := EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  let ω₀ : SymplecticForm V := stdSymplecticForm (V := EuclideanSpace ℝ (Fin n))
  let ψ := chart.symm
  let B_a : Set V := {z | euclNormSq z < a ^ 2}
  have hBa_open : IsOpen B_a := isOpen_euclBall a
  have ha2_pos : 0 < a ^ 2 := sq_pos_of_pos ha
  have hZtilde1 : ContMDiff I I.tangent 1 (fun x ↦ (⟨x, Ztilde x⟩ : TangentBundle I M)) :=
    hZtilde_smooth.of_le (by simp)
  have hZtilde2 : ContMDiff I I.tangent 2 (fun x ↦ (⟨x, Ztilde x⟩ : TangentBundle I M)) :=
    hZtilde_smooth.of_le (by simp)
  let φ : Flow ℝ M := globalFlow Ztilde hZtilde1 hZtilde_complete
  let φD : ℝ → M ≃ₘ⟮I, I⟯ M := fun t ↦
    globalFlowDiffeomorph hZtilde_complete le_top hZtilde_smooth t
  have hφD_apply : ∀ t x, φD t x = φ t x := fun t x ↦
    globalFlowDiffeomorph_apply hZtilde_complete le_top hZtilde_smooth t x
  -- Step 1: On `B_a`, backward flow matches radial contraction: `φ s (ψ w) = ψ (exp(s/2) • w)`
  -- for all `w ∈ B_a` and `s ≤ 0`.
  have hflow_Ba : ∀ w ∈ B_a, ∀ s : ℝ, s ≤ 0 → φ s (ψ w) = ψ (Real.exp (s / 2) • w) := by
    intro w hw s hs
    have hε_ex : ∃ ε : ℝ, 0 < ε ∧ Real.exp ε * euclNormSq w < a ^ 2 := by
      by_cases hw0 : w = 0
      · subst hw0
        exact ⟨1, zero_lt_one, by simpa using ha2_pos⟩
      · have hpos : 0 < euclNormSq w := euclNormSq_pos_iff.mpr hw0
        have hlt : 1 < a ^ 2 / euclNormSq w := (one_lt_div hpos).mpr hw
        refine ⟨Real.log (a ^ 2 / euclNormSq w) / 2, half_pos (Real.log_pos hlt), ?_⟩
        have hlt_log : Real.log (a ^ 2 / euclNormSq w) / 2 < Real.log (a ^ 2 / euclNormSq w) :=
          half_lt_self (Real.log_pos hlt)
        calc Real.exp (Real.log (a ^ 2 / euclNormSq w) / 2) * euclNormSq w
            < Real.exp (Real.log (a ^ 2 / euclNormSq w)) * euclNormSq w := by gcongr
          _ = (a ^ 2 / euclNormSq w) * euclNormSq w := by
              rw [Real.exp_log (div_pos ha2_pos hpos)]
          _ = a ^ 2 := div_mul_cancel₀ _ hpos.ne'
    obtain ⟨ε, hε_pos, hε_lt⟩ := hε_ex
    let c : ℝ → V := fun t ↦ Real.exp (t / 2) • w
    have hc_Ba : ∀ t ∈ Ioo (s - 1) ε, c t ∈ B_a := by
      intro t ht
      change euclNormSq (Real.exp (t / 2) • w) < a ^ 2
      rw [euclNormSq_smul, ← Real.exp_nat_mul]
      have h2t : (2 : ℕ) * (t / 2) = t := by push_cast; ring
      rw [h2t]
      calc Real.exp t * euclNormSq w
          ≤ Real.exp ε * euclNormSq w :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht.2.le) (euclNormSq_nonneg w)
        _ < a ^ 2 := hε_lt
    have hc_ic : IsMIntegralCurveOn (I := 𝓘(ℝ, V)) c
        (fun z : V ↦ ((2⁻¹ : ℝ) • z : TangentSpace 𝓘(ℝ, V) z)) (Ioo (s - 1) ε) := by
      refine (isMIntegralCurveOn_iff_isIntegralCurveOn (E := V) (γ := c)
        (v := fun z : V ↦ ((2⁻¹ : ℝ) • z : TangentSpace 𝓘(ℝ, V) z))
        (s := Ioo (s - 1) ε)).mpr fun t _ ↦ ?_
      have hd : HasDerivAt c ((Real.exp (t / 2) * (2⁻¹ : ℝ)) • w) t := by
        have h1 : HasDerivAt (fun u : ℝ ↦ Real.exp (u / 2)) (Real.exp (t / 2) * (2⁻¹ : ℝ)) t := by
          simpa only [div_eq_mul_inv, id_eq, one_mul] using
            ((hasDerivAt_id t).mul_const (2⁻¹ : ℝ)).exp
        exact h1.smul_const w
      have hsmul : (Real.exp (t / 2) * (2⁻¹ : ℝ)) • w = (2⁻¹ : ℝ) • c t := by
        dsimp only [c]
        rw [mul_comm, mul_smul]
      rw [hsmul] at hd
      exact hd.hasDerivWithinAt
    have hψc_ic : IsMIntegralCurveOn (I := I) (ψ ∘ c) Ztilde (Ioo (s - 1) ε) :=
      hc_ic.map_of_mfderiv_eq (I' := I)
        (fun t ht ↦ chart.symm.mdifferentiableAt (by simp) (hBa_sub (hc_Ba t ht)))
        (fun t ht ↦ hZtilde_radial (c t) (hc_Ba t ht))
    have h0_mem : (0 : ℝ) ∈ Ioo (s - 1) ε := ⟨by linarith, hε_pos⟩
    have hs_mem : s ∈ Ioo (s - 1) ε := ⟨by linarith, hs.trans_lt hε_pos⟩
    have hinit : (ψ ∘ c) 0 = ψ w := by simp [c]
    have heq := hψc_ic.eqOn_maximalIntegralCurve hZtilde1 h0_mem hinit hs_mem
    simpa only [φ, globalFlow_apply, Function.comp_apply, c] using heq
  -- Step 2: Scaling property of `ω₀` and Darboux pullback along `ψ`.
  have hψ_symp : ∀ z ∈ chart.target, ∀ v w : V,
      Ω.eval₂ (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z v) (mfderiv 𝓘(ℝ, V) I ψ z w) = ω₀ v w := by
    intro z hz v w
    have hsrc : ψ z ∈ chart.source := chart.map_target hz
    rw [hchart_symp (ψ z) hsrc]
    have h1 : mvfderiv I chart (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z v) = v := by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact chart.mfderiv_apply_mfderiv_symm_apply (by simp) hz v
    have h2 : mvfderiv I chart (ψ z) (mfderiv 𝓘(ℝ, V) I ψ z w) = w := by
      rw [mvfderiv_apply_eq_mfderiv_apply]
      exact chart.mfderiv_apply_mfderiv_symm_apply (by simp) hz w
    rw [h1, h2]
  have hflow_symp : ∀ (t : ℝ) (x : M) (v w : TangentSpace I x),
      Ω.eval₂ (φD t x) (mfderiv I I (φD t) x v) (mfderiv I I (φD t) x w) =
        Real.exp t * Ω.eval₂ x v w := by
    intro t x v w
    have hΩ_diff : MDifferentiable I (I.prod 𝓘(ℝ, E [⋀^Fin 2]→L[ℝ] ℝ))
        (fun y ↦ TotalSpace.mk' (E [⋀^Fin 2]→L[ℝ] ℝ) y (Ω.1 y)) :=
      Ω.contMDiff.mdifferentiable (by simp)
    have hscale := hZtilde_liouville.mpullback_globalFlow_eq_exp_smul hZtilde_complete hZtilde2
      hΩ_diff t
    have heval := congrArg (fun α : RoughForm I M ℝ 2 ↦ α x ![v, w]) hscale
    have hcoe : (φD t : M → M) = globalFlow Ztilde (hZtilde2.of_le one_le_two) hZtilde_complete t :=
      funext fun y ↦ hφD_apply t y
    rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply, hcoe]
    have hmp : mpullback I I (globalFlow Ztilde (hZtilde2.of_le one_le_two) hZtilde_complete t)
        Ω.1 x ![v, w] =
        Ω.1 (globalFlow Ztilde (hZtilde2.of_le one_le_two) hZtilde_complete t x)
          ![mfderiv I I (globalFlow Ztilde (hZtilde2.of_le one_le_two) hZtilde_complete t) x v,
            mfderiv I I (globalFlow Ztilde (hZtilde2.of_le one_le_two) hZtilde_complete t) x w] :=
      mpullback_apply_pair _ Ω.1 x v w
    rw [← hmp, heval]
    rfl
  -- Step 3: Define `Ψ : V → M` using an explicit contracting time `T z`.
  let T_of : V → ℝ := fun z ↦ max 0 (Real.log (2 * euclNormSq z / a ^ 2) + 1)
  have hT_nonneg : ∀ z : V, 0 ≤ T_of z := fun z ↦ le_max_left _ _
  have hT_in_Ba : ∀ z : V, ∀ T : ℝ, T_of z ≤ T → Real.exp (-T / 2) • z ∈ B_a := by
    intro z T hT
    change euclNormSq (Real.exp (-T / 2) • z) < a ^ 2
    rw [euclNormSq_smul, ← Real.exp_nat_mul]
    have h2T : (2 : ℕ) * (-T / 2) = -T := by push_cast; ring
    rw [h2T]
    by_cases hz0 : z = 0
    · subst hz0
      simpa using ha2_pos
    · have hpos : 0 < euclNormSq z := euclNormSq_pos_iff.mpr hz0
      have hlog_lt : Real.log (2 * euclNormSq z / a ^ 2) < T := by
        have h1 : Real.log (2 * euclNormSq z / a ^ 2) + 1 ≤ T_of z := le_max_right _ _
        linarith
      have hratio : 2 * euclNormSq z / a ^ 2 < Real.exp T := by
        rw [← Real.exp_log (div_pos (by positivity) ha2_pos)]
        exact Real.exp_lt_exp.mpr hlog_lt
      have hmul : 2 * euclNormSq z < Real.exp T * a ^ 2 := (div_lt_iff₀ ha2_pos).mp hratio
      rw [Real.exp_neg]
      calc (Real.exp T)⁻¹ * euclNormSq z
          < (Real.exp T)⁻¹ * (Real.exp T * a ^ 2) := by
            refine mul_lt_mul_of_pos_left ?_ (inv_pos.mpr (Real.exp_pos T))
            linarith
        _ = a ^ 2 := inv_mul_cancel_left₀ (Real.exp_pos T).ne' (a ^ 2)
  let Ψ : V → M := fun z ↦ φ (T_of z) (ψ (Real.exp (-T_of z / 2) • z))
  -- Step 4: Time-independence: for any `T` with `exp(-T / 2) • z ∈ B_a`,
  -- `Ψ z = φ T (ψ (exp(-T / 2) • z))`.
  have hΨ_eq : ∀ (z : V) (T : ℝ), Real.exp (-T / 2) • z ∈ B_a →
      Ψ z = φ T (ψ (Real.exp (-T / 2) • z)) := by
    intro z T hT
    have hcomp : ∀ T₁ T₂ : ℝ, T₁ ≤ T₂ → Real.exp (-T₁ / 2) • z ∈ B_a →
        φ T₂ (ψ (Real.exp (-T₂ / 2) • z)) = φ T₁ (ψ (Real.exp (-T₁ / 2) • z)) := by
      intro T₁ T₂ h12 hB1
      have hdiff : T₁ - T₂ ≤ 0 := sub_nonpos.mpr h12
      have hsmul : Real.exp ((T₁ - T₂) / 2) • (Real.exp (-T₁ / 2) • z) =
          Real.exp (-T₂ / 2) • z := by
        rw [smul_smul, ← Real.exp_add]
        congr 2
        ring
      have hback := hflow_Ba (Real.exp (-T₁ / 2) • z) hB1 (T₁ - T₂) hdiff
      rw [hsmul] at hback
      rw [← hback, ← Flow.map_add]
      have hadd : T₂ + (T₁ - T₂) = T₁ := by ring
      rw [hadd]
    have hT0 : Real.exp (-T_of z / 2) • z ∈ B_a := hT_in_Ba z (T_of z) le_rfl
    rcases le_total (T_of z) T with hle | hle
    · exact (hcomp (T_of z) T hle hT0).symm
    · exact hcomp T (T_of z) hle hT
  -- Step 5: `Ψ` is a `C^∞` local diffeomorphism and pulls `Ω` back to `ω₀`.
  let scaleCLE : ℝ → V ≃L[ℝ] V := fun T ↦
    LinearEquiv.toContinuousLinearEquiv
      { toFun := fun z ↦ Real.exp (-T / 2) • z
        map_add' := fun x y ↦ smul_add _ x y
        map_smul' := fun c x ↦ smul_comm _ c x
        invFun := fun z ↦ Real.exp (T / 2) • z
        left_inv := fun z ↦ by
          dsimp only
          rw [smul_smul, ← Real.exp_add]
          have : T / 2 + -T / 2 = 0 := by ring
          rw [this, Real.exp_zero, one_smul]
        right_inv := fun z ↦ by
          dsimp only
          rw [smul_smul, ← Real.exp_add]
          have : -T / 2 + T / 2 = 0 := by ring
          rw [this, Real.exp_zero, one_smul] }
  let scaleD : ℝ → V ≃ₘ⟮𝓘(ℝ, V), 𝓘(ℝ, V)⟯ V := fun T ↦ (scaleCLE T).toDiffeomorph
  have hscaleD_apply : ∀ T z, scaleD T z = Real.exp (-T / 2) • z := fun _ _ ↦ rfl
  have hΨ_local : ∀ z₀ : V, ∃ (T : ℝ) (U : Set V), IsOpen U ∧ z₀ ∈ U ∧
      MapsTo (scaleD T) U B_a ∧
      EqOn Ψ (fun z ↦ φD T (ψ (scaleD T z))) U := by
    intro z₀
    let T := T_of z₀
    let U : Set V := (scaleD T) ⁻¹' B_a
    have hU_open : IsOpen U := hBa_open.preimage (scaleD T).continuous
    have hz₀_U : z₀ ∈ U := by
      change scaleD T z₀ ∈ B_a
      rw [hscaleD_apply]
      exact hT_in_Ba z₀ T le_rfl
    refine ⟨T, U, hU_open, hz₀_U, fun _ hz ↦ hz, fun z hz ↦ ?_⟩
    dsimp only
    rw [hφD_apply, hscaleD_apply]
    exact hΨ_eq z T hz
  have hΨ_locDiffeo : IsLocalDiffeomorph 𝓘(ℝ, V) I ∞ Ψ := by
    intro z₀
    obtain ⟨T, U, hU_open, hz₀_U, hU_maps, hΨ_eqOn⟩ := hΨ_local z₀
    let F_loc : V → M := fun z ↦ φD T (ψ (scaleD T z))
    have hF_smooth : ContMDiffOn 𝓘(ℝ, V) I ∞ F_loc U :=
      (φD T).contMDiff.comp_contMDiffOn
        (chart.contMDiffOn_invFun.comp ((scaleD T).contMDiff.contMDiffOn)
          (fun _ hz ↦ hBa_sub (hU_maps hz)))
    have hΨ_smooth : ContMDiffOn 𝓘(ℝ, V) I ∞ Ψ U := hF_smooth.congr hΨ_eqOn
    have hloc1 : IsLocalDiffeomorphAt 𝓘(ℝ, V) 𝓘(ℝ, V) ∞ (scaleD T) z₀ :=
      (scaleD T).isLocalDiffeomorph z₀
    have hloc2 : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ ψ (scaleD T z₀) :=
      isLocalDiffeomorphAt_of_eqOn (Φ := chart.symm) (hBa_sub (hU_maps hz₀_U)) (fun _ _ ↦ rfl)
    have hloc3 : IsLocalDiffeomorphAt I I ∞ (φD T) (ψ (scaleD T z₀)) :=
      (φD T).isLocalDiffeomorph (ψ (scaleD T z₀))
    have hF_locDiffeo : IsLocalDiffeomorphAt 𝓘(ℝ, V) I ∞ F_loc z₀ :=
      (hloc1.comp (hg := hloc2)).comp (hg := hloc3)
    have hev : Ψ =ᶠ[𝓝 z₀] F_loc := eventually_of_mem (hU_open.mem_nhds hz₀_U) hΨ_eqOn
    have hex_e : ∃ e : TangentSpace 𝓘(ℝ, V) z₀ ≃L[ℝ] TangentSpace I (Ψ z₀),
        (e : TangentSpace 𝓘(ℝ, V) z₀ →L[ℝ] TangentSpace I (Ψ z₀)) = mfderiv 𝓘(ℝ, V) I Ψ z₀ := by
      let e₀ : V ≃L[ℝ] E := hF_locDiffeo.mfderivToContinuousLinearEquiv (by simp)
      refine ⟨e₀, ?_⟩
      ext u
      have hmf := congrArg (fun L : V →L[ℝ] E ↦ L u)
        (hev.mfderiv_eq (I := 𝓘(ℝ, V)) (I' := I))
      exact hmf.symm
    obtain ⟨e, he⟩ := hex_e
    exact isLocalDiffeomorphAt_of_mfderiv_eq hΨ_smooth hU_open hz₀_U
      BoundarylessManifold.isInteriorPoint (by simp) he
  have hΨ_pullback : SmoothForm.mpullback Ψ hΨ_locDiffeo.contMDiff Ω = ω₀.constSmooth := by
    rw [SmoothBundleForm.ext_eval₂_iff]
    intro z₀ v w
    obtain ⟨T, U, hU_open, hz₀_U, hU_maps, hΨ_eqOn⟩ := hΨ_local z₀
    have hev : Ψ =ᶠ[𝓝 z₀] (fun z ↦ φD T (ψ (scaleD T z))) :=
      eventually_of_mem (hU_open.mem_nhds hz₀_U) hΨ_eqOn
    have hscale_md : MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, V) (scaleD T) z₀ :=
      (scaleD T).contMDiff.mdifferentiable (by simp) z₀
    have hψ_md : MDifferentiableAt 𝓘(ℝ, V) I ψ (scaleD T z₀) :=
      chart.symm.mdifferentiableAt (by simp) (hBa_sub (hU_maps hz₀_U))
    have hφ_md : MDifferentiableAt I I (φD T) (ψ (scaleD T z₀)) :=
      (φD T).contMDiff.mdifferentiable (by simp) (ψ (scaleD T z₀))
    have hcomp_deriv : ∀ u : TangentSpace 𝓘(ℝ, V) z₀,
        mfderiv 𝓘(ℝ, V) I (fun z ↦ φD T (ψ (scaleD T z))) z₀ u =
        mfderiv I I (φD T) (ψ (scaleD T z₀))
          (mfderiv 𝓘(ℝ, V) I ψ (scaleD T z₀) ((Real.exp (-T / 2) • (u : V) : V))) := by
      intro u
      have h1 : (fun z ↦ φD T (ψ (scaleD T z))) = ⇑(φD T) ∘ (ψ ∘ ⇑(scaleD T)) := rfl
      rw [h1, mfderiv_comp z₀ hφ_md (hψ_md.comp z₀ hscale_md), ContinuousLinearMap.comp_apply,
        mfderiv_comp z₀ hψ_md hscale_md, ContinuousLinearMap.comp_apply]
      congr 2
      rw [mfderiv_eq_fderiv]
      have hlin : (⇑(scaleD T) : V → V) = (scaleCLE T).toContinuousLinearMap := rfl
      rw [hlin, ContinuousLinearMap.fderiv]
      rfl
    rw [SmoothForm.eval₂_mpullback]
    let v' : V := v
    let w' : V := w
    have hconst : SmoothBundleForm.eval₂ ω₀.constSmooth z₀ v w = ω₀ v' w' :=
      ω₀.constSmooth_apply z₀ v w
    rw [hconst]
    have hgoal : Ω.eval₂ (Ψ z₀) (mfderiv 𝓘(ℝ, V) I Ψ z₀ v) (mfderiv 𝓘(ℝ, V) I Ψ z₀ w) =
        Ω.eval₂ (φD T (ψ (scaleD T z₀)))
          (mfderiv I I (φD T) (ψ (scaleD T z₀))
            (mfderiv 𝓘(ℝ, V) I ψ (scaleD T z₀) ((Real.exp (-T / 2) • v' : V))))
          (mfderiv I I (φD T) (ψ (scaleD T z₀))
            (mfderiv 𝓘(ℝ, V) I ψ (scaleD T z₀) ((Real.exp (-T / 2) • w' : V)))) := by
      let F_loc : V → M := fun z ↦ φD T (ψ (scaleD T z))
      have h1 : Ω.eval₂ (Ψ z₀) (mfderiv 𝓘(ℝ, V) I Ψ z₀ v) (mfderiv 𝓘(ℝ, V) I Ψ z₀ w) =
          Ω.eval₂ (F_loc z₀) (mfderiv 𝓘(ℝ, V) I F_loc z₀ v) (mfderiv 𝓘(ℝ, V) I F_loc z₀ w) := by
        have hmp_eq : TauCeti.mpullback 𝓘(ℝ, V) I Ψ Ω.1 z₀ =
            TauCeti.mpullback 𝓘(ℝ, V) I F_loc Ω.1 z₀ :=
          Filter.EventuallyEq.mpullback_eq (I := 𝓘(ℝ, V)) (I' := I) hev Ω.1
        rw [SmoothBundleForm.eval₂_apply, SmoothBundleForm.eval₂_apply]
        have hp1 : Ω.1 (Ψ z₀) ![mfderiv 𝓘(ℝ, V) I Ψ z₀ v, mfderiv 𝓘(ℝ, V) I Ψ z₀ w] =
            TauCeti.mpullback 𝓘(ℝ, V) I Ψ Ω.1 z₀ ![v, w] :=
          (TauCeti.mpullback_apply_pair Ψ Ω.1 z₀ v w).symm
        have hp2 : Ω.1 (F_loc z₀) ![mfderiv 𝓘(ℝ, V) I F_loc z₀ v, mfderiv 𝓘(ℝ, V) I F_loc z₀ w] =
            TauCeti.mpullback 𝓘(ℝ, V) I F_loc Ω.1 z₀ ![v, w] :=
          (TauCeti.mpullback_apply_pair F_loc Ω.1 z₀ v w).symm
        rw [hp1, hp2, hmp_eq]
      rw [h1]
      dsimp only [F_loc]
      exact congrArg₂ (Ω.eval₂ (φD T (ψ (scaleD T z₀)))) (hcomp_deriv v) (hcomp_deriv w)
    rw [hgoal, hflow_symp T (ψ (scaleD T z₀)), hψ_symp (scaleD T z₀) (hBa_sub (hU_maps hz₀_U))]
    have hbilin : ω₀ (Real.exp (-T / 2) • v') (Real.exp (-T / 2) • w') =
        Real.exp (-T / 2) * (Real.exp (-T / 2) * ω₀ v' w') := by
      change ω₀.toBilinForm (Real.exp (-T / 2) • v') (Real.exp (-T / 2) • w') =
        Real.exp (-T / 2) * (Real.exp (-T / 2) * ω₀.toBilinForm v' w')
      rw [LinearMap.map_smul₂ ω₀.toBilinForm, LinearMap.map_smul (ω₀.toBilinForm v'),
        smul_eq_mul, smul_eq_mul]
    rw [hbilin, ← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
    have hzero : T + -T / 2 + -T / 2 = 0 := by ring
    rw [hzero, Real.exp_zero, one_mul]
  -- Step 6: Injectivity of `Ψ`.
  have hΨ_inj : Function.Injective Ψ := by
    intro z₁ z₂ h12
    let T := max (T_of z₁) (T_of z₂)
    have hB1 : Real.exp (-T / 2) • z₁ ∈ B_a := hT_in_Ba z₁ T (le_max_left _ _)
    have hB2 : Real.exp (-T / 2) • z₂ ∈ B_a := hT_in_Ba z₂ T (le_max_right _ _)
    rw [hΨ_eq z₁ T hB1, hΨ_eq z₂ T hB2, ← hφD_apply, ← hφD_apply] at h12
    have hψ_eq := (φD T).injective h12
    have hsmul_eq := chart.symm.injOn (hBa_sub hB1) (hBa_sub hB2) hψ_eq
    exact smul_right_injective V (Real.exp_pos (-T / 2)).ne' hsmul_eq
  -- Step 7: Surjectivity of `Ψ` using compactness of `closedBall p (dist p x) \ ψ '' B_a`.
  have hΨ_surj : Function.Surjective Ψ := by
    intro x
    let U_a : Set M := ψ '' B_a
    have hUa_open : IsOpen U_a := by
      have heq : U_a = chart.source ∩ chart ⁻¹' B_a := by
        ext y
        constructor
        · rintro ⟨z, hz, rfl⟩
          exact ⟨chart.map_target (hBa_sub hz), by simpa [ψ, chart.right_inv (hBa_sub hz)] using hz⟩
        · rintro ⟨hy, hyB⟩
          exact ⟨chart y, hyB, chart.left_inv hy⟩
      rw [heq]
      exact chart.contMDiffOn_toFun.continuousOn.isOpen_inter_preimage chart.open_source hBa_open
    have hp_Ua : p ∈ U_a := by
      refine ⟨0, ?_, ?_⟩
      · change euclNormSq (0 : V) < a ^ 2
        simpa using ha2_pos
      · rw [← hchart_p]
        exact chart.left_inv hp_src
    -- Backward orbit `γ t := φ (-t) x` has `distSq p (γ t)` nonincreasing.
    let γ : ℝ → M := fun t ↦ φ (-t) x
    have hγ_cont : Continuous γ :=
      φ.continuous continuous_neg continuous_const
    have hderiv_γ : ∀ t : ℝ,
        HasDerivAt (fun s ↦ distSq p (γ s)) (-mvfderiv I (distSq p) (γ t) (Ztilde (γ t))) t := by
      intro t
      have hfwd : HasDerivAt (fun u ↦ distSq p (φ u x))
          (mvfderiv I (distSq p) (φ (-t) x) (Ztilde (φ (-t) x))) (-t) :=
        Manifold.hasDerivAt_comp_curve (hdistSq_smooth.mdifferentiable (by simp) (φ (-t) x))
          (isMIntegralCurve_globalFlow hZtilde1 hZtilde_complete x (-t))
      have hcomp := hfwd.comp t (hasDerivAt_neg t)
      simpa only [Function.comp_def, γ, mul_neg_one] using hcomp
    have hmvf_nonneg : ∀ y : M, 0 ≤ mvfderiv I (distSq p) y (Ztilde y) := by
      intro y
      by_cases hyp : y = p
      · subst hyp
        rw [hZtilde_p, map_zero]
      · exact (hZtilde_pos y hyp).le
    have hγ_anti : Antitone (fun t ↦ distSq p (γ t)) :=
      antitone_of_hasDerivAt_nonpos hderiv_γ (fun t ↦ neg_nonpos.mpr (hmvf_nonneg (γ t)))
    have hγ_ball : ∀ t : ℝ, 0 ≤ t → γ t ∈ Metric.closedBall p (dist p x) := by
      intro t ht
      have hle : distSq p (γ t) ≤ distSq p (γ 0) := hγ_anti ht
      simp only [γ, neg_zero, Flow.map_zero_apply, distSq_apply] at hle
      rw [Metric.mem_closedBall, dist_comm]
      have hsq : dist p (φ (-t) x) ≤ dist p x := by
        nlinarith [dist_nonneg (x := p) (y := φ (-t) x), dist_nonneg (x := p) (y := x)]
      exact hsq
    -- Show `∃ t ≥ 0, γ t ∈ U_a`.
    have hex_enter : ∃ t : ℝ, 0 ≤ t ∧ γ t ∈ U_a := by
      by_contra hno
      have hno' : ∀ t : ℝ, 0 ≤ t → γ t ∉ U_a := fun t ht hmem ↦ hno ⟨t, ht, hmem⟩
      let K : Set M := Metric.closedBall p (dist p x) \ U_a
      have hK_compact : IsCompact K := (hcompact_ball (dist p x)).diff hUa_open
      have hf_cont : Continuous (fun y : M ↦ mvfderiv I (distSq p) y (Ztilde y)) := by
        have hcomp : Continuous (tangentMap I 𝓘(ℝ) (distSq p) ∘
            fun y ↦ (⟨y, Ztilde y⟩ : TangentBundle I M)) :=
          (hdistSq_smooth.contMDiff_tangentMap (m := 0) (by simp)).continuous.comp
            hZtilde_smooth.continuous
        have hproj : Continuous (fun q : TangentBundle 𝓘(ℝ) ℝ ↦ (q.2 : ℝ)) :=
          continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ)).continuous
        refine (hproj.comp hcomp).congr fun y ↦ ?_
        rw [mvfderiv_apply_eq_mfderiv_apply]
        rfl
      have hK_ne : K.Nonempty := ⟨x, ⟨by simp [Metric.mem_closedBall, dist_comm],
        by simpa [γ] using hno' 0 le_rfl⟩⟩
      obtain ⟨y₀, hy₀K, hy₀_min⟩ := hK_compact.exists_isMinOn hK_ne hf_cont.continuousOn
      have hy₀_ne : y₀ ≠ p := fun h ↦ hy₀K.2 (h ▸ hp_Ua)
      set ε := mvfderiv I (distSq p) y₀ (Ztilde y₀)
      have hε_pos : 0 < ε := hZtilde_pos y₀ hy₀_ne
      have hderiv_le : ∀ t ∈ Icc (0 : ℝ) (distSq p x / ε + 1),
          HasDerivAt (fun s ↦ distSq p (γ s) + ε * s)
            (-mvfderiv I (distSq p) (γ t) (Ztilde (γ t)) + ε) t := fun t _ ↦
        (hderiv_γ t).add (by simpa using (hasDerivAt_id t).const_mul ε)
      have hderiv_nonpos : ∀ t ∈ Icc (0 : ℝ) (distSq p x / ε + 1),
          -mvfderiv I (distSq p) (γ t) (Ztilde (γ t)) + ε ≤ 0 := by
        intro t ht
        have hγK : γ t ∈ K := ⟨hγ_ball t ht.1, hno' t ht.1⟩
        have hle : ε ≤ mvfderiv I (distSq p) (γ t) (Ztilde (γ t)) := isMinOn_iff.mp hy₀_min _ hγK
        linarith
      let T_end : ℝ := distSq p x / ε + 1
      have hT_end_pos : 0 ≤ T_end := by
        dsimp only [T_end]
        have hnn : 0 ≤ distSq p x := by rw [distSq_apply]; exact sq_nonneg _
        positivity
      have hanti_aux : AntitoneOn (fun s ↦ distSq p (γ s) + ε * s) (Icc 0 T_end) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 T_end)
          (fun t ht ↦ (hderiv_le t ht).continuousAt.continuousWithinAt)
          (fun t ht ↦ (hderiv_le t (interior_subset ht)).hasDerivWithinAt)
          (fun t ht ↦ hderiv_nonpos t (interior_subset ht))
      have hle_end := hanti_aux ⟨le_rfl, hT_end_pos⟩ ⟨hT_end_pos, le_rfl⟩ hT_end_pos
      have hγ0 : distSq p (γ 0) = distSq p x := by simp [γ]
      have hnn_end : 0 ≤ distSq p (γ T_end) := by rw [distSq_apply]; exact sq_nonneg _
      have hεT : ε * T_end = distSq p x + ε := by
        dsimp only [T_end]
        field_simp [hε_pos.ne']
      linarith
    obtain ⟨t, ht_nn, w, hw_Ba, hγt_eq⟩ := hex_enter
    let z : V := Real.exp (t / 2) • w
    have hz_Ba : Real.exp (-t / 2) • z ∈ B_a := by
      have hsm : Real.exp (-t / 2) • z = w := by
        dsimp only [z]
        rw [smul_smul, ← Real.exp_add]
        have : -t / 2 + t / 2 = 0 := by ring
        rw [this, Real.exp_zero, one_smul]
      rwa [hsm]
    refine ⟨z, ?_⟩
    rw [hΨ_eq z t hz_Ba]
    have hsm : Real.exp (-t / 2) • z = w := by
      dsimp only [z]
      rw [smul_smul, ← Real.exp_add]
      have : -t / 2 + t / 2 = 0 := by ring
      rw [this, Real.exp_zero, one_smul]
    rw [hsm, hγt_eq]
    dsimp only [γ]
    rw [← Flow.map_add, add_neg_cancel, Flow.map_zero_apply]
  -- Step 8: Upgrade `Ψ` to a global diffeomorphism and return `Φ = Ψ⁻¹`.
  let Ψ_diffeo : V ≃ₘ⟮𝓘(ℝ, V), I⟯ M := hΨ_locDiffeo.diffeomorphOfBijective ⟨hΨ_inj, hΨ_surj⟩
  have hΨ_diffeo_pull : SmoothForm.mpullback Ψ_diffeo Ψ_diffeo.contMDiff Ω = ω₀.constSmooth := by
    have hcoe : (⇑Ψ_diffeo : V → M) = Ψ := IsLocalDiffeomorph.coe_diffeomorphOfBijective _ _
    rw [SmoothBundleForm.ext_eval₂_iff]
    intro z v w
    rw [SmoothForm.eval₂_mpullback, hcoe, ← SmoothForm.eval₂_mpullback _ hΨ_locDiffeo.contMDiff,
      hΨ_pullback]
  exact ⟨Ψ_diffeo.symm, SmoothForm.mpullback_symm_eq_of_mpullback_eq hΨ_diffeo_pull⟩

end Papers.arxiv_2607_12940
