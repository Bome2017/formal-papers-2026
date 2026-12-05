module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vinit Ranjan, Jisun Park, Bartolomeo
   Stellato, "Learning Distributionally Robust First-Order Methods for Convex Optimization",
   arXiv:2605.06585 (v2), https://arxiv.org/abs/2605.06585. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_06585.FiniteSample
public import Papers.arxiv_2605_06585.InterpolationRisk
public import Papers.arxiv_2605_06585.SolutionMethod
public import Papers.arxiv_2605_06585.ExtendedInterpolation

/-!
# Certified Performance Bounds and Joint Intended-Domain Witness

Formalizes Theorem 2 (`thm:compare_risk`) of `arXiv:2605.06585v2` — certifying that the
true risk of a `(DR-L2O)` optimizer learned at the uniform finite-sample Wasserstein radius from
Theorem 1 is simultaneously bounded by `(L2O) + ε̄ · Lip(ℓ)` and `(OPT-PEP)` with probability at
least `1 - β` — together with its end-to-end instantiations (constructing the optimizer under
primal `(PEP)` Slater strict feasibility and wiring Lemma 4) and a single non-degenerate
`d = 2, K = 1, N = 2` quadratic gradient-descent witness jointly verifying all main results:

- **Theorem 2 (`\label{thm:compare_risk}`)**: `thm_compare_risk`,
  `thm_compare_risk_of_hasPepPrimalSlater`, `thm_compare_risk_algoLipschitz`,
  `thm_compare_risk_gradDescent`.
- **Joint intended-domain witness**: `exists_joint_quadratic_gd_dr_l2o_witness`.

## Source correspondence

- `arXiv:2605.06585v2`, Section 4.2 Theorem 2 (`thm:compare_risk`) and
  Appendix B.3 proof (`main.tex:2269–2340`): `thm_compare_risk`,
  `thm_compare_risk_of_hasPepPrimalSlater`, `thm_compare_risk_algoLipschitz`,
  `thm_compare_risk_gradDescent`.
-/

public section

namespace Papers.arxiv_2605_06585

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix

/-! ### 1. Theorem 2 (`\label{thm:compare_risk}`): Certified Out-of-Sample Bounds for `(DR-L2O)` -/

section CertifiedBounds

private lemma trueRisk_comp_eq_map {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    [PseudoMetricSpace E] [OpensMeasurableSpace E] {P_inst : Measure Ω} {f : Ω → E}
    (hf : Measurable f) {L : ℝ≥0} {ℓ : E → ℝ} (hℓ : LipschitzWith L ℓ) :
    trueRisk (fun z ↦ ℓ (f z)) P_inst = trueRisk ℓ (P_inst.map f) := by
  rw [trueRisk_def, trueRisk_def, integral_map hf.aemeasurable hℓ.continuous.aestronglyMeasurable]

/-- **Theorem 2 (`\label{thm:compare_risk}`): Certified Performance Bounds for `(DR-L2O)`.**
Under compact nonempty `Θ ⊆ E_Θ` (Assumption 2), `N ≥ 1`, `β ∈ (0, 1)`, `a > 0`, `R ≥ 0`,
`L_bar ≥ 0`, `δ > 0`, measurable `Ξ θ`, measurable `algo θ` supported in `Ξ θ ∩ closedBall 0 R`
and `L_bar`-Lipschitz over `Θ × Z` (`P_inst Zᶜ = 0`), `L_ℓ`-Lipschitz loss family `ℓ θ` bounded
above on `Ξ θ`, and any sample-dependent `(DR-L2O)` optimizer `θ_star : (Fin N → Ω) → E_Θ` at
the Theorem 1 uniform radius `ε_bar = uniformDroRadius ...`:
with `P_inst^N`-probability at least `1 - β`, the learned optimizer `θ_star zHat` simultaneously
satisfies BOTH certified out-of-sample risk bounds:
1. `trueRisk (fun z ↦ ℓ (θ_star zHat) (algo (θ_star zHat) z)) P_inst ≤ l2oVal + ε_bar * L_ℓ`,
2. `trueRisk (fun z ↦ ℓ (θ_star zHat) (algo (θ_star zHat) z)) P_inst ≤ optPepVal`. -/
theorem thm_compare_risk {E_Θ Ω : Type*} [NormedAddCommGroup E_Θ] [NormedSpace ℝ E_Θ]
    [FiniteDimensional ℝ E_Θ] [MeasurableSpace Ω] {Θ : Set E_Θ} (hΘ : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) {P_inst : Measure Ω} [IsProbabilityMeasure P_inst]
    {Z : Set Ω} (hZ : P_inst Zᶜ = 0) {K N : ℕ} (hN : 1 ≤ N) {a R L_bar β δ : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hL_bar : 0 ≤ L_bar) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {Ξ : E_Θ → Set (LiftedSpace K)} (hΞ : ∀ θ ∈ Θ, MeasurableSet (Ξ θ))
    {algo : E_Θ → Ω → LiftedSpace K} (h_meas : ∀ θ ∈ Θ, Measurable (algo θ))
    (h_supp : ∀ θ ∈ Θ, ∀ z ∈ Z, algo θ z ∈ Ξ θ ∩ Metric.closedBall 0 R)
    (h_lip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z ∈ Z, ‖algo θ₁ z - algo θ₂ z‖ ≤ L_bar * ‖θ₁ - θ₂‖)
    {L_ℓ : ℝ≥0} {ℓ : E_Θ → LiftedSpace K → ℝ} (hℓ : ∀ θ ∈ Θ, LipschitzWith L_ℓ (ℓ θ))
    (hbdd : ∀ θ ∈ Θ, BddAbove (ℓ θ '' Ξ θ))
    {θ_star : (Fin N → Ω) → E_Θ}
    (hopt : ∀ zHat : Fin N → Ω, (∀ i, zHat i ∈ Z) →
      IsDrL2OOptimal Θ Ξ (fun θ i ↦ algo θ (zHat i))
        (uniformDroRadius K (Module.finrank ℝ E_Θ) (Metric.diam Θ) a
          MeasureTheory.fournierGuillinConstOne
          (MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a) L_bar N β δ)
        ℓ (θ_star zHat)) :
    let c₁ := MeasureTheory.fournierGuillinConstOne
    let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
    let ε_bar := uniformDroRadius K (Module.finrank ℝ E_Θ) (Metric.diam Θ) a c₁ c₂ L_bar N β δ
    0 < ε_bar ∧
      ENNReal.ofReal (1 - β) ≤
        (Measure.pi fun _ : Fin N ↦ P_inst) {zHat : Fin N → Ω |
          (∀ i, zHat i ∈ Z) ∧
            trueRisk (fun z ↦ ℓ (θ_star zHat) (algo (θ_star zHat) z)) P_inst ≤
              l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (fun i ↦ algo θ (zHat i))) + ε_bar * (L_ℓ : ℝ) ∧
            trueRisk (fun z ↦ ℓ (θ_star zHat) (algo (θ_star zHat) z)) P_inst ≤
              optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ))} ∧
      1 - β ≤
        (Measure.pi fun _ : Fin N ↦ P_inst).real {zHat : Fin N → Ω |
          (∀ i, zHat i ∈ Z) ∧
            trueRisk (fun z ↦ ℓ (θ_star zHat) (algo (θ_star zHat) z)) P_inst ≤
              l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (fun i ↦ algo θ (zHat i))) + ε_bar * (L_ℓ : ℝ) ∧
            trueRisk (fun z ↦ ℓ (θ_star zHat) (algo (θ_star zHat) z)) P_inst ≤
              optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ))} := by
  intro c₁ c₂ ε_bar
  have _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨hε_pos, -, hreal_ball⟩ := thm_finite_sample_droBall hΘ hΘ_ne hZ hN ha hR hL_bar hβ hδ
    hΞ h_meas h_supp h_lip
  let P_N : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ P_inst
  let E_ball : Set (Fin N → Ω) :=
    {zHat | (∀ i, zHat i ∈ Z) ∧
      ∀ θ ∈ Θ, P_inst.map (algo θ) ∈
        droBall (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar}
  let E_cmp : Set (Fin N → Ω) :=
    {zHat | (∀ i, zHat i ∈ Z) ∧
      trueRisk (fun z ↦ ℓ (θ_star zHat) (algo (θ_star zHat) z)) P_inst ≤
        l2oVal Θ (fun θ ↦ empRisk (ℓ θ) (fun i ↦ algo θ (zHat i))) + ε_bar * (L_ℓ : ℝ) ∧
      trueRisk (fun z ↦ ℓ (θ_star zHat) (algo (θ_star zHat) z)) P_inst ≤
        optPepVal Θ (fun θ ↦ optPepObj (Ξ θ) (ℓ θ))}
  have hsub : E_ball ⊆ E_cmp := fun zHat ⟨hz_Z, hz_ball⟩ ↦ by
    have hopt_z := hopt zHat hz_Z
    have hθ_mem : θ_star zHat ∈ Θ := (isDrL2OOptimal_iff.mp hopt_z).1
    have hξ : ∀ θ ∈ Θ, ∀ i, algo θ (zHat i) ∈ Ξ θ :=
      fun θ hθ i ↦ (h_supp θ hθ (zHat i) (hz_Z i)).1
    have hbounds := trueRisk_le_l2o_add_and_optPep_of_mem_droBall hξ hε_pos.le hℓ hbdd hopt_z
      (hz_ball (θ_star zHat) hθ_mem)
    refine ⟨hz_Z, ?_, ?_⟩
    · rw [trueRisk_comp_eq_map (h_meas (θ_star zHat) hθ_mem) (hℓ (θ_star zHat) hθ_mem)]
      exact hbounds.1
    · rw [trueRisk_comp_eq_map (h_meas (θ_star zHat) hθ_mem) (hℓ (θ_star zHat) hθ_mem)]
      exact hbounds.2
  have hreal_cmp : 1 - β ≤ P_N.real E_cmp :=
    hreal_ball.trans (measureReal_mono hsub (measure_ne_top P_N _))
  have henn_cmp : ENNReal.ofReal (1 - β) ≤ P_N E_cmp := by
    have h := ENNReal.ofReal_le_ofReal hreal_cmp
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P_N _)] at h
  exact ⟨hε_pos, henn_cmp, hreal_cmp⟩

/-- **Theorem 2 with constructed `(DR-L2O)` optimizer under primal `(PEP)` Slater strict
feasibility.** Combines `exists_isDrL2OOptimal_of_hasPepPrimalSlater` (Remark 3 repair) with
`thm_compare_risk` for a continuous `(PEP)` program family `P : E_Θ → PepProgram K M`: no
external optimizer oracle is assumed; a sample-dependent `(DR-L2O)` minimizer `θ_star` exists
and satisfies both certified risk bounds with probability at least `1 - β`. -/
theorem thm_compare_risk_of_hasPepPrimalSlater {E_Θ Ω : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [FiniteDimensional ℝ E_Θ] [MeasurableSpace Ω] {Θ : Set E_Θ}
    (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty) {P_inst : Measure Ω} [IsProbabilityMeasure P_inst]
    {Z : Set Ω} (hZ : P_inst Zᶜ = 0) {K M N : ℕ} (hN : 1 ≤ N) {a R L_bar β δ : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hL_bar : 0 ≤ L_bar) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {P : E_Θ → PepProgram K M} (hP_cont : ContinuousOnPepProgram P Θ)
    (hP_slater : ∀ θ ∈ Θ, HasPepPrimalSlater (P θ))
    (hP_bdd : ∀ θ ∈ Θ, BddAbove ((P θ).obj '' (P θ).xiSet))
    {algo : E_Θ → Ω → LiftedSpace K} (h_meas : ∀ θ ∈ Θ, Measurable (algo θ))
    (h_supp : ∀ θ ∈ Θ, ∀ z ∈ Z, algo θ z ∈ (P θ).xiSet ∩ Metric.closedBall 0 R)
    (h_lip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z ∈ Z, ‖algo θ₁ z - algo θ₂ z‖ ≤ L_bar * ‖θ₁ - θ₂‖) :
    let c₁ := MeasureTheory.fournierGuillinConstOne
    let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
    let ε_bar := uniformDroRadius K (Module.finrank ℝ E_Θ) (Metric.diam Θ) a c₁ c₂ L_bar N β δ
    ∃ (L_obj : ℝ≥0) (θ_star : (Fin N → Ω) → E_Θ),
      (∀ θ ∈ Θ, LipschitzWith L_obj (P θ).obj) ∧
      (∀ zHat : Fin N → Ω, (∀ i, zHat i ∈ Z) →
        IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet) (fun θ i ↦ algo θ (zHat i)) ε_bar
          (fun θ ↦ (P θ).obj) (θ_star zHat)) ∧
      0 < ε_bar ∧
      ENNReal.ofReal (1 - β) ≤
        (Measure.pi fun _ : Fin N ↦ P_inst) {zHat : Fin N → Ω |
          (∀ i, zHat i ∈ Z) ∧
            trueRisk (fun z ↦ (P (θ_star zHat)).obj (algo (θ_star zHat) z)) P_inst ≤
              l2oVal Θ (fun θ ↦ empRisk (P θ).obj (fun i ↦ algo θ (zHat i))) +
                ε_bar * (L_obj : ℝ) ∧
            trueRisk (fun z ↦ (P (θ_star zHat)).obj (algo (θ_star zHat) z)) P_inst ≤
              optPepVal Θ (fun θ ↦ optPepObj (P θ).xiSet (P θ).obj)} := by
  classical
  intro c₁ c₂ ε_bar
  have hN_pos : 0 < N := hN
  have hε_pos : 0 < ε_bar :=
    uniformDroRadius_pos MeasureTheory.one_lt_fournierGuillinConstOne
      (MeasureTheory.fournierGuillinConstTwo_pos (LiftedSpace K)
        (three_le_finrank_liftedSpace K) hR)
      Metric.diam_nonneg hL_bar hN hβ hδ
  have hP_c : ContinuousOn (fun θ ↦ (P θ).Aobj) Θ ∧ ContinuousOn (fun θ ↦ (P θ).bobj) Θ :=
    let h := continuousOnPepProgram_iff.mp hP_cont
    ⟨h.1, h.2.1⟩
  have hcObj_cont : ContinuousOn (fun θ ↦ ‖(P θ).cObj‖) Θ :=
    ((WithLp.prod_continuous_toLp (p := 2) (α := Matrix.SymmFrobenius (Fin (K + 2)))
      (β := EuclideanSpace ℝ (Fin (K + 1)))).comp_continuousOn
      (hP_c.1.prodMk hP_c.2)).norm
  obtain ⟨θ_max, -, hθ_max⟩ := hΘ.exists_isMaxOn hΘ_ne hcObj_cont
  let L_obj : ℝ≥0 := ‖(P θ_max).cObj‖₊
  have hLip_obj : ∀ θ ∈ Θ, LipschitzWith L_obj (P θ).obj := fun θ hθ ↦ by
    have hnorm_le : ‖(P θ).cObj‖ ≤ (L_obj : ℝ) := hθ_max hθ
    refine LipschitzWith.of_dist_le_mul fun ξ₁ ξ₂ ↦ ?_
    rw [Real.dist_eq, dist_eq_norm, PepProgram.obj_apply, PepProgram.obj_apply, ← inner_sub_right]
    exact (abs_real_inner_le_norm (P θ).cObj (ξ₁ - ξ₂)).trans
      (mul_le_mul_of_nonneg_right hnorm_le (norm_nonneg _))
  have hΞ_meas : ∀ θ ∈ Θ, MeasurableSet (P θ).xiSet := fun θ _ ↦ (P θ).isClosed_xiSet.measurableSet
  have hξ_cont : ∀ zHat : Fin N → Ω, (∀ i, zHat i ∈ Z) →
      ∀ i, ContinuousOn (fun θ ↦ algo θ (zHat i)) Θ := fun zHat hz_Z i ↦
    (lipschitzOnWith_iff_dist_le_mul (K := Real.toNNReal L_bar).mpr fun θ₁ hθ₁ θ₂ hθ₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hL_bar]
      exact h_lip θ₁ hθ₁ θ₂ hθ₂ (zHat i) (hz_Z i)).continuousOn
  have hex_opt : ∀ zHat : Fin N → Ω, (∀ i, zHat i ∈ Z) →
      ∃ θ_s, IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet) (fun θ i ↦ algo θ (zHat i)) ε_bar
        (fun θ ↦ (P θ).obj) θ_s := fun zHat hz_Z ↦
    exists_isDrL2OOptimal_of_hasPepPrimalSlater hΘ hΘ_ne hN_pos hε_pos hP_cont
      (hξ_cont zHat hz_Z) (fun θ hθ i ↦ (h_supp θ hθ (zHat i) (hz_Z i)).1) hP_slater
  let θ_star : (Fin N → Ω) → E_Θ := fun zHat ↦
    if h : ∀ i, zHat i ∈ Z then (hex_opt zHat h).choose else hΘ_ne.some
  have hθ_opt : ∀ zHat : Fin N → Ω, (∀ i, zHat i ∈ Z) →
      IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet) (fun θ i ↦ algo θ (zHat i)) ε_bar
        (fun θ ↦ (P θ).obj) (θ_star zHat) := fun zHat hz_Z ↦ by
    dsimp only [θ_star]
    rw [dite_eq_left hz_Z]
    exact (hex_opt zHat hz_Z).choose_spec
  obtain ⟨-, henn, -⟩ := thm_compare_risk hΘ hΘ_ne hZ hN ha hR hL_bar hβ hδ hΞ_meas h_meas
    h_supp h_lip hLip_obj hP_bdd hθ_opt
  exact ⟨L_obj, θ_star, hLip_obj, hθ_opt, hε_pos, henn⟩

/-- **End-to-end Theorem 2 instantiation from Lemma 4 (`algo_map_lipschitz`).** Produces uniform
boundedness radius `R ≥ 0` and Lipschitz constant `L_bar > 0` directly from `CompositeModel`,
constructs `(DR-L2O)` minimizers `θ_star` under `HasPepPrimalSlater`, and certifies both
out-of-sample risk bounds with `P_inst^N`-probability at least `1 - β`. -/
theorem thm_compare_risk_algoLipschitz {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [FiniteDimensional ℝ E_Θ] {Θ : Set E_Θ} (hΘ : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) {d K M N : ℕ} (hN : 1 ≤ N) {L L_θ η : ℝ≥0} (hη : 0 < η)
    {R₀ M_f M_g a β δ : ℝ} (ha : 0 < a) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    [MeasurableSpace (CompositeInstance d)] {P_inst : Measure (CompositeInstance d)}
    [IsProbabilityMeasure P_inst] {Z : Set (CompositeInstance d)} (hZ : P_inst Zᶜ = 0)
    (hZ_bd : ∀ w ∈ Z, IsBoundedComposite L η R₀ M_f M_g w)
    {rules : (k : ℕ) → StepRule E_Θ k} (hreg : ∀ k < K, (rules k).IsRegularOn L_θ Θ)
    {P : E_Θ → PepProgram K M} (hP_cont : ContinuousOnPepProgram P Θ)
    (hP_slater : ∀ θ ∈ Θ, HasPepPrimalSlater (P θ))
    (hP_bdd : ∀ θ ∈ Θ, BddAbove ((P θ).obj '' (P θ).xiSet))
    (h_meas : ∀ θ ∈ Θ, Measurable fun w : CompositeInstance d ↦ algoLifted rules K θ w)
    (h_feas : ∀ θ ∈ Θ, ∀ w ∈ Z, algoLifted rules K θ w ∈ (P θ).xiSet) :
    ∃ (R L_bar : ℝ) (L_obj : ℝ≥0) (θ_star : (Fin N → CompositeInstance d) → E_Θ),
      0 ≤ R ∧ 0 < L_bar ∧
      let c₁ := MeasureTheory.fournierGuillinConstOne
      let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
      let ε_bar := uniformDroRadius K (Module.finrank ℝ E_Θ) (Metric.diam Θ) a c₁ c₂ L_bar N β δ
      (∀ θ ∈ Θ, LipschitzWith L_obj (P θ).obj) ∧
      (∀ wHat : Fin N → CompositeInstance d, (∀ i, wHat i ∈ Z) →
        IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet) (fun θ i ↦ algoLifted rules K θ (wHat i)) ε_bar
          (fun θ ↦ (P θ).obj) (θ_star wHat)) ∧
      0 < ε_bar ∧
      ENNReal.ofReal (1 - β) ≤
        (Measure.pi fun _ : Fin N ↦ P_inst) {wHat : Fin N → CompositeInstance d |
          (∀ i, wHat i ∈ Z) ∧
            trueRisk (fun w ↦ (P (θ_star wHat)).obj (algoLifted rules K (θ_star wHat) w)) P_inst ≤
              l2oVal Θ (fun θ ↦ empRisk (P θ).obj (fun i ↦ algoLifted rules K θ (wHat i))) +
                ε_bar * (L_obj : ℝ) ∧
            trueRisk (fun w ↦ (P (θ_star wHat)).obj (algoLifted rules K (θ_star wHat) w)) P_inst ≤
              optPepVal Θ (fun θ ↦ optPepObj (P θ).xiSet (P θ).obj)} := by
  obtain ⟨R, hR_pos, hR_bd⟩ := exists_bound_algoLifted hΘ hη hZ_bd hreg
  obtain ⟨L_bar, hLbar_pos, hLip⟩ := algo_map_lipschitz hΘ hη hZ_bd hreg
  have hsupp : ∀ θ ∈ Θ, ∀ w ∈ Z, algoLifted rules K θ w ∈ (P θ).xiSet ∩ Metric.closedBall 0 R :=
    fun θ hθ w hw ↦ ⟨h_feas θ hθ w hw, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hR_bd θ hθ w hw).2.2⟩
  obtain ⟨L_obj, θ_star, hLip_obj, hopt, hε_pos, henn⟩ :=
    thm_compare_risk_of_hasPepPrimalSlater hΘ hΘ_ne hZ hN ha hR_pos.le hLbar_pos.le hβ hδ
      hP_cont hP_slater hP_bdd h_meas hsupp hLip
  exact ⟨R, L_bar, L_obj, θ_star, hR_pos.le, hLbar_pos, hLip_obj, hopt, hε_pos, henn⟩

/-- **End-to-end Theorem 2 instantiation for time-varying gradient descent**
(`gradLifted (gradDescentCoeff K) K θ z` over compact step-size box
`Θ ⊆ EuclideanSpace ℝ (Fin K)`). -/
theorem thm_compare_risk_gradDescent {d K M N : ℕ} (hN : 1 ≤ N)
    {Θ : Set (EuclideanSpace ℝ (Fin K))} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {L : ℝ≥0} {R₀ M_f a β δ : ℝ} (ha : 0 < a) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    [MeasurableSpace (ProblemInstance d)] {P_inst : Measure (ProblemInstance d)}
    [IsProbabilityMeasure P_inst] {Z : Set (ProblemInstance d)} (hZ : P_inst Zᶜ = 0)
    (hZ_bd : ∀ z ∈ Z,
      IsSmoothInstance L z ∧ ‖z.x0 - z.xStar‖ ≤ R₀ ∧ ‖objGrad z z.xStar‖ ≤ M_f)
    {R : ℝ} (hR : 0 ≤ R)
    (hR_bd : ∀ θ ∈ Θ, ∀ z ∈ Z, ‖gradLifted (gradDescentCoeff K) K θ z‖ ≤ R)
    {P : EuclideanSpace ℝ (Fin K) → PepProgram K M} (hP_cont : ContinuousOnPepProgram P Θ)
    (hP_slater : ∀ θ ∈ Θ, HasPepPrimalSlater (P θ))
    (hP_bdd : ∀ θ ∈ Θ, BddAbove ((P θ).obj '' (P θ).xiSet))
    (h_meas : ∀ θ ∈ Θ, Measurable fun z : ProblemInstance d ↦ gradLifted (gradDescentCoeff K) K θ z)
    (h_feas : ∀ θ ∈ Θ, ∀ z ∈ Z, gradLifted (gradDescentCoeff K) K θ z ∈ (P θ).xiSet) :
    ∃ (L_bar : ℝ) (L_obj : ℝ≥0) (θ_star : (Fin N → ProblemInstance d) → EuclideanSpace ℝ (Fin K)),
      0 < L_bar ∧
      let c₁ := MeasureTheory.fournierGuillinConstOne
      let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
      let ε_bar := uniformDroRadius K K (Metric.diam Θ) a c₁ c₂ L_bar N β δ
      (∀ θ ∈ Θ, LipschitzWith L_obj (P θ).obj) ∧
      (∀ zHat : Fin N → ProblemInstance d, (∀ i, zHat i ∈ Z) →
        IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet)
          (fun θ i ↦ gradLifted (gradDescentCoeff K) K θ (zHat i)) ε_bar
          (fun θ ↦ (P θ).obj) (θ_star zHat)) ∧
      0 < ε_bar ∧
      ENNReal.ofReal (1 - β) ≤
        (Measure.pi fun _ : Fin N ↦ P_inst) {zHat : Fin N → ProblemInstance d |
          (∀ i, zHat i ∈ Z) ∧
            trueRisk (fun z ↦ (P (θ_star zHat)).obj
                (gradLifted (gradDescentCoeff K) K (θ_star zHat) z)) P_inst ≤
              l2oVal Θ (fun θ ↦ empRisk (P θ).obj
                (fun i ↦ gradLifted (gradDescentCoeff K) K θ (zHat i))) +
                ε_bar * (L_obj : ℝ) ∧
            trueRisk (fun z ↦ (P (θ_star zHat)).obj
                (gradLifted (gradDescentCoeff K) K (θ_star zHat) z)) P_inst ≤
              optPepVal Θ (fun θ ↦ optPepObj (P θ).xiSet (P θ).obj)} := by
  obtain ⟨L_bar, hLbar_pos, hLip⟩ := algo_map_lipschitz_gradDescent hΘ hZ_bd
  have hsupp : ∀ θ ∈ Θ, ∀ z ∈ Z,
      gradLifted (gradDescentCoeff K) K θ z ∈ (P θ).xiSet ∩ Metric.closedBall 0 R :=
    fun θ hθ z hz ↦ ⟨h_feas θ hθ z hz, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR_bd θ hθ z hz⟩
  obtain ⟨L_obj, θ_star, hLip_obj, hopt, hε_pos, henn⟩ :=
    thm_compare_risk_of_hasPepPrimalSlater hΘ hΘ_ne hZ hN ha hR hLbar_pos.le hβ hδ
      hP_cont hP_slater hP_bdd h_meas hsupp hLip
  rw [finrank_euclideanSpace_fin] at hopt hε_pos henn
  exact ⟨L_bar, L_obj, θ_star, hLbar_pos, hLip_obj, hopt, hε_pos, henn⟩

end CertifiedBounds

/-! ### 2. Joint Intended-Domain Non-Vacuity Witness Across All Main Results -/

section JointWitness

private lemma hasGradientAt_half_norm_sq_fin2 (x : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) x x := by
  rw [hasGradientAt_iff_tendsto]
  have hrem : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      ‖y - x‖⁻¹ * ‖‖y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - ⟪x, y - x⟫_ℝ‖) =
      fun y ↦ (1 / 2 : ℝ) * ‖y - x‖ := by
    ext y
    have hid : ‖y‖ ^ 2 / 2 - ‖x‖ ^ 2 / 2 - ⟪x, y - x⟫_ℝ = ‖y - x‖ ^ 2 / 2 := by
      have hns : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪y, x⟫_ℝ + ‖x‖ ^ 2 := norm_sub_sq_real y x
      rw [real_inner_comm x y] at hns
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
    rw [hid, Real.norm_of_nonneg (by positivity)]
    by_cases hyx : ‖y - x‖ = 0 <;> [simp [hyx]; field_simp [hyx]]
  rw [hrem]
  have ht : Tendsto (fun y : EuclideanSpace ℝ (Fin 2) ↦ (1 / 2 : ℝ) * ‖y - x‖) (𝓝 x)
      (𝓝 ((1 / 2 : ℝ) * ‖x - x‖)) :=
    tendsto_const_nhds.mul ((continuous_id.sub continuous_const).norm.tendsto x)
  simpa [sub_self] using ht

private lemma objGrad_quad_fin2 (x0 : EuclideanSpace ℝ (Fin 2)) :
    objGrad (quadProblemInstance 2 x0) = id := by
  ext y
  have htoReal : (fun w ↦ ((quadProblemInstance 2 x0).obj w).toReal) = fun w ↦ ‖w‖ ^ 2 / 2 :=
    funext fun w ↦ EReal.toReal_coe _
  rw [objGrad_def, htoReal, (hasGradientAt_half_norm_sq_fin2 y).gradient]; rfl

/-- **Joint Intended-Domain Non-Vacuity Witness (`d = 2, K = 1, M = 1, N = 2, β = 1 / 10`).**
Constructs a single non-degenerate quadratic gradient-descent setup — `1`-smooth convex quadratics
`f(x) = ‖x‖² / 2` on `ℝ²` with non-Dirac distribution over `x⁰ ∈ {0, !₂[1, 0]}`, compact
step-size box `Θ = {θ : ℝ¹ | θ₀ ∈ [1 / 4, 3 / 4]}`, and parameterized `PepProgram 1 1` encoding
suboptimality `f(x¹) - f⋆`, initial condition `‖x⁰ - x⋆‖² ≤ 1`, and quadratic descent constraint
`F₁ ≤ (1 - θ₀)² G₀₀` — and jointly verifies:
1. Smoothness (`IsSmoothInstance 1`) and Assumption 1 (`gradIter_sub_mem_span_subdifferential`);
2. Assumption 2 (`IsCompact Θ`, `Θ.Nonempty`), `ContinuousOnPepProgram P Θ`, and primal `(PEP)`
   Slater strict feasibility `HasPepPrimalSlater (P θ)` for every `θ ∈ Θ`;
3. Proposition 1 (`prop_strong_duality`) with primal attainment for every `θ ∈ Θ` and sample;
4. Lemma 4 (`algo_map_lipschitz_gradDescent`) with strict `θ`-variation across `Θ`;
5. Proposition 2 (`prop_interpolate`) interpolation between `(L2O)` and `(OPT-PEP)` for every
   empirical sample in `Z`;
6. Remark 3 (`exists_isDrL2OOptimal_of_hasPepPrimalSlater`), Theorem 1
   (`thm_finite_sample_gradDescent`), and Theorem 2 (`thm_compare_risk_gradDescent`) certifying
   both out-of-sample risk bounds with probability at least `9 / 10`. -/
theorem exists_joint_quadratic_gd_dr_l2o_witness :
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ.ofLp 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}
    let Z : Set (ProblemInstance 2) := {quadProblemInstance 2 0, quadProblemInstance 2 !₂[1, 0]}
    let e₀₀ : Matrix.SymmFrobenius (Fin 3) := Matrix.SymmFrobenius.symmSingle 0 0
    let e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
    let P : EuclideanSpace ℝ (Fin 1) → PepProgram 1 1 := fun θ ↦
      { Aobj := 0, bobj := e₁, A0 := e₀₀, b0 := 0, c0 := -1
        A := fun _ ↦ -((1 - θ.ofLp 0) ^ 2) • e₀₀, b := fun _ ↦ e₁ }
    let θ₁ : EuclideanSpace ℝ (Fin 1) := !₂[1 / 4]
    let θ₂ : EuclideanSpace ℝ (Fin 1) := !₂[3 / 4]
    ∃ (instM : MeasurableSpace (ProblemInstance 2)) (P_inst : Measure (ProblemInstance 2))
      (L_bar : ℝ) (L_obj : ℝ≥0)
      (θ_star : (Fin 2 → ProblemInstance 2) → EuclideanSpace ℝ (Fin 1)),
      @IsProbabilityMeasure _ instM P_inst ∧
      P_inst ≠ @Measure.dirac _ instM (quadProblemInstance 2 0) ∧
      IsCompact Θ ∧ Θ.Nonempty ∧
      (∀ z ∈ Z, IsSmoothInstance 1 z) ∧
      (∀ θ ∈ Θ, HasPepPrimalSlater (P θ)) ∧
      0 < L_bar ∧
      (gradLifted (gradDescentCoeff 1) 1 θ₁ (quadProblemInstance 2 !₂[1, 0]) ≠
        gradLifted (gradDescentCoeff 1) 1 θ₂ (quadProblemInstance 2 !₂[1, 0])) ∧
      let c₁ := MeasureTheory.fournierGuillinConstOne
      let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace 1) 8 1
      let ε_bar := uniformDroRadius 1 1 (Metric.diam Θ) 1 c₁ c₂ L_bar 2 (1 / 10) (1 / 2)
      0 < ε_bar ∧
      (∀ (zHat : Fin 2 → ProblemInstance 2), (∀ i, zHat i ∈ Z) →
        ∀ θ ∈ Θ,
          let ξHat : Fin 2 → LiftedSpace 1 :=
            fun i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)
          droPepPrimalVal (P θ) ξHat ε_bar =
            droRisk (P θ).xiSet (liftedEmpMeasure ξHat) ε_bar (P θ).obj ∧
          droRisk (P θ).xiSet (liftedEmpMeasure ξHat) ε_bar (P θ).obj =
            droPepDualVal (P θ) ξHat ε_bar) ∧
      (∀ zHat : Fin 2 → ProblemInstance 2, (∀ i, zHat i ∈ Z) →
        IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet)
          (fun θ i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)) ε_bar
          (fun θ ↦ (P θ).obj) (θ_star zHat)) ∧
      (∀ zHat : Fin 2 → ProblemInstance 2, (∀ i, zHat i ∈ Z) →
        ∃ θ_eps : ℝ → EuclideanSpace ℝ (Fin 1),
          (∀ ε > 0, IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet)
            (fun θ i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)) ε
            (fun θ ↦ (P θ).obj) (θ_eps ε)) ∧
          Tendsto (fun ε ↦ droRisk (P (θ_eps ε)).xiSet
              (liftedEmpMeasure fun i ↦ gradLifted (gradDescentCoeff 1) 1 (θ_eps ε) (zHat i))
              ε (P (θ_eps ε)).obj)
            (𝓝[>] 0) (𝓝 (l2oVal Θ fun θ ↦ empRisk (P θ).obj
              (fun i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)))) ∧
          Tendsto (fun ε ↦ droRisk (P (θ_eps ε)).xiSet
              (liftedEmpMeasure fun i ↦ gradLifted (gradDescentCoeff 1) 1 (θ_eps ε) (zHat i))
              ε (P (θ_eps ε)).obj)
            atTop (𝓝 (optPepVal Θ fun θ ↦ optPepObj (P θ).xiSet (P θ).obj))) ∧
      ENNReal.ofReal (9 / 10) ≤
        (@Measure.pi (Fin 2) (fun _ ↦ ProblemInstance 2) _ (fun _ ↦ instM) (fun _ ↦ P_inst))
          {zHat : Fin 2 → ProblemInstance 2 |
            (∀ i, zHat i ∈ Z) ∧
              @trueRisk (ProblemInstance 2) instM
                (fun z ↦ (P (θ_star zHat)).obj
                  (gradLifted (gradDescentCoeff 1) 1 (θ_star zHat) z)) P_inst ≤
                l2oVal Θ (fun θ ↦ empRisk (P θ).obj
                  (fun i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i))) +
                  ε_bar * (L_obj : ℝ) ∧
              @trueRisk (ProblemInstance 2) instM
                (fun z ↦ (P (θ_star zHat)).obj
                  (gradLifted (gradDescentCoeff 1) 1 (θ_star zHat) z)) P_inst ≤
                optPepVal Θ (fun θ ↦ optPepObj (P θ).xiSet (P θ).obj)} := by
  classical
  intro Θ Z e₀₀ e₁ P θ₁ θ₂
  let z₀ : ProblemInstance 2 := quadProblemInstance 2 0
  let z₁ : ProblemInstance 2 := quadProblemInstance 2 !₂[1, 0]
  have hz_ne : z₀ ≠ z₁ := fun h ↦ by
    have h0 := congrArg (fun z : ProblemInstance 2 ↦ z.x0.ofLp 0) h
    change (0 : EuclideanSpace ℝ (Fin 2)).ofLp 0 = (!₂[(1 : ℝ), 0]).ofLp 0 at h0
    norm_num at h0
  let instM : MeasurableSpace (ProblemInstance 2) := ⊤
  let _ : MeasurableSpace (ProblemInstance 2) := instM
  have _ : MeasurableSingletonClass (ProblemInstance 2) := ⟨fun _ ↦ trivial⟩
  let P_inst : Measure (ProblemInstance 2) := MeasureTheory.uniformProbMeasure ![z₀, z₁]
  have hP_prob : IsProbabilityMeasure P_inst :=
    MeasureTheory.isProbabilityMeasure_uniformProbMeasure ![z₀, z₁]
  have hP_ne_dirac : P_inst ≠ Measure.dirac z₀ := fun heq ↦ by
    have hval := congrArg (fun ν : Measure (ProblemInstance 2) ↦ ν {z₀}) heq
    dsimp [P_inst] at hval
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass,
      Measure.dirac_apply, Fin.sum_univ_two] at hval
    have hind0 : ({z₀} : Set (ProblemInstance 2)).indicator
        (1 : ProblemInstance 2 → ℝ≥0∞) z₀ = 1 := Set.indicator_of_mem rfl _
    have hind1 : ({z₀} : Set (ProblemInstance 2)).indicator
        (1 : ProblemInstance 2 → ℝ≥0∞) z₁ = 0 :=
      Set.indicator_of_notMem (Set.mem_singleton_iff.not.2 hz_ne.symm) _
    simp only [Fintype.card_fin, Matrix.cons_val_zero, Matrix.cons_val_one, hind0, hind1,
      mul_one, mul_zero, add_zero] at hval
    have hlt : ENNReal.ofReal (2 : ℝ)⁻¹ < 1 := by
      rw [← ENNReal.ofReal_one]; exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).2 (by norm_num)
    exact hlt.ne hval
  have hZ_null : P_inst Zᶜ = 0 := by
    dsimp [P_inst]
    rw [MeasureTheory.uniformProbMeasure_def,
      MeasureTheory.finiteProbMeasure_apply_of_measurableSingletonClass]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    fin_cases i
    · have hm : z₀ ∉ Zᶜ := fun hc ↦ hc (Set.mem_insert z₀ {z₁})
      simp [Set.indicator_of_notMem hm]
    · have hm : z₁ ∉ Zᶜ := fun hc ↦ hc (Set.mem_insert_of_mem z₀ (Set.mem_singleton z₁))
      simp [Set.indicator_of_notMem hm]
  have hΘ_compact : IsCompact Θ := by
    let box : Set (Fin 1 → ℝ) := Set.pi Set.univ fun _ ↦ Set.Icc (1 / 4 : ℝ) (3 / 4)
    have heq : Θ = WithLp.toLp 2 '' box := by
      ext θ
      simp only [Θ, box, Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ,
        forall_const, Fin.forall_fin_one]
      exact ⟨fun h ↦ ⟨θ.ofLp, h, rfl⟩, by rintro ⟨v, hv, rfl⟩; exact hv⟩
    exact heq ▸ (isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _)
  have hΘ_ne : Θ.Nonempty := ⟨!₂[1 / 2], by simp [Θ]; norm_num⟩
  have hsmooth : ∀ x0 : EuclideanSpace ℝ (Fin 2),
      IsSmoothInstance 1 (quadProblemInstance 2 x0) := fun x0 ↦ by
    refine isSmoothInstance_iff.mpr ⟨fun _ ↦ rfl, fun y ↦ ?_, ?_⟩
    · have htoReal : (fun w ↦ ((quadProblemInstance 2 x0).obj w).toReal) = fun w ↦ ‖w‖ ^ 2 / 2 :=
        funext fun w ↦ EReal.toReal_coe _
      rw [htoReal, objGrad_quad_fin2 x0]; exact hasGradientAt_half_norm_sq_fin2 y
    · rw [objGrad_quad_fin2 x0]; exact LipschitzWith.id
  have hZ_bd : ∀ z ∈ Z,
      IsSmoothInstance 1 z ∧ ‖z.x0 - z.xStar‖ ≤ 1 ∧ ‖objGrad z z.xStar‖ ≤ 0 := by
    rintro z (rfl | rfl)
    · refine ⟨hsmooth 0, ?_, ?_⟩
      · change ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ≤ 1; simp
      · change ‖objGrad (quadProblemInstance 2 0) 0‖ ≤ 0; rw [objGrad_quad_fin2]; simp
    · refine ⟨hsmooth !₂[1, 0], ?_, ?_⟩
      · change ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ ≤ 1
        simp [EuclideanSpace.norm_eq]
      · change ‖objGrad (quadProblemInstance 2 !₂[1, 0]) 0‖ ≤ 0; rw [objGrad_quad_fin2]; simp
  have h_in_e₀₀ (X : Matrix.SymmFrobenius (Fin 3)) : inner ℝ e₀₀ X = X.toMatrix 0 0 :=
    Matrix.SymmFrobenius.inner_symmSingle_self_left 0 X
  have h_in_e₁ (F : EuclideanSpace ℝ (Fin 2)) : inner ℝ e₁ F = F.ofLp 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [e₁, RCLike.inner_apply]
  have hP_cont : ContinuousOnPepProgram P Θ := by
    rw [continuousOnPepProgram_iff]
    refine ⟨continuousOn_const, continuousOn_const, continuousOn_const, continuousOn_const,
      continuousOn_const, fun _ ↦ ?_, fun _ ↦ continuousOn_const⟩
    have hcoord : Continuous fun θ : EuclideanSpace ℝ (Fin 1) ↦ θ.ofLp 0 :=
      (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0)
    exact ((((continuous_const.sub hcoord).pow 2).neg).smul continuous_const).continuousOn
  have hP_slater : ∀ θ ∈ Θ, HasPepPrimalSlater (P θ) := fun θ hθ ↦ by
    let I₃ : Matrix.SymmFrobenius (Fin 3) :=
      Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 3) (Fin 3) ℝ) Matrix.isSymm_one
    let ξ_sl : LiftedSpace 1 := WithLp.toLp 2 ((1 / 2 : ℝ) • I₃, 0)
    rw [hasPepPrimalSlater_iff]
    refine ⟨ξ_sl, ?_, ?_, ?_⟩
    · change (((1 / 2 : ℝ) • I₃).toMatrix).PosDef
      rw [map_smul, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      exact Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 1 / 2)
    · intro m; fin_cases m
      rw [PepProgram.lmi_apply, liftedSpace_inner_eq]
      simp only [P, ξ_sl, PepProgram.cLmi_fst, PepProgram.cLmi_snd, WithLp.toLp_fst,
        WithLp.toLp_snd, inner_smul_left, inner_smul_right, inner_zero_right, add_zero,
        RCLike.conj_to_real, h_in_e₀₀]
      have hI00 : I₃.toMatrix 0 0 = 1 := by simp [I₃, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      rw [hI00]
      have h1m : 0 < 1 - θ.ofLp 0 := by linarith [hθ.2]
      have hsq : 0 < (1 - θ.ofLp 0) ^ 2 := sq_pos_of_pos h1m
      linarith
    · rw [liftedSpace_inner_eq, PepProgram.cInit_fst, PepProgram.cInit_snd]
      dsimp only [P, ξ_sl, WithLp.toLp_fst, WithLp.toLp_snd]
      rw [inner_smul_right, h_in_e₀₀, inner_zero_left, add_zero]
      have hI00 : I₃.toMatrix 0 0 = 1 := by simp [I₃, Matrix.SymmFrobenius.toMatrix_ofIsSymm]
      rw [hI00]; norm_num
  have hP_bdd : ∀ θ ∈ Θ, BddAbove ((P θ).obj '' (P θ).xiSet) := fun θ hθ ↦ by
    refine ⟨1, ?_⟩
    rintro _ ⟨ξ, hξ, rfl⟩
    rcases (P θ).mem_xiSet_iff.mp hξ with ⟨-, hlmi, hcinit⟩
    have hlmi0 := ProperCone.mem_nonnegOrthant_iff.mp hlmi 0
    rw [PepProgram.lmi_apply, liftedSpace_inner_eq] at hlmi0
    simp only [P, PepProgram.cLmi_fst, PepProgram.cLmi_snd, inner_smul_left,
      RCLike.conj_to_real, h_in_e₀₀, h_in_e₁] at hlmi0
    rw [liftedSpace_inner_eq] at hcinit
    simp only [P, PepProgram.cInit_fst, PepProgram.cInit_snd, h_in_e₀₀, inner_zero_left,
      add_zero] at hcinit
    rw [PepProgram.obj_apply, liftedSpace_inner_eq]
    simp only [P, PepProgram.cObj_fst, PepProgram.cObj_snd, inner_zero_left, zero_add, h_in_e₁]
    have hsq_le : (1 - θ.ofLp 0) ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]
    have hsq_nn : 0 ≤ (1 - θ.ofLp 0) ^ 2 := sq_nonneg _
    nlinarith
  have hx1_quad : ∀ (θ : EuclideanSpace ℝ (Fin 1)) (x0 : EuclideanSpace ℝ (Fin 2)),
      gradIter (gradDescentCoeff 1) θ x0 (objGrad (quadProblemInstance 2 x0)) 1 =
        (1 - θ.ofLp 0) • x0 := fun θ x0 ↦ by
    rw [gradIter_gradDescentCoeff_succ θ x0 _ Nat.zero_lt_one, gradIter_zero, objGrad_quad_fin2]
    change x0 - θ.ofLp 0 • x0 = (1 - θ.ofLp 0) • x0; module
  have h_feas : ∀ θ ∈ Θ, ∀ z ∈ Z,
      gradLifted (gradDescentCoeff 1) 1 θ z ∈ (P θ).xiSet := by
    intro θ _ z hz
    have hquad : ∀ x0 : EuclideanSpace ℝ (Fin 2), ‖x0‖ ≤ 1 →
        gradLifted (gradDescentCoeff 1) 1 θ (quadProblemInstance 2 x0) ∈ (P θ).xiSet := by
      intro x0 hx0
      let g_x0 : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
        objGrad (quadProblemInstance 2 x0)
          (gradIter (gradDescentCoeff 1) θ x0 (objGrad (quadProblemInstance 2 x0)) k.1)
      have hG00 : (gramMatrix (stackCols (x0 - 0) g_x0)).toMatrix 0 0 = ‖x0‖ ^ 2 := by
        have h0 := toMatrix_gramMatrix_stackCols_zero_zero (x0 - 0) g_x0
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [sub_zero, sq] at h0 ⊢
      rw [(P θ).mem_xiSet_iff]
      refine ⟨?_, ?_, ?_⟩
      · rw [gradLifted_def, liftedRep_fst]; exact gramMatrix_mem_psdCone _
      · rw [ProperCone.mem_nonnegOrthant_iff]; intro m; fin_cases m
        rw [PepProgram.lmi_apply, liftedSpace_inner_eq, gradLifted_def, liftedRep_fst,
          liftedRep_snd]
        simp only [P, PepProgram.cLmi_fst, PepProgram.cLmi_snd, inner_smul_left,
          RCLike.conj_to_real, h_in_e₀₀, h_in_e₁]
        have hF1 : (funcValVec (quadProblemInstance 2 x0) (fun k : Fin 2 ↦
            gradIter (gradDescentCoeff 1) θ x0
              (objGrad (quadProblemInstance 2 x0)) k.1)).ofLp 1 =
            (1 - θ.ofLp 0) ^ 2 * ‖x0‖ ^ 2 / 2 := by
          rw [funcValVec_apply, Fin.val_one, hx1_quad]
          change ‖(1 - θ.ofLp 0) • x0‖ ^ 2 / 2 - ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / 2 = _
          rw [norm_zero, zero_pow two_ne_zero, zero_div, sub_zero, norm_smul, Real.norm_eq_abs,
            mul_pow, sq_abs]
        change 0 ≤ -(-((1 - θ.ofLp 0) ^ 2) * (gramMatrix (stackCols (x0 - 0) g_x0)).toMatrix 0 0 +
          (funcValVec (quadProblemInstance 2 x0) (fun k : Fin 2 ↦
            gradIter (gradDescentCoeff 1) θ x0
              (objGrad (quadProblemInstance 2 x0)) k.1)).ofLp 1)
        rw [hG00, hF1]; nlinarith [sq_nonneg (1 - θ.ofLp 0), sq_nonneg ‖x0‖]
      · rw [liftedSpace_inner_eq, gradLifted_def, liftedRep_fst]
        simp only [P, PepProgram.cInit_fst, PepProgram.cInit_snd, h_in_e₀₀, inner_zero_left,
          add_zero]
        change (gramMatrix (stackCols (x0 - 0) g_x0)).toMatrix 0 0 + (-1 : ℝ) ≤ 0
        rw [hG00]; nlinarith [norm_nonneg x0]
    rcases hz with rfl | rfl
    · exact hquad 0 (by simp)
    · exact hquad !₂[1, 0] (by simp [EuclideanSpace.norm_eq])
  have hR_bd : ∀ θ ∈ Θ, ∀ z ∈ Z, ‖gradLifted (gradDescentCoeff 1) 1 θ z‖ ≤ 8 := by
    intro θ hθ z hz
    have h1m : |1 - θ.ofLp 0| ≤ 1 := abs_le.mpr ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
    have hx_bd : ∀ x0 : EuclideanSpace ℝ (Fin 2), ‖x0‖ ≤ 1 →
        ‖gradLifted (gradDescentCoeff 1) 1 θ (quadProblemInstance 2 x0)‖ ≤ 8 := by
      intro x0 hx0
      let xSeq : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
        gradIter (gradDescentCoeff 1) θ x0 (objGrad (quadProblemInstance 2 x0)) k.1
      let gSeq : Fin 2 → EuclideanSpace ℝ (Fin 2) := fun k ↦
        objGrad (quadProblemInstance 2 x0) (xSeq k)
      have hx1 : xSeq 1 = (1 - θ.ofLp 0) • x0 := hx1_quad θ x0
      have hg_bd : ∀ k : Fin 2, ‖gSeq k‖ ≤ 1 := fun k ↦ by
        fin_cases k
        · change ‖objGrad (quadProblemInstance 2 x0) (xSeq 0)‖ ≤ 1
          rw [objGrad_quad_fin2]; simpa [xSeq] using hx0
        · change ‖objGrad (quadProblemInstance 2 x0) (xSeq 1)‖ ≤ 1
          rw [objGrad_quad_fin2, id_eq, hx1, norm_smul, Real.norm_eq_abs]
          nlinarith [norm_nonneg x0]
      have hG_sq : ‖gramMatrix (stackCols (x0 - 0) gSeq)‖ ^ 2 ≤ 9 := by
        rw [Matrix.SymmFrobenius.norm_sq_eq_sum_sq]
        let u : Fin 3 → EuclideanSpace ℝ (Fin 2) := Fin.cases (x0 - 0) gSeq
        have hu_bd : ∀ i : Fin 3, ‖u i‖ ≤ 1 := Fin.cases (by simpa [u] using hx0) hg_bd
        have hentry : ∀ i j : Fin 3,
            ((gramMatrix (stackCols (x0 - 0) gSeq)).toMatrix i j) ^ 2 ≤ 1 := fun i j ↦ by
          rw [stackCols_col_inner]
          have hcs : |⟪u i, u j⟫_ℝ| ≤ 1 := (abs_real_inner_le_norm _ _).trans
            ((mul_le_mul (hu_bd i) (hu_bd j) (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))
          nlinarith [sq_abs ⟪u i, u j⟫_ℝ, abs_nonneg ⟪u i, u j⟫_ℝ]
        exact (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hentry i j).trans_eq
          (by norm_num)
      have hF_sq : ‖funcValVec (quadProblemInstance 2 x0) xSeq‖ ^ 2 ≤ 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hf_bd : ∀ k : Fin 2, ‖xSeq k‖ ≤ 1 →
            ‖(funcValVec (quadProblemInstance 2 x0) xSeq).ofLp k‖ ^ 2 ≤ 1 / 4 := fun k hk ↦ by
          change |(‖xSeq k‖ ^ 2 / 2 - ‖(0 : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / 2)| ^ 2 ≤ 1 / 4
          rw [norm_zero, zero_pow two_ne_zero, zero_div, sub_zero, abs_of_nonneg (by positivity)]
          have hsq : ‖xSeq k‖ ^ 2 / 2 ≤ 1 / 2 := by nlinarith [norm_nonneg (xSeq k)]
          nlinarith [show 0 ≤ ‖xSeq k‖ ^ 2 / 2 by positivity]
        have hx1' : ‖xSeq 1‖ ≤ 1 := by
          rw [hx1, norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg x0]
        linarith [hf_bd 0 (by simpa [xSeq] using hx0), hf_bd 1 hx1']
      have hnorm_sq :
          ‖gradLifted (gradDescentCoeff 1) 1 θ (quadProblemInstance 2 x0)‖ ^ 2 ≤ 64 := by
        rw [gradLifted_def, liftedRep_def, liftedSpace_norm_sq_eq]
        change ‖gramMatrix (stackCols (x0 - 0) gSeq)‖ ^ 2 +
            ‖funcValVec (quadProblemInstance 2 x0) xSeq‖ ^ 2 ≤ 64
        linarith
      nlinarith [norm_nonneg (gradLifted (gradDescentCoeff 1) 1 θ (quadProblemInstance 2 x0))]
    rcases hz with rfl | rfl
    · exact hx_bd 0 (by simp)
    · exact hx_bd !₂[1, 0] (by simp [EuclideanSpace.norm_eq])
  have h_meas : ∀ θ ∈ Θ,
      Measurable (fun z : ProblemInstance 2 ↦ gradLifted (gradDescentCoeff 1) 1 θ z) :=
    fun _ _ ↦ measurable_from_top
  have hβ : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨L_bar, L_obj, θ_star, hLbar_pos, hLip_obj, hopt, hε_pos, henn⟩ :=
    thm_compare_risk_gradDescent (d := 2) (K := 1) (M := 1) (N := 2) (by decide)
      hΘ_compact hΘ_ne (L := 1) (R₀ := 1) (M_f := 0) (a := 1) (β := 1 / 10) (δ := 1 / 2)
      zero_lt_one hβ (by norm_num) hZ_null hZ_bd (R := 8) (by norm_num) hR_bd
      hP_cont hP_slater hP_bdd h_meas h_feas
  rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by ring] at henn
  have hne_theta :
      gradLifted (gradDescentCoeff 1) 1 θ₁ z₁ ≠
        gradLifted (gradDescentCoeff 1) 1 θ₂ z₁ := by
    intro heq
    have h1 := congrArg (fun ξ : LiftedSpace 1 ↦ ξ.snd.ofLp 1) heq
    rw [gradLifted_def, liftedRep_snd, gradLifted_def, liftedRep_snd, funcValVec_apply,
      funcValVec_apply, Fin.val_one] at h1
    change (((quadProblemInstance 2 !₂[1, 0]).obj
      (gradIter (gradDescentCoeff 1) θ₁ !₂[1, 0]
        (objGrad (quadProblemInstance 2 !₂[1, 0])) 1)).toReal -
      (quadProblemInstance 2 !₂[1, 0]).fStar) =
      (((quadProblemInstance 2 !₂[1, 0]).obj
      (gradIter (gradDescentCoeff 1) θ₂ !₂[1, 0]
        (objGrad (quadProblemInstance 2 !₂[1, 0])) 1)).toReal -
      (quadProblemInstance 2 !₂[1, 0]).fStar) at h1
    rw [hx1_quad θ₁ !₂[1, 0], hx1_quad θ₂ !₂[1, 0]] at h1
    have hnorm1 : ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
      simp [EuclideanSpace.norm_eq]
    change ‖(1 - (1 / 4 : ℝ)) • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / 2 -
        (quadProblemInstance 2 !₂[1, 0]).fStar =
      ‖(1 - (3 / 4 : ℝ)) • (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 / 2 -
        (quadProblemInstance 2 !₂[1, 0]).fStar at h1
    rw [norm_smul, norm_smul, hnorm1] at h1
    norm_num at h1
  have hstrong : ∀ (zHat : Fin 2 → ProblemInstance 2), (∀ i, zHat i ∈ Z) → ∀ θ ∈ Θ,
      let ξHat : Fin 2 → LiftedSpace 1 := fun i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)
      droPepPrimalVal (P θ) ξHat
        (uniformDroRadius 1 1 (Metric.diam Θ) 1 MeasureTheory.fournierGuillinConstOne
          (MeasureTheory.fournierGuillinConstTwo (LiftedSpace 1) 8 1) L_bar 2 (1 / 10) (1 / 2)) =
        droRisk (P θ).xiSet (liftedEmpMeasure ξHat)
          (uniformDroRadius 1 1 (Metric.diam Θ) 1 MeasureTheory.fournierGuillinConstOne
            (MeasureTheory.fournierGuillinConstTwo (LiftedSpace 1) 8 1) L_bar 2 (1 / 10) (1 / 2))
          (P θ).obj ∧
      droRisk (P θ).xiSet (liftedEmpMeasure ξHat)
        (uniformDroRadius 1 1 (Metric.diam Θ) 1 MeasureTheory.fournierGuillinConstOne
          (MeasureTheory.fournierGuillinConstTwo (LiftedSpace 1) 8 1) L_bar 2 (1 / 10) (1 / 2))
        (P θ).obj =
        droPepDualVal (P θ) ξHat
          (uniformDroRadius 1 1 (Metric.diam Θ) 1 MeasureTheory.fournierGuillinConstOne
            (MeasureTheory.fournierGuillinConstTwo (LiftedSpace 1) 8 1) L_bar 2 (1 / 10) (1 / 2)) :=
    fun zHat hz_Z θ hθ ↦ by
      obtain ⟨h1, h2, -, -⟩ := prop_strong_duality (P θ) (by decide : 0 < 2) hε_pos
        (fun i ↦ h_feas θ hθ (zHat i) (hz_Z i))
      exact ⟨h1, h2⟩
  have hinterp : ∀ zHat : Fin 2 → ProblemInstance 2, (∀ i, zHat i ∈ Z) →
      ∃ θ_eps : ℝ → EuclideanSpace ℝ (Fin 1),
        (∀ ε > 0, IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet)
          (fun θ i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)) ε
          (fun θ ↦ (P θ).obj) (θ_eps ε)) ∧
        Tendsto (fun ε ↦ droRisk (P (θ_eps ε)).xiSet
            (liftedEmpMeasure fun i ↦ gradLifted (gradDescentCoeff 1) 1 (θ_eps ε) (zHat i))
            ε (P (θ_eps ε)).obj)
          (𝓝[>] 0) (𝓝 (l2oVal Θ fun θ ↦ empRisk (P θ).obj
            (fun i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)))) ∧
        Tendsto (fun ε ↦ droRisk (P (θ_eps ε)).xiSet
            (liftedEmpMeasure fun i ↦ gradLifted (gradDescentCoeff 1) 1 (θ_eps ε) (zHat i))
            ε (P (θ_eps ε)).obj)
          atTop (𝓝 (optPepVal Θ fun θ ↦ optPepObj (P θ).xiSet (P θ).obj)) := by
    intro zHat hz_Z
    obtain ⟨L_lip, hLlip_pos, hLip_z⟩ := algo_map_lipschitz_gradDescent hΘ_compact hZ_bd
    have hξ_cont : ∀ i : Fin 2, ContinuousOn
        (fun θ ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)) Θ := fun i ↦
      (lipschitzOnWith_iff_dist_le_mul (K := Real.toNNReal L_lip).mpr fun θ₁ hθ₁ θ₂ hθ₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ hLlip_pos.le]
        exact hLip_z θ₁ hθ₁ θ₂ hθ₂ (zHat i) (hz_Z i)).continuousOn
    have hex : ∀ ε : ℝ, 0 < ε → ∃ θ_s, IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet)
        (fun θ i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)) ε
        (fun θ ↦ (P θ).obj) θ_s := fun ε hε ↦
      exists_isDrL2OOptimal_of_hasPepPrimalSlater hΘ_compact hΘ_ne (by decide : 0 < 2) hε hP_cont
        hξ_cont (fun θ hθ i ↦ h_feas θ hθ (zHat i) (hz_Z i)) hP_slater
    let θ_eps : ℝ → EuclideanSpace ℝ (Fin 1) := fun ε ↦
      if h : 0 < ε then (hex ε h).choose else !₂[1 / 2]
    have hθ_eps_opt : ∀ ε > 0, IsDrL2OOptimal Θ (fun θ ↦ (P θ).xiSet)
        (fun θ i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)) ε
        (fun θ ↦ (P θ).obj) (θ_eps ε) := fun ε hε ↦ by
      simp only [θ_eps, hε, ↓reduceDIte]; exact (hex ε hε).choose_spec
    have hlsc : ∀ ε > 0, LowerSemicontinuousOn
        (fun θ ↦ droRisk (P θ).xiSet
          (liftedEmpMeasure fun i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i)) ε (P θ).obj) Θ :=
      fun ε hε ↦ lowerSemicontinuousOn_droRisk_of_hasPepPrimalSlater (by decide : 0 < 2) hε
        hP_cont hξ_cont (fun θ hθ i ↦ h_feas θ hθ (zHat i) (hz_Z i)) hP_slater
    obtain ⟨-, htend0, htendTop⟩ := prop_interpolate hΘ_compact hΘ_ne
      (fun θ hθ i ↦ h_feas θ hθ (zHat i) (hz_Z i)) hLip_obj hP_bdd hlsc hθ_eps_opt
    exact ⟨θ_eps, hθ_eps_opt, htend0, htendTop⟩
  exact ⟨instM, P_inst, L_bar, L_obj, θ_star, hP_prob, hP_ne_dirac, hΘ_compact, hΘ_ne,
    fun z hz ↦ (hZ_bd z hz).1, hP_slater, hLbar_pos, hne_theta, hε_pos, hstrong, hopt,
    hinterp, henn⟩

end JointWitness

end Papers.arxiv_2605_06585

end
