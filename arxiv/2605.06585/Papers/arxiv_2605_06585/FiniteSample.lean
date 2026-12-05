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

public import PaperLib.MeasureTheory.OptimalTransport.BoundedWassersteinTail
public import Papers.arxiv_2605_06585.AlgorithmLipschitz
public import Papers.arxiv_2605_06585.Core
public import Papers.arxiv_2605_06585.FiniteSampleBase

/-!
# Uniform Finite-Sample Wasserstein DRO Certificate and Out-of-Distribution Robustness

Formalizes the uniform finite-sample risk certificate over compact `Θ` (Section 5.1, Theorem 1
and Appendix B.1), explicit `δ = 1 / N` sample-complexity rate, end-to-end instantiations via
Lemma 4 algorithm Lipschitz bounds, out-of-distribution guarantee (Section 5.1, Remark 1), and
intended-domain quadratic gradient-descent witness of Ranjan, Park, and Stellato (*Learning
Distributionally Robust First-Order Methods for Convex Optimization*, `arXiv:2605.06585v2`),
building on `FiniteSampleBase.lean`:

1. **Out-of-distribution (OOD) robustness**: `trueRisk_le_droRisk_of_mem_droBall`,
   `rem_ood_guarantee`, and `rem_ood_guarantee_map` (Section 5.1, Remark 1).
2. **Uniform finite-sample certificate and `δ = 1 / N` rate**: `uniformDroRadius`,
   `uniformDroRadius_def`, `uniformDroRadius_pos`, `thm_finite_sample_droBall`,
   `thm_finite_sample`, `thm_finite_sample_rate_inv_N`, and
   `exists_N0_uniformDroRadius_rate_inv_N` (Section 5.1, Theorem 1 and Appendix B.1).
3. **End-to-end instantiations and non-vacuity witness**: `thm_finite_sample_of_algoLipschitz`,
   `thm_finite_sample_grad`, `thm_finite_sample_gradDescent`, and
   `exists_quadratic_gradDescent_finite_sample_witness`.

## Main declarations

- `uniformDroRadius`, `uniformDroRadius_def`, `uniformDroRadius_pos`.
- `trueRisk_le_droRisk_of_mem_droBall`, `rem_ood_guarantee`, `rem_ood_guarantee_map`.
- `thm_finite_sample_droBall`, `thm_finite_sample`, `thm_finite_sample_rate_inv_N`,
  `exists_N0_uniformDroRadius_rate_inv_N`.
- `thm_finite_sample_of_algoLipschitz`, `thm_finite_sample_grad`,
  `thm_finite_sample_gradDescent`, `exists_quadratic_gradDescent_finite_sample_witness`.

## Source correspondence

- `arXiv:2605.06585v2`, Section 4.1 (`thm:finite_sample`) and
  Appendix B.1: `uniformDroRadius`, `thm_finite_sample_droBall`,
  `thm_finite_sample`, `thm_finite_sample_rate_inv_N`, `exists_N0_uniformDroRadius_rate_inv_N`,
  `thm_finite_sample_of_algoLipschitz`, `thm_finite_sample_grad`,
  `thm_finite_sample_gradDescent`.
- `arXiv:2605.06585v2`, Section 4.1 Remark 1 (`rem:ood_guarantee`):
  `trueRisk_le_droRisk_of_mem_droBall`, `rem_ood_guarantee`, `rem_ood_guarantee_map`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2605_06585

open Bornology Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace Matrix Pointwise

/-! ### 1. Uniform finite-sample risk certificate, OOD guarantee, and `δ = 1 / N` rate -/

section UniformFiniteSample

/-- Parameter-uniform finite-sample Wasserstein DRO radius
`ε̄(β, δ) = thetaRadius K a c₁ c₂ N (β * (2 * diamΘ / δ + 1) ^ (-d_Θ)) + 2 * L_bar * δ`. -/
noncomputable def uniformDroRadius (K d_Θ : ℕ) (diamΘ a c₁ c₂ L_bar : ℝ) (N : ℕ) (β δ : ℝ) : ℝ :=
  thetaRadius K a c₁ c₂ N (β * (2 * diamΘ / δ + 1) ^ (-(d_Θ : ℝ))) + 2 * L_bar * δ

theorem uniformDroRadius_def (K d_Θ : ℕ) (diamΘ a c₁ c₂ L_bar : ℝ) (N : ℕ) (β δ : ℝ) :
    uniformDroRadius K d_Θ diamΘ a c₁ c₂ L_bar N β δ =
      thetaRadius K a c₁ c₂ N (β * (2 * diamΘ / δ + 1) ^ (-(d_Θ : ℝ))) + 2 * L_bar * δ := by
  rw [uniformDroRadius]

/-- Strict positivity of `uniformDroRadius` for `1 < c₁`, `0 < c₂`, `0 ≤ diamΘ`, `0 ≤ L_bar`,
`1 ≤ N`, `β ∈ (0, 1)`, and `0 < δ`. -/
theorem uniformDroRadius_pos {K d_Θ : ℕ} {diamΘ a c₁ c₂ L_bar : ℝ} {N : ℕ} {β δ : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) (hdiam : 0 ≤ diamΘ) (hL_bar : 0 ≤ L_bar)
    (hN : 1 ≤ N) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) :
    0 < uniformDroRadius K d_Θ diamΘ a c₁ c₂ L_bar N β δ := by
  rw [uniformDroRadius_def]
  have hbase_ge : 1 ≤ 2 * diamΘ / δ + 1 :=
    le_add_of_nonneg_left (div_nonneg (mul_nonneg zero_le_two hdiam) hδ.le)
  have hrpow_pos : 0 < (2 * diamΘ / δ + 1) ^ (-(d_Θ : ℝ)) :=
    Real.rpow_pos_of_pos (zero_lt_one.trans_le hbase_ge) _
  have hrpow_le : (2 * diamΘ / δ + 1) ^ (-(d_Θ : ℝ)) ≤ 1 := by
    rw [Real.rpow_neg (by linarith), inv_le_one₀ (Real.rpow_pos_of_pos (by linarith) _)]
    exact Real.one_le_rpow hbase_ge (Nat.cast_nonneg d_Θ)
  have hβ_vol : β * (2 * diamΘ / δ + 1) ^ (-(d_Θ : ℝ)) ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hβ.1 hrpow_pos, (mul_le_of_le_one_right hβ.1.le hrpow_le).trans_lt hβ.2⟩
  exact add_pos_of_pos_of_nonneg (thetaRadius_pos hc₁ hc₂ hN hβ_vol) (by positivity)

/-- **Deterministic worst-case risk upper bound on `droBall`.** For any nonempty finite sample
`ξHat : ι → E`, support set `Ξ : Set E`, radius `ε : ℝ`, Lipschitz loss `ℓ : E → ℝ`, and
distribution `Q ∈ droBall Ξ (liftedEmpMeasure ξHat) ε`, `trueRisk ℓ Q ≤ droRisk Ξ ... ε ℓ`. -/
theorem trueRisk_le_droRisk_of_mem_droBall {ι E : Type*} [Fintype ι] [Nonempty ι]
    [NormedAddCommGroup E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    {Ξ : Set E} {ξHat : ι → E} {ε : ℝ} {L_ℓ : ℝ≥0} {ℓ : E → ℝ} (hℓ : LipschitzWith L_ℓ ℓ)
    {Q : Measure E} (hQ : Q ∈ droBall Ξ (liftedEmpMeasure ξHat) ε) :
    trueRisk ℓ Q ≤ droRisk Ξ (liftedEmpMeasure ξHat) ε ℓ := by
  let w : ι → ℝ := fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hw : MeasureTheory.IsWeightVec w := MeasureTheory.isWeightVec_uniform
  have hball_eq : droBall Ξ (liftedEmpMeasure ξHat) ε =
      ChanceConstrained.wassersteinAmbiguityBall 1 Ξ
        (MeasureTheory.finiteProbMeasure ξHat w) (max ε 0) := by
    ext Q'
    simp only [mem_droBall_iff, ChanceConstrained.mem_wassersteinAmbiguityBall_iff]
    have hofReal : ENNReal.ofReal ε = ENNReal.ofReal (max ε 0) := by
      rcases le_total ε 0 with hle | hge
      · rw [max_eq_right hle, ENNReal.ofReal_of_nonpos hle, ENNReal.ofReal_zero]
      · rw [max_eq_left hge]
    rw [hofReal]; rfl
  have hgrowth : ∀ ξ ∈ Ξ, |ℓ ξ| ≤ |ℓ 0| + (L_ℓ : ℝ) * ‖ξ‖ := fun ξ _ ↦ by
    have hdiff : |ℓ ξ - ℓ 0| ≤ (L_ℓ : ℝ) * ‖ξ‖ := by
      simpa [Real.dist_eq, dist_zero_right] using hℓ.dist_le_mul ξ 0
    linarith [abs_sub_abs_le_abs_sub (ℓ ξ) (ℓ 0)]
  have hbdd : BddAbove ((fun Q' ↦ trueRisk ℓ Q') '' droBall Ξ (liftedEmpMeasure ξHat) ε) := by
    change BddAbove ((fun Q' ↦ ∫ x, ℓ x ∂Q') '' droBall Ξ (liftedEmpMeasure ξHat) ε)
    rw [hball_eq]
    exact Optimization.bddAbove_integral_wassersteinAmbiguityBall_of_linearGrowth hw
      (le_max_right ε 0) hℓ.continuous.measurable hgrowth
  exact le_csSup hbdd ⟨Q, hQ, rfl⟩

/-- **Out-of-distribution (OOD) guarantee for lifted distributions.** For any algorithm parameter
`θStar`, dataset `zHat : Fin N → Ω` (`N ≥ 1`), support set `Ξ ⊆ LiftedSpace K`, radius `ε : ℝ`,
Lipschitz loss `ℓ : LiftedSpace K → ℝ`, and any lifted distribution
`Q_θ ∈ droBall Ξ (liftedEmpMeasure (algo θStar ∘ zHat)) ε` (not restricted to the training
distribution), `trueRisk ℓ Q_θ ≤ droRisk Ξ (liftedEmpMeasure (algo θStar ∘ zHat)) ε ℓ`. -/
theorem rem_ood_guarantee {Ω E_Θ : Type*} {K N : ℕ} (hN : 1 ≤ N)
    (algo : E_Θ → Ω → LiftedSpace K) (θStar : E_Θ) (zHat : Fin N → Ω)
    (Ξ : Set (LiftedSpace K)) (ε : ℝ) {L_ℓ : ℝ≥0} {ℓ : LiftedSpace K → ℝ}
    (hℓ : LipschitzWith L_ℓ ℓ) {Q_θ : Measure (LiftedSpace K)}
    (hQ : Q_θ ∈ droBall Ξ (liftedEmpMeasure fun i ↦ algo θStar (zHat i)) ε) :
    trueRisk ℓ Q_θ ≤ droRisk Ξ (liftedEmpMeasure fun i ↦ algo θStar (zHat i)) ε ℓ := by
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact trueRisk_le_droRisk_of_mem_droBall hℓ hQ

/-- **Out-of-distribution (OOD) guarantee for shifted problem-instance distributions.** For any
test problem-instance distribution `Q_inst` on `Ω` whose lifted pushforward
`Q_inst.map (algo θStar)` lies in `droBall Ξ (liftedEmpMeasure (algo θStar ∘ zHat)) ε`,
`trueRisk (fun z ↦ ℓ (algo θStar z)) Q_inst ≤ droRisk Ξ ... ε ℓ`. -/
theorem rem_ood_guarantee_map {Ω E_Θ : Type*} [MeasurableSpace Ω] {K N : ℕ} (hN : 1 ≤ N)
    {algo : E_Θ → Ω → LiftedSpace K} {θStar : E_Θ} (h_meas : Measurable (algo θStar))
    (zHat : Fin N → Ω) (Ξ : Set (LiftedSpace K)) (ε : ℝ) {L_ℓ : ℝ≥0} {ℓ : LiftedSpace K → ℝ}
    (hℓ : LipschitzWith L_ℓ ℓ) {Q_inst : Measure Ω}
    (hQ : Q_inst.map (algo θStar) ∈ droBall Ξ (liftedEmpMeasure fun i ↦ algo θStar (zHat i)) ε) :
    trueRisk (fun z ↦ ℓ (algo θStar z)) Q_inst ≤
      droRisk Ξ (liftedEmpMeasure fun i ↦ algo θStar (zHat i)) ε ℓ := by
  have hmap : trueRisk (fun z ↦ ℓ (algo θStar z)) Q_inst = trueRisk ℓ (Q_inst.map (algo θStar)) :=
    (integral_map h_meas.aemeasurable hℓ.continuous.aestronglyMeasurable).symm
  rw [hmap]; exact rem_ood_guarantee hN algo θStar zHat Ξ ε hℓ hQ

private lemma measureReal_biUnion_finset_le {α ι : Type*} [MeasurableSpace α] {P : Measure α}
    (s : Finset ι) (A : ι → Set α) :
    P.real (⋃ i ∈ s, A i) ≤ ∑ i ∈ s, P.real (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
      linarith [measureReal_union_le (μ := P) (A a) (⋃ i ∈ t, A i)]

private lemma measure_eq_inter_of_compl_null {α : Type*} [MeasurableSpace α]
    {P : Measure α} (A G : Set α) (hG : P Gᶜ = 0) :
    P (A ∩ G) = P A := by
  refine le_antisymm (measure_mono Set.inter_subset_left) ?_
  calc P A ≤ P ((A ∩ G) ∪ Gᶜ) :=
        measure_mono fun ω hω ↦ by by_cases h : ω ∈ G; exacts [Or.inl ⟨hω, h⟩, Or.inr h]
    _ ≤ P (A ∩ G) + P Gᶜ := measure_union_le _ _
    _ = P (A ∩ G) := by rw [hG, add_zero]

/-- **Uniform finite-sample Wasserstein ambiguity-ball coverage over compact `Θ`.** Under compact
nonempty `Θ ⊆ E_Θ`, `N ≥ 1`, `β ∈ (0, 1)`, `a > 0`, `R ≥ 0`, `L_bar ≥ 0`, `δ > 0`, measurable
family `Ξ θ`, and measurable `algo θ` bounded in `Ξ θ ∩ closedBall 0 R` and `L_bar`-Lipschitz in
`θ` over `Θ × Z` (`P_inst Zᶜ = 0`), with `P_inst^N`-probability at least `1 - β`, all samples lie
in `Z` and `P_inst.map (algo θ) ∈ droBall (Ξ θ) (liftedEmpMeasure (algo θ ∘ zHat)) ε̄` holds
simultaneously for every `θ ∈ Θ`. -/
theorem thm_finite_sample_droBall {E_Θ Ω : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [FiniteDimensional ℝ E_Θ] [MeasurableSpace Ω]
    {Θ : Set E_Θ} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {P_inst : Measure Ω} [IsProbabilityMeasure P_inst] {Z : Set Ω} (hZ : P_inst Zᶜ = 0)
    {K N : ℕ} (hN : 1 ≤ N) {a R L_bar β δ : ℝ} (ha : 0 < a) (hR : 0 ≤ R)
    (hL_bar : 0 ≤ L_bar) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {Ξ : E_Θ → Set (LiftedSpace K)} (hΞ : ∀ θ ∈ Θ, MeasurableSet (Ξ θ))
    {algo : E_Θ → Ω → LiftedSpace K} (h_meas : ∀ θ ∈ Θ, Measurable (algo θ))
    (h_supp : ∀ θ ∈ Θ, ∀ z ∈ Z, algo θ z ∈ Ξ θ ∩ Metric.closedBall 0 R)
    (h_lip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z ∈ Z, ‖algo θ₁ z - algo θ₂ z‖ ≤ L_bar * ‖θ₁ - θ₂‖) :
    let c₁ := MeasureTheory.fournierGuillinConstOne
    let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
    let ε_bar := uniformDroRadius K (Module.finrank ℝ E_Θ) (Metric.diam Θ) a c₁ c₂ L_bar N β δ
    0 < ε_bar ∧
      ENNReal.ofReal (1 - β) ≤
        (Measure.pi fun _ : Fin N ↦ P_inst) {zHat : Fin N → Ω |
          (∀ i, zHat i ∈ Z) ∧
            ∀ θ ∈ Θ, P_inst.map (algo θ) ∈
              droBall (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar} ∧
      1 - β ≤
        (Measure.pi fun _ : Fin N ↦ P_inst).real {zHat : Fin N → Ω |
          (∀ i, zHat i ∈ Z) ∧
            ∀ θ ∈ Θ, P_inst.map (algo θ) ∈
              droBall (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar} := by
  intro c₁ c₂ ε_bar
  have hne_fin : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hc₁ : 1 < c₁ := MeasureTheory.one_lt_fournierGuillinConstOne
  have hc₂ : 0 < c₂ :=
    MeasureTheory.fournierGuillinConstTwo_pos (LiftedSpace K) (three_le_finrank_liftedSpace K) hR
  have hε_pos : 0 < ε_bar := uniformDroRadius_pos hc₁ hc₂ Metric.diam_nonneg hL_bar hN hβ hδ
  obtain ⟨C_δ, hC_ne, hC_sub, hC_cov, hC_card⟩ := exists_finset_cover_card_le hΘ hΘ_ne hδ
  let d_Θ : ℕ := Module.finrank ℝ E_Θ
  have hbase_ge : 1 ≤ 2 * Metric.diam Θ / δ + 1 :=
    le_add_of_nonneg_left (div_nonneg (mul_nonneg zero_le_two Metric.diam_nonneg) hδ.le)
  have hC_pos : (0 : ℝ) < C_δ.card := Nat.cast_pos.mpr hC_ne.card_pos
  have hC_ge1 : (1 : ℝ) ≤ C_δ.card := by exact_mod_cast hC_ne.card_pos
  let β_net : ℝ := β / (C_δ.card : ℝ)
  let β_vol : ℝ := β * (2 * Metric.diam Θ / δ + 1) ^ (-(d_Θ : ℝ))
  have hβ_net_mem : β_net ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hβ.1 hC_pos, (div_le_self hβ.1.le hC_ge1).trans_lt hβ.2⟩
  have hβ_vol_pos : 0 < β_vol :=
    mul_pos hβ.1 (Real.rpow_pos_of_pos (zero_lt_one.trans_le hbase_ge) _)
  have hβ_vol_le : β_vol ≤ β_net := by
    have hrpow : (2 * Metric.diam Θ / δ + 1) ^ (-(d_Θ : ℝ)) =
        ((2 * Metric.diam Θ / δ + 1) ^ d_Θ)⁻¹ := by
      rw [Real.rpow_neg (by linarith), Real.rpow_natCast]
    dsimp only [β_vol, β_net]; rw [hrpow, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left hβ.1.le hC_pos hC_card
  let r_net : ℝ := thetaRadius K a c₁ c₂ N β_net
  let r_vol : ℝ := thetaRadius K a c₁ c₂ N β_vol
  have hr_net_pos : 0 < r_net := thetaRadius_pos hc₁ hc₂ hN hβ_net_mem
  have hr_le : r_net ≤ r_vol :=
    thetaRadius_anti_beta ha hc₂ hN hβ_vol_pos hβ_vol_le (hβ_net_mem.2.trans hc₁)
  let P_N : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ P_inst
  let E_c : E_Θ → Set (Fin N → Ω) := fun c ↦
    {zHat | P_inst.map (algo c) ∈ droBall (Ξ c) (liftedEmpMeasure fun i ↦ algo c (zHat i)) r_net}
  have hEc_meas : ∀ c ∈ C_δ, MeasurableSet (E_c c) := fun c hc ↦
    measurableSet_droBall_event hZ hN (hΞ c (hC_sub hc)) (h_meas c (hC_sub hc))
      (h_supp c (hC_sub hc)) hr_net_pos.le
  have hEc_compl_le : ∀ c ∈ C_δ, P_N.real (E_c c)ᶜ ≤ β_net := fun c hc ↦ by
    have hcov_c := (lem_theta_radius hZ hN ha hR hβ_net_mem (hΞ c (hC_sub hc))
      (h_meas c (hC_sub hc)) (h_supp c (hC_sub hc))).2.2
    have hsum : P_N.real (E_c c) + P_N.real (E_c c)ᶜ = 1 := by
      rw [probReal_compl_eq_one_sub (hEc_meas c hc)]; ring
    linarith
  let E_net : Set (Fin N → Ω) := ⋂ c ∈ C_δ, E_c c
  have hEnet_meas : MeasurableSet E_net := Finset.measurableSet_biInter C_δ hEc_meas
  have hEnet_prob : 1 - β ≤ P_N.real E_net := by
    have hcompl_eq : E_netᶜ = ⋃ c ∈ C_δ, (E_c c)ᶜ := by ext zHat; simp [E_net]
    have hbad : P_N.real E_netᶜ ≤ β := calc
      P_N.real E_netᶜ = P_N.real (⋃ c ∈ C_δ, (E_c c)ᶜ) := by rw [hcompl_eq]
      _ ≤ ∑ c ∈ C_δ, P_N.real (E_c c)ᶜ := measureReal_biUnion_finset_le C_δ _
      _ ≤ ∑ _c ∈ C_δ, β_net := Finset.sum_le_sum hEc_compl_le
      _ = β := by
        simp only [Finset.sum_const, nsmul_eq_mul, β_net]; exact mul_div_cancel₀ β hC_pos.ne'
    have hsum : P_N.real E_net + P_N.real E_netᶜ = 1 := by
      rw [probReal_compl_eq_one_sub hEnet_meas]; ring
    linarith
  let E_Z : Set (Fin N → Ω) := {zHat | ∀ i : Fin N, zHat i ∈ Z}
  have hEZ_null : P_N E_Zᶜ = 0 := by
    have hcompl : E_Zᶜ = ⋃ i : Fin N, (Function.eval i) ⁻¹' Zᶜ := by ext zHat; simp [E_Z]
    rw [hcompl, measure_iUnion_null_iff]
    exact fun i ↦ ae_iff.mp ((MeasureTheory.measurePreserving_eval
      (fun _ : Fin N ↦ P_inst) i).quasiMeasurePreserving.ae (ae_iff.mpr hZ))
  let E_target : Set (Fin N → Ω) :=
    {zHat | (∀ i, zHat i ∈ Z) ∧
      ∀ θ ∈ Θ, P_inst.map (algo θ) ∈
        droBall (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar}
  have hsub : E_net ∩ E_Z ⊆ E_target := by
    rintro zHat ⟨hz_net, hz_Z⟩; refine ⟨hz_Z, fun θ hθ ↦ ?_⟩
    obtain ⟨c, hc_mem, hθc⟩ := hC_cov θ hθ
    have hc_Θ : c ∈ Θ := hC_sub hc_mem
    have hc_good := (Set.mem_iInter₂.mp hz_net) c hc_mem
    have hprob_θ : IsProbabilityMeasure (P_inst.map (algo θ)) :=
      (Measure.isProbabilityMeasure_map_iff (h_meas θ hθ).aemeasurable).mpr inferInstance
    have _ : IsProbabilityMeasure (P_inst.map (algo c)) :=
      (Measure.isProbabilityMeasure_map_iff (h_meas c hc_Θ).aemeasurable).mpr inferInstance
    have _ := isProbabilityMeasure_liftedEmpMeasure (fun i ↦ algo θ (zHat i))
    have _ := isProbabilityMeasure_liftedEmpMeasure (fun i ↦ algo c (zHat i))
    have hsupp_θ : (P_inst.map (algo θ)) (Ξ θ)ᶜ = 0 := by
      rw [Measure.map_apply (h_meas θ hθ) (hΞ θ hθ).compl]
      exact measure_mono_null (fun z hz ↦ not_imp_not.2 (fun hZz ↦ (h_supp θ hθ z hZz).1) hz) hZ
    have hW1 := wassersteinEDist_map_le_of_norm_sub_le hZ (h_meas θ hθ) (h_meas c hc_Θ)
      fun z hzZ ↦ (h_lip θ hθ c hc_Θ z hzZ).trans (mul_le_mul_of_nonneg_left hθc hL_bar)
    have hW2 : TauCeti.wassersteinEDist 1 (P_inst.map (algo c))
        (liftedEmpMeasure fun i ↦ algo c (zHat i)) ≤ ENNReal.ofReal r_net :=
      (mem_droBall_iff.mp hc_good).2.2
    have hW3 := wassersteinEDist_liftedEmpMeasure_le_of_norm_sub_le zHat (algo c) (algo θ)
      fun i ↦ (h_lip c hc_Θ θ hθ (zHat i) (hz_Z i)).trans
        (mul_le_mul_of_nonneg_left (by simpa [norm_sub_rev] using hθc) hL_bar)
    have htri : TauCeti.wassersteinEDist 1 (P_inst.map (algo θ))
        (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ≤ ENNReal.ofReal ε_bar := calc
      TauCeti.wassersteinEDist 1 (P_inst.map (algo θ))
          (liftedEmpMeasure fun i ↦ algo θ (zHat i))
          ≤ TauCeti.wassersteinEDist 1 (P_inst.map (algo θ)) (P_inst.map (algo c)) +
              TauCeti.wassersteinEDist 1 (P_inst.map (algo c))
                (liftedEmpMeasure fun i ↦ algo θ (zHat i)) :=
            TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _
      _ ≤ TauCeti.wassersteinEDist 1 (P_inst.map (algo θ)) (P_inst.map (algo c)) +
            (TauCeti.wassersteinEDist 1 (P_inst.map (algo c))
                (liftedEmpMeasure fun i ↦ algo c (zHat i)) +
              TauCeti.wassersteinEDist 1 (liftedEmpMeasure fun i ↦ algo c (zHat i))
                (liftedEmpMeasure fun i ↦ algo θ (zHat i))) :=
            add_le_add_right (TauCeti.wassersteinEDist_triangle measurable_edist le_rfl _ _ _) _
      _ ≤ ENNReal.ofReal (L_bar * δ) + (ENNReal.ofReal r_net + ENNReal.ofReal (L_bar * δ)) :=
            add_le_add hW1 (add_le_add hW2 hW3)
      _ = ENNReal.ofReal (r_net + 2 * L_bar * δ) := by
            rw [← ENNReal.ofReal_add hr_net_pos.le (mul_nonneg hL_bar hδ.le),
              ← ENNReal.ofReal_add (mul_nonneg hL_bar hδ.le) (by positivity)]
            congr 1; ring
      _ ≤ ENNReal.ofReal ε_bar := ENNReal.ofReal_le_ofReal
            (by change r_net + 2 * L_bar * δ ≤ r_vol + 2 * L_bar * δ; linarith)
    exact mem_droBall_iff.mpr ⟨hprob_θ, hsupp_θ, htri⟩
  have hreal_bound : 1 - β ≤ P_N.real E_target := by
    have hle_meas : P_N (E_net ∩ E_Z) ≤ P_N E_target := measure_mono hsub
    rw [measure_eq_inter_of_compl_null E_net E_Z hEZ_null] at hle_meas
    exact hEnet_prob.trans (ENNReal.toReal_mono (measure_ne_top P_N _) hle_meas)
  have henn_bound : ENNReal.ofReal (1 - β) ≤ P_N E_target := by
    have h := ENNReal.ofReal_le_ofReal hreal_bound
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P_N _)] at h
  exact ⟨hε_pos, henn_bound, hreal_bound⟩

/-- **Theorem 1 (Uniform Finite-Sample Risk Certificate over Compact `Θ`).** Under compact
nonempty `Θ ⊆ E_Θ`, `N ≥ 1`, `β ∈ (0, 1)`, `a > 0`, `R ≥ 0`, `L_bar ≥ 0`, `δ > 0`, measurable
`Ξ θ`, and measurable `algo θ` supported in `Ξ θ ∩ closedBall 0 R` and `L_bar`-Lipschitz over
`Θ × Z` (`P_inst Zᶜ = 0`), with `P_inst^N`-probability at least `1 - β`, simultaneously for
**every `θ ∈ Θ`** and **every Lipschitz loss `ℓ : LiftedSpace K → ℝ`**,
`trueRisk (fun z ↦ ℓ (algo θ z)) P_inst ≤ droRisk (Ξ θ) (liftedEmpMeasure (algo θ ∘ zHat)) ε̄ ℓ`.
-/
theorem thm_finite_sample {E_Θ Ω : Type*} [NormedAddCommGroup E_Θ] [NormedSpace ℝ E_Θ]
    [FiniteDimensional ℝ E_Θ] [MeasurableSpace Ω] {Θ : Set E_Θ} (hΘ : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) {P_inst : Measure Ω} [IsProbabilityMeasure P_inst]
    {Z : Set Ω} (hZ : P_inst Zᶜ = 0) {K N : ℕ} (hN : 1 ≤ N) {a R L_bar β δ : ℝ}
    (ha : 0 < a) (hR : 0 ≤ R) (hL_bar : 0 ≤ L_bar) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    {Ξ : E_Θ → Set (LiftedSpace K)} (hΞ : ∀ θ ∈ Θ, MeasurableSet (Ξ θ))
    {algo : E_Θ → Ω → LiftedSpace K} (h_meas : ∀ θ ∈ Θ, Measurable (algo θ))
    (h_supp : ∀ θ ∈ Θ, ∀ z ∈ Z, algo θ z ∈ Ξ θ ∩ Metric.closedBall 0 R)
    (h_lip : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, ∀ z ∈ Z, ‖algo θ₁ z - algo θ₂ z‖ ≤ L_bar * ‖θ₁ - θ₂‖) :
    let c₁ := MeasureTheory.fournierGuillinConstOne
    let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
    let ε_bar := uniformDroRadius K (Module.finrank ℝ E_Θ) (Metric.diam Θ) a c₁ c₂ L_bar N β δ
    0 < ε_bar ∧
      ENNReal.ofReal (1 - β) ≤
        (Measure.pi fun _ : Fin N ↦ P_inst) {zHat : Fin N → Ω |
          (∀ i, zHat i ∈ Z) ∧
            ∀ θ ∈ Θ,
              P_inst.map (algo θ) ∈
                droBall (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar ∧
              ∀ (L_ℓ : ℝ≥0) (ℓ : LiftedSpace K → ℝ), LipschitzWith L_ℓ ℓ →
                trueRisk (fun z ↦ ℓ (algo θ z)) P_inst ≤
                  droRisk (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar ℓ} ∧
      1 - β ≤
        (Measure.pi fun _ : Fin N ↦ P_inst).real {zHat : Fin N → Ω |
          (∀ i, zHat i ∈ Z) ∧
            ∀ θ ∈ Θ,
              P_inst.map (algo θ) ∈
                droBall (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar ∧
              ∀ (L_ℓ : ℝ≥0) (ℓ : LiftedSpace K → ℝ), LipschitzWith L_ℓ ℓ →
                trueRisk (fun z ↦ ℓ (algo θ z)) P_inst ≤
                  droRisk (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar ℓ} := by
  intro c₁ c₂ ε_bar
  have hne_fin : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  obtain ⟨hε_pos, _, hreal_ball⟩ := thm_finite_sample_droBall hΘ hΘ_ne hZ hN ha hR hL_bar hβ hδ
    hΞ h_meas h_supp h_lip
  let P_N : Measure (Fin N → Ω) := Measure.pi fun _ : Fin N ↦ P_inst
  let E_ball : Set (Fin N → Ω) :=
    {zHat | (∀ i, zHat i ∈ Z) ∧
      ∀ θ ∈ Θ, P_inst.map (algo θ) ∈
        droBall (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar}
  let E_risk : Set (Fin N → Ω) :=
    {zHat | (∀ i, zHat i ∈ Z) ∧
      ∀ θ ∈ Θ,
        P_inst.map (algo θ) ∈ droBall (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar ∧
        ∀ (L_ℓ : ℝ≥0) (ℓ : LiftedSpace K → ℝ), LipschitzWith L_ℓ ℓ →
          trueRisk (fun z ↦ ℓ (algo θ z)) P_inst ≤
            droRisk (Ξ θ) (liftedEmpMeasure fun i ↦ algo θ (zHat i)) ε_bar ℓ}
  have hsub : E_ball ⊆ E_risk := fun zHat ⟨hz_Z, hz_ball⟩ ↦
    ⟨hz_Z, fun θ hθ ↦ ⟨hz_ball θ hθ, fun _ _ hℓ ↦
      rem_ood_guarantee_map hN (h_meas θ hθ) zHat (Ξ θ) ε_bar hℓ (hz_ball θ hθ)⟩⟩
  have hreal_risk : 1 - β ≤ P_N.real E_risk :=
    hreal_ball.trans (measureReal_mono hsub (measure_ne_top P_N _))
  have henn_risk : ENNReal.ofReal (1 - β) ≤ P_N E_risk := by
    have h := ENNReal.ofReal_le_ofReal hreal_risk
    rwa [Measure.real, ENNReal.ofReal_toReal (measure_ne_top P_N _)] at h
  exact ⟨hε_pos, henn_risk, hreal_risk⟩

private lemma log_vol_net_split_le (d_Θ : ℕ) {c₁ diamΘ β : ℝ} (hc₁ : 1 < c₁)
    (hdiam : 0 ≤ diamΘ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) {N : ℕ} (hN : 2 ≤ N) :
    let β_vol := β * (2 * diamΘ / (N : ℝ)⁻¹ + 1) ^ (-(d_Θ : ℝ))
    0 ≤ Real.log (c₁ / β_vol) ∧
      Real.log (c₁ / β_vol) =
        Real.log c₁ + Real.log (1 / β) + (d_Θ : ℝ) * Real.log (2 * diamΘ * (N : ℝ) + 1) ∧
      Real.log (c₁ / β_vol) ≤
        Real.log c₁ + (d_Θ : ℝ) * Real.log 3 +
          (Real.log (1 / β) + (d_Θ : ℝ) * (Real.log (N : ℝ) + Real.log (max 1 diamΘ))) := by
  intro β_vol
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have harg_pos : 0 < 2 * diamΘ * (N : ℝ) + 1 := by positivity
  have harg_ge1 : 1 ≤ 2 * diamΘ * (N : ℝ) + 1 := by
    have : 0 ≤ 2 * diamΘ * (N : ℝ) := by positivity
    linarith
  have hc₁_pos : 0 < c₁ := zero_lt_one.trans hc₁
  have hpow_pos : 0 < (2 * diamΘ * (N : ℝ) + 1) ^ d_Θ := pow_pos harg_pos d_Θ
  have hinv_eq : c₁ / β_vol = c₁ * ((1 / β) * (2 * diamΘ * (N : ℝ) + 1) ^ (d_Θ : ℝ)) := by
    dsimp only [β_vol]; rw [div_inv_eq_mul, Real.rpow_neg harg_pos.le, Real.rpow_natCast]
    field_simp [hβ.1.ne', hpow_pos.ne']
  have hsplit : Real.log (c₁ / β_vol) =
      Real.log c₁ + Real.log (1 / β) + (d_Θ : ℝ) * Real.log (2 * diamΘ * (N : ℝ) + 1) := by
    rw [hinv_eq, Real.log_mul hc₁_pos.ne' (mul_pos (one_div_pos.2 hβ.1)
      (Real.rpow_pos_of_pos harg_pos _)).ne', Real.log_mul (one_div_pos.2 hβ.1).ne'
      (Real.rpow_pos_of_pos harg_pos _).ne', Real.log_rpow harg_pos]
    ring
  have hlogc₁ : 0 < Real.log c₁ := Real.log_pos hc₁
  have hlog1β : 0 < Real.log (1 / β) := Real.log_pos (one_lt_one_div hβ.1 hβ.2)
  have hnonneg : 0 ≤ Real.log (c₁ / β_vol) := by
    rw [hsplit]; have h3 := mul_nonneg (Nat.cast_nonneg d_Θ) (Real.log_nonneg harg_ge1); linarith
  let M : ℝ := max 1 diamΘ
  have hM1 : 1 ≤ M := le_max_left 1 diamΘ
  have hdiam_le : diamΘ ≤ M := le_max_right 1 diamΘ
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hprod_le : 2 * diamΘ * (N : ℝ) + 1 ≤ 3 * M * (N : ℝ) := by nlinarith
  have hlog_net : Real.log (2 * diamΘ * (N : ℝ) + 1) ≤ Real.log 3 + Real.log M + Real.log (N : ℝ) :=
    calc Real.log (2 * diamΘ * (N : ℝ) + 1)
        ≤ Real.log (3 * M * (N : ℝ)) := Real.log_le_log harg_pos hprod_le
      _ = Real.log (3 * M) + Real.log (N : ℝ) :=
          Real.log_mul (mul_pos (by norm_num) (by linarith)).ne' hN_pos.ne'
      _ = Real.log 3 + Real.log M + Real.log (N : ℝ) := by
          rw [Real.log_mul (by norm_num) (by linarith)]
  refine ⟨hnonneg, hsplit, ?_⟩
  rw [hsplit]; linarith [mul_le_mul_of_nonneg_left hlog_net (Nat.cast_nonneg d_Θ)]

/-- **Explicit `δ = 1 / N` sample-complexity rate for Theorem 1 (`main.tex:853–859, 2096–2102`).**
In the large-sample regime `log(c₁ / (β * (2 * diamΘ * N + 1) ^ (-d_Θ))) / c₂ ≤ N` with
`N ≥ 2` (and `1 < c₁`, `0 < c₂`, `0 ≤ diamΘ`, `β ∈ (0, 1)`), setting `δ = (N : ℝ)⁻¹` satisfies
`uniformDroRadius K d_Θ diamΘ a c₁ c₂ L_bar N β (N : ℝ)⁻¹ ≤ C * ((log(1/β) + d_Θ * (log N +
log(max 1 diamΘ)) + 1) / N) ^ ((liftedSpaceDim K)⁻¹) + 2 * L_bar / N` for a positive constant
`C` depending only on `(K, d_Θ, c₁, c₂)` (independent of `N`, `β`, `diamΘ`, `L_bar`).

Note: `max 1 diamΘ` and `+ 1` safely guard against Mathlib's `Real.log 0 = 0` totalization when
`diamΘ = 0` (singleton parameter set) or negative `log(diamΘ)` when `0 < diamΘ < 1`. -/
theorem thm_finite_sample_rate_inv_N (K d_Θ : ℕ) {a c₁ c₂ : ℝ} (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) :
    ∃ C > 0, ∀ (diamΘ L_bar : ℝ) (N : ℕ) (β : ℝ),
      0 ≤ diamΘ → 2 ≤ N → β ∈ Set.Ioo (0 : ℝ) 1 →
      Real.log (c₁ / (β * (2 * diamΘ / (N : ℝ)⁻¹ + 1) ^ (-(d_Θ : ℝ)))) / c₂ ≤ (N : ℝ) →
      uniformDroRadius K d_Θ diamΘ a c₁ c₂ L_bar N β (N : ℝ)⁻¹ ≤
        C * ((Real.log (1 / β) + (d_Θ : ℝ) * (Real.log (N : ℝ) +
          Real.log (max 1 diamΘ)) + 1) / (N : ℝ)) ^ ((liftedSpaceDim K : ℝ)⁻¹) +
          2 * L_bar / (N : ℝ) := by
  let q : ℕ := liftedSpaceDim K
  let k : ℝ := max (Real.log c₁ + (d_Θ : ℝ) * Real.log 3) 1 / c₂
  let C : ℝ := k ^ ((q : ℝ)⁻¹)
  have hk_pos : 0 < k := div_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) hc₂
  refine ⟨C, Real.rpow_pos_of_pos hk_pos _, fun diamΘ L_bar N β hdiam hN2 hβ hlarge ↦ ?_⟩
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  obtain ⟨hlog_nn, _, hlog_ub⟩ := log_vol_net_split_le d_Θ hc₁ hdiam hβ hN2
  let β_vol : ℝ := β * (2 * diamΘ / (N : ℝ)⁻¹ + 1) ^ (-(d_Θ : ℝ))
  let B : ℝ := Real.log (1 / β) + (d_Θ : ℝ) * (Real.log (N : ℝ) + Real.log (max 1 diamΘ)) + 1
  have hB_ge1 : 1 ≤ B := by
    have h1 := Real.log_pos (one_lt_one_div hβ.1 hβ.2)
    have h2 : 0 ≤ (d_Θ : ℝ) * (Real.log (N : ℝ) + Real.log (max 1 diamΘ)) :=
      mul_nonneg (Nat.cast_nonneg d_Θ) (add_nonneg (Real.log_nonneg (by linarith))
        (Real.log_nonneg (le_max_left 1 diamΘ)))
    dsimp only [B]; linarith
  have hlog_bound : Real.log (c₁ / β_vol) / c₂ ≤ k * B := by
    let M₀ : ℝ := max (Real.log c₁ + (d_Θ : ℝ) * Real.log 3) 1
    have hsum_le : Real.log (c₁ / β_vol) ≤ M₀ * B := by
      have hm1 : Real.log c₁ + (d_Θ : ℝ) * Real.log 3 ≤ M₀ := le_max_left _ _
      have hm2 : 1 ≤ M₀ := le_max_right _ _
      have hterm : Real.log (1 / β) + (d_Θ : ℝ) * (Real.log (N : ℝ) + Real.log (max 1 diamΘ)) ≤
          M₀ * (Real.log (1 / β) + (d_Θ : ℝ) * (Real.log (N : ℝ) + Real.log (max 1 diamΘ))) := by
        nlinarith [Real.log_pos (one_lt_one_div hβ.1 hβ.2),
          mul_nonneg (Nat.cast_nonneg d_Θ) (add_nonneg (Real.log_nonneg (by linarith))
            (Real.log_nonneg (le_max_left 1 diamΘ)))]
      dsimp only [B]; nlinarith
    exact (div_le_div_of_nonneg_right hsum_le hc₂.le).trans_eq (by dsimp [k, M₀]; ring)
  rw [uniformDroRadius_def, thetaRadius_of_ge hlarge]
  have hdiv_le : Real.log (c₁ / β_vol) / (c₂ * (N : ℝ)) ≤ k * (B / (N : ℝ)) := by
    calc Real.log (c₁ / β_vol) / (c₂ * (N : ℝ))
        = (Real.log (c₁ / β_vol) / c₂) / (N : ℝ) := by rw [div_div]
      _ ≤ (k * B) / (N : ℝ) := div_le_div_of_nonneg_right hlog_bound hN_pos.le
      _ = k * (B / (N : ℝ)) := by ring
  have hrpow_le : (Real.log (c₁ / β_vol) / (c₂ * (N : ℝ))) ^ ((q : ℝ)⁻¹) ≤
      C * (B / (N : ℝ)) ^ ((q : ℝ)⁻¹) :=
    (Real.rpow_le_rpow (div_nonneg hlog_nn (mul_pos hc₂ hN_pos).le) hdiv_le
      (inv_nonneg.2 (Nat.cast_nonneg q))).trans_eq
      (Real.mul_rpow hk_pos.le (div_nonneg (by linarith) hN_pos.le))
  change (Real.log (c₁ / β_vol) / (c₂ * (N : ℝ))) ^ ((q : ℝ)⁻¹) + 2 * L_bar * (N : ℝ)⁻¹ ≤
    C * (B / (N : ℝ)) ^ ((q : ℝ)⁻¹) + 2 * L_bar / (N : ℝ)
  rw [← div_eq_mul_inv (2 * L_bar) (N : ℝ)]; linarith

/-- **Large-sample threshold existence for `δ = 1 / N`.** For any `d_Θ : ℕ`, `c₁ > 1`, `c₂ > 0`,
`diamΘ ≥ 0`, and `β ∈ (0, 1)`, there exists `N₀ ≥ 2` such that every `N ≥ N₀` satisfies the
large-sample threshold `log(c₁ / (β * (2 * diamΘ / (N : ℝ)⁻¹ + 1) ^ (-d_Θ))) / c₂ ≤ N`. -/
theorem exists_N0_uniformDroRadius_rate_inv_N (d_Θ : ℕ) {c₁ c₂ diamΘ β : ℝ}
    (hc₁ : 1 < c₁) (hc₂ : 0 < c₂) (hdiam : 0 ≤ diamΘ) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      Real.log (c₁ / (β * (2 * diamΘ / (N : ℝ)⁻¹ + 1) ^ (-(d_Θ : ℝ)))) / c₂ ≤ (N : ℝ) := by
  let M : ℝ := max 1 diamΘ
  let A : ℝ := (Real.log c₁ + Real.log (1 / β) + (d_Θ : ℝ) * (Real.log 3 + Real.log M)) / c₂
  let B : ℝ := (d_Θ : ℝ) / c₂
  have htend_log : Tendsto (fun N : ℕ ↦ Real.log (N : ℝ) / (N : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have htend_rhs : Tendsto (fun N : ℕ ↦ A / (N : ℝ) + B * (Real.log (N : ℝ) / (N : ℝ)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop).add
      (tendsto_const_nhds.mul htend_log)
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.mp (htend_rhs.eventually (Iio_mem_nhds zero_lt_one))
  refine ⟨max 2 N₁, le_max_left 2 N₁, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left 2 N₁).trans hN
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  obtain ⟨_, _, hlog_ub⟩ := log_vol_net_split_le d_Θ hc₁ hdiam hβ hN2
  have hnum : Real.log (c₁ / (β * (2 * diamΘ / (N : ℝ)⁻¹ + 1) ^ (-(d_Θ : ℝ)))) ≤
      (Real.log c₁ + Real.log (1 / β) + (d_Θ : ℝ) * (Real.log 3 + Real.log M)) +
        (d_Θ : ℝ) * Real.log (N : ℝ) := by linarith
  have hdiv_le : Real.log (c₁ / (β * (2 * diamΘ / (N : ℝ)⁻¹ + 1) ^ (-(d_Θ : ℝ)))) / c₂ ≤
      A + B * Real.log (N : ℝ) :=
    (div_le_div_of_nonneg_right hnum hc₂.le).trans_eq (by dsimp [A, B]; ring)
  have h1 : (A + B * Real.log (N : ℝ)) / (N : ℝ) < 1 := by
    rw [show (A + B * Real.log (N : ℝ)) / (N : ℝ) =
      A / (N : ℝ) + B * (Real.log (N : ℝ) / (N : ℝ)) by ring]
    exact hN₁ N ((le_max_right 2 N₁).trans hN)
  exact hdiv_le.trans ((div_lt_one hN_pos).mp h1).le

/-- **End-to-end Theorem 1 instantiation from Lemma 4 (`algo_map_lipschitz`).** Given compact
nonempty `Θ`, regular step rules, uniformly bounded composite instances `Z` (`P_inst Zᶜ = 0`),
`N ≥ 1`, `a > 0`, `β ∈ (0, 1)`, `δ > 0`, and measurable `Ξ θ` containing `algoLifted rules K θ w`
for `(θ, w) ∈ Θ × Z`, Lemma 4 produces `L_bar > 0` and `R ≥ 0` giving a positive
`uniformDroRadius` `ε_bar` with `1 - β` uniform DRO coverage over `Θ`. -/
theorem thm_finite_sample_of_algoLipschitz {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [FiniteDimensional ℝ E_Θ] {Θ : Set E_Θ} (hΘ : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) {d K N : ℕ} (hN : 1 ≤ N) {L L_θ η : ℝ≥0} (hη : 0 < η)
    {R₀ M_f M_g a β δ : ℝ} (ha : 0 < a) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    [MeasurableSpace (CompositeInstance d)] {P_inst : Measure (CompositeInstance d)}
    [IsProbabilityMeasure P_inst] {Z : Set (CompositeInstance d)} (hZ : P_inst Zᶜ = 0)
    (hZ_bd : ∀ w ∈ Z, IsBoundedComposite L η R₀ M_f M_g w)
    {rules : (k : ℕ) → StepRule E_Θ k} (hreg : ∀ k < K, (rules k).IsRegularOn L_θ Θ)
    {Ξ : E_Θ → Set (LiftedSpace K)} (hΞ : ∀ θ ∈ Θ, MeasurableSet (Ξ θ))
    (h_meas : ∀ θ ∈ Θ, Measurable fun w : CompositeInstance d ↦ algoLifted rules K θ w)
    (h_feas : ∀ θ ∈ Θ, ∀ w ∈ Z, algoLifted rules K θ w ∈ Ξ θ) :
    ∃ (R L_bar : ℝ), 0 ≤ R ∧ 0 < L_bar ∧
      let c₁ := MeasureTheory.fournierGuillinConstOne
      let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
      let ε_bar := uniformDroRadius K (Module.finrank ℝ E_Θ) (Metric.diam Θ) a c₁ c₂ L_bar N β δ
      0 < ε_bar ∧
        ENNReal.ofReal (1 - β) ≤
          (Measure.pi fun _ : Fin N ↦ P_inst) {wHat : Fin N → CompositeInstance d |
            (∀ i, wHat i ∈ Z) ∧
              ∀ θ ∈ Θ,
                P_inst.map (algoLifted rules K θ) ∈
                  droBall (Ξ θ) (liftedEmpMeasure fun i ↦ algoLifted rules K θ (wHat i)) ε_bar ∧
                ∀ (L_ℓ : ℝ≥0) (ℓ : LiftedSpace K → ℝ), LipschitzWith L_ℓ ℓ →
                  trueRisk (fun w ↦ ℓ (algoLifted rules K θ w)) P_inst ≤
                    droRisk (Ξ θ)
                      (liftedEmpMeasure fun i ↦ algoLifted rules K θ (wHat i)) ε_bar ℓ} := by
  obtain ⟨R, hR_pos, hR_bd⟩ := exists_bound_algoLifted hΘ hη hZ_bd hreg
  obtain ⟨L_bar, hLbar_pos, hLip⟩ := algo_map_lipschitz hΘ hη hZ_bd hreg
  have hsupp : ∀ θ ∈ Θ, ∀ w ∈ Z, algoLifted rules K θ w ∈ Ξ θ ∩ Metric.closedBall 0 R :=
    fun θ hθ w hw ↦ ⟨h_feas θ hθ w hw, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact (hR_bd θ hθ w hw).2.2⟩
  obtain ⟨hε_pos, henn, _⟩ := thm_finite_sample hΘ hΘ_ne hZ hN ha hR_pos.le hLbar_pos.le hβ hδ
    hΞ h_meas hsupp hLip
  exact ⟨R, L_bar, hR_pos.le, hLbar_pos, hε_pos, henn⟩

/-- **End-to-end Theorem 1 instantiation for smooth multi-step gradient methods**
(`gradLifted coeff K θ z` from `AlgorithmLipschitz.lean`). -/
theorem thm_finite_sample_grad {E_Θ : Type*} [NormedAddCommGroup E_Θ]
    [NormedSpace ℝ E_Θ] [FiniteDimensional ℝ E_Θ] {Θ : Set E_Θ} (hΘ : IsCompact Θ)
    (hΘ_ne : Θ.Nonempty) {d K N : ℕ} (hN : 1 ≤ N) {L L_θ : ℝ≥0}
    {R₀ M_f a β δ : ℝ} (ha : 0 < a) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    [MeasurableSpace (ProblemInstance d)] {P_inst : Measure (ProblemInstance d)}
    [IsProbabilityMeasure P_inst] {Z : Set (ProblemInstance d)} (hZ : P_inst Zᶜ = 0)
    (hZ_bd : ∀ z ∈ Z,
      IsSmoothInstance L z ∧ ‖z.x0 - z.xStar‖ ≤ R₀ ∧ ‖objGrad z z.xStar‖ ≤ M_f)
    {coeff : E_Θ → (k : ℕ) → Fin (k + 1) → ℝ}
    (hcoeff : ∀ k < K, ∀ i : Fin (k + 1), LipschitzOnWith L_θ (fun θ ↦ coeff θ k i) Θ)
    {R : ℝ} (hR : 0 ≤ R)
    (hR_bd : ∀ θ ∈ Θ, ∀ z ∈ Z, ‖gradLifted coeff K θ z‖ ≤ R)
    {Ξ : E_Θ → Set (LiftedSpace K)} (hΞ : ∀ θ ∈ Θ, MeasurableSet (Ξ θ))
    (h_meas : ∀ θ ∈ Θ, Measurable fun z : ProblemInstance d ↦ gradLifted coeff K θ z)
    (h_feas : ∀ θ ∈ Θ, ∀ z ∈ Z, gradLifted coeff K θ z ∈ Ξ θ) :
    ∃ L_bar > 0,
      let c₁ := MeasureTheory.fournierGuillinConstOne
      let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
      let ε_bar := uniformDroRadius K (Module.finrank ℝ E_Θ) (Metric.diam Θ) a c₁ c₂ L_bar N β δ
      0 < ε_bar ∧
        ENNReal.ofReal (1 - β) ≤
          (Measure.pi fun _ : Fin N ↦ P_inst) {zHat : Fin N → ProblemInstance d |
            (∀ i, zHat i ∈ Z) ∧
              ∀ θ ∈ Θ,
                P_inst.map (gradLifted coeff K θ) ∈
                  droBall (Ξ θ) (liftedEmpMeasure fun i ↦ gradLifted coeff K θ (zHat i)) ε_bar ∧
                ∀ (L_ℓ : ℝ≥0) (ℓ : LiftedSpace K → ℝ), LipschitzWith L_ℓ ℓ →
                  trueRisk (fun z ↦ ℓ (gradLifted coeff K θ z)) P_inst ≤
                    droRisk (Ξ θ)
                      (liftedEmpMeasure fun i ↦ gradLifted coeff K θ (zHat i)) ε_bar ℓ} := by
  obtain ⟨L_bar, hLbar_pos, hLip⟩ := algo_map_lipschitz_grad hΘ hZ_bd hcoeff
  have hsupp : ∀ θ ∈ Θ, ∀ z ∈ Z, gradLifted coeff K θ z ∈ Ξ θ ∩ Metric.closedBall 0 R :=
    fun θ hθ z hz ↦ ⟨h_feas θ hθ z hz, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR_bd θ hθ z hz⟩
  obtain ⟨hε_pos, henn, _⟩ := thm_finite_sample hΘ hΘ_ne hZ hN ha hR hLbar_pos.le hβ hδ
    hΞ h_meas hsupp hLip
  exact ⟨L_bar, hLbar_pos, hε_pos, henn⟩

/-- **End-to-end Theorem 1 instantiation for time-varying gradient descent**
(`gradLifted (gradDescentCoeff K) K θ z` over compact step-size vectors
`Θ ⊆ EuclideanSpace ℝ (Fin K)`). -/
theorem thm_finite_sample_gradDescent {d K N : ℕ} (hN : 1 ≤ N)
    {Θ : Set (EuclideanSpace ℝ (Fin K))} (hΘ : IsCompact Θ) (hΘ_ne : Θ.Nonempty)
    {L : ℝ≥0} {R₀ M_f a β δ : ℝ} (ha : 0 < a) (hβ : β ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ)
    [MeasurableSpace (ProblemInstance d)] {P_inst : Measure (ProblemInstance d)}
    [IsProbabilityMeasure P_inst] {Z : Set (ProblemInstance d)} (hZ : P_inst Zᶜ = 0)
    (hZ_bd : ∀ z ∈ Z,
      IsSmoothInstance L z ∧ ‖z.x0 - z.xStar‖ ≤ R₀ ∧ ‖objGrad z z.xStar‖ ≤ M_f)
    {R : ℝ} (hR : 0 ≤ R)
    (hR_bd : ∀ θ ∈ Θ, ∀ z ∈ Z, ‖gradLifted (gradDescentCoeff K) K θ z‖ ≤ R)
    {Ξ : EuclideanSpace ℝ (Fin K) → Set (LiftedSpace K)}
    (hΞ : ∀ θ ∈ Θ, MeasurableSet (Ξ θ))
    (h_meas : ∀ θ ∈ Θ, Measurable fun z : ProblemInstance d ↦ gradLifted (gradDescentCoeff K) K θ z)
    (h_feas : ∀ θ ∈ Θ, ∀ z ∈ Z, gradLifted (gradDescentCoeff K) K θ z ∈ Ξ θ) :
    ∃ L_bar > 0,
      let c₁ := MeasureTheory.fournierGuillinConstOne
      let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace K) R a
      let ε_bar := uniformDroRadius K K (Metric.diam Θ) a c₁ c₂ L_bar N β δ
      0 < ε_bar ∧
        ENNReal.ofReal (1 - β) ≤
          (Measure.pi fun _ : Fin N ↦ P_inst) {zHat : Fin N → ProblemInstance d |
            (∀ i, zHat i ∈ Z) ∧
              ∀ θ ∈ Θ,
                P_inst.map (gradLifted (gradDescentCoeff K) K θ) ∈
                  droBall (Ξ θ)
                    (liftedEmpMeasure fun i ↦ gradLifted (gradDescentCoeff K) K θ (zHat i))
                    ε_bar ∧
                ∀ (L_ℓ : ℝ≥0) (ℓ : LiftedSpace K → ℝ), LipschitzWith L_ℓ ℓ →
                  trueRisk (fun z ↦ ℓ (gradLifted (gradDescentCoeff K) K θ z)) P_inst ≤
                    droRisk (Ξ θ)
                      (liftedEmpMeasure fun i ↦ gradLifted (gradDescentCoeff K) K θ (zHat i))
                      ε_bar ℓ} := by
  obtain ⟨L_bar, hLbar_pos, hLip⟩ := algo_map_lipschitz_gradDescent hΘ hZ_bd
  have hsupp : ∀ θ ∈ Θ, ∀ z ∈ Z,
      gradLifted (gradDescentCoeff K) K θ z ∈ Ξ θ ∩ Metric.closedBall 0 R :=
    fun θ hθ z hz ↦ ⟨h_feas θ hθ z hz, by
      rw [Metric.mem_closedBall, dist_zero_right]; exact hR_bd θ hθ z hz⟩
  obtain ⟨hε_pos, henn, _⟩ := thm_finite_sample hΘ hΘ_ne hZ hN ha hR hLbar_pos.le hβ hδ
    hΞ h_meas hsupp hLip
  rw [finrank_euclideanSpace_fin] at hε_pos henn
  exact ⟨L_bar, hLbar_pos, hε_pos, henn⟩

/-! ### 2. Intended-domain quadratic gradient-descent witness for Theorem 1 -/

/-- **Non-vacuity witness for Theorem 1 (`d = 2, K = 1, N = 2, β = 1 / 10`).**
Constructs a non-Dirac probability distribution `P_inst` over `1`-smooth quadratic instances in
`ℝ²` (`f(x) = ‖x‖² / 2` with distinct initial points `x0 = 0` and `x0 = !₂[1, 0]`), compact
step-size box `Θ = {θ : ℝ¹ | θ₀ ∈ [1 / 4, 3 / 4]}`, measurable lifted representations
`gradLifted (gradDescentCoeff 1) 1 θ z ∈ closedBall 0 8`, and verifies all hypotheses and
conclusions of `thm_finite_sample_gradDescent` simultaneously on this genuine model. -/
theorem exists_quadratic_gradDescent_finite_sample_witness :
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) := {θ | θ.ofLp 0 ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)}
    let Z : Set (ProblemInstance 2) := {quadProblemInstance 2 0, quadProblemInstance 2 !₂[1, 0]}
    let Ξ : EuclideanSpace ℝ (Fin 1) → Set (LiftedSpace 1) :=
      fun _ ↦ {ξ | ξ.fst ∈ ProperCone.psdCone (Fin 3)}
    ∃ (L_bar : ℝ), 0 < L_bar ∧
      let c₁ := MeasureTheory.fournierGuillinConstOne
      let c₂ := MeasureTheory.fournierGuillinConstTwo (LiftedSpace 1) 8 1
      let ε_bar := uniformDroRadius 1 1 (Metric.diam Θ) 1 c₁ c₂ L_bar 2 (1 / 10) (1 / 2)
      ∃ (instM : MeasurableSpace (ProblemInstance 2)) (P_inst : Measure (ProblemInstance 2)),
        @IsProbabilityMeasure _ instM P_inst ∧
        P_inst ≠ @Measure.dirac _ instM (quadProblemInstance 2 0) ∧
        0 < ε_bar ∧
        ENNReal.ofReal (9 / 10) ≤
          (@Measure.pi (Fin 2) (fun _ ↦ ProblemInstance 2) _ (fun _ ↦ instM)
            (fun _ ↦ P_inst))
            {zHat : Fin 2 → ProblemInstance 2 |
              (∀ i, zHat i ∈ Z) ∧
                ∀ θ ∈ Θ,
                  @Measure.map _ _ instM _ (gradLifted (gradDescentCoeff 1) 1 θ) P_inst ∈
                    droBall (Ξ θ)
                      (liftedEmpMeasure fun i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i))
                      ε_bar ∧
                  ∀ (L_ℓ : ℝ≥0) (ℓ : LiftedSpace 1 → ℝ), LipschitzWith L_ℓ ℓ →
                    @trueRisk (ProblemInstance 2) instM
                      (fun z ↦ ℓ (gradLifted (gradDescentCoeff 1) 1 θ z)) P_inst ≤
                      droRisk (Ξ θ)
                        (liftedEmpMeasure fun i ↦ gradLifted (gradDescentCoeff 1) 1 θ (zHat i))
                        ε_bar ℓ} := by
  intro Θ Z Ξ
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
  have hhasGrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      HasGradientAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ ‖y‖ ^ 2 / 2) x x := fun x ↦ by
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
  have hobjGrad_quad : ∀ x0 : EuclideanSpace ℝ (Fin 2),
      objGrad (quadProblemInstance 2 x0) = id := fun x0 ↦ by
    ext y
    have htoReal : (fun w ↦ ((quadProblemInstance 2 x0).obj w).toReal) = fun w ↦ ‖w‖ ^ 2 / 2 :=
      funext fun w ↦ EReal.toReal_coe _
    rw [objGrad_def, htoReal, (hhasGrad y).gradient]; rfl
  have hsmooth : ∀ x0 : EuclideanSpace ℝ (Fin 2),
      IsSmoothInstance 1 (quadProblemInstance 2 x0) := fun x0 ↦ by
    refine isSmoothInstance_iff.mpr ⟨fun y ↦ rfl, fun y ↦ ?_, ?_⟩
    · have htoReal : (fun w ↦ ((quadProblemInstance 2 x0).obj w).toReal) = fun w ↦ ‖w‖ ^ 2 / 2 :=
        funext fun w ↦ EReal.toReal_coe _
      rw [htoReal, hobjGrad_quad x0]; exact hhasGrad y
    · rw [hobjGrad_quad x0]; exact LipschitzWith.id
  have hZ_bd : ∀ z ∈ Z,
      IsSmoothInstance 1 z ∧ ‖z.x0 - z.xStar‖ ≤ 1 ∧ ‖objGrad z z.xStar‖ ≤ 0 := by
    rintro z (rfl | rfl)
    · refine ⟨hsmooth 0, ?_, ?_⟩
      · change ‖(0 : EuclideanSpace ℝ (Fin 2)) - 0‖ ≤ 1; simp
      · change ‖objGrad (quadProblemInstance 2 0) 0‖ ≤ 0; rw [hobjGrad_quad]; simp
    · refine ⟨hsmooth !₂[1, 0], ?_, ?_⟩
      · change ‖(!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) - 0‖ ≤ 1
        simp [EuclideanSpace.norm_eq]
      · change ‖objGrad (quadProblemInstance 2 !₂[1, 0]) 0‖ ≤ 0; rw [hobjGrad_quad]; simp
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
      have hx1 : xSeq 1 = (1 - θ.ofLp 0) • x0 := by
        change gradIter (gradDescentCoeff 1) θ x0 _ 1 = _
        rw [gradIter_gradDescentCoeff_succ θ x0 _ Nat.zero_lt_one, gradIter_zero, hobjGrad_quad]
        change x0 - θ.ofLp 0 • x0 = (1 - θ.ofLp 0) • x0; module
      have hg_bd : ∀ k : Fin 2, ‖gSeq k‖ ≤ 1 := fun k ↦ by
        fin_cases k
        · change ‖objGrad (quadProblemInstance 2 x0) (xSeq 0)‖ ≤ 1
          rw [hobjGrad_quad]; simpa [xSeq] using hx0
        · change ‖objGrad (quadProblemInstance 2 x0) (xSeq 1)‖ ≤ 1
          rw [hobjGrad_quad, id_eq, hx1, norm_smul, Real.norm_eq_abs]; nlinarith [norm_nonneg x0]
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
  have hΞ : ∀ θ ∈ Θ, MeasurableSet (Ξ θ) := fun _ _ ↦
    (ProperCone.psdCone (Fin 3)).isClosed.measurableSet.preimage
      (WithLp.fstL 2 ℝ (Matrix.SymmFrobenius (Fin 3))
        (EuclideanSpace ℝ (Fin 2))).continuous.measurable
  have h_meas : ∀ θ ∈ Θ,
      Measurable (fun z : ProblemInstance 2 ↦ gradLifted (gradDescentCoeff 1) 1 θ z) :=
    fun _ _ ↦ measurable_from_top
  have h_feas : ∀ θ ∈ Θ, ∀ z ∈ Z, gradLifted (gradDescentCoeff 1) 1 θ z ∈ Ξ θ := by
    intro θ _ z _
    change (gradLifted (gradDescentCoeff 1) 1 θ z).fst ∈ ProperCone.psdCone (Fin 3)
    rw [gradLifted_def, liftedRep_fst]
    exact gramMatrix_mem_psdCone _
  have hβ : (1 / 10 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨L_bar, hLbar_pos, hε_pos, henn⟩ := thm_finite_sample_gradDescent (d := 2) (K := 1)
    (N := 2) (by decide) hΘ_compact hΘ_ne (L := 1) (R₀ := 1) (M_f := 0) (a := 1)
    (β := 1 / 10) (δ := 1 / 2) zero_lt_one hβ (by norm_num) hZ_null hZ_bd
    (R := 8) (by norm_num) hR_bd hΞ h_meas h_feas
  rw [show (1 : ℝ) - 1 / 10 = 9 / 10 by ring] at henn
  refine ⟨L_bar, hLbar_pos, instM, P_inst, hP_prob, hP_ne_dirac, hε_pos, henn⟩

end UniformFiniteSample

end Papers.arxiv_2605_06585

end
