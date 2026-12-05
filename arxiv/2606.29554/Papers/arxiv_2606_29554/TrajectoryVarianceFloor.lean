module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Sweeney, "Optimizer Memory Makes
   Shuffle Order a First-Order Source of Fine-Tuning Noise", arXiv:2606.29554 (v1),
   https://arxiv.org/abs/2606.29554. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.Fintype.Perm
public import Papers.arxiv_2606_29554.OptimizerKernels
public import Papers.arxiv_2606_29554.OrderVarianceFloor
public import Papers.arxiv_2606_29554.ClassContrastsAndBudget
public import Papers.arxiv_2606_29554.SecondOrderTransport
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Trajectory-Grounded Order-Variance Floor for Frozen-Preconditioner AdamW

Bridges `SecondOrderTransport.frozenP_second_order_expansion` directly into
`OrderVarianceFloor.orderFluctuation_variance_expansion` and
`ClassContrastsAndBudget.orderFluctuation_variance_asymptotic_floor`, proving the exact
`O(\eta^4)` asymptotic expansion and `(1 - \gamma) \eta^2 \mathcal{A}_K` variance floor on live
`frozenPLiveStep` trajectories (`thm:variance-floor`, `eq:variance-floor`, `app:floor-scope`) of
John Sweeney, *Optimizer Memory Makes Shuffle Order a First-Order Source of Fine-Tuning Noise*
(`arXiv:2606.29554v1`), together with a nonlinear 2D non-vacuity witness.

## Main declarations

- `Papers.arxiv_2606_29554.frozenPLiveStep_variance_expansion`: Trajectory-grounded asymptotic
  variance expansion for `frozenPLiveStep` (`\eta^2 \mathcal{A}_K + 2 \eta^3 \mathrm{Cov}(L, Q)`
  `+ O(\eta^4)`).
- `Papers.arxiv_2606_29554.frozenPLiveStep_variance_asymptotic_floor`: Trajectory-grounded
  asymptotic `(1 - \gamma) \eta^2 \mathcal{A}_K` lower bound on `frozenPLiveStep` permutation
  variance for `2 \le K`, `0 < \beta < 1`, and `0 < \sigma_\phi^2`.
- `Papers.arxiv_2606_29554.frozenPLiveStep_variance_floor_nonvacuous`: Jointly satisfiable 2D
  nonlinear gradient witness (`K = 2`, `\beta = 1/2`, `C_R = 1`, `\delta_R = 1`, `A_2 > 0`).

## Source correspondence

- `sections/03_first_order.tex`: , .
- `appendix/A_proofs.tex`:  (`lines 55-92`).
- `appendix/C_additional_results.tex`:  (`line 175`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_29554

open Asymptotics Filter Finset MeasureTheory ProbabilityTheory Topology

private lemma frozenPLiveStep_zero {Domain Θ : Type*} [AddCommGroup Θ] [Module ℝ Θ]
    (P₀ : Θ →ₗ[ℝ] Θ) (gLive : Domain → Θ → Θ) (β : ℝ) :
    ∀ (w : List Domain) (s : ℕ) (m θ : Θ),
      frozenPLiveStep P₀ gLive β s 0 w m θ = θ
  | [], _, _, θ => frozenPLiveStep_nil P₀ gLive β _ 0 _ θ
  | D :: w, s, m, θ => by
    rw [frozenPLiveStep_cons]
    simp only [zero_div, zero_smul, sub_zero]
    exact frozenPLiveStep_zero P₀ gLive β w (s + 1) _ θ

private lemma frozenPLiveStep_readout_decomp {Domain Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (P₀ : Θ →L[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ) (gLive : Domain → Θ → Θ)
    (θ₀ m₀ gE : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (s : ℕ) (β : ℝ) {K : ℕ} (dom : Fin K → Domain) :
    let w : Equiv.Perm (Fin K) → List Domain := fun σ => List.ofFn fun r => dom (σ r)
    let φ : Fin K → ℝ := fun i => @inner ℝ Θ _ gE (P₀ (g (dom i)))
    let c₀ : ℝ := -(adamWWarmCoeff s β K) * @inner ℝ Θ _ gE (P₀ m₀)
    let Q : Equiv.Perm (Fin K) → ℝ := fun σ =>
      @inner ℝ Θ _ gE
        (frozenPSecondCoeff (P₀ : Θ →ₗ[ℝ] Θ) g (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β m₀ (w σ))
    let readout : ℝ → Equiv.Perm (Fin K) → ℝ := fun η σ =>
      @inner ℝ Θ _ gE
        (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η (w σ) m₀ θ₀ - θ₀)
    ∃ R : ℝ → Equiv.Perm (Fin K) → ℝ,
      (∀ η σ, readout η σ =
        η * (c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ) +
          η ^ 2 * Q σ + η ^ 3 * R η σ) ∧
      (∃ η₀ > 0, ∃ C_R ≥ 0, ∀ η, |η| ≤ η₀ → ∀ σ, |R η σ| ≤ C_R) := by
  intro w φ c₀ Q readout
  let remVec : ℝ → Equiv.Perm (Fin K) → Θ := fun η σ =>
    frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η (w σ) m₀ θ₀ -
      (θ₀ + η • frozenPFirstCoeff (P₀ : Θ →ₗ[ℝ] Θ) g s β m₀ (w σ) +
        (η ^ 2) • frozenPSecondCoeff (P₀ : Θ →ₗ[ℝ] Θ) g (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β m₀
          (w σ))
  let R : ℝ → Equiv.Perm (Fin K) → ℝ := fun η σ =>
    if η = 0 then 0 else (@inner ℝ Θ _ gE (remVec η σ)) / η ^ 3
  refine ⟨R, ?_, ?_⟩
  · intro η σ
    have hc1 : @inner ℝ Θ _ gE (frozenPFirstCoeff (P₀ : Θ →ₗ[ℝ] Θ) g s β m₀ (w σ)) =
        c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ := by
      rw [frozenPFirstCoeff_def, inner_sub_right, neg_smul, inner_neg_right, inner_smul_right,
        inner_sum, permLinearStat_def]
      simp only [ContinuousLinearMap.coe_coe]
      have hlen : (w σ).length = K := List.length_ofFn
      have h1 : -((adamWWarmCoeff s β (w σ).length) * @inner ℝ Θ _ gE (P₀ m₀)) = c₀ := by
        dsimp [c₀]; rw [hlen]; simp [neg_mul]
      have h2 : ∑ r : Fin (w σ).length,
            @inner ℝ Θ _ gE ((adamWKernel s β r.1 (w σ).length) • (P₀ (g (w σ)[r]))) =
          ∑ r : Fin K, adamWKernel s β r.1 K * φ (σ r) := by
        refine Fintype.sum_equiv (finCongr hlen) _ _ fun r => ?_
        rw [inner_smul_right]
        congr 1
        · simp only [finCongr_apply, Fin.val_cast, hlen]
        · simp [w, φ]; rfl
      rw [h1, h2]
    by_cases hη : η = 0
    · subst hη
      have h0 := frozenPLiveStep_zero (P₀ : Θ →ₗ[ℝ] Θ) gLive β (w σ) s m₀ θ₀
      simp [readout, R, h0]
    · have hpow : η ^ 3 ≠ 0 := pow_ne_zero 3 hη
      have hrem : η ^ 3 * R η σ = @inner ℝ Θ _ gE (remVec η σ) := by
        dsimp [R]
        simp only [hη, ↓reduceIte, mul_div_cancel₀ _ hpow]
      have hid : frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η (w σ) m₀ θ₀ - θ₀ =
          η • frozenPFirstCoeff (P₀ : Θ →ₗ[ℝ] Θ) g s β m₀ (w σ) +
            (η ^ 2) • frozenPSecondCoeff (P₀ : Θ →ₗ[ℝ] Θ) g (fun D => (H D : Θ →ₗ[ℝ] Θ))
              s β m₀ (w σ) +
            remVec η σ := by
        dsimp [remVec]; abel
      dsimp [readout]
      rw [hid, inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hc1, ← hrem]
  · have hrem_σ : ∀ σ : Equiv.Perm (Fin K), ∃ C ≥ 0, ∀ᶠ η in nhds (0 : ℝ),
        ‖remVec η σ‖ ≤ C * |η| ^ 3 := fun σ => by
      have hexp := frozenP_second_order_expansion P₀ g H gLive θ₀ m₀ hδR hCR hTaylor s β (w σ)
      rcases Asymptotics.isBigO_iff.mp hexp with ⟨C, hC⟩
      refine ⟨max C 0, le_max_right _ _, ?_⟩
      filter_upwards [hC] with η hη
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg η) 3)] at hη
      exact le_trans hη (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (abs_nonneg η) 3))
    choose C hC_nn hC_ev using hrem_σ
    rcases Metric.mem_nhds_iff.mp (eventually_all.mpr hC_ev) with ⟨ε, hε_pos, hε_ball⟩
    let η₀ : ℝ := ε / 2
    let C_R : ℝ := ‖gE‖ * ∑ σ : Equiv.Perm (Fin K), C σ
    have hCR_nn : 0 ≤ C_R :=
      mul_nonneg (norm_nonneg gE) (Finset.sum_nonneg fun σ _ => hC_nn σ)
    refine ⟨η₀, half_pos hε_pos, C_R, hCR_nn, fun η hη σ => ?_⟩
    by_cases h0 : η = 0
    · simp [R, h0, hCR_nn]
    · have hmem : η ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero]
        exact lt_of_le_of_lt hη (half_lt_self hε_pos)
      have hbd := hε_ball hmem σ
      have hC_le : C σ ≤ ∑ τ : Equiv.Perm (Fin K), C τ :=
        Finset.single_le_sum (fun τ _ => hC_nn τ) (Finset.mem_univ σ)
      have hη3_pos : 0 < |η| ^ 3 := pow_pos (abs_pos.mpr h0) 3
      dsimp [R]
      simp only [h0, ↓reduceIte, abs_div, abs_pow]
      calc |@inner ℝ Θ _ gE (remVec η σ)| / |η| ^ 3
          ≤ (‖gE‖ * ‖remVec η σ‖) / |η| ^ 3 :=
            div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) hη3_pos.le
        _ ≤ (‖gE‖ * (C σ * |η| ^ 3)) / |η| ^ 3 := by gcongr
        _ = ‖gE‖ * C σ := by
            rw [← mul_assoc, mul_div_cancel_right₀ _ hη3_pos.ne']
        _ ≤ C_R := mul_le_mul_of_nonneg_left hC_le (norm_nonneg gE)

/-- **Trajectory-grounded asymptotic order-variance expansion** (`thm:variance-floor`,
`eq:variance-floor`): Wiring `frozenP_second_order_expansion` directly into
`orderFluctuation_variance_expansion`, the live frozen-preconditioner AdamW trajectory readout
`\langle g_E, \theta_K(\sigma) \rangle` satisfies
`\mathrm{Var}_\sigma = \eta^2 \frac{K}{K - 1} \sigma_\phi^2 V_K + 2 \eta^3 \mathrm{Cov}(L, Q) +`
`O(\eta^4)` near `\eta = 0`. -/
theorem frozenPLiveStep_variance_expansion {Domain Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (P₀ : Θ →L[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ) (gLive : Domain → Θ → Θ)
    (θ₀ m₀ gE : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (s : ℕ) (β : ℝ) {K : ℕ} (hK : 2 ≤ K) (dom : Fin K → Domain) :
    let m : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
    let μ := uniformPermMeasure K
    let φ : Fin K → ℝ := fun i => @inner ℝ Θ _ gE (P₀ (g (dom i)))
    let c₀ : ℝ := -(adamWWarmCoeff s β K) * @inner ℝ Θ _ gE (P₀ m₀)
    let L : Equiv.Perm (Fin K) → ℝ :=
      fun σ => c₀ - permLinearStat K (fun r => adamWKernel s β r.1 K) φ σ
    let Q : Equiv.Perm (Fin K) → ℝ := fun σ =>
      @inner ℝ Θ _ gE
        (frozenPSecondCoeff (P₀ : Θ →ₗ[ℝ] Θ) g (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β m₀
          (List.ofFn fun r => dom (σ r)))
    let readout : ℝ → Equiv.Perm (Fin K) → ℝ := fun η σ =>
      @inner ℝ Θ _ gE
        (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η (List.ofFn fun r => dom (σ r)) m₀ θ₀)
    (fun η : ℝ =>
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ -
        (η ^ 2 * ((K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * kernelContrastFactor s β K) +
          2 * η ^ 3 * @ProbabilityTheory.covariance (Equiv.Perm (Fin K)) m L Q μ)) =O[nhds 0]
      fun η : ℝ => η ^ 4 := by
  intro m μ φ c₀ L Q readout
  rcases frozenPLiveStep_readout_decomp P₀ g H gLive θ₀ m₀ gE hδR hCR hTaylor s β dom with
    ⟨R, hread, hR⟩
  have hsub := orderFluctuation_variance_expansion hK β c₀ φ Q R
    (fun η σ => @inner ℝ Θ _ gE
      (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η
        (List.ofFn fun r => dom (σ r)) m₀ θ₀ - θ₀))
    hread hR
  have hvar : ∀ η : ℝ,
      @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m (readout η) μ =
        @ProbabilityTheory.variance (Equiv.Perm (Fin K)) m
          (fun σ => @inner ℝ Θ _ gE
            (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η
              (List.ofFn fun r => dom (σ r)) m₀ θ₀ - θ₀)) μ := by
    intro η
    let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
    have _ : IsProbabilityMeasure μ := uniformPermMeasure_isProbabilityMeasure K
    have hmeas : Measurable (fun σ : Equiv.Perm (Fin K) => @inner ℝ Θ _ gE
        (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η
          (List.ofFn fun r => dom (σ r)) m₀ θ₀ - θ₀)) := fun _ _ => trivial
    have hadd : readout η = fun σ => @inner ℝ Θ _ gE θ₀ +
        @inner ℝ Θ _ gE (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η
          (List.ofFn fun r => dom (σ r)) m₀ θ₀ - θ₀) := by
      ext σ; dsimp [readout]; rw [inner_sub_right]; ring
    change Var[readout η; μ] = Var[_; μ]
    rw [hadd]
    exact variance_const_add hmeas.aestronglyMeasurable (@inner ℝ Θ _ gE θ₀)
  simpa only [hvar] using hsub

/-- **Trajectory-grounded asymptotic order-variance floor** (`thm:variance-floor`,
`app:floor-scope`): For `2 \le K`, `0 < \beta < 1`, local quadratic gradient Taylor regularity,
and non-degenerate first-order projected potentials `0 < \sigma_\phi^2`, the permutation
variance of `frozenPLiveStep` satisfies
`\mathrm{Var}_\sigma[\langle g_E, \theta_K(\sigma) \rangle] \ge (1 - \gamma) \eta^2 \mathcal{A}_K`
for all sufficiently small `\eta` around `0`. -/
theorem frozenPLiveStep_variance_asymptotic_floor {Domain Θ : Type*}
    [NormedAddCommGroup Θ] [InnerProductSpace ℝ Θ]
    (P₀ : Θ →L[ℝ] Θ) (g : Domain → Θ) (H : Domain → Θ →L[ℝ] Θ) (gLive : Domain → Θ → Θ)
    (θ₀ m₀ gE : Θ) {δR CR : ℝ} (hδR : 0 < δR) (hCR : 0 ≤ CR)
    (hTaylor : ∀ D h, ‖h‖ ≤ δR → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ CR * ‖h‖ ^ 2)
    (s : ℕ) {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) {K : ℕ} (hK : 2 ≤ K) (dom : Fin K → Domain)
    (hφ : 0 < finitePopVar K (fun i => @inner ℝ Θ _ gE (P₀ (g (dom i)))))
    {γ : ℝ} (hγ : 0 < γ) :
    let φ : Fin K → ℝ := fun i => @inner ℝ Θ _ gE (P₀ (g (dom i)))
    let A_K : ℝ := (K : ℝ) / ((K : ℝ) - 1) * finitePopVar K φ * kernelContrastFactor s β K
    ∀ᶠ η in nhds (0 : ℝ),
      (1 - γ) * (η ^ 2 * A_K) ≤
        @ProbabilityTheory.variance (Equiv.Perm (Fin K)) ⊤
          (fun σ => @inner ℝ Θ _ gE
            (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η
              (List.ofFn fun r => dom (σ r)) m₀ θ₀))
          (uniformPermMeasure K) := by
  intro φ A_K
  let c₀ : ℝ := -(adamWWarmCoeff s β K) * @inner ℝ Θ _ gE (P₀ m₀)
  let Q : Equiv.Perm (Fin K) → ℝ := fun σ =>
    @inner ℝ Θ _ gE
      (frozenPSecondCoeff (P₀ : Θ →ₗ[ℝ] Θ) g (fun D => (H D : Θ →ₗ[ℝ] Θ)) s β m₀
        (List.ofFn fun r => dom (σ r)))
  let readoutSub : ℝ → Equiv.Perm (Fin K) → ℝ := fun η σ =>
    @inner ℝ Θ _ gE
      (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η
        (List.ofFn fun r => dom (σ r)) m₀ θ₀ - θ₀)
  rcases frozenPLiveStep_readout_decomp P₀ g H gLive θ₀ m₀ gE hδR hCR hTaylor s β dom with
    ⟨R, hread, hR⟩
  have hfloor := orderFluctuation_variance_asymptotic_floor hK hβ0 hβ1 c₀ φ hφ Q R
    readoutSub hread hR hγ
  filter_upwards [hfloor] with η hη
  let _ : MeasurableSpace (Equiv.Perm (Fin K)) := ⊤
  let μ := uniformPermMeasure K
  have _ : IsProbabilityMeasure μ := uniformPermMeasure_isProbabilityMeasure K
  have hmeas : Measurable (readoutSub η) := fun _ _ => trivial
  have hadd : (fun σ : Equiv.Perm (Fin K) => @inner ℝ Θ _ gE
      (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η
        (List.ofFn fun r => dom (σ r)) m₀ θ₀)) =
      fun σ => @inner ℝ Θ _ gE θ₀ + readoutSub η σ := by
    ext σ; dsimp [readoutSub]; rw [inner_sub_right]; ring
  change (1 - γ) * (η ^ 2 * A_K) ≤ Var[fun σ => @inner ℝ Θ _ gE
    (frozenPLiveStep (P₀ : Θ →ₗ[ℝ] Θ) gLive β s η
      (List.ofFn fun r => dom (σ r)) m₀ θ₀); μ]
  rw [hadd, variance_const_add hmeas.aestronglyMeasurable (@inner ℝ Θ _ gE θ₀)]
  exact hη

/-- **Non-vacuous trajectory-grounded variance floor witness** (`EuclideanSpace ℝ (Fin 2)`,
`K = 2`, `\beta = 1/2`, nonlinear `gLive`, `C_R = 1`, `\delta_R = 1`): Certifies joint
satisfiability of `frozenPLiveStep_variance_asymptotic_floor` with strictly positive leading
coefficient `A_2 > 0`. -/
theorem frozenPLiveStep_variance_floor_nonvacuous :
    let P₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))
    let g : Bool → EuclideanSpace ℝ (Fin 2) := fun b => if b then !₂[1, 0] else !₂[0, 1]
    let Hlin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
      { toFun := fun x => !₂[2 * x 0, x 1]
        map_add' := fun x y => by
          ext i
          fin_cases i
          · simp; ring
          · simp
        map_smul' := fun c x => by
          ext i
          fin_cases i
          · simp; ring
          · simp }
    let H : Bool → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun _ => LinearMap.toContinuousLinearMap Hlin
    let gLive : Bool → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun b θ => g b + !₂[2 * θ 0 + θ 0 ^ 2, θ 1 + θ 1 ^ 2]
    let θ₀ : EuclideanSpace ℝ (Fin 2) := 0
    let m₀ : EuclideanSpace ℝ (Fin 2) := 0
    let gE : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
    let dom : Fin 2 → Bool := fun i => i = 0
    let φ : Fin 2 → ℝ := fun i => @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ gE (P₀ (g (dom i)))
    let A_2 : ℝ := (2 : ℝ) / ((2 : ℝ) - 1) * finitePopVar 2 φ * kernelContrastFactor 0 (1 / 2) 2
    (∀ D h, ‖h‖ ≤ (1 : ℝ) → ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ 1 * ‖h‖ ^ 2) ∧
      0 < A_2 ∧
      ∀ᶠ η in nhds (0 : ℝ),
        (1 - (1 / 2 : ℝ)) * (η ^ 2 * A_2) ≤
          @ProbabilityTheory.variance (Equiv.Perm (Fin 2)) ⊤
            (fun σ => @inner ℝ (EuclideanSpace ℝ (Fin 2)) _ gE
              (frozenPLiveStep (P₀ : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
                gLive (1 / 2) 0 η (List.ofFn fun r => dom (σ r)) m₀ θ₀))
            (uniformPermMeasure 2) := by
  intro P₀ g Hlin H gLive θ₀ m₀ gE dom φ A_2
  have hTaylor : ∀ D h, ‖h‖ ≤ (1 : ℝ) →
      ‖gLive D (θ₀ + h) - (g D + H D h)‖ ≤ 1 * ‖h‖ ^ 2 := by
    intro D h _
    have hdiff : gLive D (θ₀ + h) - (g D + H D h) = !₂[h 0 ^ 2, h 1 ^ 2] := by
      ext i; fin_cases i <;>
        simp [gLive, θ₀, H, Hlin, LinearMap.toContinuousLinearMap]
    rw [hdiff, one_mul, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq,
      Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _)]
    refine Real.sqrt_le_left (Finset.sum_nonneg fun i _ => sq_nonneg _) |>.mpr ?_
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (h 0), sq_nonneg (h 1)]
  have hφ_pos : 0 < finitePopVar 2 φ := by
    have h0 : φ 0 = 1 := by
      simp [φ, dom, g, P₀, gE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
    have h1 : φ 1 = 0 := by
      simp [φ, dom, g, P₀, gE, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
        Fin.sum_univ_two]
    have hmean : finitePopMean 2 φ = 1 / 2 := by
      rw [finitePopMean_def, Fin.sum_univ_two, h0, h1]; norm_num
    rw [finitePopVar_def, hmean, Fin.sum_univ_two, h0, h1]; norm_num
  have hV_pos : 0 < kernelContrastFactor 0 (1 / 2) 2 :=
    adamW_kernelContrast_pos (by norm_num) (by norm_num) le_rfl
  have hA_pos : 0 < A_2 := by
    dsimp [A_2]
    exact mul_pos (mul_pos (by norm_num) hφ_pos) hV_pos
  exact ⟨hTaylor, hA_pos, frozenPLiveStep_variance_asymptotic_floor P₀ g H gLive θ₀ m₀ gE
    one_pos zero_le_one hTaylor 0 (by norm_num) (by norm_num) le_rfl dom hφ_pos (by norm_num)⟩

end Papers.arxiv_2606_29554
