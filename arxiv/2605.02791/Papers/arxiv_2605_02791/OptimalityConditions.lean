module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Scagliotti, Thomas M. Surowiec,
   "Risk-Averse Ensemble Control for Control-Affine Systems", arXiv:2605.02791,
   https://arxiv.org/abs/2605.02791v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_02791.AdjointState

/-!
# Dual First-Order Optimality Conditions (Theorem 6.2) and PMP Connection

This module formalizes the dual first-order optimality system of Section 6 (`sec:foopt`,
`main.tex:1170-1313`) of `arXiv:2605.02791`:
* **Multiplier primal optimality condition** (`eq:primal-opt-nosup`, `main.tex:1171-1173`) and
  coupled variational inequality (`eq:proof_vi`, `main.tex:1205`) for convex admissible sets
  $\mathcal{U}$;
* **Banach-space adjoint state** $P^\star \in BV([0, T], L^{p_1'}_\mu(\Theta, \mathbb{R}^n))$ and
  expected-value dual multiplier $\lambda^\star \in L^{q'}([0, T], \mathbb{R}^k)$ (`eq:dual_lambda`)
  with Fubini pairing (`main.tex:1239`);
* **Theorem 6.2 (Dual First-Order Optimality Conditions)** (`thm:dfoop`, `eq:dual_gen_eq`–
  `eq:dual_lambda`, `main.tex:1179-1247`);
* **Remark `rmk:pmp_connection`** (`main.tex:1292-1313`): parameter-dependent and ensemble
  Hamiltonians, Hamiltonian gradient identities, and explicit box-projection formula for quadratic
  control cost $f(t, u) = \frac{1}{2}|u|^2$.

All results are proved under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_02791

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal InnerProductSpace ContDiff

private lemma integrable_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_real {α ι : Type*} [MeasurableSpace α] {μ : Measure α}
    (s : Finset ι) (f : ι → α → ℝ) (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    have hsum : Integrable (fun x ↦ ∑ i ∈ s, f i x) μ :=
      integrable_finset_sum_real s f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    rw [integral_add (hf a (Finset.mem_insert_self a s)) hsum,
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

/-! ### Part 1: Multiplier Primal Optimality (`eq:primal-opt-nosup`) for Convex $\mathcal{U}$ -/

section MultiplierOptimality

variable {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}

private theorem sub_mem_posTangentConeAt_of_convex {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} (hU : Convex ℝ U) {uStar u : E}
    (huStar : uStar ∈ U) (hu : u ∈ U) :
    u - uStar ∈ posTangentConeAt U uStar := by
  rw [mem_posTangentConeAt_iff_seq huStar]
  refine ⟨fun _ ↦ u - uStar, fun m ↦ 1 / ((m : ℝ) + 1), tendsto_const_nhds,
    fun m ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, fun m ↦ ?_⟩
  set τ : ℝ := 1 / ((m : ℝ) + 1)
  have hτ0 : 0 ≤ τ := by positivity
  have hτ1 : τ ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) (by positivity)
  have heq : uStar + τ • (u - uStar) = (1 - τ) • uStar + τ • u := by
    rw [smul_sub, sub_smul, one_smul]; abel
  rw [heq]
  exact hU huStar hu (sub_nonneg.mpr hτ1) hτ0 (sub_add_cancel 1 τ)

/-- Coupled dual multipliers $(\vartheta^\star, \eta^\star) \in \partial \mathcal{R}(\mathcal{J}_{
u^\star}) \times \partial \rho(u^\star)$ satisfying the variational inequality (`eq:proof_vi`,
`main.tex:1205`) for any convex admissible set $\mathcal{U}$ and minimizer $u^\star \in
\mathcal{U}$. -/
theorem exists_dual_multipliers_of_isMinOn {T q α : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p₀ p₁ : ℝ}
    (hT : 0 < T) (hq : 1 < q) (hα : 0 < α)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal (conjugateExp q))]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R)
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f)
    {U : Set (ControlLp T k q)} (hU : Convex ℝ U) {uStar : ControlLp T k q} (huStar : uStar ∈ U)
    (hmin : ∀ u ∈ U,
      ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α uStar ≤
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α u) :
    ∃ (ϑStar : Lp ℝ ⊤ μ) (ηStar : ControlDualLp T k q),
      ϑStar ∈ riskSubdifferential μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a uStar) ∧
      ηStar ∈ runningCostSubdifferential T hq f uStar ∧
      (∀ u ∈ U,
        0 ≤ ∫ θ, ϑStar θ *
            trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
              F hF hFs hx₀ a uStar (u - uStar) θ ∂μ +
          α * ∫ t, ⟪(u - uStar) t, ηStar t⟫_ℝ ∂timeMeasure T) ∧
      (∀ δu ∈ posTangentConeAt U uStar,
        0 ≤ ∫ θ, ϑStar θ *
            trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
              F hF hFs hx₀ a uStar δu θ ∂μ +
          α * ∫ t, ⟪δu t, ηStar t⟫_ℝ ∂timeMeasure T) := by
  set J := fun w : ControlLp T k q ↦ trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a w
  set DJ := trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
    F hF hFs hx₀ a uStar
  set R₀ := riskReal R
  set ρ := runningCost T q f
  set Φ₀ : ℝ := R₀ (J uStar) + α * ρ uStar
  have hR₀_conv : ConvexOn ℝ univ R₀ := convexOn_riskReal hR
  have hR₀_cont : Continuous R₀ := continuous_riskReal hR
  have hρ_conv : ConvexOn ℝ univ ρ := convexOn_runningCost hf
  have hρ_cont : Continuous ρ := continuous_runningCost hf
  have hlin_min : ∀ u ∈ U, Φ₀ ≤ R₀ (J uStar + DJ (u - uStar)) + α * ρ u := by
    intro u hu
    have htan : u - uStar ∈ posTangentConeAt U uStar :=
      sub_mem_posTangentConeAt_of_convex hU huStar hu
    have hp := primal_first_order_optimality hT hq hF hFs hx₀ ha hR hf huStar hmin htan
    rw [← directionalDeriv_riskReal_eq_sSup hR (J uStar) (DJ (u - uStar))] at hp
    have h1 := directionalDeriv_le_sub hR₀_conv (J uStar) (DJ (u - uStar))
    have h2 := directionalDeriv_le_sub hρ_conv uStar (u - uStar)
    rw [add_sub_cancel] at h2
    dsimp only [Φ₀]
    nlinarith
  let A : Set (Lp ℝ 1 μ × ControlLp T k q × ℝ) := {p | R₀ p.1 + α * ρ p.2.1 < p.2.2}
  let B : Set (Lp ℝ 1 μ × ControlLp T k q × ℝ) :=
    {p | ∃ u ∈ U, p = (J uStar + DJ (u - uStar), u, Φ₀)}
  have hA_open : IsOpen A :=
    isOpen_lt ((hR₀_cont.comp continuous_fst).add
      (continuous_const.mul (hρ_cont.comp (continuous_fst.comp continuous_snd))))
      (continuous_snd.comp continuous_snd)
  have hA_conv : Convex ℝ A := by
    intro p₁ hp₁ p₂ hp₂ s t hs ht hst
    change R₀ (s • p₁.1 + t • p₂.1) + α * ρ (s • p₁.2.1 + t • p₂.2.1) < s * p₁.2.2 + t * p₂.2.2
    have h1 := hR₀_conv.2 (mem_univ p₁.1) (mem_univ p₂.1) hs ht hst
    have h2 := hρ_conv.2 (mem_univ p₁.2.1) (mem_univ p₂.2.1) hs ht hst
    rw [smul_eq_mul, smul_eq_mul] at h1 h2
    have hsum : R₀ (s • p₁.1 + t • p₂.1) + α * ρ (s • p₁.2.1 + t • p₂.2.1) ≤
        s * (R₀ p₁.1 + α * ρ p₁.2.1) + t * (R₀ p₂.1 + α * ρ p₂.2.1) := by nlinarith
    rcases hs.eq_or_lt with rfl | hs'
    · have ht1 : t = 1 := by linarith
      subst ht1; simp only [zero_mul, zero_add, one_mul] at hsum ⊢
      exact hsum.trans_lt hp₂
    · exact hsum.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hp₁ hs')
        (mul_le_mul_of_nonneg_left hp₂.le ht))
  have hB_conv : Convex ℝ B := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ s t hs ht hst
    refine ⟨s • u₁ + t • u₂, hU hu₁ hu₂ hs ht hst, ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · change s • (J uStar + DJ (u₁ - uStar)) + t • (J uStar + DJ (u₂ - uStar)) =
        J uStar + DJ (s • u₁ + t • u₂ - uStar)
      have hcomb : s • u₁ + t • u₂ - uStar = s • (u₁ - uStar) + t • (u₂ - uStar) := by
        rw [smul_sub, smul_sub]
        have hst' : s • uStar + t • uStar = uStar := by rw [← add_smul, hst, one_smul]
        calc s • u₁ + t • u₂ - uStar
          _ = s • u₁ + t • u₂ - (s • uStar + t • uStar) := by rw [hst']
          _ = s • u₁ - s • uStar + (t • u₂ - t • uStar) := by abel
      rw [hcomb, map_add, map_smul, map_smul, smul_add, smul_add]
      have hJ : s • J uStar + t • J uStar = J uStar := by rw [← add_smul, hst, one_smul]
      calc s • J uStar + s • DJ (u₁ - uStar) + (t • J uStar + t • DJ (u₂ - uStar))
        _ = (s • J uStar + t • J uStar) + (s • DJ (u₁ - uStar) + t • DJ (u₂ - uStar)) := by abel
        _ = J uStar + (s • DJ (u₁ - uStar) + t • DJ (u₂ - uStar)) := by rw [hJ]
    · change s * Φ₀ + t * Φ₀ = Φ₀
      rw [← add_mul, hst, one_mul]
  have hdisj : Disjoint A B := by
    rw [Set.disjoint_left]
    rintro p hpA ⟨u, huU, rfl⟩
    exact (hlin_min u huU).not_gt hpA
  obtain ⟨Λ, aSep, hΛA, hΛB⟩ := geometric_hahn_banach_open hA_conv hA_open hB_conv hdisj
  let inW : Lp ℝ 1 μ →L[ℝ] Lp ℝ 1 μ × ControlLp T k q × ℝ :=
    ContinuousLinearMap.inl ℝ (Lp ℝ 1 μ) (ControlLp T k q × ℝ)
  let inU : ControlLp T k q →L[ℝ] Lp ℝ 1 μ × ControlLp T k q × ℝ :=
    (ContinuousLinearMap.inr ℝ (Lp ℝ 1 μ) (ControlLp T k q × ℝ)).comp
      (ContinuousLinearMap.inl ℝ (ControlLp T k q) ℝ)
  let L_W : StrongDual ℝ (Lp ℝ 1 μ) := Λ.comp inW
  let L_u : StrongDual ℝ (ControlLp T k q) := Λ.comp inU
  let c : ℝ := Λ (0, 0, 1)
  have hΛ_eq (W : Lp ℝ 1 μ) (u : ControlLp T k q) (r : ℝ) :
      Λ (W, u, r) = L_W W + L_u u + c * r := by
    have hsplit : (W, u, r) =
        inW W + inU u + r • ((0 : Lp ℝ 1 μ), (0 : ControlLp T k q), (1 : ℝ)) := by
      ext1
      · simp [inW, inU]
      · ext1 <;> simp [inW, inU]
    conv_lhs => rw [hsplit]
    rw [map_add, map_add, map_smul, smul_eq_mul, mul_comm]; rfl
  have hB0 : (J uStar, uStar, Φ₀) ∈ B :=
    ⟨uStar, huStar, by simp only [sub_self, map_zero, add_zero]⟩
  have hA1 : (J uStar, uStar, Φ₀ + 1) ∈ A := by
    change R₀ (J uStar) + α * ρ uStar < Φ₀ + 1; dsimp only [Φ₀]; linarith
  have hc_neg : c < 0 := by
    have h1 := hΛA _ hA1
    have h2 := hΛB _ hB0
    rw [hΛ_eq] at h1 h2
    linarith
  have hneg : 0 < -c := by linarith
  let L_W' : StrongDual ℝ (Lp ℝ 1 μ) := (-c)⁻¹ • L_W
  let L_u' : StrongDual ℝ (ControlLp T k q) := (α * (-c))⁻¹ • L_u
  let ϑStar : Lp ℝ ⊤ μ := (Lp.dualOneEquiv ℝ μ).symm L_W'
  let ηStar : ControlDualLp T k q := strongDualToControlDual T hq L_u'
  have hA_le (W : Lp ℝ 1 μ) (u : ControlLp T k q) :
      L_W W + L_u u + c * (R₀ W + α * ρ u) ≤ aSep := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : (W, u, R₀ W + α * ρ u + ε / (-c)) ∈ A := by
      change R₀ W + α * ρ u < R₀ W + α * ρ u + ε / (-c)
      linarith [div_pos hε hneg]
    have h1 := hΛA _ hmem
    rw [hΛ_eq] at h1
    have hmul : c * (ε / (-c)) = -ε := by
      have hcne : c ≠ 0 := hc_neg.ne
      field_simp [hcne]
    linarith [mul_add c (R₀ W + α * ρ u) (ε / (-c))]
  have haSep_eq : aSep = L_W (J uStar) + L_u uStar + c * Φ₀ :=
    le_antisymm (by simpa only [hΛ_eq] using hΛB _ hB0) (hA_le (J uStar) uStar)
  have hϑ_mem : ϑStar ∈ riskSubdifferential μ R (J uStar) := by
    rw [mem_riskSubdifferential_iff]
    refine ⟨(riskMeasureAssumptions_iff.mp hR).1 (J uStar),
      (riskMeasure_lt_top hR (J uStar)).ne, fun W ↦ ?_⟩
    rw [Lp.integral_dualOneEquiv_symm_mul, ← coe_riskReal hR (J uStar), ← coe_riskReal hR W,
      ← EReal.coe_add, EReal.coe_le_coe_iff]
    have h1 := hA_le W uStar
    rw [haSep_eq] at h1
    have h2 : L_W (W - J uStar) ≤ (-c) * (R₀ W - R₀ (J uStar)) := by
      rw [map_sub]; dsimp only [Φ₀] at h1; linarith
    have h3 : L_W' (W - J uStar) ≤ R₀ W - R₀ (J uStar) := by
      change (-c)⁻¹ * L_W (W - J uStar) ≤ R₀ W - R₀ (J uStar)
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hneg.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hneg.ne', one_mul] at this
    linarith
  have hη_mem : ηStar ∈ runningCostSubdifferential T hq f uStar := by
    rw [mem_runningCostSubdifferential_iff hq]
    intro u
    rw [integral_inner_strongDualToControlDual hq L_u' (u - uStar)]
    have h1 := hA_le (J uStar) u
    rw [haSep_eq] at h1
    have h2 : L_u (u - uStar) ≤ (α * (-c)) * (ρ u - ρ uStar) := by
      rw [map_sub]; dsimp only [Φ₀] at h1; linarith
    have h3 : L_u' (u - uStar) ≤ ρ u - ρ uStar := by
      change (α * (-c))⁻¹ * L_u (u - uStar) ≤ ρ u - ρ uStar
      have hαc : 0 < α * (-c) := mul_pos hα hneg
      have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hαc.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hαc.ne', one_mul] at this
    linarith
  have hvi_U : ∀ u ∈ U,
      0 ≤ ∫ θ, ϑStar θ * DJ (u - uStar) θ ∂μ +
        α * ∫ t, ⟪(u - uStar) t, ηStar t⟫_ℝ ∂timeMeasure T := by
    intro u hu
    rw [Lp.integral_dualOneEquiv_symm_mul, integral_inner_strongDualToControlDual hq L_u']
    have h1 := hΛB _ ⟨u, hu, rfl⟩
    rw [hΛ_eq, haSep_eq, map_add] at h1
    have h2 : 0 ≤ L_W (DJ (u - uStar)) + L_u (u - uStar) := by
      rw [map_sub L_u]; linarith
    have h3 : L_W' (DJ (u - uStar)) + α * L_u' (u - uStar) =
        (-c)⁻¹ * (L_W (DJ (u - uStar)) + L_u (u - uStar)) := by
      change (-c)⁻¹ * L_W (DJ (u - uStar)) + α * ((α * (-c))⁻¹ * L_u (u - uStar)) = _
      field_simp [hα.ne', hneg.ne']
      ring
    rw [h3]
    exact mul_nonneg (inv_nonneg.mpr hneg.le) h2
  have hvi_tan : ∀ δu ∈ posTangentConeAt U uStar,
      0 ≤ ∫ θ, ϑStar θ * DJ δu θ ∂μ + α * ∫ t, ⟪δu t, ηStar t⟫_ℝ ∂timeMeasure T := by
    intro δu hδu
    obtain ⟨dSeq, τSeq, hd_tend, hτ_pos, _, hmem⟩ :=
      (mem_posTangentConeAt_iff_seq huStar).mp hδu
    have hfun : Continuous (fun d : ControlLp T k q ↦ L_W' (DJ d) + α * L_u' d) :=
      (L_W'.continuous.comp DJ.continuous).add (continuous_const.mul L_u'.continuous)
    rw [Lp.integral_dualOneEquiv_symm_mul, integral_inner_strongDualToControlDual hq L_u']
    refine ge_of_tendsto ((hfun.tendsto δu).comp hd_tend) (Eventually.of_forall fun m ↦ ?_)
    have hm := hvi_U (uStar + τSeq m • dSeq m) (hmem m)
    rw [Lp.integral_dualOneEquiv_symm_mul, integral_inner_strongDualToControlDual hq L_u',
      add_sub_cancel_left, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul] at hm
    have hfac : L_W' (DJ (dSeq m)) + α * L_u' (dSeq m) =
        (τSeq m)⁻¹ * (τSeq m * L_W' (DJ (dSeq m)) + α * (τSeq m * L_u' (dSeq m))) := by
      field_simp [(hτ_pos m).ne']
    change 0 ≤ L_W' (DJ (dSeq m)) + α * L_u' (dSeq m)
    rw [hfac]
    exact mul_nonneg (inv_nonneg.mpr (hτ_pos m).le) hm
  exact ⟨ϑStar, ηStar, hϑ_mem, hη_mem, hvi_U, hvi_tan⟩

/-- **Multiplier primal optimality condition** (`eq:primal-opt-nosup`, `main.tex:1171-1173`):
when $\mathcal{U}$ is convex, there exists a single risk subgradient
$\vartheta^\star \in \partial \mathcal{R}(\mathcal{J}_{u^\star})$ satisfying
$\mathbb{E}_\mu[\vartheta^\star D_u \mathcal{J}_{u^\star}[\delta u]] +
\alpha \rho'(u^\star; \delta u) \ge 0$ for all $\delta u \in T_{\mathcal{U}}(u^\star)$. -/
theorem primal_first_order_optimality_nosup {T q α : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p₀ p₁ : ℝ}
    (hT : 0 < T) (hq : 1 < q) (hα : 0 < α)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal (conjugateExp q))]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R)
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f)
    {U : Set (ControlLp T k q)} (hU : Convex ℝ U) {uStar : ControlLp T k q} (huStar : uStar ∈ U)
    (hmin : ∀ u ∈ U,
      ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α uStar ≤
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α u) :
    ∃ ϑStar ∈ riskSubdifferential μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a uStar),
      ∀ δu ∈ posTangentConeAt U uStar,
        0 ≤ ∫ θ, ϑStar θ *
            trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
              F hF hFs hx₀ a uStar δu θ ∂μ +
          α * directionalDeriv (runningCost T q f) uStar δu := by
  obtain ⟨ϑStar, ηStar, hϑ, hη, _, hvi⟩ :=
    exists_dual_multipliers_of_isMinOn hT hq hα hF hFs hx₀ ha hR hf hU huStar hmin
  refine ⟨ϑStar, hϑ, fun δu hδu ↦ ?_⟩
  have hη_le : ∫ t, ⟪δu t, ηStar t⟫_ℝ ∂timeMeasure T ≤
      directionalDeriv (runningCost T q f) uStar δu := by
    have hsub := (mem_runningCostSubdifferential_iff hq).mp hη
    refine ge_of_tendsto (tendsto_directionalDeriv_of_convexOn (convexOn_runningCost hf)
      uStar δu) ?_
    filter_upwards [self_mem_nhdsWithin] with τ (hτ : 0 < τ)
    have hineq := hsub (uStar + τ • δu)
    rw [add_sub_cancel_left] at hineq
    have hsmul : ∫ t, ⟪(τ • δu : ControlLp T k q) t, ηStar t⟫_ℝ ∂timeMeasure T =
        τ * ∫ t, ⟪δu t, ηStar t⟫_ℝ ∂timeMeasure T := by
      rw [← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_smul τ δu] with t ht
      rw [ht, Pi.smul_apply, real_inner_smul_left]
    rw [hsmul] at hineq
    rw [le_div_iff₀ hτ]
    linarith
  nlinarith [hvi δu hδu]

end MultiplierOptimality

/-! ### Part 3: Banach-Space Adjoint $P^\star \in BV([0, T], L^{p_1'}_\mu)$ and Multiplier
$\lambda^\star \in L^{q'}([0, T], \mathbb{R}^k)$ -/

section EnsembleAdjointAndLambda

variable {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}

/-- Banach-space adjoint state $P^\star : \mathbb{R} \to L^{p_1'}_\mu(\Theta, \mathbb{R}^n)$
representing $\theta \mapsto P_t^\star(\theta)$ (`main.tex:1180`). -/
def ensembleAdjoint (T : ℝ) (μ : Measure Θ) (ν : Measure ℝ) (p₁ : ℝ)
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k) (t : ℝ) :
    EnsembleLp Θ μ n (conjugateExp p₁) :=
  toLpOrZero (ENNReal.ofReal (conjugateExp p₁)) μ (fun θ ↦ pointwiseAdjoint T ν F x₀ a u θ t)

theorem ensembleAdjoint_def (T : ℝ) (μ : Measure Θ) (ν : Measure ℝ) (p₁ : ℝ)
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k) (t : ℝ) :
    ensembleAdjoint T μ ν p₁ F x₀ a u t =
      toLpOrZero (ENNReal.ofReal (conjugateExp p₁)) μ
        (fun θ ↦ pointwiseAdjoint T ν F x₀ a u θ t) := by rfl

private lemma memLp_pointwiseAdjoint_and_Bda {T q p₀ p₁ : ℝ} {μ : Measure Θ}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hq : 1 < q)
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) (u : ControlLp T k q) :
    ∃ (L C L' : ℝ) (Bda : Θ → ℝ),
      FieldAssumptionsWith F μ L C ∧ SmoothFieldAssumptionsWith F μ L' ∧
      (∀ θ, 0 ≤ Bda θ) ∧ MemLp Bda (ENNReal.ofReal (conjugateExp p₁)) μ ∧
      (∀ᵐ θ ∂μ, ∀ s ∈ Icc 0 T,
        ‖stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s)‖ ≤ Bda θ) ∧
      (∀ t : ℝ, MemLp (fun θ ↦ pointwiseAdjoint T ν F x₀ a u θ t)
        (ENNReal.ofReal (conjugateExp p₁)) μ) := by
  have hp₁2 : 2 < p₁ := (admissibleIntegrandAssumptions_iff.mp ha).2.1
  have hp₁_gt : 1 < p₁ := by linarith
  have hp₁₀ : p₁ ≤ p₀ := ha.p₁_le_p₀
  obtain ⟨L, C, hFLC⟩ := fieldAssumptions_iff.mp hF
  obtain ⟨L', hFsL'⟩ := smoothFieldAssumptions_iff.mp hFs
  have hL : 0 ≤ L := (fieldAssumptionsWith_iff.mp hFLC).1.le
  have hC : 0 ≤ C := (fieldAssumptionsWith_iff.mp hFLC).2.1.le
  obtain ⟨_, hx₀_mem⟩ := initialDataAssumption_iff.mp hx₀
  obtain ⟨C_der, g_der, g_bar_da, hC_der, hg_der0, hg_der_mem, hg_bar0, hg_bar_mem, hda_bnd⟩ :=
    ae_bound_stateGrad_admissibleIntegrand ha
  set U := controlCoordL1 T u; set E := Real.exp (L * U)
  have hU0 : 0 ≤ U := controlCoordL1_nonneg T u
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  let Bx θ := (‖x₀ θ‖ + C * U) * E
  let Bda θ := C_der * (Bx θ) ^ (p₁ - 1) + 2 * max (g_der θ) 0 * Bx θ + max (g_bar_da θ) 0
  have hBx_mem : MemLp Bx (ENNReal.ofReal p₁) μ :=
    ((hx₀_mem.norm.add (memLp_const (C * U))).mul_const E).mono_exponent
      (ENNReal.ofReal_le_ofReal hp₁₀)
  have hBx_nn : ∀ θ, 0 ≤ Bx θ := fun θ ↦ by dsimp only [Bx]; positivity
  have hBda_nn : ∀ θ, 0 ≤ Bda θ := fun θ ↦ by dsimp only [Bda]; positivity
  have hBx_p1m1 : MemLp (fun θ ↦ (Bx θ) ^ (p₁ - 1)) (ENNReal.ofReal (conjugateExp p₁)) μ := by
    have hmul : conjugateExp p₁ * (p₁ - 1) = p₁ := by
      rw [conjugateExp_apply]; field_simp [(by linarith : p₁ - 1 ≠ 0)]
    have hpos : 0 < p₁ - 1 := by linarith
    have hq'pos : 0 < conjugateExp p₁ := by
      rw [conjugateExp_apply]; exact div_pos (by linarith) (by linarith)
    have hnorm_eq : (fun θ ↦ (Bx θ) ^ (p₁ - 1)) = fun θ ↦ ‖Bx θ‖ ^ (p₁ - 1) :=
      funext fun θ ↦ by rw [Real.norm_of_nonneg (hBx_nn θ)]
    rw [memLp_iff, hnorm_eq, eLpNorm_norm_rpow Bx hBx_mem.aestronglyMeasurable hpos,
      ← ENNReal.ofReal_mul hq'pos.le, hmul]
    exact ENNReal.rpow_lt_top_of_nonneg hpos.le hBx_mem.eLpNorm_ne_top
  have hgBx : MemLp (fun θ ↦ max (g_der θ) 0 * Bx θ) (ENNReal.ofReal (conjugateExp p₁)) μ := by
    have _ : ENNReal.HolderTriple (ENNReal.ofReal p₁)
        (ENNReal.ofReal (p₁ / (p₁ - 2))) (ENNReal.ofReal (conjugateExp p₁)) := by
      constructor
      have h1 : 0 < p₁ / (p₁ - 2) := div_pos (by linarith) (by linarith)
      have h2 : 0 < p₁ := by linarith
      have h3 : 0 < conjugateExp p₁ := by
        rw [conjugateExp_apply]; exact div_pos (by linarith) (by linarith)
      rw [← ENNReal.ofReal_inv_of_pos h2, ← ENNReal.ofReal_inv_of_pos h1,
        ← ENNReal.ofReal_inv_of_pos h3,
        ← ENNReal.ofReal_add (inv_nonneg.mpr h2.le) (inv_nonneg.mpr h1.le)]
      congr 1; rw [conjugateExp_apply]
      have hp1ne : p₁ ≠ 0 := h2.ne'
      have hp2ne : p₁ - 2 ≠ 0 := by linarith
      have hp1m1 : p₁ - 1 ≠ 0 := by linarith
      field_simp [hp1ne, hp2ne, hp1m1]; ring
    have hg_pos : MemLp (fun θ ↦ max (g_der θ) 0) (ENNReal.ofReal (p₁ / (p₁ - 2))) μ :=
      hg_der_mem.ae_eq (hg_der0.mono fun θ h ↦ (max_eq_left h).symm)
    simpa only [mul_comm] using hBx_mem.fun_mul hg_pos (r := ENNReal.ofReal (conjugateExp p₁))
  have hgbar_pos : MemLp (fun θ ↦ max (g_bar_da θ) 0) (ENNReal.ofReal (conjugateExp p₁)) μ :=
    hg_bar_mem.ae_eq (hg_bar0.mono fun θ h ↦ (max_eq_left h).symm)
  have hBda_mem : MemLp Bda (ENNReal.ofReal (conjugateExp p₁)) μ :=
    ((hBx_p1m1.const_mul C_der).add (by simpa only [mul_assoc] using hgBx.const_mul 2)).add
      hgbar_pos
  have hBda_ae : ∀ᵐ θ ∂μ, ∀ s ∈ Icc 0 T,
      ‖stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s)‖ ≤ Bda θ := by
    filter_upwards [hda_bnd, hg_der0, hg_bar0, hFLC.ae_goodFieldParam] with θ hda hg0 hgb0 hθ s hsI
    have hX_le : ‖pointwiseTraj T F x₀ u θ s‖ ≤ Bx θ :=
      norm_pointwiseTraj_le hT x₀ hθ hq u hsI
    refine (hda s hsI _).trans ?_
    dsimp only [Bda]
    rw [max_eq_left hg0, max_eq_left hgb0]
    gcongr
  refine ⟨L, C, L', Bda, hFLC, hFsL', hBda_nn, hBda_mem, hBda_ae, fun t ↦ ?_⟩
  -- Measurability of `θ ↦ pointwiseAdjoint ... θ t` via joint integrability of `adjointForce`!
  have hforce_meas :
      ∀ s ∈ Icc 0 T, AEStronglyMeasurable (fun θ ↦ adjointForce T F x₀ a u θ s) μ := by
    intro s hsI
    have hM := measurable_fundMat_eval hT hF hFs hx₀_mem.aestronglyMeasurable hq u hsI
    have hda_m : AEStronglyMeasurable
        (fun θ ↦ stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ u θ s)) μ := by
      have hX_m := measurable_pointwiseTraj_eval hT hF hx₀_mem.aestronglyMeasurable hq u hsI
      have h_slice := (admissibleIntegrandAssumptions_iff.mp ha).2.2.2.2.2.2.2.1
      have h_cont := (admissibleIntegrandAssumptions_iff.mp ha).2.2.2.2.2.2.1
      -- Use `nemytskijGradSlice` whose `coeFn` equals `stateGrad (a s · θ) (X s θ)` a.e.!
      have hX_mem : MemLp (fun θ ↦ pointwiseTraj T F x₀ u θ s) (ENNReal.ofReal p₁) μ :=
        hBx_mem.mono' hX_m (hFLC.ae_goodFieldParam.mono fun θ hθ ↦
          norm_pointwiseTraj_le hT x₀ hθ hq u hsI)
      have _ : Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁)) :=
        fact_one_le_ofReal_conjugateExp hp₁_gt
      have hgrad := coeFn_nemytskijGradSlice ha hsI (hX_mem.toLp _)
      refine (Lp.aestronglyMeasurable (nemytskijGradSlice μ p₁ a s (hX_mem.toLp _))).congr ?_
      filter_upwards [hgrad, hX_mem.coeFn_toLp] with θ h1 h2
      rw [h1, h2]
    exact (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      ((ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable hM).prodMk hda_m)).congr
      (Eventually.of_forall fun θ ↦ (adjointForce_apply ..).symm)
  have hforce_cont :
      ∀ᵐ θ ∂μ, ContinuousOn (fun s ↦ adjointForce T F x₀ a u θ s) (Icc 0 T) := by
    filter_upwards [(admissibleIntegrandAssumptions_iff.mp ha).2.2.2.2.2.2.1,
      hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with θ ⟨_, hda⟩ hθ hs
    exact continuousOn_adjointForce (x₀ := x₀) hT hL hθ hs hda hq u
  have hforce_prod : Integrable (Function.uncurry fun s θ ↦ adjointForce T F x₀ a u θ s)
      ((ν.restrict (Icc 0 T)).prod μ) := by
    refine integrable_uncurry_of_continuousOn_of_bound hforce_meas hforce_cont
      ⟨fun θ ↦ E * Bda θ, (hBda_mem.integrable (ENNReal.one_le_ofReal.mpr (by
        rw [conjugateExp_apply, le_div_iff₀ (by linarith)]; linarith))).const_mul E, ?_⟩
    filter_upwards [hBda_ae, hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with θ hB hθ hs s hsI
    rw [adjointForce_apply]
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul (norm_fundMat_le (x₀ := x₀) hT hL hθ hs hq u hsI) (hB s hsI)
      (norm_nonneg _) hE0
  have hG_meas : AEStronglyMeasurable (fun θ ↦ adjointTailIntegral T ν F x₀ a u θ t) μ := by
    have hind : Integrable (fun p : ℝ × Θ ↦
        (Ici t).indicator (fun s ↦ adjointForce T F x₀ a u p.2 s) p.1)
        ((ν.restrict (Icc 0 T)).prod μ) := by
      have heq : (fun p : ℝ × Θ ↦
          (Ici t).indicator (fun s ↦ adjointForce T F x₀ a u p.2 s) p.1) =
          (Ici t ×ˢ (univ : Set Θ)).indicator
            (Function.uncurry fun s θ ↦ adjointForce T F x₀ a u θ s) := by
        ext ⟨s, θ⟩; by_cases h : t ≤ s <;> simp [h]
      rw [heq]
      exact hforce_prod.indicator (measurableSet_Ici.prod MeasurableSet.univ)
    have hint_m := hind.integral_prod_right.aestronglyMeasurable
    refine hint_m.congr (Eventually.of_forall fun θ ↦ ?_)
    dsimp only
    rw [adjointTailIntegral_apply, ← Measure.restrict_restrict measurableSet_Ici,
      ← integral_indicator measurableSet_Ici]
  have hN_meas : AEStronglyMeasurable (fun θ ↦ fundMatInvAdjClamped T F x₀ u θ t) μ := by
    have h1 := ContinuousLinearMap.adjoint.continuous.comp_aestronglyMeasurable
      (measurable_fundMatInv_eval hT hF hFs hx₀_mem.aestronglyMeasurable hq u
        ⟨le_max_left (0 : ℝ) (min t T), max_le hT (min_le_right t T)⟩)
    exact h1.congr (Eventually.of_forall fun θ ↦ (fundMatInvAdjClamped_apply T F x₀ u θ t).symm)
  have hP_meas : AEStronglyMeasurable (fun θ ↦ pointwiseAdjoint T ν F x₀ a u θ t) μ :=
    (isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable
      (hN_meas.prodMk hG_meas)).congr
      (Eventually.of_forall fun θ ↦ (pointwiseAdjoint_def ..).symm)
  refine (hBda_mem.const_mul (Real.exp (2 * L * controlCoordL1 T u) * ν.real (Icc 0 T))).mono'
    hP_meas ?_
  filter_upwards [hBda_ae, hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with θ hB hθ hs
  exact norm_pointwiseAdjoint_le hT hL hθ hs hq u (hBda_nn θ) hB t

/-- Pointwise evaluation of the Banach-space adjoint $P^\star_t \in L^{p_1'}_\mu(\Theta,
\mathbb{R}^n)$. -/
theorem coeFn_ensembleAdjoint_ae {T q p₀ p₁ : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hT : 0 ≤ T) (hq : 1 < q)
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) (u : ControlLp T k q) (t : ℝ) :
    (ensembleAdjoint T μ ν p₁ F x₀ a u t : Θ → StateVec n) =ᵐ[μ]
      fun θ ↦ pointwiseAdjoint T ν F x₀ a u θ t := by
  obtain ⟨_, _, _, _, _, _, _, _, _, hmem⟩ :=
    memLp_pointwiseAdjoint_and_Bda (ν := ν) hT hq hF hFs hx₀ ha u
  rw [ensembleAdjoint_def, toLpOrZero_of_memLp (hmem t)]
  exact (hmem t).coeFn_toLp

/-- **Banach-space BV regularity of $P^\star$** (`main.tex:1180`, `main.tex:1212`):
$P^\star \in BV([0, T], L^{p_1'}_\mu(\Theta, \mathbb{R}^n))$. -/
theorem boundedVariationOn_ensembleAdjoint {T q p₀ p₁ : ℝ} {μ : Measure Θ}
    [IsProbabilityMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
    (hT : 0 ≤ T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁))]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) (u : ControlLp T k q) :
    BoundedVariationOn (ensembleAdjoint T μ ν p₁ F x₀ a u) (Icc 0 T) := by
  obtain ⟨L, C, L', Bda, hFLC, hFsL', hBda_nn, hBda_mem, hBda_ae, hmem⟩ :=
    memLp_pointwiseAdjoint_and_Bda (ν := ν) hT hq hF hFs hx₀ ha u
  have hL : 0 ≤ L := (fieldAssumptionsWith_iff.mp hFLC).1.le
  set M : ℝ := Real.exp (2 * L * controlCoordL1 T u) *
    (eLpNorm Bda (ENNReal.ofReal (conjugateExp p₁)) μ).toReal
  have hM : 0 ≤ M := mul_nonneg (Real.exp_nonneg _) ENNReal.toReal_nonneg
  have hbv_univ : BoundedVariationOn (ensembleAdjoint T μ ν p₁ F x₀ a u) univ := by
    refine boundedVariationOn_of_coord_and_nu (ν := ν) hL hq u hM fun c d hcd ↦ ?_
    set S_cd : ℝ := L * ν.real (Icc 0 T) *
      ∫ r in Ico c d ∩ Icc 0 T, ∑ i : Fin k, |u r i| ∂volume + ν.real (Ico c d ∩ Icc 0 T)
    have hS0 : 0 ≤ S_cd := add_nonneg (mul_nonneg (mul_nonneg hL measureReal_nonneg)
      (setIntegral_nonneg (measurableSet_Ico.inter measurableSet_Icc) fun _ _ ↦
        Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) measureReal_nonneg
    have hconst : 0 ≤ Real.exp (2 * L * controlCoordL1 T u) * S_cd :=
      mul_nonneg (Real.exp_nonneg _) hS0
    have hae : ∀ᵐ θ ∂μ, ‖(ensembleAdjoint T μ ν p₁ F x₀ a u d -
        ensembleAdjoint T μ ν p₁ F x₀ a u c : EnsembleLp Θ μ n (conjugateExp p₁)) θ‖ ≤
        (Real.exp (2 * L * controlCoordL1 T u) * S_cd) * ‖Bda θ‖ := by
      filter_upwards [Lp.coeFn_sub (ensembleAdjoint T μ ν p₁ F x₀ a u d)
        (ensembleAdjoint T μ ν p₁ F x₀ a u c),
        coeFn_ensembleAdjoint_ae (ν := ν) hT hq hF hFs hx₀ ha u d,
        coeFn_ensembleAdjoint_ae (ν := ν) hT hq hF hFs hx₀ ha u c,
        (admissibleIntegrandAssumptions_iff.mp ha).2.2.2.2.2.2.1,
        hBda_ae, hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with
        θ hsub hd hc ⟨_, hda_c⟩ hB hθ hs
      rw [hsub, Pi.sub_apply, hd, hc, Real.norm_of_nonneg (hBda_nn θ)]
      exact (norm_pointwiseAdjoint_sub_le hT hL hθ hs hda_c hq u (hBda_nn θ) hB hcd).trans_eq
        (by ring)
    rw [Lp.norm_def]
    have hmono := eLpNorm_mono_ae (p := ENNReal.ofReal (conjugateExp p₁))
      (g := (Real.exp (2 * L * controlCoordL1 T u) * S_cd) • Bda)
      (Lp.aestronglyMeasurable _) (hae.mono fun θ hθ ↦ by
      simpa only [Pi.smul_apply, smul_eq_mul, norm_mul,
        Real.norm_of_nonneg hconst, Real.norm_of_nonneg (hBda_nn θ)] using hθ)
    have hsmul : eLpNorm ((Real.exp (2 * L * controlCoordL1 T u) * S_cd) • Bda)
        (ENNReal.ofReal (conjugateExp p₁)) μ =
        ENNReal.ofReal (Real.exp (2 * L * controlCoordL1 T u) * S_cd) *
          eLpNorm Bda (ENNReal.ofReal (conjugateExp p₁)) μ := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hconst]
    rw [hsmul] at hmono
    refine (ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hBda_mem.eLpNorm_ne_top)
      hmono).trans_eq ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hconst]
    dsimp only [M, S_cd]; ring
  exact hbv_univ.mono (subset_univ _)

/-- Pointwise evaluation function for $\lambda^\star(t) \in \mathbb{R}^k$ (`eq:dual_lambda`,
`main.tex:1194`). -/
def dualLambdaFun (T : ℝ) (μ : Measure Θ) (ν : Measure ℝ)
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k)
    (ϑStar : Θ → ℝ) (t : ℝ) : ControlVec k :=
  (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦
    ∫ θ, ϑStar θ *
      ⟪pointwiseAdjoint T ν F x₀ a u θ t, F i (pointwiseTraj T F x₀ u θ t) θ⟫_ℝ ∂μ

/-- Dual multiplier $\lambda^\star \in L^{q'}([0, T], \mathbb{R}^k)$ (`eq:dual_lambda`,
`main.tex:1194`). -/
def dualLambda (T q : ℝ) (μ : Measure Θ) (ν : Measure ℝ)
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k)
    (ϑStar : Θ → ℝ) : ControlDualLp T k q :=
  toLpOrZero (ENNReal.ofReal (conjugateExp q)) (timeMeasure T)
    (dualLambdaFun T μ ν F x₀ a u ϑStar)

theorem dualLambda_def (T q : ℝ) (μ : Measure Θ) (ν : Measure ℝ)
    (F : Fin k → StateVec n → Θ → StateVec n) (x₀ : Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (u : ℝ → ControlVec k)
    (ϑStar : Θ → ℝ) :
    dualLambda T q μ ν F x₀ a u ϑStar =
      toLpOrZero (ENNReal.ofReal (conjugateExp q)) (timeMeasure T)
        (dualLambdaFun T μ ν F x₀ a u ϑStar) := by rfl

/-- Componentwise expected-value representation of $\lambda^\star \in L^{q'}([0, T], \mathbb{R}^k)$
(`eq:dual_lambda`) and Fubini duality identity (`main.tex:1239`). -/
theorem dualLambda_memLp_and_pairing {T q p₀ p₁ : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] (hT : 0 < T) (hq : 1 < q)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a) (u : ControlLp T k q)
    (ϑStar : Lp ℝ ⊤ μ) :
    ((dualLambda T q μ ν F x₀ a u ϑStar : ℝ → ControlVec k) =ᵐ[timeMeasure T]
      dualLambdaFun T μ ν F x₀ a u ϑStar) ∧
    (∀ δu : ControlLp T k q,
      ∫ t, ⟪δu t, dualLambda T q μ ν F x₀ a u ϑStar t⟫_ℝ ∂timeMeasure T =
        ∫ θ, ϑStar θ *
          trackingTermFDerivCLM T q μ ν p₀ p₁ hT.le hq ha.one_le_p₁ ha.p₁_le_p₀
            F hF hFs hx₀ a u δu θ ∂μ) := by
  obtain ⟨L, C, L', Bda, hFLC, hFsL', hBda_nn, hBda_mem, hBda_ae, _⟩ :=
    memLp_pointwiseAdjoint_and_Bda (ν := ν) hT.le hq hF hFs hx₀ ha u
  have hL : 0 ≤ L := (fieldAssumptionsWith_iff.mp hFLC).1.le
  have hC : 0 ≤ C := (fieldAssumptionsWith_iff.mp hFLC).2.1.le
  have hp₁2 : 2 < p₁ := (admissibleIntegrandAssumptions_iff.mp ha).2.1
  have hp₁_gt : 1 < p₁ := by linarith
  have hp₁₀ : p₁ ≤ p₀ := ha.p₁_le_p₀
  obtain ⟨_, hx₀_mem⟩ := initialDataAssumption_iff.mp hx₀
  set U := controlCoordL1 T u; set E := Real.exp (L * U)
  have hU0 : 0 ≤ U := controlCoordL1_nonneg T u
  have hE0 : 0 ≤ E := Real.exp_nonneg _
  let Bx θ := (‖x₀ θ‖ + C * U) * E
  let BF θ := C + L * Bx θ
  have hBF_mem : MemLp BF (ENNReal.ofReal p₁) μ :=
    ((memLp_const C).add
      ((((hx₀_mem.norm.add (memLp_const (C * U))).mul_const E).mono_exponent
        (ENNReal.ofReal_le_ofReal hp₁₀)).const_mul L))
  have _ := holderConjugate_ofReal_conjugateExp hp₁_gt
  have hprod_int_θ : Integrable (fun θ ↦ ‖ϑStar‖ *
      (Real.exp (2 * L * U) * ν.real (Icc 0 T) * Bda θ) * BF θ) μ := by
    have h1 := hBda_mem.integrable_mul hBF_mem
    have h2 := h1.const_mul (‖ϑStar‖ * (Real.exp (2 * L * U) * ν.real (Icc 0 T)))
    exact h2.congr (Eventually.of_forall fun θ ↦ by dsimp only [Pi.mul_apply]; ring)
  set C_lam : ℝ := ∫ θ, ‖ϑStar‖ * (Real.exp (2 * L * U) * ν.real (Icc 0 T) * Bda θ) * BF θ ∂μ
  have hC_lam0 : 0 ≤ C_lam := integral_nonneg fun θ ↦ by
    have hBx0 : 0 ≤ Bx θ := by dsimp only [Bx]; positivity
    have hBF0 : 0 ≤ BF θ := by dsimp only [BF]; positivity
    have hB0 : 0 ≤ Bda θ := hBda_nn θ
    positivity
  have hϑ_ae : ∀ᵐ θ ∂μ, ‖ϑStar θ‖ ≤ ‖ϑStar‖ := by
    have h1 : ∀ᵐ θ ∂μ, ‖ϑStar θ‖ₑ ≤ eLpNormEssSup (ϑStar : Θ → ℝ) μ :=
      eNorm_ae_le_eLpNormEssSup (ϑStar : Θ → ℝ) μ
    have hne : eLpNormEssSup (ϑStar : Θ → ℝ) μ ≠ ⊤ := by
      rw [← eLpNorm_exponent_top (Lp.aestronglyMeasurable ϑStar)]
      exact (Lp.memLp ϑStar).eLpNorm_ne_top
    filter_upwards [h1] with θ hθ
    rw [Lp.norm_def, eLpNorm_exponent_top (Lp.aestronglyMeasurable ϑStar)]
    have hto := ENNReal.toReal_mono hne hθ
    rwa [toReal_eNorm] at hto
  let K : Fin k → ℝ → Θ → ℝ := fun i t θ ↦
    ϑStar θ * ⟪pointwiseAdjoint T ν F x₀ a u θ t, F i (pointwiseTraj T F x₀ u θ t) θ⟫_ℝ
  have hKi_bnd (i : Fin k) : ∀ᵐ θ ∂μ, ∀ t ∈ Icc 0 T,
      ‖K i t θ‖ ≤ ‖ϑStar‖ * (Real.exp (2 * L * U) * ν.real (Icc 0 T) * Bda θ) * BF θ := by
    filter_upwards [hϑ_ae, hBda_ae, hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with
      θ hϑ hB hθ hs t ht
    have hP := norm_pointwiseAdjoint_le (ν := ν) hT.le hL hθ hs hq u (hBda_nn θ) hB t
    have hX := norm_pointwiseTraj_le hT.le x₀ hθ hq u ht
    have hF_le : ‖F i (pointwiseTraj T F x₀ u θ t) θ‖ ≤ BF θ := by
      have hlin := hθ.norm_le i (pointwiseTraj T F x₀ u θ t)
      dsimp only [BF]
      nlinarith
    have h1 : ‖K i t θ‖ = ‖ϑStar θ‖ *
        ‖⟪pointwiseAdjoint T ν F x₀ a u θ t, F i (pointwiseTraj T F x₀ u θ t) θ⟫_ℝ‖ :=
      norm_mul _ _
    rw [h1]
    have h2 : ‖⟪pointwiseAdjoint T ν F x₀ a u θ t, F i (pointwiseTraj T F x₀ u θ t) θ⟫_ℝ‖ ≤
        (Real.exp (2 * L * U) * ν.real (Icc 0 T) * Bda θ) * BF θ :=
      (norm_inner_le_norm _ _).trans
        (mul_le_mul hP hF_le (norm_nonneg _) (by
          have := hBda_nn θ; positivity))
    calc ‖ϑStar θ‖ * ‖⟪pointwiseAdjoint T ν F x₀ a u θ t, F i (pointwiseTraj T F x₀ u θ t) θ⟫_ℝ‖
      _ ≤ ‖ϑStar‖ * ((Real.exp (2 * L * U) * ν.real (Icc 0 T) * Bda θ) * BF θ) :=
          mul_le_mul hϑ h2 (norm_nonneg _) (norm_nonneg _)
      _ = ‖ϑStar‖ * (Real.exp (2 * L * U) * ν.real (Icc 0 T) * Bda θ) * BF θ := by ring
  have hKi_meas (i : Fin k) : AEStronglyMeasurable (Function.uncurry (K i))
      ((timeMeasure T).prod μ) := by
    have hmeas_t : ∀ t ∈ Icc 0 T, AEStronglyMeasurable (K i t) μ := by
      intro t ht
      have hP_m := (Lp.aestronglyMeasurable (ensembleAdjoint T μ ν p₁ F x₀ a u t)).congr
        (coeFn_ensembleAdjoint_ae (ν := ν) hT.le hq hF hFs hx₀ ha u t)
      have hF_m := aestronglyMeasurable_state_comp ((fieldAssumptionsWith_iff.mp hFLC).2.2.1 i)
        (measurable_pointwiseTraj_eval hT.le hF hx₀_mem.aestronglyMeasurable hq u ht)
      exact (Lp.aestronglyMeasurable ϑStar).mul (continuous_inner.comp_aestronglyMeasurable
        (hP_m.prodMk hF_m))
    have hleft_cont : ∀ᵐ θ ∂μ, ∀ t ∈ Ioc 0 T,
        Tendsto (fun s ↦ K i s θ) (𝓝[<] t) (𝓝 (K i t θ)) := by
      filter_upwards [(admissibleIntegrandAssumptions_iff.mp ha).2.2.2.2.2.2.1,
        hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with θ ⟨_, hda_c⟩ hθ hs t ht
      have hN_c := continuous_fundMatInvAdjClamped (x₀ := x₀) hT.le hL hθ hs hq u
      have hP_l : Tendsto (pointwiseAdjoint T ν F x₀ a u θ) (𝓝[<] t)
          (𝓝 (pointwiseAdjoint T ν F x₀ a u θ t)) := by
        rw [show pointwiseAdjoint T ν F x₀ a u θ = fun c ↦
            fundMatInvAdjClamped T F x₀ u θ c (adjointTailIntegral T ν F x₀ a u θ c) from
          funext fun c ↦ pointwiseAdjoint_def T ν F x₀ a u θ c]
        exact (isBoundedBilinearMap_apply.continuous.tendsto _).comp
          ((hN_c.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).prodMk_nhds
            (tendsto_adjointTailIntegral_left (ν := ν) (x₀ := x₀)
              hT.le hL hθ hs hda_c hq u t))
      have hX_c : Continuous (fun s ↦ pointwiseTraj T F x₀ u θ (max 0 (min s T))) :=
        (continuousOn_pointwiseTraj hT.le x₀ hθ hq u).comp_continuous
          (continuous_const.max (continuous_id.min continuous_const))
          fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩
      have hF_c : Continuous (fun x ↦ F i x θ) :=
        LipschitzWith.continuous (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x₁ x₂ ↦ by
          rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL]
          exact (goodFieldParam_iff.mp hθ).1 i x₁ x₂)
      have hcl : max 0 (min t T) = t := by rw [min_eq_left ht.2, max_eq_right ht.1.le]
      have hFX_l : Tendsto (fun s ↦ F i (pointwiseTraj T F x₀ u θ s) θ) (𝓝[<] t)
          (𝓝 (F i (pointwiseTraj T F x₀ u θ t) θ)) := by
        refine (((hF_c.comp hX_c).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
          ?_).trans ?_
        · filter_upwards [Ioo_mem_nhdsLT ht.1] with s hsI
          have hsT : s ≤ T := hsI.2.le.trans ht.2
          dsimp only [Function.comp_def]
          rw [min_eq_left hsT, max_eq_right hsI.1.le]
        · dsimp only [Function.comp_def]
          rw [hcl]
      exact tendsto_const_nhds.mul (hP_l.inner hFX_l)
    -- Dyadic left-endpoint step approximations converging a.e. on `(0, T] × Θ`.
    let aStep (m : ℕ) (j : ℕ) : ℝ := T * (j : ℝ) / (2 : ℝ) ^ m
    let Km (m : ℕ) (p : ℝ × Θ) : ℝ :=
      ∑ j : Fin (2 ^ m),
        (Ioc (aStep m j.1) (aStep m (j.1 + 1))).indicator (fun _ ↦ K i (aStep m j.1) p.2) p.1
    have hKm_meas (m : ℕ) : AEStronglyMeasurable (Km m) ((timeMeasure T).prod μ) := by
      refine (Finset.aestronglyMeasurable_sum Finset.univ (f := fun (j : Fin (2 ^ m)) (p : ℝ × Θ) ↦
        (Ioc (aStep m j.1) (aStep m (j.1 + 1))).indicator (fun _ ↦ K i (aStep m j.1) p.2) p.1)
        fun j _ ↦ ?_).congr (Eventually.of_forall fun p ↦ Finset.sum_apply p Finset.univ _)
      have hj_le : aStep m j.1 ∈ Icc 0 T := by
        have h1 : (j.1 : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast j.2.le
        refine ⟨by dsimp only [aStep]; positivity, ?_⟩
        dsimp only [aStep]
        rw [div_le_iff₀ (by positivity)]
        exact mul_le_mul_of_nonneg_left h1 hT.le
      have heq : (fun p : ℝ × Θ ↦
          (Ioc (aStep m j.1) (aStep m (j.1 + 1))).indicator (fun _ ↦ K i (aStep m j.1) p.2) p.1) =
          (Ioc (aStep m j.1) (aStep m (j.1 + 1)) ×ˢ (univ : Set Θ)).indicator
            (fun p : ℝ × Θ ↦ K i (aStep m j.1) p.2) := by
        ext ⟨t, θ⟩; by_cases h : t ∈ Ioc (aStep m j.1) (aStep m (j.1 + 1)) <;> simp [h]
      rw [heq]
      exact (AEStronglyMeasurable.comp_snd (hmeas_t (aStep m j.1) hj_le)).indicator
        (measurableSet_Ioc.prod MeasurableSet.univ)
    have ht_Ioc_ae : ∀ᵐ t ∂timeMeasure T, t ∈ Ioc 0 T := by
      have h1 : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
      have h2 : ∀ᵐ t ∂timeMeasure T, t ≠ 0 := by
        rw [ae_iff]
        have heq : {t : ℝ | ¬t ≠ 0} = {0} := by ext t; simp
        rw [heq]
        exact le_antisymm
          ((Measure.restrict_apply_le (Icc 0 T) ({0} : Set ℝ)).trans_eq Real.volume_singleton)
          bot_le
      filter_upwards [h1, h2] with t ht hne
      exact ⟨lt_of_le_of_ne ht.1 hne.symm, ht.2⟩
    have hprod_ae : ∀ᵐ p : ℝ × Θ ∂((timeMeasure T).prod μ),
        p.1 ∈ Ioc 0 T ∧ (∀ t ∈ Ioc 0 T, Tendsto (fun s ↦ K i s p.2) (𝓝[<] t) (𝓝 (K i t p.2))) :=
      (Measure.quasiMeasurePreserving_fst.ae ht_Ioc_ae).and
        (Measure.quasiMeasurePreserving_snd.ae hleft_cont)
    refine aestronglyMeasurable_of_tendsto_ae atTop hKm_meas ?_
    filter_upwards [hprod_ae] with ⟨t, θ⟩ ⟨ht, hlc⟩
    let jSeq (m : ℕ) : ℕ := Nat.ceil ((2 : ℝ) ^ m * t / T) - 1
    have hj_bounds (m : ℕ) :
        jSeq m < 2 ^ m ∧ aStep m (jSeq m) < t ∧ t ≤ aStep m (jSeq m + 1) := by
      have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
      have hpos : 0 < (2 : ℝ) ^ m * t / T := div_pos (mul_pos h2m ht.1) hT
      have hle2m : (2 : ℝ) ^ m * t / T ≤ (2 : ℝ) ^ m := by
        rw [div_le_iff₀ hT]; exact mul_le_mul_of_nonneg_left ht.2 h2m.le
      have hceil_pos : 1 ≤ Nat.ceil ((2 : ℝ) ^ m * t / T) := Nat.one_le_iff_ne_zero.mpr
        (Nat.ceil_pos.mpr hpos).ne'
      have hceil_le : Nat.ceil ((2 : ℝ) ^ m * t / T) ≤ 2 ^ m :=
        Nat.ceil_le.mpr (by exact_mod_cast hle2m)
      have hj_lt : jSeq m < 2 ^ m := by dsimp only [jSeq]; omega
      have hlt_real : (jSeq m : ℝ) < (2 : ℝ) ^ m * t / T := by
        have hlt_nat : jSeq m < Nat.ceil ((2 : ℝ) ^ m * t / T) := by dsimp only [jSeq]; omega
        exact Nat.lt_ceil.mp hlt_nat
      have hle_real : (2 : ℝ) ^ m * t / T ≤ ((jSeq m + 1 : ℕ) : ℝ) := by
        have heq : jSeq m + 1 = Nat.ceil ((2 : ℝ) ^ m * t / T) := by dsimp only [jSeq]; omega
        rw [heq]; exact Nat.le_ceil _
      refine ⟨hj_lt, ?_, ?_⟩
      · dsimp only [aStep]
        rw [div_lt_iff₀ h2m]
        have := (lt_div_iff₀ hT).mp hlt_real
        nlinarith
      · dsimp only [aStep]
        rw [le_div_iff₀ h2m]
        have := (div_le_iff₀ hT).mp hle_real
        nlinarith
    have hKm_eq (m : ℕ) : Km m (t, θ) = K i (aStep m (jSeq m)) θ := by
      dsimp only [Km]
      obtain ⟨hj_lt, hlt, hle⟩ := hj_bounds m
      rw [Finset.sum_eq_single ⟨jSeq m, hj_lt⟩]
      · simp [Set.indicator_of_mem (show t ∈ Ioc (aStep m (jSeq m)) (aStep m (jSeq m + 1)) from
          ⟨hlt, hle⟩)]
      · intro b _ hne
        have hval_ne : b.1 ≠ jSeq m := fun h ↦ hne (Fin.ext h)
        have hnot : t ∉ Ioc (aStep m b.1) (aStep m (b.1 + 1)) := by
          intro hmem
          rcases lt_or_gt_of_ne hval_ne with hltb | hgtb
          · have h1 : b.1 + 1 ≤ jSeq m := hltb
            have h2 : aStep m (b.1 + 1) ≤ aStep m (jSeq m) := by
              dsimp only [aStep]; gcongr
            linarith [hmem.2]
          · have h1 : jSeq m + 1 ≤ b.1 := hgtb
            have h2 : aStep m (jSeq m + 1) ≤ aStep m b.1 := by
              dsimp only [aStep]; gcongr
            linarith [hmem.1]
        simp [Set.indicator_of_notMem hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    have ha_tend : Tendsto (fun m ↦ aStep m (jSeq m)) atTop (𝓝[<] t) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, Eventually.of_forall fun m ↦ (hj_bounds m).2.1⟩
      have hdist : ∀ m, dist (aStep m (jSeq m)) t ≤ T * (1 / 2 : ℝ) ^ m := by
        intro m
        obtain ⟨_, hlt, hle⟩ := hj_bounds m
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hlt), neg_sub]
        have h2m : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        have hdiff : aStep m (jSeq m + 1) - aStep m (jSeq m) = T * (1 / 2 : ℝ) ^ m := by
          dsimp only [aStep]; push_cast; rw [one_div, inv_pow]; field_simp [h2m.ne']; ring
        linarith
      refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ ↦ dist_nonneg) hdist ?_)
      simpa only [mul_zero] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul T
    have hlim := (hlc t ht).comp ha_tend
    exact hlim.congr fun m ↦ (hKm_eq m).symm
  have hKi_int (i : Fin k) : Integrable (Function.uncurry (K i)) ((timeMeasure T).prod μ) := by
    have hdom : Integrable (fun p : ℝ × Θ ↦
        (1 : ℝ) * (‖ϑStar‖ * (Real.exp (2 * L * U) * ν.real (Icc 0 T) * Bda p.2) * BF p.2))
        ((timeMeasure T).prod μ) :=
      (integrable_const (1 : ℝ)).mul_prod hprod_int_θ
    refine hdom.mono' (hKi_meas i) ?_
    have htime_ae : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
    have hprod_ae : ∀ᵐ p : ℝ × Θ ∂((timeMeasure T).prod μ),
        p.1 ∈ Icc 0 T ∧ ∀ t ∈ Icc 0 T,
          ‖K i t p.2‖ ≤
            ‖ϑStar‖ * (Real.exp (2 * L * U) * ν.real (Icc 0 T) * Bda p.2) * BF p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae htime_ae).and
        (Measure.quasiMeasurePreserving_snd.ae (hKi_bnd i))
    filter_upwards [hprod_ae] with ⟨t, θ⟩ ⟨ht, hb⟩
    simpa only [one_mul, Function.uncurry] using hb t ht
  -- Uniform bound and `MemLp` for `dualLambdaFun`.
  have hlam_meas : AEStronglyMeasurable (dualLambdaFun T μ ν F x₀ a u ϑStar) (timeMeasure T) := by
    have hcoord (i : Fin k) : AEStronglyMeasurable
        (fun t ↦ (∫ θ, K i t θ ∂μ) • Pi.single i (1 : ℝ)) (timeMeasure T) :=
      ((hKi_int i).integral_prod_left.aestronglyMeasurable).smul_const _
    have hsum : AEStronglyMeasurable (fun t (j : Fin k) ↦ ∫ θ, K j t θ ∂μ) (timeMeasure T) := by
      refine (Finset.aestronglyMeasurable_sum Finset.univ fun i _ ↦ hcoord i).congr
        (Eventually.of_forall fun t ↦ ?_)
      rw [Finset.sum_apply]
      ext j
      simp [Pi.single_apply]
    exact (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp_aestronglyMeasurable hsum
  have hlam_bnd : ∀ᵐ t ∂timeMeasure T,
      ‖dualLambdaFun T μ ν F x₀ a u ϑStar t‖ ≤ Real.sqrt k * C_lam := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hcomp (i : Fin k) : |∫ θ, K i t θ ∂μ| ≤ C_lam := by
      have hle : ‖∫ θ, K i t θ ∂μ‖ ≤ ∫ θ, ‖K i t θ‖ ∂μ :=
        norm_integral_le_integral_norm (fun θ ↦ K i t θ)
      refine hle.trans (integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hprod_int_θ ((hKi_bnd i).mono fun θ hθ ↦ hθ t ht))
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin k, ‖(dualLambdaFun T μ ν F x₀ a u ϑStar t) i‖ ^ 2 ≤
        (k : ℝ) * C_lam ^ 2 := by
      calc ∑ i : Fin k, ‖(dualLambdaFun T μ ν F x₀ a u ϑStar t) i‖ ^ 2
        _ ≤ ∑ _i : Fin k, C_lam ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hc := hcomp i
            have habs := abs_nonneg (∫ θ, K i t θ ∂μ)
            have hsq := sq_le_sq' (by linarith) hc
            change ‖∫ θ, K i t θ ∂μ‖ ^ 2 ≤ C_lam ^ 2
            simpa only [Real.norm_eq_abs] using hsq
        _ = (k : ℝ) * C_lam ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin k, ‖(dualLambdaFun T μ ν F x₀ a u ϑStar t) i‖ ^ 2)
      _ ≤ Real.sqrt ((k : ℝ) * C_lam ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt k * C_lam := by
          rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hC_lam0]
  have hlam_mem : MemLp (dualLambdaFun T μ ν F x₀ a u ϑStar)
      (ENNReal.ofReal (conjugateExp q)) (timeMeasure T) :=
    MemLp.of_bound hlam_meas (Real.sqrt k * C_lam) hlam_bnd
  have hlam_ae : (dualLambda T q μ ν F x₀ a u ϑStar : ℝ → ControlVec k) =ᵐ[timeMeasure T]
      dualLambdaFun T μ ν F x₀ a u ϑStar := by
    rw [dualLambda_def, toLpOrZero_of_memLp hlam_mem]
    exact hlam_mem.coeFn_toLp
  refine ⟨hlam_ae, fun δu ↦ ?_⟩
  -- Fubini swap on `(timeMeasure T).prod μ` for each coordinate `i : Fin k`.
  have hδKi_int (i : Fin k) :
      Integrable (Function.uncurry fun t θ ↦ δu t i * K i t θ) ((timeMeasure T).prod μ) := by
    have hδi : Integrable (fun t ↦ δu t i) (timeMeasure T) :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp (integrableOn_control hq δu)
    have hm : AEStronglyMeasurable (Function.uncurry fun t θ ↦ δu t i * K i t θ)
        ((timeMeasure T).prod μ) :=
      (AEStronglyMeasurable.comp_fst hδi.aestronglyMeasurable).mul (hKi_meas i)
    have hdom := hδi.norm.mul_prod hprod_int_θ
    refine hdom.mono' hm ?_
    have htime_ae : ∀ᵐ t ∂timeMeasure T, t ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
    have hprod_ae : ∀ᵐ p : ℝ × Θ ∂((timeMeasure T).prod μ),
        p.1 ∈ Icc 0 T ∧ ∀ t ∈ Icc 0 T,
          ‖K i t p.2‖ ≤
            ‖ϑStar‖ * (Real.exp (2 * L * U) * ν.real (Icc 0 T) * Bda p.2) * BF p.2 :=
      (Measure.quasiMeasurePreserving_fst.ae htime_ae).and
        (Measure.quasiMeasurePreserving_snd.ae (hKi_bnd i))
    filter_upwards [hprod_ae] with ⟨t, θ⟩ ⟨ht, hb⟩
    rw [Function.uncurry, norm_mul]
    exact mul_le_mul_of_nonneg_left (hb t ht) (norm_nonneg _)
  have hLHS : (∫ t, ⟪δu t, dualLambda T q μ ν F x₀ a u ϑStar t⟫_ℝ ∂timeMeasure T) =
      ∑ i : Fin k, ∫ t, ∫ θ, δu t i * K i t θ ∂μ ∂timeMeasure T := by
    have hae : ∀ᵐ t ∂timeMeasure T,
        ⟪δu t, dualLambda T q μ ν F x₀ a u ϑStar t⟫_ℝ =
          ∑ i : Fin k, ∫ θ, δu t i * K i t θ ∂μ := by
      filter_upwards [hlam_ae] with t ht
      rw [ht, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change (∫ θ, K i t θ ∂μ) * δu t i = ∫ θ, δu t i * K i t θ ∂μ
      rw [mul_comm, integral_const_mul]
    rw [integral_congr_ae hae]
    exact integral_finset_sum_real Finset.univ _ fun i _ ↦ (hδKi_int i).integral_prod_left
  have hswap_sum : (∑ i : Fin k, ∫ t, ∫ θ, δu t i * K i t θ ∂μ ∂timeMeasure T) =
      ∫ θ, ϑStar θ * (∫ t in Icc 0 T,
        ⟪pointwiseAdjoint T ν F x₀ a u θ t,
          ∑ i : Fin k, δu t i • F i (pointwiseTraj T F x₀ u θ t) θ⟫_ℝ ∂volume) ∂μ := by
    have hsw (i : Fin k) :
        (∫ t, ∫ θ, δu t i * K i t θ ∂μ ∂timeMeasure T) =
          ∫ θ, ∫ t, δu t i * K i t θ ∂timeMeasure T ∂μ :=
      integral_integral_swap (hδKi_int i)
    have hright (i : Fin k) : Integrable (fun θ ↦ ∫ t, δu t i * K i t θ ∂timeMeasure T) μ :=
      (hδKi_int i).integral_prod_right
    simp_rw [hsw]
    rw [← integral_finset_sum_real Finset.univ _ fun i _ ↦ hright i]
    have hprod_left : ∀ᵐ θ ∂μ, ∀ i : Fin k,
        Integrable (fun t ↦ δu t i * K i t θ) (timeMeasure T) :=
      ae_all_iff.mpr fun i ↦ (hδKi_int i).prod_left_ae
    refine integral_congr_ae ?_
    filter_upwards [hprod_left] with θ hθ_int
    rw [← integral_finset_sum_real Finset.univ _ fun i _ ↦ hθ_int i, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ ↦ ?_
    rw [inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [K]
    rw [real_inner_smul_right]; ring
  rw [hLHS, hswap_sum]
  have hae_DJ := coeFn_trackingTermFDerivCLM_ae_stateGrad (ν := ν) hT hq hF hFs hx₀ ha u δu
  refine integral_congr_ae ?_
  filter_upwards [hae_DJ, (admissibleIntegrandAssumptions_iff.mp ha).2.2.2.2.2.2.1,
    hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam] with θ hDJ ⟨_, hda_c⟩ hθ hs
  rw [hDJ, adjoint_duality_identity hT.le hL hθ hs hda_c hq u δu]

end EnsembleAdjointAndLambda

/-! ### Part 3: Theorem 6.2 (Dual First-Order Optimality Conditions, `thm:dfoop`) -/

section DualOptimality

variable {Θ : Type*} [MeasurableSpace Θ] {n k : ℕ}

/-- **Dual First-Order Optimality Conditions** (`thm:dfoop`, `eq:dual_gen_eq`–
`eq:dual_lambda`, `main.tex:1179-1247`): under the standing regularity assumptions (`ass:fields`,
`ass:cauchy`, `ass:risk_ingred`, `ass:sigma_1`, `ass:running_cost`, `ass:fields_C1`) together with
convexity of the admissible control set $\mathcal{U} \subseteq L^q([0, T], \mathbb{R}^k)$, any
minimizer $u^\star \in \mathcal{U}$ admits a risk subgradient
$\vartheta^\star \in \partial \mathcal{R}(\mathcal{J}_{u^\star}) \subset L^\infty_\mu(\Theta,
\mathbb{R})$, a running-cost subgradient $\eta^\star \in \partial \rho(u^\star) \subset
L^{q'}([0, T], \mathbb{R}^k)$, an adjoint state $P^\star \in BV([0, T], L^{p_1'}_\mu(\Theta,
\mathbb{R}^n))$, and dual multiplier $\lambda^\star \in L^{q'}([0, T], \mathbb{R}^k)$ satisfying
1. the generalized equation $0 \in \lambda^\star + \alpha \eta^\star + N_{\mathcal{U}}(u^\star)$
   (`eq:dual_gen_eq`);
2. the state Carathéodory ODE (`eq:dual_state_eq`);
3. the measure-sense backward linear adjoint equation with $P^\star_{T^+}(\theta) = 0$
   (`eq:dual_adjoint_eq`);
4. the expected-value representation $\lambda^\star_i(t) = \mathbb{E}_\mu[\vartheta^\star
   \langle P^\star_t, F_i(X^{u^\star}_t) \rangle]$ (`eq:dual_lambda`). -/
theorem dual_first_order_optimality {T q α : ℝ} {μ : Measure Θ} [IsProbabilityMeasure μ]
    {ν : Measure ℝ} [IsFiniteMeasure ν] {p₀ p₁ : ℝ}
    (hT : 0 < T) (hq : 1 < q) (hα : 0 < α)
    [Fact (1 ≤ ENNReal.ofReal q)] [Fact (1 ≤ ENNReal.ofReal p₀)] [Fact (1 ≤ ENNReal.ofReal p₁)]
    [Fact (1 ≤ ENNReal.ofReal (conjugateExp q))] [Fact (1 ≤ ENNReal.ofReal (conjugateExp p₁))]
    {F : Fin k → StateVec n → Θ → StateVec n} (hF : FieldAssumptions F μ)
    (hFs : SmoothFieldAssumptions F μ) {x₀ : Θ → StateVec n}
    (hx₀ : InitialDataAssumption x₀ μ p₀) {a : ℝ → StateVec n → Θ → ℝ}
    (ha : AdmissibleIntegrandAssumptions T μ p₀ p₁ a)
    {R : Lp ℝ 1 μ → EReal} (hR : RiskMeasureAssumptions μ R)
    {f : ℝ → ControlVec k → ℝ} (hf : ControlCostAssumptions T q f)
    {U : Set (ControlLp T k q)} (hU : Convex ℝ U) {uStar : ControlLp T k q} (huStar : uStar ∈ U)
    (hmin : ∀ u ∈ U,
      ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α uStar ≤
        ensembleObjective T q μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a) f α u) :
    ∃ (ϑStar : Lp ℝ ⊤ μ) (ηStar : ControlDualLp T k q),
      ϑStar ∈ riskSubdifferential μ R (trackingTerm T μ ν p₀ p₁ ha.p₁_le_p₀ F x₀ a uStar) ∧
      ηStar ∈ runningCostSubdifferential T hq f uStar ∧
      BoundedVariationOn (ensembleAdjoint T μ ν p₁ F x₀ a uStar) (Icc 0 T) ∧
      ((dualLambda T q μ ν F x₀ a uStar ϑStar : ℝ → ControlVec k) =ᵐ[timeMeasure T]
        dualLambdaFun T μ ν F x₀ a uStar ϑStar) ∧
      (-(dualLambda T q μ ν F x₀ a uStar ϑStar + α • ηStar) ∈ controlNormalCone T k q U uStar) ∧
      (∀ᵐ θ ∂μ,
        (pointwiseTraj T F x₀ uStar θ 0 = x₀ θ) ∧
        (∀ᵐ t ∂timeMeasure T,
          HasDerivAt (pointwiseTraj T F x₀ uStar θ)
            (∑ i : Fin k, uStar t i • F i (pointwiseTraj T F x₀ uStar θ t) θ) t) ∧
        (∃ hP : BoundedVariationOn (pointwiseAdjoint T ν F x₀ a uStar θ) univ,
          Function.rightLim (pointwiseAdjoint T ν F x₀ a uStar θ) T = 0 ∧
          ∀ ⦃c d : ℝ⦄, c ≤ d →
            -(hP.vectorMeasure (Icc c d)) =
              (∫ r in Icc c d ∩ Icc 0 T,
                (linMatrix T F x₀ uStar θ r).adjoint
                  (pointwiseAdjoint T ν F x₀ a uStar θ r) ∂volume) +
              ∫ s in Icc c d ∩ Icc 0 T,
                stateGrad (fun z ↦ a s z θ) (pointwiseTraj T F x₀ uStar θ s) ∂ν)) := by
  obtain ⟨ϑStar, ηStar, hϑ, hη, hvi_U, _⟩ :=
    exists_dual_multipliers_of_isMinOn hT hq hα hF hFs hx₀ ha hR hf hU huStar hmin
  obtain ⟨hlam_ae, hlam_pair⟩ :=
    dualLambda_memLp_and_pairing (ν := ν) hT hq hF hFs hx₀ ha uStar ϑStar
  have hbv := boundedVariationOn_ensembleAdjoint (ν := ν) hT.le hq hF hFs hx₀ ha uStar
  have hnorm : -(dualLambda T q μ ν F x₀ a uStar ϑStar + α • ηStar) ∈
      controlNormalCone T k q U uStar := by
    rw [mem_controlNormalCone_iff]
    intro u hu
    have hvi := hvi_U u hu
    rw [← hlam_pair (u - uStar)] at hvi
    set lamStar := dualLambda T q μ ν F x₀ a uStar ϑStar
    have _ := holderConjugate_ofReal_conjugateExp hq
    have h1 : Integrable (fun t ↦ ⟪(u - uStar : ControlLp T k q) t, lamStar t⟫_ℝ)
        (timeMeasure T) :=
      ((Lp.memLp (u - uStar)).norm.integrable_mul (Lp.memLp lamStar).norm).mono'
        (continuous_inner.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)))
        (Eventually.of_forall fun t ↦ norm_inner_le_norm _ _)
    have h2 : Integrable (fun t ↦ ⟪(u - uStar : ControlLp T k q) t, ηStar t⟫_ℝ)
        (timeMeasure T) :=
      ((Lp.memLp (u - uStar)).norm.integrable_mul (Lp.memLp ηStar).norm).mono'
        (continuous_inner.comp_aestronglyMeasurable
          ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)))
        (Eventually.of_forall fun t ↦ norm_inner_le_norm _ _)
    have hae : ∀ᵐ t ∂timeMeasure T,
        ⟪(-(lamStar + α • ηStar) : ControlDualLp T k q) t, (u - uStar : ControlLp T k q) t⟫_ℝ =
          -(⟪(u - uStar : ControlLp T k q) t, lamStar t⟫_ℝ +
            α * ⟪(u - uStar : ControlLp T k q) t, ηStar t⟫_ℝ) := by
      filter_upwards [Lp.coeFn_neg (lamStar + α • ηStar), Lp.coeFn_add lamStar (α • ηStar),
        Lp.coeFn_smul α ηStar] with t hneg hadd hsmul
      rw [hneg, Pi.neg_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
        inner_neg_left, inner_add_left, real_inner_smul_left,
        real_inner_comm (lamStar t), real_inner_comm (ηStar t)]
    rw [integral_congr_ae hae, integral_neg, integral_add h1 (h2.const_mul α), integral_const_mul]
    linarith
  obtain ⟨L, C, hFLC⟩ := fieldAssumptions_iff.mp hF
  obtain ⟨L', hFsL'⟩ := smoothFieldAssumptions_iff.mp hFs
  have hL : 0 ≤ L := (fieldAssumptionsWith_iff.mp hFLC).1.le
  refine ⟨ϑStar, ηStar, hϑ, hη, hbv, hlam_ae, hnorm, ?_⟩
  filter_upwards [hFLC.ae_goodFieldParam, hFsL'.ae_goodSmoothParam,
    (admissibleIntegrandAssumptions_iff.mp ha).2.2.2.2.2.2.1] with θ hθ hs ⟨_, hda_c⟩
  refine ⟨pointwiseTraj_zero T F x₀ uStar θ,
    (ae_hasDerivAt_pointwiseTraj hT.le x₀ hθ hq uStar).mono fun t ht ↦ by
      simpa only [pointwiseRHS_apply] using ht,
    ⟨boundedVariationOn_pointwiseAdjoint (ν := ν) hT.le hL hθ hs hda_c hq uStar,
      rightLim_pointwiseAdjoint_T ν F x₀ a uStar θ, fun c d hcd ↦
        adjoint_vectorMeasure_Icc (ν := ν) hT.le hL hθ hs hda_c hq uStar
          (boundedVariationOn_pointwiseAdjoint (ν := ν) hT.le hL hθ hs hda_c hq uStar) hcd⟩⟩

end DualOptimality

/-! ### Part 4: Connection to the Classical PMP (`rmk:pmp_connection`) -/

section PMPConnection

variable {Θ : Type*} {n k : ℕ}

/-- Parameter-dependent Hamiltonian
$H^\theta(t, x, u, p) = \langle p, \sum_{i=1}^k u_i F_i^\theta(x) \rangle + a(t, x, \theta)$
(`rmk:pmp_connection`, `main.tex:1297`). -/
def pointwiseHamiltonian (F : Fin k → StateVec n → Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (θ : Θ) (t : ℝ)
    (x : StateVec n) (u : ControlVec k) (p : StateVec n) : ℝ :=
  ⟪p, ∑ i : Fin k, u i • F i x θ⟫_ℝ + a t x θ

/-- Ensemble Hamiltonian
$\mathcal{H}(t, X_t, u, P_t, \vartheta^\star) = \mathbb{E}_\mu[\vartheta^\star H^\theta]
+ \alpha f(t, u)$ (`rmk:pmp_connection`, `main.tex:1301`). -/
def ensembleHamiltonian [MeasurableSpace Θ] (μ : Measure Θ)
    (F : Fin k → StateVec n → Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (f : ℝ → ControlVec k → ℝ) (α : ℝ) (t : ℝ)
    (X : Θ → StateVec n) (u : ControlVec k) (P : Θ → StateVec n) (ϑStar : Θ → ℝ) : ℝ :=
  (∫ θ, ϑStar θ * pointwiseHamiltonian F a θ t (X θ) u (P θ) ∂μ) + α * f t u

/-- Hamiltonian state-equation gradient identity
$\nabla_p H^\theta(t, x, u, p) = \sum_{i=1}^k u_i F_i^\theta(x)$ (`main.tex:1305`). -/
theorem stateGrad_pointwiseHamiltonian_p (F : Fin k → StateVec n → Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (θ : Θ) (t : ℝ)
    (x : StateVec n) (u : ControlVec k) (p : StateVec n) :
    stateGrad (fun q ↦ pointwiseHamiltonian F a θ t x u q) p =
      ∑ i : Fin k, u i • F i x θ := by
  set v : StateVec n := ∑ i : Fin k, u i • F i x θ
  have hfd : HasFDerivAt (fun q ↦ pointwiseHamiltonian F a θ t x u q)
      (InnerProductSpace.toDual ℝ (StateVec n) v) p := by
    have h1 : HasFDerivAt (fun q ↦ (InnerProductSpace.toDual ℝ (StateVec n) v) q)
        (InnerProductSpace.toDual ℝ (StateVec n) v) p :=
      (InnerProductSpace.toDual ℝ (StateVec n) v).hasFDerivAt
    have h2 : HasFDerivAt (fun _ : StateVec n ↦ a t x θ) 0 p :=
      hasFDerivAt_const (𝕜 := ℝ) (E := StateVec n) (F := ℝ) (a t x θ) p
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
    dsimp only [pointwiseHamiltonian]
    rw [Pi.add_apply, InnerProductSpace.toDual_apply_apply, real_inner_comm]
  rw [stateGrad_def, hfd.fderiv, LinearIsometryEquiv.symm_apply_apply]

/-- Hamiltonian adjoint-equation gradient identity
$\nabla_x H^\theta(t, x, u, p) = (\sum_{i=1}^k u_i \nabla_x F_i^\theta(x))^\top p
+ \nabla_x a(t, x, \theta)$ (`main.tex:1306`). -/
theorem stateGrad_pointwiseHamiltonian_x (F : Fin k → StateVec n → Θ → StateVec n)
    (a : ℝ → StateVec n → Θ → ℝ) (θ : Θ) (t : ℝ)
    (x : StateVec n) (u : ControlVec k) (p : StateVec n)
    (hF : ∀ i : Fin k, DifferentiableAt ℝ (fun z ↦ F i z θ) x)
    (ha : DifferentiableAt ℝ (fun z ↦ a t z θ) x) :
    stateGrad (fun z ↦ pointwiseHamiltonian F a θ t z u p) x =
      (∑ i : Fin k, u i • fderiv ℝ (fun z ↦ F i z θ) x).adjoint p +
        stateGrad (fun z ↦ a t z θ) x := by
  have hsum_fd : HasFDerivAt (fun z ↦ ∑ i : Fin k, u i • F i z θ)
      (∑ i : Fin k, u i • fderiv ℝ (fun z ↦ F i z θ) x) x :=
    HasFDerivAt.fun_sum fun i _ ↦ (hF i).hasFDerivAt.const_smul (u i)
  have h1 : HasFDerivAt (fun z ↦ ⟪p, ∑ i : Fin k, u i • F i z θ⟫_ℝ)
      ((InnerProductSpace.toDual ℝ (StateVec n) p).comp
        (∑ i : Fin k, u i • fderiv ℝ (fun z ↦ F i z θ) x)) x :=
    (InnerProductSpace.toDual ℝ (StateVec n) p).hasFDerivAt.comp x hsum_fd
  have htot : HasFDerivAt (fun z ↦ pointwiseHamiltonian F a θ t z u p)
      (((InnerProductSpace.toDual ℝ (StateVec n) p).comp
        (∑ i : Fin k, u i • fderiv ℝ (fun z ↦ F i z θ) x)) +
        fderiv ℝ (fun z ↦ a t z θ) x) x :=
    h1.add ha.hasFDerivAt
  refine ext_inner_right ℝ fun h ↦ ?_
  rw [stateGrad_def, htot.fderiv, map_add, inner_add_left, inner_add_left,
    InnerProductSpace.toDual_symm_apply, InnerProductSpace.toDual_symm_apply,
    ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.comp_apply,
    InnerProductSpace.toDual_apply_apply, stateGrad_def, InnerProductSpace.toDual_symm_apply]

/-- Box-constrained admissible control set
$\mathcal{U} = \{u \in L^q([0, T], \mathbb{R}^k) \mid u_{\min} \le u_i(t) \le u_{\max}\}$
(`rmk:pmp_connection`, `main.tex:1293`). -/
def boxControlSet (T q : ℝ) (uMin uMax : ℝ) :
    Set (ControlLp T k q) :=
  {u | ∀ᵐ t ∂timeMeasure T, ∀ i : Fin k, uMin ≤ u t i ∧ u t i ≤ uMax}

/-- Explicit box-projection optimality formula (`rmk:pmp_connection`, `main.tex:1310`): for
quadratic control cost $f(t, u) = \frac{1}{2}|u|^2$ ($\eta^\star = u^\star$) and box constraints
$\mathcal{U} = [u_{\min}, u_{\max}]^k$, the normal-cone condition
$-(\lambda^\star + \alpha \eta^\star) \in N_{\mathcal{U}}(u^\star)$ implies the pointwise
projection identity $u^\star_i(t) = \max(u_{\min}, \min(u_{\max}, -\frac{1}{\alpha}
\lambda^\star_i(t)))$ for a.e. $t \in [0, T]$ and all $i = 1, \dots, k$. -/
theorem box_projection_of_normalCone {T q α uMin uMax : ℝ} (hq : 1 < q) (hα : 0 < α)
    (hMinMax : uMin ≤ uMax)
    {uStar : ControlLp T k q} (huStar : uStar ∈ boxControlSet T q uMin uMax)
    {lamStar ηStar : ControlDualLp T k q}
    (hη : (ηStar : ℝ → ControlVec k) =ᵐ[timeMeasure T] (uStar : ℝ → ControlVec k))
    (hnorm : -(lamStar + α • ηStar) ∈ controlNormalCone T k q (boxControlSet T q uMin uMax) uStar) :
    ∀ᵐ t ∂timeMeasure T, ∀ i : Fin k,
      uStar t i = max uMin (min uMax (-(1 / α) * lamStar t i)) := by
  let projCoord (lam : ℝ) : ℝ := max uMin (min uMax (-(1 / α) * lam))
  let projVec (v : ControlVec k) : ControlVec k :=
    (EuclideanSpace.equiv (Fin k) ℝ).symm fun i ↦ projCoord (v i)
  have hproj_cont : Continuous projVec := by
    refine (EuclideanSpace.equiv (Fin k) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
    exact continuous_const.max (continuous_const.min
      (continuous_const.mul (EuclideanSpace.proj (𝕜 := ℝ) i).continuous))
  have hproj_mem_box (v : ControlVec k) (i : Fin k) :
      uMin ≤ projVec v i ∧ projVec v i ≤ uMax :=
    ⟨le_max_left _ _, max_le hMinMax (min_le_left _ _)⟩
  have hproj_bnd : ∀ t : ℝ, ‖projVec (lamStar t)‖ ≤ Real.sqrt k * max |uMin| |uMax| := by
    intro t
    set B := max |uMin| |uMax|
    have hB0 : 0 ≤ B := le_trans (abs_nonneg uMin) (le_max_left _ _)
    rw [EuclideanSpace.norm_eq]
    have hsum : ∑ i : Fin k, ‖projVec (lamStar t) i‖ ^ 2 ≤ (k : ℝ) * B ^ 2 := by
      calc ∑ i : Fin k, ‖projVec (lamStar t) i‖ ^ 2
        _ ≤ ∑ _i : Fin k, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have ⟨h1, h2⟩ := hproj_mem_box (lamStar t) i
            have habs : |projVec (lamStar t) i| ≤ B := abs_le.mpr
              ⟨by linarith [neg_abs_le uMin, le_max_left |uMin| |uMax|],
               by linarith [le_abs_self uMax, le_max_right |uMin| |uMax|]⟩
            have habs_nn := abs_nonneg (projVec (lamStar t) i)
            simpa only [Real.norm_eq_abs] using sq_le_sq' (by linarith) habs
        _ = (k : ℝ) * B ^ 2 := by simp
    calc Real.sqrt (∑ i : Fin k, ‖projVec (lamStar t) i‖ ^ 2)
      _ ≤ Real.sqrt ((k : ℝ) * B ^ 2) := Real.sqrt_le_sqrt hsum
      _ = Real.sqrt k * B := by rw [Real.sqrt_mul (Nat.cast_nonneg k), Real.sqrt_sq hB0]
  have hproj_memLp : MemLp (fun t ↦ projVec (lamStar t)) (ENNReal.ofReal q) (timeMeasure T) :=
    MemLp.of_bound (hproj_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable lamStar))
      (Real.sqrt k * max |uMin| |uMax|) (Eventually.of_forall hproj_bnd)
  let uProj : ControlLp T k q := hproj_memLp.toLp _
  have huProj_box : uProj ∈ boxControlSet T q uMin uMax := by
    filter_upwards [hproj_memLp.coeFn_toLp] with t ht i
    rw [ht]; exact hproj_mem_box (lamStar t) i
  have hnc := (mem_controlNormalCone_iff.mp hnorm) uProj huProj_box
  -- Pointwise algebraic inequality: `-(lam + α x)(p - x) ≥ α (p - x)^2` for `x ∈ [uMin, uMax]`.
  have hscalar (lam x : ℝ) (hx1 : uMin ≤ x) (hx2 : x ≤ uMax) :
      α * (projCoord lam - x) ^ 2 ≤ -((lam + α * x) * (projCoord lam - x)) := by
    set p := projCoord lam
    set z := -(1 / α) * lam
    have hlam : lam = -α * z := by dsimp only [z]; field_simp [hα.ne']
    have hcond : (p - z) * (p - x) ≤ 0 := by
      dsimp only [p, projCoord]
      by_cases hz1 : z ≤ uMin
      · have hmin : min uMax z = z := min_eq_right (hz1.trans hMinMax)
        have hmax : max uMin (min uMax z) = uMin := by rw [hmin]; exact max_eq_left hz1
        rw [hmax]; nlinarith
      · push Not at hz1
        by_cases hz2 : uMax ≤ z
        · have hmin : min uMax z = uMax := min_eq_left hz2
          have hmax : max uMin (min uMax z) = uMax := by rw [hmin]; exact max_eq_right hMinMax
          rw [hmax]; nlinarith
        · push Not at hz2
          have hmin : min uMax z = z := min_eq_right hz2.le
          have hmax : max uMin (min uMax z) = z := by rw [hmin]; exact max_eq_right hz1.le
          rw [hmax]; ring_nf; exact le_rfl
    have hid : -((lam + α * x) * (p - x)) = α * (p - x) ^ 2 - α * ((p - z) * (p - x)) := by
      rw [hlam]; ring
    nlinarith
  have hsq_ae : ∀ᵐ t ∂timeMeasure T,
      α * ∑ i : Fin k, (projCoord (lamStar t i) - uStar t i) ^ 2 ≤
        ⟪(-(lamStar + α • ηStar) : ControlDualLp T k q) t,
          (uProj - uStar : ControlLp T k q) t⟫_ℝ := by
    filter_upwards [huStar, hη, hproj_memLp.coeFn_toLp, Lp.coeFn_sub uProj uStar,
      Lp.coeFn_neg (lamStar + α • ηStar), Lp.coeFn_add lamStar (α • ηStar),
      Lp.coeFn_smul α ηStar] with t hbox hηt hpt hsub hneg hadd hsmul
    rw [hsub, Pi.sub_apply, hpt, hneg, Pi.neg_apply, hadd, Pi.add_apply, hsmul, Pi.smul_apply,
      hηt, inner_neg_left, PiLp.inner_apply, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have ⟨hx1, hx2⟩ := hbox i
    have hsc := hscalar (lamStar t i) (uStar t i) hx1 hx2
    have hpv : (projVec (lamStar t)) i = projCoord (lamStar t i) := by
      simp [projVec]
    have heq : -(((projVec (lamStar t) - uStar t) i) * ((lamStar t + α • uStar t) i)) =
        -((lamStar t i + α * uStar t i) * (projCoord (lamStar t i) - uStar t i)) := by
      simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hpv]
      ring
    simpa only [RCLike.inner_apply, conj_trivial, heq] using hsc
  have _ := holderConjugate_ofReal_conjugateExp hq
  have hinner_int : Integrable (fun t ↦
      ⟪(-(lamStar + α • ηStar) : ControlDualLp T k q) t,
        (uProj - uStar : ControlLp T k q) t⟫_ℝ) (timeMeasure T) :=
    ((Lp.memLp (-(lamStar + α • ηStar))).norm.integrable_mul (Lp.memLp (uProj - uStar)).norm).mono'
      (continuous_inner.comp_aestronglyMeasurable
        ((Lp.aestronglyMeasurable _).prodMk (Lp.aestronglyMeasurable _)))
      (Eventually.of_forall fun t ↦ norm_inner_le_norm _ _)
  have hsq_meas : AEStronglyMeasurable
      (fun t ↦ α * ∑ i : Fin k, (projCoord (lamStar t i) - uStar t i) ^ 2) (timeMeasure T) := by
    have hsum : AEStronglyMeasurable
        (fun t ↦ ∑ i : Fin k, (projCoord (lamStar t i) - uStar t i) ^ 2) (timeMeasure T) := by
      refine (Finset.aestronglyMeasurable_sum (α := ℝ) Finset.univ
        (f := fun (i : Fin k) (t : ℝ) ↦ (projCoord (lamStar t i) - uStar t i) ^ 2)
        fun i _ ↦ ?_).congr (Eventually.of_forall fun t ↦ Finset.sum_apply t Finset.univ _)
      · have h1 : AEStronglyMeasurable (fun t ↦ projCoord (lamStar t i)) (timeMeasure T) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
            (hproj_cont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable lamStar))
        have h2 : AEStronglyMeasurable (fun t ↦ uStar t i) (timeMeasure T) :=
          (EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp_aestronglyMeasurable
            (Lp.aestronglyMeasurable uStar)
        exact (h1.sub h2).pow 2
    exact hsum.const_mul α
  have hsq_nn : ∀ t, 0 ≤ α * ∑ i : Fin k, (projCoord (lamStar t i) - uStar t i) ^ 2 := fun t ↦
    mul_nonneg hα.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hsq_int : Integrable (fun t ↦ α * ∑ i : Fin k, (projCoord (lamStar t i) - uStar t i) ^ 2)
      (timeMeasure T) :=
    hinner_int.norm.mono' hsq_meas (hsq_ae.mono fun t ht ↦ by
      rw [Real.norm_of_nonneg (hsq_nn t)]; exact ht.trans (le_abs_self _))
  have hint_le0 :
      ∫ t, α * ∑ i : Fin k, (projCoord (lamStar t i) - uStar t i) ^ 2 ∂timeMeasure T ≤ 0 :=
    (integral_mono_ae hsq_int hinner_int hsq_ae).trans hnc
  have hint_eq0 :
      ∫ t, α * ∑ i : Fin k, (projCoord (lamStar t i) - uStar t i) ^ 2 ∂timeMeasure T = 0 :=
    le_antisymm hint_le0 (integral_nonneg hsq_nn)
  have hae_zero :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall hsq_nn) hsq_int).mp hint_eq0
  filter_upwards [hae_zero] with t ht i
  have hsum0 : ∑ j : Fin k, (projCoord (lamStar t j) - uStar t j) ^ 2 = 0 := by
    have : α * ∑ j : Fin k, (projCoord (lamStar t j) - uStar t j) ^ 2 = 0 := ht
    exact (mul_eq_zero.mp this).resolve_left hα.ne'
  have hi0 : (projCoord (lamStar t i) - uStar t i) ^ 2 = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum0 i (Finset.mem_univ i)
  linarith [sq_eq_zero_iff.mp hi0]

end PMPConnection

end Papers.arxiv_2605_02791
