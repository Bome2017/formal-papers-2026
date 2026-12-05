module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zichong Ou, Jie Lu, "Robust Distributed
   Nonconvex Optimization Enabling Communication Acceleration and Privacy Protection",
   arXiv:2602.22670, https://arxiv.org/abs/2602.22670. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22670.ErrataHelpers

/-!
# Formalization Notes Counterexamples for RPP Primal–Dual Descent and Rate

Explicit, verified counterexamples on genuine multi-agent Euclidean carriers and graph Laplacians
documenting the primal–dual and convergence-rate discrepancies in *Robust Distributed Nonconvex
Optimization Enabling Communication Acceleration and Privacy Protection* (`arXiv:2602.22670v1`),
formalized in Lean with standard Lean axioms:

* **Variable change `d^k, d̂^k ∈ S^⊥`** (`erratum_variableChange_leaves_consensusOrth`):
  Initializing `d^0, d̂^0 ∈ S^⊥` does not keep `d̂^k` in `S^⊥` for `k ≥ 1` unless `x^{k+1} ∈ S^⊥`.
* **Lemma 1** (`erratum_lemma1_dual_diff_ne`, `erratum_lemma1_k_zero`):
  `ρ ‖x^{k+1}‖_L^2 = ρ ‖d^{k+1} - d^k‖_L^2` fails whenever `η ≠ 0`, and the uncoupled `k = 0`
  step violates the bound even when `η = 0`, `G ≻ 0`, and `B ≻ 0`.
* **Lemma 2** (`erratum_lemma2_k_zero`, `erratum_lemma2_k_one_RppAlg1`):
  The uncoupled `k = 0` step fails when `η = 0`, `B ≻ 0`; at `k = 1` under `RppAlg1` with `η = 0`,
  `σ_e = σ_r = 1/100`, and `B ≻ 0`, literal `(1 - η - σ_e) / 2` and
  `(1/2) ‖Δx^0‖_{σ_r I + σ_e ρ L}^2` terms fail because `‖e^1‖_L^2` is bounded by `σ_e^2 ‖Δx^0‖^2`,
  not `σ_e^2 ‖Δx^0‖_L^2`.
* **Lemma 3** (`erratum_lemma3_k_zero_RppAlg1`, `erratum_lemma3_k_one`):
  All stated conditions hold yet the uncoupled `k = 0` step increases the potential (`P^1 > P^0`),
  and at `k = 1` with `σ_e = 6/25 > 0` the literal matrix LMI without `2 μ_e ρ` fails to force
  potential decrease (`P^2 > P^1`).
* **Theorem 1** (`erratum_theorem1_params_and_rate`):
  The parameter selection rules satisfy every stated inequality with `G ≻ 0` while allowing
  `B` to be indefinite and the sublinear convergence bound to fail at `T = 3`.

## Main declarations

* `erratum_variableChange_leaves_consensusOrth`, `erratum_lemma1_dual_diff_ne`,
  `erratum_lemma1_k_zero`, `erratum_lemma2_k_zero`, `erratum_lemma2_k_one_RppAlg1`,
  `erratum_lemma3_k_zero_RppAlg1`, `erratum_lemma3_k_one`, `erratum_theorem1_params_and_rate`.
-/

@[expose] public section

open scoped InnerProductSpace Matrix MatrixOrder

namespace Papers.arxiv_2602_22670

/-! ### Counterexamples for Variable Change, Lemmas 1–3, and Theorem 1 -/

section CounterexamplesPrimalDual

/-- Counterexample showing that initializing `d⁰, d̂⁰ ∈ S^⊥` does not force `d̂¹ ∈ S^⊥` under the
variable transformation and RPP update. -/
theorem erratum_variableChange_leaves_consensusOrth :
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ u ↦ (1 / 2 : ℝ) * ‖u - e₀‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ u ↦ u - e₀
    let α : ℝ := 1 / 2
    let β : ℝ := 0
    let ρ : ℝ := 1
    let η : ℝ := 0
    IsLocalSmooth (fun _ ↦ (1 : ℝ)) f g ∧
    IsLowerBoundedObj f ∧
    IsConsensusMatrix P ∧
    IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) P ∧
    (matG α β P).PosDef ∧
    (matB α β ρ P).PosDef ∧
    (∃ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r ∧
      dvar 0 ∈ consensusOrth 2 1 ∧
      dhat 0 ∈ consensusOrth 2 1 ∧
      dhat 1 ∉ consensusOrth 2 1 ∧
      ∑ i : Fin 2, dhat 1 i ≠ 0) ∧
    (∀ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
      dvar 0 ∈ consensusOrth 2 1 ∧
      dhat 0 ∈ consensusOrth 2 1 ∧
      dhat 1 ∉ consensusOrth 2 1 ∧
      ∑ i : Fin 2, dhat 1 i ≠ 0) := by
  intro P e₀ f g α β ρ η
  have hSmooth : IsLocalSmooth (fun _ ↦ (1 : ℝ)) f g := ⟨fun _ ↦ zero_lt_one, fun _ ↦ by
    simpa [f, g] using hasLipschitzGrad_quad_shift (E := EuclideanSpace ℝ (Fin 1)) zero_le_one e₀⟩
  have hLB : IsLowerBoundedObj f := isLowerBoundedObj_of_nonneg fun _ u ↦ by dsimp [f]; positivity
  have hG := twoAgent_matG_posDef rfl (α := α) (β := β) (by norm_num) (by norm_num)
  have hB := twoAgent_matB_posDef rfl (α := α) (β := β) (ρ := ρ)
    (by norm_num) (by norm_num) (by norm_num [α, β, ρ])
  have hAll : ∀ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
      dvar 0 ∈ consensusOrth 2 1 ∧ dhat 0 ∈ consensusOrth 2 1 ∧
        dhat 1 ∉ consensusOrth 2 1 ∧ ∑ i : Fin 2, dhat 1 i ≠ 0 := by
    intro x dvar dhat e r hAlg
    have hx1 : x 1 = vecTwoOne (1 / 2) (1 / 2) := by
      have h := rppAlg1_twoAgent_x1 hAlg
      simp only [g, e₀, PiLp.single_apply, Fin.isValue, zero_sub, PiLp.neg_apply, α, β] at h
      rw [h, vecTwoOne_eq_iff]
      constructor <;> norm_num
    have hsum_ne : ∑ i : Fin 2, dhat 1 i ≠ 0 := by
      intro h0
      have hc := congrArg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) h0
      rw [hAlg.dhat_one, hx1, PiLp.zero_apply, Fin.sum_univ_two] at hc
      simp only [PiLp.add_apply, vecTwoOne_apply_zero, vecTwoOne_apply_one] at hc
      norm_num at hc
    exact ⟨by simp [mem_consensusOrth_iff, hAlg.d_zero],
      by simp [mem_consensusOrth_iff, hAlg.dhat_zero],
      fun hmem ↦ hsum_ne (mem_consensusOrth_iff.mp hmem), hsum_ne⟩
  exact ⟨hSmooth, hLB, isConsensusMatrix_twoAgentLap, isNeighborSparse_twoAgentLap, hG, hB,
    rppAlg1_zero_witness g P α β ρ η hAll⟩

/-- Counterexample showing that `ρ ‖x^{k+1}‖_L^2 ≠ ρ ‖d^{k+1} - d^k‖_L^2` when `η ≠ 0`, at both
`k = 0` and `k = 1` (even under `RppAlg1`, `|η| < 1 / 2`, `G ≻ 0`, and `B ≻ 0`). -/
theorem erratum_lemma1_dual_diff_ne :
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f (i : Fin 2) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
      if i = 0 then (1 / 2 : ℝ) * ‖u - e₀‖ ^ 2 else (1 / 2 : ℝ) * ‖u + e₀‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i u ↦ if i = 0 then u - e₀ else u + e₀
    let α : ℝ := 1 / 2
    let β : ℝ := 0
    let ρ : ℝ := 1
    let η : ℝ := 1 / 4
    IsLocalSmooth (fun _ ↦ (1 : ℝ)) f g ∧
    IsLowerBoundedObj f ∧
    IsConsensusMatrix P ∧
    IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) P ∧
    |η| < 1 / 2 ∧
    (matG α β P).PosDef ∧
    (matB α β ρ P).PosDef ∧
    (∃ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r ∧
      ρ * wNorm P (x 1) ≠ ρ * wNorm P (dvar 1 - dvar 0) ∧
      ρ * wNorm P (x 2) ≠ ρ * wNorm P (dvar 2 - dvar 1)) ∧
    (∀ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
      ρ * wNorm P (x 1) ≠ ρ * wNorm P (dvar 1 - dvar 0) ∧
      ρ * wNorm P (x 2) ≠ ρ * wNorm P (dvar 2 - dvar 1)) := by
  intro P e₀ f g α β ρ η
  have hSmooth : IsLocalSmooth (fun _ ↦ (1 : ℝ)) f g := by
    simpa [f, g] using twoAgent_smooth_quad_shift 1 1 zero_lt_one
  have hLB : IsLowerBoundedObj f := isLowerBoundedObj_of_nonneg fun i u ↦ by
    fin_cases i <;> dsimp [f] <;> positivity
  have hG := twoAgent_matG_posDef rfl (α := α) (β := β) (by norm_num) (by norm_num)
  have hB := twoAgent_matB_posDef rfl (α := α) (β := β) (ρ := ρ)
    (by norm_num) (by norm_num) (by norm_num [α, β, ρ])
  have hAll : ∀ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
      ρ * wNorm P (x 1) ≠ ρ * wNorm P (dvar 1 - dvar 0) ∧
      ρ * wNorm P (x 2) ≠ ρ * wNorm P (dvar 2 - dvar 1) := by
    intro x dvar dhat e r hAlg
    have hx1 : x 1 = vecTwoOne (1 / 2) (-(1 / 2)) := by
      have h := rppAlg1_twoAgent_x1_symm (s := 1) hAlg (by simp [g, e₀]) (by simp [g, e₀])
      simpa [α, β] using h
    have hd1 : dvar 1 = vecTwoOne (5 / 8) (-(5 / 8)) := by
      have h := hAlg.d_one
      rw [h, hx1, vecTwoOne_eq_iff]
      simp only [PiLp.smul_apply, smul_eq_mul, vecTwoOne_apply_zero, vecTwoOne_apply_one, η]
      constructor <;> norm_num
    have hx2 : x 2 = vecTwoOne (3 / 16) (-(3 / 16)) := by
      have h := rppIter_twoAgent_step hAlg.iter 1
      obtain ⟨he1, hr1⟩ := rppAlg1_zero_noise_eq hAlg 1
      rw [hx1, hd1, he1, hr1] at h
      simp only [g, e₀, α, β, ρ, ↓reduceIte, one_ne_zero, PiLp.sub_apply, PiLp.add_apply,
        PiLp.zero_apply, vecTwoOne_apply_zero, vecTwoOne_apply_one, PiLp.single_apply,
        Fin.isValue, add_zero] at h
      rw [h, vecTwoOne_eq_iff]
      constructor <;> norm_num
    have hd2 : dvar 2 = vecTwoOne (47 / 64) (-(47 / 64)) := by
      have h := hAlg.iter.dual 1
      rw [hAlg.iter.dualHat 1] at h
      have hdh1 := hAlg.dhat_one
      rw [hx1] at hdh1
      change dvar 2 = dhat 1 + x 2 + η • (dhat 1 + x 2 - dhat 1) at h
      rw [add_sub_cancel_left, hdh1, hx2] at h
      rw [h, vecTwoOne_eq_iff]
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, vecTwoOne_apply_zero,
        vecTwoOne_apply_one, η]
      constructor <;> norm_num
    dsimp only [P]
    rw [← twoAgentLap_def, wNorm_twoAgentLap, wNorm_twoAgentLap, wNorm_twoAgentLap,
      wNorm_twoAgentLap, hAlg.d_zero, sub_zero, hx1, hd1, hx2, hd2]
    simp only [PiLp.sub_apply, vecTwoOne_apply_zero, vecTwoOne_apply_one]
    exact ⟨by norm_num [ρ], by norm_num [ρ]⟩
  exact ⟨hSmooth, hLB, isConsensusMatrix_twoAgentLap, isNeighborSparse_twoAgentLap,
    by norm_num [η], hG, hB, rppAlg1_zero_witness g P α β ρ η hAll⟩

/-- Counterexample showing that Lemma 1 fails at `k = 0` under `RppAlg1` even when `η = 0`,
`G ≻ 0`, and `B ≻ 0`. -/
theorem erratum_lemma1_k_zero :
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i u ↦ if i = 0 then (1 / 2 : ℝ) * ‖u - e₀‖ ^ 2 else (1 / 2 : ℝ) * ‖u + e₀‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i u ↦ if i = 0 then u - e₀ else u + e₀
    let Mbar : ℝ := 1
    let α : ℝ := 6
    let β : ℝ := 11 / 2
    let ρ : ℝ := 11 / 6
    let η : ℝ := 0
    IsLocalSmooth (fun _ ↦ Mbar) f g ∧ IsLowerBoundedObj f ∧
    IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) P ∧
    (matG α β P).PosDef ∧
    ∃ (hP : IsConsensusMatrix P) (hB : (matB α β ρ P).PosDef),
      (∃ x dvar dhat e r : ℕ → AgentVec 2 1,
        RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r ∧
        5 * condKappa hP.isHermitian (by simp) hB.isHermitian ρ *
          (coeffD1 Mbar ρ η 0 0 * wNorm (matB α β ρ P)⁻¹ (x 0 - x 0) +
            wNorm (matB α β ρ P) (wSeq x 0)) < ρ * wNorm P (x 1)) ∧
      (∀ x dvar dhat e r : ℕ → AgentVec 2 1,
        RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
        5 * condKappa hP.isHermitian (by simp) hB.isHermitian ρ *
          (coeffD1 Mbar ρ η 0 0 * wNorm (matB α β ρ P)⁻¹ (x 0 - x 0) +
            wNorm (matB α β ρ P) (wSeq x 0)) < ρ * wNorm P (x 1)) := by
  intro P e₀ f g Mbar α β ρ η
  have hSetup := twoAgent_quad_shift_setup (Mbar := 1) (s := 1) (α := α) (β := β) (ρ := ρ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [α, β, ρ])
  simp only [one_smul] at hSetup
  obtain ⟨hSmooth, hLB, hSp, hG, hP, hB⟩ := hSetup
  have hAll : ∀ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
      5 * condKappa hP.isHermitian (by simp) hB.isHermitian ρ *
        (coeffD1 Mbar ρ η 0 0 * wNorm (matB α β ρ P)⁻¹ (x 0 - x 0) +
          wNorm (matB α β ρ P) (wSeq x 0)) < ρ * wNorm P (x 1) := by
    intro x dvar dhat e r hAlg
    have hx1 : x 1 = vecTwoOne (1 / 2) (-(1 / 2)) := by
      have h := rppAlg1_twoAgent_x1_symm (s := 1) hAlg (by simp [g, e₀]) (by simp [g, e₀])
      rw [h, vecTwoOne_eq_iff]
      constructor <;> norm_num [α, β]
    have hw_seq : wSeq x 0 = x 1 := by
      rw [wSeq_def]
      change (x 1 - x 0) - (x 0 - x 0) = x 1
      rw [hAlg.x_zero, sub_self, sub_zero, sub_zero]
    have hκ : condKappa hP.isHermitian (by simp) hB.isHermitian ρ = 1 / 11 := by
      rw [condKappa_twoAgent rfl hP hB (by norm_num) (by norm_num)]
      norm_num [α, β, ρ]
    rw [sub_self, wNorm_zero, mul_zero, zero_add, hκ, hw_seq]
    dsimp only [P]
    rw [← twoAgentLap_def, matB_twoAgentLap (by norm_num) (by norm_num), wNorm_twoAgentMat,
      wNorm_twoAgentLap, hx1]
    simp only [vecTwoOne_apply_zero, vecTwoOne_apply_one]
    norm_num [α, β, ρ]
  exact ⟨hSmooth, hLB, hSp, hG, hP, hB, rppAlg1_zero_witness g P α β ρ η hAll⟩

/-- Counterexample showing that Lemma 2 fails at `k = 0` under `RppAlg1` even when `η = 0`,
`G ≻ 0`, and `B ≻ 0`. -/
theorem erratum_lemma2_k_zero :
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Mbar : ℝ := 1 / 10
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i u ↦
      if i = 0 then (1 / 20 : ℝ) * ‖u - (10 : ℝ) • e₀‖ ^ 2
      else (1 / 20 : ℝ) * ‖u + (10 : ℝ) • e₀‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun i u ↦
      if i = 0 then (1 / 10 : ℝ) • (u - (10 : ℝ) • e₀)
      else (1 / 10 : ℝ) • (u + (10 : ℝ) • e₀)
    let α : ℝ := 6
    let β : ℝ := 11 / 2
    let ρ : ℝ := 11 / 6
    let η : ℝ := 0
    IsLocalSmooth (fun _ ↦ Mbar) f g ∧
    IsLowerBoundedObj f ∧
    IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) P ∧
    (matG α β P).PosDef ∧
    ∃ (hP : IsConsensusMatrix P) (hB : (matB α β ρ P).PosDef),
      (∃ x dvar dhat e r : ℕ → AgentVec 2 1,
        RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r ∧
        -wNorm (matB α β ρ P + ((1 - η - 0) / 2 * ρ) • P - ((Mbar + 0) / 2) • 1)
            (x 1 - x 0) +
          5 / 2 * condKappa hP.isHermitian (by simp) hB.isHermitian ρ * (2 + η) *
            (coeffD1 Mbar ρ η 0 0 * wNorm (matB α β ρ P)⁻¹ (x 0 - x 0) +
              wNorm (matB α β ρ P) (wSeq x 0)) -
          η * ρ / 2 * wNorm P (x 0) +
          1 / 2 * wNorm ((0 : ℝ) • 1 + ((0 : ℝ) * ρ) • P) (x 0 - x 0) <
        augLag f P ρ (x 1) (dvar 1) - augLag f P ρ (x 0) (dvar 0)) ∧
      (∀ x dvar dhat e r : ℕ → AgentVec 2 1,
        RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
        -wNorm (matB α β ρ P + ((1 - η - 0) / 2 * ρ) • P - ((Mbar + 0) / 2) • 1)
            (x 1 - x 0) +
          5 / 2 * condKappa hP.isHermitian (by simp) hB.isHermitian ρ * (2 + η) *
            (coeffD1 Mbar ρ η 0 0 * wNorm (matB α β ρ P)⁻¹ (x 0 - x 0) +
              wNorm (matB α β ρ P) (wSeq x 0)) -
          η * ρ / 2 * wNorm P (x 0) +
          1 / 2 * wNorm ((0 : ℝ) • 1 + ((0 : ℝ) * ρ) • P) (x 0 - x 0) <
        augLag f P ρ (x 1) (dvar 1) - augLag f P ρ (x 0) (dvar 0)) := by
  intro P e₀ Mbar f g α β ρ η
  have hSetup := twoAgent_quad_shift_setup (Mbar := 1 / 10) (s := 10) (α := α) (β := β) (ρ := ρ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [α, β, ρ])
  rw [show (1 / 10 : ℝ) / 2 = 1 / 20 by norm_num] at hSetup
  obtain ⟨hSmooth, hLB, hSp, hG, hP, hB⟩ := hSetup
  have hAll : ∀ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
      -wNorm (matB α β ρ P + ((1 - η - 0) / 2 * ρ) • P - ((Mbar + 0) / 2) • 1)
          (x 1 - x 0) +
        5 / 2 * condKappa hP.isHermitian (by simp) hB.isHermitian ρ * (2 + η) *
          (coeffD1 Mbar ρ η 0 0 * wNorm (matB α β ρ P)⁻¹ (x 0 - x 0) +
            wNorm (matB α β ρ P) (wSeq x 0)) -
        η * ρ / 2 * wNorm P (x 0) +
        1 / 2 * wNorm ((0 : ℝ) • 1 + ((0 : ℝ) * ρ) • P) (x 0 - x 0) <
      augLag f P ρ (x 1) (dvar 1) - augLag f P ρ (x 0) (dvar 0) := by
    intro x dvar dhat e r hAlg
    have hx1 : x 1 = vecTwoOne (1 / 2) (-(1 / 2)) := by
      have h := rppAlg1_twoAgent_x1_symm (s := 1) hAlg
        (by simp [g, e₀]) (by simp [g, e₀])
      rw [h, vecTwoOne_eq_iff]
      constructor <;> norm_num [α, β]
    have hd1 : dvar 1 = vecTwoOne (1 / 2) (-(1 / 2)) := by
      simpa [hx1] using rppIter_twoAgent_dual_zero_eta0 hAlg.iter hAlg.dhat_zero
    have hw_seq : wSeq x 0 = x 1 := by
      rw [wSeq_def]
      change (x 1 - x 0) - (x 0 - x 0) = x 1
      rw [hAlg.x_zero, sub_self, sub_zero, sub_zero]
    have hκ : condKappa hP.isHermitian (by simp) hB.isHermitian ρ = 1 / 11 := by
      rw [condKappa_twoAgent rfl hP hB (by norm_num) (by norm_num)]
      norm_num [α, β, ρ]
    rw [hκ]
    dsimp only [P]
    rw [← twoAgentLap_def, augLag_twoAgent, augLag_twoAgent, hAlg.x_zero, hAlg.d_zero, sub_self,
      wNorm_zero, wNorm_zero, sub_zero, hw_seq, matB_twoAgentLap (by norm_num) (by norm_num)]
    simp only [wNorm_sub_matrix, wNorm_add_matrix, wNorm_smul_matrix, wNorm_one,
      wNorm_twoAgentMat, wNorm_twoAgentLap, norm_sq_agentVec_two_one, hx1, hd1, f, e₀, ↓reduceIte,
      one_ne_zero, PiLp.zero_apply, vecTwoOne_apply_zero, vecTwoOne_apply_one,
      norm_sq_sub_smul_e0, norm_sq_add_smul_e0]
    norm_num [Mbar, α, β, ρ, η]
  exact ⟨hSmooth, hLB, hSp, hG, hP, hB, rppAlg1_zero_witness g P α β ρ η hAll⟩

/-- Counterexample showing that at `k = 1` under `RppAlg1`, `η = 0`, `σ_e = σ_r = 1 / 100 > 0`,
and `B ≻ 0`, the literal Lemma 2 bound fails because `(1/2)‖Δx^0‖_{σ_r I + σ_e ρ L}^2` uses
`‖e^1‖_L^2 ≤ σ_e^2 ‖Δx^0‖^2` rather than `σ_e^2 ‖Δx^0‖_L^2`. -/
theorem erratum_lemma2_k_one_RppAlg1 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Mbar : ℝ := 1 / 100
    let b : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ (if i = 0 then (-1 : ℝ) else 2) • e₀
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i u ↦ (Mbar / 2) * ‖u‖ ^ 2 + ⟪b i, u⟫_ℝ
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i u ↦ Mbar • u + b i
    let α : ℝ := 1 / 5
    let β : ℝ := 39 / 200
    let ρ : ℝ := 199
    let η : ℝ := 0
    let σe : ℝ := 1 / 100
    let σr : ℝ := 1 / 100
    IsLocalSmooth (fun _ ↦ Mbar) f g ∧ IsLowerBoundedObj f ∧
    IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) P ∧
    |η| + 2 * σe < 1 / 2 ∧
    0 < σe ∧
    0 < σr ∧
    (matG α β P).PosDef ∧
    ∃ (hP : IsConsensusMatrix P) (hB : (matB α β ρ P).PosDef),
      ∃ x dvar dhat e r : ℕ → AgentVec 2 1,
        RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r ∧
        -wNorm (matB α β ρ P + ((1 - η - σe) / 2 * ρ) • P - ((Mbar + σr) / 2) • 1)
            (x 2 - x 1) +
          5 / 2 * condKappa hP.isHermitian (by simp) hB.isHermitian ρ * (2 + η) *
            (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x 1 - x 0) +
              wNorm (matB α β ρ P) (wSeq x 1)) -
          η * ρ / 2 * wNorm P (x 1) +
          1 / 2 * wNorm (σr • 1 + (σe * ρ) • P) (x 1 - x 0) <
        augLag f P ρ (x 2) (dvar 2) - augLag f P ρ (x 1) (dvar 1) := by
  intro P e₀ Mbar b f g α β ρ η σe σr
  have hSmooth := twoAgent_smooth_quad_lin Mbar (by norm_num [Mbar]) b
  have hLB := isLowerBoundedObj_quad_lin_two (Mbar := Mbar) (by norm_num [Mbar]) b
  have hP : IsConsensusMatrix P := isConsensusMatrix_twoAgentLap
  have hG := twoAgent_matG_posDef (P := P) rfl (α := α) (β := β) (by norm_num) (by norm_num)
  have hB := twoAgent_matB_posDef (P := P) rfl (α := α) (β := β) (ρ := ρ)
    (by norm_num) (by norm_num) (by norm_num [α, β, ρ])
  let e : ℕ → AgentVec 2 1 := fun k ↦ if k = 1 then vecTwoOne (37 / 40000) (-(43 / 50000)) else 0
  let r : ℕ → AgentVec 2 1 := fun k ↦
    if k = 1 then vecTwoOne (-(37 / 40000)) (-(43 / 50000)) else 0
  let st := rppStateSeq g P (matG α β P) ρ η 0 0 0 e r
  let x : ℕ → AgentVec 2 1 := fun k ↦ (st k).1
  let dvar : ℕ → AgentVec 2 1 := fun k ↦ (st k).2.1
  let dhat : ℕ → AgentVec 2 1 := fun k ↦ (st k).2.2
  have hIter : RppIter g P (matG α β P) ρ η x dvar dhat e r :=
    rppStateSeq_rppIter _ _ _ _ _ _ _ _ _ _
  have hx0 : x 0 = 0 := rfl
  have hd0 : dvar 0 = 0 := rfl
  have hdh0 : dhat 0 = 0 := rfl
  have he0 : e 0 = 0 := by simp [e]
  have hr0 : r 0 = 0 := by simp [r]
  have hx1 : x 1 = vecTwoOne (-(37 / 400)) (-(43 / 400)) := by
    have h := rppIter_twoAgent_step hIter 0
    simp only [hx0, hd0, he0, hr0, g, b, e₀, α, β, ρ, PiLp.zero_apply, smul_zero, zero_add,
      PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, Fin.isValue, ↓reduceIte,
      one_ne_zero] at h
    rw [h, vecTwoOne_eq_iff]
    constructor <;> norm_num
  have hd1 : dvar 1 = vecTwoOne (-(37 / 400)) (-(43 / 400)) := by
    simpa [hx1] using rppIter_twoAgent_dual_zero_eta0 hIter hdh0
  have hx2 : x 2 = vecTwoOne (-(801739 / 4000000)) (-(795233 / 4000000)) := by
    have h := rppIter_twoAgent_step hIter 1
    rw [hx1, hd1] at h
    simp only [e, r, ↓reduceIte, g, b, e₀, Mbar, α, β, ρ, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.single_apply, Fin.isValue, one_ne_zero,
      vecTwoOne_apply_zero, vecTwoOne_apply_one] at h
    rw [h, vecTwoOne_eq_iff]
    constructor <;> norm_num
  have hd2 : dvar 2 = vecTwoOne (-(1171739 / 4000000)) (-(1225233 / 4000000)) := by
    have h := rppIter_twoAgent_dual_one_eta0 hIter hdh0
    rw [h, hx1, hx2, vecTwoOne_eq_iff]
    simp only [PiLp.add_apply, vecTwoOne_apply_zero, vecTwoOne_apply_one]
    constructor <;> norm_num
  have hNoise : PrivacyNoiseCond σe σr x e r := by
    refine privacyNoiseCond_supp_one (by norm_num [σe]) (by norm_num [σr]) x e r he0 hr0
      (fun k hk ↦ by simp [e, show k ≠ 1 by omega]) (fun k hk ↦ by simp [r, show k ≠ 1 by omega])
      ?_ ?_ ?_ ?_
    · intro i; rw [hx0, hx1, norm_vec_diff_coord]
      fin_cases i
      · simp only [e, ↓reduceIte, norm_vecTwoOne_apply, PiLp.zero_apply, sub_zero]
        norm_num [σe]
      · simp only [e, Fin.isValue, Fin.reduceFinMk, one_ne_zero, ↓reduceIte,
          norm_vecTwoOne_apply, vecTwoOne_apply_one, PiLp.zero_apply, sub_zero]
        norm_num [σe]
    · intro i; rw [hx1, hx2, norm_vec_diff_coord]
      fin_cases i
      · simp only [e, ↓reduceIte, norm_vecTwoOne_apply]
        norm_num [σe]
      · simp only [e, Fin.isValue, Fin.reduceFinMk, one_ne_zero, ↓reduceIte,
          norm_vecTwoOne_apply, vecTwoOne_apply_one]
        norm_num [σe]
    · intro i; rw [hx0, hx1, norm_vec_diff_coord]
      fin_cases i
      · simp only [r, ↓reduceIte, norm_vecTwoOne_apply, PiLp.zero_apply, sub_zero]
        norm_num [σr]
      · simp only [r, Fin.isValue, Fin.reduceFinMk, one_ne_zero, ↓reduceIte,
          norm_vecTwoOne_apply, vecTwoOne_apply_one, PiLp.zero_apply, sub_zero]
        norm_num [σr]
    · intro i; rw [hx1, hx2, norm_vec_diff_coord]
      fin_cases i
      · simp only [r, ↓reduceIte, norm_vecTwoOne_apply]
        norm_num [σr]
      · simp only [r, Fin.isValue, Fin.reduceFinMk, one_ne_zero, ↓reduceIte,
          norm_vecTwoOne_apply, vecTwoOne_apply_one]
        norm_num [σr]
  have hκ : condKappa hP.isHermitian (by simp) hB.isHermitian ρ = 5 / 199 := by
    rw [condKappa_twoAgent (P := P) rfl hP hB (by norm_num) (by norm_num)]
    norm_num [α, β, ρ]
  have hRHS_lt :
      -wNorm (matB α β ρ P + ((1 - η - σe) / 2 * ρ) • P - ((Mbar + σr) / 2) • 1)
          (x 2 - x 1) +
        5 / 2 * condKappa hP.isHermitian (by simp) hB.isHermitian ρ * (2 + η) *
          (coeffD1 Mbar ρ η σe σr * wNorm (matB α β ρ P)⁻¹ (x 1 - x 0) +
            wNorm (matB α β ρ P) (wSeq x 1)) -
        η * ρ / 2 * wNorm P (x 1) +
        1 / 2 * wNorm (σr • 1 + (σe * ρ) • P) (x 1 - x 0) <
      augLag f P ρ (x 2) (dvar 2) - augLag f P ρ (x 1) (dvar 1) := by
    rw [hκ]
    dsimp only [P]
    rw [← twoAgentLap_def, augLag_twoAgent, augLag_twoAgent, coeffD1_def, wSeq_succ, hx0,
      sub_zero, inv_matB_twoAgentLap (by norm_num) (by norm_num) (by norm_num [α, β, ρ]),
      matB_twoAgentLap (by norm_num) (by norm_num)]
    simp only [wNorm_sub_matrix, wNorm_add_matrix, wNorm_smul_matrix, wNorm_one,
      wNorm_twoAgentMat, wNorm_twoAgentLap, norm_sq_agentVec_two_one, hx1, hx2, hd1, hd2,
      f, b, e₀, Mbar, ↓reduceIte, one_ne_zero, norm_sq_vec, inner_smul_e0,
      PiLp.sub_apply, vecTwoOne_apply_zero, vecTwoOne_apply_one]
    norm_num [α, β, ρ, η, σe, σr]
  exact ⟨hSmooth, hLB, isNeighborSparse_twoAgentLap, by norm_num [η, σe], by norm_num [σe],
    by norm_num [σr], hG, hP, hB, x, dvar, dhat, e, r,
    ⟨hIter, hNoise, hx0, hd0, hdh0, he0, hr0⟩, hRHS_lt⟩

/-- Counterexample showing that Lemma 3 fails at `k = 0` under `RppAlg1` even when `η = 0`,
`σ_e = σ_r = 0`, `(33)–(35)` hold, `G ≻ 0`, and `B ≻ 0`. -/
theorem erratum_lemma3_k_zero_RppAlg1 :
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f (i : Fin 2) (u : EuclideanSpace ℝ (Fin 1)) : ℝ :=
      if i = 0 then (1 / 2 : ℝ) * ‖u - e₀‖ ^ 2 else (1 / 2 : ℝ) * ‖u + e₀‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i u ↦ if i = 0 then u - e₀ else u + e₀
    let Mbar : ℝ := 1
    let c : ℝ := 12
    let ρ : ℝ := 150
    let α : ℝ := 1 / 100
    let β : ℝ := 1 / 200
    let η : ℝ := 0
    IsLocalSmooth (fun _ ↦ Mbar) f g ∧ IsLowerBoundedObj f ∧
    IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) P ∧
    (matG α β P).PosDef ∧
    ∃ (hP : IsConsensusMatrix P) (hB : (matB α β ρ P).PosDef),
      |η| + 2 * (0 : ℝ) < 1 / 2 ∧
      condKappa hP.isHermitian (by simp) hB.isHermitian ρ ≤
        c * coeffD2 hP.isHermitian (by simp) η /
          Matrix.secondSmallestEigenvalue hP.isHermitian (by simp) ∧
      ((1 / 2 : ℝ) • matB α β ρ P -
        ((1 + 2 * c) / 2 * (Mbar + 2 * 0)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (5 * coeffD1 Mbar ρ η 0 0 * c / 12) • (matB α β ρ P)⁻¹).PosSemidef ∧
      (∃ x dvar dhat e r : ℕ → AgentVec 2 1,
        RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r ∧
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
          (x 0) (x 0) (dvar 0) = stackedObj f 0 ∧
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
          (x 0) (x 0) (dvar 0) <
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
          (x 1) (x 0) (dvar 1)) ∧
      (∀ x dvar dhat e r : ℕ → AgentVec 2 1,
        RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
          (x 0) (x 0) (dvar 0) = stackedObj f 0 ∧
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
          (x 0) (x 0) (dvar 0) <
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
          (x 1) (x 0) (dvar 1)) := by
  intro P e₀ f g Mbar c ρ α β η
  have hSetup := twoAgent_quad_shift_setup (Mbar := 1) (s := 1) (α := α) (β := β) (ρ := ρ)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num [α, β, ρ])
  simp only [one_smul] at hSetup
  obtain ⟨hSmooth, hLB, hSp, hG, hP, hB⟩ := hSetup
  have hκ : condKappa hP.isHermitian (by simp) hB.isHermitian ρ = 2 / 3 := by
    rw [condKappa_twoAgent rfl hP hB (by norm_num) (by norm_num)]
    norm_num [α, β, ρ]
  have h34 : condKappa hP.isHermitian (by simp) hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian (by simp) η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simp) := by
    have hlamP2 : Matrix.secondSmallestEigenvalue hP.isHermitian (by simp) = 1 :=
      secondSmallestEigenvalue_twoAgentLap
    rw [hκ, coeffD2_def, hlamP2]
    norm_num [c, η]
  have h35 : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * 0)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (5 * coeffD1 Mbar ρ η 0 0 * c / 12) • (matB α β ρ P)⁻¹).PosSemidef := by
    dsimp only [P]
    rw [← twoAgentLap_def,
      inv_matB_twoAgentLap (by norm_num) (by norm_num) (by norm_num [α, β, ρ]),
      matB_twoAgentLap (by norm_num) (by norm_num),
      twoAgentMat_smul, twoAgentMat_one, twoAgentMat_smul, twoAgentMat_sub, twoAgentMat_sub]
    refine twoAgentMat_posSemidef ?_ ?_ <;> norm_num [coeffD1_def, Mbar, c, ρ, α, β, η]
  have hAll : ∀ x dvar dhat e r : ℕ → AgentVec 2 1,
      RppAlg1 g P (matG α β P) ρ η 0 0 x dvar dhat e r →
      paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
        (x 0) (x 0) (dvar 0) = stackedObj f 0 ∧
      paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
        (x 0) (x 0) (dvar 0) <
      paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
        (x 1) (x 0) (dvar 1) := by
    intro x dvar dhat e r hAlg
    have hx1 : x 1 = vecTwoOne (1 / 200) (-(1 / 200)) := by
      have h := rppAlg1_twoAgent_x1_symm (s := 1) hAlg
        (by simp [g, e₀]) (by simp [g, e₀])
      rw [h, vecTwoOne_eq_iff]
      constructor <;> norm_num [α, β]
    have hd1 : dvar 1 = vecTwoOne (1 / 200) (-(1 / 200)) := by
      simpa [hx1] using rppIter_twoAgent_dual_zero_eta0 hAlg.iter hAlg.dhat_zero
    have hP0 : paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
        (x 0) (x 0) (dvar 0) = stackedObj f 0 := by
      simp [paperPotential_def, augLag_def, hAlg.x_zero, hAlg.d_zero]
    have hP1 : paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
        (x 0) (x 0) (dvar 0) <
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η 0 0 c
          (x 1) (x 0) (dvar 1) := by
      rw [hP0, paperPotential_def, hκ]
      rw [augLag_twoAgent, hAlg.x_zero, sub_zero,
        inv_matB_twoAgentLap (by norm_num) (by norm_num) (by norm_num [α, β, ρ]),
        matB_twoAgentLap (by norm_num) (by norm_num)]
      simp only [wNorm_add_matrix, wNorm_smul_matrix, wNorm_one, wNorm_twoAgentMat,
        wNorm_twoAgentLap, norm_sq_agentVec_two_one, stackedObj_def, Fin.sum_univ_two,
        f, e₀, ↓reduceIte, one_ne_zero, norm_sq_vec, vecTwoOne_apply_zero,
        vecTwoOne_apply_one, PiLp.zero_apply, coeffD1_def, hx1, hd1]
      norm_num [Mbar, c, ρ, α, β, η]
    exact ⟨hP0, hP1⟩
  exact ⟨hSmooth, hLB, hSp, hG, hP, hB, by norm_num [η], h34, h35,
    rppAlg1_zero_witness g P α β ρ η hAll⟩

/-- Counterexample showing that at `k = 1`, when `σ_e > 0`, the literal LMI (35) without
`2 μ_e ρ` fails to imply `P^2 - P^1 ≤ -(1/4) ‖x^2 - x^1‖^2_{B+ρ L} - (c/12) ‖w^2‖_B^2`
(in fact `P^2 > P^1`). -/
theorem erratum_lemma3_k_one :
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let Mbar : ℝ := 1 / 1000
    let b0 : ℝ := -(1299999 / 10000)
    let b1 : ℝ := -(700001 / 10000)
    let b : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun i ↦ (if i = 0 then b0 else b1) • e₀
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ := fun i u ↦ (Mbar / 2) * ‖u‖ ^ 2 + ⟪b i, u⟫_ℝ
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i u ↦ Mbar • u + b i
    let η : ℝ := 0
    let σe : ℝ := 6 / 25
    let σr : ℝ := 1 / 1000
    let c : ℝ := 1000
    let ρ : ℝ := 10
    let α : ℝ := 1 / 100
    let β : ℝ := 21 / 3100
    IsLocalSmooth (fun _ ↦ Mbar) f g ∧ IsLowerBoundedObj f ∧
    IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) P ∧
    (matG α β P).PosDef ∧
    ∃ (hP : IsConsensusMatrix P) (hB : (matB α β ρ P).PosDef),
      |η| + 2 * σe < 1 / 2 ∧
      0 ≤ σr ∧
      condKappa hP.isHermitian (by simp) hB.isHermitian ρ ≤
        c * coeffD2 hP.isHermitian (by simp) η /
          Matrix.secondSmallestEigenvalue hP.isHermitian (by simp) ∧
      ((1 / 2 : ℝ) • matB α β ρ P -
        ((1 + 2 * c) / 2 * (Mbar + 2 * σr)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
        (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef ∧
      ∃ x dvar dhat e r : ℕ → AgentVec 2 1,
        RppIter g P (matG α β P) ρ η x dvar dhat e r ∧
        dvar 0 ∈ consensusOrth 2 1 ∧
        dhat 0 ∈ consensusOrth 2 1 ∧
        PrivacyNoiseCond σe σr x e r ∧
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η σe σr c
          (x 1) (x 0) (dvar 1) <
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η σe σr c
          (x 2) (x 1) (dvar 2) ∧
        -(1 / 4 : ℝ) * wNorm (matB α β ρ P + ρ • P) (x 2 - x 1) -
          (c / 12) * wNorm (matB α β ρ P) (wSeq x 1) <
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η σe σr c
          (x 2) (x 1) (dvar 2) -
        paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η σe σr c
          (x 1) (x 0) (dvar 1) := by
  intro P e₀ Mbar b0 b1 b f g η σe σr c ρ α β
  have hSmooth := twoAgent_smooth_quad_lin Mbar (by norm_num [Mbar]) b
  have hLB := isLowerBoundedObj_quad_lin_two (Mbar := Mbar) (by norm_num [Mbar]) b
  have hP : IsConsensusMatrix P := isConsensusMatrix_twoAgentLap
  have hG := twoAgent_matG_posDef (P := P) rfl (α := α) (β := β) (by norm_num) (by norm_num)
  have hB := twoAgent_matB_posDef (P := P) rfl (α := α) (β := β) (ρ := ρ)
    (by norm_num) (by norm_num) (by norm_num [α, β, ρ])
  have hκ : condKappa hP.isHermitian (by simp) hB.isHermitian ρ = 30 := by
    rw [condKappa_twoAgent (P := P) rfl hP hB (by norm_num) (by norm_num)]
    norm_num [α, β, ρ]
  have h34 : condKappa hP.isHermitian (by simp) hB.isHermitian ρ ≤
      c * coeffD2 hP.isHermitian (by simp) η /
        Matrix.secondSmallestEigenvalue hP.isHermitian (by simp) := by
    have hlamP2 : Matrix.secondSmallestEigenvalue hP.isHermitian (by simp) = 1 :=
      secondSmallestEigenvalue_twoAgentLap
    rw [hκ, coeffD2_def, hlamP2]
    norm_num [c, η]
  have h35 : ((1 / 2 : ℝ) • matB α β ρ P -
      ((1 + 2 * c) / 2 * (Mbar + 2 * σr)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) -
      (5 * coeffD1 Mbar ρ η σe σr * c / 12) • (matB α β ρ P)⁻¹).PosSemidef := by
    dsimp only [P]
    rw [← twoAgentLap_def,
      inv_matB_twoAgentLap (by norm_num) (by norm_num) (by norm_num [α, β, ρ]),
      matB_twoAgentLap (by norm_num) (by norm_num),
      twoAgentMat_smul, twoAgentMat_one, twoAgentMat_smul, twoAgentMat_sub, twoAgentMat_sub]
    refine twoAgentMat_posSemidef ?_ ?_ <;> norm_num [coeffD1_def, Mbar, σe, σr, c, ρ, α, β, η]
  let x₀Init : AgentVec 2 1 := vecTwoOne (-(1 / 10)) (1 / 10)
  let e : ℕ → AgentVec 2 1 := fun k ↦ if k = 1 then vecTwoOne (-(33 / 125)) (243 / 1250) else 0
  let st := rppStateSeq g P (matG α β P) ρ η x₀Init 0 0 e (fun _ ↦ 0)
  let x : ℕ → AgentVec 2 1 := fun k ↦ (st k).1
  let dvar : ℕ → AgentVec 2 1 := fun k ↦ (st k).2.1
  let dhat : ℕ → AgentVec 2 1 := fun k ↦ (st k).2.2
  have hIter : RppIter g P (matG α β P) ρ η x dvar dhat e (fun _ ↦ 0) :=
    rppStateSeq_rppIter _ _ _ _ _ _ _ _ _ _
  have hx0 : x 0 = x₀Init := rfl
  have hd0 : dvar 0 = 0 := rfl
  have hdh0 : dhat 0 = 0 := rfl
  have hx1 : x 1 = vecTwoOne 1 1 := by
    have h := rppIter_twoAgent_step hIter 0
    rw [hx0, hd0] at h
    simp only [x₀Init, e, g, b, b0, b1, e₀, Mbar, α, β, ρ, PiLp.zero_apply,
      vecTwoOne_apply_zero, vecTwoOne_apply_one, PiLp.single_apply, Fin.isValue,
      ↓reduceIte, one_ne_zero, zero_ne_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    rw [h, vecTwoOne_eq_iff]
    constructor <;> norm_num
  have hd1 : dvar 1 = vecTwoOne 1 1 := by
    simpa [hx1] using rppIter_twoAgent_dual_zero_eta0 hIter hdh0
  have hx2 : x 2 = vecTwoOne (815361 / 387500) (117541 / 62000) := by
    have h := rppIter_twoAgent_step hIter 1
    rw [hx1, hd1] at h
    simp only [e, ↓reduceIte, g, b, b0, b1, e₀, Mbar, α, β, ρ, PiLp.zero_apply,
      PiLp.single_apply, Fin.isValue, one_ne_zero, vecTwoOne_apply_zero,
      vecTwoOne_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at h
    rw [h, vecTwoOne_eq_iff]
    constructor <;> norm_num
  have hd2 : dvar 2 = vecTwoOne (1202861 / 387500) (179541 / 62000) := by
    have h := rppIter_twoAgent_dual_one_eta0 hIter hdh0
    rw [h, hx1, hx2, vecTwoOne_eq_iff]
    simp only [PiLp.add_apply, vecTwoOne_apply_zero, vecTwoOne_apply_one]
    constructor <;> norm_num
  have hNoise : PrivacyNoiseCond σe σr x e (fun _ ↦ 0) := by
    refine privacyNoiseCond_supp_one (by norm_num [σe]) (by norm_num [σr]) x e (fun _ ↦ 0)
      (by simp [e]) rfl (fun k hk ↦ by simp [e, show k ≠ 1 by omega]) (fun _ _ ↦ rfl)
      ?_ ?_ (fun _ ↦ by simp only [PiLp.zero_apply, norm_zero]; positivity)
      (fun _ ↦ by simp only [PiLp.zero_apply, norm_zero]; positivity)
    · intro i
      rw [hx0, hx1, norm_vec_diff_coord]
      fin_cases i
      · simp only [e, ↓reduceIte, norm_vecTwoOne_apply, x₀Init]
        norm_num [σe]
      · simp only [e, Fin.isValue, Fin.reduceFinMk, one_ne_zero, ↓reduceIte,
          norm_vecTwoOne_apply, x₀Init, vecTwoOne_apply_one]
        norm_num [σe]
    · intro i
      rw [hx1, hx2, norm_vec_diff_coord]
      fin_cases i
      · simp only [e, ↓reduceIte, norm_vecTwoOne_apply]
        norm_num [σe]
      · simp only [e, Fin.isValue, Fin.reduceFinMk, one_ne_zero, ↓reduceIte,
          norm_vecTwoOne_apply, vecTwoOne_apply_one]
        norm_num [σe]
  have hP1_lt_P2 :
      paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η σe σr c
        (x 1) (x 0) (dvar 1) <
      paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η σe σr c
        (x 2) (x 1) (dvar 2) := by
    rw [paperPotential_def, paperPotential_def, hκ]
    dsimp only [P]
    rw [← twoAgentLap_def, augLag_twoAgent, augLag_twoAgent,
      inv_matB_twoAgentLap (by norm_num) (by norm_num) (by norm_num [α, β, ρ]),
      matB_twoAgentLap (by norm_num) (by norm_num)]
    simp only [wNorm_add_matrix, wNorm_smul_matrix, wNorm_one, wNorm_twoAgentMat,
      wNorm_twoAgentLap, norm_sq_agentVec_two_one, coeffD1_def, hx0, hx1, hx2, hd1, hd2,
      f, b, b0, b1, e₀, Mbar, ↓reduceIte, one_ne_zero, norm_sq_vec, inner_smul_e0,
      PiLp.sub_apply, vecTwoOne_apply_zero, vecTwoOne_apply_one, x₀Init]
    norm_num [σe, σr, c, ρ, α, β, η]
  have hNot36 :
      -(1 / 4 : ℝ) * wNorm (matB α β ρ P + ρ • P) (x 2 - x 1) -
        (c / 12) * wNorm (matB α β ρ P) (wSeq x 1) <
      paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η σe σr c
        (x 2) (x 1) (dvar 2) -
      paperPotential f hP.isHermitian (by simp) hB.isHermitian Mbar ρ η σe σr c
        (x 1) (x 0) (dvar 1) := by
    have hw1 : 0 ≤ wNorm (matB α β ρ P + ρ • P) (x 2 - x 1) := wNorm_nonneg
      (hB.posSemidef.add (hP.posSemidef.smul (by norm_num [ρ] : (0 : ℝ) ≤ ρ))) (x 2 - x 1)
    have hw2 : 0 ≤ wNorm (matB α β ρ P) (wSeq x 1) := wNorm_nonneg hB.posSemidef (wSeq x 1)
    linarith
  exact ⟨hSmooth, hLB, isNeighborSparse_twoAgentLap, hG, hP, hB, by norm_num [η, σe],
    by norm_num [σr], h34, h35, x, dvar, dhat, e, (fun _ ↦ 0), hIter,
    by simp [mem_consensusOrth_iff, hd0], by simp [mem_consensusOrth_iff, hdh0], hNoise,
    hP1_lt_P2, hNot36⟩

/-- Counterexample showing that equations (38)–(41) are satisfied with `G ≻ 0` while `B` fails to
be positive semidefinite and the Theorem 1 sublinear rate bound (42) fails at `T = 3`. -/
theorem erratum_theorem1_params_and_rate :
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 / 2 : ℝ) • (⊤ : SimpleGraph (Fin 2)).lapMatrix ℝ
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun i u ↦ if i = 0 then (1 / 2 : ℝ) * ‖u - e₀‖ ^ 2 else (1 / 2 : ℝ) * ‖u + e₀‖ ^ 2
    let g : Fin 2 → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
      fun i u ↦ if i = 0 then u - e₀ else u + e₀
    let η : ℝ := 0
    let σr : ℝ := 1
    let σe : ℝ := 1 / (10 ^ 6 : ℝ)
    let Mbar : ℝ := 1
    let Δ : ℝ := 2
    let c : ℝ := 4000
    let ρ : ℝ := 10 ^ 8
    let α : ℝ := 1 / 37600
    let β : ℝ := α / 2
    IsLocalSmooth (fun _ ↦ Mbar) f g ∧ IsLowerBoundedObj f ∧
    IsNeighborSparse (⊤ : SimpleGraph (Fin 2)) P ∧
    (matG α β P).PosDef ∧
    ∃ (hP : IsConsensusMatrix P),
      let d2 := coeffD2 hP.isHermitian (by simp) η
      let d1 := coeffD1 Mbar ρ η σe σr
      let d3 := (d2 * c + 1) ^ 2 / Δ ^ 2 - 20 * c / 3
      let d4 := 2 * (c * d2 + 1) * (1 + 2 * c) * (Mbar + 2 * σr) / Δ
      let d5 := 10 * c * Mbar ^ 2 / 3
      let d6 := (1 + 2 * c) * (Mbar + 2 * σr)
      let ξ1 := (d6 + Real.sqrt (d6 ^ 2 + 8 * d1 * c / 3)) / 2
      |η| < 1 / 2 ∧
      0 < σr ∧
      0 ≤ σe ∧
      σe < 1 / 4 - |η| / 2 ∧
      1 < Δ ∧
      20 * Δ ^ 2 / (3 * d2 ^ 2) < c ∧
      0 < d3 ∧
      (d4 + Real.sqrt (d4 ^ 2 + 4 * d3 * d5)) / (2 * d3) < ρ ∧
      ξ1 < α⁻¹ ∧
      α⁻¹ < Δ * ξ1 ∧
      β = α / 2 ∧
      ¬ (matB α β ρ P).PosSemidef ∧
      ∃ x dvar dhat e r : ℕ → AgentVec 2 1,
        RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat e r ∧
        let C1 := stackedObj f (x 1) - optVal f + (2 / Mbar) * ‖stackedGrad g 0‖ ^ 2
        let C2 := 4 / α + 8 +
          (1 / ((2 + max η 0) * c)) * (8 + (5 + 18 / c) * (12 / c))
        C1 * C2 / 3 <
          (1 / (3 : ℝ)) * ∑ k ∈ Finset.Icc 1 3,
            ((1 / (2 : ℝ)) * ‖∑ i : Fin 2, g i (x k i)‖ ^ 2 + ρ * wNorm P (x k)) := by
  intro P e₀ f g η σr σe Mbar Δ c ρ α β
  have hSmooth : IsLocalSmooth (fun _ ↦ Mbar) f g := by
    refine ⟨fun _ ↦ zero_lt_one, fun i ↦ ?_⟩
    fin_cases i
    · simpa [f, g, Mbar] using
        hasLipschitzGrad_quad_shift (E := EuclideanSpace ℝ (Fin 1)) (L := 1) zero_le_one e₀
    · simpa [f, g, Mbar, sub_neg_eq_add] using
        hasLipschitzGrad_quad_shift (E := EuclideanSpace ℝ (Fin 1)) (L := 1) zero_le_one (-e₀)
  have hLB : IsLowerBoundedObj f := isLowerBoundedObj_of_nonneg fun i u ↦ by
    fin_cases i <;> dsimp [f] <;> positivity
  have hP : IsConsensusMatrix P := isConsensusMatrix_twoAgentLap
  have hG := twoAgent_matG_posDef rfl (α := α) (β := β) (by norm_num) (by norm_num)
  have hd2 : coeffD2 hP.isHermitian (by simp) η = 1 / 12 := by
    have hlamP2 : Matrix.secondSmallestEigenvalue hP.isHermitian (by simp) = 1 :=
      secondSmallestEigenvalue_twoAgentLap
    rw [coeffD2_def, hlamP2]
    norm_num [η]
  have hd1 : coeffD1 Mbar ρ η σe σr = 10002 := by
    rw [coeffD1_def]
    norm_num [Mbar, ρ, η, σe, σr]
  have hnotB : ¬ (matB α β ρ P).PosSemidef := by
    intro hBps
    have hv := hBps.dotProduct_mulVec_nonneg ![1, -1]
    rw [star_trivial] at hv
    dsimp only [P] at hv
    rw [← twoAgentLap_def, matB_twoAgentLap (by norm_num) (by norm_num),
      dotProduct_mulVec_twoAgentMat] at hv
    norm_num [α, β, ρ] at hv
  let st := rppStateSeq g P (matG α β P) ρ η 0 0 0 (fun _ ↦ 0) (fun _ ↦ 0)
  let x : ℕ → AgentVec 2 1 := fun k ↦ (st k).1
  let dvar : ℕ → AgentVec 2 1 := fun k ↦ (st k).2.1
  let dhat : ℕ → AgentVec 2 1 := fun k ↦ (st k).2.2
  have hIter : RppIter g P (matG α β P) ρ η x dvar dhat (fun _ ↦ 0) (fun _ ↦ 0) :=
    rppStateSeq_rppIter _ _ _ _ _ _ _ _ _ _
  have hNoise : PrivacyNoiseCond σe σr x (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨by norm_num [σe], by norm_num [σr],
      fun _ _ _ ↦ by simp only [PiLp.zero_apply, norm_zero, zero_pow two_ne_zero]; positivity,
      fun _ _ _ ↦ by simp only [sub_self, norm_zero, zero_pow two_ne_zero]; positivity,
      fun _ _ _ ↦ by simp only [PiLp.zero_apply, norm_zero, zero_pow two_ne_zero]; positivity,
      fun _ _ _ ↦ by simp only [sub_self, norm_zero, zero_pow two_ne_zero]; positivity⟩
  have hAlg : RppAlg1 g P (matG α β P) ρ η σe σr x dvar dhat (fun _ ↦ 0) (fun _ ↦ 0) :=
    ⟨hIter, hNoise, rfl, rfl, rfl, rfl, rfl⟩
  have hx1 : x 1 = vecTwoOne (1 / 75200) (-(1 / 75200)) := by
    have h := rppAlg1_twoAgent_x1_symm (s := 1) hAlg
      (by simp [g, e₀]) (by simp [g, e₀])
    rw [h, vecTwoOne_eq_iff]
    constructor <;> norm_num [α, β]
  have hd1_vec : dvar 1 = vecTwoOne (1 / 75200) (-(1 / 75200)) := by
    simpa [hx1] using rppIter_twoAgent_dual_zero_eta0 hIter rfl
  have hx2 : x 2 = vecTwoOne (-(199849601 / 5655040000 : ℝ)) (199849601 / 5655040000 : ℝ) := by
    have h := rppIter_twoAgent_step hIter 1
    rw [hx1, hd1_vec] at h
    simp only [g, e₀, α, β, ρ, PiLp.zero_apply, ↓reduceIte, one_ne_zero, PiLp.sub_apply,
      PiLp.add_apply, PiLp.single_apply, Fin.isValue, vecTwoOne_apply_zero,
      vecTwoOne_apply_one, add_zero] at h
    rw [h, vecTwoOne_eq_iff]
    constructor <;> norm_num
  have hd2_vec : dvar 2 =
      vecTwoOne (-(199774401 / 5655040000 : ℝ)) (199774401 / 5655040000 : ℝ) := by
    have h := rppIter_twoAgent_dual_one_eta0 hIter rfl
    rw [h, hx1, hx2, vecTwoOne_eq_iff]
    simp only [PiLp.add_apply, vecTwoOne_apply_zero, vecTwoOne_apply_one]
    constructor <;> norm_num
  have hx3 : x 3 =
      vecTwoOne (39947377364894401 / 425259008000000 : ℝ)
        (-(39947377364894401 / 425259008000000 : ℝ)) := by
    have h := rppIter_twoAgent_step hIter 2
    rw [hx2, hd2_vec] at h
    simp only [g, e₀, α, β, ρ, PiLp.zero_apply, ↓reduceIte, one_ne_zero, PiLp.sub_apply,
      PiLp.add_apply, PiLp.single_apply, Fin.isValue, vecTwoOne_apply_zero,
      vecTwoOne_apply_one, add_zero] at h
    rw [h, vecTwoOne_eq_iff]
    constructor <;> norm_num
  refine ⟨hSmooth, hLB, isNeighborSparse_twoAgentLap, hG, hP, ?_⟩
  dsimp only
  rw [hd2, hd1]
  have hrho_sq : Real.sqrt
      ((2 * (c * (1 / 12) + 1) * (1 + 2 * c) * (Mbar + 2 * σr) / Δ) ^ 2 +
        4 * (((1 / 12 : ℝ) * c + 1) ^ 2 / Δ ^ 2 - 20 * c / 3) * (10 * c * Mbar ^ 2 / 3)) <
      2 * (((1 / 12 : ℝ) * c + 1) ^ 2 / Δ ^ 2 - 20 * c / 3) * ρ -
        2 * (c * (1 / 12) + 1) * (1 + 2 * c) * (Mbar + 2 * σr) / Δ := by
    rw [Real.sqrt_lt' (by norm_num [c, Δ, Mbar, σr, ρ])]
    norm_num [c, Δ, Mbar, σr, ρ]
  have hrho_bound :
      (2 * (c * (1 / 12) + 1) * (1 + 2 * c) * (Mbar + 2 * σr) / Δ +
        Real.sqrt ((2 * (c * (1 / 12) + 1) * (1 + 2 * c) * (Mbar + 2 * σr) / Δ) ^ 2 +
          4 * (((1 / 12 : ℝ) * c + 1) ^ 2 / Δ ^ 2 - 20 * c / 3) * (10 * c * Mbar ^ 2 / 3))) /
        (2 * (((1 / 12 : ℝ) * c + 1) ^ 2 / Δ ^ 2 - 20 * c / 3)) < ρ := by
    rw [div_lt_iff₀ (by norm_num [c, Δ])]
    linarith
  have hxi_upper : Real.sqrt (((1 + 2 * c) * (Mbar + 2 * σr)) ^ 2 + 8 * 10002 * c / 3) <
      2 * α⁻¹ - (1 + 2 * c) * (Mbar + 2 * σr) := by
    rw [Real.sqrt_lt' (by norm_num [c, Mbar, σr, α])]
    norm_num [c, Mbar, σr, α]
  have hxi_lower : α⁻¹ - (1 + 2 * c) * (Mbar + 2 * σr) <
      Real.sqrt (((1 + 2 * c) * (Mbar + 2 * σr)) ^ 2 + 8 * 10002 * c / 3) := by
    refine Real.lt_sqrt_of_sq_lt ?_
    norm_num [c, Mbar, σr, α]
  have hrate :
      (stackedObj f (x 1) - optVal f + 2 / Mbar * ‖stackedGrad g 0‖ ^ 2) *
          (4 / α + 8 + 1 / ((2 + max η 0) * c) * (8 + (5 + 18 / c) * (12 / c))) / 3 <
        1 / 3 * ∑ k ∈ Finset.Icc 1 3,
          (1 / 2 * ‖∑ i : Fin 2, g i (x k i)‖ ^ 2 + ρ * wNorm P (x k)) := by
    have hopt : optVal f = 1 := optVal_quad_symm
    have hsum_Icc : ∑ k ∈ Finset.Icc 1 3,
        (1 / 2 * ‖∑ i : Fin 2, g i (x k i)‖ ^ 2 + ρ * wNorm P (x k)) =
        (1 / 2 * ‖g 0 (x 1 0) + g 1 (x 1 1)‖ ^ 2 + ρ * wNorm P (x 1)) +
        (1 / 2 * ‖g 0 (x 2 0) + g 1 (x 2 1)‖ ^ 2 + ρ * wNorm P (x 2)) +
        (1 / 2 * ‖g 0 (x 3 0) + g 1 (x 3 1)‖ ^ 2 + ρ * wNorm P (x 3)) := by
      have h13 : Finset.Icc 1 3 = ({1, 2, 3} : Finset ℕ) := by decide
      rw [h13, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton,
        Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      ring
    have hgrad0 : ‖stackedGrad g 0‖ ^ 2 = 2 := by
      rw [norm_sq_agentVec_two_one]
      simp [g, e₀]
      norm_num
    rw [hopt, hgrad0, hsum_Icc, stackedObj_def, Fin.sum_univ_two]
    dsimp only [P]
    rw [← twoAgentLap_def, wNorm_twoAgentLap, wNorm_twoAgentLap, wNorm_twoAgentLap, hx1, hx2, hx3]
    simp only [f, g, e₀, ↓reduceIte, one_ne_zero, norm_sq_vec, PiLp.add_apply, PiLp.sub_apply,
      PiLp.single_apply, Fin.isValue, vecTwoOne_apply_zero, vecTwoOne_apply_one]
    norm_num [Mbar, α, c, η, ρ]
  exact ⟨by norm_num [η], by norm_num [σr], by norm_num [σe], by norm_num [σe, η],
    by norm_num [Δ], by norm_num [Δ, c], by norm_num [c, Δ], hrho_bound,
    by linarith, by rw [show Δ = 2 by rfl]; linarith, by norm_num [α, β], hnotB,
    x, dvar, dhat, (fun _ ↦ 0), (fun _ ↦ 0), hAlg, hrate⟩

end CounterexamplesPrimalDual

end Papers.arxiv_2602_22670
