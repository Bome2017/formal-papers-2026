module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sahat Pandapotan Nainggolan, Julius Fergy
   Tiongson Rabago, Hirofumi Notsu, "Numerical methods for diffusion coefficient recovery",
   arXiv:2602.01656 (v1), https://arxiv.org/abs/2602.01656. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01656.CostAndOptimality

import Mathlib.Topology.MetricSpace.Sequences

/-!
# Section 3 Convergence Analysis under Noisy Measurements for `arxiv-2602.01656`

This module formalizes Section 3 (`sec:convergence_analysis`, `main.tex:1021-1292`) and Remark 4.2
(`main.tex:1440-1443`) of Nainggolan, Rabago, and Notsu, *Numerical methods for diffusion
coefficient recovery* (`arXiv:2602.01656v1`), under standard Lean axioms.

## Main results

* `ExactSolutionInK`, `exists_exactSolutionInK_iff`: Assumption 3.1 (`ass:exact_solution_in_K`,
  `main.tex:1024-1027`), uniqueness of the exact coefficient `α† ∈ 𝒦` with `Im(F(α†)) = 0`.
* `noisyNeumannData`, `norm_forwardMap_noisy_sub_le`, `noisy_forward_stability`: noisy boundary
  model `g^δ = g + η` with `‖η‖_{0,Γ} ≤ δ` (`eq:noisy_boundary`–`eq:stability_noisy`,
  `main.tex:1036-1048`) and uniform `H¹`-stability `‖u^δ - u‖_{1,Ω} ≤ C δ`.
* `proposition_3_3_existence_minimizer`, `proposition_3_3_existence_minimizer_noisy`:
  Proposition 3.3 (`prop:existence_minimizer`, `main.tex:1075-1077`), existence of a regularized
  minimizer of Problem 3.2 (`prob:regularized_inverse`) in `𝒦`.
* `proposition_3_4_continuous_dependence`, `proposition_3_4_continuous_dependence_threshold`:
  Proposition 3.4 (`prop:continuous_dependence`, `main.tex:1081-1096`), strong convergence in
  `L^∞(Ω)`, `L²(Ω)`, and `H¹(Ω; ℂ)` of minimizers and states under `H^{-1/2}(Γ)` data convergence.
* `abs_l2BoundaryToHNegHalfL_apply_le`, `remark_3_5_continuous_dependence_l2`: Remark 3.5
  (`main.tex:1098-1107`), continuous dependence with `L²(Γ)` Neumann data convergence.
* `proposition_3_6_convergence_general`, `proposition_3_6_convergence`: Proposition 3.6
  (`prop:convergence`, `main.tex:1112-1120`), strong `L^∞(Ω)` and `L²(Ω)` convergence of
  minimizers `α_{ρ_n}^{δ_n} → α†` and strong (hence weak) `H¹(Ω; ℂ)` convergence of states
  `F^{δ_n}(α_{ρ_n}^{δ_n}) → u†` as `δ_n → 0` and `ρ_n → 0`.
* `remark_4_2_bounded_and_subsequence_identification`: Remark 4.2 (`main.tex:1440-1443`),
  boundedness, subsequence compactness in `𝒦`, and identification of vanishing-misfit limits with
  `α†` under Assumption 3.1.
-/

public section

noncomputable section

open Bornology Filter MeasureTheory Metric Module Set TopologicalSpace Topology
open scoped ENNReal InnerProductSpace NNReal RealInnerProductSpace

namespace Papers.arxiv_2602_01656

/-! ### 1. Assumption 3.1 and Noisy Boundary Data Model -/

section ExactSolutionAndNoise

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

/-- **Assumption 3.1 (`ass:exact_solution_in_K`, `main.tex:1024-1027`)**:
`α† ∈ K` is the unique diffusion coefficient in `K` whose exact forward state `u† = F(α†)` has
vanishing imaginary part (`u†.im = 0` in `Ω`). -/
@[expose] def ExactSolutionInK (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (K : Set (LInftyDomain Ω)) (αStar : LInftyDomain Ω) : Prop :=
  αStar ∈ K ∧
  (forwardMap hd hΩ hCoeff Q f g αStar).im = 0 ∧
  ∀ α ∈ K, (forwardMap hd hΩ hCoeff Q f g α).im = 0 → α = αStar

/-- Existence of an `ExactSolutionInK` witness is equivalent to `∃! α ∈ K, (F α).im = 0`. -/
theorem exists_exactSolutionInK_iff (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω)
    (K : Set (LInftyDomain Ω)) :
    (∃ αStar : LInftyDomain Ω, ExactSolutionInK hd hΩ hCoeff Q f g K αStar) ↔
      ∃! α ∈ K, (forwardMap hd hΩ hCoeff Q f g α).im = 0 := by
  constructor
  · rintro ⟨αStar, hmem, him, huniq⟩
    exact ⟨αStar, ⟨hmem, him⟩, fun α hα ↦ huniq α hα.1 hα.2⟩
  · rintro ⟨αStar, ⟨hmem, him⟩, huniq⟩
    exact ⟨αStar, hmem, him, fun α hαK hαim ↦ huniq α ⟨hαK, hαim⟩⟩

/-- Noisy Neumann boundary datum `g^δ := g + η` in `H^{-1/2}(Γ)` obtained by adding an `L²(Γ)`
noise perturbation `η` via the Gelfand-triple embedding `L²(Γ) ↪ H^{-1/2}(Γ)`
(`eq:noisy_boundary`, `main.tex:1036-1038`). -/
def noisyNeumannData (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g : HNegHalfBoundary Ω) (η : L2Boundary Ω) : HNegHalfBoundary Ω :=
  g + l2BoundaryToHNegHalfL hd hΩ η

/-- Definitional formula for `noisyNeumannData`. -/
theorem noisyNeumannData_def (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g : HNegHalfBoundary Ω) (η : L2Boundary Ω) :
    noisyNeumannData hd hΩ g η = g + l2BoundaryToHNegHalfL hd hΩ η := by
  rw [noisyNeumannData]

/-- Difference between `noisyNeumannData` and the exact datum `g`. -/
theorem noisyNeumannData_sub (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g : HNegHalfBoundary Ω) (η : L2Boundary Ω) :
    noisyNeumannData hd hΩ g η - g = l2BoundaryToHNegHalfL hd hΩ η := by
  rw [noisyNeumannData_def, add_sub_cancel_left]

/-- `H^{-1/2}(Γ)`-norm bound for noisy Neumann perturbations:
`‖g^δ - g‖_{-1/2,Γ} ≤ C_tr ‖η‖_{0,Γ}`. -/
theorem norm_noisyNeumannData_sub_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    (g : HNegHalfBoundary Ω) (η : L2Boundary Ω) :
    ‖noisyNeumannData hd hΩ g η - g‖ ≤ ‖traceQuotToL2L hd hΩ‖ * ‖η‖ := by
  rw [noisyNeumannData_sub]
  exact norm_l2BoundaryToHNegHalfL_apply_le hd hΩ η

/-- Quantitative stability of the noisy forward state (`eq:stability_noisy`, `main.tex:1045-1048`):
for `α ≥ αMin` a.e. and `‖η‖_{0,Γ} ≤ δ`,
`‖F(α; g + η) - F(α; g)‖_{1,Ω} ≤ (‖traceQuotToL2L‖ / αMin) * δ`. -/
theorem norm_forwardMap_noisy_sub_le (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {η : L2Boundary Ω} {δ : ℝ} (hη : ‖η‖ ≤ δ)
    {α : LInftyDomain Ω}
    (hα : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α x) :
    ‖forwardMap hd hΩ hCoeff Q f (noisyNeumannData hd hΩ g η) α -
        forwardMap hd hΩ hCoeff Q f g α‖ ≤
      (‖traceQuotToL2L hd hΩ‖ / αMin) * δ := by
  have h1 := norm_forwardMap_sub_neumann_le hd hΩ hCoeff Q f (noisyNeumannData hd hΩ g η) g hα
  have h2 := (norm_noisyNeumannData_sub_le hd hΩ g η).trans
    (mul_le_mul_of_nonneg_left hη (norm_nonneg _))
  exact (h1.trans (mul_le_mul_of_nonneg_left h2 (one_div_nonneg.mpr hCoeff.1.le))).trans_eq
    (by ring)

/-- **Uniform noisy forward stability (`eq:stability_noisy`, `main.tex:1045-1048`)**:
there exists `C > 0`, independent of `α ∈ 𝒜̄`, `η`, and `δ`, such that whenever `‖η‖_{0,Γ} ≤ δ`,
`‖u^δ - u‖_{1,Ω} ≤ C δ`. -/
theorem noisy_forward_stability (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin αMax : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) :
    ∃ C : ℝ, 0 < C ∧ ∀ α ∈ admissibleClosure Ω αMin αMax, ∀ (δ : ℝ) (η : L2Boundary Ω),
      ‖η‖ ≤ δ →
      ‖forwardMap hd hΩ hCoeff Q f (noisyNeumannData hd hΩ g η) α -
          forwardMap hd hΩ hCoeff Q f g α‖ ≤ C * δ := by
  have hαMin : 0 < αMin := hCoeff.1
  refine ⟨‖traceQuotToL2L hd hΩ‖ / αMin + 1, by positivity, fun α hα δ η hη ↦ ?_⟩
  have hδ : 0 ≤ δ := (norm_nonneg η).trans hη
  exact (norm_forwardMap_noisy_sub_le hd hΩ hCoeff Q f g hη
    (ae_ge_of_mem_admissibleClosure hα)).trans
    (mul_le_mul_of_nonneg_right (by linarith) hδ)

end ExactSolutionAndNoise

/-! ### 2. Proposition 3.3: Existence of a Regularized Minimizer -/

section ExistenceOfMinimizer

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
  (hCoeff : CoeffAssumption hd hΩ αMin b c)

/-- **Proposition 3.3 (`prop:existence_minimizer`, `main.tex:1075-1077`,
proof `main.tex:1136-1167`)**: under Assumption 2.2 and Assumption 2.9 (`𝒦 ⊆ 𝒜̄`, `αMin < αMax`),
Problem 3.2 (`prob:regularized_inverse`) admits at least one minimizer `α_ρ^δ ∈ 𝒦`. -/
theorem proposition_3_3_existence_minimizer {αMax : ℝ} (hαMax : αMin < αMax)
    (Q : L2Domain Ω) (f g_δ : HNegHalfBoundary Ω) (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K) :
    ∃ α_ρ : LInftyDomain Ω, IsTikhonovMinimizer hd hΩ hCoeff Q f g_δ w₀ w₁ ρ K α_ρ :=
  exists_isTikhonovMinimizer hd hΩ hCoeff Q f g_δ hαMax w₀ w₁ ρ hK

/-- Specialization of Proposition 3.3 to noisy boundary data `g^δ = g + η` (`eq:noisy_boundary`). -/
theorem proposition_3_3_existence_minimizer_noisy {αMax : ℝ} (hαMax : αMin < αMax)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) (η : L2Boundary Ω) (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K) :
    ∃ α_ρ : LInftyDomain Ω,
      IsTikhonovMinimizer hd hΩ hCoeff Q f (noisyNeumannData hd hΩ g η) w₀ w₁ ρ K α_ρ :=
  proposition_3_3_existence_minimizer hd hΩ hCoeff hαMax Q f (noisyNeumannData hd hΩ g η) w₀ w₁ ρ hK

end ExistenceOfMinimizer

/-! ### 3. Proposition 3.4 and Remark 3.5: Continuous Dependence on Boundary Data -/

section ContinuousDependence

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}
  (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
  (hCoeff : CoeffAssumption hd hΩ αMin b c)

/-- Strong `H¹(Ω; ℂ)` state convergence from joint convergence of diffusion coefficients in `L^∞(Ω)`
and Neumann data in `H^{-1/2}(Γ)`. -/
theorem tendsto_forwardMap_of_tendsto_coeff_neumann
    (Q : L2Domain Ω) (f : HNegHalfBoundary Ω)
    {g_seq : ℕ → HNegHalfBoundary Ω} {g_lim : HNegHalfBoundary Ω}
    (hg : Tendsto g_seq atTop (𝓝 g_lim))
    {α_seq : ℕ → LInftyDomain Ω} {α_lim : LInftyDomain Ω}
    (hα_ge : ∀ n : ℕ, ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α_seq n x)
    (hα_lim_ge : ∀ᵐ x ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin d))), αMin ≤ α_lim x)
    (hα : Tendsto α_seq atTop (𝓝 α_lim)) :
    Tendsto (fun n ↦ forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n)) atTop
      (𝓝 (forwardMap hd hΩ hCoeff Q f g_lim α_lim)) := by
  rw [Metric.tendsto_atTop] at hg hα ⊢
  intro ε hε
  set C₁ : ℝ := 1 / αMin
  set C₂ : ℝ := Real.sqrt 2 * (‖Q‖ + ‖f‖ + ‖g_lim‖) / αMin ^ 2 + 1
  have hαMin : 0 < αMin := hCoeff.1
  have hC₁ : 0 < C₁ := by positivity
  have hC₂ : 0 < C₂ := by positivity
  obtain ⟨N₁, hN₁⟩ := hg (ε / (2 * C₁)) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hα (ε / (2 * C₂)) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  have hgn : ‖g_seq n - g_lim‖ < ε / (2 * C₁) := by
    simpa only [dist_eq_norm] using hN₁ n ((le_max_left N₁ N₂).trans hn)
  have hαn : ‖α_seq n - α_lim‖ < ε / (2 * C₂) := by
    simpa only [dist_eq_norm] using hN₂ n ((le_max_right N₁ N₂).trans hn)
  rw [dist_eq_norm]
  have hsplit : forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n) -
      forwardMap hd hΩ hCoeff Q f g_lim α_lim =
      (forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n) -
        forwardMap hd hΩ hCoeff Q f g_lim (α_seq n)) +
      (forwardMap hd hΩ hCoeff Q f g_lim (α_seq n) -
        forwardMap hd hΩ hCoeff Q f g_lim α_lim) := by abel
  rw [hsplit]
  have ht1 : ‖forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n) -
      forwardMap hd hΩ hCoeff Q f g_lim (α_seq n)‖ < ε / 2 := by
    have hle := norm_forwardMap_sub_neumann_le hd hΩ hCoeff Q f (g_seq n) g_lim (hα_ge n)
    have hlt := mul_lt_mul_of_pos_left hgn hC₁
    have heq : C₁ * (ε / (2 * C₁)) = ε / 2 := by field_simp [hC₁.ne']
    linarith
  have ht2 : ‖forwardMap hd hΩ hCoeff Q f g_lim (α_seq n) -
      forwardMap hd hΩ hCoeff Q f g_lim α_lim‖ < ε / 2 := by
    have hle := norm_forwardMap_sub_le hd hΩ hCoeff Q f g_lim (hα_ge n) hα_lim_ge
    have hle' : ‖forwardMap hd hΩ hCoeff Q f g_lim (α_seq n) -
        forwardMap hd hΩ hCoeff Q f g_lim α_lim‖ ≤ C₂ * ‖α_seq n - α_lim‖ :=
      hle.trans (mul_le_mul_of_nonneg_right (by dsimp only [C₂]; linarith) (norm_nonneg _))
    have hlt := mul_lt_mul_of_pos_left hαn hC₂
    have heq : C₂ * (ε / (2 * C₂)) = ε / 2 := by field_simp [hC₂.ne']
    linarith
  exact (norm_add_le _ _).trans_lt (by linarith)

/-- **Proposition 3.4 (`prop:continuous_dependence`, `main.tex:1081-1096`,
proof `main.tex:1179-1216`)**: under Assumption 2.2, Assumption 2.9 (`𝒦 ⊆ 𝒜̄`, `αMin < αMax`),
and strict convexity of the limiting functional `J_ρ^∞` on `𝒦` (Proposition 2.13), whenever
`g^n → g^∞` in `H^{-1/2}(Γ)`, any sequence of minimizers `α_ρ^n ∈ 𝒦` of `J_ρ^n` and states
`u^n = F(α_ρ^n; g^n)` converge strongly:
* `α_ρ^n → α_ρ^∞` in `L^∞(Ω)` and in `L²(Ω)`, and
* `u^n → u^∞` in `H¹(Ω; ℂ)`. -/
theorem proposition_3_4_continuous_dependence {αMax : ℝ} (hαMax : αMin < αMax)
    (Q : L2Domain Ω) (f : HNegHalfBoundary Ω) (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K)
    {g_seq : ℕ → HNegHalfBoundary Ω} {g_lim : HNegHalfBoundary Ω}
    (hg : Tendsto g_seq atTop (𝓝 g_lim))
    (hstrict : StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g_lim w₀ w₁ ρ))
    {α_seq : ℕ → LInftyDomain Ω} {α_lim : LInftyDomain Ω}
    (hmin_seq : ∀ n : ℕ, IsTikhonovMinimizer hd hΩ hCoeff Q f (g_seq n) w₀ w₁ ρ K (α_seq n))
    (hmin_lim : IsTikhonovMinimizer hd hΩ hCoeff Q f g_lim w₀ w₁ ρ K α_lim) :
    Tendsto α_seq atTop (𝓝 α_lim) ∧
    Tendsto (fun n ↦ lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (α_seq n)) atTop
      (𝓝 (lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α_lim)) ∧
    Tendsto (fun n ↦ forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n)) atTop
      (𝓝 (forwardMap hd hΩ hCoeff Q f g_lim α_lim)) := by
  have hα_lim : Tendsto α_seq atTop (𝓝 α_lim) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδpos, hdep⟩ := tikhonovMinimizer_continuous_dependence hd hΩ hCoeff Q f g_lim
      hαMax w₀ w₁ ρ hK hstrict hmin_lim ε hε
    rw [Metric.tendsto_atTop] at hg
    obtain ⟨N, hN⟩ := hg δ hδpos
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [dist_eq_norm]
    have hgn : ‖Q - Q‖ + ‖f - f‖ + ‖g_seq n - g_lim‖ < δ := by
      simpa only [sub_self, norm_zero, zero_add, dist_eq_norm] using hN n hn
    exact hdep Q f (g_seq n) (α_seq n) hgn (hmin_seq n)
  have hα_l2 : Tendsto
      (fun n ↦ lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (α_seq n)) atTop
      (𝓝 (lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α_lim)) :=
    ((lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ)).continuous.tendsto α_lim).comp
      hα_lim
  have hu_lim : Tendsto (fun n ↦ forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n)) atTop
      (𝓝 (forwardMap hd hΩ hCoeff Q f g_lim α_lim)) :=
    tendsto_forwardMap_of_tendsto_coeff_neumann hd hΩ hCoeff Q f hg
      (fun n ↦ ae_ge_of_mem_admissibleClosure (hK.2.1 (hmin_seq n).1))
      (ae_ge_of_mem_admissibleClosure (hK.2.1 hmin_lim.1)) hα_lim
  exact ⟨hα_lim, hα_l2, hu_lim⟩

/-- **Proposition 3.4 (uniform Proposition 2.13 threshold form)**:
for any convergent sequence `g^n → g^∞` in `H^{-1/2}(Γ)`, there exists a uniform threshold
`ρ₀ > 0` such that for every `ρ ≥ ρ₀`, every functional `J_ρ^n` and `J_ρ^∞` is strictly convex on
`𝒦`, admits a unique minimizer, and the unique minimizers and states converge strongly in `L^∞(Ω)`,
`L²(Ω)`, and `H¹(Ω; ℂ)`. -/
theorem proposition_3_4_continuous_dependence_threshold {αMax : ℝ} (hαMax : αMin < αMax)
    (Q : L2Domain Ω) (f : HNegHalfBoundary Ω) {w₀ w₁ : ℝ} (hw₀ : 0 ≤ w₀) (hw₁ : 0 ≤ w₁)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K)
    {g_seq : ℕ → HNegHalfBoundary Ω} {g_lim : HNegHalfBoundary Ω}
    (hg : Tendsto g_seq atTop (𝓝 g_lim)) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ : ℝ, ρ₀ ≤ ρ →
      (∀ n : ℕ, StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f (g_seq n) w₀ w₁ ρ)) ∧
      StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g_lim w₀ w₁ ρ) ∧
      (∀ n : ℕ, ∃! α : LInftyDomain Ω,
        IsTikhonovMinimizer hd hΩ hCoeff Q f (g_seq n) w₀ w₁ ρ K α) ∧
      (∃! α : LInftyDomain Ω, IsTikhonovMinimizer hd hΩ hCoeff Q f g_lim w₀ w₁ ρ K α) ∧
      (∀ (α_seq : ℕ → LInftyDomain Ω) (α_lim : LInftyDomain Ω),
        (∀ n : ℕ, IsTikhonovMinimizer hd hΩ hCoeff Q f (g_seq n) w₀ w₁ ρ K (α_seq n)) →
        IsTikhonovMinimizer hd hΩ hCoeff Q f g_lim w₀ w₁ ρ K α_lim →
        Tendsto α_seq atTop (𝓝 α_lim) ∧
        Tendsto (fun n ↦ lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (α_seq n)) atTop
          (𝓝 (lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α_lim)) ∧
        Tendsto (fun n ↦ forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n)) atTop
          (𝓝 (forwardMap hd hΩ hCoeff Q f g_lim α_lim))) := by
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  obtain ⟨K₀, hK₀pos, hK₀⟩ := IsAdmissibleSubset.exists_norm_l2_ge_mul_lInfty Ω hfin hK
  have hbdd : ∃ B : ℝ, 0 ≤ B ∧ ‖g_lim‖ ≤ B ∧ ∀ n : ℕ, ‖g_seq n‖ ≤ B := by
    obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hg) 1 one_pos
    let B₀ : ℝ := (Finset.range (N + 1)).sup'
      (Finset.nonempty_range_iff.mpr (Nat.succ_ne_zero N)) (fun n ↦ ‖g_seq n‖)
    refine ⟨max B₀ (‖g_lim‖ + 1),
      le_max_of_le_right (by positivity), le_max_of_le_right (by linarith), fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact le_max_of_le_left (Finset.le_sup' (fun k ↦ ‖g_seq k‖)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hn)))
    · have hdist : ‖g_seq n - g_lim‖ < 1 := by
        simpa only [dist_eq_norm] using hN n (le_of_not_ge hn)
      have htri := norm_add_le (g_seq n - g_lim) g_lim
      rw [sub_add_cancel] at htri
      exact le_max_of_le_right (by linarith)
  obtain ⟨B, hB0, hBlim, hBseq⟩ := hbdd
  have hαMin : 0 < αMin := hCoeff.1
  set ρ₀ : ℝ := (w₀ + w₁) * (4 * (‖Q‖ + ‖f‖ + B) ^ 2 / αMin ^ 4) / K₀ ^ 2 + 1
  have hρ₀pos : 0 < ρ₀ := by positivity
  have hthr_le : ∀ g' : HNegHalfBoundary Ω, ‖g'‖ ≤ B →
      strictConvexityThreshold αMin w₀ w₁ K₀ Q f g' ≤ ρ₀ := fun g' hg' ↦ by
    rw [strictConvexityThreshold_def]
    have hsq : (‖Q‖ + ‖f‖ + ‖g'‖) ^ 2 ≤ (‖Q‖ + ‖f‖ + B) ^ 2 :=
      pow_le_pow_left₀ (by positivity) (by linarith) 2
    have hdiv1 : 4 * (‖Q‖ + ‖f‖ + ‖g'‖) ^ 2 / αMin ^ 4 ≤
        4 * (‖Q‖ + ‖f‖ + B) ^ 2 / αMin ^ 4 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have hdiv2 : (w₀ + w₁) * (4 * (‖Q‖ + ‖f‖ + ‖g'‖) ^ 2 / αMin ^ 4) / K₀ ^ 2 ≤
        (w₀ + w₁) * (4 * (‖Q‖ + ‖f‖ + B) ^ 2 / αMin ^ 4) / K₀ ^ 2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hdiv1 (by linarith)) (sq_nonneg K₀)
    linarith
  refine ⟨ρ₀, hρ₀pos, fun ρ hρ ↦ ?_⟩
  have hsc_seq : ∀ n : ℕ, StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f (g_seq n) w₀ w₁ ρ) :=
    fun n ↦ strictConvexOn_tikhonovCCBM_of_ge_threshold hd hΩ hCoeff Q f (g_seq n) hw₀ hw₁
      hK₀pos hK hK₀ ((hthr_le (g_seq n) (hBseq n)).trans hρ)
  have hsc_lim : StrictConvexOn ℝ K (tikhonovCCBM hd hΩ hCoeff Q f g_lim w₀ w₁ ρ) :=
    strictConvexOn_tikhonovCCBM_of_ge_threshold hd hΩ hCoeff Q f g_lim hw₀ hw₁
      hK₀pos hK hK₀ ((hthr_le g_lim hBlim).trans hρ)
  exact ⟨hsc_seq, hsc_lim,
    fun n ↦ existsUnique_isTikhonovMinimizer_of_strictConvexOn hd hΩ hCoeff Q f (g_seq n)
      hαMax w₀ w₁ ρ hK (hsc_seq n),
    existsUnique_isTikhonovMinimizer_of_strictConvexOn hd hΩ hCoeff Q f g_lim
      hαMax w₀ w₁ ρ hK hsc_lim,
    fun _ _ hmin_seq hmin_lim ↦ proposition_3_4_continuous_dependence hd hΩ hCoeff hαMax Q f
      w₀ w₁ ρ hK hg hsc_lim hmin_seq hmin_lim⟩

/-- Trace pairing inequality for Remark 3.5 (`main.tex:1103`):
`|⟨g₁ - g₂, v⟩_Γ| ≤ ‖traceQuotToL2L‖ * ‖g₁ - g₂‖_{0,Γ} * ‖v‖_{1,Ω}`. -/
theorem abs_l2BoundaryToHNegHalfL_apply_le (g₁ g₂ : L2Boundary Ω) (v : RealH1 Ω) :
    |l2BoundaryToHNegHalfL hd hΩ (g₁ - g₂) (TauCeti.PDE.boundaryTraceQuotL Ω v)| ≤
      ‖traceQuotToL2L hd hΩ‖ * ‖g₁ - g₂‖ * ‖v‖ := by
  have h1 : |l2BoundaryToHNegHalfL hd hΩ (g₁ - g₂) (TauCeti.PDE.boundaryTraceQuotL Ω v)| ≤
      ‖l2BoundaryToHNegHalfL hd hΩ (g₁ - g₂)‖ * ‖TauCeti.PDE.boundaryTraceQuotL Ω v‖ := by
    simpa only [Real.norm_eq_abs] using
      (l2BoundaryToHNegHalfL hd hΩ (g₁ - g₂)).le_opNorm (TauCeti.PDE.boundaryTraceQuotL Ω v)
  have h2 := norm_l2BoundaryToHNegHalfL_apply_le hd hΩ (g₁ - g₂)
  have h3 : ‖TauCeti.PDE.boundaryTraceQuotL Ω v‖ ≤ ‖v‖ := by
    have h := (TauCeti.PDE.boundaryTraceQuotL Ω).le_opNorm v
    exact h.trans (by simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (norm_boundaryTraceQuotL_le (Ω := Ω)) (norm_nonneg v))
  exact h1.trans (mul_le_mul h2 h3 (norm_nonneg _) (by positivity))

/-- **Remark 3.5 (`main.tex:1098-1107`)**:
Proposition 3.4 remains valid when the Neumann data lie in `L²(Γ)` and satisfy `g^n → g^∞`
strongly in `L²(Γ)`, via the continuous Gelfand-triple embedding `L²(Γ) ↪ H^{-1/2}(Γ)`. -/
theorem remark_3_5_continuous_dependence_l2 {αMax : ℝ} (hαMax : αMin < αMax)
    (Q : L2Domain Ω) (f : HNegHalfBoundary Ω) (w₀ w₁ ρ : ℝ)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K)
    {g_seq : ℕ → L2Boundary Ω} {g_lim : L2Boundary Ω}
    (hg : Tendsto g_seq atTop (𝓝 g_lim))
    (hstrict : StrictConvexOn ℝ K
      (tikhonovCCBM hd hΩ hCoeff Q f (l2BoundaryToHNegHalfL hd hΩ g_lim) w₀ w₁ ρ))
    {α_seq : ℕ → LInftyDomain Ω} {α_lim : LInftyDomain Ω}
    (hmin_seq : ∀ n : ℕ, IsTikhonovMinimizer hd hΩ hCoeff Q f
      (l2BoundaryToHNegHalfL hd hΩ (g_seq n)) w₀ w₁ ρ K (α_seq n))
    (hmin_lim : IsTikhonovMinimizer hd hΩ hCoeff Q f
      (l2BoundaryToHNegHalfL hd hΩ g_lim) w₀ w₁ ρ K α_lim) :
    Tendsto α_seq atTop (𝓝 α_lim) ∧
    Tendsto (fun n ↦ lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (α_seq n)) atTop
      (𝓝 (lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α_lim)) ∧
    Tendsto (fun n ↦ forwardMap hd hΩ hCoeff Q f
      (l2BoundaryToHNegHalfL hd hΩ (g_seq n)) (α_seq n)) atTop
      (𝓝 (forwardMap hd hΩ hCoeff Q f (l2BoundaryToHNegHalfL hd hΩ g_lim) α_lim)) :=
  proposition_3_4_continuous_dependence hd hΩ hCoeff hαMax Q f w₀ w₁ ρ hK
    (((l2BoundaryToHNegHalfL hd hΩ).continuous.tendsto g_lim).comp hg)
    hstrict hmin_seq hmin_lim

end ContinuousDependence

/-! ### 4. Proposition 3.6 and Remark 4.2: Convergence under Vanishing Noise -/

section VanishingNoiseConvergence

variable {d : ℕ} {Ω : Opens (EuclideanSpace ℝ (Fin d))}

private lemma modifiedCCBMFunctional_eq_zero_imp_im_eq_zero {w₀ w₁ : ℝ}
    (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁) {u : ComplexH1 Ω}
    (h : modifiedCCBMFunctional w₀ w₁ u = 0) : u.im = 0 := by
  rw [modifiedCCBMFunctional_def] at h
  have h1 : w₀ * ‖TauCeti.W1p.value u.im‖ ^ 2 + w₁ * ‖TauCeti.W1p.gradient u.im‖ ^ 2 = 0 := by
    linarith
  have h2 : w₀ * ‖TauCeti.W1p.value u.im‖ ^ 2 ≤ 0 := by
    have hgrad : 0 ≤ w₁ * ‖TauCeti.W1p.gradient u.im‖ ^ 2 := by positivity
    linarith
  have hsq : ‖TauCeti.W1p.value u.im‖ ^ 2 ≤ 0 := nonpos_of_mul_nonpos_right h2 hw₀
  have hval : TauCeti.W1p.value u.im = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  exact TauCeti.W1p.ext_value (by rw [hval, ← TauCeti.W1p.valueL_apply, map_zero])

private lemma ccbmCost_eq_tikhonovCCBM_zero (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) (w₀ w₁ : ℝ) (α : LInftyDomain Ω) :
    ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α = tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ 0 α := by
  rw [tikhonovCCBM_def, tikhonovRegu_def]
  ring

private lemma continuousOn_ccbmCost (hd : 0 < d)
    (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
    {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
    (hCoeff : CoeffAssumption hd hΩ αMin b c)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) (w₀ w₁ : ℝ) :
    ContinuousOn (ccbmCost hd hΩ hCoeff Q f g w₀ w₁) {α : LInftyDomain Ω | IsPosCoeff Ω α} := by
  have heq : ccbmCost hd hΩ hCoeff Q f g w₀ w₁ = tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ 0 :=
    funext (ccbmCost_eq_tikhonovCCBM_zero hd hΩ hCoeff Q f g w₀ w₁)
  rw [heq]
  exact continuousOn_tikhonovCCBM hd hΩ hCoeff Q f g w₀ w₁ 0

variable (hd : 0 < d) (hΩ : IsBoundedLipschitzDomain (Ω : Set (EuclideanSpace ℝ (Fin d))))
  {αMin : ℝ} {b : W1InftyVec Ω} {c : LInftyDomain Ω}
  (hCoeff : CoeffAssumption hd hΩ αMin b c)

/-- **Proposition 3.6 (general `H^{-1/2}(Γ)` data-convergence form, `prop:convergence`,
`main.tex:1112-1120`, proof `main.tex:1221-1286`)**:
if `g_n → g` in `H^{-1/2}(Γ)`, `ρ_n → 0`, Assumption 2.9 holds (`𝒦 ⊆ 𝒜̄`, `αMin < αMax`),
Assumption 3.1 holds with exact coefficient `α† ∈ 𝒦`, and `α_n ∈ 𝒦` minimizes `J_{ρ_n}^{g_n}`
for each `n`, then (for `w₀ > 0`, `w₁ ≥ 0`) the **entire** sequence satisfies:
* `α_n → α†` strongly in `L^∞(Ω)` and in `L²(Ω)`,
* `F(α_n; g_n) → F(α†; g)` strongly in `H¹(Ω; ℂ)` and hence weakly in `H¹(Ω; ℂ)`. -/
theorem proposition_3_6_convergence_general {αMax : ℝ} (hαMax : αMin < αMax)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K)
    {αStar : LInftyDomain Ω} (hExact : ExactSolutionInK hd hΩ hCoeff Q f g K αStar)
    {g_seq : ℕ → HNegHalfBoundary Ω} (hg : Tendsto g_seq atTop (𝓝 g))
    {ρ_seq : ℕ → ℝ} (hρ : Tendsto ρ_seq atTop (𝓝 0))
    {α_seq : ℕ → LInftyDomain Ω}
    (hmin : ∀ n : ℕ, IsTikhonovMinimizer hd hΩ hCoeff Q f (g_seq n) w₀ w₁ (ρ_seq n) K (α_seq n)) :
    Tendsto α_seq atTop (𝓝 αStar) ∧
    Tendsto (fun n ↦ lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (α_seq n)) atTop
      (𝓝 (lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) αStar)) ∧
    Tendsto (fun n ↦ forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n)) atTop
      (𝓝 (forwardMap hd hΩ hCoeff Q f g αStar)) ∧
    (∀ φ : StrongDual ℂ (ComplexH1 Ω),
      Tendsto (fun n ↦ φ (forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n))) atTop
        (𝓝 (φ (forwardMap hd hΩ hCoeff Q f g αStar)))) := by
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  have hα_lim : Tendsto α_seq atTop (𝓝 αStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Kε : Set (LInftyDomain Ω) := K ∩ {α : LInftyDomain Ω | ε ≤ ‖α - αStar‖}
    by_cases hne : Kε.Nonempty
    · have hcpt : IsCompact Kε :=
        (IsAdmissibleSubset.isCompact Ω hαMax hfin hK).inter_right
          (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
      have hcont : ContinuousOn (ccbmCost hd hΩ hCoeff Q f g w₀ w₁) Kε :=
        (continuousOn_ccbmCost hd hΩ hCoeff Q f g w₀ w₁).mono fun α hα ↦
          ⟨αMin, hCoeff.1, ae_ge_of_mem_admissibleClosure (hK.2.1 hα.1)⟩
      obtain ⟨α_bad, hbad_mem, hbad_min⟩ := hcpt.exists_isMinOn hne hcont
      set η : ℝ := ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α_bad
      have hη_pos : 0 < η := by
        have hnn : 0 ≤ η := ccbmCost_nonneg hd hΩ hCoeff Q f g hw₀.le hw₁ α_bad
        refine lt_of_le_of_ne hnn fun heq ↦ ?_
        have him0 : (forwardMap hd hΩ hCoeff Q f g α_bad).im = 0 :=
          modifiedCCBMFunctional_eq_zero_imp_im_eq_zero hw₀ hw₁
            (by simpa only [η, ccbmCost_def] using heq.symm)
        have hαeq : α_bad = αStar := hExact.2.2 α_bad hbad_mem.1 him0
        have hle : ε ≤ ‖α_bad - αStar‖ := hbad_mem.2
        rw [hαeq, sub_self, norm_zero] at hle
        linarith
      have hαMin : 0 < αMin := hCoeff.1
      set M₀ : ℝ := ‖Q‖ + ‖f‖ + ‖g‖
      set C_data : ℝ := (1 / 2 : ℝ) * (|w₀| + |w₁|) * ((2 * M₀ + 1) / αMin ^ 2) + 1
      have hC_data : 0 < C_data := by positivity
      set M_K : ℝ := max |αMin| |αMax|
      have hMK_nn : 0 ≤ M_K := le_max_of_le_left (abs_nonneg αMin)
      set V : ℝ := (volume (Ω : Set (EuclideanSpace ℝ (Fin d)))).toReal
      set C_reg : ℝ := (1 / 2 : ℝ) * V * M_K ^ 2 + 1
      have hC_reg : 0 < C_reg := by positivity
      obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hg) (min 1 (η / (3 * C_data)))
        (lt_min one_pos (by positivity))
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hρ) (η / (6 * C_reg)) (by positivity)
      refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
      rw [dist_eq_norm]
      have hgn : ‖g_seq n - g‖ < min 1 (η / (3 * C_data)) := by
        simpa only [dist_eq_norm] using hN₁ n ((le_max_left N₁ N₂).trans hn)
      have hgn1 : ‖g_seq n - g‖ < 1 := hgn.trans_le (min_le_left _ _)
      have hgn2 : ‖g_seq n - g‖ < η / (3 * C_data) := hgn.trans_le (min_le_right _ _)
      have hρn : |ρ_seq n| < η / (6 * C_reg) := by
        simpa only [Real.dist_eq, sub_zero] using hN₂ n ((le_max_right N₁ N₂).trans hn)
      have hgn_norm : ‖g_seq n‖ ≤ ‖g‖ + 1 := by
        have htri := norm_add_le (g_seq n - g) g
        rw [sub_add_cancel] at htri
        linarith
      have hcost_unif : ∀ α ∈ K,
          |ccbmCost hd hΩ hCoeff Q f (g_seq n) w₀ w₁ α -
            ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α| < η / 3 := fun α hαK ↦ by
        rw [ccbmCost_eq_tikhonovCCBM_zero, ccbmCost_eq_tikhonovCCBM_zero]
        have hdiff := abs_tikhonovCCBM_sub_data_le hd hΩ hCoeff Q Q f f (g_seq n) g w₀ w₁ 0
          (ae_ge_of_mem_admissibleClosure (hK.2.1 hαK))
        simp only [sub_self, norm_zero, zero_add] at hdiff
        have hcoeff_le : (1 / 2 : ℝ) * (|w₀| + |w₁|) *
            (((‖Q‖ + ‖f‖ + ‖g_seq n‖) + M₀) / αMin ^ 2) ≤ C_data := by
          have h1 : ((‖Q‖ + ‖f‖ + ‖g_seq n‖) + M₀) / αMin ^ 2 ≤ (2 * M₀ + 1) / αMin ^ 2 :=
            div_le_div_of_nonneg_right (by dsimp only [M₀]; linarith) (sq_nonneg αMin)
          have hw : (0 : ℝ) ≤ (1 / 2) * (|w₀| + |w₁|) := by positivity
          dsimp only [C_data]
          linarith [mul_le_mul_of_nonneg_left h1 hw]
        have hstep := hdiff.trans (mul_le_mul_of_nonneg_right hcoeff_le (norm_nonneg _))
        have hlt := mul_lt_mul_of_pos_left hgn2 hC_data
        have heq : C_data * (η / (3 * C_data)) = η / 3 := by field_simp [hC_data.ne']
        linarith
      have hreg_unif : ∀ α ∈ K, |tikhonovRegu hfin (ρ_seq n) α| < η / 6 := fun α hαK ↦ by
        rw [tikhonovRegu_def, abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2),
          abs_of_nonneg (sq_nonneg ‖lInftyToL2L hfin α‖)]
        have hαn : ‖α‖ ≤ M_K :=
          norm_le_of_mem_admissibleClosure Ω hαMax hfin (hK.2.1 hαK)
        have hl2 : ‖lInftyToL2L hfin α‖ ^ 2 ≤ V * M_K ^ 2 := by
          have h1 := (norm_lInftyToL2L_le hfin α).trans
            (mul_le_mul_of_nonneg_left hαn (Real.sqrt_nonneg _))
          have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
          calc
            ‖lInftyToL2L hfin α‖ ^ 2 ≤ (Real.sqrt V * M_K) ^ 2 := h2
            _ = (Real.sqrt V) ^ 2 * M_K ^ 2 := by ring
            _ = V * M_K ^ 2 := by rw [Real.sq_sqrt ENNReal.toReal_nonneg]
        have hbound : (1 / 2 : ℝ) * |ρ_seq n| * ‖lInftyToL2L hfin α‖ ^ 2 ≤
            |ρ_seq n| * C_reg := by
          have h1 : (1 / 2 : ℝ) * ‖lInftyToL2L hfin α‖ ^ 2 ≤ C_reg := by
            dsimp only [C_reg]; linarith
          calc
            (1 / 2 : ℝ) * |ρ_seq n| * ‖lInftyToL2L hfin α‖ ^ 2
              = |ρ_seq n| * ((1 / 2 : ℝ) * ‖lInftyToL2L hfin α‖ ^ 2) := by ring
            _ ≤ |ρ_seq n| * C_reg := mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        have hlt := mul_lt_mul_of_pos_right hρn hC_reg
        have heq : η / (6 * C_reg) * C_reg = η / 6 := by field_simp [hC_reg.ne']
        linarith
      have hstar_zero : ccbmCost hd hΩ hCoeff Q f g w₀ w₁ αStar = 0 := by
        rw [ccbmCost_def, modifiedCCBMFunctional_def, hExact.2.1,
          ← TauCeti.W1p.valueL_apply, ← TauCeti.W1p.gradientL_apply, map_zero, map_zero]
        simp
      have h1 := (abs_sub_lt_iff.mp (hcost_unif (α_seq n) (hmin n).1)).2
      have h2 := (abs_sub_lt_iff.mp (hcost_unif αStar hExact.1)).1
      have h3 := (abs_lt.mp (hreg_unif (α_seq n) (hmin n).1)).1
      have h4 := (abs_lt.mp (hreg_unif αStar hExact.1)).2
      have h5 := (hmin n).2 αStar hExact.1
      rw [tikhonovCCBM_def, tikhonovCCBM_def] at h5
      have hlt_eta : ccbmCost hd hΩ hCoeff Q f g w₀ w₁ (α_seq n) < η := by linarith
      by_contra hnot
      push Not at hnot
      have hmin_bad : η ≤ ccbmCost hd hΩ hCoeff Q f g w₀ w₁ (α_seq n) :=
        hbad_min ⟨(hmin n).1, hnot⟩
      linarith
    · refine ⟨0, fun n _ ↦ ?_⟩
      rw [dist_eq_norm]
      by_contra hnot
      push Not at hnot
      exact hne ⟨α_seq n, (hmin n).1, hnot⟩
  have hα_l2 : Tendsto
      (fun n ↦ lInftyToL2L hfin (α_seq n)) atTop (𝓝 (lInftyToL2L hfin αStar)) :=
    ((lInftyToL2L hfin).continuous.tendsto αStar).comp hα_lim
  have hu_lim : Tendsto (fun n ↦ forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n)) atTop
      (𝓝 (forwardMap hd hΩ hCoeff Q f g αStar)) :=
    tendsto_forwardMap_of_tendsto_coeff_neumann hd hΩ hCoeff Q f hg
      (fun n ↦ ae_ge_of_mem_admissibleClosure (hK.2.1 (hmin n).1))
      (ae_ge_of_mem_admissibleClosure (hK.2.1 hExact.1)) hα_lim
  have hu_weak : ∀ φ : StrongDual ℂ (ComplexH1 Ω),
      Tendsto (fun n ↦ φ (forwardMap hd hΩ hCoeff Q f (g_seq n) (α_seq n))) atTop
        (𝓝 (φ (forwardMap hd hΩ hCoeff Q f g αStar))) :=
    fun φ ↦ (φ.continuous.tendsto _).comp hu_lim
  exact ⟨hα_lim, hα_l2, hu_lim, hu_weak⟩

/-- **Proposition 3.6 (`prop:convergence`, `main.tex:1112-1120`, proof `main.tex:1221-1286`)**:
for noisy measurements `g^{δ_n} = g + η_n` with `‖η_n‖_{0,Γ} ≤ δ_n → 0` and vanishing
regularization `ρ_n → 0`, under Assumption 2.9 and Assumption 3.1 (`α† ∈ 𝒦`), the Tikhonov
minimizers `α_n = α_{ρ_n}^{δ_n} ∈ 𝒦` converge (both as the full sequence and hence along a
subsequence) strongly to `α†` in `L^∞(Ω)` and `L²(Ω)`, and the corresponding states
`F^{δ_n}(α_n)` converge strongly (and hence weakly) to `u† = F(α†)` in `H¹(Ω; ℂ)`. -/
theorem proposition_3_6_convergence {αMax : ℝ} (hαMax : αMin < αMax)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K)
    {αStar : LInftyDomain Ω} (hExact : ExactSolutionInK hd hΩ hCoeff Q f g K αStar)
    {δ_seq : ℕ → ℝ} (hδ : Tendsto δ_seq atTop (𝓝 0))
    {η_seq : ℕ → L2Boundary Ω} (hη : ∀ n : ℕ, ‖η_seq n‖ ≤ δ_seq n)
    {ρ_seq : ℕ → ℝ} (hρ : Tendsto ρ_seq atTop (𝓝 0))
    {α_seq : ℕ → LInftyDomain Ω}
    (hmin : ∀ n : ℕ, IsTikhonovMinimizer hd hΩ hCoeff Q f
      (noisyNeumannData hd hΩ g (η_seq n)) w₀ w₁ (ρ_seq n) K (α_seq n)) :
    Tendsto α_seq atTop (𝓝 αStar) ∧
    Tendsto (fun n ↦ lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (α_seq n)) atTop
      (𝓝 (lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) αStar)) ∧
    Tendsto (fun n ↦ forwardMap hd hΩ hCoeff Q f
      (noisyNeumannData hd hΩ g (η_seq n)) (α_seq n)) atTop
      (𝓝 (forwardMap hd hΩ hCoeff Q f g αStar)) ∧
    (∀ φ : StrongDual ℂ (ComplexH1 Ω),
      Tendsto (fun n ↦ φ (forwardMap hd hΩ hCoeff Q f
        (noisyNeumannData hd hΩ g (η_seq n)) (α_seq n))) atTop
        (𝓝 (φ (forwardMap hd hΩ hCoeff Q f g αStar)))) ∧
    (∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (fun n ↦ lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (α_seq (ψ n)))
        atTop (𝓝 (lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) αStar)) ∧
      ∀ φ : StrongDual ℂ (ComplexH1 Ω),
        Tendsto (fun n ↦ φ (forwardMap hd hΩ hCoeff Q f
          (noisyNeumannData hd hΩ g (η_seq (ψ n))) (α_seq (ψ n)))) atTop
          (𝓝 (φ (forwardMap hd hΩ hCoeff Q f g αStar)))) := by
  have hη_zero : Tendsto η_seq atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun n ↦ norm_nonneg (η_seq n)) hη hδ
  have hg : Tendsto (fun n ↦ noisyNeumannData hd hΩ g (η_seq n)) atTop (𝓝 g) := by
    have h1 : Tendsto (fun n ↦ g + l2BoundaryToHNegHalfL hd hΩ (η_seq n)) atTop
        (𝓝 (g + l2BoundaryToHNegHalfL hd hΩ 0)) :=
      tendsto_const_nhds.add (((l2BoundaryToHNegHalfL hd hΩ).continuous.tendsto 0).comp hη_zero)
    simpa only [noisyNeumannData_def, map_zero, add_zero] using h1
  obtain ⟨h1, h2, h3, h4⟩ := proposition_3_6_convergence_general hd hΩ hCoeff hαMax Q f g
    hw₀ hw₁ hK hExact hg hρ hmin
  exact ⟨h1, h2, h3, h4, ⟨id, strictMono_id, h2, h4⟩⟩

/-- **Remark 4.2 (`main.tex:1440-1443`)**:
any sequence of iterates `α^[k] ∈ 𝒦` (even when `ρ` is small or zero and strict convexity is lost)
is uniformly bounded in `L^∞(Ω)` and admits a convergent subsequence in `𝒦` (both in `L^∞(Ω)` and
`L²(Ω)`). Moreover, if `J(α^[k]) → 0` under Assumption 3.1 (`α† ∈ 𝒦`), then every convergent
subsequence limit equals `α†` and the full sequence converges strongly to `α†` in `L^∞(Ω)` and
`L²(Ω)` with `F(α^[k]) → F(α†)` strongly in `H¹(Ω; ℂ)`. -/
theorem remark_4_2_bounded_and_subsequence_identification {αMax : ℝ} (hαMax : αMin < αMax)
    (Q : L2Domain Ω) (f g : HNegHalfBoundary Ω) {w₀ w₁ : ℝ} (hw₀ : 0 < w₀) (hw₁ : 0 ≤ w₁)
    {K : Set (LInftyDomain Ω)} (hK : IsAdmissibleSubset Ω αMin αMax K)
    {α_seq : ℕ → LInftyDomain Ω} (hmem : ∀ k : ℕ, α_seq k ∈ K) :
    (∀ k : ℕ, ‖α_seq k‖ ≤ max |αMin| |αMax|) ∧
    (∃ α_bar ∈ K, ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      Tendsto (α_seq ∘ ψ) atTop (𝓝 α_bar) ∧
      Tendsto (fun k ↦ lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (α_seq (ψ k)))
        atTop (𝓝 (lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) α_bar))) ∧
    (∀ {αStar : LInftyDomain Ω}, ExactSolutionInK hd hΩ hCoeff Q f g K αStar →
      Tendsto (fun k ↦ ccbmCost hd hΩ hCoeff Q f g w₀ w₁ (α_seq k)) atTop (𝓝 0) →
      Tendsto α_seq atTop (𝓝 αStar) ∧
      Tendsto (fun k ↦ lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) (α_seq k)) atTop
        (𝓝 (lInftyToL2L (volume_lt_top_of_isBoundedLipschitzDomain hΩ) αStar)) ∧
      Tendsto (fun k ↦ forwardMap hd hΩ hCoeff Q f g (α_seq k)) atTop
        (𝓝 (forwardMap hd hΩ hCoeff Q f g αStar))) := by
  let hfin := volume_lt_top_of_isBoundedLipschitzDomain hΩ
  have hbdd : ∀ k : ℕ, ‖α_seq k‖ ≤ max |αMin| |αMax| := fun k ↦
    norm_le_of_mem_admissibleClosure Ω hαMax hfin (hK.2.1 (hmem k))
  have hcpt : IsCompact K := IsAdmissibleSubset.isCompact Ω hαMax hfin hK
  obtain ⟨α_bar, hbarK, ψ, hψ_mono, hψ_lim⟩ := hcpt.tendsto_subseq hmem
  have hψ_l2 :
      Tendsto (fun k ↦ lInftyToL2L hfin (α_seq (ψ k))) atTop (𝓝 (lInftyToL2L hfin α_bar)) :=
    ((lInftyToL2L hfin).continuous.tendsto α_bar).comp hψ_lim
  refine ⟨hbdd, ⟨α_bar, hbarK, ψ, hψ_mono, hψ_lim, hψ_l2⟩, fun {αStar} hExact hJ0 ↦ ?_⟩
  have hα_lim : Tendsto α_seq atTop (𝓝 αStar) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let Kε : Set (LInftyDomain Ω) := K ∩ {α : LInftyDomain Ω | ε ≤ ‖α - αStar‖}
    by_cases hne : Kε.Nonempty
    · have hcptε : IsCompact Kε :=
        hcpt.inter_right (isClosed_le continuous_const (continuous_id.sub continuous_const).norm)
      have hcont : ContinuousOn (ccbmCost hd hΩ hCoeff Q f g w₀ w₁) Kε :=
        (continuousOn_ccbmCost hd hΩ hCoeff Q f g w₀ w₁).mono fun α hα ↦
          ⟨αMin, hCoeff.1, ae_ge_of_mem_admissibleClosure (hK.2.1 hα.1)⟩
      obtain ⟨α_bad, hbad_mem, hbad_min⟩ := hcptε.exists_isMinOn hne hcont
      set η : ℝ := ccbmCost hd hΩ hCoeff Q f g w₀ w₁ α_bad
      have hη_pos : 0 < η := by
        have hnn : 0 ≤ η := ccbmCost_nonneg hd hΩ hCoeff Q f g hw₀.le hw₁ α_bad
        refine lt_of_le_of_ne hnn fun heq ↦ ?_
        have him0 : (forwardMap hd hΩ hCoeff Q f g α_bad).im = 0 :=
          modifiedCCBMFunctional_eq_zero_imp_im_eq_zero hw₀ hw₁
            (by simpa only [η, ccbmCost_def] using heq.symm)
        have hαeq : α_bad = αStar := hExact.2.2 α_bad hbad_mem.1 him0
        have hle : ε ≤ ‖α_bad - αStar‖ := hbad_mem.2
        rw [hαeq, sub_self, norm_zero] at hle
        linarith
      obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hJ0) η hη_pos
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [dist_eq_norm]
      have hJk : ccbmCost hd hΩ hCoeff Q f g w₀ w₁ (α_seq k) < η := by
        have habs := hN k hk
        rw [Real.dist_eq, sub_zero] at habs
        exact (le_abs_self _).trans_lt habs
      by_contra hnot
      push Not at hnot
      have hmin_bad : η ≤ ccbmCost hd hΩ hCoeff Q f g w₀ w₁ (α_seq k) :=
        hbad_min ⟨hmem k, hnot⟩
      linarith
    · refine ⟨0, fun k _ ↦ ?_⟩
      rw [dist_eq_norm]
      by_contra hnot
      push Not at hnot
      exact hne ⟨α_seq k, hmem k, hnot⟩
  have hα_l2 : Tendsto (fun k ↦ lInftyToL2L hfin (α_seq k)) atTop (𝓝 (lInftyToL2L hfin αStar)) :=
    ((lInftyToL2L hfin).continuous.tendsto αStar).comp hα_lim
  have hu_lim : Tendsto (fun k ↦ forwardMap hd hΩ hCoeff Q f g (α_seq k)) atTop
      (𝓝 (forwardMap hd hΩ hCoeff Q f g αStar)) :=
    tendsto_forwardMap_of_tendsto_coeff_neumann hd hΩ hCoeff Q f tendsto_const_nhds
      (fun k ↦ ae_ge_of_mem_admissibleClosure (hK.2.1 (hmem k)))
      (ae_ge_of_mem_admissibleClosure (hK.2.1 hExact.1)) hα_lim
  exact ⟨hα_lim, hα_l2, hu_lim⟩

end VanishingNoiseConvergence

end Papers.arxiv_2602_01656
