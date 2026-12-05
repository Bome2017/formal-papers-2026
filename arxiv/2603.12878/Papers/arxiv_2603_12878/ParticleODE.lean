module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Guevara, Marco Zenari, Giorgio
   Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin, "Pulse
   desynchronization of neural populations by targeting the centroid of the limit cycle in phase
   space", arXiv:2603.12878 (v1), https://arxiv.org/abs/2603.12878v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_12878.DrivenMeanFieldODE
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-!
# Coupled 2N-Dimensional FitzHugh–Nagumo Particle ODE System

This module establishes global existence, uniqueness, and uniform Lipschitz dependence on initial
states and quenched input currents for the coupled $2N$-dimensional FitzHugh–Nagumo particle ODE
system in the dissipative cubic regime $\delta \le 0$ (`arXiv:2603.12878v1`), in Lean with
standard axioms.

## Main declarations

* `Papers.arxiv_2603_12878.existsUnique_particleSolution`: global existence and uniqueness on
  $[0, T]$ for the coupled $2N$-oscillator FitzHugh–Nagumo system.
* `Papers.arxiv_2603_12878.particleSol`, `particleSol_zero`, `particleSol_continuousOn`,
  `particleSol_hasDerivAt`, `particleSol_eq_of_hasDerivAt`: canonical global particle flow
  operator and solution API.
* `Papers.arxiv_2603_12878.particleInitLipConst`, `lipschitz_particleSol_init`: uniform
  global Lipschitz dependence of `particleSol` on `(x₀, y₀, I)` across $t \in [0, T]$.

## Source correspondence

* `main_2026_03_05.tex` (`arXiv:2603.12878v1`), Section 2.1
  Eq. `\eqref{eq:FitzHugh-Nagumo}` and Appendix A (`Propagation of chaos`,
  lines 377–387).
-/

@[expose] public section

open Filter Finset MeasureTheory Metric Set
open scoped NNReal Topology

namespace Papers.arxiv_2603_12878

private def clampPop {N : ℕ} (R : ℝ) (z : (Fin N → ℝ) × (Fin N → ℝ)) :
    (Fin N → ℝ) × (Fin N → ℝ) :=
  (fun i ↦ clampReal R (z.1 i), fun i ↦ clampReal R (z.2 i))

private theorem lipschitzWith_clampPop {N : ℕ} (R : ℝ) :
    LipschitzWith 1 (clampPop (N := N) R) := by
  refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
  simp only [NNReal.coe_one, one_mul]
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm, Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  refine max_le ?_ ?_
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (abs_clampReal_sub_le R (z₁.1 i) (z₂.1 i)).trans
      ((norm_le_pi_norm (z₁.1 - z₂.1) i).trans (le_max_left _ _))
  · refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    rw [Pi.sub_apply, Real.norm_eq_abs]
    exact (abs_clampReal_sub_le R (z₁.2 i) (z₂.2 i)).trans
      ((norm_le_pi_norm (z₁.2 - z₂.2) i).trans (le_max_right _ _))

private theorem norm_clampPop_le {N : ℕ} {R : ℝ} (hR : 0 ≤ R) (z : (Fin N → ℝ) × (Fin N → ℝ)) :
    ‖clampPop R z‖ ≤ R := by
  rw [Prod.norm_def]
  exact max_le
    ((pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ by
      rw [Real.norm_eq_abs]; exact abs_clampReal_le hR _)
    ((pi_norm_le_iff_of_nonneg hR).mpr fun i ↦ by
      rw [Real.norm_eq_abs]; exact abs_clampReal_le hR _)

private theorem clampPop_eq_self {N : ℕ} {R : ℝ} {z : (Fin N → ℝ) × (Fin N → ℝ)}
    (hz : ‖z‖ ≤ R) : clampPop R z = z := by
  rw [Prod.norm_def] at hz
  ext i
  · exact clampReal_eq_self ((norm_le_pi_norm z.1 i).trans ((le_max_left _ _).trans hz))
  · exact clampReal_eq_self ((norm_le_pi_norm z.2 i).trans ((le_max_right _ _).trans hz))

private theorem abs_meanField_sub_le (N : ℕ) (x₁ x₂ : Fin N → ℝ) :
    |meanField N x₁ - meanField N x₂| ≤ ‖x₁ - x₂‖ := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    rw [← meanField_sub, meanField_def, abs_mul, abs_inv, abs_of_pos hNpos]
    calc (N : ℝ)⁻¹ * |∑ j : Fin N, (x₁ j - x₂ j)|
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N, |x₁ j - x₂ j| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, ‖x₁ - x₂‖ := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.mpr hNpos.le)
          simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (x₁ - x₂) j
      _ = ‖x₁ - x₂‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp

private theorem sum_meanField_coupling_le (N : ℕ) (ε : ℝ) (x xc : Fin N → ℝ)
    (hxc : ∀ i, |xc i| ≤ |x i|) :
    2 * ε * ∑ i : Fin N, x i * meanField N xc ≤ 2 * |ε| * ∑ i : Fin N, x i ^ 2 := by
  rcases eq_or_ne N 0 with rfl | hN
  · simp
  · have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have hpair : ∀ i j : Fin N, 2 * ε * (x i * xc j) ≤ |ε| * (x i ^ 2 + x j ^ 2) := by
      intro i j
      have hxcj : xc j ^ 2 ≤ x j ^ 2 := by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hxc j) 2
      have hij : 2 * |x i| * |xc j| ≤ x i ^ 2 + x j ^ 2 := by
        have := two_mul_le_add_sq |x i| |xc j|
        rw [sq_abs, sq_abs] at this
        linarith
      calc 2 * ε * (x i * xc j) ≤ |2 * ε * (x i * xc j)| := le_abs_self _
        _ = |ε| * (2 * |x i| * |xc j|) := by simp only [abs_mul, abs_of_pos h2pos]; ring
        _ ≤ |ε| * (x i ^ 2 + x j ^ 2) := mul_le_mul_of_nonneg_left hij (abs_nonneg _)
    have hsum_ij : ∑ i : Fin N, ∑ j : Fin N, 2 * ε * (x i * xc j) ≤
        ∑ i : Fin N, ∑ j : Fin N, |ε| * (x i ^ 2 + x j ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ hpair i j
    have hlhs : 2 * ε * ∑ i : Fin N, x i * meanField N xc =
        (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, 2 * ε * (x i * xc j) := by
      simp only [meanField_def, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    have hrhs : (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, |ε| * (x i ^ 2 + x j ^ 2) =
        2 * |ε| * ∑ i : Fin N, x i ^ 2 := by
      simp only [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
      ring
    rw [hlhs, ← hrhs]
    exact mul_le_mul_of_nonneg_left hsum_ij (inv_nonneg.mpr hNpos.le)

/-- Global existence and uniqueness on `[0, T]` for the coupled $2N$-dimensional FitzHugh–Nagumo
particle system when `P.δ ≤ 0`. -/
theorem existsUnique_particleSolution (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) (N : ℕ) (I x₀ y₀ : Fin N → ℝ) :
    ∃ x y : Fin N → ℝ → ℝ,
      ((∀ i, x i 0 = x₀ i ∧ y i 0 = y₀ i) ∧
        (∀ i, ContinuousOn (x i) (Set.Icc 0 T) ∧ ContinuousOn (y i) (Set.Icc 0 T)) ∧
        IsParticleSolution P N I x y (Set.Icc 0 T)) ∧
      ∀ x' y' : Fin N → ℝ → ℝ,
        (∀ i, x' i 0 = x₀ i ∧ y' i 0 = y₀ i) →
        IsParticleSolution P N I x' y' (Set.Icc 0 T) →
        ∀ i, Set.EqOn (x i) (x' i) (Set.Icc 0 T) ∧ Set.EqOn (y i) (y' i) (Set.Icc 0 T) := by
  let E := (Fin N → ℝ) × (Fin N → ℝ)
  let F : ℝ → E → E := fun _ z ↦ (particleDriftX P N I z.1 z.2, particleDriftY P z.1 z.2)
  have hF_cont : Continuous (Function.uncurry F) := by
    dsimp only [E]
    refine Continuous.prodMk ?_ ?_
    · refine continuous_pi fun i ↦ ?_
      simp only [particleDriftX_def, meanField_def]
      fun_prop
    · refine continuous_pi fun i ↦ ?_
      simp only [particleDriftY_def]
      fun_prop
  have hF_lip : ∀ R : ℝ, 0 ≤ R → ∃ K : ℝ≥0, ∀ t ∈ Icc (-1) (T + 1),
      LipschitzOnWith K (F t) (closedBall 0 R) := by
    intro R hR
    refine ⟨Real.toNNReal (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.ε| + |P.α| + |P.α * P.β|),
      fun _ _ z₁ hz₁ z₂ hz₂ ↦ ?_⟩
    rw [mem_closedBall_zero_iff, Prod.norm_def] at hz₁ hz₂
    have hx₁ : ‖z₁.1‖ ≤ R := (le_max_left _ _).trans hz₁
    have hx₂ : ‖z₂.1‖ ≤ R := (le_max_left _ _).trans hz₂
    have hdx_norm : ‖z₁.1 - z₂.1‖ ≤ dist z₁ z₂ := by
      rw [Prod.dist_eq, dist_eq_norm]; exact le_max_left _ _
    have hdy_norm : ‖z₁.2 - z₂.2‖ ≤ dist z₁ z₂ := by
      rw [Prod.dist_eq, dist_eq_norm]; exact le_max_right _ _
    have hmf : |meanField N z₁.1 - meanField N z₂.1| ≤ dist z₁ z₂ :=
      (abs_meanField_sub_le N z₁.1 z₂.1).trans hdx_norm
    have hdx : dist (F 0 z₁).1 (F 0 z₂).1 ≤
        (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.ε| + |P.α| + |P.α * P.β|) * dist z₁ z₂ := by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      simp only [F, particleDriftX_def]
      have hi1 : |z₁.1 i| ≤ R := (norm_le_pi_norm z₁.1 i).trans hx₁
      have hi2 : |z₂.1 i| ≤ R := (norm_le_pi_norm z₂.1 i).trans hx₂
      have hdi1 : |z₁.1 i - z₂.1 i| ≤ dist z₁ z₂ :=
        (norm_le_pi_norm (z₁.1 - z₂.1) i).trans hdx_norm
      have hdi2 : |z₁.2 i - z₂.2 i| ≤ dist z₁ z₂ :=
        (norm_le_pi_norm (z₁.2 - z₂.2) i).trans hdy_norm
      have hcub : |z₁.1 i ^ 3 - z₂.1 i ^ 3| ≤ 3 * R ^ 2 * dist z₁ z₂ :=
        (abs_cube_sub_cube_le hR hi1 hi2).trans (by gcongr)
      have heq : P.ξ * z₁.1 i + P.δ * z₁.1 i ^ 3 + P.ν * z₁.2 i +
          P.ε * meanField N z₁.1 + P.μ + P.σ * I i -
          (P.ξ * z₂.1 i + P.δ * z₂.1 i ^ 3 + P.ν * z₂.2 i +
            P.ε * meanField N z₂.1 + P.μ + P.σ * I i) =
          P.ξ * (z₁.1 i - z₂.1 i) + P.δ * (z₁.1 i ^ 3 - z₂.1 i ^ 3) +
          P.ν * (z₁.2 i - z₂.2 i) + P.ε * (meanField N z₁.1 - meanField N z₂.1) := by ring
      rw [heq]
      calc |P.ξ * (z₁.1 i - z₂.1 i) + P.δ * (z₁.1 i ^ 3 - z₂.1 i ^ 3) +
            P.ν * (z₁.2 i - z₂.2 i) + P.ε * (meanField N z₁.1 - meanField N z₂.1)|
          ≤ |P.ξ * (z₁.1 i - z₂.1 i)| + |P.δ * (z₁.1 i ^ 3 - z₂.1 i ^ 3)| +
            |P.ν * (z₁.2 i - z₂.2 i)| + |P.ε * (meanField N z₁.1 - meanField N z₂.1)| :=
            (abs_add_le _ _).trans
              (by gcongr; exact (abs_add_le _ _).trans (by gcongr; exact abs_add_le _ _))
        _ = |P.ξ| * |z₁.1 i - z₂.1 i| + |P.δ| * |z₁.1 i ^ 3 - z₂.1 i ^ 3| +
            |P.ν| * |z₁.2 i - z₂.2 i| + |P.ε| * |meanField N z₁.1 - meanField N z₂.1| := by
            simp only [abs_mul]
        _ ≤ |P.ξ| * dist z₁ z₂ + |P.δ| * (3 * R ^ 2 * dist z₁ z₂) +
            |P.ν| * dist z₁ z₂ + |P.ε| * dist z₁ z₂ := by gcongr
        _ ≤ (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.ε| + |P.α| + |P.α * P.β|) * dist z₁ z₂ := by
            have hnn : 0 ≤ (|P.α| + |P.α * P.β|) * dist z₁ z₂ := by positivity
            linarith
    have hdy : dist (F 0 z₁).2 (F 0 z₂).2 ≤
        (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.ε| + |P.α| + |P.α * P.β|) * dist z₁ z₂ := by
      rw [dist_eq_norm]
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      rw [Pi.sub_apply, Real.norm_eq_abs]
      simp only [F, particleDriftY_def]
      have hdi1 : |z₁.1 i - z₂.1 i| ≤ dist z₁ z₂ :=
        (norm_le_pi_norm (z₁.1 - z₂.1) i).trans hdx_norm
      have hdi2 : |z₁.2 i - z₂.2 i| ≤ dist z₁ z₂ :=
        (norm_le_pi_norm (z₁.2 - z₂.2) i).trans hdy_norm
      have heq : P.α * (z₁.1 i + P.β * z₁.2 i + P.γ) - P.α * (z₂.1 i + P.β * z₂.2 i + P.γ) =
          P.α * (z₁.1 i - z₂.1 i) + (P.α * P.β) * (z₁.2 i - z₂.2 i) := by ring
      rw [heq]
      calc |P.α * (z₁.1 i - z₂.1 i) + (P.α * P.β) * (z₁.2 i - z₂.2 i)|
          ≤ |P.α * (z₁.1 i - z₂.1 i)| + |(P.α * P.β) * (z₁.2 i - z₂.2 i)| := abs_add_le _ _
        _ = |P.α| * |z₁.1 i - z₂.1 i| + |P.α * P.β| * |z₁.2 i - z₂.2 i| := by simp only [abs_mul]
        _ ≤ |P.α| * dist z₁ z₂ + |P.α * P.β| * dist z₁ z₂ := by gcongr
        _ ≤ (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.ε| + |P.α| + |P.α * P.β|) * dist z₁ z₂ := by
            have hnn : 0 ≤ (|P.ξ| + 3 * |P.δ| * R ^ 2 + |P.ν| + |P.ε|) * dist z₁ z₂ := by
              positivity
            linarith
    rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Prod.dist_eq]
    exact (max_le hdx hdy).trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)
  have hapriori : ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ z : ℝ → E, z 0 = (x₀, y₀) →
      (∀ t ∈ Icc (-1) (T + 1), HasDerivWithinAt z (F t (clampPop R (z t))) (Icc (-1) (T + 1)) t) →
      ∀ t ∈ Icc 0 T, ‖z t‖ ≤ B := by
    let K_p : ℝ := drivenLyapunovRate P + 2 * |P.ε|
    let C_p : ℝ := ∑ i : Fin N, ((P.μ + P.σ * I i) ^ 2 + (P.α * P.γ) ^ 2)
    let E0_val : ℝ := ∑ i : Fin N, (x₀ i ^ 2 + y₀ i ^ 2)
    let B₀ : ℝ := (E0_val + T * C_p) * Real.exp (K_p * T)
    have hKp_nn : 0 ≤ K_p := add_nonneg (drivenLyapunovRate_nonneg P) (by positivity)
    have hCp_nn : 0 ≤ C_p := Finset.sum_nonneg fun _ _ ↦ by positivity
    refine ⟨B₀ + 1, by positivity, fun R hR1 z hz0 hz_deriv t ht ↦ ?_⟩
    have hR0 : 0 ≤ R := zero_le_one.trans hR1
    let En : ℝ → ℝ := fun s ↦ ∑ i : Fin N, ((z s).1 i ^ 2 + (z s).2 i ^ 2)
    let En' : ℝ → ℝ := fun s ↦ ∑ i : Fin N,
      (2 * (z s).1 i * (F s (clampPop R (z s))).1 i +
       2 * (z s).2 i * (F s (clampPop R (z s))).2 i)
    have hEn_deriv : ∀ s ∈ Icc 0 T, HasDerivAt En (En' s) s := by
      intro s hs
      have hnhds : Icc (-1 : ℝ) (T + 1) ∈ 𝓝 s :=
        Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
      have hd := (hz_deriv s ⟨by linarith [hs.1], by linarith [hs.2]⟩).hasDerivAt hnhds
      have hd1 :=
        (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt.comp_hasDerivAt s hd
      have hd2 :=
        (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt.comp_hasDerivAt s hd
      refine HasDerivAt.fun_sum fun i _ ↦ ?_
      have hdi1 : HasDerivAt (fun r ↦ (z r).1 i) ((F s (clampPop R (z s))).1 i) s :=
        hasDerivAt_pi.mp hd1 i
      have hdi2 : HasDerivAt (fun r ↦ (z r).2 i) ((F s (clampPop R (z s))).2 i) s :=
        hasDerivAt_pi.mp hd2 i
      convert (hdi1.pow 2).add (hdi2.pow 2) using 1
      ring
    have hEn_le : ∀ s ∈ Icc 0 T, En' s ≤ K_p * En s + C_p := by
      intro s _
      set xc : Fin N → ℝ := fun i ↦ clampReal R ((z s).1 i)
      set yc : Fin N → ℝ := fun i ↦ clampReal R ((z s).2 i)
      have hmf_bound : 2 * P.ε * ∑ i : Fin N, (z s).1 i * meanField N xc ≤
          2 * |P.ε| * ∑ i : Fin N, (z s).1 i ^ 2 :=
        sum_meanField_coupling_le N P.ε (z s).1 xc fun i ↦ abs_clampReal_le_abs hR0 ((z s).1 i)
      have hterm : ∀ i : Fin N,
          2 * (z s).1 i * (P.ξ * xc i + P.δ * xc i ^ 3 + P.ν * yc i + (P.μ + P.σ * I i)) +
          2 * (z s).2 i * (P.α * (xc i + P.β * yc i + P.γ)) ≤
          drivenLyapunovRate P * ((z s).1 i ^ 2 + (z s).2 i ^ 2) +
            ((P.μ + P.σ * I i) ^ 2 + (P.α * P.γ) ^ 2) := fun i ↦
        fhn_pair_lyapunov P ((z s).1 i) (xc i) ((z s).2 i) (yc i) (xc i ^ 3)
          (P.μ + P.σ * I i) P.γ (abs_clampReal_le_abs hR0 _) (abs_clampReal_le_abs hR0 _)
          (mul_nonpos_of_nonpos_of_nonneg hδ (zero_le_mul_clampReal_cube hR0 _))
      have hsum_terms : ∑ i : Fin N,
          (2 * (z s).1 i * (P.ξ * xc i + P.δ * xc i ^ 3 + P.ν * yc i + (P.μ + P.σ * I i)) +
           2 * (z s).2 i * (P.α * (xc i + P.β * yc i + P.γ))) ≤
          drivenLyapunovRate P * En s + C_p := by
        refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).trans_eq ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hEn_split : En' s = (∑ i : Fin N,
          (2 * (z s).1 i * (P.ξ * xc i + P.δ * xc i ^ 3 + P.ν * yc i + (P.μ + P.σ * I i)) +
           2 * (z s).2 i * (P.α * (xc i + P.β * yc i + P.γ)))) +
          2 * P.ε * ∑ i : Fin N, (z s).1 i * meanField N xc := by
        simp only [En', F, clampPop, particleDriftX_def, particleDriftY_def, xc, yc]
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      have hmf_en : 2 * |P.ε| * ∑ i : Fin N, (z s).1 i ^ 2 ≤ 2 * |P.ε| * En s := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
        exact le_add_of_nonneg_right (sq_nonneg _)
      have hKp_eq : K_p * En s = drivenLyapunovRate P * En s + 2 * |P.ε| * En s := by
        dsimp only [K_p]; ring
      linarith
    have hEn0 : En 0 = E0_val := by simp [En, E0_val, hz0]
    have hEnt : En t ≤ B₀ := by
      have hg := gronwall_deriv_bound (by positivity : 0 ≤ En 0) hKp_nn hCp_nn hEn_deriv hEn_le t ht
      rwa [hEn0] at hg
    have hsq_le : ∀ x : ℝ, x ^ 2 ≤ B₀ → |x| ≤ B₀ + 1 := fun x hx ↦ by
      rcases le_total |x| 1 with hx1 | hx1
      · linarith [show 0 ≤ B₀ by positivity]
      · calc |x| = 1 * |x| := (one_mul _).symm
          _ ≤ |x| * |x| := mul_le_mul_of_nonneg_right hx1 (abs_nonneg _)
          _ = x ^ 2 := by rw [← sq, sq_abs]
          _ ≤ B₀ + 1 := by linarith
    have hcoord1 : ∀ i : Fin N, |(z t).1 i| ≤ B₀ + 1 := fun i ↦ by
      refine hsq_le _ ?_
      have hi : (z t).1 i ^ 2 ≤ (z t).1 i ^ 2 + (z t).2 i ^ 2 :=
        le_add_of_nonneg_right (sq_nonneg _)
      exact hi.trans ((Finset.single_le_sum (f := fun j ↦ (z t).1 j ^ 2 + (z t).2 j ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans hEnt)
    have hcoord2 : ∀ i : Fin N, |(z t).2 i| ≤ B₀ + 1 := fun i ↦ by
      refine hsq_le _ ?_
      have hi : (z t).2 i ^ 2 ≤ (z t).1 i ^ 2 + (z t).2 i ^ 2 :=
        le_add_of_nonneg_left (sq_nonneg _)
      exact hi.trans ((Finset.single_le_sum (f := fun j ↦ (z t).1 j ^ 2 + (z t).2 j ^ 2)
        (fun _ _ ↦ by positivity) (Finset.mem_univ i)).trans hEnt)
    rw [Prod.norm_def]
    refine max_le ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hcoord1)
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr hcoord2)
  obtain ⟨z, ⟨hz0, hz_cont, hz_sol⟩, hz_uniq⟩ := existsUnique_ode_of_apriori_bound clampPop F hT
    (x₀, y₀) (fun R _ ↦ lipschitzWith_clampPop R) (fun _ hR ↦ norm_clampPop_le hR)
    (fun _ _ _ h ↦ clampPop_eq_self h) hF_cont hF_lip hapriori
  refine ⟨fun i s ↦ (z s).1 i, fun i s ↦ (z s).2 i, ⟨?_, ?_, ?_⟩, fun x' y' h0' hsol' ↦ ?_⟩
  · intro i
    exact ⟨congrFun (congrArg Prod.fst hz0) i, congrFun (congrArg Prod.snd hz0) i⟩
  · intro i
    have h1 := (continuous_apply i).comp_continuousOn
      ((ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).continuous.comp_continuousOn hz_cont)
    have h2 := (continuous_apply i).comp_continuousOn
      ((ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).continuous.comp_continuousOn hz_cont)
    exact ⟨h1, h2⟩
  · rw [isParticleSolution_def]
    intro t ht i
    have hd := hz_sol t ht
    have hd1 :=
      (ContinuousLinearMap.fst ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    have hd2 :=
      (ContinuousLinearMap.snd ℝ (Fin N → ℝ) (Fin N → ℝ)).hasFDerivAt.comp_hasDerivAt t hd
    exact ⟨hasDerivAt_pi.mp hd1 i, hasDerivAt_pi.mp hd2 i⟩
  · let z' : ℝ → E := fun s ↦ (fun i ↦ x' i s, fun i ↦ y' i s)
    have hz'0 : z' 0 = (x₀, y₀) := by
      ext i
      · exact (h0' i).1
      · exact (h0' i).2
    have hz'_sol : ∀ t ∈ Icc 0 T, HasDerivAt z' (F t (z' t)) t := by
      intro t ht
      rw [isParticleSolution_def] at hsol'
      exact (hasDerivAt_pi.mpr fun i ↦ (hsol' t ht i).1).prodMk
        (hasDerivAt_pi.mpr fun i ↦ (hsol' t ht i).2)
    have heq := hz_uniq z' hz'0 hz'_sol
    intro i
    exact ⟨fun t ht ↦ congrFun (congrArg Prod.fst (heq ht)) i,
      fun t ht ↦ congrFun (congrArg Prod.snd (heq ht)) i⟩

/-- Canonical global solution operator `(x, y)` on `[0, T]` for the coupled $N$-particle
FitzHugh–Nagumo ODE system with parameters `P`, horizon `T`, initial state `(x₀, y₀)`, and
quenched input currents `I`. -/
noncomputable def particleSol (P : FitzHughNagumoParams) (N : ℕ) (T : ℝ)
    (x₀ y₀ I : Fin N → ℝ) : ℝ → (Fin N → ℝ) × (Fin N → ℝ) :=
  if h : P.δ ≤ 0 ∧ 0 < T then
    let sol := Classical.choose (existsUnique_particleSolution P h.1 h.2 N I x₀ y₀)
    let y := Classical.choose (Classical.choose_spec
      (existsUnique_particleSolution P h.1 h.2 N I x₀ y₀))
    fun s ↦ (fun i ↦ sol i s, fun i ↦ y i s)
  else
    fun _ ↦ (x₀, y₀)

/-- Initial condition `particleSol P N T x₀ y₀ I 0 = (x₀, y₀)` when `P.δ ≤ 0` and `0 < T`. -/
theorem particleSol_zero (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    (N : ℕ) (x₀ y₀ I : Fin N → ℝ) :
    particleSol P N T x₀ y₀ I 0 = (x₀, y₀) := by
  rw [particleSol, dite_eq_left ⟨hδ, hT⟩]
  have hspec := (Classical.choose_spec (Classical.choose_spec
    (existsUnique_particleSolution P hδ hT N I x₀ y₀))).1.1
  ext i
  · exact (hspec i).1
  · exact (hspec i).2

/-- Continuity of `particleSol P N T x₀ y₀ I` on `[0, T]` when `P.δ ≤ 0` and `0 < T`. -/
theorem particleSol_continuousOn (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    (N : ℕ) (x₀ y₀ I : Fin N → ℝ) :
    ContinuousOn (particleSol P N T x₀ y₀ I) (Set.Icc 0 T) := by
  rw [particleSol, dite_eq_left ⟨hδ, hT⟩]
  have hspec := (Classical.choose_spec (Classical.choose_spec
    (existsUnique_particleSolution P hδ hT N I x₀ y₀))).1.2.1
  refine ContinuousOn.prodMk ?_ ?_
  · refine continuousOn_pi.mpr fun i ↦ (hspec i).1
  · refine continuousOn_pi.mpr fun i ↦ (hspec i).2

/-- Pointwise derivative property of `particleSol P N T x₀ y₀ I` at every `t ∈ [0, T]` and
oscillator `i : Fin N` when `P.δ ≤ 0` and `0 < T`. -/
theorem particleSol_hasDerivAt (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    (N : ℕ) (x₀ y₀ I : Fin N → ℝ) {t : ℝ} (ht : t ∈ Set.Icc 0 T) (i : Fin N) :
    HasDerivAt (fun s ↦ (particleSol P N T x₀ y₀ I s).1 i)
      (particleDriftX P N I (particleSol P N T x₀ y₀ I t).1
        (particleSol P N T x₀ y₀ I t).2 i) t ∧
    HasDerivAt (fun s ↦ (particleSol P N T x₀ y₀ I s).2 i)
      (particleDriftY P (particleSol P N T x₀ y₀ I t).1
        (particleSol P N T x₀ y₀ I t).2 i) t := by
  rw [particleSol, dite_eq_left ⟨hδ, hT⟩]
  have hspec := (Classical.choose_spec (Classical.choose_spec
    (existsUnique_particleSolution P hδ hT N I x₀ y₀))).1.2.2
  rw [isParticleSolution_def] at hspec
  exact hspec t ht i

/-- Uniqueness characterization: any coupled particle solution `(x, y)` on `[0, T]` with initial
value `(x₀, y₀)` agrees with `particleSol P N T x₀ y₀ I` on `[0, T]` when `P.δ ≤ 0`. -/
theorem particleSol_eq_of_hasDerivAt (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0) {T : ℝ} (hT : 0 < T)
    (N : ℕ) (x₀ y₀ I : Fin N → ℝ) {x y : Fin N → ℝ → ℝ}
    (h0 : ∀ i, x i 0 = x₀ i ∧ y i 0 = y₀ i)
    (hsol : IsParticleSolution P N I x y (Set.Icc 0 T)) :
    ∀ t ∈ Set.Icc 0 T, ∀ i,
      x i t = (particleSol P N T x₀ y₀ I t).1 i ∧
      y i t = (particleSol P N T x₀ y₀ I t).2 i := by
  rw [particleSol, dite_eq_left ⟨hδ, hT⟩]
  have huniq := (Classical.choose_spec (Classical.choose_spec
    (existsUnique_particleSolution P hδ hT N I x₀ y₀))).2 x y h0 hsol
  intro t ht i
  exact ⟨(huniq i).1 ht |>.symm, (huniq i).2 ht |>.symm⟩

/-- Global Lipschitz constant for `particleSol P N T` with respect to `(x₀, y₀, I)` uniformly
over `t ∈ [0, T]`. -/
noncomputable def particleInitLipConst (P : FitzHughNagumoParams) (N : ℕ) (T : ℝ) : ℝ≥0 :=
  let T₀ := max T 0
  let K_p := drivenLyapunovRate P + 2 * |P.ε|
  Real.toNNReal √((2 * N + T₀ * N * P.σ ^ 2) * Real.exp (K_p * T₀))

/-- Uniform global Lipschitz dependence of `particleSol P N T x₀ y₀ I t` on `(x₀, y₀, I)`
across all `t ∈ [0, T]` when `P.δ ≤ 0`. -/
theorem lipschitz_particleSol_init (P : FitzHughNagumoParams) (hδ : P.δ ≤ 0)
    {T : ℝ} (hT : 0 < T) (N : ℕ) :
    ∀ t ∈ Set.Icc 0 T, LipschitzWith (particleInitLipConst P N T)
      (fun q : (Fin N → ℝ) × (Fin N → ℝ) × (Fin N → ℝ) ↦
        particleSol P N T q.1 q.2.1 q.2.2 t) := by
  intro t ht
  let K_p : ℝ := drivenLyapunovRate P + 2 * |P.ε|
  let L_sq : ℝ := (2 * N + T * N * P.σ ^ 2) * Real.exp (K_p * T)
  have hKp_nn : 0 ≤ K_p := add_nonneg (drivenLyapunovRate_nonneg P) (by positivity)
  have hL_nn : 0 ≤ L_sq := by positivity
  have hT0 : max T 0 = T := max_eq_left hT.le
  have hK_eq : particleInitLipConst P N T = Real.toNNReal √L_sq := by
    simp only [particleInitLipConst, hT0, L_sq, K_p]
  rw [hK_eq]
  refine LipschitzWith.of_dist_le_mul fun q₁ q₂ ↦ ?_
  obtain ⟨x₁, y₁, I₁⟩ := q₁
  obtain ⟨x₂, y₂, I₂⟩ := q₂
  let du : Fin N → ℝ → ℝ := fun i s ↦
    (particleSol P N T x₁ y₁ I₁ s).1 i - (particleSol P N T x₂ y₂ I₂ s).1 i
  let dv : Fin N → ℝ → ℝ := fun i s ↦
    (particleSol P N T x₁ y₁ I₁ s).2 i - (particleSol P N T x₂ y₂ I₂ s).2 i
  let Δ : ℝ → ℝ := fun s ↦ ∑ i : Fin N, (du i s ^ 2 + dv i s ^ 2)
  let Δ' : ℝ → ℝ := fun s ↦ ∑ i : Fin N,
    (2 * du i s * (particleDriftX P N I₁ (particleSol P N T x₁ y₁ I₁ s).1
        (particleSol P N T x₁ y₁ I₁ s).2 i -
      particleDriftX P N I₂ (particleSol P N T x₂ y₂ I₂ s).1
        (particleSol P N T x₂ y₂ I₂ s).2 i) +
     2 * dv i s * (particleDriftY P (particleSol P N T x₁ y₁ I₁ s).1
        (particleSol P N T x₁ y₁ I₁ s).2 i -
      particleDriftY P (particleSol P N T x₂ y₂ I₂ s).1
        (particleSol P N T x₂ y₂ I₂ s).2 i))
  have hΔ_deriv : ∀ s ∈ Icc 0 T, HasDerivAt Δ (Δ' s) s := by
    intro s hs
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hd1 := particleSol_hasDerivAt P hδ hT N x₁ y₁ I₁ hs i
    have hd2 := particleSol_hasDerivAt P hδ hT N x₂ y₂ I₂ hs i
    have hdu : HasDerivAt (du i) _ s := hd1.1.sub hd2.1
    have hdv : HasDerivAt (dv i) _ s := hd1.2.sub hd2.2
    convert (hdu.pow 2).add (hdv.pow 2) using 1
    ring
  let C_I : ℝ := P.σ ^ 2 * ∑ i : Fin N, (I₁ i - I₂ i) ^ 2
  have hΔ_le : ∀ s ∈ Icc 0 T, Δ' s ≤ K_p * Δ s + C_I := by
    intro s _
    have hmf_coup : 2 * P.ε * ∑ i : Fin N, du i s * meanField N (fun j ↦ du j s) ≤
        2 * |P.ε| * ∑ i : Fin N, du i s ^ 2 :=
      sum_meanField_coupling_le N P.ε (fun i ↦ du i s) (fun i ↦ du i s) fun _ ↦ le_rfl
    have hterm : ∀ i : Fin N,
        2 * du i s * (P.ξ * du i s + P.δ * ((particleSol P N T x₁ y₁ I₁ s).1 i ^ 3 -
          (particleSol P N T x₂ y₂ I₂ s).1 i ^ 3) + P.ν * dv i s + P.σ * (I₁ i - I₂ i)) +
        2 * dv i s * (P.α * (du i s + P.β * dv i s)) ≤
        drivenLyapunovRate P * (du i s ^ 2 + dv i s ^ 2) + (P.σ * (I₁ i - I₂ i)) ^ 2 := by
      intro i
      set a := (particleSol P N T x₁ y₁ I₁ s).1 i
      set b := (particleSol P N T x₂ y₂ I₂ s).1 i
      have hquad : 0 ≤ (a - b) ^ 2 * (a ^ 2 + a * b + b ^ 2) :=
        mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (a + b / 2), sq_nonneg b])
      have hcube : P.δ * (du i s * (a ^ 3 - b ^ 3)) ≤ 0 := by
        have heq : du i s * (a ^ 3 - b ^ 3) = (a - b) ^ 2 * (a ^ 2 + a * b + b ^ 2) := by
          dsimp only [du, a, b]; ring
        rw [heq]
        exact mul_nonpos_of_nonpos_of_nonneg hδ hquad
      have hpair := fhn_pair_lyapunov P (du i s) (du i s) (dv i s) (dv i s) (a ^ 3 - b ^ 3)
        (P.σ * (I₁ i - I₂ i)) 0 le_rfl le_rfl hcube
      simp only [add_zero, mul_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow] at hpair
      exact hpair
    have hsum_terms : ∑ i : Fin N,
        (2 * du i s * (P.ξ * du i s + P.δ * ((particleSol P N T x₁ y₁ I₁ s).1 i ^ 3 -
          (particleSol P N T x₂ y₂ I₂ s).1 i ^ 3) + P.ν * dv i s + P.σ * (I₁ i - I₂ i)) +
         2 * dv i s * (P.α * (du i s + P.β * dv i s))) ≤
        drivenLyapunovRate P * Δ s + C_I := by
      refine (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i).trans_eq ?_
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      simp only [C_I, Finset.mul_sum, mul_pow, Δ]
    have hΔ'_split : Δ' s = (∑ i : Fin N,
        (2 * du i s * (P.ξ * du i s + P.δ * ((particleSol P N T x₁ y₁ I₁ s).1 i ^ 3 -
          (particleSol P N T x₂ y₂ I₂ s).1 i ^ 3) + P.ν * dv i s + P.σ * (I₁ i - I₂ i)) +
         2 * dv i s * (P.α * (du i s + P.β * dv i s)))) +
        2 * P.ε * ∑ i : Fin N, du i s * meanField N (fun j ↦ du j s) := by
      simp only [Δ', particleDriftX_def, particleDriftY_def, meanField_sub, du, dv]
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hmf_Δ : 2 * |P.ε| * ∑ i : Fin N, du i s ^ 2 ≤ 2 * |P.ε| * Δ s := by
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by positivity)
      exact le_add_of_nonneg_right (sq_nonneg _)
    have hKp_eq : K_p * Δ s = drivenLyapunovRate P * Δ s + 2 * |P.ε| * Δ s := by
      dsimp only [K_p]; ring
    linarith
  have hΔ0 : Δ 0 = ∑ i : Fin N, ((x₁ i - x₂ i) ^ 2 + (y₁ i - y₂ i) ^ 2) := by
    simp [Δ, du, dv, particleSol_zero P hδ hT]
  have hΔ0_nn : 0 ≤ Δ 0 := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hCI_nn : 0 ≤ C_I := mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hΔt := gronwall_deriv_bound hΔ0_nn hKp_nn hCI_nn hΔ_deriv hΔ_le t ht
  rw [hΔ0] at hΔt
  set d := dist (x₁, y₁, I₁) (x₂, y₂, I₂)
  have hd_x : ‖x₁ - x₂‖ ≤ d := by
    dsimp only [d]
    rw [← dist_eq_norm, Prod.dist_eq]
    exact le_max_left _ _
  have hd_y : ‖y₁ - y₂‖ ≤ d := by
    dsimp only [d]
    rw [← dist_eq_norm, Prod.dist_eq, Prod.dist_eq]
    exact (le_max_left _ _).trans (le_max_right _ _)
  have hd_I : ‖I₁ - I₂‖ ≤ d := by
    dsimp only [d]
    rw [← dist_eq_norm, Prod.dist_eq, Prod.dist_eq]
    exact (le_max_right _ _).trans (le_max_right _ _)
  have hsum_x : ∑ i : Fin N, (x₁ i - x₂ i) ^ 2 ≤ N * d ^ 2 := by
    calc ∑ i : Fin N, (x₁ i - x₂ i) ^ 2
        ≤ ∑ _i : Fin N, d ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hpi := norm_le_pi_norm (x₁ - x₂) i
          rw [Pi.sub_apply, Real.norm_eq_abs] at hpi
          have hi : |x₁ i - x₂ i| ≤ d := hpi.trans hd_x
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = N * d ^ 2 := by simp
  have hsum_y : ∑ i : Fin N, (y₁ i - y₂ i) ^ 2 ≤ N * d ^ 2 := by
    calc ∑ i : Fin N, (y₁ i - y₂ i) ^ 2
        ≤ ∑ _i : Fin N, d ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hpi := norm_le_pi_norm (y₁ - y₂) i
          rw [Pi.sub_apply, Real.norm_eq_abs] at hpi
          have hi : |y₁ i - y₂ i| ≤ d := hpi.trans hd_y
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = N * d ^ 2 := by simp
  have hsum_I : ∑ i : Fin N, (I₁ i - I₂ i) ^ 2 ≤ N * d ^ 2 := by
    calc ∑ i : Fin N, (I₁ i - I₂ i) ^ 2
        ≤ ∑ _i : Fin N, d ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have hpi := norm_le_pi_norm (I₁ - I₂) i
          rw [Pi.sub_apply, Real.norm_eq_abs] at hpi
          have hi : |I₁ i - I₂ i| ≤ d := hpi.trans hd_I
          simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hi 2
      _ = N * d ^ 2 := by simp
  have hΔ_d : Δ t ≤ L_sq * d ^ 2 := by
    have h0_le : ∑ i : Fin N, ((x₁ i - x₂ i) ^ 2 + (y₁ i - y₂ i) ^ 2) ≤ 2 * N * d ^ 2 := by
      rw [Finset.sum_add_distrib]
      linarith
    have hCI_le : T * C_I ≤ T * N * P.σ ^ 2 * d ^ 2 := by
      dsimp only [C_I]
      calc T * (P.σ ^ 2 * ∑ i : Fin N, (I₁ i - I₂ i) ^ 2)
          ≤ T * (P.σ ^ 2 * (N * d ^ 2)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum_I (sq_nonneg _)) hT.le
        _ = T * N * P.σ ^ 2 * d ^ 2 := by ring
    have hpoly : (∑ i : Fin N, ((x₁ i - x₂ i) ^ 2 + (y₁ i - y₂ i) ^ 2)) + T * C_I ≤
        (2 * N + T * N * P.σ ^ 2) * d ^ 2 := by linarith
    calc Δ t ≤ ((∑ i : Fin N, ((x₁ i - x₂ i) ^ 2 + (y₁ i - y₂ i) ^ 2)) + T * C_I) *
          Real.exp (K_p * T) := hΔt
      _ ≤ ((2 * N + T * N * P.σ ^ 2) * d ^ 2) * Real.exp (K_p * T) :=
          mul_le_mul_of_nonneg_right hpoly (Real.exp_pos _).le
      _ = L_sq * d ^ 2 := by dsimp only [L_sq]; ring
  have hcoord_le : ∀ i : Fin N, |du i t| ≤ √L_sq * d ∧ |dv i t| ≤ √L_sq * d := fun i ↦ by
    have h1 : du i t ^ 2 ≤ (√L_sq * d) ^ 2 := by
      have hi : du i t ^ 2 ≤ du i t ^ 2 + dv i t ^ 2 := le_add_of_nonneg_right (sq_nonneg _)
      have hs : du i t ^ 2 + dv i t ^ 2 ≤ Δ t :=
        Finset.single_le_sum (f := fun j ↦ du j t ^ 2 + dv j t ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ i)
      rw [mul_pow, Real.sq_sqrt hL_nn]
      exact hi.trans (hs.trans hΔ_d)
    have h2 : dv i t ^ 2 ≤ (√L_sq * d) ^ 2 := by
      have hi : dv i t ^ 2 ≤ du i t ^ 2 + dv i t ^ 2 := le_add_of_nonneg_left (sq_nonneg _)
      have hs : du i t ^ 2 + dv i t ^ 2 ≤ Δ t :=
        Finset.single_le_sum (f := fun j ↦ du j t ^ 2 + dv j t ^ 2)
          (fun _ _ ↦ by positivity) (Finset.mem_univ i)
      rw [mul_pow, Real.sq_sqrt hL_nn]
      exact hi.trans (hs.trans hΔ_d)
    have hrhs_nn : 0 ≤ √L_sq * d := mul_nonneg (Real.sqrt_nonneg _) dist_nonneg
    exact ⟨abs_le.mpr (abs_le_of_sq_le_sq' h1 hrhs_nn),
      abs_le.mpr (abs_le_of_sq_le_sq' h2 hrhs_nn)⟩
  have hdist_le : dist (particleSol P N T x₁ y₁ I₁ t) (particleSol P N T x₂ y₂ I₂ t) ≤
      √L_sq * d := by
    rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
    refine max_le
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
        by rw [Pi.sub_apply, Real.norm_eq_abs]; exact (hcoord_le i).1)
      ((pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦
        by rw [Pi.sub_apply, Real.norm_eq_abs]; exact (hcoord_le i).2)
  exact hdist_le.trans (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) dist_nonneg)

end Papers.arxiv_2603_12878
