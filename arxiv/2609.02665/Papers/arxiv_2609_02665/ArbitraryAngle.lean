module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denis S. Grebenkov, "Survival in a
   partially reactive wedge", arXiv:2609.02665 (v1), https://arxiv.org/abs/2609.02665. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_02665.Defs
public import Papers.arxiv_2609_02665.ExactIntegerWedge
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Arbitrary-Angle Connection Conjecture, Rescaled Inner Function, and Table 1 Checks

Formalization of Section 2.5 (Eqs. (16)–(17) and Table 1 half-integer benchmarks) of
Denis S. Grebenkov, *Survival in a partially reactive wedge* (`arXiv:2609.02665v1`).

## Main declarations

- `Papers.arxiv_2609_02665.arbitraryAngleConnectionConjecture`:
  Open conjecture Eq. (16): existence of a classical stationary inner
  Robin solution `u` with uniform far-field asymptotic `u(ρ, φ) / ρ^ν → (1 / Γ(1 + ν)) cos(ν φ)`.
- `Papers.arxiv_2609_02665.tendsto_ray_of_uniform_farField`:
  Uniform far-field matching implies ray-wise convergence along every interior ray.
- `Papers.arxiv_2609_02665.arbitraryAngleConnectionConjecture_pi_div_nat`:
  Unconditional proof of the conjecture for all integer-ratio angles `α = π / n` (`n ≥ 1`).
- `Papers.arxiv_2609_02665.apexPrefactor_of_arbitraryAngleConnectionConjecture`:
  Conditional apex prefactor formula Eq. (17) coupled with uniform far-field
  behavior and continuous `r → 0⁺` convergence.
- `Papers.arxiv_2609_02665.rescaledInner_truncatedSector_properties`:
  Truncated-sector PDE, boundary regularity, apex reciprocity `1 / v_∞(0, 0) = b_ν`, and uniform
  far-field arc convergence for the rescaled inner solution `v_∞ = u / b_ν`.
- `Papers.arxiv_2609_02665.conjecturedConnection_three_halves`,
  `Papers.arxiv_2609_02665.conjecturedConnection_five_halves`:
  Exact symbolic evaluations of the Table 1 half-integer Gamma values `1 / Γ(5 / 2)` and
  `1 / Γ(7 / 2)`.
-/

public section

namespace Papers.arxiv_2609_02665

open Real Filter
open scoped Topology

/-- Open conjecture (Eq. (16), ): for any wedge opening angle `α`, there
exists a classical stationary inner Robin solution `u` whose far-field behavior satisfies
`u(ρ, φ) / ρ^ν → b_ν cos(ν φ)` uniformly for `φ ∈ [-α / 2, α / 2]` with connection coefficient
`b_ν = 1 / Γ(1 + ν)` where `ν = π / α`. -/
def arbitraryAngleConnectionConjecture (α : ℝ) : Prop :=
  ∃ u : ℝ → ℝ → ℝ, IsInnerRobinSolution α u ∧
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ ρ φ : ℝ, R ≤ ρ → -α / 2 ≤ φ → φ ≤ α / 2 →
        |u ρ φ / ρ ^ wedgeExponent α -
          (1 / Real.Gamma (1 + wedgeExponent α)) * Real.cos (wedgeExponent α * φ)| < ε

/-- For `α > 0`, uniform far-field convergence `u(ρ, φ) / ρ^ν → b_ν cos(ν φ)` on `[-α / 2, α / 2]`
implies ray-wise convergence `u(ρ, φ) / (ρ^ν cos(ν φ)) → b_ν` along every interior ray
`-α / 2 < φ < α / 2` (Eq. (9)). -/
theorem tendsto_ray_of_uniform_farField
    {α b_ν : ℝ} {u : ℝ → ℝ → ℝ} (hα : 0 < α)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ ρ φ : ℝ, R ≤ ρ → -α / 2 ≤ φ → φ ≤ α / 2 →
        |u ρ φ / ρ ^ wedgeExponent α - b_ν * Real.cos (wedgeExponent α * φ)| < ε) :
    ∀ φ : ℝ, -α / 2 < φ ∧ φ < α / 2 →
      Filter.Tendsto
        (fun ρ ↦ u ρ φ / (ρ ^ wedgeExponent α * Real.cos (wedgeExponent α * φ)))
        Filter.atTop (nhds b_ν) := by
  intro φ ⟨hφ_low, hφ_high⟩
  have hν_pos : 0 < wedgeExponent α := div_pos Real.pi_pos hα
  have hcos_pos : 0 < Real.cos (wedgeExponent α * φ) := by
    refine Real.cos_pos_of_mem_Ioo ⟨?_, ?_⟩
    · have hmul : -α / 2 * wedgeExponent α < φ * wedgeExponent α :=
        mul_lt_mul_of_pos_right hφ_low hν_pos
      have heq : -α / 2 * wedgeExponent α = -Real.pi / 2 := by
        rw [wedgeExponent_def]
        have hα_ne : α ≠ 0 := ne_of_gt hα
        field_simp
      linarith
    · have hmul : φ * wedgeExponent α < α / 2 * wedgeExponent α :=
        mul_lt_mul_of_pos_right hφ_high hν_pos
      have heq : α / 2 * wedgeExponent α = Real.pi / 2 := by
        rw [wedgeExponent_def]
        have hα_ne : α ≠ 0 := ne_of_gt hα
        field_simp
      linarith
  have hcos_ne : Real.cos (wedgeExponent α * φ) ≠ 0 := ne_of_gt hcos_pos
  have hlim :
      Filter.Tendsto (fun ρ ↦ u ρ φ / ρ ^ wedgeExponent α) Filter.atTop
        (nhds (b_ν * Real.cos (wedgeExponent α * φ))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    rcases hfar ε hε with ⟨R, _, hR⟩
    refine ⟨R, fun ρ hρ ↦ ?_⟩
    rw [Real.dist_eq]
    exact hR ρ φ hρ (le_of_lt hφ_low) (le_of_lt hφ_high)
  have hdiv := hlim.div_const (Real.cos (wedgeExponent α * φ))
  rw [mul_div_cancel_right₀ _ hcos_ne] at hdiv
  refine hdiv.congr fun ρ ↦ ?_
  rw [div_div]

/-- The arbitrary-angle connection conjecture holds unconditionally for all integer-ratio
angles `α = π / n` (`n ≥ 1`, Eqs. (12)–(13) and (16)). -/
theorem arbitraryAngleConnectionConjecture_pi_div_nat {n : ℕ} (hn : 1 ≤ n) :
    arbitraryAngleConnectionConjecture (Real.pi / (n : ℝ)) := by
  refine ⟨exactInnerPoly n, exactInnerPoly_isInnerRobinSolution hn, fun ε hε ↦ ?_⟩
  have hn_ne : n ≠ 0 := by omega
  have hν : wedgeExponent (Real.pi / (n : ℝ)) = (n : ℝ) := wedgeExponent_pi_div_nat hn_ne
  have hgamma : 1 / Real.Gamma (1 + (n : ℝ)) = exactConnectionCoeff n := by
    rw [exactConnectionCoeff_def, add_comm, Real.Gamma_nat_eq_factorial n]
  rcases exactInnerPoly_uniform_farField hn ε hε with ⟨R, hR_pos, hR⟩
  refine ⟨R, hR_pos, fun ρ φ hρ _ _ ↦ ?_⟩
  rw [hν, hgamma, Real.rpow_natCast]
  exact hR ρ φ hρ

/-- Assuming the arbitrary-angle connection conjecture for `α > 0`, there exists a stationary
inner Robin solution `u` with uniform far-field connection coefficient `b_ν = 1 / Γ(1 + ν)`
whose matched spatial prefactor at the apex equals `B_α(0) = (2^(2 - ν) / π) * Γ(1 + ν / 2)`
with `ν = π / α`, and approaches `B_α(0)` as `r → 0⁺` along every ray `φ ∈ [-α / 2, α / 2]`
(Eqs. (16)–(17)). -/
theorem apexPrefactor_of_arbitraryAngleConnectionConjecture {α : ℝ} (hα : 0 < α)
    (hconj : arbitraryAngleConnectionConjecture α) :
    ∃ u : ℝ → ℝ → ℝ, IsInnerRobinSolution α u ∧
      (∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
        ∀ ρ φ : ℝ, R ≤ ρ → -α / 2 ≤ φ → φ ≤ α / 2 →
          |u ρ φ / ρ ^ wedgeExponent α -
            (1 / Real.Gamma (1 + wedgeExponent α)) * Real.cos (wedgeExponent α * φ)| < ε) ∧
      (∀ q : ℝ,
        matchedPrefactor α (1 / Real.Gamma (1 + wedgeExponent α)) u q 0 0 =
          ((2 : ℝ) ^ (2 - wedgeExponent α) / Real.pi) * Real.Gamma (1 + wedgeExponent α / 2)) ∧
      ∀ q φ : ℝ, 0 ≤ q → -α / 2 ≤ φ → φ ≤ α / 2 →
        Filter.Tendsto
          (fun r ↦ matchedPrefactor α (1 / Real.Gamma (1 + wedgeExponent α)) u q r φ)
          (nhdsWithin 0 (Set.Ici 0))
          (nhds (((2 : ℝ) ^ (2 - wedgeExponent α) / Real.pi) *
            Real.Gamma (1 + wedgeExponent α / 2))) := by
  rcases hconj with ⟨u, hu_sol, hfar⟩
  have hν_pos : 0 < wedgeExponent α := div_pos Real.pi_pos hα
  have hgamma_ne : Real.Gamma (1 + wedgeExponent α) ≠ 0 :=
    ne_of_gt (Real.Gamma_pos_of_pos (by linarith))
  have hC :
      absorbingAmplitude (wedgeExponent α) / (1 / Real.Gamma (1 + wedgeExponent α)) =
        ((2 : ℝ) ^ (2 - wedgeExponent α) / Real.pi) * Real.Gamma (1 + wedgeExponent α / 2) := by
    rw [absorbingAmplitude_def]
    field_simp
  refine ⟨u, hu_sol, hfar, fun q ↦ ?_, fun q φ hq hφ_low hφ_high ↦ ?_⟩
  · rw [matchedPrefactor_def, hC, mul_zero, hu_sol.2.2.2.2.2.2, mul_one]
  · let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | 0 ≤ p.1 ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2}
    have hmem0 : ((0 : ℝ), φ) ∈ S := ⟨le_rfl, hφ_low, hφ_high⟩
    have hg_cont : Continuous (fun r : ℝ ↦ (q * r, φ)) :=
      (continuous_const.mul continuous_id).prodMk continuous_const
    have hg_tendsto : Filter.Tendsto (fun r : ℝ ↦ (q * r, φ))
        (nhdsWithin 0 (Set.Ici 0)) (nhdsWithin (0, φ) S) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h0 := (hg_cont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ici (0 : ℝ)))
        simpa using h0
      · filter_upwards [self_mem_nhdsWithin] with r hr
        exact ⟨mul_nonneg hq hr, hφ_low, hφ_high⟩
    have hu_lim : Filter.Tendsto (fun r : ℝ ↦ u (q * r) φ)
        (nhdsWithin 0 (Set.Ici 0)) (nhds 1) := by
      have hcomp := (hu_sol.2.1 (0, φ) hmem0).tendsto.comp hg_tendsto
      rw [Function.uncurry_apply_pair, hu_sol.2.2.2.2.2.1 φ hφ_low hφ_high] at hcomp
      exact hcomp.congr fun _ ↦ rfl
    have hmul := hu_lim.const_mul
      (((2 : ℝ) ^ (2 - wedgeExponent α) / Real.pi) * Real.Gamma (1 + wedgeExponent α / 2))
    rw [mul_one] at hmul
    refine hmul.congr fun r ↦ ?_
    rw [matchedPrefactor_def, hC]

/-- Rescaled inner function `v_∞(ρ, φ) = u(ρ, φ) / b_ν` modeling the `R → ∞` limit of the
auxiliary truncated-sector solution `v_{ν, R}` in Section 2.5 (lines 419–421): it is `C²` on
`Ω_{α, R}`, continuous on the closed truncated sector, satisfies `Δ v_∞ = 0` and the
parameter-free Robin boundary conditions on every truncated sector `Ω_{α, R}`, recovers
`1 / v_∞(0, 0) = b_ν`, and satisfies uniform arc convergence `v_∞(R, φ) / R^ν → cos(ν φ)` on
`[-α / 2, α / 2]` as `R → ∞`. -/
theorem rescaledInner_truncatedSector_properties
    {α b_ν : ℝ} {u : ℝ → ℝ → ℝ} (hb : b_ν ≠ 0) (hu : IsInnerRobinSolution α u)
    (hfar : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 0 < R ∧
      ∀ ρ φ : ℝ, R ≤ ρ → -α / 2 ≤ φ → φ ≤ α / 2 →
        |u ρ φ / ρ ^ wedgeExponent α - b_ν * Real.cos (wedgeExponent α * φ)| < ε) :
    let v := fun ρ φ ↦ u ρ φ / b_ν
    (∀ R : ℝ, ContDiffOn ℝ 2 (Function.uncurry v)
        {p : ℝ × ℝ | InTruncatedSectorPolar α R p.1 p.2}) ∧
      (∀ R : ℝ, ContinuousOn (Function.uncurry v)
        {p : ℝ × ℝ | 0 ≤ p.1 ∧ p.1 ≤ R ∧ -α / 2 ≤ p.2 ∧ p.2 ≤ α / 2}) ∧
      (∀ R ρ φ : ℝ, InTruncatedSectorPolar α R ρ φ → polarLaplacian v ρ φ = 0) ∧
      (∀ R ρ : ℝ, 0 < ρ → ρ < R →
        DifferentiableAt ℝ (fun ψ ↦ v ρ ψ) (α / 2) ∧
          DifferentiableAt ℝ (fun ψ ↦ v ρ ψ) (-α / 2) ∧
          innerRobinUpper v α ρ = 0 ∧ innerRobinLower v α ρ = 0) ∧
      1 / v 0 0 = b_ν ∧
      ∀ ε : ℝ, 0 < ε → ∃ R₀ : ℝ, 0 < R₀ ∧
        ∀ R φ : ℝ, R₀ ≤ R → -α / 2 ≤ φ → φ ≤ α / 2 →
          |v R φ / R ^ wedgeExponent α - Real.cos (wedgeExponent α * φ)| < ε := by
  intro v
  have hunc : Function.uncurry v = fun p : ℝ × ℝ ↦ Function.uncurry u p / b_ν := by
    ext ⟨ρ, φ⟩
    rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R
    rw [hunc]
    exact (hu.1.div_const b_ν).mono fun p hp ↦ ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
  · intro R
    rw [hunc]
    exact (hu.2.1.div_const b_ν).mono fun p hp ↦ ⟨hp.1, hp.2.2.1, hp.2.2.2⟩
  · intro R ρ φ hmem
    have hin : InWedgePolar α ρ φ := ⟨hmem.1, hmem.2.2.1, hmem.2.2.2⟩
    have hlap := hu.2.2.1 ρ φ hin
    dsimp only [v]
    rw [polarLaplacian_def] at hlap ⊢
    have hr1 : (fun r ↦ deriv (fun s ↦ u s φ / b_ν) r) =
        fun r ↦ deriv (fun s ↦ u s φ) r / b_ν := by
      ext r
      exact deriv_div_const _
    rw [hr1, deriv_div_const, deriv_div_const]
    have ha1 : (fun ψ ↦ deriv (fun θ ↦ u ρ θ / b_ν) ψ) =
        fun ψ ↦ deriv (fun θ ↦ u ρ θ) ψ / b_ν := by
      ext ψ
      exact deriv_div_const _
    rw [ha1, deriv_div_const]
    calc
      deriv (fun r ↦ deriv (fun s ↦ u s φ) r) ρ / b_ν +
          1 / ρ * (deriv (fun r ↦ u r φ) ρ / b_ν) +
          1 / ρ ^ 2 * (deriv (fun ψ ↦ deriv (fun θ ↦ u ρ θ) ψ) φ / b_ν)
        = (deriv (fun r ↦ deriv (fun s ↦ u s φ) r) ρ +
            1 / ρ * deriv (fun r ↦ u r φ) ρ +
            1 / ρ ^ 2 * deriv (fun ψ ↦ deriv (fun θ ↦ u ρ θ) ψ) φ) / b_ν := by ring
      _ = 0 := by rw [hlap, zero_div]
  · intro R ρ hρ _
    rcases hu.2.2.2.1 ρ hρ with ⟨hdu, hdl, hup, hlow⟩
    dsimp only [v]
    refine ⟨hdu.div_const b_ν, hdl.div_const b_ν, ?_, ?_⟩
    · rw [innerRobinUpper_def] at hup ⊢
      rw [deriv_div_const]
      calc
        1 / ρ * (deriv (fun ψ ↦ u ρ ψ) (α / 2) / b_ν) + u ρ (α / 2) / b_ν
          = (1 / ρ * deriv (fun ψ ↦ u ρ ψ) (α / 2) + u ρ (α / 2)) / b_ν := by ring
        _ = 0 := by rw [hup, zero_div]
    · rw [innerRobinLower_def] at hlow ⊢
      rw [deriv_div_const]
      calc
        -(1 / ρ) * (deriv (fun ψ ↦ u ρ ψ) (-α / 2) / b_ν) + u ρ (-α / 2) / b_ν
          = (-(1 / ρ) * deriv (fun ψ ↦ u ρ ψ) (-α / 2) + u ρ (-α / 2)) / b_ν := by ring
        _ = 0 := by rw [hlow, zero_div]
  · dsimp only [v]
    rw [hu.2.2.2.2.2.2, one_div_one_div]
  · intro ε hε
    have hb_pos : 0 < |b_ν| := abs_pos.mpr hb
    rcases hfar (ε * |b_ν|) (mul_pos hε hb_pos) with ⟨R₀, hR₀_pos, hR₀⟩
    refine ⟨R₀, hR₀_pos, fun R φ hR hφ_low hφ_high ↦ ?_⟩
    dsimp only [v]
    have hsub :
        u R φ / b_ν / R ^ wedgeExponent α - Real.cos (wedgeExponent α * φ) =
          (u R φ / R ^ wedgeExponent α - b_ν * Real.cos (wedgeExponent α * φ)) / b_ν := by
      field_simp
    rw [hsub, abs_div, div_lt_iff₀ hb_pos]
    exact hR₀ R φ hR hφ_low hφ_high

private lemma gamma_one_half_eq_sqrt_pi : Real.Gamma (1 / 2 : ℝ) = Real.sqrt Real.pi := by
  have h := absorbingAmplitude_one
  rw [absorbingAmplitude_def] at h
  have h1 : (2 : ℝ) - 1 = 1 := by norm_num
  have h2 : (1 : ℝ) + 1 / 2 = 1 / 2 + 1 := by norm_num
  have h3 : (1 : ℝ) + 1 = ((1 : ℕ) : ℝ) + 1 := by norm_num
  rw [h1, h2, h3, Real.rpow_one, Real.Gamma_add_one (by norm_num),
    Real.Gamma_nat_eq_factorial 1] at h
  simp only [Nat.factorial_one, Nat.cast_one, mul_one] at h
  have hsq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi :=
    Real.mul_self_sqrt Real.pi_nonneg
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  have h' : Real.Gamma (1 / 2) / Real.pi = 1 / Real.sqrt Real.pi := by
    convert h using 1
    ring
  calc
    Real.Gamma (1 / 2) = Real.Gamma (1 / 2) / Real.pi * Real.pi := by field_simp
    _ = (1 / Real.sqrt Real.pi) * (Real.sqrt Real.pi * Real.sqrt Real.pi) := by rw [h', hsq]
    _ = Real.sqrt Real.pi := by field_simp

/-- Exact symbolic evaluation of the conjectured connection coefficient `b_{3/2} = 1 / Γ(5/2) =
4 / (3 √π)` corresponding to the `ν = 3 / 2` row of Table 1 (`wedge_v6.tex:437`). -/
theorem conjecturedConnection_three_halves :
    1 / Real.Gamma (1 + 3 / 2) = 4 / (3 * Real.sqrt Real.pi) := by
  have h1 : (1 : ℝ) + 3 / 2 = (3 / 2 : ℝ) + 1 := by norm_num
  have h2 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num),
    gamma_one_half_eq_sqrt_pi]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp
  ring

/-- Exact symbolic evaluation of the conjectured connection coefficient `b_{5/2} = 1 / Γ(7/2) =
8 / (15 √π)` corresponding to the `ν = 5 / 2` row of Table 1 (`wedge_v6.tex:438`). -/
theorem conjecturedConnection_five_halves :
    1 / Real.Gamma (1 + 5 / 2) = 8 / (15 * Real.sqrt Real.pi) := by
  have h1 : (1 : ℝ) + 5 / 2 = (5 / 2 : ℝ) + 1 := by norm_num
  have h2 : (5 / 2 : ℝ) = (3 / 2 : ℝ) + 1 := by norm_num
  have h3 : (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 := by norm_num
  rw [h1, Real.Gamma_add_one (by norm_num), h2, Real.Gamma_add_one (by norm_num), h3,
    Real.Gamma_add_one (by norm_num), gamma_one_half_eq_sqrt_pi]
  have hsqrt_ne : Real.sqrt Real.pi ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr Real.pi_pos)
  field_simp
  ring

end Papers.arxiv_2609_02665
