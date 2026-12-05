module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maha Daoud, Hichem Hajaiej, "Lower and
   Upper Bounds for Sums of Eigenvalues of the Fractional-Logarithmic Laplacian",
   arXiv:2603.14250, https://arxiv.org/abs/2603.14250v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Asymptotics.KaramataPowerSeries
public import PaperLib.Analysis.FractionalSobolev.FractionalLogLaplacian

/-!
# Weyl Constants and Tauberian Eigenvalue Sum Asymptotics for $(-\Delta)^{s+\ln}$

This module defines the geometric and Weyl spectral constants appearing in Sections 1–2 of
`arXiv:2603.14250`, establishes their factorization identities and positivity properties, and
formalizes Definition 2.1, Proposition 2.2 (Karamata's Tauberian theorem for power-series partial
sums), and Proposition 2.3 (the Weyl partial-sum asymptotic for Dirichlet eigenvalues of the
fractional-logarithmic Laplacian $(-\Delta)^{s+\ln}$).

## Main declarations

- `Papers.arxiv_2603_14250.unitBallVolume`, `Papers.arxiv_2603_14250.weylConstant`,
  `Papers.arxiv_2603_14250.fracWeylConstant`, `Papers.arxiv_2603_14250.weylAsymptoticCoeff`,
  `Papers.arxiv_2603_14250.weylSumLeadingCoeff`,
  `Papers.arxiv_2603_14250.volume_real_domain_pos`: unit-ball volume $\omega_n$, domain volume
  positivity, and Weyl spectral constants $C_n$, $C_{n,s}$, $A$, and
  $\frac{2}{n+2s}(2\pi)^{2s}(\omega_n|\Omega|)^{-2s/n}$.
- `Papers.arxiv_2603_14250.weylSumLeadingCoeff_eq_factorized`: multiplicative factorization
  $\frac{2}{n+2s}(2\pi)^{2s}(\omega_n|\Omega|)^{-2s/n} =
  \frac{n}{n+2s}(2\pi)^{2s}(\omega_n|\Omega|)^{-2s/n} \cdot \frac{2}{n}$.
- `Papers.arxiv_2603_14250.IsSlowlyVaryingAtInf`,
  `Papers.arxiv_2603_14250.isSlowlyVaryingAtInf_iff`: Karamata slow variation at $+\infty$
  (Definition 2.1).
- `Papers.arxiv_2603_14250.proposition_2_2`: Karamata partial-sum asymptotic equivalence
  $\sum_{j=0}^k a_j \sim \frac{c}{\Gamma(1+\rho)} k^\rho L(k)$ (Proposition 2.2).
- `Papers.arxiv_2603_14250.proposition_2_3`: Weyl eigenvalue sum asymptotic
  $\sum_{j=0}^{k-1} \lambda_j \sim \frac{2}{n+2s}(2\pi)^{2s}(\omega_n|\Omega|)^{-2s/n}
  k^{1+2s/n}\ln k$ (Proposition 2.3).

## Source correspondence

Corresponds to `arXiv:2603.14250v2` (`..._With_Numerical_Part_V2-26aout2026.tex`):
- Section 1 (`lines 84–240`): `unitBallVolume`, `weylConstant`, `fracWeylConstant`,
  `weylAsymptoticCoeff`, `weylSumLeadingCoeff`, `weylSumLeadingCoeff_eq_factorized`.
- `\label{Definition 2.1}` (`lines 246–252`): `IsSlowlyVaryingAtInf`, `isSlowlyVaryingAtInf_iff`.
- `\label{Proposition 2.2}` (`lines 263–275`): `proposition_2_2`.
- `\label{Proposition 2.3}` (`lines 277–365`): `proposition_2_3`.
-/

public section
noncomputable section

open Asymptotics Filter MeasureTheory Metric Set
open scoped Asymptotics ENNReal Real Topology

namespace Papers.arxiv_2603_14250

section GeometricAndWeylConstants

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Volume `ω_n = |B_1(0)|` of the unit ball in a finite-dimensional real inner product space
`E`. -/
@[expose]
def unitBallVolume : ℝ :=
  volume.real (ball (0 : E) 1)

/-- Definitional unfolding of `unitBallVolume`. -/
theorem unitBallVolume_def : unitBallVolume E = volume.real (ball (0 : E) 1) := rfl

/-- Classical Weyl constant `C_n = 4 π^2 ω_n^{-2/n}` for the Dirichlet Laplacian. -/
def weylConstant : ℝ :=
  4 * Real.pi ^ 2 * (unitBallVolume E) ^ (-(2 : ℝ) / (Module.finrank ℝ E : ℝ))

/-- Fractional Weyl constant `C_{n,s} = (2π)^{2s} ω_n^{-2s/n}` for `(-Δ)^s`. -/
def fracWeylConstant (s : ℝ) : ℝ :=
  (2 * Real.pi) ^ (2 * s) * (unitBallVolume E) ^ (-2 * s / (Module.finrank ℝ E : ℝ))

/-- Leading Weyl eigenvalue coefficient
`A = (2 / n) (2π)^{2s} (ω_n |Ω|)^{-2s/n}` for `(-Δ)^{s+ln}` on `Ω`. -/
def weylAsymptoticCoeff (Ω : Set E) (s : ℝ) : ℝ :=
  (2 / (Module.finrank ℝ E : ℝ)) * (2 * Real.pi) ^ (2 * s) *
    (unitBallVolume E * volume.real Ω) ^ (-2 * s / (Module.finrank ℝ E : ℝ))

/-- Leading Weyl eigenvalue-sum coefficient
`(2 / (n + 2s)) (2π)^{2s} (ω_n |Ω|)^{-2s/n}` for `(-Δ)^{s+ln}` on `Ω`. -/
def weylSumLeadingCoeff (Ω : Set E) (s : ℝ) : ℝ :=
  (2 / ((Module.finrank ℝ E : ℝ) + 2 * s)) * (2 * Real.pi) ^ (2 * s) *
    (unitBallVolume E * volume.real Ω) ^ (-2 * s / (Module.finrank ℝ E : ℝ))

/-- Definitional unfolding of `weylSumLeadingCoeff`. -/
theorem weylSumLeadingCoeff_def (Ω : Set E) (s : ℝ) :
    weylSumLeadingCoeff E Ω s =
      (2 / ((Module.finrank ℝ E : ℝ) + 2 * s)) * (2 * Real.pi) ^ (2 * s) *
        (unitBallVolume E * volume.real Ω) ^ (-2 * s / (Module.finrank ℝ E : ℝ)) := by
  unfold weylSumLeadingCoeff; rfl

variable {E}

/-- Positivity of `unitBallVolume E` when `1 ≤ Module.finrank ℝ E`. -/
theorem unitBallVolume_pos (hd : 1 ≤ Module.finrank ℝ E) : 0 < unitBallVolume E := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (M := E) hd
  exact ENNReal.toReal_pos (measure_ball_pos volume (0 : E) zero_lt_one).ne' measure_ball_lt_top.ne

/-- Positivity of `volume.real Ω` for a nonempty open bounded set `Ω`. -/
theorem volume_real_domain_pos {Ω : Set E} (hΩ_open : IsOpen Ω) (hΩ_ne : Ω.Nonempty)
    (hΩ_bdd : Bornology.IsBounded Ω) : 0 < volume.real Ω :=
  ENNReal.toReal_pos (hΩ_open.measure_pos volume hΩ_ne).ne' hΩ_bdd.measure_lt_top.ne

/-- Positivity of `weylAsymptoticCoeff E Ω s` for `1 ≤ finrank ℝ E` and `0 < |Ω|`. -/
theorem weylAsymptoticCoeff_pos (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_pos : 0 < volume.real Ω) (s : ℝ) :
    0 < weylAsymptoticCoeff E Ω s := by
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  unfold weylAsymptoticCoeff
  positivity

/-- Positivity of `weylSumLeadingCoeff E Ω s` for `1 ≤ finrank ℝ E`, `s > 0`, and `0 < |Ω|`. -/
theorem weylSumLeadingCoeff_pos (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E}
    (hΩ_pos : 0 < volume.real Ω) {s : ℝ} (hs : 0 < s) :
    0 < weylSumLeadingCoeff E Ω s := by
  have hd_pos : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr (by omega)
  have hω_pos : 0 < unitBallVolume E := unitBallVolume_pos hd
  unfold weylSumLeadingCoeff
  positivity

/-- Multiplicative factorization of the leading eigenvalue-sum constant into the fractional
and logarithmic contributions:
`(2 / (n + 2s)) (2π)^{2s} (ω_n |Ω|)^{-2s/n} =
  (n / (n + 2s)) (2π)^{2s} (ω_n |Ω|)^{-2s/n} * (2 / n)`. -/
theorem weylSumLeadingCoeff_eq_factorized (hd : 1 ≤ Module.finrank ℝ E) (Ω : Set E) (s : ℝ) :
    weylSumLeadingCoeff E Ω s =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) *
        (2 * Real.pi) ^ (2 * s) *
        (unitBallVolume E * volume.real Ω) ^ (-2 * s / (Module.finrank ℝ E : ℝ)) *
        (2 / (Module.finrank ℝ E : ℝ)) := by
  have hd_ne : (Module.finrank ℝ E : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (by omega)
  unfold weylSumLeadingCoeff
  field_simp [hd_ne]

/-- Relation between `weylSumLeadingCoeff` and `weylAsymptoticCoeff`:
`weylSumLeadingCoeff E Ω s = (n / (n + 2s)) * weylAsymptoticCoeff E Ω s`. -/
theorem weylSumLeadingCoeff_eq_mul_weylAsymptoticCoeff (hd : 1 ≤ Module.finrank ℝ E)
    (Ω : Set E) (s : ℝ) :
    weylSumLeadingCoeff E Ω s =
      ((Module.finrank ℝ E : ℝ) / ((Module.finrank ℝ E : ℝ) + 2 * s)) *
        weylAsymptoticCoeff E Ω s := by
  rw [weylSumLeadingCoeff_eq_factorized hd Ω s, weylAsymptoticCoeff]
  ring

end GeometricAndWeylConstants

section TauberianAsymptotics

/-- Definition 2.1: Karamata slow variation at `+∞`, aliased to `Asymptotics.IsSlowlyVarying`. -/
def IsSlowlyVaryingAtInf (L : ℝ → ℝ) : Prop :=
  IsSlowlyVarying L

/-- Characterization of `IsSlowlyVaryingAtInf` via eventual positivity and `L(t x) / L(x) → 1`. -/
@[simp]
theorem isSlowlyVaryingAtInf_iff (L : ℝ → ℝ) :
    IsSlowlyVaryingAtInf L ↔
      (∀ᶠ x in atTop, 0 < L x) ∧ ∀ t > 0, Tendsto (fun x ↦ L (t * x) / L x) atTop (𝓝 1) := by
  rw [IsSlowlyVaryingAtInf, isSlowlyVarying_def]

/-- Proposition 2.2 (Karamata's Tauberian theorem for power-series partial sums): if `ρ > 0`,
`c > 0`, `L` is Borel measurable and slowly varying at `+∞`, and
`a k ~ (c / Γ(ρ)) k^(ρ - 1) L(k)` as `k → ∞`, then
`∑ j ∈ Finset.range (k + 1), a j ~ (c / Γ(1 + ρ)) k^ρ L(k)` as `k → ∞`. -/
theorem proposition_2_2 {L : ℝ → ℝ} (hL : IsSlowlyVaryingAtInf L) (hmeas : Measurable L)
    {ρ c : ℝ} (hρ : 0 < ρ) (hc : 0 < c) {a : ℕ → ℝ}
    (ha : a ~[atTop] fun k : ℕ ↦ c / Real.Gamma ρ * ((k : ℝ) ^ (ρ - 1) * L k)) :
    (fun k : ℕ ↦ ∑ j ∈ Finset.range (k + 1), a j) ~[atTop]
      (fun k : ℕ ↦ c / Real.Gamma (1 + ρ) * ((k : ℝ) ^ ρ * L k)) :=
  isEquivalent_sum_range_of_isEquivalent_rpow_mul_slowlyVarying hL hmeas hρ hc ha

/-- Proposition 2.3: if `1 ≤ n = finrank ℝ E`, `s > 0`, `0 < |Ω|`, and the 0-indexed Dirichlet
eigenvalues satisfy `lam (k - 1) ~ A k^(2s/n) ln k` as `k → ∞` with `A = weylAsymptoticCoeff E Ω s`,
then the partial sums satisfy
`∑ j ∈ Finset.range k, lam j ~ weylSumLeadingCoeff E Ω s * k^(1 + 2s/n) ln k` as `k → ∞`. -/
theorem proposition_2_3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (hd : 1 ≤ Module.finrank ℝ E) {Ω : Set E} (hΩ_pos : 0 < volume.real Ω)
    {s : ℝ} (hs : 0 < s) {lam : ℕ → ℝ}
    (hlam : (fun k : ℕ ↦ lam (k - 1)) ~[atTop]
      fun k : ℕ ↦ weylAsymptoticCoeff E Ω s * ((k : ℝ) ^ (2 * s / (Module.finrank ℝ E : ℝ)) *
        Real.log k)) :
    (fun k : ℕ ↦ ∑ j ∈ Finset.range k, lam j) ~[atTop]
      fun k : ℕ ↦ weylSumLeadingCoeff E Ω s *
        ((k : ℝ) ^ (1 + 2 * s / (Module.finrank ℝ E : ℝ)) * Real.log k) := by
  let d : ℝ := (Module.finrank ℝ E : ℝ)
  have hd_pos : 0 < d := Nat.cast_pos.mpr (by omega)
  let ρ : ℝ := 1 + 2 * s / d
  have hρ_pos : 0 < ρ := by positivity
  let A : ℝ := weylAsymptoticCoeff E Ω s
  have hA_pos : 0 < A := weylAsymptoticCoeff_pos hd hΩ_pos s
  let c : ℝ := A * Real.Gamma ρ
  have hc_pos : 0 < c := mul_pos hA_pos (Real.Gamma_pos_of_pos hρ_pos)
  have ha : (fun k : ℕ ↦ lam (k - 1)) ~[atTop]
      fun k : ℕ ↦ c / Real.Gamma ρ * ((k : ℝ) ^ (ρ - 1) * Real.log k) := by
    refine hlam.congr_right (Filter.Eventually.of_forall fun k ↦ ?_)
    have hρ1 : ρ - 1 = 2 * s / d := by dsimp [ρ]; ring
    have hc_div : c / Real.Gamma ρ = A := by
      dsimp [c]
      field_simp [(Real.Gamma_pos_of_pos hρ_pos).ne']
    rw [hρ1, hc_div]
  have hsum := isEquivalent_sum_Icc_of_isEquivalent_rpow_mul_slowlyVarying
    isSlowlyVarying_log Real.measurable_log hρ_pos hc_pos ha
  have hsum_eq : ∀ k : ℕ, ∑ j ∈ Finset.Icc 1 k, lam (j - 1) = ∑ j ∈ Finset.range k, lam j := by
    intro k
    rw [show Finset.Icc 1 k = Finset.Ico 1 (k + 1) by ext; simp, Finset.sum_Ico_eq_sum_range]
    have hcard : k + 1 - 1 = k := by omega
    rw [hcard]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp
  have hrhs_eq : ∀ k : ℕ, c / Real.Gamma (1 + ρ) * ((k : ℝ) ^ ρ * Real.log k) =
      weylSumLeadingCoeff E Ω s * ((k : ℝ) ^ (1 + 2 * s / d) * Real.log k) := by
    intro k
    have hc_div : c / Real.Gamma (1 + ρ) = weylSumLeadingCoeff E Ω s := by
      rw [add_comm 1 ρ, Real.Gamma_add_one hρ_pos.ne',
        weylSumLeadingCoeff_eq_mul_weylAsymptoticCoeff hd Ω s]
      dsimp [c, ρ, A, d]
      have hdp : 0 < (Module.finrank ℝ E : ℝ) + 2 * s := by positivity
      field_simp [hd_pos.ne', hdp.ne', (Real.Gamma_pos_of_pos hρ_pos).ne']
    rw [hc_div]
  exact (hsum.congr_left (Filter.Eventually.of_forall hsum_eq)).congr_right
    (Filter.Eventually.of_forall hrhs_eq)

end TauberianAsymptotics

end Papers.arxiv_2603_14250
