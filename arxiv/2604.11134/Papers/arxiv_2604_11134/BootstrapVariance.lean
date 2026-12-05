module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, Loucas
   Pillaud-Vivien, "Oscillating solutions to the mean-field Langevin descent-ascent flow",
   arXiv:2604.11134, https://arxiv.org/abs/2604.11134. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_11134.LimitCycle
public import Papers.arxiv_2604_11134.MomentBounds

import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Centered Variance Barrier and Interpolation Helpers (Theorem 3.3, Step 1)

Initial moment bounds, Hölder/AM-GM interpolation from even moments, simplified centered
second/third moment derivative identities, and Step 1 of Theorem 3.3 (`\label{t.bootstrap}`) in
Section 3 of Jean-Christophe Mourrat and Loucas Pillaud-Vivien, *Oscillating solutions to the
mean-field Langevin descent-ascent flow* (`arXiv:2604.11134`,
`wasserstein_gda.tex`).

## Main declarations

- `ae_init_sq_sum_le_eight`, `ae_init_even_moment_bound`: $L^2$ and $L^{2m}$ initial bounds from
  the a.s. initial condition $X_0^2 + Y_0^2 \le 8$.
- `integral_abs_pow_le_rpow_of_even`: Hölder/AM-GM interpolation for $\mathbb{E}[|U|^r]$
  ($3 \le r \le 5$) from $\mathbb{E}[U^2] \le 2\alpha^{-k}$ and $\mathbb{E}[U^{2m}] \le C_m$.
- `centered_sq_deriv_eq`, `centered_cube_deriv_eq`, `mean_cube_decomp_div_three`: expanded moment
  derivative identities and centered third-moment decomposition.
- `centered_process_integrable_up_to_six`, `centered_moment_continuity`,
  `mean_abs_le_three_of_init`: integrability up to order $6$, moment continuity, and
  $|m_t|, |n_t| \le 3$ bounds.
- `bootstrap_step1_variance`: centered variance barrier $\mathbb{E}[\tilde X_t^2],
  \mathbb{E}[\tilde Y_t^2] \le 2\alpha^{-k}$ over $[t_0, t_0 + T_\alpha]$ (Step 1 of
  `\label{t.bootstrap}`).

## Source correspondence

- Proof of Theorem 3.3 (`\label{t.bootstrap}`, Step 1 and `\label{e.drX2.crude.bound}`) in
  Section 3 of `wasserstein_gda.tex`.

-/

open MeasureTheory ProbabilityTheory Filter Set TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2604_11134

public section

/-! ### Initial moment bounds and Hölder interpolation -/

/-- Almost-sure `X 0 ^ 2 + Y 0 ^ 2 ≤ 8` implies integrability and integral bound `≤ 8`. -/
lemma ae_init_sq_sum_le_eight {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hinit : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) :
    Integrable (fun ω ↦ X 0 ω ^ 2 + Y 0 ω ^ 2) P ∧
      ∫ ω, (X 0 ω ^ 2 + Y 0 ω ^ 2) ∂P ≤ 8 := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint : Integrable (fun ω ↦ X 0 ω ^ 2 + Y 0 ω ^ 2) P := by
    refine (integrable_const (8 : ℝ)).mono' ((hX0.pow 2).add (hY0.pow 2)) ?_
    filter_upwards [hinit] with ω hω
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _))]
    exact hω
  have hle : ∫ ω, (X 0 ω ^ 2 + Y 0 ω ^ 2) ∂P ≤ ∫ _ : Ω, (8 : ℝ) ∂P :=
    integral_mono_ae hint (integrable_const _) hinit
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact ⟨hint, hle⟩

/-- Almost-sure `X 0 ^ 2 + Y 0 ^ 2 ≤ 8` implies `L^(2m)` integrability and bound `2 * 8 ^ m`. -/
lemma ae_init_even_moment_bound {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} {X Y : ℝ≥0 → Ω → ℝ} (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hinit : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) (m : ℕ) :
    Integrable (fun ω ↦ X 0 ω ^ (2 * m) + Y 0 ω ^ (2 * m)) P ∧
      ∫ ω, (X 0 ω ^ (2 * m) + Y 0 ω ^ (2 * m)) ∂P ≤ 2 * (8 : ℝ) ^ m := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint : Integrable (fun ω ↦ X 0 ω ^ (2 * m) + Y 0 ω ^ (2 * m)) P := by
    refine (integrable_const (2 * (8 : ℝ) ^ m)).mono' ((hX0.pow (2 * m)).add (hY0.pow (2 * m))) ?_
    filter_upwards [hinit] with ω hω
    have hx2 : X 0 ω ^ 2 ≤ 8 := by nlinarith [sq_nonneg (Y 0 ω)]
    have hy2 : Y 0 ω ^ 2 ≤ 8 := by nlinarith [sq_nonneg (X 0 ω)]
    have hx2m : X 0 ω ^ (2 * m) ≤ (8 : ℝ) ^ m := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hx2 m
    have hy2m : Y 0 ω ^ (2 * m) ≤ (8 : ℝ) ^ m := by
      rw [pow_mul]; exact pow_le_pow_left₀ (sq_nonneg _) hy2 m
    rw [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (even_pow_nonneg m _) (even_pow_nonneg m _))]
    linarith
  have hle : ∫ ω, (X 0 ω ^ (2 * m) + Y 0 ω ^ (2 * m)) ∂P ≤ ∫ _ : Ω, (2 * (8 : ℝ) ^ m) ∂P := by
    refine integral_mono_ae hint (integrable_const _) ?_
    filter_upwards [hinit] with ω hω
    have hx2 : X 0 ω ^ 2 ≤ 8 := by nlinarith [sq_nonneg (Y 0 ω)]
    have hy2 : Y 0 ω ^ 2 ≤ 8 := by nlinarith [sq_nonneg (X 0 ω)]
    rw [pow_mul, pow_mul]
    linarith [pow_le_pow_left₀ (sq_nonneg (X 0 ω)) hx2 m,
      pow_le_pow_left₀ (sq_nonneg (Y 0 ω)) hy2 m]
  rw [integral_const, probReal_univ, smul_eq_mul, one_mul] at hle
  exact ⟨hint, hle⟩

/-- Weighted AM-GM / Hölder interpolation bounding $\mathbb{E}[|U|^r]$ ($3 \le r \le 5$)
by $2 (\max C_m 0 + 1) \alpha^{1/2 - k}$ from $\mathbb{E}[U^2] \le 2\alpha^{-k}$ and
$\mathbb{E}[U^{2m}] \le C_m$ whenever $3 k \le m - 1$. -/
lemma integral_abs_pow_le_rpow_of_even {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {U : Ω → ℝ} {m r : ℕ}
    (hm : 3 ≤ m) (hr3 : 3 ≤ r) (hr5 : r ≤ 5)
    (hU_meas : AEStronglyMeasurable U P)
    (hU2m : Integrable (fun ω ↦ U ω ^ (2 * m)) P)
    {C_m α k : ℝ} (hCm_le : ∫ ω, U ω ^ (2 * m) ∂P ≤ C_m)
    (hα : 1 ≤ α) (hk : 0 < k) (hmk : 3 * k ≤ ((m : ℝ) - 1))
    (hU2_le : ∫ ω, U ω ^ 2 ∂P ≤ 2 * α ^ (-k)) :
    Integrable (fun ω ↦ |U ω| ^ r) P ∧
      ∫ ω, |U ω| ^ r ∂P ≤ 2 * (max C_m 0 + 1) * α ^ (1 / 2 - k) := by
  have hr_lt : r ≤ 2 * m := by omega
  have hU2 : Integrable (fun ω ↦ U ω ^ 2) P :=
    integrable_pow_of_even_bound (by omega) hU_meas hU2m
  have hUr_meas : AEStronglyMeasurable (fun ω ↦ |U ω| ^ r) P :=
    (hU_meas.norm.congr (.of_forall fun ω ↦ Real.norm_eq_abs (U ω))).pow r
  have hUr : Integrable (fun ω ↦ |U ω| ^ r) P := by
    refine ((integrable_const (1 : ℝ)).add hU2m).mono' hUr_meas ?_
    filter_upwards with ω
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg _) r)]
    exact abs_pow_le_one_add_even_pow hr_lt (U ω)
  refine ⟨hUr, ?_⟩
  let A : ℝ := ∫ ω, U ω ^ 2 ∂P
  let B : ℝ := max C_m 0 + 1
  have hA_nn : 0 ≤ A := integral_nonneg fun _ ↦ sq_nonneg _
  have hB_ge1 : 1 ≤ B := by dsimp [B]; linarith [le_max_right C_m 0]
  have hB_pos : 0 < B := by linarith
  rcases hA_nn.eq_or_lt with hA0 | hA_pos
  · have hae0 : (fun ω ↦ U ω ^ 2) =ᵐ[P] 0 :=
      (integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ ↦ sq_nonneg _) hU2).mp hA0.symm
    have hae_r0 : (fun ω ↦ |U ω| ^ r) =ᵐ[P] 0 := by
      filter_upwards [hae0] with ω hω
      have hU0 : U ω = 0 := sq_eq_zero_iff.mp hω
      simp [hU0, show r ≠ 0 by omega]
    rw [integral_congr_ae hae_r0]
    simp only [Pi.zero_apply, integral_zero]
    have hα_pos : 0 < α := by linarith
    positivity
  · let den : ℝ := ((2 * m - 2 : ℕ) : ℝ)
    let θ : ℝ := ((2 * m - r : ℕ) : ℝ) / den
    let η : ℝ := ((r - 2 : ℕ) : ℝ) / den
    have hden_pos : 0 < den := by
      dsimp [den]
      exact_mod_cast show 0 < 2 * m - 2 by omega
    have hθ_pos : 0 < θ := by
      dsimp [θ]
      refine div_pos ?_ hden_pos
      exact_mod_cast show 0 < 2 * m - r by omega
    have hη_pos : 0 < η := by
      dsimp [η]
      refine div_pos ?_ hden_pos
      exact_mod_cast show 0 < r - 2 by omega
    have hθη : θ + η = 1 := by
      dsimp [θ, η, den]
      have h1 : ((2 * m - r : ℕ) : ℝ) + ((r - 2 : ℕ) : ℝ) = ((2 * m - 2 : ℕ) : ℝ) := by
        exact_mod_cast show (2 * m - r) + (r - 2) = 2 * m - 2 by omega
      rw [← add_div, h1, div_self hden_pos.ne']
    have hθ_le1 : θ ≤ 1 := by linarith
    have hη_le1 : η ≤ 1 := by linarith
    have hcomb_exp : 2 * θ + ((2 * m : ℕ) : ℝ) * η = (r : ℝ) := by
      have hsub1 : ((2 * m - r : ℕ) : ℝ) = 2 * (m : ℝ) - (r : ℝ) := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hsub2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hden_eq : den = 2 * (m : ℝ) - 2 := by
        dsimp [den]; rw [Nat.cast_sub (by omega)]; push_cast; ring
      have hnum : 2 * ((2 * m - r : ℕ) : ℝ) + ((2 * m : ℕ) : ℝ) * ((r - 2 : ℕ) : ℝ) =
          (r : ℝ) * den := by
        rw [hsub1, hsub2, hden_eq]; push_cast; ring
      dsimp [θ, η]
      calc 2 * (((2 * m - r : ℕ) : ℝ) / den) + ((2 * m : ℕ) : ℝ) * (((r - 2 : ℕ) : ℝ) / den)
        _ = (2 * ((2 * m - r : ℕ) : ℝ) + ((2 * m : ℕ) : ℝ) * ((r - 2 : ℕ) : ℝ)) / den := by ring
        _ = ((r : ℝ) * den) / den := by rw [hnum]
        _ = (r : ℝ) := mul_div_cancel_right₀ _ hden_pos.ne'
    let D : ℝ := A ^ θ * B ^ η
    have hD_pos : 0 < D := mul_pos (Real.rpow_pos_of_pos hA_pos _) (Real.rpow_pos_of_pos hB_pos _)
    have hpt (ω : Ω) : |U ω| ^ r / D ≤ θ * (U ω ^ 2 / A) + η * (U ω ^ (2 * m) / B) := by
      have hgm := Real.geom_mean_le_arith_mean2_weighted hθ_pos.le hη_pos.le
        (div_nonneg (sq_nonneg (U ω)) hA_pos.le)
        (div_nonneg (even_pow_nonneg m (U ω)) hB_pos.le) hθη
      refine le_trans ?_ hgm
      by_cases hU0 : U ω = 0
      · simp [hU0, show r ≠ 0 by omega, zero_pow (show 2 * m ≠ 0 by omega),
          Real.zero_rpow hθ_pos.ne']
      · have habs_pos : 0 < |U ω| := abs_pos.mpr hU0
        have h1 : (U ω ^ 2 / A) ^ θ = |U ω| ^ (2 * θ) / A ^ θ := by
          rw [← sq_abs (U ω), Real.div_rpow (sq_nonneg _) hA_pos.le,
            ← Real.rpow_natCast |U ω| 2, ← Real.rpow_mul habs_pos.le]
          norm_num
        have h2 : (U ω ^ (2 * m) / B) ^ η = |U ω| ^ (((2 * m : ℕ) : ℝ) * η) / B ^ η := by
          have heq : U ω ^ (2 * m) = |U ω| ^ (2 * m) := by
            rw [pow_mul, ← sq_abs, ← pow_mul]
          rw [heq, Real.div_rpow (pow_nonneg (abs_nonneg _) _) hB_pos.le,
            ← Real.rpow_natCast |U ω| (2 * m), ← Real.rpow_mul habs_pos.le]
        rw [h1, h2, div_mul_div_comm, ← Real.rpow_add habs_pos, hcomb_exp,
          Real.rpow_natCast |U ω| r]
    have hint_sum : Integrable (fun ω ↦ θ * (U ω ^ 2 / A) + η * (U ω ^ (2 * m) / B)) P :=
      ((hU2.div_const A).const_mul θ).add ((hU2m.div_const B).const_mul η)
    have hmono := integral_mono (hUr.div_const D) hint_sum hpt
    rw [integral_div,
      integral_add (f := fun ω ↦ θ * (U ω ^ 2 / A)) (g := fun ω ↦ η * (U ω ^ (2 * m) / B))
        ((hU2.div_const A).const_mul θ) ((hU2m.div_const B).const_mul η),
      integral_const_mul, integral_const_mul, integral_div, integral_div,
      div_self hA_pos.ne', mul_one] at hmono
    have hCm_div : (∫ ω, U ω ^ (2 * m) ∂P) / B ≤ 1 := by
      rw [div_le_one hB_pos]
      exact hCm_le.trans (by dsimp [B]; linarith [le_max_left C_m 0])
    have hdiv_le1 : (∫ ω, |U ω| ^ r ∂P) / D ≤ 1 := by nlinarith
    have hint_le_D : ∫ ω, |U ω| ^ r ∂P ≤ D := (div_le_one hD_pos).mp hdiv_le1
    have hα_nn : 0 ≤ α := by linarith
    have hA_pow : A ^ θ ≤ (2 * α ^ (-k)) ^ θ := Real.rpow_le_rpow hA_nn hU2_le hθ_pos.le
    have h2_pow : (2 : ℝ) ^ θ ≤ 2 := by
      calc (2 : ℝ) ^ θ ≤ (2 : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hθ_le1
        _ = 2 := Real.rpow_one 2
    have hB_pow : B ^ η ≤ B := by
      calc B ^ η ≤ B ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hB_ge1 hη_le1
        _ = B := Real.rpow_one B
    have hkη_le : k * η ≤ 1 / 2 := by
      have hr2_le3 : ((r - 2 : ℕ) : ℝ) ≤ 3 := by exact_mod_cast show r - 2 ≤ 3 by omega
      have hden_ge : 6 * k ≤ den := by
        dsimp [den]
        have hcast : ((2 * m - 2 : ℕ) : ℝ) = 2 * ((m : ℝ) - 1) := by
          rw [Nat.cast_sub (by omega)]; push_cast; ring
        linarith
      have hη_le : η ≤ 3 / (6 * k) := by
        dsimp [η]
        exact (div_le_div_of_nonneg_right hr2_le3 hden_pos.le).trans
          (div_le_div_of_nonneg_left (by norm_num) (by positivity) hden_ge)
      have hmul := mul_le_mul_of_nonneg_left hη_le hk.le
      calc k * η ≤ k * (3 / (6 * k)) := hmul
        _ = 1 / 2 := by field_simp [hk.ne']; norm_num
    have hα_exp : -k * θ ≤ 1 / 2 - k := by
      have hθ_eq : θ = 1 - η := by linarith
      rw [hθ_eq]; linarith
    have hα_pow : (α ^ (-k)) ^ θ ≤ α ^ (1 / 2 - k) := by
      rw [← Real.rpow_mul hα_nn]
      exact Real.rpow_le_rpow_of_exponent_le hα hα_exp
    have hA_fin : A ^ θ ≤ 2 * α ^ (1 / 2 - k) := by
      calc A ^ θ ≤ (2 * α ^ (-k)) ^ θ := hA_pow
        _ = (2 : ℝ) ^ θ * (α ^ (-k)) ^ θ :=
            Real.mul_rpow (by norm_num) (Real.rpow_nonneg hα_nn _)
        _ ≤ 2 * α ^ (1 / 2 - k) :=
            mul_le_mul h2_pow hα_pow (Real.rpow_nonneg (Real.rpow_nonneg hα_nn _) _) (by norm_num)
    calc ∫ ω, |U ω| ^ r ∂P ≤ A ^ θ * B ^ η := hint_le_D
      _ ≤ (2 * α ^ (1 / 2 - k)) * B :=
          mul_le_mul hA_fin hB_pow (Real.rpow_nonneg hB_pos.le _) (by positivity)
      _ = 2 * (max C_m 0 + 1) * α ^ (1 / 2 - k) := by ring

/-! ### Moment-derivative identities, integrability, continuity, and mean bounds -/

/-- Simplified expansion of the second centered moment Itô derivative when $\mathbb{E}[U] = 0$. -/
lemma centered_sq_deriv_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {U : Ω → ℝ} {m ε : ℝ}
    (hmean : ∫ ω, U ω ∂P = 0)
    (hint1 : Integrable U P) (hint2 : Integrable (fun ω ↦ U ω ^ 2) P)
    (hint3 : Integrable (fun ω ↦ U ω ^ 3) P) (hint4 : Integrable (fun ω ↦ U ω ^ 4) P) :
    2 * ∫ ω, U ω * ((1 - m ^ 2) * U ω -
        m * (U ω ^ 2 - ∫ ω', U ω' ^ 2 ∂P) -
        (U ω ^ 3 - ∫ ω', U ω' ^ 3 ∂P) / 3) ∂P + 2 * ε =
      2 * (1 - m ^ 2) * (∫ ω, U ω ^ 2 ∂P) - 2 * m * (∫ ω, U ω ^ 3 ∂P) -
        (2 / 3 : ℝ) * (∫ ω, U ω ^ 4 ∂P) + 2 * ε := by
  let v₂ : ℝ := ∫ ω, U ω ^ 2 ∂P
  let v₃ : ℝ := ∫ ω, U ω ^ 3 ∂P
  have hpt (ω : Ω) :
      U ω * ((1 - m ^ 2) * U ω - m * (U ω ^ 2 - v₂) - (U ω ^ 3 - v₃) / 3) =
        (m * v₂ + v₃ / 3) * U ω + (1 - m ^ 2) * U ω ^ 2 -
          m * U ω ^ 3 - (1 / 3 : ℝ) * U ω ^ 4 := by ring
  dsimp only [v₂, v₃] at hpt
  simp_rw [hpt]
  have i1 := hint1.const_mul (m * v₂ + v₃ / 3)
  have i2 := hint2.const_mul (1 - m ^ 2)
  have i3 := hint3.const_mul m
  have i4 := hint4.const_mul (1 / 3 : ℝ)
  rw [integral_sub
      (f := fun ω ↦ (m * v₂ + v₃ / 3) * U ω + (1 - m ^ 2) * U ω ^ 2 - m * U ω ^ 3)
      (g := fun ω ↦ (1 / 3 : ℝ) * U ω ^ 4) ((i1.add i2).sub i3) i4,
    integral_sub
      (f := fun ω ↦ (m * v₂ + v₃ / 3) * U ω + (1 - m ^ 2) * U ω ^ 2)
      (g := fun ω ↦ m * U ω ^ 3) (i1.add i2) i3,
    integral_add
      (f := fun ω ↦ (m * v₂ + v₃ / 3) * U ω)
      (g := fun ω ↦ (1 - m ^ 2) * U ω ^ 2) i1 i2,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    hmean, mul_zero, zero_add]
  ring

/-- Simplified expansion of the third centered moment Itô derivative when $\mathbb{E}[U] = 0$. -/
lemma centered_cube_deriv_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {U : Ω → ℝ} {m ε : ℝ}
    (hmean : ∫ ω, U ω ∂P = 0)
    (hint2 : Integrable (fun ω ↦ U ω ^ 2) P) (hint3 : Integrable (fun ω ↦ U ω ^ 3) P)
    (hint4 : Integrable (fun ω ↦ U ω ^ 4) P) (hint5 : Integrable (fun ω ↦ U ω ^ 5) P) :
    3 * ∫ ω, U ω ^ 2 * ((1 - m ^ 2) * U ω -
        m * (U ω ^ 2 - ∫ ω', U ω' ^ 2 ∂P) -
        (U ω ^ 3 - ∫ ω', U ω' ^ 3 ∂P) / 3) ∂P + 6 * ε * ∫ ω, U ω ∂P =
      3 * (1 - m ^ 2) * (∫ ω, U ω ^ 3 ∂P) -
        3 * m * ((∫ ω, U ω ^ 4 ∂P) - (∫ ω, U ω ^ 2 ∂P) ^ 2) -
        ((∫ ω, U ω ^ 5 ∂P) - (∫ ω, U ω ^ 2 ∂P) * (∫ ω, U ω ^ 3 ∂P)) := by
  let v₂ : ℝ := ∫ ω, U ω ^ 2 ∂P
  let v₃ : ℝ := ∫ ω, U ω ^ 3 ∂P
  have hpt (ω : Ω) :
      U ω ^ 2 * ((1 - m ^ 2) * U ω - m * (U ω ^ 2 - v₂) - (U ω ^ 3 - v₃) / 3) =
        (m * v₂ + v₃ / 3) * U ω ^ 2 + (1 - m ^ 2) * U ω ^ 3 -
          m * U ω ^ 4 - (1 / 3 : ℝ) * U ω ^ 5 := by ring
  dsimp only [v₂, v₃] at hpt
  simp_rw [hpt]
  rw [hmean, mul_zero, add_zero]
  have i2 := hint2.const_mul (m * v₂ + v₃ / 3)
  have i3 := hint3.const_mul (1 - m ^ 2)
  have i4 := hint4.const_mul m
  have i5 := hint5.const_mul (1 / 3 : ℝ)
  rw [integral_sub
      (f := fun ω ↦ (m * v₂ + v₃ / 3) * U ω ^ 2 + (1 - m ^ 2) * U ω ^ 3 - m * U ω ^ 4)
      (g := fun ω ↦ (1 / 3 : ℝ) * U ω ^ 5) ((i2.add i3).sub i4) i5,
    integral_sub
      (f := fun ω ↦ (m * v₂ + v₃ / 3) * U ω ^ 2 + (1 - m ^ 2) * U ω ^ 3)
      (g := fun ω ↦ m * U ω ^ 4) (i2.add i3) i4,
    integral_add
      (f := fun ω ↦ (m * v₂ + v₃ / 3) * U ω ^ 2)
      (g := fun ω ↦ (1 - m ^ 2) * U ω ^ 3) i2 i3,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul]
  change 3 * ((m * v₂ + v₃ / 3) * v₂ + (1 - m ^ 2) * v₃ - m * (∫ ω, U ω ^ 4 ∂P) -
    1 / 3 * (∫ ω, U ω ^ 5 ∂P)) = _
  ring

/-- Centered decomposition of $-\mathbb{E}[Z^3] / 3$ around $m = \mathbb{E}[Z]$. -/
lemma mean_cube_decomp_div_three {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {Z : Ω → ℝ}
    (hint1 : Integrable Z P) (hint2 : Integrable (fun ω ↦ Z ω ^ 2) P)
    (hint3 : Integrable (fun ω ↦ Z ω ^ 3) P) :
    let m : ℝ := ∫ ω, Z ω ∂P;
    -(∫ ω, Z ω ^ 3 ∂P) / 3 =
      -(m ^ 3 / 3) - m * (∫ ω, (Z ω - m) ^ 2 ∂P) - (∫ ω, (Z ω - m) ^ 3 ∂P) / 3 := by
  intro m
  have hpt2 (ω : Ω) : (Z ω - m) ^ 2 = Z ω ^ 2 - 2 * m * Z ω + m ^ 2 := by ring
  have hpt3 (ω : Ω) : (Z ω - m) ^ 3 = Z ω ^ 3 - 3 * m * Z ω ^ 2 + 3 * m ^ 2 * Z ω - m ^ 3 := by
    ring
  have hi2 : ∫ ω, (Z ω - m) ^ 2 ∂P = (∫ ω, Z ω ^ 2 ∂P) - m ^ 2 := by
    simp_rw [hpt2]
    rw [integral_add (f := fun ω ↦ Z ω ^ 2 - 2 * m * Z ω) (g := fun _ ↦ m ^ 2)
        (hint2.sub (hint1.const_mul _)) (integrable_const _),
      integral_sub (f := fun ω ↦ Z ω ^ 2) (g := fun ω ↦ 2 * m * Z ω)
        hint2 (hint1.const_mul _),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, Z ω ^ 2 ∂P) - 2 * m * m + m ^ 2 = _
    ring
  have hi3 : ∫ ω, (Z ω - m) ^ 3 ∂P =
      (∫ ω, Z ω ^ 3 ∂P) - 3 * m * (∫ ω, Z ω ^ 2 ∂P) + 2 * m ^ 3 := by
    simp_rw [hpt3]
    rw [integral_sub
        (f := fun ω ↦ Z ω ^ 3 - 3 * m * Z ω ^ 2 + 3 * m ^ 2 * Z ω)
        (g := fun _ ↦ m ^ 3)
        ((hint3.sub (hint2.const_mul _)).add (hint1.const_mul _)) (integrable_const _),
      integral_add
        (f := fun ω ↦ Z ω ^ 3 - 3 * m * Z ω ^ 2)
        (g := fun ω ↦ 3 * m ^ 2 * Z ω)
        (hint3.sub (hint2.const_mul _)) (hint1.const_mul _),
      integral_sub
        (f := fun ω ↦ Z ω ^ 3)
        (g := fun ω ↦ 3 * m * Z ω ^ 2)
        hint3 (hint2.const_mul _),
      integral_const_mul, integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul]
    change (∫ ω, Z ω ^ 3 ∂P) - 3 * m * (∫ ω, Z ω ^ 2 ∂P) + 3 * m ^ 2 * m - m ^ 3 = _
    ring
  rw [hi2, hi3]
  ring

/-- Centered and raw integrability up to order `6` together with zero centered means. -/
lemma centered_process_integrable_up_to_six {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} (hε : 0 ≤ ε) {X Y : ℝ≥0 → Ω → ℝ}
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hinit : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) (t : ℝ≥0) :
    (∀ q : ℕ, q ≤ 6 → Integrable (fun ω ↦ centeredProcess P X t ω ^ q) P) ∧
    (∀ q : ℕ, q ≤ 6 → Integrable (fun ω ↦ centeredProcess P Y t ω ^ q) P) ∧
    (∀ q : ℕ, q ≤ 6 → Integrable (fun ω ↦ X t ω ^ q) P) ∧
    (∀ q : ℕ, q ≤ 6 → Integrable (fun ω ↦ Y t ω ^ q) P) ∧
    ∫ ω, centeredProcess P X t ω ∂P = 0 ∧
    ∫ ω, centeredProcess P Y t ω ∂P = 0 := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint6 := (ae_init_even_moment_bound hsol hinit 3).1
  obtain ⟨hint6X, hint6Y⟩ := integrable_left_of_sum_even hX0 hY0 hint6
  have hint4X : Integrable (fun ω ↦ X 0 ω ^ 4) P :=
    integrable_pow_of_even_bound (by omega) hX0 hint6X
  have hint4Y : Integrable (fun ω ↦ Y 0 ω ^ 4) P :=
    integrable_pow_of_even_bound (by omega) hY0 hint6Y
  obtain ⟨-, hcx_ito, hbx, hcx, hdx⟩ :=
    component_mean_and_centered (continuous_const.mul hsol.continuous_mean_Y) hε
      (mflda_drift_X hsol) hint4X
  obtain ⟨-, hcy_ito, hby, hcy, hdy⟩ :=
    component_mean_and_centered (continuous_const.mul hsol.continuous_mean_X) hε
      (mflda_drift_Y hsol) hint4Y
  have hcX0 : Integrable (fun ω ↦ centeredProcess P X 0 ω ^ 6) P := by
    simpa [centeredProcess_apply, meanProcess_apply] using
      integrable_centered_even_of_raw (m := 3) (by omega) hX0 hint6X
  have hcY0 : Integrable (fun ω ↦ centeredProcess P Y 0 ω ^ 6) P := by
    simpa [centeredProcess_apply, meanProcess_apply] using
      integrable_centered_even_of_raw (m := 3) (by omega) hY0 hint6Y
  obtain ⟨hcX_q, -, -, -, -, -, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift hbx hcx hdx hε hcx_ito (m := 3) (by omega) hcX0
  obtain ⟨hcY_q, -, -, -, -, -, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift hby hcy hdy hε hcy_ito (m := 3) (by omega) hcY0
  obtain ⟨hX_q, -, -, -, -, -, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift (continuous_const.mul hsol.continuous_mean_Y)
      continuous_const continuous_const hε (mflda_drift_X hsol) (m := 3) (by omega) hint6X
  obtain ⟨hY_q, -, -, -, -, -, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift (continuous_const.mul hsol.continuous_mean_X)
      continuous_const continuous_const hε (mflda_drift_Y hsol) (m := 3) (by omega) hint6Y
  have hX1 : Integrable (X t) P := by simpa using hX_q 1 (by omega) t
  have hY1 : Integrable (Y t) P := by simpa using hY_q 1 (by omega) t
  have hcX_mean : ∫ ω, centeredProcess P X t ω ∂P = 0 := by
    simp_rw [centeredProcess_apply, meanProcess_apply]
    rw [integral_sub hX1 (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  have hcY_mean : ∫ ω, centeredProcess P Y t ω ∂P = 0 := by
    simp_rw [centeredProcess_apply, meanProcess_apply]
    rw [integral_sub hY1 (integrable_const _), integral_const, probReal_univ, smul_eq_mul,
      one_mul, sub_self]
  exact ⟨fun q hq ↦ hcX_q q hq t, fun q hq ↦ hcY_q q hq t,
    fun q hq ↦ hX_q q hq t, fun q hq ↦ hY_q q hq t, hcX_mean, hcY_mean⟩

/-- Time-continuity of the second and third centered moments. -/
lemma centered_moment_continuity {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} (hε : 0 ≤ ε) {X Y : ℝ≥0 → Ω → ℝ}
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hinit : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) :
    Continuous (fun t : ℝ≥0 ↦ ∫ ω, centeredProcess P X t ω ^ 2 ∂P) ∧
    Continuous (fun t : ℝ≥0 ↦ ∫ ω, centeredProcess P Y t ω ^ 2 ∂P) ∧
    Continuous (fun t : ℝ≥0 ↦ ∫ ω, centeredProcess P X t ω ^ 3 ∂P) ∧
    Continuous (fun t : ℝ≥0 ↦ ∫ ω, centeredProcess P Y t ω ^ 3 ∂P) := by
  have hX0 := aestronglyMeasurable_X hsol 0
  have hY0 := aestronglyMeasurable_Y hsol 0
  have hint6 := (ae_init_even_moment_bound hsol hinit 3).1
  obtain ⟨hint6X, hint6Y⟩ := integrable_left_of_sum_even hX0 hY0 hint6
  have hint4X : Integrable (fun ω ↦ X 0 ω ^ 4) P :=
    integrable_pow_of_even_bound (by omega) hX0 hint6X
  have hint4Y : Integrable (fun ω ↦ Y 0 ω ^ 4) P :=
    integrable_pow_of_even_bound (by omega) hY0 hint6Y
  obtain ⟨-, hcx_ito, hbx, hcx, hdx⟩ :=
    component_mean_and_centered (continuous_const.mul hsol.continuous_mean_Y) hε
      (mflda_drift_X hsol) hint4X
  obtain ⟨-, hcy_ito, hby, hcy, hdy⟩ :=
    component_mean_and_centered (continuous_const.mul hsol.continuous_mean_X) hε
      (mflda_drift_Y hsol) hint4Y
  have hcX0 : Integrable (fun ω ↦ centeredProcess P X 0 ω ^ 6) P := by
    simpa [centeredProcess_apply, meanProcess_apply] using
      integrable_centered_even_of_raw (m := 3) (by omega) hX0 hint6X
  have hcY0 : Integrable (fun ω ↦ centeredProcess P Y 0 ω ^ 6) P := by
    simpa [centeredProcess_apply, meanProcess_apply] using
      integrable_centered_even_of_raw (m := 3) (by omega) hY0 hint6Y
  obtain ⟨-, -, -, hcontX, -, -, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift hbx hcx hdx hε hcx_ito (m := 3) (by omega) hcX0
  obtain ⟨-, -, -, hcontY, -, -, -, -, -⟩ :=
    integral_pow_eq_of_polyDrift hby hcy hdy hε hcy_ito (m := 3) (by omega) hcY0
  exact ⟨hcontX 2 (by omega), hcontY 2 (by omega), hcontX 3 (by omega), hcontY 3 (by omega)⟩

/-- Uniform-in-time mean bounds $m_t^2 + n_t^2 \le 8$ and $|m_t|, |n_t| \le 3$ when
$X_0^2 + Y_0^2 \le 8$ a.s. -/
lemma mean_abs_le_three_of_init {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {α ε : ℝ} (hα : 0 ≤ α) (hε : ε ∈ Set.Ioc (0 : ℝ) 1) {X Y : ℝ≥0 → Ω → ℝ}
    (hsol : IsMFLDASolution ℱ B B' P α ε X Y)
    (hinit : ∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) (t : ℝ≥0) :
    meanProcess P X t ^ 2 + meanProcess P Y t ^ 2 ≤ 8 ∧
      |meanProcess P X t| ≤ 3 ∧ |meanProcess P Y t| ≤ 3 := by
  obtain ⟨hint2, hinit8⟩ := ae_init_sq_sum_le_eight hsol hinit
  have h8 := mean_norm_sq_le_eight hα hε hsol hint2 hinit8 t
  have hx_sq : meanProcess P X t ^ 2 ≤ 9 := by nlinarith [sq_nonneg (meanProcess P Y t)]
  have hy_sq : meanProcess P Y t ^ 2 ≤ 9 := by nlinarith [sq_nonneg (meanProcess P X t)]
  exact ⟨h8, abs_le.mpr ⟨by nlinarith, by nlinarith⟩, abs_le.mpr ⟨by nlinarith, by nlinarith⟩⟩

/-! ### Variance barrier over `[t₀, t₀ + T_α]` -/

private lemma step1_single_variance_barrier {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : ℝ≥0 → Ω → ℝ} {mZ : ℝ≥0 → ℝ}
    {α ε k C_r T t₀ : ℝ} (hα : 1 ≤ α) (hα_step1 : 64 * Real.pi ≤ α)
    (hα_cr : (96 * Real.pi * C_r) ^ 2 ≤ α) (hε0 : 0 ≤ ε)
    (hε_hi : ε ≤ α ^ (-k - 1) / (64 * Real.pi)) (_hk : 3 / 2 < k) (hC_r : 0 ≤ C_r)
    (_hT0 : 0 ≤ T) (hT_hi : T ≤ 4 * Real.pi / (2 * α - 1)) (ht₀ : 0 ≤ t₀)
    (hcont2 : Continuous (fun s : ℝ≥0 ↦ ∫ ω, Z s ω ^ 2 ∂P))
    (hm_bd : ∀ s : ℝ≥0, |mZ s| ≤ 3)
    (hcube : ∀ s : ℝ≥0, ∫ ω, Z s ω ^ 2 ∂P ≤ 2 * α ^ (-k) →
      ∫ ω, |Z s ω| ^ 3 ∂P ≤ C_r * α ^ (1 / 2 - k))
    (hd2 : ∀ s : ℝ≥0, HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, Z u.toNNReal ω ^ 2 ∂P)
      (2 * (1 - mZ s ^ 2) * (∫ ω, Z s ω ^ 2 ∂P) -
        2 * mZ s * (∫ ω, Z s ω ^ 3 ∂P) -
        (2 / 3 : ℝ) * (∫ ω, Z s ω ^ 4 ∂P) + 2 * ε) (Set.Ici 0) s)
    (hinit : ∫ ω, Z t₀.toNNReal ω ^ 2 ∂P ≤ α ^ (-k)) :
    ∀ t ∈ Set.Icc t₀ (t₀ + T), ∫ ω, Z t.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) := by
  let v₂ : ℝ → ℝ := fun u ↦ ∫ ω, Z u.toNNReal ω ^ 2 ∂P
  have hα_pos : 0 < α := by linarith
  have hαk_pos : 0 < α ^ (-k) := Real.rpow_pos_of_pos hα_pos (-k)
  intro t ht
  by_contra! hgt
  let S : Set ℝ := Set.Icc t₀ t ∩ {s : ℝ | 2 * α ^ (-k) ≤ v₂ s}
  have hv₂_cont : Continuous v₂ := hcont2.comp continuous_real_toNNReal
  have hS_closed : IsClosed S :=
    isClosed_Icc.inter (isClosed_le continuous_const hv₂_cont)
  have htS : t ∈ S := ⟨⟨ht.1, le_rfl⟩, hgt.le⟩
  have hS_bdd : BddBelow S := ⟨t₀, fun _ hs ↦ hs.1.1⟩
  let tstar : ℝ := sInf S
  have htstar_mem : tstar ∈ S := hS_closed.csInf_mem ⟨t, htS⟩ hS_bdd
  have htstar_gt : t₀ < tstar := lt_of_le_of_ne htstar_mem.1.1 fun heq ↦ by
    have hv0 : v₂ t₀ ≤ α ^ (-k) := hinit
    have hv_ge : 2 * α ^ (-k) ≤ v₂ t₀ := heq ▸ htstar_mem.2
    linarith
  let M : ℝ := 4 * α ^ (-k) + 6 * C_r * α ^ (1 / 2 - k) + 2 * ε
  have hderiv_bd : ∀ s ∈ interior (Set.Icc t₀ tstar),
      HasDerivWithinAt (fun u ↦ v₂ u - M * u)
        ((2 * (1 - mZ s.toNNReal ^ 2) * (∫ ω, Z s.toNNReal ω ^ 2 ∂P) -
          2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P) -
          (2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P) + 2 * ε) - M)
        (interior (Set.Icc t₀ tstar)) s := by
    intro s hs
    rw [interior_Icc] at hs
    have hs0 : 0 ≤ s := ht₀.trans hs.1.le
    have hd_s := hd2 s.toNNReal
    rw [Real.coe_toNNReal s hs0] at hd_s
    have hlin : HasDerivWithinAt (fun u : ℝ ↦ M * u) M (Set.Ici 0) s :=
      HasDerivAt.hasDerivWithinAt
        (((hasDerivAt_id s).const_mul M).congr_deriv (mul_one M))
    exact (hd_s.sub hlin).mono fun u hu ↦ ht₀.trans (interior_subset hu).1
  have hle_zero : ∀ s ∈ interior (Set.Icc t₀ tstar),
      (2 * (1 - mZ s.toNNReal ^ 2) * (∫ ω, Z s.toNNReal ω ^ 2 ∂P) -
        2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P) -
        (2 / 3 : ℝ) * (∫ ω, Z s.toNNReal ω ^ 4 ∂P) + 2 * ε) - M ≤ 0 := by
    intro s hs
    rw [interior_Icc] at hs
    have hnotS : s ∉ S := notMem_of_lt_csInf hs.2 hS_bdd
    have hs_v2 : v₂ s < 2 * α ^ (-k) := by
      by_contra! hle
      exact hnotS ⟨⟨hs.1.le, hs.2.le.trans htstar_mem.1.2⟩, hle⟩
    have hv2_nn : 0 ≤ ∫ ω, Z s.toNNReal ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
    have hv4_nn : 0 ≤ ∫ ω, Z s.toNNReal ω ^ 4 ∂P :=
      integral_nonneg fun ω ↦ even_pow_nonneg 2 (Z s.toNNReal ω)
    have h1m : 1 - mZ s.toNNReal ^ 2 ≤ 1 := by nlinarith [sq_nonneg (mZ s.toNNReal)]
    have ht1 : 2 * (1 - mZ s.toNNReal ^ 2) * (∫ ω, Z s.toNNReal ω ^ 2 ∂P) ≤ 4 * α ^ (-k) := by
      have hle2 : 2 * (1 - mZ s.toNNReal ^ 2) * (∫ ω, Z s.toNNReal ω ^ 2 ∂P) ≤
          2 * 1 * (∫ ω, Z s.toNNReal ω ^ 2 ∂P) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1m (by norm_num)) hv2_nn
      linarith [hs_v2]
    have h3_abs : |∫ ω, Z s.toNNReal ω ^ 3 ∂P| ≤ C_r * α ^ (1 / 2 - k) := by
      have h1 := abs_integral_le_integral_abs (f := fun ω ↦ Z s.toNNReal ω ^ 3) (μ := P)
      have h2 : ∫ ω, |Z s.toNNReal ω ^ 3| ∂P = ∫ ω, |Z s.toNNReal ω| ^ 3 ∂P :=
        integral_congr_ae (.of_forall fun ω ↦ by dsimp only; rw [abs_pow])
      exact h1.trans (h2 ▸ hcube s.toNNReal hs_v2.le)
    have h_m3 : |2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P)| ≤
        6 * C_r * α ^ (1 / 2 - k) := by
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      calc 2 * |mZ s.toNNReal| * |∫ ω, Z s.toNNReal ω ^ 3 ∂P|
        _ ≤ 2 * 3 * (C_r * α ^ (1 / 2 - k)) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hm_bd s.toNNReal) (by norm_num))
              h3_abs (abs_nonneg _) (by norm_num)
        _ = 6 * C_r * α ^ (1 / 2 - k) := by ring
    have ht2 : -2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P) ≤
        6 * C_r * α ^ (1 / 2 - k) := by
      have hneg : -2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P) =
          -(2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P)) := by ring
      calc -2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P)
        _ = -(2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P)) := hneg
        _ ≤ |-(2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P))| := le_abs_self _
        _ = |2 * mZ s.toNNReal * (∫ ω, Z s.toNNReal ω ^ 3 ∂P)| := abs_neg _
        _ ≤ 6 * C_r * α ^ (1 / 2 - k) := h_m3
    dsimp [M]
    linarith
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t₀ tstar)
    (hv₂_cont.sub (continuous_const.mul continuous_id)).continuousOn hderiv_bd hle_zero
  have hdiff := hanti ⟨le_rfl, htstar_gt.le⟩ ⟨htstar_gt.le, le_rfl⟩ htstar_gt.le
  have hlen : tstar - t₀ ≤ 4 * Real.pi / α := by
    have h2a : α ≤ 2 * α - 1 := by linarith
    have hT_le : T ≤ 4 * Real.pi / α :=
      hT_hi.trans (div_le_div_of_nonneg_left (by positivity) hα_pos h2a)
    linarith [htstar_mem.1.2, ht.2]
  have hM_nn : 0 ≤ M := by
    dsimp [M]
    have : 0 ≤ α ^ (1 / 2 - k) := Real.rpow_nonneg hα_pos.le _
    positivity
  have hlen_prod : M * (tstar - t₀) ≤ M * (4 * Real.pi / α) :=
    mul_le_mul_of_nonneg_left hlen hM_nn
  have h1 : (4 * Real.pi / α) * (4 * α ^ (-k)) ≤ (1 / 4) * α ^ (-k) := by
    have h16 : 16 * Real.pi / α ≤ 1 / 4 := by
      rw [div_le_iff₀ hα_pos]; linarith
    calc (4 * Real.pi / α) * (4 * α ^ (-k)) = (16 * Real.pi / α) * α ^ (-k) := by ring
      _ ≤ (1 / 4) * α ^ (-k) := mul_le_mul_of_nonneg_right h16 hαk_pos.le
  have h2 : (4 * Real.pi / α) * (6 * C_r * α ^ (1 / 2 - k)) ≤ (1 / 4) * α ^ (-k) := by
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα_pos
    have hsq_le : 96 * Real.pi * C_r ≤ Real.sqrt α := by
      rw [← Real.sqrt_sq (by positivity : 0 ≤ 96 * Real.pi * C_r)]
      exact Real.sqrt_le_sqrt hα_cr
    have hsqrt_sq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα_pos.le
    have hrpow_half : α ^ (1 / 2 - k) / α = (Real.sqrt α)⁻¹ * α ^ (-k) := by
      have h12 : (1 / 2 - k : ℝ) = (1 / 2 : ℝ) + (-k) := by ring
      rw [h12, Real.rpow_add hα_pos, ← Real.sqrt_eq_rpow]
      calc (Real.sqrt α * α ^ (-k)) / α
        _ = (Real.sqrt α * α ^ (-k)) / (Real.sqrt α * Real.sqrt α) := by rw [hsqrt_sq]
        _ = (Real.sqrt α)⁻¹ * α ^ (-k) := by field_simp [hsqrt_pos.ne']
    have hcoeff : 24 * Real.pi * C_r * (Real.sqrt α)⁻¹ ≤ 1 / 4 := by
      rw [← div_eq_mul_inv, div_le_iff₀ hsqrt_pos]; linarith
    calc (4 * Real.pi / α) * (6 * C_r * α ^ (1 / 2 - k))
      _ = 24 * Real.pi * C_r * (α ^ (1 / 2 - k) / α) := by ring
      _ = (24 * Real.pi * C_r * (Real.sqrt α)⁻¹) * α ^ (-k) := by rw [hrpow_half]; ring
      _ ≤ (1 / 4) * α ^ (-k) := mul_le_mul_of_nonneg_right hcoeff hαk_pos.le
  have h3 : (4 * Real.pi / α) * (2 * ε) ≤ (1 / 8) * α ^ (-k) := by
    have hpow_le : α ^ (-k - 1) ≤ α ^ (-k) :=
      Real.rpow_le_rpow_of_exponent_le hα (by linarith)
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    calc (4 * Real.pi / α) * (2 * ε)
      _ ≤ (4 * Real.pi / α) * (2 * (α ^ (-k - 1) / (64 * Real.pi))) := by gcongr
      _ = (1 / 8) * (α ^ (-k - 1) / α) := by field_simp [hα_pos.ne', hpi_pos.ne']; norm_num
      _ ≤ (1 / 8) * (α ^ (-k) / 1) := by gcongr
      _ = (1 / 8) * α ^ (-k) := by ring
  have hv_star_le : v₂ tstar ≤ v₂ t₀ + (4 * Real.pi / α) * M := by
    dsimp [v₂] at hdiff ⊢; linarith
  have hv_contra : v₂ tstar ≤ (13 / 8) * α ^ (-k) := by
    have hM_mul : (4 * Real.pi / α) * M ≤ (5 / 8) * α ^ (-k) := by dsimp [M]; linarith
    linarith [hinit, hv_star_le, hM_mul]
  have hv_ge : 2 * α ^ (-k) ≤ v₂ tstar := htstar_mem.2
  linarith [hv_ge, hv_contra, hαk_pos]

/-- Centered variance barrier over one period $[t_0, t_0 + T_\alpha]$: for every $k > 3/2$,
sufficiently large $\alpha \ge 1$, and sufficiently small $\varepsilon \in (0, 1]$, if
$X_0^2 + Y_0^2 \le 8$ a.s. and both centered variances are at most $\alpha^{-k}$ at $t_0$,
then both remain bounded by $2\alpha^{-k}$ throughout $[t_0, t_0 + T_\alpha]$. -/
theorem bootstrap_step1_variance (k : ℝ) (hk : 3 / 2 < k) :
    ∃ α₀ : ℝ, 1 ≤ α₀ ∧ ∀ α : ℝ, α₀ ≤ α →
      ∃ ε₀ : ℝ, ε₀ ∈ Set.Ioc (0 : ℝ) 1 ∧ ∀ ε : ℝ, ε ∈ Set.Ioc (0 : ℝ) ε₀ →
        ∀ {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ}
          {B B' : ℝ≥0 → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
          {X Y : ℝ≥0 → Ω → ℝ},
          IsMFLDASolution ℱ B B' P α ε X Y →
          (∀ᵐ ω ∂P, X 0 ω ^ 2 + Y 0 ω ^ 2 ≤ 8) →
          ∀ t₀ : ℝ≥0,
            ∫ ω, centeredProcess P X t₀ ω ^ 2 ∂P ≤ α ^ (-k) →
            ∫ ω, centeredProcess P Y t₀ ω ^ 2 ∂P ≤ α ^ (-k) →
            ∀ t ∈ Set.Icc (t₀ : ℝ) ((t₀ : ℝ) + limitCyclePeriod α),
              ∫ ω, centeredProcess P X t.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) ∧
              ∫ ω, centeredProcess P Y t.toNNReal ω ^ 2 ∂P ≤ 2 * α ^ (-k) := by
  let m : ℕ := Nat.ceil (3 * k) + 1
  have hm3 : 3 ≤ m := by
    have hlt : 4 < 3 * k := by linarith
    have hc : 5 ≤ Nat.ceil (3 * k) := by
      by_contra! hle
      have h1 : (Nat.ceil (3 * k) : ℝ) ≤ 4 := by
        exact_mod_cast (show Nat.ceil (3 * k) ≤ 4 by omega)
      linarith [Nat.le_ceil (3 * k)]
    dsimp [m]; omega
  have hmk : 3 * k ≤ (m : ℝ) - 1 := by
    dsimp [m]; push_cast; linarith [Nat.le_ceil (3 * k)]
  obtain ⟨C_m, hCm⟩ := centered_even_moment_bounds (k := 2 * m) (even_two_mul m)
    (by omega) (2 * (8 : ℝ) ^ m)
  let C_r : ℝ := 2 * (max C_m 0 + 1)
  have hCr_pos : 0 ≤ C_r := by positivity
  let α₀ : ℝ := max 10 (max (64 * Real.pi) ((96 * Real.pi * C_r) ^ 2))
  have hα₀1 : 1 ≤ α₀ := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨α₀, hα₀1, fun α hα ↦ ?_⟩
  let ε₀ : ℝ := min 1 (α ^ (-k - 1) / (64 * Real.pi))
  have hα1 : 1 ≤ α := hα₀1.trans hα
  have hα_pos : 0 < α := by linarith
  have hε₀_pos : 0 < ε₀ := lt_min one_pos (div_pos (Real.rpow_pos_of_pos hα_pos _) (by positivity))
  refine ⟨ε₀, ⟨hε₀_pos, min_le_left _ _⟩,
    fun ε hε Ω mΩ ℱ B B' P _ X Y hsol hinit t₀ hx0 hy0 t ht ↦ ?_⟩
  have hε1 : ε ∈ Set.Ioc (0 : ℝ) 1 := ⟨hε.1, hε.2.trans (min_le_left _ _)⟩
  have hε_hi : ε ≤ α ^ (-k - 1) / (64 * Real.pi) := hε.2.trans (min_le_right _ _)
  have hT0 : 0 ≤ limitCyclePeriod α := (limitCyclePeriod_pos hα1).le
  have hT_hi : limitCyclePeriod α ≤ 4 * Real.pi / (2 * α - 1) := (limitCyclePeriod_bounds hα1).2
  obtain ⟨hcontX2, hcontY2, -, -⟩ := centered_moment_continuity hε.1.le hsol hinit
  have hint4 := (ae_init_even_moment_bound hsol hinit 2).1
  have hint2m_init := ae_init_even_moment_bound hsol hinit m
  have hm_bd (s : ℝ≥0) := mean_abs_le_three_of_init hα_pos.le hε1 hsol hinit s
  have hcubeX (s : ℝ≥0) (hs : ∫ ω, centeredProcess P X s ω ^ 2 ∂P ≤ 2 * α ^ (-k)) :
      ∫ ω, |centeredProcess P X s ω| ^ 3 ∂P ≤ C_r * α ^ (1 / 2 - k) := by
    have hcm := hCm hα_pos.le hε1 hsol hint2m_init.1 hint2m_init.2 s
    have hmeas : AEStronglyMeasurable (centeredProcess P X s) P :=
      (aestronglyMeasurable_X hsol s).sub aestronglyMeasurable_const
    have hmeasY : AEStronglyMeasurable (centeredProcess P Y s) P :=
      (aestronglyMeasurable_Y hsol s).sub aestronglyMeasurable_const
    obtain ⟨hX2m, hY2m⟩ := integrable_left_of_sum_even hmeas hmeasY hcm.1
    have hX2m_le : ∫ ω, centeredProcess P X s ω ^ (2 * m) ∂P ≤ C_m := by
      have hnn : 0 ≤ ∫ ω, centeredProcess P Y s ω ^ (2 * m) ∂P :=
        integral_nonneg fun ω ↦ even_pow_nonneg m _
      have hadd := hcm.2
      rw [integral_add hX2m hY2m] at hadd
      linarith
    exact (integral_abs_pow_le_rpow_of_even hm3 le_rfl (by omega) hmeas hX2m hX2m_le
      hα1 (by linarith) hmk hs).2
  have hcubeY (s : ℝ≥0) (hs : ∫ ω, centeredProcess P Y s ω ^ 2 ∂P ≤ 2 * α ^ (-k)) :
      ∫ ω, |centeredProcess P Y s ω| ^ 3 ∂P ≤ C_r * α ^ (1 / 2 - k) := by
    have hcm := hCm hα_pos.le hε1 hsol hint2m_init.1 hint2m_init.2 s
    have hmeasX : AEStronglyMeasurable (centeredProcess P X s) P :=
      (aestronglyMeasurable_X hsol s).sub aestronglyMeasurable_const
    have hmeasY : AEStronglyMeasurable (centeredProcess P Y s) P :=
      (aestronglyMeasurable_Y hsol s).sub aestronglyMeasurable_const
    obtain ⟨hX2m, hY2m⟩ := integrable_left_of_sum_even hmeasX hmeasY hcm.1
    have hY2m_le : ∫ ω, centeredProcess P Y s ω ^ (2 * m) ∂P ≤ C_m := by
      have hnn : 0 ≤ ∫ ω, centeredProcess P X s ω ^ (2 * m) ∂P :=
        integral_nonneg fun ω ↦ even_pow_nonneg m _
      have hadd := hcm.2
      rw [integral_add hX2m hY2m] at hadd
      linarith
    exact (integral_abs_pow_le_rpow_of_even hm3 le_rfl (by omega) hmeasY hY2m hY2m_le
      hα1 (by linarith) hmk hs).2
  have hdX (s : ℝ≥0) :
      HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, centeredProcess P X u.toNNReal ω ^ 2 ∂P)
        (2 * (1 - meanProcess P X s ^ 2) * (∫ ω, centeredProcess P X s ω ^ 2 ∂P) -
          2 * meanProcess P X s * (∫ ω, centeredProcess P X s ω ^ 3 ∂P) -
          (2 / 3 : ℝ) * (∫ ω, centeredProcess P X s ω ^ 4 ∂P) + 2 * ε) (Set.Ici 0) s := by
    obtain ⟨hcX, -, -, -, hcXm, -⟩ :=
      centered_process_integrable_up_to_six hε.1.le hsol hinit s
    refine (hasDerivWithinAt_centered_sq_X hε.1.le hsol (by simpa using hint4) s).congr_deriv ?_
    exact centered_sq_deriv_eq hcXm (by simpa only [pow_one] using hcX 1 (by omega))
      (hcX 2 (by omega)) (hcX 3 (by omega)) (hcX 4 (by omega))
  have hdY (s : ℝ≥0) :
      HasDerivWithinAt (fun u : ℝ ↦ ∫ ω, centeredProcess P Y u.toNNReal ω ^ 2 ∂P)
        (2 * (1 - meanProcess P Y s ^ 2) * (∫ ω, centeredProcess P Y s ω ^ 2 ∂P) -
          2 * meanProcess P Y s * (∫ ω, centeredProcess P Y s ω ^ 3 ∂P) -
          (2 / 3 : ℝ) * (∫ ω, centeredProcess P Y s ω ^ 4 ∂P) + 2 * ε) (Set.Ici 0) s := by
    obtain ⟨-, hcY, -, -, -, hcYm⟩ :=
      centered_process_integrable_up_to_six hε.1.le hsol hinit s
    refine (hasDerivWithinAt_centered_sq_Y hε.1.le hsol (by simpa using hint4) s).congr_deriv ?_
    exact centered_sq_deriv_eq hcYm (by simpa only [pow_one] using hcY 1 (by omega))
      (hcY 2 (by omega)) (hcY 3 (by omega)) (hcY 4 (by omega))
  have hα_s1 : 64 * Real.pi ≤ α := (le_max_left _ _).trans ((le_max_right _ _).trans hα)
  have hα_cr' : (96 * Real.pi * C_r) ^ 2 ≤ α :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hα)
  refine ⟨?_, ?_⟩
  · exact step1_single_variance_barrier hα1 hα_s1 hα_cr' hε.1.le hε_hi hk hCr_pos hT0 hT_hi
      t₀.coe_nonneg hcontX2 (fun s ↦ (hm_bd s).2.1) hcubeX hdX (by simpa using hx0) t ht
  · exact step1_single_variance_barrier hα1 hα_s1 hα_cr' hε.1.le hε_hi hk hCr_pos hT0 hT_hi
      t₀.coe_nonneg hcontY2 (fun s ↦ (hm_bd s).2.2) hcubeY hdY (by simpa using hy0) t ht

end

end Papers.arxiv_2604_11134
