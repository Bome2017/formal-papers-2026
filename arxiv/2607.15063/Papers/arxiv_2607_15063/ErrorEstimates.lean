module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junhao Huang, Eric Chung, Wing Tat Leung,
   "An Adaptive and Physics-Preserving Multiscale Method for Two-Phase Flow Simulations in
   High-Contrast Heterogeneous Porous Media", arXiv:2607.15063,
   https://arxiv.org/abs/2607.15063. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15063.VelocityErrorEstimates
import all Papers.arxiv_2607_15063.Defs

/-!
# Running-Maximum Grönwall Lemma and Repaired Theorem 4.3 Saturation Error Estimates

Formalizes the running-maximum discrete Grönwall inequalities `(4.35)`–`(4.38)` and the repaired
global $L^2(\Omega)$ saturation error estimate (Theorem 4.3, `main.tex:1935–2124`, including the
outer front-layer term $+\delta_h^{1/2}$), plus an unconditional heterogeneous non-vacuity witness
on a $2 \times 2$ coarse / $4 \times 4$ fine grid with `sec5HoteitFluid`.
-/

public section

noncomputable section

open FiniteElement.MixedCEM

namespace Papers.arxiv_2607_15063

private lemma frontAreaBound_eq (G : NestedGrid2D) (B : Finset (Fin G.fineN1 × Fin G.fineN2)) :
    frontAreaBound G B = ∑ p ∈ B, G.cellArea p.1 p.2 := rfl

/-! ### 1. Running-Maximum Discrete Grönwall Lemmas `(4.35)`–`(4.38)` -/

/-- Running maximum $M_n = \max_{0 \le m \le n} E_m$ of a sequence `E : ℕ → ℝ`. -/
def runningMax (E : ℕ → ℝ) : ℕ → ℝ
  | 0 => E 0
  | n + 1 => max (runningMax E n) (E (n + 1))

theorem runningMax_def (E : ℕ → ℝ) :
    runningMax E = Nat.rec (E 0) (fun n m ↦ max m (E (n + 1))) := by
  funext n; induction n with | zero => rfl | succ n ih => simp [runningMax, ih]

@[simp] theorem runningMax_zero (E : ℕ → ℝ) : runningMax E 0 = E 0 := by rfl

@[simp] theorem runningMax_succ (E : ℕ → ℝ) (n : ℕ) :
    runningMax E (n + 1) = max (runningMax E n) (E (n + 1)) := by rfl

theorem le_runningMax (E : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) : E m ≤ runningMax E n := by
  induction n with
  | zero => rw [Nat.le_zero.1 hmn, runningMax_zero]
  | succ n ih =>
    rw [runningMax_succ]; rcases Nat.le_succ_iff_eq_or_le.1 hmn with rfl | hle
    · exact le_max_right _ _
    · exact (ih hle).trans (le_max_left _ _)

theorem runningMax_mono (E : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    runningMax E m ≤ runningMax E n := by
  induction n with
  | zero => rw [Nat.le_zero.1 hmn]
  | succ n ih =>
    rcases Nat.le_succ_iff_eq_or_le.1 hmn with rfl | hle
    · exact le_rfl
    · rw [runningMax_succ]; exact (ih hle).trans (le_max_left _ _)

theorem runningMax_nonneg {E : ℕ → ℝ} (hE0 : 0 ≤ E 0) (n : ℕ) : 0 ≤ runningMax E n :=
  hE0.trans (le_runningMax E (Nat.zero_le n))

private lemma runningMax_step_le {E : ℕ → ℝ} {upd : ℕ → ℕ} {N : ℕ} {Δt C₁ C₂ B : ℝ}
    (hE0 : E 0 = 0) (hupd : ∀ n < N, upd n ≤ n) (hΔt : 0 ≤ Δt) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hB : 0 ≤ B)
    (hstep : ∀ n < N, E (n + 1) ≤ (1 + C₁ * Δt) * E n + C₂ * Δt * E (upd n) + Δt * B)
    {n : ℕ} (hn : n < N) :
    runningMax E (n + 1) ≤ (1 + (C₁ + C₂) * Δt) * runningMax E n + Δt * B := by
  have hMnn := runningMax_nonneg hE0.ge n
  have hC1_nn := add_nonneg zero_le_one (mul_nonneg hC₁ hΔt)
  have hC12_nn := mul_nonneg (add_nonneg hC₁ hC₂) hΔt
  have hEsucc : E (n + 1) ≤ (1 + (C₁ + C₂) * Δt) * runningMax E n + Δt * B := by
    calc E (n + 1) ≤ (1 + C₁ * Δt) * E n + C₂ * Δt * E (upd n) + Δt * B := hstep n hn
      _ ≤ (1 + C₁ * Δt) * runningMax E n + C₂ * Δt * runningMax E n + Δt * B :=
          add_le_add (add_le_add (mul_le_mul_of_nonneg_left (le_runningMax E le_rfl) hC1_nn)
            (mul_le_mul_of_nonneg_left (le_runningMax E (hupd n hn)) (mul_nonneg hC₂ hΔt))) le_rfl
      _ = (1 + (C₁ + C₂) * Δt) * runningMax E n + Δt * B := by ring
  rw [runningMax_succ]
  exact max_le (by nlinarith [mul_nonneg hC12_nn hMnn, mul_nonneg hΔt hB]) hEsucc

/-- Power-form running-maximum discrete Grönwall inequality (`(4.38)` first line). -/
theorem runningMax_discrete_gronwall_pow {E : ℕ → ℝ} {upd : ℕ → ℕ} {N : ℕ}
    {Δt C₁ C₂ B : ℝ} (hE0 : E 0 = 0) (_hE : ∀ m ≤ N, 0 ≤ E m) (hupd : ∀ n < N, upd n ≤ n)
    (hΔt : 0 ≤ Δt) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 ≤ B) (hpos : 0 < C₁ + C₂)
    (hstep : ∀ n < N, E (n + 1) ≤ (1 + C₁ * Δt) * E n + C₂ * Δt * E (upd n) + Δt * B) :
    ∀ n ≤ N, E n ≤ (((1 + (C₁ + C₂) * Δt) ^ n - 1) / (C₁ + C₂)) * B := by
  let C₁' := C₁ + C₂
  have hM : ∀ n ≤ N, runningMax E n ≤ (((1 + C₁' * Δt) ^ n - 1) / C₁') * B := by
    intro n hn; induction n with
    | zero => rw [runningMax_zero, hE0]; simp
    | succ n ih =>
      have hrec := runningMax_step_le hE0 hupd hΔt hC₁ hC₂ hB hstep hn
      have hC_nn := add_nonneg zero_le_one (mul_nonneg hpos.le hΔt)
      have hc : C₁' ≠ 0 := hpos.ne'
      have hstep_alg : (1 + C₁' * Δt) * (((1 + C₁' * Δt) ^ n - 1) / C₁') + Δt =
          ((1 + C₁' * Δt) ^ (n + 1) - 1) / C₁' := by
        rw [eq_div_iff hc, add_mul, mul_assoc, div_mul_cancel₀ _ hc, pow_succ]; ring
      calc runningMax E (n + 1) ≤ (1 + C₁' * Δt) * runningMax E n + Δt * B := hrec
        _ ≤ (1 + C₁' * Δt) * ((((1 + C₁' * Δt) ^ n - 1) / C₁') * B) + Δt * B :=
            add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hn)) hC_nn) le_rfl
        _ = ((1 + C₁' * Δt) * (((1 + C₁' * Δt) ^ n - 1) / C₁') + Δt) * B := by ring
        _ = (((1 + C₁' * Δt) ^ (n + 1) - 1) / C₁') * B := by rw [hstep_alg]
  exact fun n hn ↦ (le_runningMax E le_rfl).trans (hM n hn)

/-- Exponential running-maximum discrete Grönwall inequality for all `0 ≤ C₁ + C₂`. -/
theorem runningMax_discrete_gronwall_exp {E : ℕ → ℝ} {upd : ℕ → ℕ} {N : ℕ}
    {Δt C₁ C₂ B : ℝ} (hE0 : E 0 = 0) (_hE : ∀ m ≤ N, 0 ≤ E m) (hupd : ∀ n < N, upd n ≤ n)
    (hΔt : 0 ≤ Δt) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 ≤ B)
    (hstep : ∀ n < N, E (n + 1) ≤ (1 + C₁ * Δt) * E n + C₂ * Δt * E (upd n) + Δt * B) :
    ∀ n ≤ N, E n ≤ (n * Δt) * Real.exp ((C₁ + C₂) * (n * Δt)) * B := by
  let C₁' := C₁ + C₂; have hC₁'_nn := add_nonneg hC₁ hC₂
  have hM : ∀ n ≤ N, runningMax E n ≤ (n * Δt) * Real.exp (C₁' * (n * Δt)) * B := by
    intro n hn; induction n with
    | zero => rw [runningMax_zero, hE0]; simp
    | succ n ih =>
      have hrec := runningMax_step_le hE0 hupd hΔt hC₁ hC₂ hB hstep hn
      have hC_nn := add_nonneg zero_le_one (mul_nonneg hC₁'_nn hΔt)
      have hexp1 : 1 + C₁' * Δt ≤ Real.exp (C₁' * Δt) := by
        simpa [add_comm] using Real.add_one_le_exp (C₁' * Δt)
      have hmul_exp : Real.exp (C₁' * Δt) * Real.exp (C₁' * ((n : ℝ) * Δt)) =
          Real.exp (C₁' * (((n + 1 : ℕ) : ℝ) * Δt)) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      have h1_le := Real.one_le_exp (mul_nonneg hC₁'_nn (mul_nonneg (Nat.cast_nonneg (n + 1)) hΔt))
      have hprod_nn := mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hΔt)
        (Real.exp_pos (C₁' * ((n : ℝ) * Δt))).le) hB
      calc runningMax E (n + 1) ≤ (1 + C₁' * Δt) * runningMax E n + Δt * B := hrec
        _ ≤ (1 + C₁' * Δt) * (((n : ℝ) * Δt) * Real.exp (C₁' * ((n : ℝ) * Δt)) * B) + Δt * B :=
            add_le_add (mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt hn)) hC_nn) le_rfl
        _ ≤ Real.exp (C₁' * Δt) * (((n : ℝ) * Δt) * Real.exp (C₁' * ((n : ℝ) * Δt)) * B) +
              Δt * B := add_le_add (mul_le_mul_of_nonneg_right hexp1 hprod_nn) le_rfl
        _ = ((n : ℝ) * Δt) * Real.exp (C₁' * (((n + 1 : ℕ) : ℝ) * Δt)) * B + Δt * B := by
            rw [← hmul_exp]; ring
        _ ≤ ((n : ℝ) * Δt) * Real.exp (C₁' * (((n + 1 : ℕ) : ℝ) * Δt)) * B +
              Real.exp (C₁' * (((n + 1 : ℕ) : ℝ) * Δt)) * (Δt * B) :=
            add_le_add le_rfl (le_mul_of_one_le_left (mul_nonneg hΔt hB) h1_le)
        _ = (((n + 1 : ℕ) : ℝ) * Δt) * Real.exp (C₁' * (((n + 1 : ℕ) : ℝ) * Δt)) * B := by
            push_cast; ring
  exact fun n hn ↦ (le_runningMax E le_rfl).trans (hM n hn)

/-- Exponential running-maximum discrete Grönwall inequality (`(4.38)` second line) for
`0 < C₁ + C₂`. -/
theorem runningMax_discrete_gronwall_exp_pos {E : ℕ → ℝ} {upd : ℕ → ℕ} {N : ℕ}
    {Δt C₁ C₂ B : ℝ} (hE0 : E 0 = 0) (hE : ∀ m ≤ N, 0 ≤ E m) (hupd : ∀ n < N, upd n ≤ n)
    (hΔt : 0 ≤ Δt) (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂) (hB : 0 ≤ B) (hpos : 0 < C₁ + C₂)
    (hstep : ∀ n < N, E (n + 1) ≤ (1 + C₁ * Δt) * E n + C₂ * Δt * E (upd n) + Δt * B) :
    ∀ n ≤ N, E n ≤ ((Real.exp ((C₁ + C₂) * (n * Δt)) - 1) / (C₁ + C₂)) * B := by
  intro n hn; let C₁' := C₁ + C₂
  have hpow := runningMax_discrete_gronwall_pow hE0 hE hupd hΔt hC₁ hC₂ hB hpos hstep n hn
  have hexp1 : 1 + C₁' * Δt ≤ Real.exp (C₁' * Δt) := by
    simpa [add_comm] using Real.add_one_le_exp (C₁' * Δt)
  have hpow_le : (1 + C₁' * Δt) ^ n ≤ Real.exp (C₁' * (n * Δt)) := by
    calc (1 + C₁' * Δt) ^ n ≤ (Real.exp (C₁' * Δt)) ^ n :=
          pow_le_pow_left₀ (add_nonneg zero_le_one (mul_nonneg hpos.le hΔt)) hexp1 n
      _ = Real.exp ((n : ℝ) * (C₁' * Δt)) := (Real.exp_nat_mul (C₁' * Δt) n).symm
      _ = Real.exp (C₁' * (n * Δt)) := by ring_nf
  exact hpow.trans (mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (sub_le_sub_right hpow_le 1) hpos.le) hB)

/-! ### 2. Explicit Theorem 4.3 Constants and Trajectory Spectral Gap -/

/-- Smooth-region velocity-perturbation constant $C_{\mathrm{v}}$ in Theorem 4.3. -/
def thm43VelConst (G : NestedGrid2D) (F : TwoPhaseFluid) (ζh : ℝ) : ℝ := smoothVelConst G F ζh
theorem thm43VelConst_def (G : NestedGrid2D) (F : TwoPhaseFluid) (ζh : ℝ) :
    thm43VelConst G F ζh = smoothVelConst G F ζh := by rfl
theorem thm43VelConst_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid) {ζh : ℝ} (hζh : 0 ≤ ζh) :
    0 ≤ thm43VelConst G F ζh := smoothVelConst_nonneg G F hζh

/-- Adaptive tolerance constant $C_0' = C_{\mathrm{v}} C_0$ in Theorem 4.3. -/
def thm43EpsConst (G : NestedGrid2D) (F : TwoPhaseFluid) (ζh : ℝ) : ℝ :=
  thm43VelConst G F ζh * thm42AdaptiveConst F
theorem thm43EpsConst_def (G : NestedGrid2D) (F : TwoPhaseFluid) (ζh : ℝ) :
    thm43EpsConst G F ζh = thm43VelConst G F ζh * thm42AdaptiveConst F := by rfl
theorem thm43EpsConst_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid) {ζh : ℝ} (hζh : 0 ≤ ζh) :
    0 ≤ thm43EpsConst G F ζh :=
  mul_nonneg (thm43VelConst_nonneg G F hζh) (thm42AdaptiveConst_nonneg F)

/-- Coarse-mesh discretization constant $C_H' = C_{\mathrm{v}} C_H$ in Theorem 4.3. -/
def thm43CoarseConst (G : NestedGrid2D) (F : TwoPhaseFluid) (ζh : ℝ) : ℝ :=
  thm43VelConst G F ζh * thm42CoarseConst F
theorem thm43CoarseConst_def (G : NestedGrid2D) (F : TwoPhaseFluid) (ζh : ℝ) :
    thm43CoarseConst G F ζh = thm43VelConst G F ζh * thm42CoarseConst F := by rfl
theorem thm43CoarseConst_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid) {ζh : ℝ} (hζh : 0 ≤ ζh) :
    0 ≤ thm43CoarseConst G F ζh :=
  mul_nonneg (thm43VelConst_nonneg G F hζh) (thm42CoarseConst_nonneg F)

/-- Front-layer forcing constant $C_\delta' = 2 C_{\mathrm{v}} C_\lambda' \kappa_{\min}^{-1/2} U$.
-/
def thm43DeltaConst (G : NestedGrid2D) (F : TwoPhaseFluid) (κmin ζh U : ℝ) : ℝ :=
  2 * thm43VelConst G F ζh * thm42SatConst F * (Real.sqrt κmin)⁻¹ * U
theorem thm43DeltaConst_def (G : NestedGrid2D) (F : TwoPhaseFluid) (κmin ζh U : ℝ) :
    thm43DeltaConst G F κmin ζh U =
      2 * thm43VelConst G F ζh * thm42SatConst F * (Real.sqrt κmin)⁻¹ * U := by rfl
theorem thm43DeltaConst_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid) (κmin : ℝ) {ζh U : ℝ}
    (hζh : 0 ≤ ζh) (hU : 0 ≤ U) : 0 ≤ thm43DeltaConst G F κmin ζh U :=
  mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two (thm43VelConst_nonneg G F hζh))
    (thm42SatConst_nonneg F)) (inv_nonneg.mpr (Real.sqrt_nonneg _))) hU

/-- Repaired Grönwall growth constant $C_1' = C_{\mathrm{st}}(U) + C_\delta'$ in Theorem 4.3. -/
def thm43StabConst (G : NestedGrid2D) (F : TwoPhaseFluid) (κmin ζh U : ℝ)
    (Ft : P0Space G.fineN1 G.fineN2) : ℝ := F.porosity⁻¹ * (F.lipFracFlow * linfPressNorm G Ft +
    2 * F.LdfW * ζh / (G.fineMinWidth * Real.sqrt κmin) * U) + thm43DeltaConst G F κmin ζh U
theorem thm43StabConst_def (G : NestedGrid2D) (F : TwoPhaseFluid) (κmin ζh U : ℝ)
    (Ft : P0Space G.fineN1 G.fineN2) : thm43StabConst G F κmin ζh U Ft =
      F.porosity⁻¹ * (F.lipFracFlow * linfPressNorm G Ft +
        2 * F.LdfW * ζh / (G.fineMinWidth * Real.sqrt κmin) * U) +
        thm43DeltaConst G F κmin ζh U := by rfl
theorem thm43StabConst_nonneg (G : NestedGrid2D) (F : TwoPhaseFluid) {κmin ζh U : ℝ}
    (hκmin : 0 < κmin) (hζh : 0 ≤ ζh) (hU : 0 ≤ U) (Ft : P0Space G.fineN1 G.fineN2) :
    0 ≤ thm43StabConst G F κmin ζh U Ft := by
  rw [thm43StabConst_def]
  exact add_nonneg (mul_nonneg (inv_nonneg.mpr F.porosity_pos.le) (add_nonneg
    (mul_nonneg F.lipFracFlow_nonneg (linfPressNorm_nonneg G Ft))
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two F.LdfW_nonneg) hζh)
      (mul_pos G.fineMinWidth_pos (Real.sqrt_pos.mpr hκmin)).le) hU)))
    (thm43DeltaConst_nonneg G F κmin hζh hU)

theorem smoothStabConst_add_deltaConst_le_thm43StabConst (G : NestedGrid2D) (F : TwoPhaseFluid)
    {κmin ζh U : ℝ} (hκmin : 0 < κmin) (hζh : 0 ≤ ζh) (Ft : P0Space G.fineN1 G.fineN2)
    {u : RT0Space G.fineN1 G.fineN2} (hu : linfVelNorm G u ≤ U) :
    smoothStabConst G F κmin ζh Ft u + thm43DeltaConst G F κmin ζh U ≤
      thm43StabConst G F κmin ζh U Ft := by
  rw [thm43StabConst_def]
  exact add_le_add (smoothStabConst_le_of_bounds G F hκmin hζh (le_refl (linfPressNorm G Ft)) hu)
    le_rfl

theorem thm43DeltaConst_pos (G : NestedGrid2D) (F : TwoPhaseFluid) {κmin ζh U : ℝ}
    (hκmin : 0 < κmin) (hζh : 0 < ζh) (hU : 0 < U) : 0 < thm43DeltaConst G F κmin ζh U := by
  have hvel : 0 < thm43VelConst G F ζh := by
    rw [thm43VelConst_def, smoothVelConst_def]
    exact div_pos (mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (mul_pos (by norm_num)
      (div_pos G.fineMeshSize_pos G.fineMinWidth_pos))) (inv_pos.mpr F.porosity_pos))
      F.lipFracFlow_pos) hζh) G.fineMinWidth_pos
  have hsat : 0 < thm42SatConst F := by
    rw [thm42SatConst_def, ← F.lipFracFlow_def]
    exact mul_pos (mul_pos (by norm_num) (mobRatioScale_pos F)) F.lipFracFlow_pos
  rw [thm43DeltaConst_def]
  exact mul_pos (mul_pos (mul_pos (mul_pos zero_lt_two hvel) hsat)
    (inv_pos.mpr (Real.sqrt_pos.mpr hκmin))) hU

theorem thm43StabConst_pos (G : NestedGrid2D) (F : TwoPhaseFluid) {κmin ζh U : ℝ}
    (hκmin : 0 < κmin) (hζh : 0 < ζh) (hU : 0 < U) (Ft : P0Space G.fineN1 G.fineN2) :
    0 < thm43StabConst G F κmin ζh U Ft := by
  have hst := mul_nonneg (inv_nonneg.mpr F.porosity_pos.le) (add_nonneg
    (mul_nonneg F.lipFracFlow_nonneg (linfPressNorm_nonneg G Ft))
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two F.LdfW_nonneg) hζh.le)
      (mul_pos G.fineMinWidth_pos (Real.sqrt_pos.mpr hκmin)).le) hU.le))
  rw [thm43StabConst_def]; linarith [thm43DeltaConst_pos G F hκmin hζh hU]

/-- Minimum spectral gap $\Lambda$ along the multiscale saturation trajectory `Sw_H`. -/
def thm43SpectralGap (G : NestedGrid2D) (F : TwoPhaseFluid) (K : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) {Nsteps : ℕ}
    (Sw_H : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2) : ℝ := Finset.univ.inf'
  Finset.univ_nonempty fun k : Fin (Nsteps + 1) ↦
    spectralGap G (effPerm G F K (Sw_H k)) (auxWeight G (effPerm G F K (Sw_H k))) Jcount
theorem thm43SpectralGap_def (G : NestedGrid2D) (F : TwoPhaseFluid) (K : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) {Nsteps : ℕ}
    (Sw_H : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2) : thm43SpectralGap G F K Jcount Sw_H =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin (Nsteps + 1) ↦
        spectralGap G (effPerm G F K (Sw_H k)) (auxWeight G (effPerm G F K (Sw_H k))) Jcount :=
  by rfl
theorem thm43SpectralGap_le (G : NestedGrid2D) (F : TwoPhaseFluid) (K : P0Space G.fineN1 G.fineN2)
    (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ) {Nsteps : ℕ}
    (Sw_H : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2) (k : Fin (Nsteps + 1)) :
    thm43SpectralGap G F K Jcount Sw_H ≤
      spectralGap G (effPerm G F K (Sw_H k)) (auxWeight G (effPerm G F K (Sw_H k))) Jcount :=
  Finset.inf'_le _ (Finset.mem_univ k)
theorem thm43SpectralGap_pos (G : NestedGrid2D) (F : TwoPhaseFluid) {K : P0Space G.fineN1 G.fineN2}
    (hK : ∀ i j, 0 < K i j) {Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ}
    (hJ : ∀ I J, 1 ≤ Jcount I J) {Nsteps : ℕ}
    (Sw_H : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2) :
    0 < thm43SpectralGap G F K Jcount Sw_H := by
  rw [thm43SpectralGap_def, Finset.lt_inf'_iff]
  intro k _; have hκ := effPerm_pos F hK (Sw_H k); exact spectralGap_pos hκ (auxWeight_pos G hκ) hJ

private def thm43ForcingBound (G : NestedGrid2D) (F : TwoPhaseFluid)
    (K Ft : P0Space G.fineN1 G.fineN2) (κmin U ε : ℝ) {Nsteps : ℕ}
    (D : FrontLayerDecomp G Nsteps) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (Sw_H : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2) : ℝ :=
  thm43EpsConst G F D.ζh * U * ε + thm43CoarseConst G F D.ζh *
      (G.coarseMeshSize / Real.sqrt (thm43SpectralGap G F K Jcount Sw_H)) *
      (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft +
    thm43DeltaConst G F κmin D.ζh U * Real.sqrt D.δh

private lemma thm43ForcingBound_def (G : NestedGrid2D) (F : TwoPhaseFluid)
    (K Ft : P0Space G.fineN1 G.fineN2) (κmin U ε : ℝ) {Nsteps : ℕ}
    (D : FrontLayerDecomp G Nsteps) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
    (Sw_H : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2) :
    thm43ForcingBound G F K Ft κmin U ε D Jcount Sw_H = thm43EpsConst G F D.ζh * U * ε +
      thm43CoarseConst G F D.ζh *
          (G.coarseMeshSize / Real.sqrt (thm43SpectralGap G F K Jcount Sw_H)) *
          (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft +
      thm43DeltaConst G F κmin D.ζh U * Real.sqrt D.δh := rfl

private lemma repaired_theorem43_full_of_smooth (G : NestedGrid2D) {Nsteps : ℕ}
    (D : FrontLayerDecomp G Nsteps) {Sw_h Sw_H : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2}
    (hSw_h : ∀ k : Fin (Nsteps + 1), ∀ i j, Sw_h k i j ∈ Set.Icc (0 : ℝ) 1)
    (hSw_H : ∀ k : Fin (Nsteps + 1), ∀ i j, Sw_H k i j ∈ Set.Icc (0 : ℝ) 1)
    (n : Fin (Nsteps + 1)) {R : ℝ}
    (hs : l2PressureNormOn G (D.smoothCells n) (Sw_h n - Sw_H n) ≤ R) :
    l2PressureNormOn G (D.smoothCells n) (Sw_h n - Sw_H n) ≤ R ∧
      l2PressureNormOn G G.fullCells (Sw_h n - Sw_H n) ≤ R + Real.sqrt D.δh := by
  have hsplit := l2PressureNormOn_fullCells_le_smooth_add_sqrt_area G (D.smoothCells n)
    (hSw_h n) (hSw_H n) ((frontAreaBound_eq G _).symm.trans_le (D.front_area_le n))
  exact ⟨hs, by linarith⟩

/-! ### 3. Repaired Theorem 4.3 (`repaired_theorem43`, `repaired_theorem43_pos`) -/

section Theorem43

variable (G : NestedGrid2D) (F : TwoPhaseFluid) (K : P0Space G.fineN1 G.fineN2)
  (uDir : RT0Space G.fineN1 G.fineN2) (Fw Ft : P0Space G.fineN1 G.fineN2)
  (Δt κmin κmax U ε : ℝ) {Nsteps : ℕ} (ℓ : ℕ) (D : FrontLayerDecomp G Nsteps)
  (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
  (Sw_h Sw_H : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2)
  (uh utH : Fin (Nsteps + 1) → RT0Space G.fineN1 G.fineN2)
  (pw pwH : Fin (Nsteps + 1) → P0Space G.fineN1 G.fineN2) (updIdx : ℕ → ℕ)
  (ums : ℕ → RT0Space G.fineN1 G.fineN2) (pms : ℕ → P0Space G.fineN1 G.fineN2)
  (A : ℕ → Finset (Fin G.coarseN1 × Fin G.coarseN2))
  (hK : ∀ i j, 0 < K i j) (hΔt : 0 ≤ Δt) (hκmin_pos : 0 < κmin) (hκmax_pos : 0 < κmax)
  (hℓ : 1 ≤ ℓ) (hJ : ∀ I J, 1 ≤ Jcount I J) (hupd : ∀ k : Fin (Nsteps + 1), updIdx k.1 ≤ k.1)
  (hinf : ∀ k : Fin (Nsteps + 1), oversamplingDecayFactor G (spectralGap G (effPerm G F K (Sw_H k))
      (auxWeight G (effPerm G F K (Sw_H k))) Jcount) ℓ * (2 * Real.sqrt κmax *
      oversamplingAuxScale G κmin κmax (spectralGap G (effPerm G F K (Sw_H k))
      (auxWeight G (effPerm G F K (Sw_H k))) Jcount) / (G.coarseMinWidth * Real.sqrt κmin)) ≤
    1 / 2)
  (hloc : ∀ k : Fin (Nsteps + 1), oversamplingDecayFactor G (spectralGap G (effPerm G F K (Sw_H k))
      (auxWeight G (effPerm G F K (Sw_H k))) Jcount) ℓ * oversamplingLocScale G κmin κmax
      (spectralGap G (effPerm G F K (Sw_H k)) (auxWeight G (effPerm G F K (Sw_H k))) Jcount) ≤
    G.coarseMeshSize / Real.sqrt (2 * spectralGap G (effPerm G F K (Sw_H k))
      (auxWeight G (effPerm G F K (Sw_H k))) Jcount))
  (hFt : rectIntegral G G.fullRect Ft = 0) (hinit : Sw_h 0 = Sw_H 0)
  (hSw_h : ∀ k : Fin (Nsteps + 1), ∀ i j, Sw_h k i j ∈ Set.Icc (0 : ℝ) 1)
  (hSw_H : ∀ k : Fin (Nsteps + 1), ∀ i j, Sw_H k i j ∈ Set.Icc (0 : ℝ) 1)
  (hκmin_h : ∀ k : Fin (Nsteps + 1), ∀ i j, κmin ≤ effPerm G F K (Sw_h k) i j)
  (hκ_H : ∀ k : Fin (Nsteps + 1), ∀ i j,
    κmin ≤ effPerm G F K (Sw_H k) i j ∧ effPerm G F K (Sw_H k) i j ≤ κmax)
  (hfine : ∀ k : Fin (Nsteps + 1),
    IsFineZeroCapSolution G (effPerm G F K (Sw_h k)) Ft (uh k) (pw k))
  (hsol : ∀ k : Fin (Nsteps + 1),
    IsMixedCemGalerkinSol G (oversampledCemSubmodule G ℓ
        (effPerm G F K (Sw_H ⟨updIdx k.1, Nat.lt_of_le_of_lt (hupd k) k.isLt⟩))
        (auxWeight G (effPerm G F K (Sw_H ⟨updIdx k.1, Nat.lt_of_le_of_lt (hupd k) k.isLt⟩)))
        Jcount)
      (effPerm G F K (Sw_H ⟨updIdx k.1, Nat.lt_of_le_of_lt (hupd k) k.isLt⟩))
      (auxWeight G (effPerm G F K (Sw_H ⟨updIdx k.1, Nat.lt_of_le_of_lt (hupd k) k.isLt⟩)))
      Jcount Ft (ums (updIdx k.1)) (pms (updIdx k.1)))
  (hmark : ∀ k : Fin (Nsteps + 1), markedCoarseSet G F (fun _ ↦ uDir)
    (Sw_H ⟨updIdx k.1, Nat.lt_of_le_of_lt (hupd k) k.isLt⟩) Ft (ums (updIdx k.1)) ⊆ A (updIdx k.1))
  (hA_sub : ∀ k : Fin (Nsteps + 1), A (updIdx k.1) ⊆ A k.1)
  (henr : ∀ k : Fin (Nsteps + 1),
    IsEnrichedMultiscaleSolution G (enrichedVelSubmodule G (oversampledCemSubmodule G ℓ
        (effPerm G F K (Sw_H ⟨updIdx k.1, Nat.lt_of_le_of_lt (hupd k) k.isLt⟩))
        (auxWeight G (effPerm G F K (Sw_H ⟨updIdx k.1, Nat.lt_of_le_of_lt (hupd k) k.isLt⟩)))
        Jcount) (A k.1))
      (effPerm G F K (Sw_H k)) Ft (utH k) (pwH k))
  (htol : ∀ k : Fin (Nsteps + 1), adaptiveIndicator G
    (effPerm G F K (Sw_H ⟨updIdx k.1, Nat.lt_of_le_of_lt (hupd k) k.isLt⟩))
    (effPerm G F K (Sw_H k)) ≤ ε)
  (hU : ∀ k : Fin (Nsteps + 1), linfVelNorm G (uh k) ≤ U)
  (hcfl : ∀ n : Fin Nsteps, UpwindCFLCondition G F Δt (uh n.castSucc))
  (hdir : ∀ n : Fin Nsteps, SameUpwindDirection G (uh n.castSucc) (utH n.castSucc))
  (hclosed_h : ∀ n : Fin Nsteps,
    UpwindStencilClosed G (uh n.castSucc) (D.smoothCells n.castSucc) (D.smoothCells n.succ))
  (hclosed_H : ∀ n : Fin Nsteps,
    UpwindStencilClosed G (utH n.castSucc) (D.smoothCells n.castSucc) (D.smoothCells n.succ))
  (hjump : ∀ n : Fin Nsteps,
    HasSmoothJumpModulus G (effPerm G F K (Sw_h n.castSucc)) (effPerm G F K (Sw_H n.castSucc))
      (Sw_h n.castSucc) (Sw_H n.castSucc) (D.smoothCells n.castSucc) D.ζh)
  (hSw_h_step : ∀ n : Fin Nsteps,
    Sw_h n.succ = upwindUpdateOp G F Δt Fw (uh n.castSucc) (Sw_h n.castSucc))
  (hSw_H_step : ∀ n : Fin Nsteps,
    Sw_H n.succ = upwindUpdateOp G F Δt Fw (utH n.castSucc) (Sw_H n.castSucc))

include hK hΔt hκmin_pos hκmax_pos hℓ hJ hupd hinf hloc hFt hinit hSw_h hSw_H hκmin_h hκ_H hfine
  hsol hmark hA_sub henr htol hU hcfl hdir hclosed_h hclosed_H hjump hSw_h_step hSw_H_step

omit Fw Δt hΔt hinit hcfl hdir hclosed_h hclosed_H hjump hSw_h_step hSw_H_step in
private lemma smooth_step_vel_bound (n : Fin Nsteps) :
    darcyNormOn G G.fullCells (effPerm G F K (Sw_H n.castSucc)) (uh n.castSucc - utH n.castSucc) ≤
      thm42AdaptiveConst F * U * ε + thm42CoarseConst F *
        (G.coarseMeshSize / Real.sqrt (thm43SpectralGap G F K Jcount Sw_H)) *
        (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft +
      thm42SatConst F * (Real.sqrt κmin)⁻¹ * U *
        (l2PressureNormOn G (D.smoothCells n.castSucc) (Sw_h n.castSucc - Sw_H n.castSucc) +
          l2PressureNormOn G (D.smoothCells
            ⟨updIdx n.castSucc.1, Nat.lt_of_le_of_lt (hupd n.castSucc) n.castSucc.isLt⟩)
            (Sw_h ⟨updIdx n.castSucc.1, Nat.lt_of_le_of_lt (hupd n.castSucc) n.castSucc.isLt⟩ -
              Sw_H ⟨updIdx n.castSucc.1, Nat.lt_of_le_of_lt (hupd n.castSucc) n.castSucc.isLt⟩) +
          2 * Real.sqrt D.δh) := by
  let n₀ := n.castSucc
  let iFin : Fin (Nsteps + 1) := ⟨updIdx n₀.1, Nat.lt_of_le_of_lt (hupd n₀) n₀.isLt⟩
  have hU_nn := (linfVelNorm_nonneg G (uh 0)).trans (hU 0)
  have hΛ_pos := thm43SpectralGap_pos G F hK hJ Sw_H
  have hvel := repaired_theorem42_of_tol hℓ F uDir hK hκmin_pos
    (fun p _ ↦ (hκ_H iFin p.1 p.2).1) hκmax_pos (fun p _ ↦ (hκ_H iFin p.1 p.2).2)
    hJ (hinf iFin) (hloc iFin) hFt (hSw_h iFin) (hSw_H iFin) (hfine iFin) (hsol n₀)
    (hmark n₀) (hU iFin) (hκmin_h iFin) (hκmin_h n₀) (fun i j ↦ (hκ_H n₀ i j).1)
    (hSw_h n₀) (hSw_H n₀) (hfine n₀) (hA_sub n₀) (henr n₀) (hU n₀) (htol n₀)
  have hH_div := div_le_div_of_nonneg_left G.coarseMeshSize_pos.le (Real.sqrt_pos.mpr hΛ_pos)
    (Real.sqrt_le_sqrt (thm43SpectralGap_le G F K Jcount Sw_H iFin))
  have hcoarse_term : thm42CoarseConst F * (G.coarseMeshSize / Real.sqrt (spectralGap G
      (effPerm G F K (Sw_H iFin)) (auxWeight G (effPerm G F K (Sw_H iFin))) Jcount)) *
      κInvL2Norm G (effPerm G F K (Sw_H iFin)) Ft ≤
      thm42CoarseConst F * (G.coarseMeshSize / Real.sqrt (thm43SpectralGap G F K Jcount Sw_H)) *
        (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft := by
    have hm := mul_le_mul (mul_le_mul_of_nonneg_left hH_div (thm42CoarseConst_nonneg F))
      (κInvL2Norm_le_inv_sqrt_mul_l2 hκmin_pos (fun p _ ↦ (hκ_H iFin p.1 p.2).1) Ft)
      (κInvL2Norm_nonneg _ _ _) (mul_nonneg (thm42CoarseConst_nonneg F)
        (div_nonneg G.coarseMeshSize_pos.le (Real.sqrt_nonneg _)))
    linarith
  have hsplit_n := l2PressureNormOn_fullCells_le_smooth_add_sqrt_area G (D.smoothCells n₀)
    (hSw_h n₀) (hSw_H n₀) ((frontAreaBound_eq G _).symm.trans_le (D.front_area_le n₀))
  have hsplit_i := l2PressureNormOn_fullCells_le_smooth_add_sqrt_area G (D.smoothCells iFin)
    (hSw_h iFin) (hSw_H iFin) ((frontAreaBound_eq G _).symm.trans_le (D.front_area_le iFin))
  have hsat_nn := mul_nonneg (mul_nonneg (thm42SatConst_nonneg F)
    (inv_nonneg.mpr (Real.sqrt_nonneg κmin))) hU_nn
  linarith [mul_le_mul_of_nonneg_left (add_le_add hsplit_n hsplit_i) hsat_nn]

private lemma smooth_step_gronwall_hyp :
    let E : ℕ → ℝ := fun k ↦ if hk : k < Nsteps + 1 then
      l2PressureNormOn G (D.smoothCells ⟨k, hk⟩) (Sw_h ⟨k, hk⟩ - Sw_H ⟨k, hk⟩) else 0
    let CstU := F.porosity⁻¹ * (F.lipFracFlow * linfPressNorm G Ft +
      2 * F.LdfW * D.ζh / (G.fineMinWidth * Real.sqrt κmin) * U)
    let C₂ := thm43VelConst G F D.ζh * thm42SatConst F * (Real.sqrt κmin)⁻¹ * U
    let C₁ := CstU + C₂; let B := thm43ForcingBound G F K Ft κmin U ε D Jcount Sw_H
    E 0 = 0 ∧ (∀ m ≤ Nsteps, 0 ≤ E m) ∧ (∀ n < Nsteps, updIdx n ≤ n) ∧ 0 ≤ C₁ ∧ 0 ≤ C₂ ∧
      0 ≤ B ∧ C₁ + C₂ = thm43StabConst G F κmin D.ζh U Ft ∧
      ∀ n < Nsteps, E (n + 1) ≤ (1 + C₁ * Δt) * E n + C₂ * Δt * E (updIdx n) + Δt * B := by
  intro E CstU C₂ C₁ B
  have hU_nn := (linfVelNorm_nonneg G (uh 0)).trans (hU 0)
  have hCstU_nn : 0 ≤ CstU := mul_nonneg (inv_nonneg.mpr F.porosity_pos.le) (add_nonneg
    (mul_nonneg F.lipFracFlow_nonneg (linfPressNorm_nonneg G Ft))
    (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg zero_le_two F.LdfW_nonneg) D.ζh_nonneg)
      (mul_pos G.fineMinWidth_pos (Real.sqrt_pos.mpr hκmin_pos)).le) hU_nn))
  have hC₂_nn : 0 ≤ C₂ := mul_nonneg (mul_nonneg (mul_nonneg
    (thm43VelConst_nonneg G F D.ζh_nonneg) (thm42SatConst_nonneg F))
    (inv_nonneg.mpr (Real.sqrt_nonneg _))) hU_nn
  have hB_nn : 0 ≤ B := by
    rw [show B = thm43ForcingBound G F K Ft κmin U ε D Jcount Sw_H from rfl, thm43ForcingBound_def]
    have h1 := mul_nonneg (mul_nonneg (thm43EpsConst_nonneg G F D.ζh_nonneg) hU_nn)
      ((adaptiveIndicator_nonneg G _ _).trans (htol 0))
    have h2 := mul_nonneg (mul_nonneg (mul_nonneg (thm43CoarseConst_nonneg G F D.ζh_nonneg)
      (div_nonneg G.coarseMeshSize_pos.le
        (Real.sqrt_nonneg (thm43SpectralGap G F K Jcount Sw_H))))
      (inv_nonneg.mpr (Real.sqrt_nonneg κmin))) (l2PressureNormOn_nonneg G G.fullCells Ft)
    have h3 := mul_nonneg (thm43DeltaConst_nonneg G F κmin D.ζh_nonneg hU_nn)
      (Real.sqrt_nonneg D.δh)
    linarith
  have hE0 : E 0 = 0 := by
    dsimp only [E]; rw [dite_eq_left_of_eq_true (eq_true (Nat.zero_lt_succ Nsteps))]
    change l2PressureNormOn G (D.smoothCells 0) (Sw_h 0 - Sw_H 0) = 0
    rw [hinit, sub_self, l2PressureNormOn_def, l2PressureFormOn_zero_left, Real.sqrt_zero]
  have hE_nn : ∀ m ≤ Nsteps, 0 ≤ E m := fun m hm ↦ by
    dsimp only [E]; rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_le hm))]
    exact l2PressureNormOn_nonneg _ _ _
  have hCsum : C₁ + C₂ = thm43StabConst G F κmin D.ζh U Ft := by
    rw [thm43StabConst_def, thm43DeltaConst_def]; dsimp only [C₁, CstU, C₂]; ring
  refine ⟨hE0, hE_nn, fun n hn ↦ hupd ⟨n, Nat.lt_succ_of_lt hn⟩, add_nonneg hCstU_nn hC₂_nn,
    hC₂_nn, hB_nn, hCsum, fun n hn ↦ ?_⟩
  let nFin : Fin Nsteps := ⟨n, hn⟩; let n₀ := nFin.castSucc; let n₁ := nFin.succ
  let iFin : Fin (Nsteps + 1) := ⟨updIdx n₀.1, Nat.lt_of_le_of_lt (hupd n₀) n₀.isLt⟩
  have hEn1 : E (n + 1) = l2PressureNormOn G (D.smoothCells n₁) (Sw_h n₁ - Sw_H n₁) := by
    dsimp only [E]; rw [dite_eq_left_of_eq_true (eq_true (Nat.succ_lt_succ hn))]; rfl
  have hEn0 : E n = l2PressureNormOn G (D.smoothCells n₀) (Sw_h n₀ - Sw_H n₀) := by
    dsimp only [E]; rw [dite_eq_left_of_eq_true (eq_true (Nat.lt_succ_of_lt hn))]; rfl
  have hEi : E (updIdx n) = l2PressureNormOn G (D.smoothCells iFin) (Sw_h iFin - Sw_H iFin) := by
    dsimp only [E]; have hi_lt : updIdx n < Nsteps + 1 := Nat.lt_of_le_of_lt (hupd n₀) n₀.isLt
    rw [dite_eq_left_of_eq_true (eq_true hi_lt)]; rfl
  have hfine_n0 := hfine n₀; have henr_n0 := henr n₀
  rw [isFineZeroCapSolution_iff] at hfine_n0; rw [isEnrichedMultiscaleSolution_iff] at henr_n0
  have hrec := frontLayerDecomp_step_recursion D nFin F hΔt hκmin_pos Fw Ft hfine_n0.1
    (divOp_eq_of_bFormOn_eq (uh n₀) Ft hfine_n0.2.2.2)
    (divOp_eq_of_bFormOn_eq (utH n₀) Ft henr_n0.2.2.2) (hcfl nFin) (hdir nFin)
    (hSw_h n₀) (hSw_H n₀) (hκmin_h n₀) (fun i j ↦ (hκ_H n₀ i j).1) (hclosed_h nFin).1
    (hclosed_h nFin).2 (hclosed_H nFin).2 (hjump nFin)
  rw [← hSw_h_step nFin, ← hSw_H_step nFin, ← hEn1, ← hEn0] at hrec
  have hst_mul : (1 + smoothStabConst G F κmin D.ζh Ft (uh n₀) * Δt) * E n ≤
      (1 + CstU * Δt) * E n := mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (smoothStabConst_le_of_bounds G F hκmin_pos D.ζh_nonneg
      (le_refl (linfPressNorm G Ft)) (hU n₀)) hΔt)) (hE_nn n (Nat.le_of_lt hn))
  have hvel_le := smooth_step_vel_bound G F K uDir Ft κmin κmax U ε ℓ D Jcount Sw_h Sw_H
    uh utH pw pwH updIdx ums pms A hK hκmin_pos hκmax_pos hℓ hJ hupd hinf hloc hFt hSw_h hSw_H
    hκmin_h hκ_H hfine hsol hmark hA_sub henr htol hU nFin
  change darcyNormOn G G.fullCells (effPerm G F K (Sw_H n₀)) (uh n₀ - utH n₀) ≤ _ at hvel_le
  rw [← hEn0, ← hEi] at hvel_le
  have hmul_vel := mul_le_mul_of_nonneg_left hvel_le
    (mul_nonneg (smoothVelConst_nonneg G F D.ζh_nonneg) hΔt)
  have halg : smoothVelConst G F D.ζh * Δt * (thm42AdaptiveConst F * U * ε +
        thm42CoarseConst F * (G.coarseMeshSize / Real.sqrt (thm43SpectralGap G F K Jcount Sw_H)) *
          (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft +
        thm42SatConst F * (Real.sqrt κmin)⁻¹ * U * (E n + E (updIdx n) + 2 * Real.sqrt D.δh)) =
      C₂ * Δt * E n + C₂ * Δt * E (updIdx n) + Δt * B := by
    dsimp only [B, C₂]; rw [thm43ForcingBound_def, thm43EpsConst_def, thm43CoarseConst_def,
      thm43DeltaConst_def, thm43VelConst_def]; ring
  have hC1_split : (1 + C₁ * Δt) * E n = (1 + CstU * Δt) * E n + C₂ * Δt * E n := by
    dsimp only [C₁]; ring
  rw [halg] at hmul_vel; linarith

/-- **Repaired Theorem 4.3** (general `0 ≤ C₁'` form): smooth-region and full-domain $L^2(\Omega)$
saturation error bounds including the outer front-layer contribution $+\delta_h^{1/2}$. -/
theorem repaired_theorem43 (n : Fin (Nsteps + 1)) :
    let C₁' := thm43StabConst G F κmin D.ζh U Ft; let Λ := thm43SpectralGap G F K Jcount Sw_H
    let B := thm43EpsConst G F D.ζh * U * ε + thm43CoarseConst G F D.ζh *
        (G.coarseMeshSize / Real.sqrt Λ) * (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft +
      thm43DeltaConst G F κmin D.ζh U * Real.sqrt D.δh
    l2PressureNormOn G (D.smoothCells n) (Sw_h n - Sw_H n) ≤
        (n.1 * Δt) * Real.exp (C₁' * (n.1 * Δt)) * B ∧
      l2PressureNormOn G G.fullCells (Sw_h n - Sw_H n) ≤
        (n.1 * Δt) * Real.exp (C₁' * (n.1 * Δt)) * B + Real.sqrt D.δh := by
  obtain ⟨hE0, hE_nn, hupd_nat, hC₁_nn, hC₂_nn, hB_nn, hCsum, hstep⟩ :=
    smooth_step_gronwall_hyp G F K uDir Fw Ft Δt κmin κmax U ε ℓ D Jcount Sw_h Sw_H uh utH pw
      pwH updIdx ums pms A hK hΔt hκmin_pos hκmax_pos hℓ hJ hupd hinf hloc hFt hinit hSw_h hSw_H
      hκmin_h hκ_H hfine hsol hmark hA_sub henr htol hU hcfl hdir hclosed_h hclosed_H hjump
      hSw_h_step hSw_H_step
  have hgron := runningMax_discrete_gronwall_exp hE0 hE_nn hupd_nat hΔt hC₁_nn hC₂_nn hB_nn hstep
    n.1 (Nat.lt_succ_iff.mp n.isLt)
  rw [hCsum, thm43ForcingBound_def] at hgron
  refine repaired_theorem43_full_of_smooth G D hSw_h hSw_H n ?_
  simpa only [n.isLt, ↓reduceDIte, Fin.eta] using hgron

/-- **Repaired Theorem 4.3** (`0 < C₁'` exponential-factor form `(4.38)`): smooth-region and
full-domain $L^2(\Omega)$ saturation error bounds with factor $(e^{C_1' t_n} - 1)/C_1'$. -/
theorem repaired_theorem43_pos
    (hC₁_pos : 0 < thm43StabConst G F κmin D.ζh U Ft) (n : Fin (Nsteps + 1)) :
    let C₁' := thm43StabConst G F κmin D.ζh U Ft; let Λ := thm43SpectralGap G F K Jcount Sw_H
    let B := thm43EpsConst G F D.ζh * U * ε + thm43CoarseConst G F D.ζh *
        (G.coarseMeshSize / Real.sqrt Λ) * (Real.sqrt κmin)⁻¹ * l2PressureNormOn G G.fullCells Ft +
      thm43DeltaConst G F κmin D.ζh U * Real.sqrt D.δh
    l2PressureNormOn G (D.smoothCells n) (Sw_h n - Sw_H n) ≤
        ((Real.exp (C₁' * (n.1 * Δt)) - 1) / C₁') * B ∧
      l2PressureNormOn G G.fullCells (Sw_h n - Sw_H n) ≤
        ((Real.exp (C₁' * (n.1 * Δt)) - 1) / C₁') * B + Real.sqrt D.δh := by
  obtain ⟨hE0, hE_nn, hupd_nat, hC₁_nn, hC₂_nn, hB_nn, hCsum, hstep⟩ :=
    smooth_step_gronwall_hyp G F K uDir Fw Ft Δt κmin κmax U ε ℓ D Jcount Sw_h Sw_H uh utH pw
      pwH updIdx ums pms A hK hΔt hκmin_pos hκmax_pos hℓ hJ hupd hinf hloc hFt hinit hSw_h hSw_H
      hκmin_h hκ_H hfine hsol hmark hA_sub henr htol hU hcfl hdir hclosed_h hclosed_H hjump
      hSw_h_step hSw_H_step
  have hgron := runningMax_discrete_gronwall_exp_pos hE0 hE_nn hupd_nat hΔt hC₁_nn hC₂_nn hB_nn
    (lt_of_lt_of_eq hC₁_pos hCsum.symm) hstep n.1 (Nat.lt_succ_iff.mp n.isLt)
  rw [hCsum, thm43ForcingBound_def] at hgron
  refine repaired_theorem43_full_of_smooth G D hSw_h hSw_H n ?_
  simpa only [n.isLt, ↓reduceDIte, Fin.eta] using hgron

end Theorem43

/-! ### 4. Unconditional Non-Vacuity Witness for `repaired_theorem43_pos` -/

private def witnessGrid : NestedGrid2D :=
  { coarseN1 := 2, coarseN1_pos := by decide, coarseN2 := 2, coarseN2_pos := by decide
    subN1 := 2, subN1_pos := by decide, subN2 := 2, subN2_pos := by decide
    fineWidth1 := fun _ ↦ (1 / 4 : ℝ), fineWidth1_pos := fun _ ↦ by norm_num
    fineWidth2 := fun _ ↦ (1 / 4 : ℝ), fineWidth2_pos := fun _ ↦ by norm_num
    isDirichlet := fun _ _ ↦ false }

private def witnessPerm : PermeabilityField witnessGrid :=
  { K := fun i _ ↦ if i.1 < 2 then 1 else 100, Kmin := 1, Kmax := 100, Kmin_pos := by norm_num
    Kmin_le := fun i _ ↦ by split_ifs <;> norm_num, le_Kmax := fun i _ ↦ by split_ifs <;> norm_num }

/-- **Unconditional non-vacuity witness** for `repaired_theorem43_pos` on a $2 \times 2$ coarse
($4 \times 4$ fine) heterogeneous grid with `sec5HoteitFluid`, `Nsteps = 1`, `Δt > 0`, `D.δh > 0`,
and `C₁' > 0`. -/
theorem repaired_theorem43_nonvacuous_witness :
    ∃ (G : NestedGrid2D) (F : TwoPhaseFluid) (P : PermeabilityField G)
      (Fw Ft : P0Space G.fineN1 G.fineN2) (Δt κmin κmax U ε : ℝ) (ℓ : ℕ)
      (D : FrontLayerDecomp G 1) (Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ)
      (Sw_h Sw_H : Fin 2 → P0Space G.fineN1 G.fineN2)
      (uh utH : Fin 2 → RT0Space G.fineN1 G.fineN2),
      0 < Δt ∧ 0 < κmin ∧ κmin < κmax ∧ 1 ≤ ℓ ∧ 0 < D.δh ∧ 0 < thm43StabConst G F κmin D.ζh U Ft ∧
        (∀ n : Fin 1,
          Sw_h n.succ = upwindUpdateOp G F Δt Fw (uh n.castSucc) (Sw_h n.castSucc) ∧
            Sw_H n.succ = upwindUpdateOp G F Δt Fw (utH n.castSucc) (Sw_H n.castSucc)) ∧
        ∀ n : Fin 2,
          let C₁' := thm43StabConst G F κmin D.ζh U Ft
          let Λ := thm43SpectralGap G F P.K Jcount Sw_H
          let B := thm43EpsConst G F D.ζh * U * ε + thm43CoarseConst G F D.ζh *
              (G.coarseMeshSize / Real.sqrt Λ) * (Real.sqrt κmin)⁻¹ *
              l2PressureNormOn G G.fullCells Ft +
            thm43DeltaConst G F κmin D.ζh U * Real.sqrt D.δh
          l2PressureNormOn G (D.smoothCells n) (Sw_h n - Sw_H n) ≤
              ((Real.exp (C₁' * (n.1 * Δt)) - 1) / C₁') * B ∧
            l2PressureNormOn G G.fullCells (Sw_h n - Sw_H n) ≤
              ((Real.exp (C₁' * (n.1 * Δt)) - 1) / C₁') * B + Real.sqrt D.δh := by
  let G := witnessGrid; let F := sec5HoteitFluid; let P := witnessPerm
  let κmin := F.mobMin * P.Kmin; let κmax := F.mobMax * P.Kmax
  have hκmin_pos := mul_pos F.mobMin_pos P.Kmin_pos
  have hκmax_pos := mul_pos F.mobMax_pos P.Kmax_pos
  let S₀ : P0Space G.fineN1 G.fineN2 := fun _ _ ↦ (1 / 2 : ℝ)
  have hS₀ : ∀ i j, S₀ i j ∈ Set.Icc (0 : ℝ) 1 := fun _ _ ↦ ⟨by norm_num, by norm_num⟩
  let κ₀ := effPerm G F P.K S₀; have hκ₀_pos := effPerm_pos F P.K_pos S₀
  let Jcount : Fin G.coarseN1 → Fin G.coarseN2 → ℕ := fun _ _ ↦ 1
  obtain ⟨ℓ, hℓ, hℓ_bound⟩ := exists_oversamplingLevel G hκmin_pos hκmax_pos
    (spectralGap_pos hκ₀_pos (auxWeight_pos G hκ₀_pos) fun _ _ ↦ le_rfl)
  let D : FrontLayerDecomp G 1 :=
    { smoothCells := fun _ ↦ G.fullCells, δh := max 1 (frontAreaBound G ∅), ζh := 1
      δh_nonneg := zero_le_one.trans (le_max_left _ _), ζh_nonneg := zero_le_one
      front_area_le := fun _ ↦ by rw [sdiff_self]; exact le_max_right _ _ }
  let Sw_h : Fin 2 → P0Space G.fineN1 G.fineN2 := fun _ ↦ S₀
  let Sw_H : Fin 2 → P0Space G.fineN1 G.fineN2 := fun _ ↦ S₀
  let zVel : Fin 2 → RT0Space G.fineN1 G.fineN2 := fun _ ↦ 0
  let zP0 : Fin 2 → P0Space G.fineN1 G.fineN2 := fun _ ↦ 0
  have hFt : rectIntegral G G.fullRect 0 = 0 := by simp [rectIntegral_def]
  have hfine : ∀ k : Fin 2, IsFineZeroCapSolution G κ₀ 0 (zVel k) (zP0 k) := fun k ↦ by
    rw [isFineZeroCapSolution_iff]
    exact ⟨Submodule.zero_mem _, hFt, fun v _ ↦ by simp [zVel, zP0], fun q ↦ by simp [zVel]⟩
  have hsol : ∀ k : Fin 2, IsMixedCemGalerkinSol G (oversampledCemSubmodule G ℓ κ₀
      (auxWeight G κ₀) Jcount) κ₀ (auxWeight G κ₀) Jcount 0 (0 : RT0Space G.fineN1 G.fineN2) 0 :=
    fun k ↦ by rw [isMixedCemGalerkinSol_iff]; exact ⟨Submodule.zero_mem _, Submodule.zero_mem _,
      hFt, fun v _ ↦ by simp, fun r _ ↦ by simp⟩
  have hmark : ∀ k : Fin 2, markedCoarseSet G F (fun _ ↦ (0 : RT0Space G.fineN1 G.fineN2))
      S₀ 0 0 ⊆ (∅ : Finset (Fin G.coarseN1 × Fin G.coarseN2)) := fun k K hK ↦ by
    rw [markedCoarseSet_const_phase_eq] at hK; rcases hK with ⟨p, _, hp⟩
    simp [localResidualField_apply] at hp
  have henr : ∀ k : Fin 2, IsEnrichedMultiscaleSolution G (enrichedVelSubmodule G
      (oversampledCemSubmodule G ℓ κ₀ (auxWeight G κ₀) Jcount) ∅) κ₀ 0 (zVel k) (zP0 k) :=
    fun k ↦ by rw [isEnrichedMultiscaleSolution_iff]; exact ⟨Submodule.zero_mem _, hFt,
      fun w _ ↦ by simp [zVel, zP0], fun q ↦ by simp [zVel]⟩
  have hstep_h : ∀ n : Fin 1,
      Sw_h n.succ = upwindUpdateOp G F (1 / 10 : ℝ) 0 (zVel n.castSucc) (Sw_h n.castSucc) :=
    fun n ↦ by funext i j; simp [Sw_h, zVel, upwindUpdateOp_apply]
  have hC1_pos := thm43StabConst_pos G F hκmin_pos zero_lt_one zero_lt_one 0
  have hmain := repaired_theorem43_pos G F P.K (0 : RT0Space G.fineN1 G.fineN2) 0 0 (1 / 10 : ℝ)
    κmin κmax 1 1 ℓ D Jcount Sw_h Sw_H zVel zVel zP0 zP0 (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0)
    (fun _ ↦ ∅) P.K_pos (by norm_num) hκmin_pos hκmax_pos hℓ (fun _ _ ↦ le_rfl)
    (fun k ↦ Nat.zero_le k.1) (fun k ↦ (hℓ_bound ℓ le_rfl).1) (fun k ↦ (hℓ_bound ℓ le_rfl).2)
    hFt rfl (fun _ ↦ hS₀) (fun _ ↦ hS₀) (fun _ i j ↦ (effPerm_bounds G F P hS₀ i j).1)
    (fun _ i j ↦ effPerm_bounds G F P hS₀ i j) hfine hsol hmark (fun _ ↦ Finset.Subset.rfl)
    henr (fun _ ↦ by simp [Sw_H]) (fun _ ↦ by simp [zVel])
    (fun n ↦ by rw [upwindCFLCondition_iff]; intro i j; simp [zVel])
    (fun n ↦ by rw [SameUpwindDirection_def]; intro i j d; simp [zVel])
    (fun n ↦ ⟨by simp [D], fun p _ d hlt ↦ by simp [zVel] at hlt⟩)
    (fun n ↦ ⟨by simp [D], fun p _ d hlt ↦ by simp [zVel] at hlt⟩)
    (fun n i j _ d _ _ ↦ by simp [Sw_h, Sw_H, S₀, neighborVal_apply, D]) hstep_h hstep_h hC1_pos
  have hκmin_lt_κmax := mul_lt_mul' F.mobMin_le_mobMax
    (by change (1 : ℝ) < 100; norm_num : P.Kmin < P.Kmax) P.Kmin_pos.le F.mobMax_pos
  refine ⟨G, F, P, 0, 0, 1 / 10, κmin, κmax, 1, 1, ℓ, D, Jcount, Sw_h, Sw_H, zVel, zVel,
    by norm_num, hκmin_pos, hκmin_lt_κmax, hℓ, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    hC1_pos, fun n ↦ ⟨hstep_h n, hstep_h n⟩, hmain⟩

end Papers.arxiv_2607_15063
