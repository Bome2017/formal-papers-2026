module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mine Yurtoğlu, Dilara Yapışkan, Ebenezer
   Bonyah, Beyza Billur İskender Eroğlu, Derya Avcı, Delfim F. M. Torres, "Dynamic Analysis and
   Optimal Prevention Strategies for Monkeypox Spread Modeled via the Mittag--Leffler Kernel",
   arXiv:2602.13208 (v1), https://arxiv.org/abs/2602.13208, DOI:
   https://doi.org/10.3390/fractalfract10010044. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13208.EndemicStability
import PaperLib.Analysis.ODE.PlanarStability

/-!
# Rodent-Disease-Free Human-Only Boundary Endemic Equilibrium

Formalizes the rodent-disease-free human-only boundary endemic equilibrium $E_{*,h}$ ($\phi_r = 0$,
$S_{h*}, E_{h*}, I_{h*}, Q_{h*}, R_{h*}, S_{r*} > 0$, $E_{r*} = I_{r*} = 0$), proving existence,
Hurwitz stability, and nonlinear ABC local asymptotic stability whenever
$(\mu_h^\alpha / (\mu_h^\alpha + u_1)) R_0 > 1$ and $R_{0,r} < 1$ under standard Lean axioms,
including the Section 7 benchmark instantiation `section7Rates` at $\alpha = 9/10$ and $u = 0$.

## Main declarations

- `Papers.«arxiv-2602.13208».humanEndemicDenom`,
  `Papers.«arxiv-2602.13208».humanEndemicForce`,
  `Papers.«arxiv-2602.13208».humanEndemicPoint`:
  human-only boundary endemic force of infection and equilibrium $E_{*,h}$.
- `Papers.«arxiv-2602.13208».controlledDrift_humanEndemicPoint`,
  `Papers.«arxiv-2602.13208».exists_human_only_endemic_locallyAsymptoticallyStable`,
  `Papers.«arxiv-2602.13208».section7Rates_human_only_endemic_stable`:
  existence, human positivity, Hurwitz stability, and nonlinear ABC stability of $E_{*,h}$.

## Source correspondence

* `Monkeypox-Spread-Control-preprint.tex`, Section 5.3
  (Theorem 7, lines 1366–1438) and Section 7 parameters (lines 1790–1794).
-/

public section

namespace Papers.arxiv_2602_13208

open Filter MeasureTheory Polynomial Set
open scoped NNReal Topology

private lemma isHurwitzStable_linear_factor {c : ℝ} (hc : 0 < c) :
    ∀ z : ℂ, aeval z (X + C c) = 0 → z.re < 0 := by
  intro z hz
  simp only [map_add, aeval_X, aeval_C] at hz
  rw [eq_neg_of_add_eq_zero_left hz]
  simpa using hc

private lemma isHurwitzStable_mul_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) (P Q : ℝ[X]) (hchar : M.charpoly = P * Q) :
    M.IsHurwitzStable ↔
      (∀ z : ℂ, aeval z P = 0 → z.re < 0) ∧ (∀ z : ℂ, aeval z Q = 0 → z.re < 0) := by
  rw [Matrix.isHurwitzStable_iff]
  simp only [hchar, map_mul, mul_eq_zero]
  exact ⟨fun h ↦ ⟨fun z hz ↦ h z (Or.inl hz), fun z hz ↦ h z (Or.inr hz)⟩,
    fun ⟨hP, hQ⟩ z hz ↦ hz.elim (hP z) (hQ z)⟩

private lemma isLocallyAsymptoticallyStableABC_of_AB {α B : ℝ}
    {F : EuclideanSpace ℝ (Fin 8) → EuclideanSpace ℝ (Fin 8)}
    {xStar : EuclideanSpace ℝ (Fin 8)}
    (h : MeasureTheory.IsLocallyAsymptoticallyStableAB α B F xStar) :
    IsLocallyAsymptoticallyStableABC α B F xStar := by
  have heq : ∀ x₀ x,
      MeasureTheory.IsABVolterraGlobalSolution α B F x₀ x ↔
        IsGlobalABVolterraSolution α B F x₀ x := fun x₀ x ↦ by
    rw [MeasureTheory.isABVolterraGlobalSolution_iff, isGlobalABVolterraSolution_iff]
  rw [MeasureTheory.isLocallyAsymptoticallyStableAB_iff] at h
  rw [isLocallyAsymptoticallyStableABC_iff]
  simpa only [heq] using h

/-- Denominator coefficient for the rodent-disease-free human-only boundary endemic force of
infection. -/
noncomputable def humanEndemicDenom (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  p.α1 ^ α * ((p.μh ^ α + p.γ ^ α + u 1) * k3 p α + u 2 * (p.τ ^ α + p.μh ^ α)) +
    p.α2 ^ α * k2 p α u * (p.τ ^ α + p.μh ^ α) + p.μh ^ α * k2 p α u * k3 p α

/-- Strict positivity of `humanEndemicDenom` for positive rates and nonnegative controls. -/
theorem humanEndemicDenom_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ}
    (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2) : 0 < humanEndemicDenom p α u := by
  have hk2 := k2_pos hp α hu1 hu2; have hk3 := k3_pos hp α
  have hα1 := hp.α1_rpow_pos α; have hα2 := hp.α2_rpow_pos α
  have hμh := hp.μh_rpow_pos α; have hτ := hp.τ_rpow_pos α; have hγ := hp.γ_rpow_pos α
  dsimp only [humanEndemicDenom]; positivity

/-- Human-only boundary endemic force of infection $\phi_{h,*}$ when $\phi_r = 0$. -/
noncomputable def humanEndemicForce (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) : ℝ :=
  (p.μh ^ α * p.β2 ^ α * k3 p α * p.α1 ^ α -
      k1 p α * k2 p α u * k3 p α * (p.μh ^ α + u 0)) /
    humanEndemicDenom p α u

/-- Strict positivity of `humanEndemicForce` whenever the effective human reproduction number
$(\mu_h^\alpha / (\mu_h^\alpha + u_1)) R_0 > 1$. -/
theorem humanEndemicForce_pos {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ) {u : Fin 3 → ℝ}
    (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    (hR0 : 1 < (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u) :
    0 < humanEndemicForce p α u := by
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2; have hk3 := k3_pos hp α
  have hμh := hp.μh_rpow_pos α
  have hμhu : 0 < p.μh ^ α + u 0 := add_pos_of_pos_of_nonneg hμh hu0
  have hden : 0 < humanEndemicDenom p α u := humanEndemicDenom_pos hp α hu1 hu2
  have hR0_mul : k1 p α * k2 p α u * (p.μh ^ α + u 0) < p.μh ^ α * p.α1 ^ α * p.β2 ^ α := by
    rw [R0_apply] at hR0
    have hprod : 0 < (p.μh ^ α + u 0) * (k1 p α * k2 p α u) := mul_pos hμhu (mul_pos hk1 hk2)
    have hdiv := (one_lt_div hprod).mp (by
      calc 1 < (p.μh ^ α / (p.μh ^ α + u 0)) * (p.α1 ^ α * p.β2 ^ α / (k1 p α * k2 p α u)) := hR0
        _ = (p.μh ^ α * p.α1 ^ α * p.β2 ^ α) / ((p.μh ^ α + u 0) * (k1 p α * k2 p α u)) := by
            rw [div_mul_div_comm]; ring)
    linarith
  have hnum : 0 < p.μh ^ α * p.β2 ^ α * k3 p α * p.α1 ^ α -
      k1 p α * k2 p α u * k3 p α * (p.μh ^ α + u 0) := by
    have hfac : p.μh ^ α * p.β2 ^ α * k3 p α * p.α1 ^ α -
          k1 p α * k2 p α u * k3 p α * (p.μh ^ α + u 0) =
        k3 p α * (p.μh ^ α * p.α1 ^ α * p.β2 ^ α - k1 p α * k2 p α u * (p.μh ^ α + u 0)) := by
      ring
    rw [hfac]
    exact mul_pos hk3 (sub_pos.mpr hR0_mul)
  exact div_pos hnum hden

/-- Rodent-disease-free human-only boundary endemic equilibrium $E_{*,h}$ with
$S_{h*}, E_{h*}, I_{h*}, Q_{h*}, R_{h*}, S_{r*} > 0$ and $E_{r*} = I_{r*} = 0$. -/
noncomputable def humanEndemicPoint (p : MonkeypoxRates) (α : ℝ) (u : Fin 3 → ℝ) :
    EuclideanSpace ℝ (Fin 8) :=
  repairedEndemicPoint p α u (humanEndemicForce p α u) 0

/-- Membership of `humanEndemicPoint` in `nonnegRegion` with strictly positive human compartments,
$S_r > 0$, $E_r = I_r = 0$, and `controlledDrift = 0` whenever
$(\mu_h^\alpha / (\mu_h^\alpha + u_1)) R_0 > 1$. -/
theorem controlledDrift_humanEndemicPoint {p : MonkeypoxRates} (hp : p.IsPositive) (α : ℝ)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    (hR0 : 1 < (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u) :
    let xStar := humanEndemicPoint p α u
    xStar ∈ nonnegRegion ∧ 0 < sh xStar ∧ 0 < eh xStar ∧ 0 < ih xStar ∧ 0 < qh xStar ∧
      0 < rh xStar ∧ 0 < sr xStar ∧ er xStar = 0 ∧ ir xStar = 0 ∧
      controlledDrift p α u xStar = 0 := by
  have hφh := humanEndemicForce_pos hp α hu0 hu1 hu2 hR0
  have hD_pos := endemicDenom_pos hp α hu0 hu1 hu2 hφh.le
  have hk1 := k1_pos hp α; have hk2 := k2_pos hp α hu1 hu2; have hk3 := k3_pos hp α
  have hμh := hp.μh_rpow_pos α; have hμr := hp.μr_rpow_pos α
  have hθh := hp.θh_rpow_pos α; have hθr := hp.θr_rpow_pos α
  have hα1 := hp.α1_rpow_pos α; have hα2 := hp.α2_rpow_pos α
  have hγ := hp.γ_rpow_pos α; have hτ := hp.τ_rpow_pos α
  have hden_pos := humanEndemicDenom_pos hp α hu1 hu2
  let xStar := humanEndemicPoint p α u
  have hsh : 0 < sh xStar := by
    dsimp only [xStar, humanEndemicPoint]; rw [sh_repairedEndemicPoint]; positivity
  have heh : 0 < eh xStar := by
    dsimp only [xStar, humanEndemicPoint]; rw [eh_repairedEndemicPoint]; positivity
  have hih : 0 < ih xStar := by
    dsimp only [xStar, humanEndemicPoint]; rw [ih_repairedEndemicPoint]; positivity
  have hqh : 0 < qh xStar := by
    dsimp only [xStar, humanEndemicPoint]; rw [qh_repairedEndemicPoint]; positivity
  have hrh : 0 < rh xStar := by
    dsimp only [xStar, humanEndemicPoint]; rw [rh_repairedEndemicPoint]; positivity
  have hsr : 0 < sr xStar := by
    dsimp only [xStar, humanEndemicPoint]; rw [sr_repairedEndemicPoint]; positivity
  have her : er xStar = 0 := by
    dsimp only [xStar, humanEndemicPoint]; rw [er_repairedEndemicPoint]; simp
  have hir : ir xStar = 0 := by
    dsimp only [xStar, humanEndemicPoint]; rw [ir_repairedEndemicPoint]; simp
  have hx_nn : xStar ∈ nonnegRegion := by
    rw [mem_nonnegRegion_iff, mem_humanNonnegRegion_iff, mem_rodentNonnegRegion_iff]
    exact ⟨⟨hsh.le, heh.le, hih.le, hqh.le, hrh.le⟩, ⟨hsr.le, her.ge, hir.ge⟩⟩
  have hself_r : (0 : ℝ) * totalRodent xStar = p.β3 ^ α * ir xStar := by
    rw [hir, zero_mul, mul_zero]
  have hself_h : humanEndemicForce p α u * totalHuman xStar =
      p.β1 ^ α * ir xStar + p.β2 ^ α * ih xStar := by
    rw [hir, mul_zero, zero_add]
    have hD_ne : endemicDenom p α u (humanEndemicForce p α u) ≠ 0 := hD_pos.ne'
    have hNh_eq : totalHuman xStar =
        (p.θh ^ α * endemicDenom p α u (humanEndemicForce p α u) -
          p.δh ^ α * p.θh ^ α * humanEndemicForce p α u *
            (k3 p α * p.α1 ^ α + p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2)) /
          (p.μh ^ α * endemicDenom p α u (humanEndemicForce p α u)) := by
      dsimp only [xStar, humanEndemicPoint]
      rw [totalHuman_apply, sh_repairedEndemicPoint, eh_repairedEndemicPoint,
        ih_repairedEndemicPoint, qh_repairedEndemicPoint, rh_repairedEndemicPoint,
        endemicDenom_apply]
      field_simp [hμh.ne', hD_ne]
      rw [k1_apply, k2_apply, k3_apply]
      ring
    have hMhum : k1 p α * k2 p α u * k3 p α -
          p.φ ^ α * (p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2) -
          p.δh ^ α * (k3 p α * p.α1 ^ α + p.α2 ^ α * k2 p α u + p.α1 ^ α * u 2) =
        humanEndemicDenom p α u := by
      dsimp only [humanEndemicDenom]
      rw [k1_apply, k2_apply, k3_apply]
      ring
    have hφ_eq : humanEndemicForce p α u * humanEndemicDenom p α u =
        p.μh ^ α * p.β2 ^ α * k3 p α * p.α1 ^ α -
          k1 p α * k2 p α u * k3 p α * (p.μh ^ α + u 0) := by
      rw [humanEndemicForce, div_mul_cancel₀ _ hden_pos.ne']
    have hih_eq : ih xStar = k3 p α * humanEndemicForce p α u * p.θh ^ α * p.α1 ^ α /
        endemicDenom p α u (humanEndemicForce p α u) := by
      dsimp only [xStar, humanEndemicPoint]; exact ih_repairedEndemicPoint p α u _ 0
    rw [hNh_eq, hih_eq]
    field_simp [hμh.ne', hD_ne]
    rw [endemicDenom_apply]
    linear_combination hMhum * humanEndemicForce p α u + hφ_eq
  exact ⟨hx_nn, hsh, heh, hih, hqh, hrh, hsr, her, hir,
    controlledDrift_repairedEndemicPoint hp α hu0 hu1 hu2 hφh.le le_rfl hself_h hself_r⟩

/-- Unconditional Hurwitz stability and nonlinear ABC local asymptotic stability of the
rodent-disease-free human-only boundary endemic equilibrium $E_{*,h}$ whenever
$(\mu_h^\alpha / (\mu_h^\alpha + u_1)) R_0 > 1$ and $R_{0,r} < 1$ (covering `section7Rates` at
$\alpha = 9/10$ and $u = 0$). -/
theorem exists_human_only_endemic_locallyAsymptoticallyStable {p : MonkeypoxRates}
    (hp : p.IsPositive) {α B : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hB : 0 < B)
    {u : Fin 3 → ℝ} (hu0 : 0 ≤ u 0) (hu1 : 0 ≤ u 1) (hu2 : 0 ≤ u 2)
    (hR0 : 1 < (p.μh ^ α / (p.μh ^ α + u 0)) * R0 p α u) (hR0r : R0Rodent p α < 1) :
    let xStar := humanEndemicPoint p α u
    xStar ∈ nonnegRegion ∧ 0 < sh xStar ∧ 0 < eh xStar ∧ 0 < ih xStar ∧
      0 < qh xStar ∧ 0 < rh xStar ∧ 0 < sr xStar ∧ er xStar = 0 ∧ ir xStar = 0 ∧
      controlledDrift p α u xStar = 0 ∧
      (jacobianEndemic p α u xStar).IsHurwitzStable ∧
      IsLocallyAsymptoticallyStableABC α B (controlledDrift p α u) xStar := by
  obtain ⟨hx_nn, hsh, heh, hih, hqh, hrh, hsr, her, hir, heq⟩ :=
    controlledDrift_humanEndemicPoint hp α hu0 hu1 hu2 hR0
  set xStar := humanEndemicPoint p α u
  have hhum : (humanBlockEndemic p α u xStar).IsHurwitzStable :=
    isHurwitzStable_humanBlockEndemic_of_equilibrium hp α hu0 hu1 hu2 hx_nn hsh heh
      (by rw [heq, sh_zero]) (by rw [heq, eh_zero]) (by rw [heq, ih_zero])
      (by rw [heq, qh_zero]) (by rw [heq, rh_zero])
  have hrod_char : (rodentBlockEndemic p α xStar).charpoly =
      (X + C (p.μr ^ α)) *
        (X ^ 2 + C (k4 p α + k5 p α) * X + C (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α)) := by
    rw [Matrix.charpoly_fin_three_eq, Matrix.trace_fin_three, Matrix.det_fin_three]
    have hsr0 : sr xStar ≠ 0 := hsr.ne'
    have hNr_eq : totalRodent xStar = sr xStar := by
      rw [totalRodent_apply, her, hir, add_zero, add_zero]
    have hs_one : sr xStar / totalRodent xStar = 1 := by rw [hNr_eq, div_self hsr0]
    have hφr_zero : p.β3 ^ α * ir xStar / totalRodent xStar = 0 := by rw [hir, mul_zero, zero_div]
    simp only [rodentBlockEndemic_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [hφr_zero, hs_one]
    simp only [zero_mul, mul_zero, sub_zero, add_zero, mul_one, map_zero, map_neg, map_add,
      map_sub, map_mul]
    ring
  have hrod : (rodentBlockEndemic p α xStar).IsHurwitzStable := by
    rw [isHurwitzStable_mul_iff _ _ _ hrod_char]
    refine ⟨isHurwitzStable_linear_factor (hp.μr_rpow_pos α), fun z hz ↦ ?_⟩
    have hk45 : 0 < k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α := by
      rw [R0Rodent_apply, div_lt_one (mul_pos (k4_pos hp α) (k5_pos hp α))] at hR0r
      linarith
    exact (ODE.forall_re_neg_of_quadratic_iff (k4 p α + k5 p α)
        (k4 p α * k5 p α - p.α3 ^ α * p.β3 ^ α)).mpr
      ⟨add_pos (k4_pos hp α) (k5_pos hp α), hk45⟩ z
      (by simpa [Polynomial.C_eq_algebraMap] using hz)
  have hhurw : (jacobianEndemic p α u xStar).IsHurwitzStable := by
    rw [isHurwitzStable_mul_iff _ _ _ (charpoly_jacobianEndemic p α u xStar)]
    exact ⟨Matrix.isHurwitzStable_iff.mp hhum, Matrix.isHurwitzStable_iff.mp hrod⟩
  have hNh : totalHuman xStar ≠ 0 := by rw [totalHuman_apply]; linarith
  have hNr : totalRodent xStar ≠ 0 := by rw [totalRodent_apply]; linarith
  have hstab : IsLocallyAsymptoticallyStableABC α B (controlledDrift p α u) xStar :=
    isLocallyAsymptoticallyStableABC_of_AB
      (hhurw.isLocallyAsymptoticallyStableAB hα0 hα1 hB heq
        (contDiffAt_controlledDrift p α u hNh hNr)
        (hasFDerivAt_controlledDrift p α u hNh hNr).fderiv)
  exact ⟨hx_nn, hsh, heh, hih, hqh, hrh, hsr, her, hir, heq, hhurw, hstab⟩

/-- Benchmark Section 7 instantiation: at `section7Rates` ($\alpha = 9/10$, $u = 0$), even though no
positive interior endemic equilibrium with $I_r > 0$ exists, the rodent-disease-free human-only
boundary endemic equilibrium $E_{*,h}$ exists and is locally asymptotically stable for all
$B > 0$. -/
theorem section7Rates_human_only_endemic_stable (B : ℝ) (hB : 0 < B) :
    let xStar := humanEndemicPoint section7Rates (9 / 10) 0
    xStar ∈ nonnegRegion ∧ 0 < eh xStar ∧ 0 < ih xStar ∧ er xStar = 0 ∧ ir xStar = 0 ∧
      controlledDrift section7Rates (9 / 10) 0 xStar = 0 ∧
      (jacobianEndemic section7Rates (9 / 10) 0 xStar).IsHurwitzStable ∧
      IsLocallyAsymptoticallyStableABC (9 / 10) B (controlledDrift section7Rates (9 / 10) 0)
        xStar := by
  have hp := section7Rates_isPositive
  have hratio : section7Rates.μh ^ (9 / 10 : ℝ) /
      (section7Rates.μh ^ (9 / 10 : ℝ) + (0 : Fin 3 → ℝ) 0) = 1 := by
    simp only [Pi.zero_apply, add_zero, div_self (hp.μh_rpow_pos _).ne']
  have hR0 : 1 < (section7Rates.μh ^ (9 / 10 : ℝ) /
      (section7Rates.μh ^ (9 / 10 : ℝ) + (0 : Fin 3 → ℝ) 0)) * R0 section7Rates (9 / 10) 0 := by
    simpa only [hratio, one_mul] using section7Rates_R0_gt_one_and_R0Rodent_lt_one.1
  obtain ⟨hx_nn, _, heh, hih, _, _, _, her, hir, heq, hhurw, hstab⟩ :=
    exists_human_only_endemic_locallyAsymptoticallyStable hp (by norm_num) (by norm_num) hB
      le_rfl le_rfl le_rfl hR0 section7Rates_R0_gt_one_and_R0Rodent_lt_one.2
  exact ⟨hx_nn, heh, hih, her, hir, heq, hhurw, hstab⟩

end Papers.arxiv_2602_13208
