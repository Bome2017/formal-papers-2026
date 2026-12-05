module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, "Equilibrium stability
   for a continuous time scale with discrete uniform gaps", arXiv:2606.02635,
   https://arxiv.org/abs/2606.02635. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_02635.NablaExp

/-!
# Lyapunov Equilibrium Stability and Hyers–Ulam Stability on `ℙ_{α, β}`

This module defines Lyapunov equilibrium stability, asymptotic stability, and instability for the
homogeneous linear delta and nabla dynamic equations on `ℙ_{α, β}`, proves the master step-base
modulus characterizations (`‖deltaBase α β lam‖ < 1`, `≤ 1`, `> 1`, and similarly for `nablaBase`),
and defines Hyers–Ulam stability (`HasNablaHUSConstant`, `IsNablaHyersUlamStable`, and
`IsBestNablaHUSConstant`) for the nabla dynamic equation.

## Main declarations

- `Papers.arxiv_2606_02635.IsDeltaStable`,
  `Papers.arxiv_2606_02635.IsDeltaAsymptoticallyStable`,
  `Papers.arxiv_2606_02635.IsDeltaUnstable`,
  `Papers.arxiv_2606_02635.isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one`,
  `Papers.arxiv_2606_02635.isDeltaStable_iff_norm_deltaBase_le_one`,
  `Papers.arxiv_2606_02635.isDeltaUnstable_iff_one_lt_norm_deltaBase`: Lyapunov equilibrium
  stability definitions and step-base modulus criteria for `x^Δ(t) = λ x(t)`.
- `Papers.arxiv_2606_02635.IsNablaStable`,
  `Papers.arxiv_2606_02635.IsNablaAsymptoticallyStable`,
  `Papers.arxiv_2606_02635.IsNablaUnstable`,
  `Papers.arxiv_2606_02635.isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one`,
  `Papers.arxiv_2606_02635.isNablaStable_iff_norm_nablaBase_le_one`,
  `Papers.arxiv_2606_02635.isNablaUnstable_iff_one_lt_norm_nablaBase`: Lyapunov equilibrium
  stability definitions and step-base modulus criteria for `x^∇(t) = λ x(t)`.
- `Papers.arxiv_2606_02635.HasNablaHUSConstant`,
  `Papers.arxiv_2606_02635.IsNablaHyersUlamStable`,
  `Papers.arxiv_2606_02635.IsBestNablaHUSConstant`: Hyers–Ulam stability predicates and
  best-constant API for `x^∇(t) = λ x(t)`.

## Source correspondence

Corresponds to `Equilibrium-DashGap.tex`:
- Section 1, Definition 1.1 (`Equilibrium Stability`): `IsDeltaStable`,
  `IsDeltaAsymptoticallyStable`, `IsDeltaUnstable`.
- Section 2, Remark 2.4: `IsNablaStable`, `IsNablaAsymptoticallyStable`,
  `IsNablaUnstable`.
- Section 3, Theorems 3.1 & 3.3 (`\label{complexTHM}`, step-base modulus
  equivalence): `isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one`,
  `isDeltaStable_iff_norm_deltaBase_le_one`, `isDeltaUnstable_iff_one_lt_norm_deltaBase`,
  `isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one`,
  `isNablaStable_iff_norm_nablaBase_le_one`, `isNablaUnstable_iff_one_lt_norm_nablaBase`.
- Section 4, Definition 4.1 (`Hyers--Ulam Stability`):
  `HasNablaHUSConstant`, `IsNablaHyersUlamStable`, `IsBestNablaHUSConstant`.

## Formalization Notes

None.
-/

public section

open Filter Topology
open scoped Topology

namespace Papers.arxiv_2606_02635

/-! ### 1. Equilibrium Stability and Master Base-Modulus Criteria -/

/-- Lyapunov stability of the trivial equilibrium solution of `x^Δ(t) = λ x(t)` on
`timeScale α β`. -/
def IsDeltaStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℂ, IsDeltaSolution α β lam x → ‖x 0‖ < δ →
    ∀ t ∈ timeScale α β, ‖x t‖ < ε

theorem isDeltaStable_def (α β : ℝ) (lam : ℂ) :
    IsDeltaStable α β lam =
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℂ, IsDeltaSolution α β lam x → ‖x 0‖ < δ →
        ∀ t ∈ timeScale α β, ‖x t‖ < ε := by rfl

/-- Asymptotic stability condition for `x^Δ(t) = λ x(t)` on `timeScale α β` matching the source
formulation (`∃ δ > 0` such that `‖x 0‖ < δ` implies `‖x t‖ → 0` along `timeScale α β`). -/
def IsDeltaAsymptoticallyStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∃ δ > 0, ∀ x : ℝ → ℂ, IsDeltaSolution α β lam x → ‖x 0‖ < δ →
    Filter.Tendsto (fun t ↦ ‖x t‖) (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0)

theorem isDeltaAsymptoticallyStable_def (α β : ℝ) (lam : ℂ) :
    IsDeltaAsymptoticallyStable α β lam =
      ∃ δ > 0, ∀ x : ℝ → ℂ, IsDeltaSolution α β lam x → ‖x 0‖ < δ →
        Filter.Tendsto (fun t ↦ ‖x t‖)
          (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0) := by rfl

/-- Instability of the trivial equilibrium solution of `x^Δ(t) = λ x(t)` on `timeScale α β`. -/
def IsDeltaUnstable (α β : ℝ) (lam : ℂ) : Prop :=
  ¬ IsDeltaStable α β lam

theorem isDeltaUnstable_def (α β : ℝ) (lam : ℂ) :
    IsDeltaUnstable α β lam = ¬ IsDeltaStable α β lam := by rfl

/-- Lyapunov stability of the trivial equilibrium solution of `x^∇(t) = λ x(t)` on
`timeScale α β`. -/
def IsNablaStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℂ, IsNablaSolution α β lam x → ‖x 0‖ < δ →
    ∀ t ∈ timeScale α β, ‖x t‖ < ε

theorem isNablaStable_def (α β : ℝ) (lam : ℂ) :
    IsNablaStable α β lam =
      ∀ ε > 0, ∃ δ > 0, ∀ x : ℝ → ℂ, IsNablaSolution α β lam x → ‖x 0‖ < δ →
        ∀ t ∈ timeScale α β, ‖x t‖ < ε := by rfl

/-- Asymptotic stability condition for `x^∇(t) = λ x(t)` on `timeScale α β`. -/
def IsNablaAsymptoticallyStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∃ δ > 0, ∀ x : ℝ → ℂ, IsNablaSolution α β lam x → ‖x 0‖ < δ →
    Filter.Tendsto (fun t ↦ ‖x t‖) (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0)

theorem isNablaAsymptoticallyStable_def (α β : ℝ) (lam : ℂ) :
    IsNablaAsymptoticallyStable α β lam =
      ∃ δ > 0, ∀ x : ℝ → ℂ, IsNablaSolution α β lam x → ‖x 0‖ < δ →
        Filter.Tendsto (fun t ↦ ‖x t‖)
          (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0) := by rfl

/-- Instability of the trivial equilibrium solution of `x^∇(t) = λ x(t)` on `timeScale α β`. -/
def IsNablaUnstable (α β : ℝ) (lam : ℂ) : Prop :=
  ¬ IsNablaStable α β lam

theorem isNablaUnstable_def (α β : ℝ) (lam : ℂ) :
    IsNablaUnstable α β lam = ¬ IsNablaStable α β lam := by rfl

private theorem norm_cexp_offset_le {α j : ℝ} (lam : ℂ) (hj : j ∈ Set.Icc 0 α) :
    ‖Complex.exp (lam * (j : ℂ))‖ ≤ Real.exp (|lam.re| * α) := by
  rw [Complex.norm_exp]
  have hre : (lam * (j : ℂ)).re = lam.re * j := by simp [Complex.mul_re]
  rw [hre]
  refine Real.exp_le_exp.mpr ?_
  calc
    lam.re * j ≤ |lam.re| * j := mul_le_mul_of_nonneg_right (le_abs_self _) hj.1
    _ ≤ |lam.re| * α := mul_le_mul_of_nonneg_left hj.2 (abs_nonneg _)

private theorem tendsto_mul_period_atTop_timeScale {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    Filter.Tendsto (fun k : ℕ ↦ (k : ℝ) * (α + β)) Filter.atTop
      (Filter.atTop ⊓ Filter.principal (timeScale α β)) := by
  have hαβ : 0 < α + β := by linarith
  refine Filter.tendsto_inf.mpr ⟨?_, ?_⟩
  · exact Filter.Tendsto.atTop_mul_const hαβ tendsto_natCast_atTop_atTop
  · rw [Filter.tendsto_principal]
    exact Filter.Eventually.of_forall (mul_period_mem_timeScale hα.le)

/-- Master modulus characterization of asymptotic stability for the delta equation:
`IsDeltaAsymptoticallyStable α β lam ↔ ‖deltaBase α β lam‖ < 1`. -/
theorem isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (lam : ℂ) :
    IsDeltaAsymptoticallyStable α β lam ↔ ‖deltaBase α β lam‖ < 1 := by
  constructor
  · rintro ⟨δ, hδ, hstab⟩
    by_contra hge
    push Not at hge
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let x : ℝ → ℂ := fun t ↦ (c : ℂ) * deltaExp α β lam t
    have hx_sol : IsDeltaSolution α β lam x := isDeltaSolution_mul_deltaExp hα hβ lam (c : ℂ)
    have hx0 : ‖x 0‖ < δ := by
      dsimp [x, c]
      rw [deltaExp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact half_lt_self hδ
    have htend := (hstab x hx_sol hx0).comp (tendsto_mul_period_atTop_timeScale hα hβ)
    have hge_c : ∀ k : ℕ, c ≤ ‖x ((k : ℝ) * (α + β))‖ := by
      intro k
      dsimp [x]
      rw [deltaExp_step hα hβ lam k, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      exact le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hge)
    have hc_le_zero : c ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hge_c)
    linarith
  · intro hlt
    refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
    have hx_eq := (isDeltaSolution_iff_eq_mul_deltaExp hα hβ lam x).mp hx
    let M := ‖x 0‖ * Real.exp (|lam.re| * α)
    have hbound : ∀ᶠ t in Filter.atTop ⊓ Filter.principal (timeScale α β),
        ‖x t‖ ≤ M * ‖deltaBase α β lam‖ ^ stepIndex α β t := by
      refine Filter.mem_inf_of_right ?_
      rw [Filter.mem_principal]
      intro t ht
      dsimp only [Set.mem_ofPred_eq]
      have hj := stepOffset_mem_Icc hα hβ ht
      rw [hx_eq t ht]
      conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
      rw [deltaExp_add_offset hα hβ lam _ hj, norm_mul, norm_mul, norm_pow]
      have hexp_le := norm_cexp_offset_le lam hj
      calc
        ‖x 0‖ * (‖deltaBase α β lam‖ ^ stepIndex α β t *
            ‖Complex.exp (lam * ↑(stepOffset α β t))‖)
            ≤ ‖x 0‖ * (‖deltaBase α β lam‖ ^ stepIndex α β t * Real.exp (|lam.re| * α)) := by
              gcongr
        _ = M * ‖deltaBase α β lam‖ ^ stepIndex α β t := by dsimp [M]; ring
    have hzero : Filter.Tendsto (fun t ↦ M * ‖deltaBase α β lam‖ ^ stepIndex α β t)
        (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp
          (tendsto_stepIndex_atTop hα hβ)).const_mul M
    exact squeeze_zero' (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

/-- Master modulus characterization of stability for the delta equation:
`IsDeltaStable α β lam ↔ ‖deltaBase α β lam‖ ≤ 1`. -/
theorem isDeltaStable_iff_norm_deltaBase_le_one {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) :
    IsDeltaStable α β lam ↔ ‖deltaBase α β lam‖ ≤ 1 := by
  constructor
  · intro hstab
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ, hδ_spec⟩ := hstab 1 zero_lt_one
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let x : ℝ → ℂ := fun t ↦ (c : ℂ) * deltaExp α β lam t
    have hx_sol : IsDeltaSolution α β lam x := isDeltaSolution_mul_deltaExp hα hβ lam (c : ℂ)
    have hx0 : ‖x 0‖ < δ := by
      dsimp [x, c]
      rw [deltaExp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact half_lt_self hδ
    have hpow_unbdd : Filter.Tendsto (fun k : ℕ ↦ c * ‖deltaBase α β lam‖ ^ k)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop_atTop_of_one_lt hgt)
    obtain ⟨k, hk⟩ := (hpow_unbdd.eventually_gt_atTop 1).exists
    have hlt_one := hδ_spec x hx_sol hx0 ((k : ℝ) * (α + β)) (mul_period_mem_timeScale hα.le k)
    dsimp [x] at hlt_one
    rw [deltaExp_step hα hβ lam k, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le] at hlt_one
    linarith
  · intro hle ε hε
    let M := Real.exp (|lam.re| * α)
    have hM_pos : 0 < M := Real.exp_pos _
    refine ⟨ε / M, div_pos hε hM_pos, fun x hx hx0 t ht ↦ ?_⟩
    have hx_eq := (isDeltaSolution_iff_eq_mul_deltaExp hα hβ lam x).mp hx t ht
    have hj := stepOffset_mem_Icc hα hβ ht
    rw [hx_eq]
    conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
    rw [deltaExp_add_offset hα hβ lam _ hj, norm_mul, norm_mul, norm_pow]
    have hpow_le : ‖deltaBase α β lam‖ ^ stepIndex α β t ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hle
    have hexp_le : ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖ ≤ M := norm_cexp_offset_le lam hj
    have hprod_le : ‖deltaBase α β lam‖ ^ stepIndex α β t *
        ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖ ≤ M := by
      calc
        ‖deltaBase α β lam‖ ^ stepIndex α β t * ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖
            ≤ 1 * M := mul_le_mul hpow_le hexp_le (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    calc
      ‖x 0‖ * (‖deltaBase α β lam‖ ^ stepIndex α β t *
          ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖)
          ≤ ‖x 0‖ * M := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hx0 hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Master modulus characterization of instability for the delta equation:
`IsDeltaUnstable α β lam ↔ 1 < ‖deltaBase α β lam‖`. -/
theorem isDeltaUnstable_iff_one_lt_norm_deltaBase {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (lam : ℂ) :
    IsDeltaUnstable α β lam ↔ 1 < ‖deltaBase α β lam‖ := by
  rw [IsDeltaUnstable, isDeltaStable_iff_norm_deltaBase_le_one hα hβ lam, not_le]

/-- Asymptotic stability implies Lyapunov stability for the delta dynamic equation. -/
theorem IsDeltaAsymptoticallyStable.isDeltaStable {α β : ℝ} {lam : ℂ} (hα : 0 < α) (hβ : 0 < β)
    (h : IsDeltaAsymptoticallyStable α β lam) : IsDeltaStable α β lam := by
  rw [isDeltaStable_iff_norm_deltaBase_le_one hα hβ lam]
  exact ((isDeltaAsymptoticallyStable_iff_norm_deltaBase_lt_one hα hβ lam).mp h).le

/-- Master modulus characterization of asymptotic stability for the nabla equation when
`lam ≠ 1 / β`: `IsNablaAsymptoticallyStable α β lam ↔ ‖nablaBase α β lam‖ < 1`. -/
theorem isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one {α β : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ)) :
    IsNablaAsymptoticallyStable α β lam ↔ ‖nablaBase α β lam‖ < 1 := by
  constructor
  · rintro ⟨δ, hδ, hstab⟩
    by_contra hge
    push Not at hge
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let x : ℝ → ℂ := fun t ↦ (c : ℂ) * nablaExp α β lam t
    have hx_sol : IsNablaSolution α β lam x :=
      isNablaSolution_mul_nablaExp hα hβ hlam (c : ℂ)
    have hx0 : ‖x 0‖ < δ := by
      dsimp [x, c]
      rw [nablaExp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact half_lt_self hδ
    have htend := (hstab x hx_sol hx0).comp (tendsto_mul_period_atTop_timeScale hα hβ)
    have hge_c : ∀ k : ℕ, c ≤ ‖x ((k : ℝ) * (α + β))‖ := by
      intro k
      dsimp [x]
      rw [nablaExp_step hα hβ lam k, norm_mul, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hc_pos.le]
      exact le_mul_of_one_le_right hc_pos.le (one_le_pow₀ hge)
    have hc_le_zero : c ≤ 0 :=
      ge_of_tendsto htend (Filter.Eventually.of_forall hge_c)
    linarith
  · intro hlt
    refine ⟨1, zero_lt_one, fun x hx _ ↦ ?_⟩
    have hx_eq := (isNablaSolution_iff_eq_mul_nablaExp hα hβ hlam x).mp hx
    let M := ‖x 0‖ * Real.exp (|lam.re| * α)
    have hbound : ∀ᶠ t in Filter.atTop ⊓ Filter.principal (timeScale α β),
        ‖x t‖ ≤ M * ‖nablaBase α β lam‖ ^ stepIndex α β t := by
      refine Filter.mem_inf_of_right ?_
      rw [Filter.mem_principal]
      intro t ht
      dsimp only [Set.mem_ofPred_eq]
      have hj := stepOffset_mem_Icc hα hβ ht
      rw [hx_eq t ht]
      conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
      rw [nablaExp_add_offset hα hβ lam _ hj, norm_mul, norm_mul, norm_pow]
      have hexp_le := norm_cexp_offset_le lam hj
      calc
        ‖x 0‖ * (‖nablaBase α β lam‖ ^ stepIndex α β t *
            ‖Complex.exp (lam * ↑(stepOffset α β t))‖)
            ≤ ‖x 0‖ * (‖nablaBase α β lam‖ ^ stepIndex α β t * Real.exp (|lam.re| * α)) := by
              gcongr
        _ = M * ‖nablaBase α β lam‖ ^ stepIndex α β t := by dsimp [M]; ring
    have hzero : Filter.Tendsto (fun t ↦ M * ‖nablaBase α β lam‖ ^ stepIndex α β t)
        (Filter.atTop ⊓ Filter.principal (timeScale α β)) (𝓝 0) := by
      simpa [mul_zero] using
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).comp
          (tendsto_stepIndex_atTop hα hβ)).const_mul M
    exact squeeze_zero' (Filter.Eventually.of_forall (fun _ ↦ norm_nonneg _)) hbound hzero

/-- Master modulus characterization of stability for the nabla equation when `lam ≠ 1 / β`:
`IsNablaStable α β lam ↔ ‖nablaBase α β lam‖ ≤ 1`. -/
theorem isNablaStable_iff_norm_nablaBase_le_one {α β : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ)) :
    IsNablaStable α β lam ↔ ‖nablaBase α β lam‖ ≤ 1 := by
  constructor
  · intro hstab
    by_contra hgt
    push Not at hgt
    obtain ⟨δ, hδ, hδ_spec⟩ := hstab 1 zero_lt_one
    let c : ℝ := δ / 2
    have hc_pos : 0 < c := half_pos hδ
    let x : ℝ → ℂ := fun t ↦ (c : ℂ) * nablaExp α β lam t
    have hx_sol : IsNablaSolution α β lam x :=
      isNablaSolution_mul_nablaExp hα hβ hlam (c : ℂ)
    have hx0 : ‖x 0‖ < δ := by
      dsimp [x, c]
      rw [nablaExp_zero, mul_one, Complex.norm_real, Real.norm_of_nonneg hc_pos.le]
      exact half_lt_self hδ
    have hpow_unbdd : Filter.Tendsto (fun k : ℕ ↦ c * ‖nablaBase α β lam‖ ^ k)
        Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop hc_pos (tendsto_pow_atTop_atTop_of_one_lt hgt)
    obtain ⟨k, hk⟩ := (hpow_unbdd.eventually_gt_atTop 1).exists
    have hlt_one := hδ_spec x hx_sol hx0 ((k : ℝ) * (α + β)) (mul_period_mem_timeScale hα.le k)
    dsimp [x] at hlt_one
    rw [nablaExp_step hα hβ lam k, norm_mul, norm_pow, Complex.norm_real,
      Real.norm_of_nonneg hc_pos.le] at hlt_one
    linarith
  · intro hle ε hε
    let M := Real.exp (|lam.re| * α)
    have hM_pos : 0 < M := Real.exp_pos _
    refine ⟨ε / M, div_pos hε hM_pos, fun x hx hx0 t ht ↦ ?_⟩
    have hx_eq := (isNablaSolution_iff_eq_mul_nablaExp hα hβ hlam x).mp hx t ht
    have hj := stepOffset_mem_Icc hα hβ ht
    rw [hx_eq]
    conv_lhs => rw [← stepIndex_mul_add_stepOffset α β t]
    rw [nablaExp_add_offset hα hβ lam _ hj, norm_mul, norm_mul, norm_pow]
    have hpow_le : ‖nablaBase α β lam‖ ^ stepIndex α β t ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) hle
    have hexp_le : ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖ ≤ M := norm_cexp_offset_le lam hj
    have hprod_le : ‖nablaBase α β lam‖ ^ stepIndex α β t *
        ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖ ≤ M := by
      calc
        ‖nablaBase α β lam‖ ^ stepIndex α β t * ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖
            ≤ 1 * M := mul_le_mul hpow_le hexp_le (norm_nonneg _) zero_le_one
        _ = M := one_mul M
    calc
      ‖x 0‖ * (‖nablaBase α β lam‖ ^ stepIndex α β t *
          ‖Complex.exp (lam * (stepOffset α β t : ℂ))‖)
          ≤ ‖x 0‖ * M := mul_le_mul_of_nonneg_left hprod_le (norm_nonneg _)
      _ < (ε / M) * M := mul_lt_mul_of_pos_right hx0 hM_pos
      _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Master modulus characterization of instability for the nabla equation when `lam ≠ 1 / β`:
`IsNablaUnstable α β lam ↔ 1 < ‖nablaBase α β lam‖`. -/
theorem isNablaUnstable_iff_one_lt_norm_nablaBase {α β : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ)) :
    IsNablaUnstable α β lam ↔ 1 < ‖nablaBase α β lam‖ := by
  rw [IsNablaUnstable, isNablaStable_iff_norm_nablaBase_le_one hα hβ hlam, not_le]

/-- Asymptotic stability implies Lyapunov stability for the nabla dynamic equation when
`lam ≠ 1 / β`. -/
theorem IsNablaAsymptoticallyStable.isNablaStable {α β : ℝ} {lam : ℂ}
    (hα : 0 < α) (hβ : 0 < β) (hlam : lam ≠ 1 / (β : ℂ))
    (h : IsNablaAsymptoticallyStable α β lam) : IsNablaStable α β lam := by
  rw [isNablaStable_iff_norm_nablaBase_le_one hα hβ hlam]
  exact ((isNablaAsymptoticallyStable_iff_norm_nablaBase_lt_one hα hβ hlam).mp h).le

/-! ### 2. Nabla Hyers–Ulam Stability Definitions and Constant API -/

/-- Predicate that `K > 0` is a Hyers–Ulam stability (HUS) constant for the nabla dynamic equation
`x^∇(t) = λ x(t)` on `timeScale α β` (for `C^1_ld` test functions `φ`). -/
def HasNablaHUSConstant (α β : ℝ) (lam : ℂ) (K : ℝ) : Prop :=
  0 < K ∧ ∀ ε > 0, ∀ φ : ℝ → ℂ, IsNablaDifferentiableOn α β φ →
    ContinuousOn (nablaDeriv α β φ) (timeScale α β) →
    (∀ t ∈ timeScale α β, ‖nablaDeriv α β φ t - lam * φ t‖ ≤ ε) →
      ∃ x : ℝ → ℂ, IsNablaSolution α β lam x ∧ ∀ t ∈ timeScale α β, ‖φ t - x t‖ ≤ K * ε

theorem hasNablaHUSConstant_def (α β : ℝ) (lam : ℂ) (K : ℝ) :
    HasNablaHUSConstant α β lam K =
      (0 < K ∧ ∀ ε > 0, ∀ φ : ℝ → ℂ, IsNablaDifferentiableOn α β φ →
        ContinuousOn (nablaDeriv α β φ) (timeScale α β) →
        (∀ t ∈ timeScale α β, ‖nablaDeriv α β φ t - lam * φ t‖ ≤ ε) →
          ∃ x : ℝ → ℂ, IsNablaSolution α β lam x ∧
            ∀ t ∈ timeScale α β, ‖φ t - x t‖ ≤ K * ε) := by rfl

@[simp, grind =]
theorem hasNablaHUSConstant_iff (α β : ℝ) (lam : ℂ) (K : ℝ) :
    HasNablaHUSConstant α β lam K ↔
      0 < K ∧ ∀ ε > 0, ∀ φ : ℝ → ℂ, IsNablaDifferentiableOn α β φ →
        ContinuousOn (nablaDeriv α β φ) (timeScale α β) →
        (∀ t ∈ timeScale α β, ‖nablaDeriv α β φ t - lam * φ t‖ ≤ ε) →
          ∃ x : ℝ → ℂ, IsNablaSolution α β lam x ∧
            ∀ t ∈ timeScale α β, ‖φ t - x t‖ ≤ K * ε := by rfl

/-- Hyers–Ulam stability of the nabla dynamic equation `x^∇(t) = λ x(t)` on `timeScale α β`,
requiring the existence of a uniform HUS constant `K > 0`. -/
def IsNablaHyersUlamStable (α β : ℝ) (lam : ℂ) : Prop :=
  ∃ K : ℝ, HasNablaHUSConstant α β lam K

theorem isNablaHyersUlamStable_def (α β : ℝ) (lam : ℂ) :
    IsNablaHyersUlamStable α β lam = ∃ K : ℝ, HasNablaHUSConstant α β lam K := by rfl

@[simp, grind =]
theorem isNablaHyersUlamStable_iff (α β : ℝ) (lam : ℂ) :
    IsNablaHyersUlamStable α β lam ↔ ∃ K : ℝ, HasNablaHUSConstant α β lam K := by rfl

/-- Predicate that `K` is the least (sharp/best) HUS constant for `x^∇(t) = λ x(t)` on
`timeScale α β`. -/
def IsBestNablaHUSConstant (α β : ℝ) (lam : ℂ) (K : ℝ) : Prop :=
  IsLeast {K' : ℝ | HasNablaHUSConstant α β lam K'} K

theorem isBestNablaHUSConstant_def (α β : ℝ) (lam : ℂ) (K : ℝ) :
    IsBestNablaHUSConstant α β lam K =
      IsLeast {K' : ℝ | HasNablaHUSConstant α β lam K'} K := by rfl

@[simp, grind =]
theorem isBestNablaHUSConstant_iff (α β : ℝ) (lam : ℂ) (K : ℝ) :
    IsBestNablaHUSConstant α β lam K ↔
      IsLeast {K' : ℝ | HasNablaHUSConstant α β lam K'} K := by rfl

/-- Any valid HUS constant witnesses Hyers–Ulam stability of the nabla equation. -/
theorem HasNablaHUSConstant.isNablaHyersUlamStable {α β : ℝ} {lam : ℂ} {K : ℝ}
    (h : HasNablaHUSConstant α β lam K) : IsNablaHyersUlamStable α β lam :=
  ⟨K, h⟩

/-- Upward monotonicity of HUS constants: if `K₁` is an HUS constant and `K₁ ≤ K₂`, then `K₂` is
also an HUS constant. -/
theorem HasNablaHUSConstant.mono {α β : ℝ} {lam : ℂ} {K₁ K₂ : ℝ}
    (h : HasNablaHUSConstant α β lam K₁) (hle : K₁ ≤ K₂) :
    HasNablaHUSConstant α β lam K₂ := by
  refine ⟨lt_of_lt_of_le h.1 hle, fun ε hε φ hφ hφ_cont hbound ↦ ?_⟩
  obtain ⟨x, hx, hx_est⟩ := h.2 ε hε φ hφ hφ_cont hbound
  exact ⟨x, hx, fun t ht ↦ (hx_est t ht).trans (mul_le_mul_of_nonneg_right hle hε.le)⟩

/-- A best HUS constant is itself an HUS constant. -/
theorem IsBestNablaHUSConstant.hasNablaHUSConstant {α β : ℝ} {lam : ℂ} {K : ℝ}
    (h : IsBestNablaHUSConstant α β lam K) : HasNablaHUSConstant α β lam K :=
  h.1

/-- Existence of a best HUS constant implies Hyers–Ulam stability. -/
theorem IsBestNablaHUSConstant.isNablaHyersUlamStable {α β : ℝ} {lam : ℂ} {K : ℝ}
    (h : IsBestNablaHUSConstant α β lam K) : IsNablaHyersUlamStable α β lam :=
  h.hasNablaHUSConstant.isNablaHyersUlamStable

/-- Minimality of a best HUS constant below any other HUS constant `K'`. -/
theorem IsBestNablaHUSConstant.le_of_hasNablaHUSConstant {α β : ℝ} {lam : ℂ} {K K' : ℝ}
    (h : IsBestNablaHUSConstant α β lam K) (h' : HasNablaHUSConstant α β lam K') : K ≤ K' :=
  h.2 h'

end Papers.arxiv_2606_02635
