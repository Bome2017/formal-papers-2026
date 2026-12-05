module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dmitry M. Polyakov, "Spectral asymptotics
   for two-term even-order differential operators with homogeneous delay", arXiv:2606.21263v1,
   https://arxiv.org/abs/2606.21263. Original paper copyright (c) 2026 Dmitry M. Polyakov,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_21263.Defs

/-!
# 1D Sobolev Weak-Derivative Chains and Fourier Integration by Parts

This module defines the 1D weak-derivative Sobolev chains `HasWeakDerivChain` (using
`TauCeti.HasWeakLineDerivOn`) and boundary conditions `SatisfiesBoundaryCond` on $(0, 1)$ from
Section 2 of Dmitry M. Polyakov, *"Spectral asymptotics for two-term even-order differential
operators with homogeneous delay"* (`arXiv:2606.21263v1`), and establishes:

1. **Sobolev chains, linearity, and uniqueness** (`HasWeakDerivChain`, `SatisfiesBoundaryCond`,
   `hasWeakDerivChain_zero`, `hasWeakDerivChain_add`, `hasWeakDerivChain_smul`,
   `weakDerivChain_unique_deriv`).
2. **One-step weak-derivative integration by parts** (`inner_dirichlet_weakDeriv`,
   `inner_neumann_zero_weakDeriv`, `inner_neumann_succ_weakDeriv`).
3. **Exact Fourier coefficients of weak derivatives** (`weakDerivFourierCoeff`,
   `weakDerivChain_fourier_eq`, `inner_modeEigenLp_even_weakDeriv`).
-/

public section

noncomputable section

namespace Papers.arxiv_2606_21263

open MeasureTheory Set Filter Complex intervalIntegral
open scoped Real ENNReal NNReal InnerProductSpace ComplexConjugate LinearPMap Topology

/-! ### Section 1: 1D Weak-Derivative Sobolev Chains and Boundary Conditions -/

/-- A function $u \in L^2(0, 1)$ has an $m$-th order 1D weak-derivative Sobolev chain
$(d_0, \dots, d_m)$ in $L^2(0, 1)$ with continuous representatives $(\mathrm{rep}_0, \dots,
\mathrm{rep}_{m-1})$ on $[0, 1]$ if $d_0 = u$ and for every $0 \le r < m$, $\mathrm{rep}_r$ is
continuous on $[0, 1]$, $d_r = \mathrm{rep}_r$ almost everywhere on $(0, 1)$, and $d_{r+1}$ is the
weak derivative of $\mathrm{rep}_r$ on $(0, 1)$. -/
def HasWeakDerivChain (m : ℕ) (u : L2UnitInterval) (d : ℕ → L2UnitInterval)
    (rep : ℕ → ℝ → ℂ) : Prop :=
  d 0 = u ∧ ∀ r < m, ContinuousOn (rep r) (Set.Icc (0 : ℝ) 1) ∧
    (d r : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep r ∧
    TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      (rep r) (d (r + 1) : ℝ → ℂ) 1

theorem hasWeakDerivChain_def (m : ℕ) (u : L2UnitInterval) (d : ℕ → L2UnitInterval)
    (rep : ℕ → ℝ → ℂ) :
    HasWeakDerivChain m u d rep ↔
      d 0 = u ∧ ∀ r < m, ContinuousOn (rep r) (Set.Icc (0 : ℝ) 1) ∧
        (d r : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep r ∧
        TauCeti.HasWeakLineDerivOn MeasureTheory.volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
          (rep r) (d (r + 1) : ℝ → ℂ) 1 := by rfl

/-- Boundary conditions of order `< order` for continuous derivative representatives on $[0, 1]$:
Dirichlet type ($y^{(2j)}(0) = y^{(2j)}(1) = 0$ for $2j < \mathrm{order}$) or
Neumann type ($y^{(2j+1)}(0) = y^{(2j+1)}(1) = 0$ for $2j + 1 < \mathrm{order}$)
(Section 2, lines 136–141). -/
def SatisfiesBoundaryCond (bc : BoundaryType) (order : ℕ) (rep : ℕ → ℝ → ℂ) : Prop :=
  match bc with
  | .dirichlet => ∀ j : ℕ, 2 * j < order → rep (2 * j) 0 = 0 ∧ rep (2 * j) 1 = 0
  | .neumann => ∀ j : ℕ, 2 * j + 1 < order → rep (2 * j + 1) 0 = 0 ∧ rep (2 * j + 1) 1 = 0

theorem satisfiesBoundaryCond_def (bc : BoundaryType) (order : ℕ) (rep : ℕ → ℝ → ℂ) :
    SatisfiesBoundaryCond bc order rep ↔
      match bc with
      | .dirichlet => ∀ j : ℕ, 2 * j < order → rep (2 * j) 0 = 0 ∧ rep (2 * j) 1 = 0
      | .neumann =>
        ∀ j : ℕ, 2 * j + 1 < order → rep (2 * j + 1) 0 = 0 ∧ rep (2 * j + 1) 1 = 0 := by rfl

/-- Dual boundary condition obtained after differentiating once:
Dirichlet switches to Neumann, and Neumann switches to Dirichlet. -/
def dualBoundaryType : BoundaryType → BoundaryType
  | .dirichlet => .neumann
  | .neumann => .dirichlet

theorem dualBoundaryType_def (bc : BoundaryType) :
    dualBoundaryType bc = match bc with | .dirichlet => .neumann | .neumann => .dirichlet := by rfl

@[simp] theorem dualBoundaryType_dirichlet : dualBoundaryType .dirichlet = .neumann := by rfl

@[simp] theorem dualBoundaryType_neumann : dualBoundaryType .neumann = .dirichlet := by rfl

/-- Boundary condition parity after $r$ differentiations: `bc` for even $r$,
`dualBoundaryType bc` for odd $r$. -/
def shiftedBoundaryType (bc : BoundaryType) (r : ℕ) : BoundaryType :=
  if Even r then bc else dualBoundaryType bc

theorem shiftedBoundaryType_def (bc : BoundaryType) (r : ℕ) :
    shiftedBoundaryType bc r = if Even r then bc else dualBoundaryType bc := by rfl

@[simp] theorem shiftedBoundaryType_zero (bc : BoundaryType) :
    shiftedBoundaryType bc 0 = bc := by
  simp [shiftedBoundaryType_def]

theorem hasWeakDerivChain_mono {m n : ℕ} (hmn : m ≤ n) {u : L2UnitInterval}
    {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ} (h : HasWeakDerivChain n u d rep) :
    HasWeakDerivChain m u d rep := by
  rw [hasWeakDerivChain_def] at h ⊢
  exact ⟨h.1, fun r hr ↦ h.2 r (lt_of_lt_of_le hr hmn)⟩

theorem satisfiesBoundaryCond_mono {bc : BoundaryType} {m n : ℕ} (hmn : m ≤ n)
    {rep : ℕ → ℝ → ℂ} (h : SatisfiesBoundaryCond bc n rep) :
    SatisfiesBoundaryCond bc m rep := by
  rw [satisfiesBoundaryCond_def] at h ⊢
  cases bc with
  | dirichlet => exact fun j hj ↦ h j (lt_of_lt_of_le hj hmn)
  | neumann => exact fun j hj ↦ h j (lt_of_lt_of_le hj hmn)

private lemma ae_restrict_Ioo_of_ae_unitInterval {α : Type*} {f g : ℝ → α}
    (h : f =ᵐ[unitIntervalMeasure] g) :
    f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] g := by
  simpa only [unitIntervalMeasure_def] using h

private lemma ae_unitInterval_of_ae_restrict_Ioo {α : Type*} {f g : ℝ → α}
    (h : f =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] g) :
    f =ᵐ[unitIntervalMeasure] g := by
  simpa only [unitIntervalMeasure_def] using h

theorem hasWeakDerivChain_zero (m : ℕ) :
    HasWeakDerivChain m 0 (fun _ ↦ 0) (fun _ _ ↦ 0) := by
  rw [hasWeakDerivChain_def]
  refine ⟨rfl, fun r _ ↦ ⟨continuousOn_const, Lp.coeFn_zero ℂ 2 unitIntervalMeasure, ?_⟩⟩
  have h0 : TauCeti.HasWeakLineDerivOn MeasureTheory.volume
      ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩ (0 : ℝ → ℂ) (0 : ℝ → ℂ) 1 :=
    TauCeti.hasWeakLineDerivOn_zero
  exact h0.congr_ae_deriv
    (ae_restrict_Ioo_of_ae_unitInterval (Lp.coeFn_zero ℂ 2 unitIntervalMeasure).symm)

theorem hasWeakDerivChain_add {m : ℕ} {u₁ u₂ : L2UnitInterval}
    {d₁ d₂ : ℕ → L2UnitInterval} {rep₁ rep₂ : ℕ → ℝ → ℂ}
    (h₁ : HasWeakDerivChain m u₁ d₁ rep₁) (h₂ : HasWeakDerivChain m u₂ d₂ rep₂) :
    HasWeakDerivChain m (u₁ + u₂) (fun r ↦ d₁ r + d₂ r) (fun r x ↦ rep₁ r x + rep₂ r x) := by
  rw [hasWeakDerivChain_def] at h₁ h₂ ⊢
  refine ⟨by rw [h₁.1, h₂.1], fun r hr ↦ ?_⟩
  obtain ⟨hc₁, hae₁, hw₁⟩ := h₁.2 r hr
  obtain ⟨hc₂, hae₂, hw₂⟩ := h₂.2 r hr
  refine ⟨hc₁.add hc₂, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_add (d₁ r) (d₂ r), hae₁, hae₂] with x hadd h1 h2
    rw [hadd, Pi.add_apply, h1, h2]
  · exact (hw₁.add hw₂).congr_ae_deriv
      (ae_restrict_Ioo_of_ae_unitInterval (Lp.coeFn_add (d₁ (r + 1)) (d₂ (r + 1))).symm)

theorem hasWeakDerivChain_smul {m : ℕ} (c : ℂ) {u : L2UnitInterval}
    {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ} (h : HasWeakDerivChain m u d rep) :
    HasWeakDerivChain m (c • u) (fun r ↦ c • d r) (fun r x ↦ c * rep r x) := by
  rw [hasWeakDerivChain_def] at h ⊢
  refine ⟨by rw [h.1], fun r hr ↦ ?_⟩
  obtain ⟨hc, hae, hw⟩ := h.2 r hr
  refine ⟨continuousOn_const.mul hc, ?_, ?_⟩
  · filter_upwards [Lp.coeFn_smul c (d r), hae] with x hsmul hx
    rw [hsmul, Pi.smul_apply, smul_eq_mul, hx]
  · let L : ℂ →L[ℝ] ℂ := (c • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ
    have hclm := hw.clm_comp L
    have hsmul_ae : (fun x ↦ L ((d (r + 1) : ℝ → ℂ) x)) =ᵐ[unitIntervalMeasure]
        ((c • d (r + 1) : L2UnitInterval) : ℝ → ℂ) := by
      filter_upwards [(Lp.coeFn_smul c (d (r + 1))).symm] with x hx
      simpa [L, smul_eq_mul] using hx
    exact hclm.congr_ae_deriv (ae_restrict_Ioo_of_ae_unitInterval hsmul_ae)

theorem satisfiesBoundaryCond_zero (bc : BoundaryType) (order : ℕ) :
    SatisfiesBoundaryCond bc order (fun _ _ ↦ 0) := by
  rw [satisfiesBoundaryCond_def]
  cases bc with
  | dirichlet => exact fun _ _ ↦ ⟨rfl, rfl⟩
  | neumann => exact fun _ _ ↦ ⟨rfl, rfl⟩

theorem satisfiesBoundaryCond_add {bc : BoundaryType} {order : ℕ}
    {rep₁ rep₂ : ℕ → ℝ → ℂ}
    (h₁ : SatisfiesBoundaryCond bc order rep₁) (h₂ : SatisfiesBoundaryCond bc order rep₂) :
    SatisfiesBoundaryCond bc order (fun r x ↦ rep₁ r x + rep₂ r x) := by
  rw [satisfiesBoundaryCond_def] at h₁ h₂ ⊢
  cases bc with
  | dirichlet =>
    intro j hj
    exact ⟨by rw [(h₁ j hj).1, (h₂ j hj).1, add_zero],
      by rw [(h₁ j hj).2, (h₂ j hj).2, add_zero]⟩
  | neumann =>
    intro j hj
    exact ⟨by rw [(h₁ j hj).1, (h₂ j hj).1, add_zero],
      by rw [(h₁ j hj).2, (h₂ j hj).2, add_zero]⟩

theorem satisfiesBoundaryCond_smul {bc : BoundaryType} {order : ℕ} (c : ℂ)
    {rep : ℕ → ℝ → ℂ} (h : SatisfiesBoundaryCond bc order rep) :
    SatisfiesBoundaryCond bc order (fun r x ↦ c * rep r x) := by
  rw [satisfiesBoundaryCond_def] at h ⊢
  cases bc with
  | dirichlet =>
    intro j hj
    exact ⟨by rw [(h j hj).1, mul_zero], by rw [(h j hj).2, mul_zero]⟩
  | neumann =>
    intro j hj
    exact ⟨by rw [(h j hj).1, mul_zero], by rw [(h j hj).2, mul_zero]⟩

/-- Uniqueness of weak derivatives along a Sobolev chain: any two $n$-th order weak-derivative
chains for the same $u \in L^2(0, 1)$ have identical $L^2$-derivatives $d_1(r) = d_2(r)$ for all
$r \le n$. -/
theorem weakDerivChain_unique_deriv {n : ℕ} {u : L2UnitInterval}
    {d₁ d₂ : ℕ → L2UnitInterval} {rep₁ rep₂ : ℕ → ℝ → ℂ}
    (h₁ : HasWeakDerivChain n u d₁ rep₁) (h₂ : HasWeakDerivChain n u d₂ rep₂) :
    ∀ r ≤ n, d₁ r = d₂ r := by
  rw [hasWeakDerivChain_def] at h₁ h₂
  intro r hr
  induction r with
  | zero => exact h₁.1.trans h₂.1.symm
  | succ r ih =>
    have hr_lt : r < n := Nat.lt_of_succ_le hr
    have hdr : d₁ r = d₂ r := ih hr_lt.le
    obtain ⟨_, hae₁, hw₁⟩ := h₁.2 r hr_lt
    obtain ⟨_, hae₂, hw₂⟩ := h₂.2 r hr_lt
    rw [hdr] at hae₁
    have hrep : rep₁ r =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)] rep₂ r :=
      ae_restrict_Ioo_of_ae_unitInterval (hae₁.symm.trans hae₂)
    have hderiv_ae : (d₁ (r + 1) : ℝ → ℂ) =ᵐ[MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) 1)]
        (d₂ (r + 1) : ℝ → ℂ) := (hw₁.congr_ae hrep).ae_eq hw₂
    exact Lp.ext (ae_unitInterval_of_ae_restrict_Ioo hderiv_ae)

/-! ### Section 2: $L^2$-Inner-Product and One-Step Integration by Parts -/

private lemma integrableOn_coeFn_L2 (f : L2UnitInterval) :
    IntegrableOn (f : ℝ → ℂ) (Set.Ioo (0 : ℝ) 1) volume := by
  have h1 : Integrable (f : ℝ → ℂ) unitIntervalMeasure := (Lp.memLp f).integrable one_le_two
  simpa only [IntegrableOn, unitIntervalMeasure_def] using h1

private lemma inner_modeEigenLp_eq_intervalIntegral (bc : BoundaryType) (m : ℕ)
    (f : L2UnitInterval) :
    ⟪modeEigenLp bc m, f⟫_ℂ =
      ∫ x in (0 : ℝ)..1, modeEigenfun bc m x * (f : ℝ → ℂ) x := by
  rw [L2.inner_def]
  simp only [unitIntervalMeasure_def, intervalIntegral.integral_of_le zero_le_one,
    integral_Ioc_eq_integral_Ioo]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_Ioo_of_ae_unitInterval (coeFn_modeEigenLp bc m)] with x hx
  rw [RCLike.inner_apply, hx]
  have hreal : (starRingEnd ℂ) (modeEigenfun bc m x) = modeEigenfun bc m x := by
    cases bc
    · rw [modeEigenfun_dirichlet, dirichletEigenfun_apply]
      exact Complex.conj_ofReal _
    · rw [modeEigenfun_neumann, neumannEigenfun_def]
      exact Complex.conj_ofReal _
  rw [hreal, mul_comm]

private lemma inner_modeEigenLp_weakDeriv_ibp {u du : L2UnitInterval} {rep : ℝ → ℂ}
    (hcont : ContinuousOn rep (Set.Icc (0 : ℝ) 1))
    (hae : (u : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      rep (du : ℝ → ℂ) 1)
    {φ : ℝ → ℝ} (hφ : ContDiff ℝ 1 φ) :
    (∫ x in (0 : ℝ)..1, ((_root_.deriv φ x : ℝ) : ℂ) * (u : ℝ → ℂ) x) =
      (φ 1 : ℂ) * rep 1 - (φ 0 : ℂ) * rep 0 -
        ∫ x in (0 : ℝ)..1, (φ x : ℂ) * (du : ℝ → ℂ) x := by
  have hdu_int : IntegrableOn (du : ℝ → ℂ) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_coeFn_L2 du
  have hibp := hw.integral_deriv_smul_eq_sub hdu_int hcont EventuallyEq.rfl zero_le_one hφ
  have hL : (∫ x in (0 : ℝ)..1, ((_root_.deriv φ x : ℝ) : ℂ) * (u : ℝ → ℂ) x) =
      ∫ x in (0 : ℝ)..1, _root_.deriv φ x • rep x := by
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      integral_Ioc_eq_integral_Ioo, integral_Ioc_eq_integral_Ioo]
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_Ioo_of_ae_unitInterval hae] with x hx
    rw [hx, Complex.real_smul]
  have hR : (∫ x in (0 : ℝ)..1, (φ x : ℂ) * (du : ℝ → ℂ) x) =
      ∫ x in (0 : ℝ)..1, φ x • (du : ℝ → ℂ) x := by
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [Complex.real_smul]
  rw [hL, hR, hibp, Complex.real_smul, Complex.real_smul]

private def sinModeReal (m : ℕ) (x : ℝ) : ℝ :=
  Real.sqrt 2 * Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)

private def cosModeReal (m : ℕ) (x : ℝ) : ℝ :=
  match m with
  | 0 => 1
  | k + 1 => Real.sqrt 2 * Real.cos (Real.pi * ((k + 1 : ℕ) : ℝ) * x)

private lemma ofReal_sinModeReal (m : ℕ) (x : ℝ) :
    (sinModeReal m x : ℂ) = modeEigenfun .dirichlet m x := by
  simp [sinModeReal, modeEigenfun_dirichlet, dirichletEigenfun_apply]

private lemma ofReal_cosModeReal (m : ℕ) (x : ℝ) :
    (cosModeReal m x : ℂ) = modeEigenfun .neumann m x := by
  cases m with
  | zero =>
    simp [cosModeReal, modeEigenfun_neumann, neumannEigenfun_zero]
  | succ k =>
    simp [cosModeReal, modeEigenfun_neumann, neumannEigenfun_ne_zero (Nat.succ_ne_zero k)]

private lemma contDiff_sinModeReal (m : ℕ) : ContDiff ℝ 1 (sinModeReal m) := by
  unfold sinModeReal
  fun_prop

private lemma contDiff_cosModeReal (m : ℕ) : ContDiff ℝ 1 (cosModeReal m) := by
  cases m with
  | zero =>
    change ContDiff ℝ 1 (fun _ : ℝ ↦ (1 : ℝ))
    exact contDiff_const
  | succ k =>
    change ContDiff ℝ 1 (fun x : ℝ ↦ Real.sqrt 2 * Real.cos (Real.pi * ((k + 1 : ℕ) : ℝ) * x))
    fun_prop

private lemma deriv_sinModeReal (m : ℕ) (x : ℝ) :
    deriv (sinModeReal m) x = (Real.pi * ((m + 1 : ℕ) : ℝ)) * cosModeReal (m + 1) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * ((m + 1 : ℕ) : ℝ) * t)
      (Real.pi * ((m + 1 : ℕ) : ℝ)) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.pi * ((m + 1 : ℕ) : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * t))
      (Real.cos (Real.pi * ((m + 1 : ℕ) : ℝ) * x) * (Real.pi * ((m + 1 : ℕ) : ℝ))) x :=
    (Real.hasDerivAt_sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x)).comp x h1
  have h3 : HasDerivAt (sinModeReal m)
      (Real.sqrt 2 * (Real.cos (Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
        (Real.pi * ((m + 1 : ℕ) : ℝ)))) x :=
    h2.const_mul (Real.sqrt 2)
  rw [h3.deriv, cosModeReal]
  ring

private lemma deriv_cosModeReal_succ (m : ℕ) (x : ℝ) :
    deriv (cosModeReal (m + 1)) x = -(Real.pi * ((m + 1 : ℕ) : ℝ)) * sinModeReal m x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * ((m + 1 : ℕ) : ℝ) * t)
      (Real.pi * ((m + 1 : ℕ) : ℝ)) x := by
    simpa using (hasDerivAt_id x).const_mul (Real.pi * ((m + 1 : ℕ) : ℝ))
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos (Real.pi * ((m + 1 : ℕ) : ℝ) * t))
      (-Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x) * (Real.pi * ((m + 1 : ℕ) : ℝ))) x :=
    (Real.hasDerivAt_cos (Real.pi * ((m + 1 : ℕ) : ℝ) * x)).comp x h1
  have h3 : HasDerivAt (cosModeReal (m + 1))
      (Real.sqrt 2 * (-Real.sin (Real.pi * ((m + 1 : ℕ) : ℝ) * x) *
        (Real.pi * ((m + 1 : ℕ) : ℝ)))) x :=
    h2.const_mul (Real.sqrt 2)
  rw [h3.deriv, sinModeReal]
  ring

private lemma sinModeReal_endpoints (m : ℕ) :
    sinModeReal m 0 = 0 ∧ sinModeReal m 1 = 0 := by
  refine ⟨by simp [sinModeReal], ?_⟩
  simp only [sinModeReal, mul_one]
  rw [mul_comm Real.pi, Real.sin_nat_mul_pi, mul_zero]

/-- One-step weak-derivative integration by parts against the Dirichlet basis:
for any $u, u' \in L^2(0, 1)$ with $u' = \partial u$ weakly on $(0, 1)$ and continuous
representative $\mathrm{rep}$ of $u$ on $[0, 1]$,
$$\langle e_m^D, u' \rangle = -\pi (m + 1) \langle e_{m+1}^N, u \rangle.$$ -/
theorem inner_dirichlet_weakDeriv {u du : L2UnitInterval} {rep : ℝ → ℂ}
    (hcont : ContinuousOn rep (Set.Icc (0 : ℝ) 1))
    (hae : (u : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      rep (du : ℝ → ℂ) 1) (m : ℕ) :
    ⟪modeEigenLp .dirichlet m, du⟫_ℂ =
      -((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ := by
  have hibp := inner_modeEigenLp_weakDeriv_ibp hcont hae hw (contDiff_sinModeReal m)
  rcases sinModeReal_endpoints m with ⟨h0, h1⟩
  rw [h0, h1, Complex.ofReal_zero, zero_mul, zero_mul, sub_self, zero_sub] at hibp
  have hL : (∫ x in (0 : ℝ)..1, ((deriv (sinModeReal m) x : ℝ) : ℂ) * (u : ℝ → ℂ) x) =
      ((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ := by
    rw [inner_modeEigenLp_eq_intervalIntegral .neumann (m + 1) u,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [deriv_sinModeReal, Complex.ofReal_mul, ofReal_cosModeReal, mul_assoc]
  have hR : (∫ x in (0 : ℝ)..1, (sinModeReal m x : ℂ) * (du : ℝ → ℂ) x) =
      ⟪modeEigenLp .dirichlet m, du⟫_ℂ := by
    rw [inner_modeEigenLp_eq_intervalIntegral .dirichlet m du]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [ofReal_sinModeReal]
  rw [hL, hR] at hibp
  linear_combination hibp

/-- One-step weak-derivative integration by parts against the constant Neumann mode under
Dirichlet endpoint vanishing $\mathrm{rep}(0) = \mathrm{rep}(1) = 0$:
$\langle e_0^N, u' \rangle = 0$. -/
theorem inner_neumann_zero_weakDeriv {u du : L2UnitInterval} {rep : ℝ → ℂ}
    (hcont : ContinuousOn rep (Set.Icc (0 : ℝ) 1))
    (hae : (u : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      rep (du : ℝ → ℂ) 1)
    (hbdry : rep 0 = 0 ∧ rep 1 = 0) :
    ⟪modeEigenLp .neumann 0, du⟫_ℂ = 0 := by
  have hibp := inner_modeEigenLp_weakDeriv_ibp hcont hae hw (contDiff_cosModeReal 0)
  have hd0 : ∀ x, deriv (cosModeReal 0) x = 0 := fun x ↦ by
    change deriv (fun _ : ℝ ↦ (1 : ℝ)) x = 0
    exact deriv_const x (1 : ℝ)
  have hL : (∫ x in (0 : ℝ)..1, ((deriv (cosModeReal 0) x : ℝ) : ℂ) * (u : ℝ → ℂ) x) = 0 := by
    simp [hd0]
  have hR : (∫ x in (0 : ℝ)..1, (cosModeReal 0 x : ℂ) * (du : ℝ → ℂ) x) =
      ⟪modeEigenLp .neumann 0, du⟫_ℂ := by
    rw [inner_modeEigenLp_eq_intervalIntegral .neumann 0 du]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [ofReal_cosModeReal]
  rw [hL, hR, hbdry.1, hbdry.2, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  linear_combination hibp

/-- One-step weak-derivative integration by parts against the higher Neumann modes under
Dirichlet endpoint vanishing $\mathrm{rep}(0) = \mathrm{rep}(1) = 0$:
$\langle e_{m+1}^N, u' \rangle = \pi (m + 1) \langle e_m^D, u \rangle$. -/
theorem inner_neumann_succ_weakDeriv {u du : L2UnitInterval} {rep : ℝ → ℂ}
    (hcont : ContinuousOn rep (Set.Icc (0 : ℝ) 1))
    (hae : (u : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      rep (du : ℝ → ℂ) 1)
    (hbdry : rep 0 = 0 ∧ rep 1 = 0) (m : ℕ) :
    ⟪modeEigenLp .neumann (m + 1), du⟫_ℂ =
      ((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .dirichlet m, u⟫_ℂ := by
  have hibp := inner_modeEigenLp_weakDeriv_ibp hcont hae hw (contDiff_cosModeReal (m + 1))
  rw [hbdry.1, hbdry.2, mul_zero, mul_zero, sub_self, zero_sub] at hibp
  have hL : (∫ x in (0 : ℝ)..1, ((deriv (cosModeReal (m + 1)) x : ℝ) : ℂ) * (u : ℝ → ℂ) x) =
      -((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .dirichlet m, u⟫_ℂ := by
    rw [inner_modeEigenLp_eq_intervalIntegral .dirichlet m u,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [deriv_cosModeReal_succ, Complex.ofReal_mul, Complex.ofReal_neg, ofReal_sinModeReal]
    ring
  have hR : (∫ x in (0 : ℝ)..1, (cosModeReal (m + 1) x : ℂ) * (du : ℝ → ℂ) x) =
      ⟪modeEigenLp .neumann (m + 1), du⟫_ℂ := by
    rw [inner_modeEigenLp_eq_intervalIntegral .neumann (m + 1) du]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [ofReal_cosModeReal]
  rw [hL, hR] at hibp
  linear_combination hibp

/-! ### Section 3: Exact Fourier Coefficients of Weak Derivatives -/

/-- Exact $m$-th Fourier coefficient of the $r$-th weak derivative $u^{(r)}$ in the
`shiftedBoundaryType bc r` Hilbert basis, determined by the Fourier coefficients of $u$. -/
def weakDerivFourierCoeff (bc : BoundaryType) (r : ℕ) (u : L2UnitInterval) (m : ℕ) : ℂ :=
  match bc with
  | .dirichlet =>
    if Even r then
      (-1 : ℂ) ^ (r / 2) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
        ⟪modeEigenLp .dirichlet m, u⟫_ℂ
    else
      match m with
      | 0 => 0
      | m' + 1 =>
        (-1 : ℂ) ^ (r / 2) * ((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
          ⟪modeEigenLp .dirichlet m', u⟫_ℂ
  | .neumann =>
    if Even r then
      match m with
      | 0 => if r = 0 then ⟪modeEigenLp .neumann 0, u⟫_ℂ else 0
      | m' + 1 =>
        (-1 : ℂ) ^ (r / 2) * ((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
          ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ
    else
      (-1 : ℂ) ^ (r / 2 + 1) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
        ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ

theorem weakDerivFourierCoeff_def (bc : BoundaryType) (r : ℕ) (u : L2UnitInterval) (m : ℕ) :
    weakDerivFourierCoeff bc r u m =
      match bc with
      | .dirichlet =>
        if Even r then
          (-1 : ℂ) ^ (r / 2) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
            ⟪modeEigenLp .dirichlet m, u⟫_ℂ
        else
          match m with
          | 0 => 0
          | m' + 1 =>
            (-1 : ℂ) ^ (r / 2) * ((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
              ⟪modeEigenLp .dirichlet m', u⟫_ℂ
      | .neumann =>
        if Even r then
          match m with
          | 0 => if r = 0 then ⟪modeEigenLp .neumann 0, u⟫_ℂ else 0
          | m' + 1 =>
            (-1 : ℂ) ^ (r / 2) * ((Real.pi * ((m' + 1 : ℕ) : ℝ)) ^ r : ℂ) *
              ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ
        else
          (-1 : ℂ) ^ (r / 2 + 1) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
            ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ := by rfl

private lemma deriv_fourier_step_dirichlet {u du : L2UnitInterval} {rep : ℝ → ℂ}
    (hcont : ContinuousOn rep (Set.Icc (0 : ℝ) 1))
    (hae : (u : ℝ → ℂ) =ᵐ[unitIntervalMeasure] rep)
    (hw : TauCeti.HasWeakLineDerivOn volume ⟨Set.Ioo (0 : ℝ) 1, isOpen_Ioo⟩
      rep (du : ℝ → ℂ) 1)
    (hbdry : rep 0 = 0 ∧ rep 1 = 0) :
    ⟪modeEigenLp .neumann 0, du⟫_ℂ = 0 ∧
      ∀ m : ℕ, ⟪modeEigenLp .neumann (m + 1), du⟫_ℂ =
        ((Real.pi * ((m + 1 : ℕ) : ℝ) : ℝ) : ℂ) * ⟪modeEigenLp .dirichlet m, u⟫_ℂ :=
  ⟨inner_neumann_zero_weakDeriv hcont hae hw hbdry,
    inner_neumann_succ_weakDeriv hcont hae hw hbdry⟩

theorem inner_modeEigenLp_weakDerivChain_dirichlet {n : ℕ} {u : L2UnitInterval}
    {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain n u d rep) (hbc : SatisfiesBoundaryCond .dirichlet n rep) :
    ∀ r ≤ n,
      (Even r → ∀ m : ℕ, ⟪modeEigenLp .dirichlet m, d r⟫_ℂ =
        (-1 : ℂ) ^ (r / 2) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
          ⟪modeEigenLp .dirichlet m, u⟫_ℂ) ∧
      (Odd r → ⟪modeEigenLp .neumann 0, d r⟫_ℂ = 0 ∧
        ∀ m : ℕ, ⟪modeEigenLp .neumann (m + 1), d r⟫_ℂ =
          (-1 : ℂ) ^ (r / 2) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
            ⟪modeEigenLp .dirichlet m, u⟫_ℂ) := by
  rw [hasWeakDerivChain_def] at hchain
  rw [satisfiesBoundaryCond_def] at hbc
  intro r hr
  induction r with
  | zero =>
    refine ⟨fun _ m ↦ ?_, fun hodd ↦ (Nat.not_odd_zero hodd).elim⟩
    rw [hchain.1]
    simp
  | succ r ih =>
    have hr_lt : r < n := Nat.lt_of_succ_le hr
    have ih' := ih hr_lt.le
    obtain ⟨hcont, hae, hw⟩ := hchain.2 r hr_lt
    refine ⟨fun heven m ↦ ?_, fun hodd ↦ ?_⟩
    · have hodd_r : Odd r := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      have hprev := (ih'.2 hodd_r).2 m
      rw [inner_dirichlet_weakDeriv hcont hae hw m, hprev]
      have hdiv : (r + 1) / 2 = r / 2 + 1 := by
        rcases hodd_r with ⟨j, rfl⟩
        omega
      rw [hdiv, pow_succ, pow_succ]
      push_cast
      ring
    · have heven_r : Even r := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      rcases heven_r with ⟨j, rfl⟩
      have h2j : 2 * j < n := by omega
      have hbdry : rep (j + j) 0 = 0 ∧ rep (j + j) 1 = 0 := by
        have := hbc j h2j
        simpa only [two_mul] using this
      have hstep := deriv_fourier_step_dirichlet hcont hae hw hbdry
      refine ⟨hstep.1, fun m ↦ ?_⟩
      rw [hstep.2 m, ih'.1 ⟨j, rfl⟩ m]
      have hdiv1 : (j + j + 1) / 2 = j := by omega
      have hdiv2 : (j + j) / 2 = j := by omega
      rw [hdiv1, hdiv2, pow_succ]
      push_cast
      ring

theorem inner_modeEigenLp_weakDerivChain_neumann {n : ℕ} {u : L2UnitInterval}
    {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain n u d rep) (hbc : SatisfiesBoundaryCond .neumann n rep) :
    ∀ r ≤ n,
      (Even r → (0 < r → ⟪modeEigenLp .neumann 0, d r⟫_ℂ = 0) ∧
        ∀ m : ℕ, ⟪modeEigenLp .neumann (m + 1), d r⟫_ℂ =
          (-1 : ℂ) ^ (r / 2) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
            ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ) ∧
      (Odd r → ∀ m : ℕ, ⟪modeEigenLp .dirichlet m, d r⟫_ℂ =
        (-1 : ℂ) ^ (r / 2 + 1) * ((Real.pi * ((m + 1 : ℕ) : ℝ)) ^ r : ℂ) *
          ⟪modeEigenLp .neumann (m + 1), u⟫_ℂ) := by
  rw [hasWeakDerivChain_def] at hchain
  rw [satisfiesBoundaryCond_def] at hbc
  intro r hr
  induction r with
  | zero =>
    refine ⟨fun _ ↦ ⟨fun h0 ↦ (Nat.lt_irrefl 0 h0).elim, fun m ↦ ?_⟩,
      fun hodd ↦ (Nat.not_odd_zero hodd).elim⟩
    rw [hchain.1]
    simp
  | succ r ih =>
    have hr_lt : r < n := Nat.lt_of_succ_le hr
    have ih' := ih hr_lt.le
    obtain ⟨hcont, hae, hw⟩ := hchain.2 r hr_lt
    refine ⟨fun heven ↦ ?_, fun hodd m ↦ ?_⟩
    · have hodd_r : Odd r := Nat.not_even_iff_odd.mp (Nat.even_add_one.mp heven)
      rcases hodd_r with ⟨j, rfl⟩
      have hbdry : rep (2 * j + 1) 0 = 0 ∧ rep (2 * j + 1) 1 = 0 := hbc j hr_lt
      have hstep := deriv_fourier_step_dirichlet hcont hae hw hbdry
      refine ⟨fun _ ↦ hstep.1, fun m ↦ ?_⟩
      rw [hstep.2 m, ih'.2 ⟨j, rfl⟩ m]
      have hdiv1 : (2 * j + 1 + 1) / 2 = j + 1 := by omega
      have hdiv2 : (2 * j + 1) / 2 = j := by omega
      rw [hdiv1, hdiv2, pow_succ]
      push_cast
      ring
    · have heven_r : Even r := Nat.not_odd_iff_even.mp (Nat.odd_add_one.mp hodd)
      rw [inner_dirichlet_weakDeriv hcont hae hw m, (ih'.1 heven_r).2 m]
      rcases heven_r with ⟨j, rfl⟩
      have hdiv1 : (j + j + 1) / 2 = j := by omega
      have hdiv2 : (j + j) / 2 = j := by omega
      rw [hdiv1, hdiv2, pow_succ, pow_succ]
      push_cast
      ring

/-- Every weak derivative $d_r$ ($r \le n$) in a Sobolev chain satisfying `SatisfiesBoundaryCond`
has its Fourier coefficients in `shiftedBoundaryType bc r` determined exactly by $u$. -/
theorem weakDerivChain_fourier_eq (bc : BoundaryType) {n : ℕ}
    {u : L2UnitInterval} {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain n u d rep) (hbc : SatisfiesBoundaryCond bc n rep)
    {r : ℕ} (hr : r ≤ n) (m : ℕ) :
    ⟪modeEigenLp (shiftedBoundaryType bc r) m, d r⟫_ℂ =
      weakDerivFourierCoeff bc r u m := by
  have hd0 : d 0 = u := ((hasWeakDerivChain_def ..).mp hchain).1
  cases bc with
  | dirichlet =>
    have hdir := inner_modeEigenLp_weakDerivChain_dirichlet hchain hbc r hr
    by_cases hev : Even r
    · simp only [shiftedBoundaryType_def, weakDerivFourierCoeff_def, hev, ↓reduceIte]
      exact hdir.1 hev m
    · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
      simp only [shiftedBoundaryType_def, weakDerivFourierCoeff_def, hev, ↓reduceIte,
        dualBoundaryType_dirichlet]
      cases m with
      | zero => exact (hdir.2 hodd).1
      | succ m' => exact (hdir.2 hodd).2 m'
  | neumann =>
    have hneu := inner_modeEigenLp_weakDerivChain_neumann hchain hbc r hr
    by_cases hev : Even r
    · simp only [shiftedBoundaryType_def, weakDerivFourierCoeff_def, hev, ↓reduceIte]
      cases m with
      | zero =>
        by_cases hr0 : r = 0
        · subst hr0
          simp [hd0]
        · simp only [hr0, ↓reduceIte]
          exact (hneu.1 hev).1 (Nat.pos_of_ne_zero hr0)
      | succ m' => exact (hneu.1 hev).2 m'
    · have hodd : Odd r := Nat.not_even_iff_odd.mp hev
      simp only [shiftedBoundaryType_def, weakDerivFourierCoeff_def, hev, ↓reduceIte,
        dualBoundaryType_neumann]
      exact hneu.2 hodd m

/-- Fourier action of the even-order differential expression $(-1)^k u^{(2k)}$ on any
$2k$-th order Sobolev chain satisfying `SatisfiesBoundaryCond bc (2 * k)`. -/
theorem inner_modeEigenLp_even_weakDeriv (bc : BoundaryType) (k : ℕ)
    {u : L2UnitInterval} {d : ℕ → L2UnitInterval} {rep : ℕ → ℝ → ℂ}
    (hchain : HasWeakDerivChain (2 * k) u d rep)
    (hbc : SatisfiesBoundaryCond bc (2 * k) rep) (m : ℕ) :
    ⟪modeEigenLp bc m, (-1 : ℂ) ^ k • d (2 * k)⟫_ℂ =
      (modeEigenvalue bc k m : ℂ) * ⟪modeEigenLp bc m, u⟫_ℂ := by
  have hd0 : d 0 = u := ((hasWeakDerivChain_def ..).mp hchain).1
  rw [inner_smul_right, modeEigenvalue_def, unperturbedEigenvalue_def]
  have hneg : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  cases bc with
  | dirichlet =>
    have h := (inner_modeEigenLp_weakDerivChain_dirichlet hchain hbc (2 * k) le_rfl).1
      (even_two_mul k) m
    rw [h, Nat.mul_div_right k zero_lt_two, modeNatIndex_dirichlet]
    push_cast
    calc (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * (↑Real.pi * (↑m + 1)) ^ (2 * k) *
            ⟪modeEigenLp .dirichlet m, u⟫_ℂ)
        = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (↑Real.pi * (↑m + 1)) ^ (2 * k) *
            ⟪modeEigenLp .dirichlet m, u⟫_ℂ := by ring
      _ = (↑Real.pi * (↑m + 1)) ^ (2 * k) * ⟪modeEigenLp .dirichlet m, u⟫_ℂ := by
          rw [hneg, one_mul]
  | neumann =>
    have hpair := (inner_modeEigenLp_weakDerivChain_neumann hchain hbc (2 * k) le_rfl).1
      (even_two_mul k)
    cases m with
    | zero =>
      rw [modeNatIndex_neumann, Nat.cast_zero, mul_zero]
      cases k with
      | zero =>
        rw [mul_zero, hd0]
        simp
      | succ k' =>
        have h0 : ⟪modeEigenLp .neumann 0, d (2 * (k' + 1))⟫_ℂ = 0 := hpair.1 (by omega)
        rw [h0, mul_zero, zero_pow (by omega), Complex.ofReal_zero, zero_mul]
    | succ m' =>
      rw [hpair.2 m', Nat.mul_div_right k zero_lt_two, modeNatIndex_neumann]
      push_cast
      calc (-1 : ℂ) ^ k * ((-1 : ℂ) ^ k * (↑Real.pi * (↑m' + 1)) ^ (2 * k) *
              ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ)
          = ((-1 : ℂ) ^ k * (-1 : ℂ) ^ k) * (↑Real.pi * (↑m' + 1)) ^ (2 * k) *
              ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ := by ring
        _ = (↑Real.pi * (↑m' + 1)) ^ (2 * k) * ⟪modeEigenLp .neumann (m' + 1), u⟫_ℂ := by
            rw [hneg, one_mul]

end Papers.arxiv_2606_21263
