module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Arnold, Stefan Egger, "Connection of
   hypocoercivity and hypocontractivity via the $θ$-methods", arXiv:2605.30197 (v2),
   https://arxiv.org/abs/2605.30197. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Semigroups.HypocoercivityShortTime
public import Papers.arxiv_2605_30197.Defs
public import Papers.arxiv_2605_30197.ThetaMethods

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Analysis.Asymptotics.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Data.Nat.Choose.Sum

/-!
# Continuous–Discrete Spectral Bridge and Midpoint Rule Equivalence (Theorems 1–3, Remark 2)

Formalization of Equations `(ODE)` and `(theta1)`–`(theta2)`, the Spectral Remarks
(`sec:prelim`), Theorems 1–3, and Remark 2 (`main.tex:144-150, 172-187, 197, 344-350`) of Arnold
and Egger, "Connection of hypocoercivity and hypocontractivity via the $\theta$-methods"
(`arXiv:2605.30197v2`):

1. **Continuous ODE and discrete iterated recurrence**: solution existence and uniqueness for
   $\dot x = -B x$, iterated $\theta$-method representation $x_k = D^k x_0$, trivial kernel of
   hypocoercive operators, and the spectral characterization $\sigma(-B) \subseteq \mathbb{H}$.
2. **Theorem 1 (Short-time semigroup asymptotic)**: equivalence of hypocoercivity to short-time
   norm decay $1 - c t^a + o(t^a)$ as $t \to 0^+$ with $a = 2 m_{HC} + 1$.
3. **Theorem 2 (Discrete HC-index characterization)**: existence, uniqueness, and norm-power
   characterization $\Vert D^j \Vert = 1$ ($1 \le j \le m_{dHC}$) and
   $\Vert D^{m_{dHC}+1}\Vert < 1$.
4. **Theorem 3 (Midpoint rule $\theta = 1/2$ bridge) and general-$\theta$ spectral mapping**:
   spectral radius and open-unit-disk spectral characterizations of hypocontractivity, Möbius
   spectral mapping $\sigma(D) = M_{\theta,\tau}(\sigma(-B))$, equivalence of hypocoercivity and
   hypocontractivity, equivalence of semi-dissipativity and semi-contractivity, and equality of
   continuous and discrete indices $m_{HC}(B) = m_{dHC}(D)$.
5. **Remark 2 (Small-step hypocontractivity for $0 \le \theta < 1/2$)**: hypocontractivity of
   $D = M_{\theta,\tau}(-B)$ for all sufficiently small $\tau > 0$ (and failure of
   semi-contractivity when $m_{HC}(B) > 0$), plus non-vacuity witnesses for $m = 0$, $m = 1$, and
   Remark 2.

## Main declarations

* `Papers.«arxiv-2605.30197».ode_solution_hasDerivAt`,
  `Papers.«arxiv-2605.30197».ode_solution_unique`,
  `Papers.«arxiv-2605.30197».thetaMethod_iterated_recurrence`,
  `Papers.«arxiv-2605.30197».hypocoercive_ker_eq_bot`,
  `Papers.«arxiv-2605.30197».spectral_remark_isHypocoercive_iff`
* `Papers.«arxiv-2605.30197».theorem1_isHypocoercive_iff_shortTime`,
  `Papers.«arxiv-2605.30197».theorem1_shortTime_exponent_eq`,
  `Papers.«arxiv-2605.30197».theorem1_hypocoercive_shortTime`
* `Papers.«arxiv-2605.30197».exists_hasDHCIndex_of_isHypocontractive`,
  `Papers.«arxiv-2605.30197».theorem2_hasDHCIndex_iff_of_isSemiContractive`,
  `Papers.«arxiv-2605.30197».theorem2_hasDHCIndex_iff`
* `Papers.«arxiv-2605.30197».isHypocontractive_iff_spectralRadius_lt_one`,
  `Papers.«arxiv-2605.30197».spectral_remark_isHypocontractive_iff`,
  `Papers.«arxiv-2605.30197».spectrum_mobiusThetaOp_half`,
  `Papers.«arxiv-2605.30197».spectrum_thetaMethodOp`,
  `Papers.«arxiv-2605.30197».isHypocontractive_thetaMethodOp_half_iff`
* `Papers.«arxiv-2605.30197».theorem3_i_hypocoercive_iff_hypocontractive`,
  `Papers.«arxiv-2605.30197».theorem3_i_hypocoercive_iff_hypocontractive_of_notMem_spectrum`,
  `Papers.«arxiv-2605.30197».theorem3_ii_semiDissipative_iff_semiContractive`,
  `Papers.«arxiv-2605.30197».theorem3_ii_semiDissipative_iff_semiContractive_of_notMem_spectrum`,
  `Papers.«arxiv-2605.30197».hasHCIndex_iff_hasDHCIndex_half`,
  `Papers.«arxiv-2605.30197».theorem3_iii_exists_eq_index`,
  `Papers.«arxiv-2605.30197».theorem3_iii_eq_of_hasHCIndex`
* `Papers.«arxiv-2605.30197».remark2_small_step_hypocontractive`,
  `Papers.«arxiv-2605.30197».remark2_small_step_hypocontractive_not_semiContractive`
* `Papers.«arxiv-2605.30197».witness_theorem1_3_one_id`,
  `Papers.«arxiv-2605.30197».witness_theorem1_3_fin2_hcIndex_one`,
  `Papers.«arxiv-2605.30197».witness_remark2_fin2`
-/

public section

noncomputable section

namespace Papers.arxiv_2605_30197

open Complex Filter Metric Set Topology
open scoped InnerProductSpace ENNReal Polynomial

/-! ### Continuous ODE, iterated recurrence, kernel, and spectral remark -/

section ODEAndPreliminaries

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma restrictScalars_exp_real [CompleteSpace H] (A : H →L[ℂ] H) (t : ℝ) :
    NormedSpace.exp (t • A.restrictScalars ℝ) =
      (NormedSpace.exp ((t : ℂ) • A)).restrictScalars ℝ := by
  let _i : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  let φ : (H →L[ℂ] H) →+* (H →L[ℝ] H) :=
    { toFun := fun C ↦ C.restrictScalars ℝ
      map_one' := by ext x; rfl
      map_mul' := by intro C D; ext x; rfl
      map_zero' := by ext x; rfl
      map_add' := by intro C D; ext x; rfl }
  have hφ : Continuous φ := by
    change Continuous (fun C : H →L[ℂ] H ↦ C.restrictScalars ℝ)
    exact (ContinuousLinearMap.restrictScalarsIsometry ℂ H H ℝ ℝ).continuous
  have h := NormedSpace.map_exp φ hφ ((t : ℂ) • A)
  have hsmul : φ ((t : ℂ) • A) = t • φ A := by ext x; rfl
  rw [hsmul] at h
  exact h.symm

/-- For every `B : H →L[ℂ] H` and initial datum `x₀ : H`, `t ↦ exp (-t B) x₀` solves the
initial value problem `x' = -B (x t)`, `x 0 = x₀`. -/
theorem ode_solution_hasDerivAt [CompleteSpace H] (B : H →L[ℂ] H) (x₀ : H) :
    let x : ℝ → H := fun t ↦ NormedSpace.exp (-(t : ℂ) • B) x₀
    x 0 = x₀ ∧ ∀ t : ℝ, HasDerivAt x (-B (x t)) t := by
  let _i : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  refine ⟨by simp, fun t ↦ ?_⟩
  have h1 := _root_.hasDerivAt_exp_smul_const ((-B).restrictScalars ℝ) t
  have h2 := h1.clm_apply (hasDerivAt_const t x₀)
  have hcomm : NormedSpace.exp (t • (-B).restrictScalars ℝ) * (-B).restrictScalars ℝ =
      (-B).restrictScalars ℝ * NormedSpace.exp (t • (-B).restrictScalars ℝ) :=
    ((Commute.refl ((-B).restrictScalars ℝ)).smul_left t).exp_left
  have heq : (fun u : ℝ ↦ NormedSpace.exp (u • (-B).restrictScalars ℝ) x₀) =
      fun u : ℝ ↦ NormedSpace.exp (-(u : ℂ) • B) x₀ := by
    ext u
    rw [restrictScalars_exp_real]
    simp only [ContinuousLinearMap.coe_restrictScalars', smul_neg, ← neg_smul]
  have hval : (NormedSpace.exp (t • (-B).restrictScalars ℝ) * (-B).restrictScalars ℝ) x₀ +
        NormedSpace.exp (t • (-B).restrictScalars ℝ) 0 =
      -B (NormedSpace.exp (-(t : ℂ) • B) x₀) := by
    rw [map_zero, add_zero, hcomm]
    change (-B) ((NormedSpace.exp (t • (-B).restrictScalars ℝ)) x₀) = _
    rw [restrictScalars_exp_real, ContinuousLinearMap.coe_restrictScalars',
      smul_neg, ← neg_smul, neg_apply]
  rw [heq, hval] at h2
  exact h2

/-- Uniqueness of solutions to the linear evolution equation `y' = -B (y t)` with `y 0 = x₀`. -/
theorem ode_solution_unique [CompleteSpace H] (B : H →L[ℂ] H) (x₀ : H) {y : ℝ → H}
    (hy0 : y 0 = x₀) (hyd : ∀ t : ℝ, HasDerivAt y (-B (y t)) t) :
    ∀ t : ℝ, y t = NormedSpace.exp (-(t : ℂ) • B) x₀ := by
  let _i : Module ℚ H := Module.compHom H (algebraMap ℚ ℂ)
  let +nondep : NormedAlgebra ℚ (H →L[ℂ] H) := .restrictScalars ℚ ℂ _
  let +nondep : NormedAlgebra ℚ (H →L[ℝ] H) := .restrictScalars ℚ ℝ _
  let g : ℝ → H := fun s ↦ NormedSpace.exp ((s : ℂ) • B) (y s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have h1 := _root_.hasDerivAt_exp_smul_const (B.restrictScalars ℝ) s
    have h2 := h1.clm_apply (hyd s)
    have heq : (fun u : ℝ ↦ NormedSpace.exp (u • B.restrictScalars ℝ) (y u)) = g := by
      ext u
      rw [restrictScalars_exp_real]
      rfl
    have hval : (NormedSpace.exp (s • B.restrictScalars ℝ) * B.restrictScalars ℝ) (y s) +
          NormedSpace.exp (s • B.restrictScalars ℝ) (-B (y s)) = 0 := by
      rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_restrictScalars', restrictScalars_exp_real,
        ContinuousLinearMap.coe_restrictScalars', map_neg, add_neg_cancel]
    rw [heq, hval] at h2
    exact h2
  have hg_diff : Differentiable ℝ g := fun s ↦ (hg_deriv s).differentiableAt
  have hg_zero : ∀ s : ℝ, deriv g s = 0 := fun s ↦ (hg_deriv s).deriv
  intro t
  have hgt : g t = g 0 := is_const_of_deriv_eq_zero hg_diff hg_zero t 0
  have hg0 : g 0 = x₀ := by simp [g, hy0]
  rw [hg0] at hgt
  have happly := congrArg (fun v : H ↦ NormedSpace.exp (-(t : ℂ) • B) v) hgt
  have hcomm : Commute (-(t : ℂ) • B) ((t : ℂ) • B) :=
    ((Commute.refl B).smul_left _).smul_right _
  have hcancel : NormedSpace.exp (-(t : ℂ) • B) * NormedSpace.exp ((t : ℂ) • B) =
      (1 : H →L[ℂ] H) := by
    rw [← NormedSpace.exp_add_of_commute hcomm, ← add_smul, neg_add_cancel, zero_smul,
      NormedSpace.exp_zero]
  calc y t = (1 : H →L[ℂ] H) (y t) := rfl
    _ = (NormedSpace.exp (-(t : ℂ) • B) * NormedSpace.exp ((t : ℂ) • B)) (y t) := by
        rw [hcancel]
    _ = NormedSpace.exp (-(t : ℂ) • B) (g t) := rfl
    _ = NormedSpace.exp (-(t : ℂ) • B) x₀ := happly

/-- Iterated solution formula `x k = (thetaMethodOp θ τ B ^ k) (x 0)` for any sequence
satisfying the one-step $\theta$-method recurrence when `τ ≠ 0` and `1 + θ τ B` is invertible. -/
theorem thetaMethod_iterated_recurrence {θ τ : ℝ} (hτ : τ ≠ 0) {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B)) {x : ℕ → H}
    (hrec : ∀ k : ℕ, ((τ⁻¹ : ℝ) : ℂ) • (x (k + 1) - x k) =
      -B (((θ : ℝ) : ℂ) • x (k + 1) + ((1 - θ : ℝ) : ℂ) • x k)) :
    ∀ k : ℕ, x k = (thetaMethodOp θ τ B ^ k) (x 0) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep := (thetaMethod_recurrence_iff hτ hunit (x k) (x (k + 1))).mp (hrec k)
    rw [hstep, ih, pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]

/-- Every hypocoercive bounded operator has trivial kernel. -/
theorem hypocoercive_ker_eq_bot [CompleteSpace H] {B : H →L[ℂ] H} (hB : B.IsHypocoercive) :
    LinearMap.ker B.toLinearMap = ⊥ := by
  obtain ⟨u, hu⟩ := hB.isUnit
  rw [LinearMap.ker_eq_bot']
  intro x hx
  calc x = ((↑u⁻¹ : H →L[ℂ] H) * (u : H →L[ℂ] H)) x := by simp
    _ = (↑u⁻¹ : H →L[ℂ] H) (B.toLinearMap x) := by rw [hu]; rfl
    _ = 0 := by rw [hx, map_zero]

/-- Spectral characterization: `B` is hypocoercive if and only if `spectrum ℂ (-B)` lies in the
open left half-plane `{z : ℂ | z.re < 0}`. -/
theorem spectral_remark_isHypocoercive_iff [CompleteSpace H] (B : H →L[ℂ] H) :
    B.IsHypocoercive ↔ spectrum ℂ (-B) ⊆ {z : ℂ | z.re < 0} :=
  ContinuousLinearMap.isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane B

end ODEAndPreliminaries

/-! ### Short-time norm asymptotics -/

section ShortTimeAsymptotic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- For a semi-dissipative generator `-B` on a nontrivial Hilbert space, `B` is hypocoercive if
and only if `‖exp (-t B)‖ = 1 - c t^a + o(t^a)` as `t → 0⁺` for some `a, c > 0`. -/
theorem theorem1_isHypocoercive_iff_shortTime [Nontrivial H] {B : H →L[ℂ] H}
    (hB : (-B).IsSemiDissipative) :
    B.IsHypocoercive ↔ ∃ (a c : ℝ), 0 < a ∧ 0 < c ∧
      (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ a)) =o[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ a) :=
  ContinuousLinearMap.isHypocoercive_iff_shortTime_norm_exp_asymptotic hB

/-- Uniqueness of the short-time exponent: any asymptotic `1 - c t^a + o(t^a)` with `c > 0`
must have exponent `a = 2 * m + 1`, where `m` is the hypocoercivity index of `B`. -/
theorem theorem1_shortTime_exponent_eq [Nontrivial H] {B : H →L[ℂ] H} {m : ℕ}
    (hm : B.HasHCIndex m) {a c : ℝ} (hc : 0 < c)
    (ho : (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ a)) =o[𝓝[>] (0 : ℝ)]
      (fun t : ℝ ↦ t ^ a)) :
    a = (2 * m + 1 : ℝ) :=
  ContinuousLinearMap.shortTime_exponent_eq_two_mul_hcIndex_add_one hc ho hm

/-- Combined short-time characterization of hypocoercivity and uniqueness of the optimal
polynomial decay exponent `2 * m + 1`. -/
theorem theorem1_hypocoercive_shortTime [Nontrivial H] {B : H →L[ℂ] H}
    (hB : (-B).IsSemiDissipative) :
    (B.IsHypocoercive ↔ ∃ (a c : ℝ), 0 < a ∧ 0 < c ∧
      (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ a)) =o[𝓝[>] (0 : ℝ)]
        (fun t : ℝ ↦ t ^ a)) ∧
      (B.IsHypocoercive → ∃! m : ℕ, B.HasHCIndex m ∧
        (∃ c : ℝ, 0 < c ∧
          (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ (2 * m + 1)))
            =o[𝓝[>] (0 : ℝ)] (fun t : ℝ ↦ t ^ (2 * m + 1))) ∧
        ∀ (a c : ℝ), 0 < c →
          (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ a)) =o[𝓝[>] (0 : ℝ)]
            (fun t : ℝ ↦ t ^ a) → a = (2 * m + 1 : ℝ)) := by
  refine ⟨theorem1_isHypocoercive_iff_shortTime hB, fun hhyp ↦ ?_⟩
  obtain ⟨m, hm⟩ := ContinuousLinearMap.exists_hasHCIndex_of_isHypocoercive hB hhyp
  obtain ⟨c, hc_pos, ho⟩ := ContinuousLinearMap.exists_shortTime_asymptotic_of_hasHCIndex hm
  refine ⟨m, ⟨hm, ⟨c, hc_pos, ho⟩, fun a c' hc' hoa ↦
    theorem1_shortTime_exponent_eq hm hc' hoa⟩, fun m' ⟨hm', _, _⟩ ↦ hm'.unique hm⟩

end ShortTimeAsymptotic

/-! ### Existence, uniqueness, and norm-power characterization of the dHC-index -/

section DiscreteHCIndex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma exists_coercive_dhcGram_iff (D : H →L[ℂ] H) (k : ℕ) :
    (∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ dhcGram D k) ↔ ‖D ^ (k + 1)‖ < 1 := by
  have hadj : (D ^ (k + 1)).adjoint = D.adjoint ^ (k + 1) := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
  rw [dhcGram_eq_one_sub, ← hadj, ← lemma1_contractive_iff (D ^ (k + 1)), isContractive_iff]

/-- Every semi-contractive, hypocontractive bounded operator admits a unique finite discrete
hypocontractivity index. -/
theorem exists_hasDHCIndex_of_isHypocontractive {D : H →L[ℂ] H} (hsemi : IsSemiContractive D)
    (hhyp : IsHypocontractive D) :
    ∃! m : ℕ, HasDHCIndex D m := by
  obtain ⟨C, -, lam, hlam_pos, hlam_lt, hbound⟩ := (isHypocontractive_iff_norm_pow_le D).mp hhyp
  have htend : Tendsto (fun k : ℕ ↦ C * lam ^ (k + 1)) atTop (𝓝 0) := by
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one hlam_pos.le hlam_lt).comp
      (Filter.tendsto_add_atTop_nat 1)
    simpa only [Function.comp_apply, mul_zero] using hpow.const_mul C
  obtain ⟨m, hm_lt⟩ := (htend.eventually (gt_mem_nhds zero_lt_one)).exists
  have hnorm_lt : ‖D ^ (m + 1)‖ < 1 := (hbound (m + 1)).trans_lt hm_lt
  have hex : ∃ m : ℕ, HasDHCIndex D m :=
    (exists_hasDHCIndex_iff_exists_coercive hsemi).mpr
      ⟨m, (exists_coercive_dhcGram_iff D m).mpr hnorm_lt⟩
  obtain ⟨m₀, hm₀⟩ := hex
  exact ⟨m₀, hm₀, fun m' hm' ↦ hm'.unique hm₀⟩

/-- For a semi-contractive operator `D`, `HasDHCIndex D m` holds if and only if `‖D ^ j‖ = 1`
for `1 ≤ j ≤ m` and `‖D ^ (m + 1)‖ < 1`. -/
theorem theorem2_hasDHCIndex_iff_of_isSemiContractive {D : H →L[ℂ] H}
    (hsemi : IsSemiContractive D) (m : ℕ) :
    HasDHCIndex D m ↔ (∀ j ∈ Finset.Icc 1 m, ‖D ^ j‖ = 1) ∧ ‖D ^ (m + 1)‖ < 1 := by
  rw [isSemiContractive_iff] at hsemi
  have hpow_le : ∀ j : ℕ, 1 ≤ j → ‖D ^ j‖ ≤ 1 := fun j hj ↦
    (norm_pow_le' D hj).trans (pow_le_one₀ (norm_nonneg D) hsemi)
  rw [hasDHCIndex_def, and_iff_right ((isSemiContractive_iff D).mpr hsemi)]
  simp_rw [exists_coercive_dhcGram_iff]
  rw [and_comm]
  refine and_congr ?_ Iff.rfl
  constructor
  · intro h j hj
    rw [Finset.mem_Icc] at hj
    have hj_pos : 1 ≤ j := hj.1
    have hsub : j - 1 < m := by omega
    have hnot : ¬ ‖D ^ (j - 1 + 1)‖ < 1 := h (j - 1) hsub
    rw [Nat.sub_add_cancel hj_pos] at hnot
    exact le_antisymm (hpow_le j hj_pos) (not_lt.mp hnot)
  · intro h k hk hlt
    have hk_mem : k + 1 ∈ Finset.Icc 1 m := Finset.mem_Icc.mpr ⟨Nat.succ_pos k, hk⟩
    have h1 := h (k + 1) hk_mem
    linarith

/-- Existence, uniqueness, and operator-norm characterization of the discrete hypocontractivity
index for semi-contractive, hypocontractive operators. -/
theorem theorem2_hasDHCIndex_iff {D : H →L[ℂ] H} (hsemi : IsSemiContractive D)
    (hhyp : IsHypocontractive D) :
    (∃! m : ℕ, HasDHCIndex D m) ∧
      ∀ m : ℕ, HasDHCIndex D m ↔ (∀ j ∈ Finset.Icc 1 m, ‖D ^ j‖ = 1) ∧ ‖D ^ (m + 1)‖ < 1 :=
  ⟨exists_hasDHCIndex_of_isHypocontractive hsemi hhyp,
    theorem2_hasDHCIndex_iff_of_isSemiContractive hsemi⟩

end DiscreteHCIndex

/-! ### Spectral bridge and midpoint-rule equivalence -/

section MidpointRuleBridge

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- An operator `D : H →L[ℂ] H` is hypocontractive if and only if its spectral radius satisfies
`spectralRadius ℂ D < 1`. -/
theorem isHypocontractive_iff_spectralRadius_lt_one (D : H →L[ℂ] H) :
    IsHypocontractive D ↔ spectralRadius ℂ D < 1 := by
  have hrad : spectralRadius ℂ D < 1 ↔ gelfandRadius D < 1 := by
    rw [spectrum.spectralRadius_eq_gelfandRadius, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one]
  rw [hrad, isHypocontractive_iff_norm_pow_le]
  constructor
  · rintro ⟨C, _, lam, hlam_pos, hlam_lt, hbound⟩
    exact (gelfandRadius_le_of_bound (C := C) hlam_pos.le hbound).trans_lt hlam_lt
  · intro hlt
    set lam : ℝ := (gelfandRadius D + 1) / 2
    have hlam_gt : gelfandRadius D < lam := by dsimp only [lam]; linarith
    have hlam_pos : 0 < lam := (gelfandRadius_nonneg D).trans_lt hlam_gt
    have hlam_lt : lam < 1 := by dsimp only [lam]; linarith
    obtain ⟨C, -, hpow⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt D hlam_gt
    refine ⟨max C 1, le_max_right C 1, lam, hlam_pos, hlam_lt, fun k ↦ ?_⟩
    exact (hpow k).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (pow_nonneg hlam_pos.le k))

/-- Discrete-time spectral remark (`main.tex:197`, v2): a bounded operator `D : H →L[ℂ] H` is
hypocontractive if and only if `spectrum ℂ D` is contained in the open unit disk `‖z‖ < 1`. -/
theorem spectral_remark_isHypocontractive_iff (D : H →L[ℂ] H) :
    IsHypocontractive D ↔ ∀ z ∈ spectrum ℂ D, ‖z‖ < 1 := by
  rw [isHypocontractive_iff_spectralRadius_lt_one D]
  rcases subsingleton_or_nontrivial H with _ | _
  · have hrad : spectralRadius ℂ D = 0 := by
      rw [_root_.spectralRadius_eq_of_unital, _root_.spectrum.of_subsingleton]
      simp
    have hemp : spectrum ℂ D = ∅ := _root_.spectrum.of_subsingleton (a := D)
    rw [hrad, hemp]
    simp
  · constructor
    · intro hlt z hz
      have hle : (‖z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ D := by
        by_contra hnot
        exact hz (_root_.spectrum.mem_resolventSet_of_spectralRadius_lt (not_le.mp hnot))
      have hlt' : (‖z‖₊ : ℝ≥0∞) < (1 : ℝ≥0∞) := hle.trans_lt hlt
      exact_mod_cast hlt'
    · intro hlt
      obtain ⟨w, hw, hw_rad⟩ := _root_.spectrum.exists_nnNorm_eq_spectralRadius D
      rw [← hw_rad]
      exact_mod_cast hlt w hw

omit [CompleteSpace H] in
/-- Spectral mapping for the midpoint-rule Cayley transform `thetaMethodOp (1 / 2) τ B` when
`τ > 0` and `1 + (τ / 2) • B` is invertible. -/
theorem spectrum_mobiusThetaOp_half {τ : ℝ} (hτ : 0 < τ) {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((1 / 2 * τ : ℝ) : ℂ) • B)) :
    spectrum ℂ (thetaMethodOp (1 / 2) τ B) = mobiusTheta (1 / 2) τ '' spectrum ℂ (-B) := by
  set r : ℝ := τ / 2
  have hr_eq : (1 / 2 * τ : ℝ) = r := by ring
  have h1r_eq : ((1 - 1 / 2) * τ : ℝ) = r := by ring
  have hr_ne : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  set S : H →L[ℂ] H := 1 + (r : ℂ) • B
  set R : H →L[ℂ] H := 1 - (r : ℂ) • B
  set D : H →L[ℂ] H := thetaMethodOp (1 / 2) τ B
  have hS_unit : IsUnit S := by simpa only [S, ← hr_eq] using hunit
  obtain ⟨u, hu⟩ := hS_unit
  have hSu : IsUnit S := hu ▸ u.isUnit
  let T : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  have hST : S * T = 1 := by simp [T, ← hu]
  have hD_eq : D = T * R := by
    rw [show D = thetaMethodOp (1 / 2) τ B from rfl, thetaMethodOp_eq, hr_eq, h1r_eq]
    change Ring.inverse S * R = T * R
    rw [← hu, Ring.inverse_unit]
  have hSD : S * D = R := by rw [hD_eq, ← mul_assoc, hST, one_mul]
  have hnot_pole : ((2 / τ : ℝ) : ℂ) ∉ spectrum ℂ (-B) := by
    have h := (isUnit_one_add_theta_smul_iff (by norm_num : (0 : ℝ) < 1 / 2) hτ B).mp hunit
    rwa [show (1 / (1 / 2 * τ) : ℝ) = 2 / τ by ring] at h
  have hmob_ne_neg_one : ∀ z : ℂ, mobiusTheta (1 / 2) τ z ≠ -1 := by
    intro z heq
    rw [mobiusTheta_def, hr_eq, h1r_eq] at heq
    by_cases hden : 1 - (r : ℂ) * z = 0
    · rw [hden, div_zero] at heq; norm_num at heq
    · have hmul := (div_eq_iff hden).mp heq
      have h2 : (2 : ℂ) = 0 := by linear_combination hmul
      norm_num at h2
  ext w
  rw [mem_image]
  by_cases hw : w = -1
  · subst hw
    have hSw : S * ((-1 : ℂ) • (1 : H →L[ℂ] H) - D) =
        algebraMap ℂ (H →L[ℂ] H) (-2 : ℂ) := by
      rw [mul_sub, hSD, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
      ext x
      simp only [S, R, sub_apply, add_apply, smul_apply, one_apply_eq_self]
      module
    have h_isUnit_w : IsUnit ((-1 : ℂ) • (1 : H →L[ℂ] H) - D) := by
      have h2_unit : IsUnit (algebraMap ℂ (H →L[ℂ] H) (-2 : ℂ)) :=
        (Ne.isUnit (by norm_num : (-2 : ℂ) ≠ 0)).map (algebraMap ℂ (H →L[ℂ] H))
      have hleft : T * (S * ((-1 : ℂ) • (1 : H →L[ℂ] H) - D)) =
          (-1 : ℂ) • (1 : H →L[ℂ] H) - D := by
        rw [← mul_assoc, show T * S = 1 by simp [T, ← hu], one_mul]
      rw [← hleft, hSw]
      exact u⁻¹.isUnit.mul h2_unit
    have hnot_mem : (-1 : ℂ) ∉ spectrum ℂ D := by
      rw [_root_.spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one]
      exact h_isUnit_w
    constructor
    · intro hmem; exact absurd hmem hnot_mem
    · rintro ⟨z, -, hz⟩; exact absurd hz (hmob_ne_neg_one z)
  · have hw1 : w + 1 ≠ 0 := fun h ↦ hw (eq_neg_of_add_eq_zero_left h)
    set z : ℂ := ((2 / τ : ℝ) : ℂ) * ((w - 1) / (w + 1))
    have hmob_z : mobiusTheta (1 / 2) τ z = w := mobiusTheta_half_inv hτ.ne' hw
    have hprod : ((w + 1) * (r : ℂ)) * z = w - 1 := by
      have hrt : (r : ℂ) * ((2 / τ : ℝ) : ℂ) = 1 := by
        dsimp only [r]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']
      calc ((w + 1) * (r : ℂ)) * (((2 / τ : ℝ) : ℂ) * ((w - 1) / (w + 1)))
          = ((r : ℂ) * ((2 / τ : ℝ) : ℂ)) * ((w + 1) * ((w - 1) / (w + 1))) := by ring
        _ = 1 * (w - 1) := by rw [hrt, mul_div_cancel₀ _ hw1]
        _ = w - 1 := one_mul _
    have hSw : S * (w • (1 : H →L[ℂ] H) - D) =
        algebraMap ℂ (H →L[ℂ] H) ((w + 1) * (r : ℂ)) * (z • (1 : H →L[ℂ] H) - (-B)) := by
      rw [mul_sub, hSD, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
        smul_mul_assoc, one_mul, sub_neg_eq_add]
      ext x
      simp only [S, R, sub_apply, add_apply, smul_apply, one_apply_eq_self]
      calc w • (x + (r : ℂ) • B x) - (x - (r : ℂ) • B x)
          = (w - 1) • x + ((w + 1) * (r : ℂ)) • B x := by module
        _ = ((w + 1) * (r : ℂ) * z) • x + ((w + 1) * (r : ℂ)) • B x := by rw [hprod]
        _ = ((w + 1) * (r : ℂ)) • (z • x + B x) := by rw [smul_add, smul_smul]
    have hcoeff_unit : IsUnit (algebraMap ℂ (H →L[ℂ] H) ((w + 1) * (r : ℂ))) :=
      (Ne.isUnit (mul_ne_zero hw1 hr_ne)).map (algebraMap ℂ (H →L[ℂ] H))
    have hunit_iff : IsUnit (w • (1 : H →L[ℂ] H) - D) ↔ IsUnit (z • (1 : H →L[ℂ] H) - (-B)) := by
      constructor
      · intro hDw
        have hmul := hSu.mul hDw
        rw [hSw] at hmul
        obtain ⟨c, hc⟩ := hcoeff_unit
        have hc' : (↑c⁻¹ : H →L[ℂ] H) *
            (algebraMap ℂ (H →L[ℂ] H) ((w + 1) * (r : ℂ)) *
              (z • (1 : H →L[ℂ] H) - (-B))) = z • (1 : H →L[ℂ] H) - (-B) := by
          rw [← hc, ← mul_assoc, c.inv_mul, one_mul]
        rw [← hc']
        exact c⁻¹.isUnit.mul hmul
      · intro hBz
        have hmul := hcoeff_unit.mul hBz
        rw [← hSw] at hmul
        have hleft : T * (S * (w • (1 : H →L[ℂ] H) - D)) = w • (1 : H →L[ℂ] H) - D := by
          rw [← mul_assoc, show T * S = 1 by simp [T, ← hu], one_mul]
        rw [← hleft]
        exact u⁻¹.isUnit.mul hmul
    have hspec_iff : w ∈ spectrum ℂ D ↔ z ∈ spectrum ℂ (-B) := by
      simp only [_root_.spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_iff_not]
      exact hunit_iff
    rw [hspec_iff]
    constructor
    · intro hz; exact ⟨z, hz, hmob_z⟩
    · rintro ⟨z', hz', hmob'⟩
      have hne_pole : z' ≠ ((2 / τ : ℝ) : ℂ) := fun heq ↦ hnot_pole (heq ▸ hz')
      have hden : 1 - (r : ℂ) * z' ≠ 0 := by
        intro h0; apply hne_pole
        have h1 : (r : ℂ) * z' = 1 := (sub_eq_zero.mp h0).symm
        calc z' = ((2 / τ : ℝ) : ℂ) * ((r : ℂ) * z') := by
              dsimp only [r]; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hτ.ne']
          _ = ((2 / τ : ℝ) : ℂ) := by rw [h1, mul_one]
      rw [mobiusTheta_def, hr_eq, h1r_eq, div_eq_iff hden] at hmob'
      have hz'_eq : ((w + 1) * (r : ℂ)) * z' = w - 1 := by
        calc ((w + 1) * (r : ℂ)) * z' = w * ((r : ℂ) * z') + (r : ℂ) * z' := by ring
          _ = w * ((r : ℂ) * z') + (w * (1 - (r : ℂ) * z') - 1) := by rw [← hmob']; ring
          _ = w - 1 := by ring
      have hz_eq : z' = z := by
        have hne0 : (w + 1) * (r : ℂ) ≠ 0 := mul_ne_zero hw1 hr_ne
        exact mul_left_cancel₀ hne0 (hz'_eq.trans hprod.symm)
      exact hz_eq ▸ hz'

omit [CompleteSpace H] in
/-- General-$\theta$ spectral mapping (`main.tex:345`): for any `θ : ℝ`, `τ > 0`, and
`B : H →L[ℂ] H` with `1 + θ τ B` invertible,
`spectrum ℂ (thetaMethodOp θ τ B) = mobiusTheta θ τ '' spectrum ℂ (-B)`. -/
theorem spectrum_thetaMethodOp {θ τ : ℝ} (hτ : 0 < τ) {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((θ * τ : ℝ) : ℂ) • B)) :
    spectrum ℂ (thetaMethodOp θ τ B) = mobiusTheta θ τ '' spectrum ℂ (-B) := by
  have hτc : (τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτ.ne'
  have hscal_unit_iff : ∀ (c : ℂ), c ≠ 0 → ∀ Y : H →L[ℂ] H,
      IsUnit (algebraMap ℂ (H →L[ℂ] H) c * Y) ↔ IsUnit Y := fun c hc Y ↦ by
    constructor
    · intro h
      have hinv := ((Ne.isUnit (inv_ne_zero hc)).map (algebraMap ℂ (H →L[ℂ] H))).mul h
      simpa only [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul] using hinv
    · exact ((Ne.isUnit hc).map (algebraMap ℂ (H →L[ℂ] H))).mul
  by_cases hθ : θ = 0
  · subst hθ
    have hD : thetaMethodOp 0 τ B = 1 - (τ : ℂ) • B := by
      rw [thetaMethodOp_eq]; simp
    have hmob : ∀ z : ℂ, mobiusTheta 0 τ z = 1 + (τ : ℂ) * z := fun z ↦ by
      rw [mobiusTheta_def]; simp
    ext w
    rw [mem_image, hD]
    set z : ℂ := (w - 1) / (τ : ℂ)
    have hτz : (τ : ℂ) * z = w - 1 := mul_div_cancel₀ _ hτc
    have hrel : w • (1 : H →L[ℂ] H) - (1 - (τ : ℂ) • B) =
        algebraMap ℂ (H →L[ℂ] H) (τ : ℂ) * (z • (1 : H →L[ℂ] H) - (-B)) := by
      rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_neg_eq_add]
      ext x
      simp only [sub_apply, add_apply, smul_apply, one_apply_eq_self, smul_add, smul_smul, hτz]
      module
    have hspec_iff : w ∈ spectrum ℂ (1 - (τ : ℂ) • B) ↔ z ∈ spectrum ℂ (-B) := by
      simp only [_root_.spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_iff_not]
      rw [hrel]
      exact hscal_unit_iff (τ : ℂ) hτc _
    rw [hspec_iff]
    constructor
    · intro hz
      exact ⟨z, hz, by rw [hmob, hτz]; ring⟩
    · rintro ⟨z', hz', hw'⟩
      rw [hmob] at hw'
      have hz_eq : z' = z := by
        dsimp only [z]
        exact (eq_div_iff hτc).mpr (by linear_combination hw')
      exact hz_eq ▸ hz'
  · set a : ℂ := ((θ * τ : ℝ) : ℂ)
    set b : ℂ := (((1 - θ) * τ : ℝ) : ℂ)
    have ha : a ≠ 0 := Complex.ofReal_ne_zero.mpr (mul_ne_zero hθ hτ.ne')
    have hab : a + b = (τ : ℂ) := by dsimp only [a, b]; push_cast; ring
    set S : H →L[ℂ] H := 1 + a • B
    set R : H →L[ℂ] H := 1 - b • B
    set D : H →L[ℂ] H := thetaMethodOp θ τ B
    obtain ⟨u, hu⟩ := hunit
    have hSD : S * D = R := by
      rw [show D = thetaMethodOp θ τ B from rfl, thetaMethodOp_eq]
      change S * (Ring.inverse S * R) = R
      rw [← mul_assoc, Ring.mul_inverse_cancel _ (hu ▸ u.isUnit), one_mul]
    have hS_unit_iff : ∀ Y : H →L[ℂ] H, IsUnit (S * Y) ↔ IsUnit Y := fun Y ↦
      ⟨fun h ↦ by
        have h' := u⁻¹.isUnit.mul h
        rwa [← hu, ← mul_assoc, u.inv_mul, one_mul] at h',
        fun h ↦ (hu ▸ u.isUnit).mul h⟩
    have hden_spec : ∀ z ∈ spectrum ℂ (-B), 1 - a * z ≠ 0 := by
      intro z hz h0
      have haz : a * z = 1 := (sub_eq_zero.mp h0).symm
      have hza : z = a⁻¹ := by
        calc z = a⁻¹ * (a * z) := by rw [← mul_assoc, inv_mul_cancel₀ ha, one_mul]
          _ = a⁻¹ := by rw [haz, mul_one]
      have heq : z • (1 : H →L[ℂ] H) - (-B) = algebraMap ℂ (H →L[ℂ] H) a⁻¹ * S := by
        rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, sub_neg_eq_add, hza]
        ext x
        simp only [S, add_apply, smul_apply, one_apply_eq_self, smul_add, smul_smul,
          inv_mul_cancel₀ ha, one_smul]
      rw [_root_.spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, heq] at hz
      exact hz ((hscal_unit_iff a⁻¹ (inv_ne_zero ha) S).mpr (hu ▸ u.isUnit))
    ext w
    rw [mem_image]
    by_cases hwab : w * a + b = 0
    · have hw1 : w - 1 ≠ 0 := by
        intro h0
        have hw_eq : w = 1 := sub_eq_zero.mp h0
        rw [hw_eq, one_mul, hab] at hwab
        exact hτc hwab
      have hSw : S * (w • (1 : H →L[ℂ] H) - D) = algebraMap ℂ (H →L[ℂ] H) (w - 1) := by
        rw [mul_sub, hSD, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        ext x
        simp only [S, R, sub_apply, add_apply, smul_apply, one_apply_eq_self]
        calc w • (x + a • B x) - (x - b • B x)
            = (w - 1) • x + (w * a + b) • B x := by module
          _ = (w - 1) • x := by rw [hwab, zero_smul, add_zero]
      have hnot_mem : w ∉ spectrum ℂ D := by
        rw [_root_.spectrum.notMem_iff, Algebra.algebraMap_eq_smul_one, ← hS_unit_iff, hSw]
        exact (Ne.isUnit hw1).map (algebraMap ℂ (H →L[ℂ] H))
      constructor
      · intro hmem; exact absurd hmem hnot_mem
      · rintro ⟨z, hz, hmob⟩
        have hden : 1 - a * z ≠ 0 := hden_spec z hz
        rw [mobiusTheta_def] at hmob
        change (1 + b * z) / (1 - a * z) = w at hmob
        rw [div_eq_iff hden] at hmob
        exact False.elim (hw1 (by linear_combination -hmob + z * hwab))
    · set z : ℂ := (w - 1) / (w * a + b)
      have hprod : (w * a + b) * z = w - 1 := mul_div_cancel₀ _ hwab
      have hden_z : 1 - a * z = (τ : ℂ) / (w * a + b) := by
        rw [eq_div_iff hwab]
        linear_combination hab - a * hprod
      have hden_z_ne : 1 - a * z ≠ 0 := by rw [hden_z]; exact div_ne_zero hτc hwab
      have hmob_z : mobiusTheta θ τ z = w := by
        rw [mobiusTheta_def]
        change (1 + b * z) / (1 - a * z) = w
        rw [div_eq_iff hden_z_ne]
        linear_combination hprod
      have hSw : S * (w • (1 : H →L[ℂ] H) - D) =
          algebraMap ℂ (H →L[ℂ] H) (w * a + b) * (z • (1 : H →L[ℂ] H) - (-B)) := by
        rw [mul_sub, hSD, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          smul_mul_assoc, one_mul, sub_neg_eq_add]
        ext x
        simp only [S, R, sub_apply, add_apply, smul_apply, one_apply_eq_self]
        calc w • (x + a • B x) - (x - b • B x)
            = (w - 1) • x + (w * a + b) • B x := by module
          _ = ((w * a + b) * z) • x + (w * a + b) • B x := by rw [hprod]
          _ = (w * a + b) • (z • x + B x) := by rw [smul_add, smul_smul]
      have hspec_iff : w ∈ spectrum ℂ D ↔ z ∈ spectrum ℂ (-B) := by
        simp only [_root_.spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, not_iff_not]
        rw [← hS_unit_iff, hSw, hscal_unit_iff _ hwab]
      rw [hspec_iff]
      constructor
      · intro hz; exact ⟨z, hz, hmob_z⟩
      · rintro ⟨z', hz', hmob'⟩
        have hden' : 1 - a * z' ≠ 0 := hden_spec z' hz'
        rw [mobiusTheta_def] at hmob'
        change (1 + b * z') / (1 - a * z') = w at hmob'
        rw [div_eq_iff hden'] at hmob'
        have hz'_eq : (w * a + b) * z' = w - 1 := by linear_combination hmob'
        have hz_eq : z' = z := mul_left_cancel₀ hwab (hz'_eq.trans hprod.symm)
        exact hz_eq ▸ hz'

/-- The midpoint-rule operator `thetaMethodOp (1 / 2) τ B` is hypocontractive if and only if
`B` is hypocoercive, assuming `τ > 0` and `1 + (τ / 2) • B` is invertible. -/
theorem isHypocontractive_thetaMethodOp_half_iff {τ : ℝ} (hτ : 0 < τ) {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((1 / 2 * τ : ℝ) : ℂ) • B)) :
    IsHypocontractive (thetaMethodOp (1 / 2) τ B) ↔ B.IsHypocoercive := by
  set D : H →L[ℂ] H := thetaMethodOp (1 / 2) τ B
  rw [isHypocontractive_iff_spectralRadius_lt_one D,
    ContinuousLinearMap.isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane B]
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have hrad : spectralRadius ℂ D = 0 := by
      rw [_root_.spectralRadius_eq_of_unital, _root_.spectrum.of_subsingleton]
      simp
    have hemp : spectrum ℂ (-B) = ∅ := _root_.spectrum.of_subsingleton (a := -B)
    rw [hrad, hemp]
    simp
  · have hspec : spectrum ℂ D = mobiusTheta (1 / 2) τ '' spectrum ℂ (-B) :=
      spectrum_mobiusThetaOp_half hτ hunit
    have hnot_pole : ((2 / τ : ℝ) : ℂ) ∉ spectrum ℂ (-B) := by
      have h := (isUnit_one_add_theta_smul_iff (by norm_num : (0 : ℝ) < 1 / 2) hτ B).mp hunit
      rwa [show (1 / (1 / 2 * τ) : ℝ) = 2 / τ by ring] at h
    constructor
    · intro hlt z hz
      have hne : z ≠ ((2 / τ : ℝ) : ℂ) := fun heq ↦ hnot_pole (heq ▸ hz)
      have hw : mobiusTheta (1 / 2) τ z ∈ spectrum ℂ D := by
        rw [hspec]; exact ⟨z, hz, rfl⟩
      have hle : (‖mobiusTheta (1 / 2) τ z‖₊ : ℝ≥0∞) ≤ spectralRadius ℂ D := by
        by_contra hnot
        exact hw (_root_.spectrum.mem_resolventSet_of_spectralRadius_lt (not_le.mp hnot))
      have hnorm_lt : ‖mobiusTheta (1 / 2) τ z‖ < 1 := by
        have hlt' : (‖mobiusTheta (1 / 2) τ z‖₊ : ℝ≥0∞) < (1 : ℝ≥0∞) := hle.trans_lt hlt
        exact_mod_cast hlt'
      exact (mobiusTheta_half_norm_lt_one_iff hτ hne).mp hnorm_lt
    · intro hre
      obtain ⟨w, hw, hw_rad⟩ := _root_.spectrum.exists_nnNorm_eq_spectralRadius D
      rw [← hw_rad]
      rw [hspec] at hw
      obtain ⟨z, hz, rfl⟩ := hw
      have hnorm_lt : ‖mobiusTheta (1 / 2) τ z‖ < 1 :=
        mobiusTheta_half_norm_lt_one_of_re_neg hτ (hre z hz)
      exact_mod_cast hnorm_lt

/-- For `τ > 0` and invertible `1 + (τ / 2) • B`, `B` is hypocoercive if and only if the
midpoint-rule operator `thetaMethodOp (1 / 2) τ B` is hypocontractive. -/
theorem theorem3_i_hypocoercive_iff_hypocontractive {τ : ℝ} (hτ : 0 < τ) {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((1 / 2 * τ : ℝ) : ℂ) • B)) :
    B.IsHypocoercive ↔ IsHypocontractive (thetaMethodOp (1 / 2) τ B) :=
  (isHypocontractive_thetaMethodOp_half_iff hτ hunit).symm

/-- Spectral-assumption form of the midpoint hypocoercivity–hypocontractivity equivalence
assuming `-(2 / τ) ∉ spectrum ℂ B`. -/
theorem theorem3_i_hypocoercive_iff_hypocontractive_of_notMem_spectrum {τ : ℝ} (hτ : 0 < τ)
    {B : H →L[ℂ] H} (hspec : ((-(2 / τ) : ℝ) : ℂ) ∉ spectrum ℂ B) :
    B.IsHypocoercive ↔ IsHypocontractive (thetaMethodOp (1 / 2) τ B) := by
  have hspec' : ((-(1 / (1 / 2 * τ)) : ℝ) : ℂ) ∉ spectrum ℂ B := by
    rwa [show -(1 / (1 / 2 * τ) : ℝ) = -(2 / τ) by ring]
  exact theorem3_i_hypocoercive_iff_hypocontractive hτ
    ((isUnit_one_add_theta_smul_iff_neg (by norm_num : (0 : ℝ) < 1 / 2) hτ B).mpr hspec')

/-- For `τ > 0` and invertible `1 + (τ / 2) • B`, `-B` is semi-dissipative if and only if the
midpoint-rule operator `thetaMethodOp (1 / 2) τ B` is semi-contractive. -/
theorem theorem3_ii_semiDissipative_iff_semiContractive {τ : ℝ} (hτ : 0 < τ) {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((1 / 2 * τ : ℝ) : ℂ) • B)) :
    (-B).IsSemiDissipative ↔ IsSemiContractive (thetaMethodOp (1 / 2) τ B) := by
  have hunit' : IsUnit (1 - ((1 / 2 * τ : ℝ) : ℂ) • (-B)) := by
    simpa only [smul_neg, sub_neg_eq_add] using hunit
  have hquad : ((-2 * τ : ℝ) : ℂ) • (-B).hermitianPart +
        ((τ ^ 2 * (2 * (1 / 2 : ℝ) - 1) : ℝ) : ℂ) • ((-B).adjoint ∘L (-B)) =
      ((2 * τ : ℝ) : ℂ) • B.hermitianPart := by
    rw [show 2 * (1 / 2 : ℝ) - 1 = 0 by ring, mul_zero, Complex.ofReal_zero, zero_smul,
      add_zero, ContinuousLinearMap.hermitianPart_neg, smul_neg, ← neg_smul,
      ← Complex.ofReal_neg, neg_mul, neg_neg]
  rw [thetaMethodOp_def, lemma2_semiContractive_iff hunit', hquad,
    ContinuousLinearMap.isSemiDissipative_neg_iff]
  have hsa : IsSelfAdjoint (((2 * τ : ℝ) : ℂ) • B.hermitianPart) := by
    rw [IsSelfAdjoint, star_smul, Complex.star_def, Complex.conj_ofReal,
      B.isSelfAdjoint_hermitianPart.star_eq]
  have hiff0 : ∀ {P : H →L[ℂ] H}, IsSelfAdjoint P →
      (0 ≤ P ↔ ∀ x : H, 0 ≤ (⟪P x, x⟫_ℂ).re) := fun {P} hP ↦ by
    simpa only [Complex.ofReal_zero, zero_smul, zero_mul] using
      ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint hP 0
  rw [hiff0 B.isSelfAdjoint_hermitianPart, hiff0 hsa]
  refine forall_congr' fun x ↦ ?_
  rw [smul_apply, inner_smul_left, Complex.conj_ofReal,
    Complex.re_ofReal_mul, mul_nonneg_iff_of_pos_left (by positivity)]

/-- Spectral-assumption form of the midpoint semi-dissipativity–semi-contractivity equivalence
assuming `-(2 / τ) ∉ spectrum ℂ B`. -/
theorem theorem3_ii_semiDissipative_iff_semiContractive_of_notMem_spectrum {τ : ℝ} (hτ : 0 < τ)
    {B : H →L[ℂ] H} (hspec : ((-(2 / τ) : ℝ) : ℂ) ∉ spectrum ℂ B) :
    (-B).IsSemiDissipative ↔ IsSemiContractive (thetaMethodOp (1 / 2) τ B) := by
  have hspec' : ((-(1 / (1 / 2 * τ)) : ℝ) : ℂ) ∉ spectrum ℂ B := by
    rwa [show -(1 / (1 / 2 * τ) : ℝ) = -(2 / τ) by ring]
  exact theorem3_ii_semiDissipative_iff_semiContractive hτ
    ((isUnit_one_add_theta_smul_iff_neg (by norm_num : (0 : ℝ) < 1 / 2) hτ B).mpr hspec')

private lemma isSelfAdjoint_dhcGram_local (D : H →L[ℂ] H) (k : ℕ) :
    IsSelfAdjoint (dhcGram D k) :=
  isSelfAdjoint_dhcGram D k

private lemma one_sub_midpoint_adjoint_comp_self {τ : ℝ} {B : H →L[ℂ] H}
    (hunit : IsUnit (1 + ((1 / 2 * τ : ℝ) : ℂ) • B)) :
    let r : ℝ := τ / 2
    let S : H →L[ℂ] H := 1 + (r : ℂ) • B
    let R : H →L[ℂ] H := 1 - (r : ℂ) • B
    ∃ T : H →L[ℂ] H,
      S * T = 1 ∧ T * S = 1 ∧ Commute S R ∧ Commute T R ∧
      thetaMethodOp (1 / 2) τ B = R * T ∧
      1 - (thetaMethodOp (1 / 2) τ B).adjoint ∘L thetaMethodOp (1 / 2) τ B =
        T.adjoint ∘L (((2 * τ : ℝ) : ℂ) • B.hermitianPart) ∘L T := by
  intro r S R
  have hr_eq : (1 / 2 * τ : ℝ) = r := by ring
  have h1r_eq : ((1 - 1 / 2) * τ : ℝ) = r := by ring
  have hS_unit : IsUnit S := by simpa only [S, ← hr_eq] using hunit
  obtain ⟨u, hu⟩ := hS_unit
  let T : H →L[ℂ] H := (u⁻¹ : (H →L[ℂ] H)ˣ)
  have hST : S * T = 1 := by simp [T, ← hu]
  have hTS : T * S = 1 := by simp [T, ← hu]
  have hcomm_SR : Commute S R :=
    (Commute.one_right _).sub_right
      ((Commute.one_left _).add_left (((Commute.refl B).smul_left _).smul_right _))
  have hcomm_TR : Commute T R := by
    calc T * R = T * R * (S * T) := by rw [hST, mul_one]
      _ = T * (R * S) * T := by simp only [mul_assoc]
      _ = T * (S * R) * T := by rw [hcomm_SR.eq]
      _ = (T * S) * R * T := by simp only [mul_assoc]
      _ = R * T := by rw [hTS, one_mul]
  have hD_eq : thetaMethodOp (1 / 2) τ B = R * T := by
    rw [thetaMethodOp_eq, hr_eq, h1r_eq]
    change Ring.inverse S * R = R * T
    rw [← hu, Ring.inverse_unit]
    exact hcomm_TR.eq
  have hSadj : S.adjoint = 1 + (r : ℂ) • B.adjoint := by
    simp only [S, ← ContinuousLinearMap.star_eq_adjoint, star_add, star_one, star_smul,
      Complex.star_def, Complex.conj_ofReal]
  have hRadj : R.adjoint = 1 - (r : ℂ) • B.adjoint := by
    simp only [R, ← ContinuousLinearMap.star_eq_adjoint, star_sub, star_one, star_smul,
      Complex.star_def, Complex.conj_ofReal]
  have hquad : S.adjoint ∘L S - R.adjoint ∘L R = ((2 * τ : ℝ) : ℂ) • B.hermitianPart := by
    ext x
    simp only [sub_apply, ContinuousLinearMap.comp_apply, add_apply, smul_apply,
      one_apply_eq_self, hSadj, hRadj, S, R, map_add, map_sub, map_smul,
      ContinuousLinearMap.hermitianPart_apply]
    have h2r : (2 : ℂ) * (r : ℂ) = (τ : ℂ) := by dsimp only [r]; push_cast; ring
    rw [show ((2 * τ : ℝ) : ℂ) = (2 : ℂ) * (τ : ℂ) by push_cast; ring, ← h2r]
    module
  have hstar_ST : star T * star S = 1 := by rw [← star_mul, hST, star_one]
  have h1 : (1 : H →L[ℂ] H) = T.adjoint ∘L (S.adjoint ∘L S) ∘L T := by
    simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint]
    calc (1 : H →L[ℂ] H) = 1 * 1 := by rw [one_mul]
      _ = (star T * star S) * (S * T) := by rw [hstar_ST, hST]
      _ = star T * (star S * S) * T := by simp only [mul_assoc]
  have h2 : (thetaMethodOp (1 / 2) τ B).adjoint ∘L thetaMethodOp (1 / 2) τ B =
      T.adjoint ∘L (R.adjoint ∘L R) ∘L T := by
    rw [hD_eq]
    simp only [← ContinuousLinearMap.mul_def, ← ContinuousLinearMap.star_eq_adjoint,
      star_mul, mul_assoc]
  refine ⟨T, hST, hTS, hcomm_SR, hcomm_TR, hD_eq, ?_⟩
  rw [← hquad]
  calc 1 - (thetaMethodOp (1 / 2) τ B).adjoint ∘L thetaMethodOp (1 / 2) τ B
      = T.adjoint ∘L (S.adjoint ∘L S) ∘L T - T.adjoint ∘L (R.adjoint ∘L R) ∘L T := by
          conv_lhs => rw [h1, h2]
    _ = T.adjoint ∘L (S.adjoint ∘L S - R.adjoint ∘L R) ∘L T := by
          simp only [← ContinuousLinearMap.mul_def, mul_sub, sub_mul, mul_assoc]

private lemma re_inner_dhcGram_midpoint {τ : ℝ} {B : H →L[ℂ] H}
    (hB_nn : 0 ≤ B.hermitianPart) (hunit : IsUnit (1 + ((1 / 2 * τ : ℝ) : ℂ) • B))
    (k : ℕ) :
    let r : ℝ := τ / 2
    let S : H →L[ℂ] H := 1 + (r : ℂ) • B
    let R : H →L[ℂ] H := 1 - (r : ℂ) • B
    ∃ T : H →L[ℂ] H, S ^ (k + 1) * T ^ (k + 1) = 1 ∧ T ^ (k + 1) * S ^ (k + 1) = 1 ∧
      ∀ y : H, (⟪dhcGram (thetaMethodOp (1 / 2) τ B) k y, y⟫_ℂ).re =
        (2 * τ) * ∑ j ∈ Finset.range (k + 1),
          ‖CFC.sqrt B.hermitianPart ((R ^ j * S ^ (k - j)) ((T ^ (k + 1)) y))‖ ^ 2 := by
  intro r S R
  obtain ⟨T, hST, hTS, hcomm_SR, hcomm_TR, hD_eq, h1_sub⟩ :=
    one_sub_midpoint_adjoint_comp_self hunit
  have hcomm_ST : Commute S T := by
    change S * T = T * S; rw [hST, hTS]
  have hST_pow : ∀ n : ℕ, S ^ n * T ^ n = 1 := fun n ↦ by
    rw [← hcomm_ST.mul_pow, hST, one_pow]
  have hTS_pow : ∀ n : ℕ, T ^ n * S ^ n = 1 := fun n ↦ by
    rw [← hcomm_ST.symm.mul_pow, hTS, one_pow]
  refine ⟨T, hST_pow (k + 1), hTS_pow (k + 1), fun y ↦ ?_⟩
  set D : H →L[ℂ] H := thetaMethodOp (1 / 2) τ B
  have hD_pow : ∀ j : ℕ, D ^ j = R ^ j * T ^ j := fun j ↦ by
    rw [hD_eq]; exact hcomm_TR.symm.mul_pow j
  have hTD_pow : ∀ j ∈ Finset.range (k + 1),
      T * D ^ j = (R ^ j * S ^ (k - j)) * T ^ (k + 1) := fun j hj ↦ by
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hsplit : k + 1 = (k - j) + (j + 1) := by omega
    calc T * D ^ j = T * (R ^ j * T ^ j) := by rw [hD_pow j]
      _ = (T * R ^ j) * T ^ j := by rw [mul_assoc]
      _ = (R ^ j * T) * T ^ j := by rw [(hcomm_TR.pow_right j).eq]
      _ = R ^ j * 1 * (T * T ^ j) := by rw [mul_one, mul_assoc]
      _ = R ^ j * (S ^ (k - j) * T ^ (k - j)) * (T * T ^ j) := by rw [hST_pow (k - j)]
      _ = (R ^ j * S ^ (k - j)) * (T ^ (k - j) * (T ^ j * T)) := by
            rw [← pow_succ', pow_succ]; simp only [mul_assoc]
      _ = (R ^ j * S ^ (k - j)) * T ^ (k + 1) := by
            rw [hsplit, pow_add, pow_add, pow_one]
  rw [dhcGram_def, sum_apply, sum_inner, Complex.re_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hadj_j : (D ^ j).adjoint = D.adjoint ^ j := by
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.star_eq_adjoint, star_pow]
  calc (⟪((D.adjoint ^ j) ∘L (1 - D.adjoint ∘L D) ∘L (D ^ j)) y, y⟫_ℂ).re
      = (⟪(1 - D.adjoint ∘L D) ((D ^ j) y), (D ^ j) y⟫_ℂ).re := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← hadj_j,
            ContinuousLinearMap.adjoint_inner_left]
    _ = (⟪(T.adjoint ∘L (((2 * τ : ℝ) : ℂ) • B.hermitianPart) ∘L T)
          ((D ^ j) y), (D ^ j) y⟫_ℂ).re := by rw [h1_sub]
    _ = (⟪(((2 * τ : ℝ) : ℂ) • B.hermitianPart) (T ((D ^ j) y)), T ((D ^ j) y)⟫_ℂ).re := by
          rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.adjoint_inner_left]
    _ = (2 * τ) * (⟪B.hermitianPart (T ((D ^ j) y)), T ((D ^ j) y)⟫_ℂ).re := by
          rw [smul_apply, inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    _ = (2 * τ) * ‖CFC.sqrt B.hermitianPart (T ((D ^ j) y))‖ ^ 2 := by
          rw [ContinuousLinearMap.norm_sqrt_hermitianPart_sq hB_nn]
    _ = (2 * τ) * ‖CFC.sqrt B.hermitianPart ((R ^ j * S ^ (k - j)) ((T ^ (k + 1)) y))‖ ^ 2 := by
          have hv : T ((D ^ j) y) = (R ^ j * S ^ (k - j)) ((T ^ (k + 1)) y) := by
            calc T ((D ^ j) y) = (T * D ^ j) y := rfl
              _ = ((R ^ j * S ^ (k - j)) * T ^ (k + 1)) y := by rw [hTD_pow j hj]
              _ = (R ^ j * S ^ (k - j)) ((T ^ (k + 1)) y) := rfl
          rw [hv]

private lemma sum_dhc_le_const_mul_sum_hc {τ : ℝ} (B : H →L[ℂ] H) (k : ℕ) :
    let r : ℝ := τ / 2
    let S : H →L[ℂ] H := 1 + (r : ℂ) • B
    let R : H →L[ℂ] H := 1 - (r : ℂ) • B
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ x : H,
      ∑ j ∈ Finset.range (k + 1),
          ‖CFC.sqrt B.hermitianPart ((R ^ j * S ^ (k - j)) x)‖ ^ 2 ≤
        C₁ * ∑ l ∈ Finset.range (k + 1), ‖CFC.sqrt B.hermitianPart ((B ^ l) x)‖ ^ 2 := by
  intro r S R
  set K : H →L[ℂ] H := CFC.sqrt B.hermitianPart
  set pS : ℂ[X] := 1 + Polynomial.C (r : ℂ) * Polynomial.X
  set pR : ℂ[X] := 1 - Polynomial.C (r : ℂ) * Polynomial.X
  have hpS_deg : pS.natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans
      (max_le (Polynomial.natDegree_one.le.trans (Nat.zero_le 1))
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have hpR_deg : pR.natDegree ≤ 1 :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_one.le.trans (Nat.zero_le 1))
        ((Polynomial.natDegree_C_mul_le _ _).trans Polynomial.natDegree_X_le))
  have haS : Polynomial.aeval B pS = S := by
    simp only [pS, map_add, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, S]
  have haR : Polynomial.aeval B pR = R := by
    simp only [pR, map_sub, map_one, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, R]
  let coeffFn : ℕ → ℕ → ℂ := fun j l ↦ (pR ^ j * pS ^ (k - j)).coeff l
  let C₁ : ℝ :=
    (∑ j ∈ Finset.range (k + 1),
      ((k + 1 : ℕ) : ℝ) * ∑ l ∈ Finset.range (k + 1), ‖coeffFn j l‖ ^ 2) + 1
  have hC₁_pos : 0 < C₁ :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      zero_lt_one
  refine ⟨C₁, hC₁_pos, fun x ↦ ?_⟩
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ‖K ((R ^ j * S ^ (k - j)) x)‖ ^ 2 ≤
        (((k + 1 : ℕ) : ℝ) * ∑ l ∈ Finset.range (k + 1), ‖coeffFn j l‖ ^ 2) *
          ∑ l ∈ Finset.range (k + 1), ‖K ((B ^ l) x)‖ ^ 2 := fun j hj ↦ by
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hdeg : (pR ^ j * pS ^ (k - j)).natDegree < k + 1 := by
      have h1 := (Polynomial.natDegree_mul_le (p := pR ^ j) (q := pS ^ (k - j))).trans
        (add_le_add
          ((Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left j hpR_deg)).trans_eq
            (mul_one j))
          ((Polynomial.natDegree_pow_le.trans (Nat.mul_le_mul_left (k - j) hpS_deg)).trans_eq
            (mul_one (k - j))))
      omega
    have hpoly := Polynomial.as_sum_range_C_mul_X_pow' (pR ^ j * pS ^ (k - j)) hdeg
    have hop : R ^ j * S ^ (k - j) =
        ∑ l ∈ Finset.range (k + 1), coeffFn j l • B ^ l := by
      have h := congrArg (Polynomial.aeval B) hpoly
      simp only [map_mul, map_pow, haR, haS, map_sum, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at h
      exact h
    have hK_eq : K ((R ^ j * S ^ (k - j)) x) =
        ∑ l ∈ Finset.range (k + 1), coeffFn j l • K ((B ^ l) x) := by
      rw [hop, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun l _ ↦ by rw [smul_apply, map_smul]
    have hnorm : ‖K ((R ^ j * S ^ (k - j)) x)‖ ≤
        ∑ l ∈ Finset.range (k + 1), ‖coeffFn j l‖ * ‖K ((B ^ l) x)‖ := by
      rw [hK_eq]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ ↦ by rw [norm_smul])
    have hsq : ‖K ((R ^ j * S ^ (k - j)) x)‖ ^ 2 ≤
        ((k + 1 : ℕ) : ℝ) * ∑ l ∈ Finset.range (k + 1),
          ‖coeffFn j l‖ ^ 2 * ‖K ((B ^ l) x)‖ ^ 2 := by
      calc ‖K ((R ^ j * S ^ (k - j)) x)‖ ^ 2
          ≤ (∑ l ∈ Finset.range (k + 1), ‖coeffFn j l‖ * ‖K ((B ^ l) x)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ ((Finset.range (k + 1)).card : ℝ) *
              ∑ l ∈ Finset.range (k + 1), (‖coeffFn j l‖ * ‖K ((B ^ l) x)‖) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = ((k + 1 : ℕ) : ℝ) *
              ∑ l ∈ Finset.range (k + 1), ‖coeffFn j l‖ ^ 2 * ‖K ((B ^ l) x)‖ ^ 2 := by
            simp only [Finset.card_range, mul_pow]
    refine hsq.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun l _ ↦ mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun l' ↦ ‖K ((B ^ l') x)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) ‹_›)
      (sq_nonneg _)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

private lemma sum_hc_le_const_mul_sum_dhc {τ : ℝ} (hτ : 0 < τ) (B : H →L[ℂ] H) (k : ℕ) :
    let r : ℝ := τ / 2
    let S : H →L[ℂ] H := 1 + (r : ℂ) • B
    let R : H →L[ℂ] H := 1 - (r : ℂ) • B
    ∃ C₂ : ℝ, 0 < C₂ ∧ ∀ x : H,
      ∑ j ∈ Finset.range (k + 1), ‖CFC.sqrt B.hermitianPart ((B ^ j) x)‖ ^ 2 ≤
        C₂ * ∑ m ∈ Finset.range (k + 1),
          ‖CFC.sqrt B.hermitianPart ((R ^ m * S ^ (k - m)) x)‖ ^ 2 := by
  intro r S R
  set K : H →L[ℂ] H := CFC.sqrt B.hermitianPart
  have hcomm_SR : Commute S R :=
    (Commute.one_right _).sub_right
      ((Commute.one_left _).add_left (((Commute.refl B).smul_left _).smul_right _))
  have hcomm_S_negR : Commute S (-R) := hcomm_SR.neg_right
  have hB_eq : B = ((τ⁻¹ : ℝ) : ℂ) • (S - R) := by
    ext x
    simp only [S, R, smul_apply, sub_apply, add_apply, one_apply_eq_self]
    have h2r : (2 : ℂ) * (r : ℂ) = (τ : ℂ) := by dsimp only [r]; push_cast; ring
    calc B x = (((τ⁻¹ : ℝ) : ℂ) * (τ : ℂ)) • B x := by
          rw [← Complex.ofReal_mul, inv_mul_cancel₀ hτ.ne', Complex.ofReal_one, one_smul]
      _ = ((τ⁻¹ : ℝ) : ℂ) • ((2 : ℂ) * (r : ℂ)) • B x := by rw [← smul_smul, h2r]
      _ = ((τ⁻¹ : ℝ) : ℂ) • (x + (r : ℂ) • B x - (x - (r : ℂ) • B x)) := by
          congr 1; module
  have h1_eq : (1 : H →L[ℂ] H) = ((1 / 2 : ℝ) : ℂ) • (S + R) := by
    ext x
    simp only [S, R, smul_apply, add_apply, sub_apply, one_apply_eq_self]
    rw [add_add_sub_cancel, ← two_smul ℂ x, smul_smul]
    push_cast; norm_num
  have hmul_nat : ∀ (A : H →L[ℂ] H) (n : ℕ), A * (n : H →L[ℂ] H) = (n : ℂ) • A := by
    intro A n; ext v; simp [Nat.cast_smul_eq_nsmul]
  let coeffPair : ℕ → ℕ × ℕ → ℂ := fun j p ↦
    ((τ⁻¹ ^ j * (1 / 2) ^ (k - j) : ℝ) : ℂ) * ((-1 : ℂ) ^ (j - p.1)) *
      (j.choose p.1 : ℂ) * ((k - j).choose p.2 : ℂ)
  let P : ℕ → Finset (ℕ × ℕ) := fun j ↦ Finset.range (j + 1) ×ˢ Finset.range (k - j + 1)
  let C₂ : ℝ :=
    (∑ j ∈ Finset.range (k + 1),
      ((P j).card : ℝ) * ∑ p ∈ P j, ‖coeffPair j p‖ ^ 2) + 1
  have hC₂_pos : 0 < C₂ :=
    add_pos_of_nonneg_of_pos
      (Finset.sum_nonneg fun _ _ ↦
        mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
      zero_lt_one
  refine ⟨C₂, hC₂_pos, fun x ↦ ?_⟩
  have hterm : ∀ j ∈ Finset.range (k + 1),
      ‖K ((B ^ j) x)‖ ^ 2 ≤
        (((P j).card : ℝ) * ∑ p ∈ P j, ‖coeffPair j p‖ ^ 2) *
          ∑ m ∈ Finset.range (k + 1), ‖K ((R ^ m * S ^ (k - m)) x)‖ ^ 2 := fun j hj ↦ by
    have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hBj : B ^ j = ((τ⁻¹ ^ j * (1 / 2) ^ (k - j) : ℝ) : ℂ) •
        ((S - R) ^ j * (S + R) ^ (k - j)) := by
      calc B ^ j = B ^ j * (1 : H →L[ℂ] H) ^ (k - j) := by rw [one_pow, mul_one]
        _ = (((τ⁻¹ : ℝ) : ℂ) • (S - R)) ^ j * (((1 / 2 : ℝ) : ℂ) • (S + R)) ^ (k - j) := by
            conv_lhs => rw [hB_eq, h1_eq]
        _ = ((τ⁻¹ : ℝ) : ℂ) ^ j • (S - R) ^ j *
              (((1 / 2 : ℝ) : ℂ) ^ (k - j) • (S + R) ^ (k - j)) := by
            rw [smul_pow, smul_pow]
        _ = ((τ⁻¹ ^ j * (1 / 2) ^ (k - j) : ℝ) : ℂ) • ((S - R) ^ j * (S + R) ^ (k - j)) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]; push_cast; rfl
    have hpow1 : (S - R) ^ j = ∑ a ∈ Finset.range (j + 1),
        (((-1 : ℂ) ^ (j - a) * (j.choose a : ℂ)) • (S ^ a * R ^ (j - a))) := by
      rw [sub_eq_add_neg, hcomm_S_negR.add_pow j]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hnegR : (-R) ^ (j - a) = ((-1 : ℂ) ^ (j - a)) • R ^ (j - a) := by
        rw [← neg_one_smul ℂ R, smul_pow]
      rw [hnegR, mul_smul_comm, hmul_nat, smul_smul, mul_comm (j.choose a : ℂ)]
    have hpow2 : (S + R) ^ (k - j) = ∑ b ∈ Finset.range (k - j + 1),
        ((k - j).choose b : ℂ) • (S ^ b * R ^ (k - j - b)) := by
      rw [hcomm_SR.add_pow (k - j)]
      refine Finset.sum_congr rfl fun b _ ↦ hmul_nat _ _
    have hBj_expand : B ^ j = ∑ p ∈ P j,
        coeffPair j p • (R ^ ((j - p.1) + (k - j - p.2)) * S ^ (p.1 + p.2)) := by
      rw [hBj, hpow1, hpow2, Finset.sum_mul_sum, Finset.smul_sum]
      simp_rw [Finset.smul_sum]
      rw [← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [smul_mul_assoc, mul_smul_comm, smul_smul, smul_smul]
      have hop_comm : S ^ p.1 * R ^ (j - p.1) * (S ^ p.2 * R ^ (k - j - p.2)) =
          R ^ ((j - p.1) + (k - j - p.2)) * S ^ (p.1 + p.2) := by
        calc S ^ p.1 * R ^ (j - p.1) * (S ^ p.2 * R ^ (k - j - p.2))
            = S ^ p.1 * (R ^ (j - p.1) * S ^ p.2) * R ^ (k - j - p.2) := by
                simp only [mul_assoc]
          _ = S ^ p.1 * (S ^ p.2 * R ^ (j - p.1)) * R ^ (k - j - p.2) := by
              rw [(hcomm_SR.pow_pow p.2 (j - p.1)).eq]
          _ = (S ^ p.1 * S ^ p.2) * (R ^ (j - p.1) * R ^ (k - j - p.2)) := by
              simp only [mul_assoc]
          _ = S ^ (p.1 + p.2) * R ^ ((j - p.1) + (k - j - p.2)) := by
              rw [← pow_add, ← pow_add]
          _ = R ^ ((j - p.1) + (k - j - p.2)) * S ^ (p.1 + p.2) :=
              (hcomm_SR.pow_pow (p.1 + p.2) ((j - p.1) + (k - j - p.2))).eq
      rw [hop_comm]
      congr 1; dsimp only [coeffPair]; ring
    let lIdx : ℕ × ℕ → ℕ := fun p ↦ (j - p.1) + (k - j - p.2)
    have hK_eq : K ((B ^ j) x) =
        ∑ p ∈ P j, coeffPair j p • K ((R ^ lIdx p * S ^ (k - lIdx p)) x) := by
      rw [hBj_expand, sum_apply, map_sum]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
      have ha_le : p.1 ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      have hb_le : p.2 ≤ k - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
      have hkl : k - lIdx p = p.1 + p.2 := by dsimp only [lIdx]; omega
      rw [hkl, smul_apply, map_smul]
    have hnorm : ‖K ((B ^ j) x)‖ ≤
        ∑ p ∈ P j, ‖coeffPair j p‖ * ‖K ((R ^ lIdx p * S ^ (k - lIdx p)) x)‖ := by
      rw [hK_eq]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ ↦ by rw [norm_smul])
    have hsq : ‖K ((B ^ j) x)‖ ^ 2 ≤
        ((P j).card : ℝ) * ∑ p ∈ P j,
          ‖coeffPair j p‖ ^ 2 * ‖K ((R ^ lIdx p * S ^ (k - lIdx p)) x)‖ ^ 2 := by
      calc ‖K ((B ^ j) x)‖ ^ 2
          ≤ (∑ p ∈ P j, ‖coeffPair j p‖ * ‖K ((R ^ lIdx p * S ^ (k - lIdx p)) x)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ ((P j).card : ℝ) * ∑ p ∈ P j,
              (‖coeffPair j p‖ * ‖K ((R ^ lIdx p * S ^ (k - lIdx p)) x)‖) ^ 2 :=
            sq_sum_le_card_mul_sum_sq
        _ = ((P j).card : ℝ) * ∑ p ∈ P j,
              ‖coeffPair j p‖ ^ 2 * ‖K ((R ^ lIdx p * S ^ (k - lIdx p)) x)‖ ^ 2 := by
            simp only [mul_pow]
    refine hsq.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun p hp ↦ ?_
    rcases Finset.mem_product.mp hp with ⟨ha, hb⟩
    have ha_le : p.1 ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hb_le : p.2 ≤ k - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)
    have hl_mem : lIdx p ∈ Finset.range (k + 1) := by
      rw [Finset.mem_range]; dsimp only [lIdx]; omega
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun m ↦ ‖K ((R ^ m * S ^ (k - m)) x)‖ ^ 2)
        (fun _ _ ↦ sq_nonneg _) hl_mem)
      (sq_nonneg _)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.sum_mul] at hsum
  refine hsum.trans (mul_le_mul_of_nonneg_right (by linarith)
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))

/-- Index equivalence for the midpoint rule: for `τ > 0` and semi-dissipative `-B`, `B` has
hypocoercivity index `m` if and only if `thetaMethodOp (1 / 2) τ B` has discrete
hypocontractivity index `m`. -/
theorem hasHCIndex_iff_hasDHCIndex_half {τ : ℝ} (hτ : 0 < τ) {B : H →L[ℂ] H}
    (hdiss : (-B).IsSemiDissipative) (m : ℕ) :
    B.HasHCIndex m ↔ HasDHCIndex (thetaMethodOp (1 / 2) τ B) m := by
  have hB_nn : 0 ≤ B.hermitianPart := (ContinuousLinearMap.isSemiDissipative_neg_iff B).mp hdiss
  have hunit := isUnit_one_add_theta_smul_of_hermitianPart_nonneg (θ := 1 / 2) (by norm_num) hτ
    hB_nn
  set D : H →L[ℂ] H := thetaMethodOp (1 / 2) τ B
  have hsemi : IsSemiContractive D :=
    (theorem3_ii_semiDissipative_iff_semiContractive hτ hunit).mp hdiss
  have hcoerc_iff : ∀ k : ℕ,
      (∃ κ : ℝ, 0 < κ ∧ (κ : ℂ) • (1 : H →L[ℂ] H) ≤ B.hcGram k) ↔
        (∃ κ' : ℝ, 0 < κ' ∧ (κ' : ℂ) • (1 : H →L[ℂ] H) ≤ dhcGram D k) := fun k ↦ by
    set r : ℝ := τ / 2
    set S : H →L[ℂ] H := 1 + (r : ℂ) • B
    set R : H →L[ℂ] H := 1 - (r : ℂ) • B
    obtain ⟨T, hST, hTS, hdhc⟩ := re_inner_dhcGram_midpoint hB_nn hunit k
    obtain ⟨C₁, hC₁_pos, hC₁⟩ := sum_dhc_le_const_mul_sum_hc B k
    obtain ⟨C₂, hC₂_pos, hC₂⟩ := sum_hc_le_const_mul_sum_dhc hτ B k
    have hhc_sum : ∀ v : H, (⟪B.hcGram k v, v⟫_ℂ).re =
        ∑ j ∈ Finset.range (k + 1), ‖CFC.sqrt B.hermitianPart ((B ^ j) v)‖ ^ 2 := fun v ↦ by
      rw [ContinuousLinearMap.re_inner_hcGram_apply_self]
      exact Finset.sum_congr rfl fun j _ ↦
        (ContinuousLinearMap.norm_sqrt_hermitianPart_sq hB_nn _).symm
    constructor
    · rintro ⟨κ, hκ_pos, hκ⟩
      have hκ' := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
        (B.isSelfAdjoint_hcGram k) κ).mp hκ
      set dS : ℝ := ‖S ^ (k + 1)‖ ^ 2 + 1
      have hdS_pos : 0 < dS := by positivity
      set κ' : ℝ := (2 * τ) * κ / (C₂ * dS)
      refine ⟨κ', by positivity, ?_⟩
      rw [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint (isSelfAdjoint_dhcGram_local D k)]
      intro y
      set x : H := (T ^ (k + 1)) y
      have hy_eq : y = (S ^ (k + 1)) x := by
        calc y = (1 : H →L[ℂ] H) y := rfl
          _ = (S ^ (k + 1) * T ^ (k + 1)) y := by rw [hST]
          _ = (S ^ (k + 1)) x := rfl
      have hnorm_y : ‖y‖ ^ 2 ≤ dS * ‖x‖ ^ 2 := by
        have h1 : ‖y‖ ≤ ‖S ^ (k + 1)‖ * ‖x‖ := by
          conv_lhs => rw [hy_eq]
          exact (S ^ (k + 1)).le_opNorm x
        have h2 : ‖y‖ ^ 2 ≤ ‖S ^ (k + 1)‖ ^ 2 * ‖x‖ ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg y) h1 2
        dsimp only [dS]; linarith [sq_nonneg ‖x‖]
      have h1 : κ * ‖x‖ ^ 2 ≤ C₂ * ∑ m ∈ Finset.range (k + 1),
          ‖CFC.sqrt B.hermitianPart ((R ^ m * S ^ (k - m)) x)‖ ^ 2 :=
        (hκ' x).trans (by rw [hhc_sum x]; exact hC₂ x)
      rw [hdhc y]
      have h2 : κ' * ‖y‖ ^ 2 ≤ ((2 * τ) / C₂) * (κ * ‖x‖ ^ 2) := by
        have hmul := mul_le_mul_of_nonneg_left hnorm_y (by positivity : 0 ≤ κ')
        refine hmul.trans_eq ?_
        dsimp only [κ']; field_simp [hC₂_pos.ne', hdS_pos.ne']
      calc κ' * ‖y‖ ^ 2 ≤ ((2 * τ) / C₂) * (κ * ‖x‖ ^ 2) := h2
        _ ≤ ((2 * τ) / C₂) * (C₂ * ∑ m ∈ Finset.range (k + 1),
              ‖CFC.sqrt B.hermitianPart ((R ^ m * S ^ (k - m)) x)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
        _ = (2 * τ) * ∑ m ∈ Finset.range (k + 1),
              ‖CFC.sqrt B.hermitianPart ((R ^ m * S ^ (k - m)) x)‖ ^ 2 := by
            field_simp [hC₂_pos.ne']
    · rintro ⟨κ', hκ'_pos, hκ'⟩
      have hκ'' := (ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint
        (isSelfAdjoint_dhcGram_local D k) κ').mp hκ'
      set dT : ℝ := ‖T ^ (k + 1)‖ ^ 2 + 1
      have hdT_pos : 0 < dT := by positivity
      set κ : ℝ := κ' / ((2 * τ) * C₁ * dT)
      refine ⟨κ, by positivity, ?_⟩
      rw [ContinuousLinearMap.smul_one_le_iff_of_isSelfAdjoint (B.isSelfAdjoint_hcGram k)]
      intro x
      set y : H := (S ^ (k + 1)) x
      have hx_eq : x = (T ^ (k + 1)) y := by
        calc x = (1 : H →L[ℂ] H) x := rfl
          _ = (T ^ (k + 1) * S ^ (k + 1)) x := by rw [hTS]
          _ = (T ^ (k + 1)) y := rfl
      have hnorm_x : ‖x‖ ^ 2 ≤ dT * ‖y‖ ^ 2 := by
        have h1 : ‖x‖ ≤ ‖T ^ (k + 1)‖ * ‖y‖ := by
          conv_lhs => rw [hx_eq]
          exact (T ^ (k + 1)).le_opNorm y
        have h2 : ‖x‖ ^ 2 ≤ ‖T ^ (k + 1)‖ ^ 2 * ‖y‖ ^ 2 := by
          simpa only [mul_pow] using pow_le_pow_left₀ (norm_nonneg x) h1 2
        dsimp only [dT]; linarith [sq_nonneg ‖y‖]
      have hy_bd := hκ'' y
      rw [hdhc y, ← hx_eq] at hy_bd
      have hsum_bd : κ' / (2 * τ) * ‖y‖ ^ 2 ≤ ∑ j ∈ Finset.range (k + 1),
          ‖CFC.sqrt B.hermitianPart ((R ^ j * S ^ (k - j)) x)‖ ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < 2 * τ)]
        linarith
      rw [hhc_sum x]
      calc κ * ‖x‖ ^ 2 ≤ κ * (dT * ‖y‖ ^ 2) := mul_le_mul_of_nonneg_left hnorm_x (by positivity)
        _ = C₁⁻¹ * (κ' / (2 * τ) * ‖y‖ ^ 2) := by
            dsimp only [κ]; field_simp [hτ.ne', hC₁_pos.ne', hdT_pos.ne']
        _ ≤ C₁⁻¹ * ∑ j ∈ Finset.range (k + 1),
              ‖CFC.sqrt B.hermitianPart ((R ^ j * S ^ (k - j)) x)‖ ^ 2 :=
            mul_le_mul_of_nonneg_left hsum_bd (by positivity)
        _ ≤ C₁⁻¹ * (C₁ * ∑ l ∈ Finset.range (k + 1),
              ‖CFC.sqrt B.hermitianPart ((B ^ l) x)‖ ^ 2) :=
            mul_le_mul_of_nonneg_left (hC₁ x) (by positivity)
        _ = ∑ l ∈ Finset.range (k + 1), ‖CFC.sqrt B.hermitianPart ((B ^ l) x)‖ ^ 2 := by
            field_simp [hC₁_pos.ne']
  rw [ContinuousLinearMap.hasHCIndex_def, hasDHCIndex_def, and_iff_right hdiss,
    and_iff_right hsemi]
  exact and_congr (hcoerc_iff m)
    (forall₂_congr fun k _ ↦ not_congr (hcoerc_iff k))

/-- Existence and equality of continuous and discrete indices: for `τ > 0`, a hypocoercive
operator `B` with `-B` semi-dissipative has a unique integer `m` that is simultaneously
`m_{HC}(B)` and `m_{dHC}(thetaMethodOp (1 / 2) τ B)`. -/
theorem theorem3_iii_exists_eq_index {τ : ℝ} (hτ : 0 < τ) {B : H →L[ℂ] H}
    (hhyp : B.IsHypocoercive) (hdiss : (-B).IsSemiDissipative) :
    ∃! m : ℕ, B.HasHCIndex m ∧ HasDHCIndex (thetaMethodOp (1 / 2) τ B) m := by
  obtain ⟨m, hm⟩ := ContinuousLinearMap.exists_hasHCIndex_of_isHypocoercive hdiss hhyp
  exact ⟨m, ⟨hm, (hasHCIndex_iff_hasDHCIndex_half hτ hdiss m).mp hm⟩,
    fun m' ⟨hm', _⟩ ↦ hm'.unique hm⟩

/-- Uniqueness of the shared index under the midpoint rule: if `B.HasHCIndex m₁` and
`HasDHCIndex (thetaMethodOp (1 / 2) τ B) m₂` for `τ > 0`, then `m₁ = m₂`. -/
theorem theorem3_iii_eq_of_hasHCIndex {τ : ℝ} (hτ : 0 < τ) {B : H →L[ℂ] H} {m₁ m₂ : ℕ}
    (h₁ : B.HasHCIndex m₁) (h₂ : HasDHCIndex (thetaMethodOp (1 / 2) τ B) m₂) :
    m₁ = m₂ :=
  ((hasHCIndex_iff_hasDHCIndex_half hτ h₁.isSemiDissipative_neg m₁).mp h₁).unique h₂

end MidpointRuleBridge

/-! ### Small-step hypocontractivity for $0 \le \theta < 1/2$ (Remark 2) -/

section Remark2

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Remark 2 (`main.tex:344–350`, v2), part 1: for `0 ≤ θ < 1 / 2` and hypocoercive `B`,
the $\theta$-method operator `thetaMethodOp θ τ B` is hypocontractive for all sufficiently small
step sizes `τ > 0`. -/
theorem remark2_small_step_hypocontractive {θ : ℝ} (hθ_nn : 0 ≤ θ) (hθ_lt : θ < 1 / 2)
    {B : H →L[ℂ] H} (hhyp : B.IsHypocoercive) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Set.Ioo 0 τ₁, IsHypocontractive (thetaMethodOp θ τ B) := by
  have hspec_re : ∀ z ∈ spectrum ℂ (-B), z.re < 0 :=
    (ContinuousLinearMap.isHypocoercive_iff_spectrum_neg_subset_leftHalfPlane B).mp hhyp
  rcases Set.eq_empty_or_nonempty (spectrum ℂ (-B)) with hemp | hne
  · refine ⟨1, zero_lt_one, fun τ hτ ↦ ?_⟩
    have hunit := isUnit_one_add_theta_smul_of_isHypocoercive hθ_nn hτ.1 hhyp
    rw [spectral_remark_isHypocontractive_iff, spectrum_thetaMethodOp hτ.1 hunit, hemp,
      Set.image_empty]
    simp
  · have hcomp : IsCompact (spectrum ℂ (-B)) := _root_.spectrum.isCompact (-B)
    obtain ⟨z₁, hz₁, hz₁_max⟩ := hcomp.exists_isMaxOn hne Complex.continuous_re.continuousOn
    obtain ⟨z₂, hz₂, hz₂_max⟩ := hcomp.exists_isMaxOn hne continuous_norm.continuousOn
    set α : ℝ := -z₁.re
    have hα_pos : 0 < α := neg_pos.mpr (hspec_re z₁ hz₁)
    set M : ℝ := ‖z₂‖
    have hM_pos : 0 < M := norm_pos_iff.mpr fun h0 ↦ by
      have hre := hspec_re z₂ hz₂
      rw [h0, Complex.zero_re] at hre
      exact lt_irrefl 0 hre
    have h12θ : 0 < 1 - 2 * θ := by linarith
    set τ₁ : ℝ := 2 * α / ((1 - 2 * θ) * M ^ 2)
    refine ⟨τ₁, by positivity, fun τ hτ ↦ ?_⟩
    have hτ_pos : 0 < τ := hτ.1
    have hτ_lt : τ < τ₁ := hτ.2
    have hunit := isUnit_one_add_theta_smul_of_isHypocoercive hθ_nn hτ_pos hhyp
    rw [spectral_remark_isHypocontractive_iff, spectrum_thetaMethodOp hτ_pos hunit]
    rintro _ ⟨z, hz, rfl⟩
    have hz_re : z.re < 0 := hspec_re z hz
    have hden : 1 - ((θ * τ : ℝ) : ℂ) * z ≠ 0 :=
      mobiusTheta_denom_ne_zero_of_re_neg hθ_nn hτ_pos hz_re
    rw [mobiusTheta_norm_lt_one_iff hden]
    have hre_le : z.re ≤ -α := by
      have h : z.re ≤ z₁.re := hz₁_max hz
      dsimp only [α]
      linarith
    have hnorm_le : ‖z‖ ≤ M := hz₂_max hz
    have hsq_le : ‖z‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hnorm_le 2
    have h1 : 2 * z.re * τ ≤ -2 * α * τ := by nlinarith
    have h2 : (1 - 2 * θ) * M ^ 2 * τ ^ 2 < 2 * α * τ := by
      have h := (lt_div_iff₀ (by positivity : 0 < (1 - 2 * θ) * M ^ 2)).mp hτ_lt
      have h' : (1 - 2 * θ) * M ^ 2 * τ < 2 * α := by
        simpa only [mul_comm τ] using h
      have hmul := mul_lt_mul_of_pos_right h' hτ_pos
      rwa [mul_assoc ((1 - 2 * θ) * M ^ 2), ← sq] at hmul
    have hquad_le : (1 - 2 * θ) * ‖z‖ ^ 2 * τ ^ 2 ≤ (1 - 2 * θ) * M ^ 2 * τ ^ 2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le h12θ.le) (sq_nonneg τ)
    linarith

/-- Remark 2 (`main.tex:344–350`, v2), part 2: for `0 ≤ θ < 1 / 2` and a hypocoercive operator
`B` with positive HC-index `m > 0`, `thetaMethodOp θ τ B` is hypocontractive yet not
semi-contractive for all sufficiently small step sizes `τ > 0`. -/
theorem remark2_small_step_hypocontractive_not_semiContractive {θ : ℝ} (hθ_nn : 0 ≤ θ)
    (hθ_lt : θ < 1 / 2) {B : H →L[ℂ] H} (hhyp : B.IsHypocoercive) {m : ℕ} (hm_pos : 0 < m)
    (hm : B.HasHCIndex m) :
    ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Set.Ioo 0 τ₁,
      IsHypocontractive (thetaMethodOp θ τ B) ∧ ¬ IsSemiContractive (thetaMethodOp θ τ B) := by
  obtain ⟨τ₁, hτ₁_pos, hτ₁⟩ := remark2_small_step_hypocontractive hθ_nn hθ_lt hhyp
  exact ⟨τ₁, hτ₁_pos, fun τ hτ ↦
    ⟨hτ₁ τ hτ, theorem5_ii_not_semiContractive hθ_nn hθ_lt hhyp hm_pos hm τ hτ.1⟩⟩

end Remark2

/-! ### Non-vacuity witnesses for Theorems 1–3 and Remark 2 -/

section Witnesses

/-- Non-vacuity witness (`m = 0`): on `ℂ`, `B = 1` jointly satisfies the hypotheses and
conclusions of the continuous–discrete bridge for every midpoint step size `τ > 0`. -/
theorem witness_theorem1_3_one_id {τ : ℝ} (hτ : 0 < τ) :
    let B : ℂ →L[ℂ] ℂ := 1
    (-B).IsSemiDissipative ∧
      B.IsHypocoercive ∧
      B.HasHCIndex 0 ∧
      (fun t : ℝ ↦
          ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - 1 * t ^ (2 * 0 + 1))) =o[𝓝[>] 0]
        (fun t : ℝ ↦ t ^ (2 * 0 + 1)) ∧
      IsUnit (1 + ((1 / 2 * τ : ℝ) : ℂ) • B) ∧
      IsSemiContractive (thetaMethodOp (1 / 2) τ B) ∧
      IsHypocontractive (thetaMethodOp (1 / 2) τ B) ∧
      HasDHCIndex (thetaMethodOp (1 / 2) τ B) 0 ∧
      ‖thetaMethodOp (1 / 2) τ B ^ 1‖ < 1 := by
  intro B
  have hm0 : B.HasHCIndex 0 := ContinuousLinearMap.hasHCIndex_one_id
  have hdiss : (-B).IsSemiDissipative := hm0.isSemiDissipative_neg
  have ho : (fun t : ℝ ↦
      ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - 1 * t ^ (2 * 0 + 1))) =o[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ (2 * 0 + 1)) := ContinuousLinearMap.shortTime_asymptotic_one
  have ho_rpow : (fun t : ℝ ↦
      ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - 1 * t ^ (1 : ℝ))) =o[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ (1 : ℝ)) := by
    refine ho.congr' ?_ ?_ <;>
      · filter_upwards [self_mem_nhdsWithin] with t _; simp
  have hhyp : B.IsHypocoercive :=
    (theorem1_isHypocoercive_iff_shortTime hdiss).mpr
      ⟨1, 1, zero_lt_one, zero_lt_one, ho_rpow⟩
  have hunit := isUnit_one_add_theta_smul_of_hermitianPart_nonneg (θ := 1 / 2) (by norm_num) hτ
    hm0.hermitianPart_nonneg
  have hsemi : IsSemiContractive (thetaMethodOp (1 / 2) τ B) :=
    (theorem3_ii_semiDissipative_iff_semiContractive hτ hunit).mp hdiss
  have hhypD : IsHypocontractive (thetaMethodOp (1 / 2) τ B) :=
    (theorem3_i_hypocoercive_iff_hypocontractive hτ hunit).mp hhyp
  have hdm0 : HasDHCIndex (thetaMethodOp (1 / 2) τ B) 0 :=
    (hasHCIndex_iff_hasDHCIndex_half hτ hdiss 0).mp hm0
  have hnorm : ‖thetaMethodOp (1 / 2) τ B ^ 1‖ < 1 :=
    ((theorem2_hasDHCIndex_iff_of_isSemiContractive hsemi 0).mp hdm0).2
  exact ⟨hdiss, hhyp, hm0, ho, hunit, hsemi, hhypD, hdm0, hnorm⟩

/-- Non-vacuity witness (`m = 1`): on `EuclideanSpace ℂ (Fin 2)`, there exists an operator `B`
jointly satisfying the continuous–discrete bridge with `m_{HC}(B) = m_{dHC}(D) = 1`, `t ^ 3`
short-time decay, `‖D ^ 1‖ = 1`, and `‖D ^ 2‖ < 1` for every midpoint step size `τ > 0`. -/
theorem witness_theorem1_3_fin2_hcIndex_one {τ : ℝ} (hτ : 0 < τ) :
    ∃ B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      (-B).IsSemiDissipative ∧
        B.IsHypocoercive ∧
        B.HasHCIndex 1 ∧
        (∃ c : ℝ, 0 < c ∧
          (fun t : ℝ ↦ ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ 3)) =o[𝓝[>] 0]
            (fun t : ℝ ↦ t ^ 3)) ∧
        IsUnit (1 + ((1 / 2 * τ : ℝ) : ℂ) • B) ∧
        IsSemiContractive (thetaMethodOp (1 / 2) τ B) ∧
        IsHypocontractive (thetaMethodOp (1 / 2) τ B) ∧
        HasDHCIndex (thetaMethodOp (1 / 2) τ B) 1 ∧
        ‖thetaMethodOp (1 / 2) τ B ^ 1‖ = 1 ∧
        ‖thetaMethodOp (1 / 2) τ B ^ 2‖ < 1 := by
  obtain ⟨B, hm1, c, hc_pos, ho⟩ := ContinuousLinearMap.shortTime_asymptotic_fin2_hcIndex_one
  have hdiss : (-B).IsSemiDissipative := hm1.isSemiDissipative_neg
  have ho_rpow : (fun t : ℝ ↦
      ‖NormedSpace.exp (-(t : ℂ) • B)‖ - (1 - c * t ^ (3 : ℝ))) =o[𝓝[>] 0]
      (fun t : ℝ ↦ t ^ (3 : ℝ)) := by
    refine ho.congr' ?_ ?_ <;>
      · filter_upwards [self_mem_nhdsWithin] with t _
        rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hhyp : B.IsHypocoercive :=
    (theorem1_isHypocoercive_iff_shortTime hdiss).mpr ⟨3, c, by norm_num, hc_pos, ho_rpow⟩
  have hunit := isUnit_one_add_theta_smul_of_hermitianPart_nonneg (θ := 1 / 2) (by norm_num) hτ
    hm1.hermitianPart_nonneg
  have hsemi : IsSemiContractive (thetaMethodOp (1 / 2) τ B) :=
    (theorem3_ii_semiDissipative_iff_semiContractive hτ hunit).mp hdiss
  have hhypD : IsHypocontractive (thetaMethodOp (1 / 2) τ B) :=
    (theorem3_i_hypocoercive_iff_hypocontractive hτ hunit).mp hhyp
  have hdm1 : HasDHCIndex (thetaMethodOp (1 / 2) τ B) 1 :=
    (hasHCIndex_iff_hasDHCIndex_half hτ hdiss 1).mp hm1
  obtain ⟨hj, h2⟩ := (theorem2_hasDHCIndex_iff_of_isSemiContractive hsemi 1).mp hdm1
  have h1 : ‖thetaMethodOp (1 / 2) τ B ^ 1‖ = 1 :=
    hj 1 (Finset.mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  exact ⟨B, hdiss, hhyp, hm1, ⟨c, hc_pos, ho⟩, hunit, hsemi, hhypD, hdm1, h1, h2⟩

/-- Non-vacuity witness for Remark 2: on `EuclideanSpace ℂ (Fin 2)`, there exists a
hypocoercive operator `B` with `B.HasHCIndex 1` whose explicit Euler discretization
(`θ = 0`) is hypocontractive yet not semi-contractive for all sufficiently small `τ > 0`. -/
theorem witness_remark2_fin2 :
    ∃ B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      B.IsHypocoercive ∧ B.HasHCIndex 1 ∧
        ∃ τ₁ : ℝ, 0 < τ₁ ∧ ∀ τ ∈ Set.Ioo 0 τ₁,
          IsHypocontractive (thetaMethodOp 0 τ B) ∧ ¬ IsSemiContractive (thetaMethodOp 0 τ B) := by
  obtain ⟨B, _, hhyp, hm1, _⟩ := witness_theorem1_3_fin2_hcIndex_one zero_lt_one
  exact ⟨B, hhyp, hm1,
    remark2_small_step_hypocontractive_not_semiContractive le_rfl (by norm_num) hhyp zero_lt_one
      hm1⟩

end Witnesses

end Papers.arxiv_2605_30197

end

end
