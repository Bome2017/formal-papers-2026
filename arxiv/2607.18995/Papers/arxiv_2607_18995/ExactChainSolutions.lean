module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Klaus Regenauer-Lieb, Francois Nicot, Amir
   Saker, "Topological Foundations of Multi-Field Instabilities in Continua: Part 1: Foundations
   Part 2:Analytical Formulation for 1-D Spin Chains Part 3: Numerical Upscaling",
   arXiv:2607.18995 (v1), https://arxiv.org/abs/2607.18995. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2607_18995.Defs
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Exact Analytical Solutions for 1-D Chains and 2:1 Resonance Closure

Closed-form phase-space solutions and dynamical parity dichotomy for the forced frictionless
($\mathsf{D} = 0$) skew-symmetric system $\dot{\mathbf{q}} = \mathsf{L}\mathbf{q} + \mathbf{f}_0$
under sustained axial boundary traction, proved under standard Lean axioms:

1. **Forced skew-symmetric ODE dichotomy**: constant null-mode drift rate $\mathbf{v}_0 \cdot
   \mathbf{f}_0$, work-free kinetic balance, and global initial-value uniqueness.
2. **Odd $N = 3$ VMC Gateway**: explicit trajectory `vmcExactTraj`, invariant drift at rate
   `boundaryWorkRate`, boundedness of $M(t)$, and unbounded secular escape of $V(t)$ and $C(t)$.
3. **Even $N = 4$ Stable Layer and $2:1$ resonance**: determinant $(L_{VM} L_{CE})^2$, unique
   center `fourChannelCenter`, compact torus confinement, and resonant Lissajous solution
   `resExactTraj4` at $(2, 3/2, 5/2)$ closing at every cycle $k (2\pi / \omega_{\mathrm{slow}})$.

## Main declarations

* `Papers.«arxiv-2607.18995».hasDerivAt_null_projection_forced_skew`,
  `Papers.«arxiv-2607.18995».null_projection_eq_mul_time_of_forced_skew`,
  `Papers.«arxiv-2607.18995».hasDerivAt_kineticEnergy_of_forced_skew`,
  `Papers.«arxiv-2607.18995».forced_skew_ode_unique`
* `Papers.«arxiv-2607.18995».vmcFreq`, `Papers.«arxiv-2607.18995».vmcExactTraj`,
  `Papers.«arxiv-2607.18995».hasDerivAt_vmcExactTraj`,
  `Papers.«arxiv-2607.18995».dotProduct_vmcNullVec_vmcExactTraj`,
  `Papers.«arxiv-2607.18995».abs_vmcExactTraj_one_le`,
  `Papers.«arxiv-2607.18995».tendsto_abs_vmcExactTraj_zero_atTop`,
  `Papers.«arxiv-2607.18995».tendsto_abs_vmcExactTraj_two_atTop`
* `Papers.«arxiv-2607.18995».det_fourChannelMatrix`,
  `Papers.«arxiv-2607.18995».fourChannel_equilibrium_iff`,
  `Papers.«arxiv-2607.18995».fourChannel_torus_confinement`,
  `Papers.«arxiv-2607.18995».resMatrix4`, `Papers.«arxiv-2607.18995».ωSlow` (`ωSlow_def`),
  `Papers.«arxiv-2607.18995».ωFast` (`ωFast_def`), `Papers.«arxiv-2607.18995».ωFast_div_ωSlow`,
  `Papers.«arxiv-2607.18995».charpoly_resMatrix4`, `Papers.«arxiv-2607.18995».resExactTraj4`,
  `Papers.«arxiv-2607.18995».cayleyHamilton_resMatrix4`,
  `Papers.«arxiv-2607.18995».resExactTraj4_periodic_closure`

## Source correspondence

* `Paper2_Analytical1D.tex` (`arXiv:2607.18995v1`) §6: `\label{sec:spin}`,
  `\label{eq:forced_cross}`, `\label{eq:secular_drift_axis}`, `\label{sec:null_mode_coupling}`,
  `\label{eq:boundary_forcing}`, `\label{eq:boundary_coupling_proof}`, `\label{prop:nonorth}`,
  `\label{eq:secular_drift_along_axis}`.
* `Paper2_Analytical_Supplement.tex` (`arXiv:2607.18995v1`) §S5--S8: `\label{sec:S5}`,
  `\label{eq:core_governing}`, `\label{eq:initial_cond}`, `\label{sec:S6}`, `\label{sec:S7}`,
  `\label{sec:S8}`, `\label{eq:linear_drift_inv}`, `\label{eq:sol_v}`, `\label{eq:sol_m}`,
  `\label{eq:sol_c}`.
* `Paper3_Upscaling.tex` (`arXiv:2607.18995v1`) §3--4.1: `\label{sec:model_setup}`,
  `\label{sec:numerical}`, `\label{sec:sim1}`, `\label{eq:21resonance}`.
-/

public section

namespace Papers.arxiv_2607_18995

open Matrix Polynomial

/-! ### 1. General Forced Skew-Symmetric ODE Dichotomy and Energetic Balance -/

private lemma eq_const_of_hasDerivAt_zero {f : ℝ → ℝ} (hf : ∀ t, HasDerivAt f 0 t) (t : ℝ) :
    f t = f 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (hf s).differentiableAt) (fun s ↦ (hf s).deriv) t 0
private lemma hasDerivAt_const_dotProduct {N : ℕ} (v : Fin N → ℝ) {q : ℝ → Fin N → ℝ}
    {d : Fin N → ℝ} {t : ℝ} (hq : HasDerivAt q d t) :
    HasDerivAt (fun s ↦ dotProduct v (q s)) (dotProduct v d) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ((hasDerivAt_pi.mp hq) i).const_mul (v i)
private lemma hasDerivAt_self_dotProduct {N : ℕ} {q : ℝ → Fin N → ℝ} {d : Fin N → ℝ} {t : ℝ}
    (hq : HasDerivAt q d t) :
    HasDerivAt (fun s ↦ dotProduct (q s) (q s)) (2 * dotProduct (q t) d) t := by
  have hpi := hasDerivAt_pi.mp hq
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hpi i).fun_mul (hpi i)
  have heq : (∑ i : Fin N, (d i * q t i + q t i * d i)) = 2 * dotProduct (q t) d := by
    rw [dotProduct, Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  simpa only [dotProduct, heq] using hsum
/-- Null-mode projection has constant derivative $\mathbf{v}_0 \cdot \mathbf{f}_0$ under
$\dot{\mathbf{q}} = \mathsf{L}\mathbf{q} + \mathbf{f}_0$ with $\mathsf{L}^T = -\mathsf{L}$. -/
theorem hasDerivAt_null_projection_forced_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) {v₀ f₀ : Fin N → ℝ} (hv₀ : L *ᵥ v₀ = 0) {q : ℝ → Fin N → ℝ}
    (hq : ∀ t, HasDerivAt q (L *ᵥ q t + f₀) t) (t : ℝ) :
    HasDerivAt (fun s ↦ dotProduct v₀ (q s)) (dotProduct v₀ f₀) t := by
  have horth : dotProduct v₀ (L *ᵥ q t) = 0 := by
    rw [dotProduct_mulVec, ← mulVec_transpose, hL, neg_mulVec, hv₀, neg_zero, zero_dotProduct]
  convert hasDerivAt_const_dotProduct v₀ (hq t) using 1
  rw [dotProduct_add, horth, zero_add]
/-- Linear secular drift $\mathbf{v}_0 \cdot \mathbf{q}(t) = (\mathbf{v}_0 \cdot \mathbf{f}_0) t$
from rest along any null vector $\mathsf{L}\mathbf{v}_0 = \mathbf{0}$. -/
theorem null_projection_eq_mul_time_of_forced_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) {v₀ f₀ : Fin N → ℝ} (hv₀ : L *ᵥ v₀ = 0) {q : ℝ → Fin N → ℝ}
    (hq0 : q 0 = 0) (hq : ∀ t, HasDerivAt q (L *ᵥ q t + f₀) t) (t : ℝ) :
    dotProduct v₀ (q t) = dotProduct v₀ f₀ * t := by
  let g : ℝ → ℝ := fun s ↦ dotProduct v₀ (q s) - dotProduct v₀ f₀ * s
  have hg : ∀ s, HasDerivAt g 0 s := fun s ↦ by
    have h1 := hasDerivAt_null_projection_forced_skew hL hv₀ hq s
    have h2 : HasDerivAt (fun r ↦ dotProduct v₀ f₀ * r) (dotProduct v₀ f₀) s := by
      simpa using (hasDerivAt_id' s).const_mul (dotProduct v₀ f₀)
    simpa only [g, sub_self] using h1.fun_sub h2
  have hgt := eq_const_of_hasDerivAt_zero hg t
  simp only [g, hq0, dotProduct_zero, mul_zero, sub_zero] at hgt; linarith
/-- Energetic work balance for conservative forced dynamics ($\mathsf{L}^T = -\mathsf{L}$):
$\frac{d}{dt}(\frac{1}{2}\|\mathbf{q}(t)\|^2) = \mathbf{f}_0 \cdot \mathbf{q}(t)$. -/
theorem hasDerivAt_kineticEnergy_of_forced_skew {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ}
    (hL : Lᵀ = -L) {f₀ : Fin N → ℝ} {q : ℝ → Fin N → ℝ}
    (hq : ∀ t, HasDerivAt q (L *ᵥ q t + f₀) t) (t : ℝ) :
    HasDerivAt (fun s ↦ (2⁻¹ : ℝ) * dotProduct (q s) (q s)) (dotProduct f₀ (q t)) t := by
  convert (hasDerivAt_self_dotProduct (hq t)).const_mul (2⁻¹ : ℝ) using 1
  rw [dotProduct_add, dotProduct_mulVec_self_eq_zero_of_skew hL (q t), zero_add,
    dotProduct_comm (q t) f₀]; ring
/-- Global uniqueness of differentiable trajectories for $\dot{\mathbf{q}} = \mathsf{L}\mathbf{q}
+ \mathbf{f}_0$ with $\mathsf{L}^T = -\mathsf{L}$. -/
theorem forced_skew_ode_unique {N : ℕ} {L : Matrix (Fin N) (Fin N) ℝ} (hL : Lᵀ = -L)
    {f₀ qInit : Fin N → ℝ} {q₁ q₂ : ℝ → Fin N → ℝ} (hq₁0 : q₁ 0 = qInit)
    (hq₂0 : q₂ 0 = qInit) (hq₁ : ∀ t, HasDerivAt q₁ (L *ᵥ q₁ t + f₀) t)
    (hq₂ : ∀ t, HasDerivAt q₂ (L *ᵥ q₂ t + f₀) t) : q₁ = q₂ := by
  let δ : ℝ → Fin N → ℝ := fun t ↦ q₁ t - q₂ t
  have hδ : ∀ t, HasDerivAt δ (L *ᵥ δ t) t := fun t ↦ by
    convert (hq₁ t).sub (hq₂ t) using 1; simp only [δ, mulVec_sub]; abel
  have hnorm : ∀ t, HasDerivAt (fun s ↦ dotProduct (δ s) (δ s)) 0 t := fun t ↦ by
    convert hasDerivAt_self_dotProduct (hδ t) using 1
    rw [dotProduct_mulVec_self_eq_zero_of_skew hL (δ t), mul_zero]
  funext t i
  have ht := eq_const_of_hasDerivAt_zero hnorm t
  have h0 : δ 0 = 0 := by simp [δ, hq₁0, hq₂0]
  rw [h0, dotProduct_zero] at ht
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg (δ t j)).mp ht
  exact sub_eq_zero.mp (mul_self_eq_zero.mp (hsum i (Finset.mem_univ i)))

/-! ### 2. Closed-Form Analytical Solution for the Odd $N = 3$ VMC Gateway -/

/-- Natural precession frequency $\omega = \sqrt{L_{VM}^2 + L_{MC}^2}$ of the $N = 3$ VMC triad. -/
noncomputable def vmcFreq (lVM lMC : ℝ) : ℝ := Real.sqrt (lVM ^ 2 + lMC ^ 2)
theorem vmcFreq_def (lVM lMC : ℝ) : vmcFreq lVM lMC = Real.sqrt (lVM ^ 2 + lMC ^ 2) := by rfl
/-- Closed-form analytical trajectory $\mathbf{q}(t) = (V(t), M(t), C(t))^T$ of the frictionless
$N = 3$ VMC Gateway chain from rest under axial boundary traction $f_0$. -/
noncomputable def vmcExactTraj (lVM lMC f₀ t : ℝ) : Fin 3 → ℝ :=
  let ω := vmcFreq lVM lMC
  ![f₀ * ((lMC ^ 2 / ω ^ 2) * t + (lVM ^ 2 / ω ^ 3) * Real.sin (ω * t)),
    f₀ * (lVM / ω ^ 2) * (Real.cos (ω * t) - 1),
    f₀ * ((lVM * lMC / ω ^ 2) * t - (lVM * lMC / ω ^ 3) * Real.sin (ω * t))]
theorem vmcExactTraj_def (lVM lMC f₀ t : ℝ) :
    vmcExactTraj lVM lMC f₀ t =
      let ω := vmcFreq lVM lMC
      ![f₀ * ((lMC ^ 2 / ω ^ 2) * t + (lVM ^ 2 / ω ^ 3) * Real.sin (ω * t)),
        f₀ * (lVM / ω ^ 2) * (Real.cos (ω * t) - 1),
        f₀ * ((lVM * lMC / ω ^ 2) * t - (lVM * lMC / ω ^ 3) * Real.sin (ω * t))] := by rfl
@[simp] theorem vmcExactTraj_apply_zero (lVM lMC f₀ t : ℝ) :
    vmcExactTraj lVM lMC f₀ t 0 = f₀ * ((lMC ^ 2 / vmcFreq lVM lMC ^ 2) * t +
      (lVM ^ 2 / vmcFreq lVM lMC ^ 3) * Real.sin (vmcFreq lVM lMC * t)) := by rfl
@[simp] theorem vmcExactTraj_apply_one (lVM lMC f₀ t : ℝ) :
    vmcExactTraj lVM lMC f₀ t 1 =
      f₀ * (lVM / vmcFreq lVM lMC ^ 2) * (Real.cos (vmcFreq lVM lMC * t) - 1) := by rfl
@[simp] theorem vmcExactTraj_apply_two (lVM lMC f₀ t : ℝ) :
    vmcExactTraj lVM lMC f₀ t 2 = f₀ * ((lVM * lMC / vmcFreq lVM lMC ^ 2) * t -
      (lVM * lMC / vmcFreq lVM lMC ^ 3) * Real.sin (vmcFreq lVM lMC * t)) := by rfl
/-- The VMC trajectory satisfies the rest initial condition $\mathbf{q}(0) = \mathbf{0}$. -/
@[simp] theorem vmcExactTraj_zero (lVM lMC f₀ : ℝ) : vmcExactTraj lVM lMC f₀ 0 = 0 := by
  ext i; fin_cases i <;> simp
private lemma vmc_freq_sq_pos {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) :
    0 < lVM ^ 2 + lMC ^ 2 :=
  hω.elim (fun h ↦ add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero h) (sq_nonneg lMC))
    (fun h ↦ add_pos_of_nonneg_of_pos (sq_nonneg lVM) (sq_pos_of_ne_zero h))
private lemma vmcFreq_pos {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) : 0 < vmcFreq lVM lMC :=
  Real.sqrt_pos.mpr (vmc_freq_sq_pos hω)
private lemma vmcFreq_sq {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) :
    vmcFreq lVM lMC ^ 2 = lVM ^ 2 + lMC ^ 2 := Real.sq_sqrt (vmc_freq_sq_pos hω).le
private lemma vmcContactMatrix_mulVec_nullVec (lVM lMC : ℝ) :
    vmcContactMatrix lVM lMC *ᵥ vmcNullVec lVM lMC = 0 := by
  ext i
  fin_cases i <;> simp [vmcContactMatrix_def, vmcSkewFull_def, vmcNullVec_def, mulVec, dotProduct,
    Fin.sum_univ_three]
  ring
/-- Whenever $L_{VM} \neq 0 \lor L_{MC} \neq 0$, `vmcExactTraj` satisfies the forced governing
system $\dot{\mathbf{q}} = \mathsf{L}_3 \mathbf{q} + \mathbf{f}_0$ at every time $t$. -/
theorem hasDerivAt_vmcExactTraj {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) (f₀ t : ℝ) :
    HasDerivAt (vmcExactTraj lVM lMC f₀)
      (vmcContactMatrix lVM lMC *ᵥ vmcExactTraj lVM lMC f₀ t + axialForcing 3 f₀) t := by
  have hω_ne : vmcFreq lVM lMC ≠ 0 := (vmcFreq_pos hω).ne'
  have hω_sq : vmcFreq lVM lMC ^ 2 = lVM ^ 2 + lMC ^ 2 := vmcFreq_sq hω
  have hlin : HasDerivAt (fun s ↦ vmcFreq lVM lMC * s) (vmcFreq lVM lMC) t := by
    simpa using (hasDerivAt_id' t).const_mul (vmcFreq lVM lMC)
  rw [hasDerivAt_pi]; intro i
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, vmcExactTraj_apply_zero,
    vmcExactTraj_apply_one, vmcExactTraj_apply_two, vmcContactMatrix_def, vmcSkewFull_def,
    Pi.add_apply, mulVec, dotProduct, Fin.sum_univ_three, Fin.isValue, of_apply, cons_val_zero,
    cons_val_one, cons_val_two, head_cons, tail_cons, axialForcing_apply, Fin.val_zero, Fin.val_one,
    Fin.val_two, one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte]
  · convert (((hasDerivAt_id' t).const_mul (lMC ^ 2 / vmcFreq lVM lMC ^ 2)).fun_add
      (hlin.sin.const_mul (lVM ^ 2 / vmcFreq lVM lMC ^ 3))).const_mul f₀ using 1
    field_simp [hω_ne]; linear_combination f₀ * vmcFreq lVM lMC * hω_sq
  · convert (hlin.cos.sub_const 1).const_mul (f₀ * (lVM / vmcFreq lVM lMC ^ 2)) using 1
    field_simp [hω_ne]; linear_combination f₀ * lVM * Real.sin (vmcFreq lVM lMC * t) * hω_sq
  · convert (((hasDerivAt_id' t).const_mul (lVM * lMC / vmcFreq lVM lMC ^ 2)).fun_sub
      (hlin.sin.const_mul (lVM * lMC / vmcFreq lVM lMC ^ 3))).const_mul f₀ using 1
    field_simp [hω_ne]; ring
/-- Uniqueness of the $N = 3$ VMC Gateway trajectory among differentiable solutions from rest. -/
theorem eq_vmcExactTraj_of_hasDerivAt {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) {f₀ : ℝ}
    {q : ℝ → Fin 3 → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t, HasDerivAt q (vmcContactMatrix lVM lMC *ᵥ q t + axialForcing 3 f₀) t) :
    q = vmcExactTraj lVM lMC f₀ :=
  forced_skew_ode_unique (transpose_vmcContactMatrix lVM lMC) hq0 (vmcExactTraj_zero lVM lMC f₀)
    hq (hasDerivAt_vmcExactTraj hω f₀)
/-- Invariant linear drift equation $\mathbf{v}_0 \cdot \mathbf{q}(t) =
\mathcal{W}_{\mathrm{inject}} t$ for the $N = 3$ VMC Gateway. -/
theorem dotProduct_vmcNullVec_vmcExactTraj {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) (f₀ t : ℝ) :
    dotProduct (vmcNullVec lVM lMC) (vmcExactTraj lVM lMC f₀ t) =
      boundaryWorkRate lVM lMC f₀ * t := by
  rw [null_projection_eq_mul_time_of_forced_skew (transpose_vmcContactMatrix lVM lMC)
    (vmcContactMatrix_mulVec_nullVec lVM lMC) (vmcExactTraj_zero lVM lMC f₀)
    (hasDerivAt_vmcExactTraj hω f₀) t]
  congr 1
  simp only [dotProduct, Fin.sum_univ_three, Fin.isValue, vmcNullVec_zero, vmcNullVec_one,
    vmcNullVec_two, axialForcing_apply, Fin.val_zero, Fin.val_one, Fin.val_two, one_ne_zero,
    OfNat.ofNat_ne_zero, ↓reduceIte, boundaryWorkRate_def]; ring
/-- Mechanical-bridge confinement: $|M(t)| \le 2 |f_0 L_{VM}| / (L_{VM}^2 + L_{MC}^2)$. -/
theorem abs_vmcExactTraj_one_le {lVM lMC : ℝ} (hω : lVM ≠ 0 ∨ lMC ≠ 0) (f₀ t : ℝ) :
    |vmcExactTraj lVM lMC f₀ t 1| ≤ 2 * |f₀ * lVM| / (lVM ^ 2 + lMC ^ 2) := by
  have hsq_pos : 0 < lVM ^ 2 + lMC ^ 2 := vmc_freq_sq_pos hω
  rw [vmcExactTraj_apply_one, vmcFreq_sq hω]
  set θ := vmcFreq lVM lMC * t
  have hcos : |Real.cos θ - 1| ≤ 2 :=
    abs_le.mpr ⟨by linarith [Real.neg_one_le_cos θ], by linarith [Real.cos_le_one θ]⟩
  have hrew : f₀ * (lVM / (lVM ^ 2 + lMC ^ 2)) * (Real.cos θ - 1) =
      (f₀ * lVM / (lVM ^ 2 + lMC ^ 2)) * (Real.cos θ - 1) := by ring
  rw [hrew, abs_mul, abs_div, abs_of_pos hsq_pos, mul_comm (2 : ℝ), ← div_mul_eq_mul_div]
  exact mul_le_mul_of_nonneg_left hcos (div_nonneg (abs_nonneg _) hsq_pos.le)
private lemma tendsto_abs_linear_add_sin_atTop {a b ω : ℝ} (ha : a ≠ 0) :
    Filter.Tendsto (fun t ↦ |a * t + b * Real.sin (ω * t)|) Filter.atTop Filter.atTop := by
  have hlin : Filter.Tendsto (fun t : ℝ ↦ |a| * t - |b|) Filter.atTop Filter.atTop :=
    (Filter.tendsto_id.const_mul_atTop (abs_pos.mpr ha)).atTop_add tendsto_const_nhds
  refine Filter.tendsto_atTop_mono' Filter.atTop ?_ hlin
  filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with t ht
  have hsin : |b * Real.sin (ω * t)| ≤ |b| := by
    rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg b) (Real.abs_sin_le_one (ω * t))
  have htri : |a * t| - |b * Real.sin (ω * t)| ≤ |a * t + b * Real.sin (ω * t)| := by
    simpa [sub_neg_eq_add] using abs_sub_abs_le_abs_sub (a * t) (-(b * Real.sin (ω * t)))
  rw [abs_mul, abs_of_nonneg ht] at htri; linarith
/-- Secular escape of the volumetric channel $V(t)$ when $L_{MC} \neq 0$ and $f_0 \neq 0$. -/
theorem tendsto_abs_vmcExactTraj_zero_atTop {lVM lMC f₀ : ℝ} (hlMC : lMC ≠ 0) (hf₀ : f₀ ≠ 0) :
    Filter.Tendsto (fun t ↦ |vmcExactTraj lVM lMC f₀ t 0|) Filter.atTop Filter.atTop := by
  have ha : f₀ * (lMC ^ 2 / vmcFreq lVM lMC ^ 2) ≠ 0 := mul_ne_zero hf₀
    (div_ne_zero (pow_ne_zero 2 hlMC) (pow_ne_zero 2 (vmcFreq_pos (.inr hlMC)).ne'))
  have hfun : (fun t ↦ |vmcExactTraj lVM lMC f₀ t 0|) = fun t ↦
      |(f₀ * (lMC ^ 2 / vmcFreq lVM lMC ^ 2)) * t +
        (f₀ * (lVM ^ 2 / vmcFreq lVM lMC ^ 3)) * Real.sin (vmcFreq lVM lMC * t)| := by
    ext t; simp only [vmcExactTraj_apply_zero]; congr 1; ring
  exact hfun ▸ tendsto_abs_linear_add_sin_atTop ha
/-- Secular escape of the configurational channel $C(t)$ when $L_{VM}, L_{MC}, f_0 \neq 0$. -/
theorem tendsto_abs_vmcExactTraj_two_atTop {lVM lMC f₀ : ℝ} (hlVM : lVM ≠ 0) (hlMC : lMC ≠ 0)
    (hf₀ : f₀ ≠ 0) :
    Filter.Tendsto (fun t ↦ |vmcExactTraj lVM lMC f₀ t 2|) Filter.atTop Filter.atTop := by
  have ha : f₀ * (lVM * lMC / vmcFreq lVM lMC ^ 2) ≠ 0 := mul_ne_zero hf₀
    (div_ne_zero (mul_ne_zero hlVM hlMC) (pow_ne_zero 2 (vmcFreq_pos (.inl hlVM)).ne'))
  have hfun : (fun t ↦ |vmcExactTraj lVM lMC f₀ t 2|) = fun t ↦
      |(f₀ * (lVM * lMC / vmcFreq lVM lMC ^ 2)) * t +
        (-(f₀ * (lVM * lMC / vmcFreq lVM lMC ^ 3))) * Real.sin (vmcFreq lVM lMC * t)| := by
    ext t; simp only [vmcExactTraj_apply_two]; congr 1; ring
  exact hfun ▸ tendsto_abs_linear_add_sin_atTop ha

/-! ### 3. Even $N = 4$ Stable Layer Confinement and Exact $2:1$ Resonance Closure -/

/-- `fourChannelMatrix lVM lMC lCE` coincides with `skewChain 4` carrying `[lVM, lMC, lCE]`. -/
theorem fourChannelMatrix_eq_skewChain (lVM lMC lCE : ℝ) :
    fourChannelMatrix lVM lMC lCE = skewChain 4 (fun k ↦ [lVM, lMC, lCE].getD k 0) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [fourChannelMatrix_def, skewChain_apply]
/-- Determinant of `fourChannelMatrix`: $\det(\mathsf{L}_4) = (L_{VM} L_{CE})^2$. -/
theorem det_fourChannelMatrix (lVM lMC lCE : ℝ) :
    (fourChannelMatrix lVM lMC lCE).det = (lVM * lCE) ^ 2 := by
  rw [fourChannelMatrix_eq_skewChain, skewChain_def, Matrix.det_tridiagonalMatrix_add_two,
    Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_add_two,
    Matrix.det_tridiagonalMatrix_one, Matrix.det_tridiagonalMatrix_zero]
  simp only [List.getD_cons_succ, List.getD_cons_zero]; ring
/-- Characteristic polynomial $\chi_{\mathsf{L}_4}(X) = X^4 + (L_{VM}^2 + L_{MC}^2 + L_{CE}^2) X^2
+ (L_{VM} L_{CE})^2$. -/
theorem charpoly_fourChannelMatrix (lVM lMC lCE : ℝ) :
    (fourChannelMatrix lVM lMC lCE).charpoly =
      X ^ 4 + C (lVM ^ 2 + lMC ^ 2 + lCE ^ 2) * X ^ 2 + C ((lVM * lCE) ^ 2) := by
  let γ : ℕ → ℝ := fun k ↦ [lVM, lMC, lCE].getD k 0
  have hcm : (fourChannelMatrix lVM lMC lCE).charmatrix =
      Matrix.tridiagonalMatrix (fun k ↦ C (γ k)) (fun _ ↦ X) (fun k ↦ -C (γ k)) 4 := by
    rw [fourChannelMatrix_eq_skewChain]; refine Matrix.ext fun i j ↦ ?_
    by_cases hij : i = j
    · subst hij; simp [Matrix.tridiagonalMatrix_apply]
    · have hval : (i : ℕ) ≠ (j : ℕ) := fun h ↦ hij (Fin.ext h)
      rw [Matrix.charmatrix_apply_ne _ _ _ hij, skewChain_apply, Matrix.tridiagonalMatrix_apply,
        ite_eq_right_iff.mpr fun h ↦ (hval h).elim, ite_eq_right_iff.mpr fun h ↦ (hval h).elim]
      split_ifs <;> simp [γ]
  change (fourChannelMatrix lVM lMC lCE).charmatrix.det = _
  rw [hcm, Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_add_two,
    Matrix.det_tridiagonalMatrix_add_two, Matrix.det_tridiagonalMatrix_one,
    Matrix.det_tridiagonalMatrix_zero]
  simp only [γ, List.getD_cons_succ, List.getD_cons_zero, C_add, C_mul, C_pow]; ring
/-- When $L_{VM}, L_{CE} \neq 0$, `fourChannelCenter` solves $\mathsf{L}_4 \mathbf{q} +
\mathbf{f}_0 = 0$. -/
theorem fourChannelCenter_equilibrium {lVM lMC lCE : ℝ} (hlVM : lVM ≠ 0) (hlCE : lCE ≠ 0)
    (f₀ : ℝ) :
    fourChannelMatrix lVM lMC lCE *ᵥ fourChannelCenter lVM lMC lCE f₀ + axialForcing 4 f₀ = 0 := by
  ext i; fin_cases i <;> simp [fourChannelMatrix_def, fourChannelCenter_def]
  · field_simp [hlVM]; ring
  · field_simp [hlVM, hlCE]; ring
/-- Uniqueness characterization of the shifted equilibrium center `fourChannelCenter`. -/
theorem fourChannel_equilibrium_iff {lVM lMC lCE : ℝ} (hlVM : lVM ≠ 0) (hlCE : lCE ≠ 0)
    (f₀ : ℝ) (q : Fin 4 → ℝ) :
    fourChannelMatrix lVM lMC lCE *ᵥ q + axialForcing 4 f₀ = 0 ↔
      q = fourChannelCenter lVM lMC lCE f₀ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ fourChannelCenter_equilibrium hlVM hlCE f₀⟩
  have h0 := congr_fun h 0; have h1 := congr_fun h 1
  have h2 := congr_fun h 2; have h3 := congr_fun h 3
  simp only [fourChannelMatrix_def, Pi.add_apply, Pi.zero_apply, mulVec, dotProduct,
    Fin.sum_univ_four, Fin.isValue, of_apply, cons_val_zero, cons_val_one, cons_val_two,
    cons_val_three, head_cons, tail_cons, axialForcing_apply, Fin.coe_ofNat_eq_mod, Nat.reduceMod,
    one_ne_zero, OfNat.ofNat_ne_zero, ↓reduceIte, zero_mul, zero_add, add_zero] at h0 h1 h2 h3
  have hq2 : q 2 = 0 := (mul_eq_zero.mp (show lCE * q 2 = 0 by linarith)).resolve_left hlCE
  have hq0 : q 0 = 0 := by
    rw [hq2, mul_zero, add_zero] at h1
    exact (mul_eq_zero.mp (show lVM * q 0 = 0 by linarith)).resolve_left hlVM
  have hq1 : q 1 = -f₀ / lVM := (eq_div_iff hlVM).mpr (by linarith)
  have hq3 : q 3 = -(lMC * f₀) / (lVM * lCE) := by
    rw [eq_div_iff (mul_ne_zero hlVM hlCE)]; rw [hq1] at h2; field_simp [hlVM] at h2; linarith
  ext i; fin_cases i <;> simp [fourChannelCenter_def, hq0, hq1, hq2, hq3]
/-- Compact torus confinement for $N = 4$: every trajectory from rest preserves
$\|\mathbf{q}(t) - \mathbf{q}_{\mathrm{center}}\|^2 = \|\mathbf{q}_{\mathrm{center}}\|^2$. -/
theorem fourChannel_torus_confinement {lVM lMC lCE : ℝ} (hlVM : lVM ≠ 0) (hlCE : lCE ≠ 0)
    {f₀ : ℝ} {q : ℝ → Fin 4 → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t, HasDerivAt q (fourChannelMatrix lVM lMC lCE *ᵥ q t + axialForcing 4 f₀) t)
    (t : ℝ) : dotProduct (q t - fourChannelCenter lVM lMC lCE f₀)
      (q t - fourChannelCenter lVM lMC lCE f₀) =
      dotProduct (fourChannelCenter lVM lMC lCE f₀) (fourChannelCenter lVM lMC lCE f₀) := by
  set c := fourChannelCenter lVM lMC lCE f₀
  let z : ℝ → Fin 4 → ℝ := fun s ↦ q s - c
  have heq : fourChannelMatrix lVM lMC lCE *ᵥ c + axialForcing 4 f₀ = 0 :=
    fourChannelCenter_equilibrium hlVM hlCE f₀
  have hz : ∀ s, HasDerivAt z (fourChannelMatrix lVM lMC lCE *ᵥ z s) s := fun s ↦ by
    convert (hq s).sub (hasDerivAt_const s c) using 1
    have hfc : axialForcing 4 f₀ = -(fourChannelMatrix lVM lMC lCE *ᵥ c) :=
      eq_neg_of_add_eq_zero_right heq
    simp only [z, mulVec_sub, hfc]; abel
  have hconst : ∀ s, HasDerivAt (fun r ↦ dotProduct (z r) (z r)) 0 s := fun s ↦ by
    convert hasDerivAt_self_dotProduct (hz s) using 1
    rw [dotProduct_mulVec_self_eq_zero_of_skew (transpose_fourChannelMatrix lVM lMC lCE), mul_zero]
  simpa [z, hq0] using eq_const_of_hasDerivAt_zero hconst t
/-- Global norm bound $\|\mathbf{q}(t)\|^2 \le 4 \|\mathbf{q}_{\mathrm{center}}\|^2$ for all
non-degenerate $N = 4$ couplings. -/
theorem fourChannel_normSq_le {lVM lMC lCE : ℝ} (hlVM : lVM ≠ 0) (hlCE : lCE ≠ 0)
    {f₀ : ℝ} {q : ℝ → Fin 4 → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t, HasDerivAt q (fourChannelMatrix lVM lMC lCE *ᵥ q t + axialForcing 4 f₀) t)
    (t : ℝ) : dotProduct (q t) (q t) ≤
      4 * dotProduct (fourChannelCenter lVM lMC lCE f₀) (fourChannelCenter lVM lMC lCE f₀) := by
  set c := fourChannelCenter lVM lMC lCE f₀
  have hconf := fourChannel_torus_confinement hlVM hlCE hq0 hq t
  have hpar : dotProduct (q t) (q t) + dotProduct (q t - (2 : ℝ) • c) (q t - (2 : ℝ) • c) =
      2 * dotProduct (q t - c) (q t - c) + 2 * dotProduct c c := by
    simp only [dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hnn : 0 ≤ dotProduct (q t - (2 : ℝ) • c) (q t - (2 : ℝ) • c) :=
    Finset.sum_nonneg fun i _ ↦ mul_self_nonneg ((q t - (2 : ℝ) • c) i)
  linarith
/-- Benchmark four-channel Stable Layer matrix at $(L_{VM}, L_{MC}, L_{CE}) = (2, 3/2, 5/2)$. -/
noncomputable def resMatrix4 : Matrix (Fin 4) (Fin 4) ℝ := fourChannelMatrix 2 (3 / 2) (5 / 2)
theorem resMatrix4_def : resMatrix4 = fourChannelMatrix 2 (3 / 2) (5 / 2) := by rfl
@[simp] theorem resMatrix4_apply (i j : Fin 4) :
    resMatrix4 i j = fourChannelMatrix 2 (3 / 2) (5 / 2) i j := by rfl
@[simp] theorem transpose_resMatrix4 : resMatrix4ᵀ = -resMatrix4 :=
  transpose_fourChannelMatrix 2 (3 / 2) (5 / 2)
/-- Slow modal angular frequency $\omega_{\mathrm{slow}} = \sqrt{5/2}$ of `resMatrix4`. -/
noncomputable def ωSlow : ℝ := Real.sqrt (5 / 2)
theorem ωSlow_def : ωSlow = Real.sqrt (5 / 2) := by rfl
/-- Fast modal angular frequency $\omega_{\mathrm{fast}} = \sqrt{10}$ of `resMatrix4`. -/
noncomputable def ωFast : ℝ := Real.sqrt 10
theorem ωFast_def : ωFast = Real.sqrt 10 := by rfl
private lemma ωSlow_pos : 0 < ωSlow := by rw [ωSlow_def]; positivity
private lemma ωSlow_sq : ωSlow ^ 2 = 5 / 2 := by rw [ωSlow_def, Real.sq_sqrt (by positivity)]
private lemma ωFast_pos : 0 < ωFast := by rw [ωFast_def]; positivity
private lemma ωFast_sq : ωFast ^ 2 = 10 := by rw [ωFast_def, Real.sq_sqrt (by positivity)]
/-- Exact $2:1$ frequency doubling relation $\omega_{\mathrm{fast}} = 2 \omega_{\mathrm{slow}}$. -/
theorem ωFast_eq_two_mul_ωSlow : ωFast = 2 * ωSlow := by
  rw [ωFast_def, ωSlow_def, show (10 : ℝ) = 2 ^ 2 * (5 / 2) by norm_num,
    Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
/-- Exact $2:1$ frequency ratio $\omega_{\mathrm{fast}} / \omega_{\mathrm{slow}} = 2$. -/
theorem ωFast_div_ωSlow : ωFast / ωSlow = 2 := by
  rw [ωFast_eq_two_mul_ωSlow, mul_div_cancel_right₀ 2 ωSlow_pos.ne']
/-- Characteristic polynomial factorization $\chi_{\mathsf{L}_4}(X) = (X^2 + 5/2)(X^2 + 10)$. -/
theorem charpoly_resMatrix4 :
    resMatrix4.charpoly = (X ^ 2 + C (5 / 2 : ℝ)) * (X ^ 2 + C (10 : ℝ)) := by
  rw [resMatrix4_def, charpoly_fourChannelMatrix]
  have h1 : (2 : ℝ) ^ 2 + (3 / 2) ^ 2 + (5 / 2) ^ 2 = 5 / 2 + 10 := by norm_num
  have h2 : (2 * (5 / 2 : ℝ)) ^ 2 = (5 / 2) * 10 := by norm_num
  rw [h1, h2, C_add, C_mul]; ring
/-- Complex roots of `resMatrix4`: $\pm i\omega_{\mathrm{slow}}, \pm i\omega_{\mathrm{fast}}$. -/
theorem isRoot_charpoly_resMatrix4_complex_iff (z : ℂ) :
    ((resMatrix4.map (algebraMap ℝ ℂ)).charpoly).IsRoot z ↔ z = Complex.I * ωSlow ∨
      z = -(Complex.I * ωSlow) ∨ z = Complex.I * ωFast ∨ z = -(Complex.I * ωFast) := by
  rw [Matrix.charpoly_map, charpoly_resMatrix4]
  simp only [Polynomial.IsRoot.def, Polynomial.map_mul, Polynomial.map_add, Polynomial.map_pow,
    Polynomial.map_X, Polynomial.map_C, Complex.coe_algebraMap, Polynomial.eval_mul,
    Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; push_cast
  have hs : (Complex.I * (ωSlow : ℂ)) ^ 2 = -(5 / 2 : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ωSlow_sq]; push_cast; ring
  have hf : (Complex.I * (ωFast : ℂ)) ^ 2 = -(10 : ℂ) := by
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, ωFast_sq]; push_cast; ring
  rw [show z ^ 2 + 5 / 2 = (z - Complex.I * ωSlow) * (z + Complex.I * ωSlow) by
      linear_combination hs,
    show z ^ 2 + 10 = (z - Complex.I * ωFast) * (z + Complex.I * ωFast) by linear_combination hf,
    mul_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, sub_eq_zero,
    add_eq_zero_iff_eq_neg]; tauto
/-- Cayley-Hamilton identity $(\mathsf{L}_4^2 + \frac{5}{2} I)(\mathsf{L}_4^2 + 10 I) = 0$. -/
theorem cayleyHamilton_resMatrix4 :
    (resMatrix4 ^ 2 + (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
      (resMatrix4 ^ 2 + (10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 := by
  have hch := Matrix.aeval_self_charpoly resMatrix4
  rw [charpoly_resMatrix4] at hch; simpa [Algebra.algebraMap_eq_smul_one] using hch
/-- Slow-mode cosine amplitude vector $\mathbf{a}_1 \in \ker(\mathsf{L}_4^2 + \frac{5}{2} I)$. -/
noncomputable def resSlowAmp (f₀ : ℝ) : Fin 4 → ℝ :=
  let v := -fourChannelCenter 2 (3 / 2) (5 / 2) f₀
  (2 / 15 : ℝ) • ((10 : ℝ) • v + resMatrix4 ^ 2 *ᵥ v)
theorem resSlowAmp_def (f₀ : ℝ) : resSlowAmp f₀ =
    let v := -fourChannelCenter 2 (3 / 2) (5 / 2) f₀
    (2 / 15 : ℝ) • ((10 : ℝ) • v + resMatrix4 ^ 2 *ᵥ v) := by rfl
@[simp] theorem resSlowAmp_apply (f₀ : ℝ) (i : Fin 4) : resSlowAmp f₀ i = (2 / 15 : ℝ) *
    (10 * (-fourChannelCenter 2 (3 / 2) (5 / 2) f₀ i) +
      (resMatrix4 ^ 2 *ᵥ (-fourChannelCenter 2 (3 / 2) (5 / 2) f₀)) i) := by rfl
/-- Fast-mode cosine amplitude vector $\mathbf{a}_2 \in \ker(\mathsf{L}_4^2 + 10 I)$. -/
noncomputable def resFastAmp (f₀ : ℝ) : Fin 4 → ℝ :=
  let v := -fourChannelCenter 2 (3 / 2) (5 / 2) f₀
  (-(2 / 15 : ℝ)) • ((5 / 2 : ℝ) • v + resMatrix4 ^ 2 *ᵥ v)
theorem resFastAmp_def (f₀ : ℝ) : resFastAmp f₀ =
    let v := -fourChannelCenter 2 (3 / 2) (5 / 2) f₀
    (-(2 / 15 : ℝ)) • ((5 / 2 : ℝ) • v + resMatrix4 ^ 2 *ᵥ v) := by rfl
@[simp] theorem resFastAmp_apply (f₀ : ℝ) (i : Fin 4) : resFastAmp f₀ i = (-(2 / 15 : ℝ)) *
    ((5 / 2 : ℝ) * (-fourChannelCenter 2 (3 / 2) (5 / 2) f₀ i) +
      (resMatrix4 ^ 2 *ᵥ (-fourChannelCenter 2 (3 / 2) (5 / 2) f₀)) i) := by rfl
private lemma resSlowAmp_add_resFastAmp (f₀ : ℝ) :
    resSlowAmp f₀ + resFastAmp f₀ = -fourChannelCenter 2 (3 / 2) (5 / 2) f₀ := by
  ext i; simp only [Pi.add_apply, resSlowAmp_apply, resFastAmp_apply, Pi.neg_apply]; ring
private lemma sq_mulVec_spectralProj {L : Matrix (Fin 4) (Fin 4) ℝ} {μ₁ μ₂ κ : ℝ}
    (h : (L ^ 2 + μ₁ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
      (L ^ 2 + μ₂ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0) (v : Fin 4 → ℝ) :
    L ^ 2 *ᵥ (κ • (μ₂ • v + L ^ 2 *ᵥ v)) = -μ₁ • (κ • (μ₂ • v + L ^ 2 *ᵥ v)) := by
  have hp : μ₂ • v + L ^ 2 *ᵥ v = (L ^ 2 + μ₂ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ v := by
    rw [add_mulVec, smul_mulVec, one_mulVec, add_comm]
  have h0 : (L ^ 2 + μ₁ • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *ᵥ (κ • (μ₂ • v + L ^ 2 *ᵥ v)) = 0 := by
    rw [mulVec_smul, hp, mulVec_mulVec, h, zero_mulVec, smul_zero]
  rw [add_mulVec, smul_mulVec, one_mulVec] at h0
  rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h0
private lemma hasDerivAt_harmonicMode {L : Matrix (Fin 4) (Fin 4) ℝ} {a : Fin 4 → ℝ} {ω : ℝ}
    (hω : ω ≠ 0) (ha : L ^ 2 *ᵥ a = -(ω ^ 2) • a) (t : ℝ) :
    HasDerivAt (fun s ↦ Real.cos (ω * s) • a + (Real.sin (ω * s) / ω) • (L *ᵥ a))
      (L *ᵥ (Real.cos (ω * t) • a + (Real.sin (ω * t) / ω) • (L *ᵥ a))) t := by
  have hlin : HasDerivAt (fun s ↦ ω * s) ω t := by simpa using (hasDerivAt_id' t).const_mul ω
  have hsin : HasDerivAt (fun s ↦ Real.sin (ω * s) / ω) (Real.cos (ω * t)) t := by
    convert hlin.sin.div_const ω using 1; field_simp [hω]
  have hsq : L *ᵥ (L *ᵥ a) = -(ω ^ 2) • a := by rw [mulVec_mulVec, ← sq, ha]
  rw [hasDerivAt_pi]; intro i
  convert (hlin.cos.mul_const (a i)).fun_add (hsin.mul_const ((L *ᵥ a) i)) using 1
  simp only [mulVec_add, mulVec_smul, hsq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hω]; ring
/-- Closed-form analytical trajectory $\mathbf{q}(t) \in \mathbb{R}^4$ for the resonant $N = 4$
Stable Layer (`L_VM = 2`, `L_MC = 3/2`, `L_CE = 5/2`) under axial forcing $f_0$, around
`fourChannelCenter 2 (3 / 2) (5 / 2) f₀`. -/
noncomputable def resExactTraj4 (f₀ t : ℝ) : Fin 4 → ℝ :=
  fourChannelCenter 2 (3 / 2) (5 / 2) f₀ + Real.cos (ωSlow * t) • resSlowAmp f₀ +
    (Real.sin (ωSlow * t) / ωSlow) • (resMatrix4 *ᵥ resSlowAmp f₀) +
    Real.cos (ωFast * t) • resFastAmp f₀ +
    (Real.sin (ωFast * t) / ωFast) • (resMatrix4 *ᵥ resFastAmp f₀)
theorem resExactTraj4_def (f₀ t : ℝ) :
    resExactTraj4 f₀ t = fourChannelCenter 2 (3 / 2) (5 / 2) f₀ +
      Real.cos (ωSlow * t) • resSlowAmp f₀ +
      (Real.sin (ωSlow * t) / ωSlow) • (resMatrix4 *ᵥ resSlowAmp f₀) +
      Real.cos (ωFast * t) • resFastAmp f₀ +
      (Real.sin (ωFast * t) / ωFast) • (resMatrix4 *ᵥ resFastAmp f₀) := by rfl
@[simp] theorem resExactTraj4_apply (f₀ t : ℝ) (i : Fin 4) :
    resExactTraj4 f₀ t i = fourChannelCenter 2 (3 / 2) (5 / 2) f₀ i +
      Real.cos (ωSlow * t) * resSlowAmp f₀ i +
      (Real.sin (ωSlow * t) / ωSlow) * (resMatrix4 *ᵥ resSlowAmp f₀) i +
      Real.cos (ωFast * t) * resFastAmp f₀ i +
      (Real.sin (ωFast * t) / ωFast) * (resMatrix4 *ᵥ resFastAmp f₀) i := by rfl
/-- The resonant $N = 4$ analytical trajectory starts from rest: $\mathbf{q}(0) = \mathbf{0}$. -/
@[simp] theorem resExactTraj4_zero (f₀ : ℝ) : resExactTraj4 f₀ 0 = 0 := by
  rw [resExactTraj4_def]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_div, one_smul, zero_smul, add_zero]
  rw [add_assoc, resSlowAmp_add_resFastAmp, add_neg_cancel]
/-- `resExactTraj4` satisfies $\dot{\mathbf{q}} = \mathsf{L}_4 \mathbf{q} + \mathbf{f}_0$ at every
time $t \in \mathbb{R}$. -/
theorem hasDerivAt_resExactTraj4 (f₀ t : ℝ) :
    HasDerivAt (resExactTraj4 f₀) (resMatrix4 *ᵥ resExactTraj4 f₀ t + axialForcing 4 f₀) t := by
  have hcomm : (resMatrix4 ^ 2 + (10 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) *
      (resMatrix4 ^ 2 + (5 / 2 : ℝ) • (1 : Matrix (Fin 4) (Fin 4) ℝ)) = 0 := by
    have hch := Matrix.aeval_self_charpoly resMatrix4
    rw [charpoly_resMatrix4, mul_comm] at hch; simpa [Algebra.algebraMap_eq_smul_one] using hch
  have hmS := hasDerivAt_harmonicMode (L := resMatrix4) (a := resSlowAmp f₀) ωSlow_pos.ne'
    (by rw [resSlowAmp_def, sq_mulVec_spectralProj cayleyHamilton_resMatrix4, ωSlow_sq]) t
  have hmF := hasDerivAt_harmonicMode (L := resMatrix4) (a := resFastAmp f₀) ωFast_pos.ne'
    (by rw [resFastAmp_def, sq_mulVec_spectralProj hcomm, ωFast_sq]) t
  have heq : resMatrix4 *ᵥ fourChannelCenter 2 (3 / 2) (5 / 2) f₀ + axialForcing 4 f₀ = 0 :=
    fourChannelCenter_equilibrium (by norm_num) (by norm_num) f₀
  have hsum := ((hasDerivAt_const t (fourChannelCenter 2 (3 / 2) (5 / 2) f₀)).fun_add hmS).fun_add
    hmF
  convert hsum using 1
  · ext s i; simp only [resExactTraj4_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · have hfc : axialForcing 4 f₀ = -(resMatrix4 *ᵥ fourChannelCenter 2 (3 / 2) (5 / 2) f₀) :=
      eq_neg_of_add_eq_zero_right heq
    rw [resExactTraj4_def, hfc]; simp only [mulVec_add]; abel
/-- Uniqueness of the resonant $N = 4$ trajectory among differentiable solutions from rest. -/
theorem eq_resExactTraj4_of_hasDerivAt {f₀ : ℝ} {q : ℝ → Fin 4 → ℝ} (hq0 : q 0 = 0)
    (hq : ∀ t, HasDerivAt q (resMatrix4 *ᵥ q t + axialForcing 4 f₀) t) :
    q = resExactTraj4 f₀ :=
  forced_skew_ode_unique transpose_resMatrix4 hq0 (resExactTraj4_zero f₀) hq
    (hasDerivAt_resExactTraj4 f₀)
/-- Periodicity of `resExactTraj4` over every integer multiple of $T_{\mathrm{slow}} =
2\pi / \omega_{\mathrm{slow}}$. -/
theorem resExactTraj4_add_int_mul_slowPeriod (f₀ t : ℝ) (k : ℤ) :
    resExactTraj4 f₀ (t + (k : ℝ) * (2 * Real.pi / ωSlow)) = resExactTraj4 f₀ t := by
  have hs_ne : ωSlow ≠ 0 := ωSlow_pos.ne'
  have hargS : ωSlow * (t + (k : ℝ) * (2 * Real.pi / ωSlow)) =
      ωSlow * t + (k : ℝ) * (2 * Real.pi) := by field_simp [hs_ne]
  have hargF : ωFast * (t + (k : ℝ) * (2 * Real.pi / ωSlow)) =
      ωFast * t + ((2 * k : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [ωFast_eq_two_mul_ωSlow]; push_cast; field_simp [hs_ne]
  simp only [resExactTraj4_def, hargS, hargF, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]
/-- Exact finite-time orbital closure under the $2:1$ resonance: at every integer cycle $k \in
\mathbb{Z}$ of $2\pi / \omega_{\mathrm{slow}}$, $\mathbf{q}(k T_{\mathrm{slow}}) = \mathbf{0}$. -/
theorem resExactTraj4_periodic_closure (f₀ : ℝ) (k : ℤ) :
    resExactTraj4 f₀ ((k : ℝ) * (2 * Real.pi / ωSlow)) = 0 := by
  simpa using resExactTraj4_add_int_mul_slowPeriod f₀ 0 k

end Papers.arxiv_2607_18995

end
