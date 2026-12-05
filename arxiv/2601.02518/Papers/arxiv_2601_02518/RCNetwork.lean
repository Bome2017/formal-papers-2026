module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Carlos A. Cadavid, Paulina Hoyos, Jay Jorgenson, Lejla Smajlović, and J. D. Vélez,
"Diffusion Computation versus Quantum Computation: A Comparative Model for Order Finding and
Factoring", arXiv:2601.02518 (v1), https://arxiv.org/abs/2601.02518. Original paper copyright
(c) 2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.ElectricalNetwork.MatrixResistance
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Continuous-Time RC-Network Implementation of the Diffusion Primitive

Formalization of Section 9 of Cadavid, Hoyos, Jorgenson, Smajlović, and Vélez
(`arXiv:2601.02518v1`) on `ElectricalNetwork.ResistorNetwork` and `ResistorNetwork.laplacianMatrix`:
Kirchhoff's current law, the continuous-time RC heat semigroup `W_t = exp(-(t / C) L)`, exact
discrete sampling at time step `Δt`, and the `O(Δt^2)` first-order expansion in operator norm,
entrywise, and applied to voltage vectors.

## Main declarations

- `Papers.arxiv_2601_02518.laplacianMatrix_mulVec_apply`: Kirchhoff's current law
  `(L v)_i = ∑_j g_{ij} (v_i - v_j)`.
- `Papers.arxiv_2601_02518.rcSampledOp`: sampled discrete-time RC diffusion operator
  `W_{Δt} = exp(-(Δt / C) L)`.
- `Papers.arxiv_2601_02518.rcVoltage`: continuous-time node voltage vector
  `V(t) = exp(-(t / C) L) V₀`.
- `Papers.arxiv_2601_02518.hasDerivAt_rcVoltage`,
  `Papers.arxiv_2601_02518.rcVoltage_deriv_eq`: continuous-time RC diffusion ODE
  `C · d/dt V(t) = -L V(t)`.
- `Papers.arxiv_2601_02518.rcVoltage_succ_mul`,
  `Papers.arxiv_2601_02518.rcVoltage_nat_mul`: exact discrete sampling identities
  `V((n + 1) Δt) = W_{Δt} V(n Δt)` and `V(n Δt) = (W_{Δt})^n V₀`.
- `Papers.arxiv_2601_02518.rcSampledOp_sub_firstOrder_isBigO`,
  `Papers.arxiv_2601_02518.rcSampledOp_sub_firstOrder_entry_isBigO`,
  `Papers.arxiv_2601_02518.rcSampledOp_mulVec_sub_firstOrder_isBigO`: `O(Δt^2)` first-order
  expansion as `Δt → 0`.

## Source correspondence

Corresponds to Section 9 (, equations ,
, ) of
`main_Jan1_PH_final.tex` (`arXiv:2601.02518v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02518

open ElectricalNetwork Filter
open scoped Matrix Topology

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Kirchhoff's current law identity for `N.laplacianMatrix`:
`(N.laplacianMatrix *ᵥ v) i = ∑ j : V, N.conductance i j * (v i - v j)`. -/
theorem laplacianMatrix_mulVec_apply (N : ResistorNetwork V) (v : V → ℝ) (i : V) :
    (N.laplacianMatrix *ᵥ v) i = ∑ j : V, N.conductance i j * (v i - v j) := by
  rw [N.laplacianMatrix_mulVec_eq_netCurrent v, N.netCurrent_apply]

/-- The sampled discrete-time RC diffusion operator `W_{Δt} = exp(-(Δt / C) L)` associated to
a resistor network `N` with node capacitance `C` and sampling step `Δt`. -/
noncomputable def rcSampledOp (N : ResistorNetwork V) (C Δt : ℝ) : Matrix V V ℝ :=
  NormedSpace.exp (-(Δt / C) • N.laplacianMatrix)

/-- Unfolding lemma for `rcSampledOp`. -/
lemma rcSampledOp_def (N : ResistorNetwork V) (C Δt : ℝ) :
    rcSampledOp N C Δt = NormedSpace.exp (-(Δt / C) • N.laplacianMatrix) := by
  unfold rcSampledOp; rfl

/-- At `Δt = 0`, `rcSampledOp N C 0 = 1`. -/
@[simp]
lemma rcSampledOp_zero (N : ResistorNetwork V) (C : ℝ) : rcSampledOp N C 0 = 1 := by
  simp [rcSampledOp_def]

/-- The semigroup property `W_{s + t} = W_s W_t` for the continuous-time RC diffusion operator. -/
theorem rcSampledOp_add (N : ResistorNetwork V) (C s t : ℝ) :
    rcSampledOp N C (s + t) = rcSampledOp N C s * rcSampledOp N C t := by
  simp only [rcSampledOp_def]
  have hadd : -((s + t) / C) • N.laplacianMatrix =
      (-(s / C) • N.laplacianMatrix) + (-(t / C) • N.laplacianMatrix) := by
    rw [← add_smul]; congr 1; ring
  rw [hadd]
  exact Matrix.exp_add_of_commute _ _ (((Commute.refl N.laplacianMatrix).smul_left _).smul_right _)

/-- Power law for repeated sampling: `W_{n Δt} = (W_{Δt})^n`. -/
theorem rcSampledOp_nat_mul (N : ResistorNetwork V) (C Δt : ℝ) (n : ℕ) :
    rcSampledOp N C ((n : ℝ) * Δt) = rcSampledOp N C Δt ^ n := by
  simp only [rcSampledOp_def]
  have hmul : -((n : ℝ) * Δt / C) • N.laplacianMatrix = n • (-(Δt / C) • N.laplacianMatrix) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; ring
  rw [hmul, Matrix.exp_nsmul]

/-- The continuous-time node voltage vector `V(t) = exp(-(t / C) L) V₀`. -/
noncomputable def rcVoltage (N : ResistorNetwork V) (C : ℝ) (V₀ : V → ℝ) (t : ℝ) : V → ℝ :=
  rcSampledOp N C t *ᵥ V₀

/-- Unfolding lemma for `rcVoltage`. -/
lemma rcVoltage_def (N : ResistorNetwork V) (C : ℝ) (V₀ : V → ℝ) (t : ℝ) :
    rcVoltage N C V₀ t = rcSampledOp N C t *ᵥ V₀ := by
  unfold rcVoltage; rfl

/-- Initial condition `V(0) = V₀`. -/
@[simp]
lemma rcVoltage_zero (N : ResistorNetwork V) (C : ℝ) (V₀ : V → ℝ) :
    rcVoltage N C V₀ 0 = V₀ := by
  simp [rcVoltage_def]

/-- Continuous-time RC diffusion ODE: `d/dt V(t) = -(1 / C) L V(t)`. -/
theorem hasDerivAt_rcVoltage (N : ResistorNetwork V) (C : ℝ) (V₀ : V → ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ rcVoltage N C V₀ s)
      (-(1 / C) • (N.laplacianMatrix *ᵥ rcVoltage N C V₀ t)) t := by
  open scoped Matrix.Norms.Operator in
  have hlin : HasDerivAt (fun s : ℝ ↦ -(s / C)) (-(1 / C)) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / C) (1 / C) t := (hasDerivAt_id t).div_const C
    exact h1.neg
  have hexp :
      HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((-(s / C)) • N.laplacianMatrix))
        ((-(1 / C)) • (N.laplacianMatrix * NormedSpace.exp ((-(t / C)) • N.laplacianMatrix)))
        t := by
    have h1 := hasDerivAt_exp_smul_const' N.laplacianMatrix (-(t / C))
    exact h1.scomp t hlin
  let evalV₀ : Matrix V V ℝ →L[ℝ] (V → ℝ) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun A ↦ A *ᵥ V₀
        map_add' := fun A B ↦ Matrix.add_mulVec A B V₀
        map_smul' := fun r A ↦ by simp [Matrix.smul_mulVec] }
  have hcomp := evalV₀.hasFDerivAt.comp_hasDerivAt t hexp
  change HasDerivAt (fun s ↦ rcVoltage N C V₀ s) _ t at hcomp
  convert hcomp using 1
  change -(1 / C) •
      (N.laplacianMatrix *ᵥ (NormedSpace.exp (-(t / C) • N.laplacianMatrix) *ᵥ V₀)) =
    (-(1 / C) • (N.laplacianMatrix * NormedSpace.exp (-(t / C) • N.laplacianMatrix))) *ᵥ V₀
  rw [Matrix.smul_mulVec, Matrix.mulVec_mulVec]

/-- Capacitor-current form of the continuous-time RC diffusion ODE:
`C · d/dt V(t) = -L V(t)` for `C ≠ 0`. -/
theorem rcVoltage_deriv_eq (N : ResistorNetwork V) {C : ℝ} (hC : C ≠ 0) (V₀ : V → ℝ) (t : ℝ) :
    C • deriv (rcVoltage N C V₀) t = -(N.laplacianMatrix *ᵥ rcVoltage N C V₀ t) := by
  rw [(hasDerivAt_rcVoltage N C V₀ t).deriv, smul_smul]
  have hmul : C * -(1 / C) = -1 := by field_simp [hC]
  rw [hmul, neg_one_smul]

/-- Exact discrete sampling recursion: `V((n + 1) Δt) = W_{Δt} V(n Δt)`. -/
theorem rcVoltage_succ_mul (N : ResistorNetwork V) (C Δt : ℝ) (V₀ : V → ℝ) (n : ℕ) :
    rcVoltage N C V₀ (((n + 1 : ℕ) : ℝ) * Δt) =
      rcSampledOp N C Δt *ᵥ rcVoltage N C V₀ ((n : ℝ) * Δt) := by
  have htime : (((n + 1 : ℕ) : ℝ) * Δt) = Δt + (n : ℝ) * Δt := by push_cast; ring
  calc
    rcVoltage N C V₀ (((n + 1 : ℕ) : ℝ) * Δt)
      = rcSampledOp N C (Δt + (n : ℝ) * Δt) *ᵥ V₀ := by rw [rcVoltage_def, htime]
    _ = (rcSampledOp N C Δt * rcSampledOp N C ((n : ℝ) * Δt)) *ᵥ V₀ := by rw [rcSampledOp_add]
    _ = rcSampledOp N C Δt *ᵥ (rcSampledOp N C ((n : ℝ) * Δt) *ᵥ V₀) :=
        (Matrix.mulVec_mulVec _ _ _).symm
    _ = rcSampledOp N C Δt *ᵥ rcVoltage N C V₀ ((n : ℝ) * Δt) :=
        congrArg (rcSampledOp N C Δt *ᵥ ·) (rcVoltage_def N C V₀ ((n : ℝ) * Δt)).symm

/-- Iterated sampling identity: `V(n Δt) = (W_{Δt})^n V₀`. -/
theorem rcVoltage_nat_mul (N : ResistorNetwork V) (C Δt : ℝ) (V₀ : V → ℝ) (n : ℕ) :
    rcVoltage N C V₀ ((n : ℝ) * Δt) = (rcSampledOp N C Δt ^ n) *ᵥ V₀ := by
  rw [rcVoltage_def, rcSampledOp_nat_mul]

private lemma norm_exp_sub_one_sub_le {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸]
    [CompleteSpace 𝔸] (x : 𝔸) (hx : ‖x‖ ≤ 1) :
    ‖NormedSpace.exp x - (1 + x)‖ ≤ ‖x‖ ^ 2 * Real.exp 1 := by
  have hsumm : Summable fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹) • x ^ n := by
    have h := NormedSpace.expSeries_summable' (𝕂 := ℝ) x
    simpa [NormedSpace.expSeries_apply_eq] using h
  have hexp : NormedSpace.exp x = ∑' n : ℕ, ((Nat.factorial n : ℝ)⁻¹) • x ^ n := by
    rw [NormedSpace.exp_eq_tsum ℝ]
  have hsplit := (hsumm.sum_add_tsum_nat_add 2).symm
  have h01 : (∑ n ∈ Finset.range 2, ((Nat.factorial n : ℝ)⁻¹) • x ^ n) = 1 + x := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [hexp, hsplit, h01, add_sub_cancel_left]
  have hdom_summ : Summable fun k : ℕ ↦ ‖x‖ ^ 2 * ((Nat.factorial k : ℝ)⁻¹ * (1 : ℝ) ^ k) := by
    refine Summable.mul_left _ ?_
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial (1 : ℝ)
  have hterm_le : ∀ k : ℕ,
      ‖((Nat.factorial (k + 2) : ℝ)⁻¹) • x ^ (k + 2)‖ ≤
        ‖x‖ ^ 2 * ((Nat.factorial k : ℝ)⁻¹ * (1 : ℝ) ^ k) := by
    intro k
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    have hpow : ‖x ^ (k + 2)‖ ≤ ‖x‖ ^ (k + 2) := norm_pow_le' x (by omega)
    have hpow2 : ‖x‖ ^ (k + 2) ≤ ‖x‖ ^ 2 := by
      rw [pow_add, mul_comm]
      have hk : ‖x‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg x) hx
      simpa using mul_le_mul_of_nonneg_left hk (sq_nonneg ‖x‖)
    have hfac : (Nat.factorial k : ℝ) ≤ (Nat.factorial (k + 2) : ℝ) := by
      exact_mod_cast Nat.factorial_le (Nat.le_add_right k 2)
    have hinv : (Nat.factorial (k + 2) : ℝ)⁻¹ ≤ (Nat.factorial k : ℝ)⁻¹ :=
      inv_anti₀ (by positivity) hfac
    calc
      (Nat.factorial (k + 2) : ℝ)⁻¹ * ‖x ^ (k + 2)‖
        ≤ (Nat.factorial (k + 2) : ℝ)⁻¹ * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hpow.trans hpow2) (by positivity)
      _ ≤ (Nat.factorial k : ℝ)⁻¹ * ‖x‖ ^ 2 :=
          mul_le_mul_of_nonneg_right hinv (sq_nonneg ‖x‖)
      _ = ‖x‖ ^ 2 * ((Nat.factorial k : ℝ)⁻¹ * (1 : ℝ) ^ k) := by ring
  have htail_norm : Summable fun k : ℕ ↦ ‖((Nat.factorial (k + 2) : ℝ)⁻¹) • x ^ (k + 2)‖ :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm_le hdom_summ
  refine (norm_tsum_le_tsum_norm htail_norm).trans ?_
  refine (Summable.tsum_le_tsum hterm_le htail_norm hdom_summ).trans ?_
  rw [tsum_mul_left]
  have hexp1 : (∑' k : ℕ, (Nat.factorial k : ℝ)⁻¹ * (1 : ℝ) ^ k) = Real.exp 1 := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum ℝ]
    refine tsum_congr fun k ↦ ?_
    simp [smul_eq_mul]
  rw [hexp1]

/-- First-order expansion of the sampled RC operator in operator norm:
`W_{Δt} - (I - (Δt / C) L) = O(Δt^2)` as `Δt → 0`. -/
theorem rcSampledOp_sub_firstOrder_isBigO (N : ResistorNetwork V) (C : ℝ) :
    let := Matrix.linftyOpNormedAddCommGroup (m := V) (n := V) (α := ℝ)
    (fun Δt : ℝ ↦ rcSampledOp N C Δt - (1 - (Δt / C) • N.laplacianMatrix)) =O[𝓝 0]
      fun Δt : ℝ ↦ Δt ^ 2 := by
  open scoped Matrix.Norms.Operator in
  set L := N.laplacianMatrix
  set M := ‖L‖ / |C|
  refine Asymptotics.IsBigO.of_bound (M ^ 2 * Real.exp 1) ?_
  have hnhds : ∀ᶠ Δt : ℝ in 𝓝 0, ‖-(Δt / C) • L‖ ≤ 1 := by
    have hcont : Continuous fun Δt : ℝ ↦ ‖-(Δt / C) • L‖ := by
      fun_prop
    have h0 : ‖-((0 : ℝ) / C) • L‖ < 1 := by simp
    exact (hcont.tendsto 0).eventually (gt_mem_nhds h0) |>.mono fun _ h ↦ h.le
  filter_upwards [hnhds] with Δt hΔt
  have hrew : rcSampledOp N C Δt - (1 - (Δt / C) • L) =
      NormedSpace.exp (-(Δt / C) • L) - (1 + (-(Δt / C) • L)) := by
    simp [rcSampledOp_def, L, sub_eq_add_neg, neg_smul]
  rw [hrew]
  have hnorm_smul : ‖-(Δt / C) • L‖ = |Δt| * M := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_div]
    simp only [M]
    ring
  calc
    ‖NormedSpace.exp (-(Δt / C) • L) - (1 + -(Δt / C) • L)‖
      ≤ ‖-(Δt / C) • L‖ ^ 2 * Real.exp 1 := norm_exp_sub_one_sub_le _ hΔt
    _ = M ^ 2 * Real.exp 1 * ‖Δt ^ 2‖ := by
        rw [hnorm_smul, Real.norm_eq_abs, abs_pow, mul_pow]
        ring

/-- Entrywise first-order expansion of the sampled RC operator: for every pair of nodes `(i, j)`,
`(W_{Δt} - (I - (Δt / C) L))_{ij} = O(Δt^2)` as `Δt → 0`. -/
theorem rcSampledOp_sub_firstOrder_entry_isBigO (N : ResistorNetwork V) (C : ℝ) (i j : V) :
    (fun Δt : ℝ ↦ (rcSampledOp N C Δt - (1 - (Δt / C) • N.laplacianMatrix)) i j) =O[𝓝 0]
      fun Δt : ℝ ↦ Δt ^ 2 := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨K, hK⟩ := (rcSampledOp_sub_firstOrder_isBigO N C).bound
  refine Asymptotics.IsBigO.of_bound K ?_
  filter_upwards [hK] with Δt hΔt
  exact (Matrix.norm_apply_le_linfty_opNorm _ i j).trans hΔt

/-- First-order expansion of one sampled RC diffusion step applied to a voltage vector `v`:
`W_{Δt} v - (v - (Δt / C) L v) = O(Δt^2)` as `Δt → 0`. -/
theorem rcSampledOp_mulVec_sub_firstOrder_isBigO (N : ResistorNetwork V) (C : ℝ) (v : V → ℝ) :
    (fun Δt : ℝ ↦ rcSampledOp N C Δt *ᵥ v - (v - (Δt / C) • (N.laplacianMatrix *ᵥ v))) =O[𝓝 0]
      fun Δt : ℝ ↦ Δt ^ 2 := by
  open scoped Matrix.Norms.Operator in
  obtain ⟨K, hK⟩ := (rcSampledOp_sub_firstOrder_isBigO N C).bound
  refine Asymptotics.IsBigO.of_bound (K * ‖v‖) ?_
  filter_upwards [hK] with Δt hΔt
  have hvec :
      rcSampledOp N C Δt *ᵥ v - (v - (Δt / C) • (N.laplacianMatrix *ᵥ v)) =
        (rcSampledOp N C Δt - (1 - (Δt / C) • N.laplacianMatrix)) *ᵥ v := by
    simp [Matrix.sub_mulVec, Matrix.smul_mulVec]
  rw [hvec]
  calc
    ‖(rcSampledOp N C Δt - (1 - (Δt / C) • N.laplacianMatrix)) *ᵥ v‖
      ≤ ‖rcSampledOp N C Δt - (1 - (Δt / C) • N.laplacianMatrix)‖ * ‖v‖ :=
        Matrix.linfty_opNorm_mulVec _ v
    _ ≤ (K * ‖Δt ^ 2‖) * ‖v‖ := mul_le_mul_of_nonneg_right hΔt (norm_nonneg v)
    _ = K * ‖v‖ * ‖Δt ^ 2‖ := by ring

end Papers.arxiv_2601_02518
