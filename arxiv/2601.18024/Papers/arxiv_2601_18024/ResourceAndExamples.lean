module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Brearley, Thomas L. Howarth, Ben
   Adcock, "Fourier extensions for matrix-function block encodings with error-independent
   subnormalization bounds", arXiv:2601.18024, https://arxiv.org/abs/2601.18024. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Pauli
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Papers.arxiv_2601_18024.CoefficientSelection

import Mathlib.Analysis.Asymptotics.Arith
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Asymptotics.Ring
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Resource Scaling, Open-System Dynamics Example, and Non-Degenerate Witnesses

This module formalizes Sections 5 and 6 of `arXiv:2601.18024` (staged `main.tex`, titled
*Linear combination of unitaries with exponential convergence*), together with concrete
non-degenerate joint-hypothesis witnesses for all main definitions and theorems:

- Section 5 (`sec:resource_requirements`, `main.tex:267-279`):
  - Exact ancilla count `n_a = ⌈log₂(4m)⌉` (`ancillaCount`), power-of-two exactness
    `ancillaCount (2^r) = r + 2` (`main.tex:131`), and `4m ≤ 2^{n_a} < 8m`.
  - Asymptotic `IsBigO` scaling along `ε → 0⁺`: `α = O(‖A‖₂ log log (1/ε))`, single
    block-encoding gate cost `O((s + 1) log²(1/ε) log log(1/ε))`, and amplitude-amplified total
    gate cost `O(Q (s + 1) ‖A‖₂ log²(1/ε) log² log(1/ε))` (`main.tex:270,276`).
- Section 6 (`sec:numerical_examples`, `main.tex:280-310`, Eqs. (22)–(24) `eq:lindblad`):
  - Lindblad master-equation generator `ℒ(ρ) = -i[H, ρ] + ∑_k (L_k ρ L_kᴴ - ½ {L_kᴴ L_k, ρ})`,
    proved trace-preserving (`trace (ℒ(ρ)) = 0`) and Hermiticity-preserving.
  - Single driven qubit Hamiltonian `H = (ω/2)(σ_x sin φ + σ_y cos φ)` (built on
    `Cslib.Quantum.pauliX`) and pure dephasing operator `L_φ = √(1 / (2 T_φ)) σ_z` (built on
    `Cslib.Quantum.pauliZ`), proved Hermitian.
- Concrete non-degenerate witnesses on a non-Hermitian, non-unitary `1`-qubit operator jointly
  inhabiting `IsBlockEncoding`, `exists_fourierLCU_blockEncoding_of_pos`, Lemma 1, Corollary 1,
  Corollary 2, and continuous least-squares optimality.
-/

public section

namespace Papers.arxiv_2601_18024

open Asymptotics Filter
open scoped Topology Matrix Matrix.Norms.L2Operator

section ResourceRequirements

/-- Ancilla qubit count `n_a = ⌈log₂(4m)⌉` required to index the `4m` unitaries of the
Fourier-LCU decomposition (Sections 3 and 5, `main.tex:131,270`). -/
def ancillaCount (m : ℕ) : ℕ :=
  Nat.clog 2 (4 * m)

/-- `4m ≤ 2^{n_a}` holds for `n_a = ⌈log₂(4m)⌉`. -/
theorem four_mul_le_two_pow_ancillaCount (m : ℕ) :
    4 * m ≤ 2 ^ ancillaCount m :=
  Nat.le_pow_clog (by norm_num : 1 < 2) (4 * m)

/-- Tight upper bound `2^{n_a} < 8m` for `m ≥ 1`. -/
theorem two_pow_ancillaCount_lt {m : ℕ} (hm : 1 ≤ m) :
    2 ^ ancillaCount m < 8 * m := by
  unfold ancillaCount
  have h1 : 1 < 4 * m := by omega
  have hpos : 0 < Nat.clog 2 (4 * m) := Nat.clog_pos (by norm_num : 1 < 2) h1
  have hlt : 2 ^ (Nat.clog 2 (4 * m) - 1) < 4 * m := by
    by_contra hge
    push Not at hge
    have hle : Nat.clog 2 (4 * m) ≤ Nat.clog 2 (4 * m) - 1 :=
      (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hge
    omega
  have hpow : 2 ^ Nat.clog 2 (4 * m) = 2 * 2 ^ (Nat.clog 2 (4 * m) - 1) := by
    conv_lhs => rw [show Nat.clog 2 (4 * m) = (Nat.clog 2 (4 * m) - 1) + 1 by omega, pow_succ']
  omega

/-- Power-of-two exactness (`main.tex:131`): when `m = 2^r`, the `4m = 2^{r+2}` coefficients
occupy the entire first column of an `(r + 2)`-qubit ancilla register. -/
theorem ancillaCount_two_pow (r : ℕ) :
    ancillaCount (2 ^ r) = r + 2 := by
  unfold ancillaCount
  have h : 4 * 2 ^ r = 2 ^ (r + 2) := by
    rw [pow_add]
    ring
  rw [h, Nat.clog_pow 2 (r + 2) (by norm_num : 1 < 2)]

private theorem tendsto_one_div_atTop_nhdsGT_zero :
    Tendsto (fun ε : ℝ ↦ 1 / ε) (𝓝[>] (0 : ℝ)) atTop := by
  simpa only [one_div] using tendsto_inv_nhdsGT_zero

private theorem eventually_log_inv_gt_exp_one :
    ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), Real.exp 1 < Real.log (1 / ε) := by
  have h := (Real.tendsto_log_atTop.comp tendsto_one_div_atTop_nhdsGT_zero).eventually
    (eventually_gt_atTop (Real.exp 1))
  exact h

/-- Doubly logarithmic composition bound: if `m(ε) = O(log(1/ε))` with `m(ε) ≥ 1` near `0⁺`,
then `log(m(ε)) = O(log(log(1/ε)))` as `ε → 0⁺` (`main.tex:276`). -/
theorem isBigO_log_of_isBigO_log_inv {m : ℝ → ℝ}
    (hm : m =O[𝓝[>] (0 : ℝ)] fun ε ↦ Real.log (1 / ε))
    (hm_ge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ m ε) :
    (fun ε ↦ Real.log (m ε)) =O[𝓝[>] (0 : ℝ)] fun ε ↦ Real.log (Real.log (1 / ε)) := by
  obtain ⟨C, hC⟩ := hm.bound
  set C₁ : ℝ := max C 1
  have hC₁_pos : 0 < C₁ := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  have hC_le : C ≤ C₁ := le_max_left C 1
  refine IsBigO.of_bound (|Real.log C₁| + 1) ?_
  filter_upwards [hC, hm_ge, eventually_log_inv_gt_exp_one] with ε hbound hm1 hlog_gt
  have hlog_pos : 0 < Real.log (1 / ε) := lt_trans (Real.exp_pos 1) hlog_gt
  have hloglog_gt1 : 1 < Real.log (Real.log (1 / ε)) := by
    have h1 := Real.log_lt_log (Real.exp_pos 1) hlog_gt
    rwa [Real.log_exp] at h1
  have hloglog_pos : 0 < Real.log (Real.log (1 / ε)) := lt_trans zero_lt_one hloglog_gt1
  have hm_pos : 0 < m ε := lt_of_lt_of_le zero_lt_one hm1
  have hm_le : m ε ≤ C₁ * Real.log (1 / ε) := by
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hm_pos, abs_of_pos hlog_pos] at hbound
    exact hbound.trans (mul_le_mul_of_nonneg_right hC_le hlog_pos.le)
  have hlogm_nonneg : 0 ≤ Real.log (m ε) := Real.log_nonneg hm1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlogm_nonneg, abs_of_pos hloglog_pos]
  calc Real.log (m ε)
      ≤ Real.log (C₁ * Real.log (1 / ε)) := Real.log_le_log hm_pos hm_le
    _ = Real.log C₁ + Real.log (Real.log (1 / ε)) := Real.log_mul hC₁_pos.ne' hlog_pos.ne'
    _ ≤ |Real.log C₁| * Real.log (Real.log (1 / ε)) + 1 * Real.log (Real.log (1 / ε)) := by
          have h1 : Real.log C₁ ≤ |Real.log C₁| := le_abs_self _
          have h2 : |Real.log C₁| ≤ |Real.log C₁| * Real.log (Real.log (1 / ε)) :=
            le_mul_of_one_le_right (abs_nonneg _) hloglog_gt1.le
          linarith
    _ = (|Real.log C₁| + 1) * Real.log (Real.log (1 / ε)) := by ring

/-- Subnormalization asymptotic scaling (`main.tex:276`): if `η(ε) = O(1)`,
`m(ε) = O(log(1/ε))` with `m(ε) ≥ 1`, and `S(ε) = O(log(m(ε)))`, then
`α(ε) = (2 η(ε) / π) * scale * S(ε) = O(scale * log(log(1/ε)))` as `ε → 0⁺`. -/
theorem subnorm_isBigO_log_log {m S η : ℝ → ℝ} (scale : ℝ)
    (hm : m =O[𝓝[>] (0 : ℝ)] fun ε ↦ Real.log (1 / ε))
    (hm_ge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ m ε)
    (hS : S =O[𝓝[>] (0 : ℝ)] fun ε ↦ Real.log (m ε))
    (hη : η =O[𝓝[>] (0 : ℝ)] fun _ ↦ (1 : ℝ)) :
    (fun ε ↦ (2 * η ε / Real.pi) * scale * S ε) =O[𝓝[>] (0 : ℝ)]
      fun ε ↦ scale * Real.log (Real.log (1 / ε)) := by
  have hS_ll : S =O[𝓝[>] (0 : ℝ)] fun ε ↦ Real.log (Real.log (1 / ε)) :=
    hS.trans (isBigO_log_of_isBigO_log_inv hm hm_ge)
  have hη_scale : (fun ε ↦ (2 * η ε / Real.pi) * scale) =O[𝓝[>] (0 : ℝ)]
      fun _ ↦ scale := by
    have h1 : (fun ε ↦ (2 / Real.pi) * (scale * η ε)) =O[𝓝[>] (0 : ℝ)]
        fun _ ↦ scale * (1 : ℝ) := by
      have h2 := hη.const_mul_left scale
      have h3 := (isBigO_refl (fun _ : ℝ ↦ scale) (𝓝[>] (0 : ℝ))).mul hη
      exact h3.const_mul_left (2 / Real.pi)
    refine (isBigO_congr ?_ (Eventually.of_forall fun _ ↦ by ring)).mp h1
    exact Eventually.of_forall fun ε ↦ by ring
  exact hη_scale.mul hS_ll

/-- Single block-encoding gate complexity (`main.tex:270`): if `m(ε) = O(log(1/ε))` with
`m(ε) ≥ 1` and `s ≥ 0`, then
`([s m(ε) + log(1/ε)] m(ε) log(m(ε))) = O((s + 1) (log(1/ε))² log(log(1/ε)))` as `ε → 0⁺`. -/
theorem blockEncoding_gateCost_isBigO {m : ℝ → ℝ} {s : ℝ} (hs : 0 ≤ s)
    (hm : m =O[𝓝[>] (0 : ℝ)] fun ε ↦ Real.log (1 / ε))
    (hm_ge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ m ε) :
    (fun ε ↦ (s * m ε + Real.log (1 / ε)) * m ε * Real.log (m ε)) =O[𝓝[>] (0 : ℝ)]
      fun ε ↦ (s + 1) * (Real.log (1 / ε)) ^ 2 * Real.log (Real.log (1 / ε)) := by
  have hlogm := isBigO_log_of_isBigO_log_inv hm hm_ge
  have hlin : (fun ε ↦ s * m ε + Real.log (1 / ε)) =O[𝓝[>] (0 : ℝ)]
      fun ε ↦ (s + 1) * Real.log (1 / ε) := by
    have h1 : (fun ε ↦ s * m ε) =O[𝓝[>] (0 : ℝ)] fun ε ↦ (s + 1) * Real.log (1 / ε) := by
      obtain ⟨C, hC⟩ := hm.bound
      refine IsBigO.of_bound (max C 0) ?_
      filter_upwards [hC] with ε hbound
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hs,
        abs_of_nonneg (by linarith : 0 ≤ s + 1)]
      rw [Real.norm_eq_abs, Real.norm_eq_abs] at hbound
      have hC' : |m ε| ≤ max C 0 * |Real.log (1 / ε)| :=
        hbound.trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (abs_nonneg _))
      have hsle : s ≤ s + 1 := by linarith
      nlinarith [abs_nonneg (Real.log (1 / ε)), le_max_right C 0]
    have h2 : (fun ε ↦ Real.log (1 / ε)) =O[𝓝[>] (0 : ℝ)] fun ε ↦ (s + 1) * Real.log (1 / ε) := by
      refine IsBigO.of_bound 1 ?_
      filter_upwards with ε
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ s + 1)]
      nlinarith [abs_nonneg (Real.log (1 / ε))]
    exact h1.add h2
  have hprod := (hlin.mul hm).mul hlogm
  refine (isBigO_congr EventuallyEq.rfl ?_).mp hprod
  exact Eventually.of_forall fun ε ↦ by ring

/-- Overall amplitude-amplified Fourier-LCU gate complexity (`main.tex:276`):
multiplying `Q * α(ε)` (with `α = O(scale * log log(1/ε))`) by the single block-encoding cost
gives `O(Q (s + 1) scale (log(1/ε))² (log log(1/ε))²)` as `ε → 0⁺`. -/
theorem total_gateCost_isBigO {m α : ℝ → ℝ} {Q s scale : ℝ} (hs : 0 ≤ s)
    (hm : m =O[𝓝[>] (0 : ℝ)] fun ε ↦ Real.log (1 / ε))
    (hm_ge : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 1 ≤ m ε)
    (hα : α =O[𝓝[>] (0 : ℝ)] fun ε ↦ scale * Real.log (Real.log (1 / ε))) :
    (fun ε ↦ Q * α ε * ((s * m ε + Real.log (1 / ε)) * m ε * Real.log (m ε))) =O[𝓝[>] (0 : ℝ)]
      fun ε ↦ Q * (s + 1) * scale * (Real.log (1 / ε)) ^ 2 *
        (Real.log (Real.log (1 / ε))) ^ 2 := by
  have hQα : (fun ε ↦ Q * α ε) =O[𝓝[>] (0 : ℝ)]
      fun ε ↦ Q * (scale * Real.log (Real.log (1 / ε))) :=
    (isBigO_refl (fun _ : ℝ ↦ Q) (𝓝[>] (0 : ℝ))).mul hα
  have hprod := hQα.mul (blockEncoding_gateCost_isBigO hs hm hm_ge)
  refine (isBigO_congr EventuallyEq.rfl ?_).mp hprod
  exact Eventually.of_forall fun ε ↦ by ring

end ResourceRequirements

section LindbladAndDrivenQubit

variable {ι : Type*} [Fintype ι]

/-- The Markovian Lindblad master-equation generator (Eq. (22), `eq:lindblad`, `main.tex:285`):
`ℒ(ρ) = -i [H, ρ] + ∑_k (L_k ρ L_kᴴ - (1/2) {L_kᴴ L_k, ρ})`. -/
noncomputable def lindbladGenerator {r : ℕ} (H : Matrix ι ι ℂ) (L : Fin r → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (-Complex.I) • (H * ρ - ρ * H) +
    ∑ k : Fin r, (L k * ρ * (L k)ᴴ - (2 : ℂ)⁻¹ • ((L k)ᴴ * L k * ρ + ρ * ((L k)ᴴ * L k)))

/-- The Lindblad generator is trace-preserving: `Tr(ℒ(ρ)) = 0` for all `H, L, ρ`. -/
theorem trace_lindbladGenerator {r : ℕ} (H : Matrix ι ι ℂ) (L : Fin r → Matrix ι ι ℂ)
    (ρ : Matrix ι ι ℂ) :
    (lindbladGenerator H L ρ).trace = 0 := by
  unfold lindbladGenerator
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_mul_comm H ρ, sub_self,
    smul_zero, zero_add, Matrix.trace_sum]
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add,
    Matrix.trace_mul_comm (L k * ρ) (L k)ᴴ, ← Matrix.mul_assoc,
    Matrix.trace_mul_comm ρ ((L k)ᴴ * L k)]
  simp only [smul_eq_mul]
  ring

/-- The Lindblad generator preserves Hermiticity: if `H` and `ρ` are Hermitian, then
`ℒ(ρ)` is Hermitian. -/
theorem isHermitian_lindbladGenerator {r : ℕ} {H : Matrix ι ι ℂ} (hH : H.IsHermitian)
    (L : Fin r → Matrix ι ι ℂ) {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    (lindbladGenerator H L ρ).IsHermitian := by
  unfold lindbladGenerator
  change ((-Complex.I) • (H * ρ - ρ * H) +
    ∑ k : Fin r, (L k * ρ * (L k)ᴴ - (2 : ℂ)⁻¹ • ((L k)ᴴ * L k * ρ + ρ * ((L k)ᴴ * L k))))ᴴ = _
  rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hH.eq, hρ.eq, Matrix.conjTranspose_sum]
  congr 1
  · ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, Complex.star_def,
      Complex.conj_I]
    ring
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hρ.eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hρ.eq, Matrix.mul_assoc, Matrix.mul_assoc, add_comm]
    have hstar2 : star ((2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by simp
    rw [hstar2]

/-- The Pauli `σ_y = -i |0⟩⟨1| + i |1⟩⟨0|` matrix on `Bool` (`main.tex:301`, pairing with
`Cslib.Quantum.pauliX` and `Cslib.Quantum.pauliZ`). -/
def pauliY : Matrix Bool Bool ℂ :=
  Matrix.of fun b c ↦ if b = !c then (if b then Complex.I else -Complex.I) else 0

/-- `σ_y` is Hermitian. -/
theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext b c
  cases b <;> cases c <;> simp [pauliY]

/-- `σ_y² = I`. -/
theorem pauliY_mul_self : pauliY * pauliY = 1 := by
  ext b c
  cases b <;> cases c <;> simp [pauliY, Matrix.mul_apply]

/-- `σ_y` is unitary. -/
theorem pauliY_mem_unitaryGroup : pauliY ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, pauliY_isHermitian.eq,
    pauliY_mul_self]

/-- Single driven qubit Hamiltonian `H = (ω / 2)(σ_x sin φ + σ_y cos φ)` (Eq. (23),
`main.tex:299`, built on `Cslib.Quantum.pauliX`). -/
noncomputable def drivenQubitHamiltonian (ω φ : ℝ) : Matrix Bool Bool ℂ :=
  ((ω / 2 : ℝ) : ℂ) • ((Real.sin φ : ℂ) • Cslib.Quantum.pauliX + (Real.cos φ : ℂ) • pauliY)

/-- The driven qubit Hamiltonian `H` of Eq. (23) is Hermitian for all `ω, φ ∈ ℝ`. -/
theorem drivenQubitHamiltonian_isHermitian (ω φ : ℝ) :
    (drivenQubitHamiltonian ω φ).IsHermitian := by
  unfold drivenQubitHamiltonian
  change (((ω / 2 : ℝ) : ℂ) •
    ((Real.sin φ : ℂ) • Cslib.Quantum.pauliX + (Real.cos φ : ℂ) • pauliY))ᴴ = _
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_smul, Cslib.Quantum.pauliX_isHermitian.eq, pauliY_isHermitian.eq]
  simp only [Complex.star_def, Complex.conj_ofReal]

/-- Pure dephasing Lindblad operator `L_φ = √(1 / (2 T_φ)) σ_z` (Eq. (24), `main.tex:303`,
built on `Cslib.Quantum.pauliZ`). -/
noncomputable def dephasingOp (T_φ : ℝ) : Matrix Bool Bool ℂ :=
  (Real.sqrt (1 / (2 * T_φ)) : ℂ) • Cslib.Quantum.pauliZ

/-- The pure dephasing operator `L_φ` of Eq. (24) is Hermitian. -/
theorem dephasingOp_isHermitian (T_φ : ℝ) :
    (dephasingOp T_φ).IsHermitian := by
  unfold dephasingOp
  change ((Real.sqrt (1 / (2 * T_φ)) : ℂ) • Cslib.Quantum.pauliZ)ᴴ = _
  rw [Matrix.conjTranspose_smul, Cslib.Quantum.pauliZ_isHermitian.eq]
  simp only [Complex.star_def, Complex.conj_ofReal]

end LindbladAndDrivenQubit

section NonDegenerateWitnesses

/-- A concrete non-Hermitian, non-unitary `1`-qubit operator `[[1, i], [0, 1]]` serving as a
non-degenerate intended-domain witness for all main Fourier-LCU definitions and theorems. -/
def sampleNonUnitaryOp : Matrix (Fin 1 → Bool) (Fin 1 → Bool) ℂ :=
  Matrix.of fun x y ↦
    if x 0 = y 0 then 1
    else if x 0 = false ∧ y 0 = true then Complex.I
    else 0

/-- `sampleNonUnitaryOp` is nonzero, non-Hermitian, non-unitary, has both nonzero Hermitian and
anti-Hermitian parts, and is `2`-sparse. -/
theorem sampleNonUnitaryOp_properties :
    sampleNonUnitaryOp ≠ 0 ∧
    ¬ sampleNonUnitaryOp.IsHermitian ∧
    sampleNonUnitaryOp ∉ Matrix.unitaryGroup (Fin 1 → Bool) ℂ ∧
    hermitianPart sampleNonUnitaryOp ≠ 0 ∧
    antiHermitianPart sampleNonUnitaryOp ≠ 0 ∧
    IsMatrixSparse 2 sampleNonUnitaryOp := by
  let b0 : Fin 1 → Bool := fun _ ↦ false
  let b1 : Fin 1 → Bool := fun _ ↦ true
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    have h00 := congrFun (congrFun h b0) b0
    simp [sampleNonUnitaryOp, b0] at h00
  · intro h
    have h01 := congrFun (congrFun h.eq b0) b1
    simp only [Matrix.conjTranspose_apply, sampleNonUnitaryOp, Matrix.of_apply, b0, b1,
      Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte, and_self, star_zero] at h01
    exact Complex.I_ne_zero h01.symm
  · intro h
    rw [Matrix.mem_unitaryGroup_iff'] at h
    have h11 := congrFun (congrFun h b1) b1
    have huniv : (Finset.univ : Finset (Fin 1 → Bool)) = {b0, b1} := by
      ext f
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      cases hf : f 0
      · left; funext i; fin_cases i; exact hf
      · right; funext i; fin_cases i; exact hf
    have hne : b0 ≠ b1 := fun heq ↦ by simpa [b0, b1] using congrFun heq 0
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply_eq, huniv, Finset.sum_pair hne, sampleNonUnitaryOp, Matrix.of_apply,
      b0, b1, ↓reduceIte, Bool.false_eq_true, and_self, Complex.star_def, Complex.conj_I,
      map_one, mul_one] at h11
    have h2 : (-Complex.I) * Complex.I + 1 = (2 : ℂ) := by
      have : (-Complex.I) * Complex.I = 1 := by simp
      rw [this]; norm_num
    rw [h2] at h11
    norm_num at h11
  · intro h
    have h00 := congrFun (congrFun h b0) b0
    rw [hermitianPart_apply] at h00
    simp [sampleNonUnitaryOp, b0] at h00
  · intro h
    have h01 := congrFun (congrFun h b0) b1
    rw [antiHermitianPart_apply] at h01
    simp [sampleNonUnitaryOp, b0, b1] at h01
  · exact isMatrixSparse_of_bounds
      (fun _ ↦ (Finset.card_le_univ _).trans (by simp))
      (fun _ ↦ (Finset.card_le_univ _).trans (by simp))

/-- Unconditional joint-hypothesis non-vacuity witness for Definition 1 (`IsBlockEncoding`),
the Fourier-LCU decomposition, and `exists_fourierLCU_blockEncoding_of_pos` on the non-Hermitian,
non-unitary `1`-qubit operator `sampleNonUnitaryOp` at `ε = 1/10`, `η = 2`. -/
theorem witness_fourierLCU_blockEncoding_nonDegenerate :
    ∃ (m : ℕ) (a : Fin m → ℝ) (n_a : ℕ) (α : ℝ)
      (U : Matrix.unitaryGroup (Fin (n_a + 1) → Bool) ℂ),
      1 ≤ m ∧ 4 * m ≤ 2 ^ n_a ∧ 0 < α ∧ 0 < coeffL1Norm a ∧
      IsBlockEncoding sampleNonUnitaryOp α n_a (1 / 10) U := by
  obtain ⟨m, a, n_a, α, U, hm1, hanc, hαeq, hBE⟩ :=
    exists_fourierLCU_blockEncoding_of_pos sampleNonUnitaryOp_properties.1
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 : ℝ) < 2)
  have hL1_pos : 0 < coeffL1Norm a := by
    have hα_pos : 0 < α := hBE.pos_alpha
    have hscale_nonneg : 0 ≤ max ‖hermitianPart sampleNonUnitaryOp‖
        ‖antiHermitianPart sampleNonUnitaryOp‖ := le_max_of_le_left (norm_nonneg _)
    by_contra hle
    push Not at hle
    have h0 : coeffL1Norm a = 0 := le_antisymm hle (coeffL1Norm_nonneg a)
    rw [h0, mul_zero] at hαeq
    linarith
  exact ⟨m, a, n_a, α, U, hm1, hanc, hBE.pos_alpha, hL1_pos, hBE⟩

/-- Unconditional joint-hypothesis non-vacuity witness for Section 4 (least squares uniqueness,
Lemma 1 monotonicity, Corollary 1 monotonicity, and Corollary 2 convergence to a finite limit)
at `λ = 1`, `η = 2`, `ε = 1`. -/
theorem witness_section4_optimality_nonDegenerate :
    (∃! aLS : Fin 2 → ℝ, ∀ a : Fin 2 → ℝ, l2ErrorSq 2 aLS ≤ l2ErrorSq 2 a) ∧
    Antitone (fun m : ℕ ↦ regLossOpt m 1 2) ∧
    Antitone (fun m : ℕ ↦ alphaStar m 1 2) ∧
    (∃ α_inf : ℝ, 0 ≤ α_inf ∧
      Tendsto (fun m : ℕ ↦ (alphaStar m 1 2).toReal) atTop (𝓝 α_inf)) := by
  obtain ⟨α_inf, hα0, _, htend⟩ :=
    exists_limit_alphaStar (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2)
  exact ⟨existsUnique_isMinOn_l2ErrorSq (by norm_num : (0 : ℝ) < 2),
    regLossOpt_antitone (by norm_num : (0 : ℝ) < 1) (by norm_num : (1 : ℝ) < 2),
    alphaStar_antitone 1 2,
    ⟨α_inf, hα0, htend⟩⟩

end NonDegenerateWitnesses

end Papers.arxiv_2601_18024
