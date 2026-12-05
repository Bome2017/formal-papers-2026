module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri N. Berdinsky, "Henstock--Kurzweil
   Gauge Integral in the Non--Gaussian Regime: A Machine--Verified Construction",
   arXiv:2609.10793 (v1), https://arxiv.org/abs/2609.10793. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import TauCeti.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.NoncommRing
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Strong Chernoff and Lie--Trotter Splitting for Non-Gaussian Dynamics

This module formalizes Section 5 (`\label{sec:chernoff}`) of Yuri N. Berdinsky,
*Henstock--Kurzweil Gauge Integral in the Non--Gaussian Regime: A Machine--Verified
Construction* (`arXiv:2609.10793v1`), establishing the Banach-algebra exponential remainder
estimates, the norm-topology bounded Chernoff product theorem (both uniformly on compact real
intervals and pointwise), the strong-operator-topology Chernoff and Lie--Trotter splitting
theorems on arbitrary complex Hilbert spaces, the second-order Baker--Campbell--Hausdorff
commutator defect of a single splitting step, and a concrete two-level non-commuting Hilbert
space witness.

All results are proved under standard Lean axioms without auxiliary rationality or
nontriviality hypotheses on the ambient Banach algebra or Hilbert space.

## Main declarations

* `Papers.«arxiv-2609.10793».exp_div_pow`: exact `n`-fold power identity
  `(exp ((t / n) • G)) ^ n = exp (t • G)` in any complete real normed algebra.
* `Papers.«arxiv-2609.10793».norm_exp_sub_one_sub_le`: quadratic exponential remainder estimate
  `‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖`.
* `Papers.«arxiv-2609.10793».norm_pow_sub_pow_le`: telescoping bound for differences of powers
  in a normed ring.
* `Papers.«arxiv-2609.10793».chernoff_remainder_tendsto`: scaled first-order Taylor remainder
  limit `n * ‖F (t / n) - 1 - (t / n) • G‖ → 0`.
* `Papers.«arxiv-2609.10793».chernoff_theorem_bounded_uniformOn` and
  `Papers.«arxiv-2609.10793».chernoff_theorem_bounded`: uniform-on-compacts and pointwise
  Banach-algebra Chernoff product convergence `(F (t / n)) ^ n → exp (t • G)`.
* `Papers.«arxiv-2609.10793».lieTrotter_banachAlgebra`: Banach-algebra Lie--Trotter product
  formula `(exp ((t / N) • A) * exp ((t / N) • B)) ^ N → exp (t • (A + B))`.
* `Papers.«arxiv-2609.10793».chernoffOneStep`: the one-step splitting operator
  `F_λ(t) = exp(t • A₀) * exp(t • B_λ)` on a complex Hilbert space.
* `Papers.«arxiv-2609.10793».IsStrongChernoffFamily` and
  `Papers.«arxiv-2609.10793».strong_chernoff_bounded`: strong Chernoff families of bounded
  Hilbert-space operators and convergence in the strong operator topology.
* `Papers.«arxiv-2609.10793».strong_lieTrotter`,
  `Papers.«arxiv-2609.10793».nonGaussianChernoffSplitting`, and
  `Papers.«arxiv-2609.10793».nonGaussianChernoffSplitting_oneStep`: strong Lie--Trotter and
  Chernoff splitting for bounded non-Gaussian perturbations.
* `Papers.«arxiv-2609.10793».isBigO_chernoffOneStep_sub_exp_sub_commutator` and
  `Papers.«arxiv-2609.10793».commutator_eq_zero_of_chernoffOneStep_eq_exp`: cubic-remainder
  second-order commutator asymptotics `F_λ(t) - exp(t(A₀ + B_λ)) - (t²/2)[A₀, B_λ] = O(|t|³)`
  and exactness characterization `[A₀, B_λ] = 0`.
* `Papers.«arxiv-2609.10793».exists_noncommuting_chernoffSplitting_witness`: concrete
  two-dimensional complex Hilbert space operators with non-vanishing commutator, non-zero
  single-step splitting defect, and convergent strong Chernoff splitting iterates.

## Source correspondence

* Section 5.1, Definition (`HkNonGaussian_en.tex`, lines 687--690): `chernoffOneStep`.
* Section 5.1, Theorem (`\label{thm:chernoff}`, `HkNonGaussian_en.tex`, lines 692--701):
  `nonGaussianChernoffSplitting`, `nonGaussianChernoffSplitting_oneStep`, `strong_lieTrotter`,
  and supporting norm/SOT infrastructure `chernoff_theorem_bounded`,
  `chernoff_theorem_bounded_uniformOn`, `IsStrongChernoffFamily`, `strong_chernoff_bounded`.
* Section 5.1, commutator defect discussion and Figure (`\label{fig:chernoff}`,
  `HkNonGaussian_en.tex`, lines 679--684 and 733--734):
  `isBigO_chernoffOneStep_sub_exp_sub_commutator`, `isBigO_chernoffOneStep_sub_exp_sq`,
  `commutator_eq_zero_of_chernoffOneStep_eq_exp`, and
  `exists_noncommuting_chernoffSplitting_witness`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_10793

open Asymptotics Filter NormedSpace
open scoped Topology

/-! ## Banach-Algebra Exponential Estimates and Bounded Chernoff Formula -/

section BanachAlgebra

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸]

private theorem exp_smul_pow (G : 𝔸) (s : ℝ) (n : ℕ) :
    (exp (s • G)) ^ n = exp (((n : ℝ) * s) • G) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← NormedSpace.exp_add_smul]
    congr 2
    push_cast
    ring

/-- Iterating the fractional-step exponential `exp ((t / n) • G)` exactly `n` times for nonzero
`n` recovers the full evolution `exp (t • G)`. -/
theorem exp_div_pow (G : 𝔸) (t : ℝ) {n : ℕ} (hn : n ≠ 0) :
    (exp ((t / (n : ℝ)) • G)) ^ n = exp (t • G) := by
  rw [exp_smul_pow, mul_div_cancel₀ t (Nat.cast_ne_zero.mpr hn)]

private theorem norm_exp_sub_one_le (x : 𝔸) :
    ‖exp x - 1‖ ≤ Real.exp ‖x‖ - 1 := by
  have hsummf : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • x ^ n) := by
    simpa [expSeries_apply_eq] using NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  have hsummN : Summable (fun n : ℕ ↦ ‖(n.factorial : ℝ)⁻¹ • x ^ n‖) := by
    simpa [expSeries_apply_eq] using NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x
  have htailf : Summable (fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsummf
  have htailN : Summable (fun n : ℕ ↦ ‖((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1)‖) :=
    (summable_nat_add_iff 1).mpr hsummN
  have hkey : exp x - 1 = ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ • x ^ (n + 1) := by
    have hsplit := htailf.sum_add_tsum_nat_add' (f := fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • x ^ m)
    have hexp : exp x = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • x ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℝ) x
    rw [hexp, ← hsplit]
    simp
  have hsummR : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ * ‖x‖ ^ n) := by
    simpa [div_eq_inv_mul] using Real.summable_pow_div_factorial ‖x‖
  have htailR : Summable (fun n : ℕ ↦ ((n + 1).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 1)) :=
    (summable_nat_add_iff 1).mpr hsummR
  have hreal : Real.exp ‖x‖ - 1 = ∑' n : ℕ, ((n + 1).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 1) := by
    have hsplitR :=
      htailR.sum_add_tsum_nat_add' (f := fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ * ‖x‖ ^ m)
    have hexpR : Real.exp ‖x‖ = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ‖x‖ ^ n := by
      rw [Real.exp_eq_exp_ℝ]
      simpa [smul_eq_mul] using congrFun (NormedSpace.exp_eq_tsum ℝ) ‖x‖
    rw [hexpR, ← hsplitR]
    simp
  rw [hkey, hreal]
  refine (norm_tsum_le_tsum_norm htailN).trans ?_
  refine Summable.tsum_le_tsum (fun n ↦ ?_) htailN htailR
  rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
  gcongr
  exact norm_pow_le' x (Nat.succ_pos n)

/-- Quadratic Taylor remainder bound for the Banach-algebra exponential:
`‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖`. -/
theorem norm_exp_sub_one_sub_le (x : 𝔸) :
    ‖exp x - 1 - x‖ ≤ ‖x‖ ^ 2 * Real.exp ‖x‖ := by
  have hsummf : Summable (fun n : ℕ ↦ (n.factorial : ℝ)⁻¹ • x ^ n) := by
    simpa [expSeries_apply_eq] using NormedSpace.expSeries_summable' (𝕂 := ℝ) x
  have hsummN : Summable (fun n : ℕ ↦ ‖(n.factorial : ℝ)⁻¹ • x ^ n‖) := by
    simpa [expSeries_apply_eq] using NormedSpace.norm_expSeries_summable' (𝕂 := ℝ) x
  have htailf : Summable (fun n : ℕ ↦ ((n + 2).factorial : ℝ)⁻¹ • x ^ (n + 2)) :=
    (summable_nat_add_iff 2).mpr hsummf
  have htailN : Summable (fun n : ℕ ↦ ‖((n + 2).factorial : ℝ)⁻¹ • x ^ (n + 2)‖) :=
    (summable_nat_add_iff 2).mpr hsummN
  have hkey : exp x - 1 - x = ∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • x ^ (n + 2) := by
    have hsplit := htailf.sum_add_tsum_nat_add' (f := fun m : ℕ ↦ (m.factorial : ℝ)⁻¹ • x ^ m)
    have hexp : exp x = ∑' n : ℕ, (n.factorial : ℝ)⁻¹ • x ^ n :=
      congrFun (NormedSpace.exp_eq_tsum ℝ) x
    rw [hexp, ← hsplit]
    simp [Finset.sum_range_succ]
    abel
  have hsummR : Summable (fun n : ℕ ↦ ‖x‖ ^ 2 * ((n.factorial : ℝ)⁻¹ * ‖x‖ ^ n)) :=
    ((Real.summable_pow_div_factorial ‖x‖).mul_left (‖x‖ ^ 2)).congr
      fun n ↦ by rw [div_eq_inv_mul]
  rw [hkey]
  calc
    ‖∑' n : ℕ, ((n + 2).factorial : ℝ)⁻¹ • x ^ (n + 2)‖
      ≤ ∑' n : ℕ, ‖((n + 2).factorial : ℝ)⁻¹ • x ^ (n + 2)‖ := norm_tsum_le_tsum_norm htailN
    _ ≤ ∑' n : ℕ, ‖x‖ ^ 2 * ((n.factorial : ℝ)⁻¹ * ‖x‖ ^ n) := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) htailN hsummR
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
      calc
        ((n + 2).factorial : ℝ)⁻¹ * ‖x ^ (n + 2)‖
          ≤ ((n + 2).factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 2) := by
            gcongr
            exact norm_pow_le' x (by omega)
        _ ≤ (n.factorial : ℝ)⁻¹ * ‖x‖ ^ (n + 2) := by
            gcongr
            omega
        _ = ‖x‖ ^ 2 * ((n.factorial : ℝ)⁻¹ * ‖x‖ ^ n) := by ring
    _ = ‖x‖ ^ 2 * ∑' n : ℕ, (n.factorial : ℝ)⁻¹ * ‖x‖ ^ n := tsum_mul_left
    _ = ‖x‖ ^ 2 * Real.exp ‖x‖ := by
      congr 1
      rw [Real.exp_eq_exp_ℝ]
      simpa [smul_eq_mul] using (congrFun (NormedSpace.exp_eq_tsum ℝ) ‖x‖).symm

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
/-- Telescoping bound for differences of powers in a normed ring: if `‖x‖ ≤ M` and `‖y‖ ≤ M`,
then `‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ (n + 1) * M ^ n * ‖x - y‖`. -/
theorem norm_pow_sub_pow_le (x y : 𝔸) (M : ℝ) (hx : ‖x‖ ≤ M) (hy : ‖y‖ ≤ M) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ (n + 1 : ℝ) * M ^ n * ‖x - y‖ := by
  have hM : 0 ≤ M := (norm_nonneg x).trans hx
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit :
        x ^ (k + 2) - y ^ (k + 2) =
          x ^ (k + 1) * (x - y) + (x ^ (k + 1) - y ^ (k + 1)) * y := by
      noncomm_ring
    have hxpow : ‖x ^ (k + 1)‖ ≤ M ^ (k + 1) :=
      (norm_pow_le' x (Nat.succ_pos k)).trans (by gcongr)
    rw [hsplit]
    calc
      ‖x ^ (k + 1) * (x - y) + (x ^ (k + 1) - y ^ (k + 1)) * y‖
        ≤ ‖x ^ (k + 1) * (x - y)‖ + ‖(x ^ (k + 1) - y ^ (k + 1)) * y‖ := norm_add_le _ _
      _ ≤ M ^ (k + 1) * ‖x - y‖ + ((k + 1 : ℝ) * M ^ k * ‖x - y‖) * M := by
        gcongr
        · exact (norm_mul_le _ _).trans (by gcongr)
        · exact (norm_mul_le _ _).trans (by gcongr)
      _ = ((k + 1 : ℕ) + 1 : ℝ) * M ^ (k + 1) * ‖x - y‖ := by
        push_cast
        ring

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem norm_pow_mul_le_of_sub_one (x z : 𝔸) (M : ℝ) (hx : 1 + ‖x - 1‖ ≤ M) (n : ℕ) :
    ‖x ^ n * z‖ ≤ M ^ n * ‖z‖ := by
  have hM : 0 ≤ M := (by positivity : (0 : ℝ) ≤ 1 + ‖x - 1‖).trans hx
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_assoc]
    have hmul : ∀ w : 𝔸, ‖x * w‖ ≤ M * ‖w‖ := fun w ↦ by
      have hw : x * w = w + (x - 1) * w := by noncomm_ring
      rw [hw]
      calc
        ‖w + (x - 1) * w‖ ≤ ‖w‖ + ‖(x - 1) * w‖ := norm_add_le _ _
        _ ≤ ‖w‖ + ‖x - 1‖ * ‖w‖ := by gcongr; exact norm_mul_le _ _
        _ = (1 + ‖x - 1‖) * ‖w‖ := by ring
        _ ≤ M * ‖w‖ := by gcongr
    calc
      ‖x * (x ^ k * z)‖ ≤ M * ‖x ^ k * z‖ := hmul (x ^ k * z)
      _ ≤ M * (M ^ k * ‖z‖) := by gcongr
      _ = M ^ (k + 1) * ‖z‖ := by ring

omit [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] in
private theorem norm_pow_sub_pow_le_of_sub_one (x y : 𝔸) (M : ℝ)
    (hx : 1 + ‖x - 1‖ ≤ M) (hy : 1 + ‖y - 1‖ ≤ M) (n : ℕ) :
    ‖x ^ (n + 1) - y ^ (n + 1)‖ ≤ (n + 1 : ℝ) * M ^ n * ‖x - y‖ := by
  have hM : 0 ≤ M := (by positivity : (0 : ℝ) ≤ 1 + ‖x - 1‖).trans hx
  induction n with
  | zero => simp
  | succ k ih =>
    have hsplit :
        x ^ (k + 2) - y ^ (k + 2) =
          x ^ (k + 1) * (x - y) + (x ^ (k + 1) - y ^ (k + 1)) * y := by
      noncomm_ring
    have hright : ∀ w : 𝔸, ‖w * y‖ ≤ ‖w‖ * M := fun w ↦ by
      have hw : w * y = w + w * (y - 1) := by noncomm_ring
      rw [hw]
      calc
        ‖w + w * (y - 1)‖ ≤ ‖w‖ + ‖w * (y - 1)‖ := norm_add_le _ _
        _ ≤ ‖w‖ + ‖w‖ * ‖y - 1‖ := by gcongr; exact norm_mul_le _ _
        _ = ‖w‖ * (1 + ‖y - 1‖) := by ring
        _ ≤ ‖w‖ * M := by gcongr
    rw [hsplit]
    calc
      ‖x ^ (k + 1) * (x - y) + (x ^ (k + 1) - y ^ (k + 1)) * y‖
        ≤ ‖x ^ (k + 1) * (x - y)‖ + ‖(x ^ (k + 1) - y ^ (k + 1)) * y‖ := norm_add_le _ _
      _ ≤ M ^ (k + 1) * ‖x - y‖ + ((k + 1 : ℝ) * M ^ k * ‖x - y‖) * M := by
        gcongr
        · exact norm_pow_mul_le_of_sub_one x (x - y) M hx (k + 1)
        · exact (hright _).trans (by gcongr)
      _ = ((k + 1 : ℕ) + 1 : ℝ) * M ^ (k + 1) * ‖x - y‖ := by
        push_cast
        ring

omit [CompleteSpace 𝔸] in
private theorem chernoff_remainder_uniform_bound (F : ℝ → 𝔸) (G : 𝔸) (hF0 : F 0 = 1)
    (hF : HasDerivAt F G 0) {T ε : ℝ} (hT : 0 < T) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ t : ℝ, |t| ≤ T →
      (n : ℝ) * ‖F (t / (n : ℝ)) - 1 - (t / (n : ℝ)) • G‖ ≤ ε := by
  have hlo : (fun h : ℝ ↦ F h - 1 - h • G) =o[𝓝 0] (fun h : ℝ ↦ h) := by
    have h0 := hasDerivAt_iff_isLittleO.mp hF
    simpa [hF0, sub_sub] using h0
  have hev := hlo.def (div_pos hε hT)
  rw [Metric.eventually_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  refine ⟨⌈T / δ⌉₊ + 1, fun n hn t ht ↦ ?_⟩
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hceil : T / δ < (n : ℝ) :=
    (Nat.le_ceil (T / δ)).trans_lt (by exact_mod_cast hn)
  have hstep_lt : |t| / (n : ℝ) < δ := by
    rw [div_lt_iff₀ hn_pos]
    have h2 : T < (n : ℝ) * δ := (div_lt_iff₀ hδ).mp hceil
    linarith
  have hdist : dist (t / (n : ℝ)) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos]
    exact hstep_lt
  have hrem := hball hdist
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn_pos] at hrem
  calc
    (n : ℝ) * ‖F (t / (n : ℝ)) - 1 - (t / (n : ℝ)) • G‖
      ≤ (n : ℝ) * (ε / T * (|t| / (n : ℝ))) := by gcongr
    _ = ε * (|t| / T) := by field_simp
    _ ≤ ε * 1 := by
      gcongr
      exact (div_le_one hT).mpr ht
    _ = ε := mul_one ε

omit [CompleteSpace 𝔸] in
/-- Differentiability of `F` at `0` with `F 0 = 1` and derivative `G` forces the magnified
first-order remainder `n * ‖F (t / n) - 1 - (t / n) • G‖` to converge to `0` as `n → ∞`. -/
theorem chernoff_remainder_tendsto (F : ℝ → 𝔸) (G : 𝔸) (hF0 : F 0 = 1)
    (hF : HasDerivAt F G 0) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ‖F (t / (n : ℝ)) - 1 - (t / (n : ℝ)) • G‖) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ :=
    chernoff_remainder_uniform_bound F G hF0 hF (T := |t| + 1) (ε := ε / 2)
      (by positivity) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
  exact (hN n hn t (by linarith)).trans_lt (half_lt_self hε)

/-- Uniform Banach-algebra Chernoff product formula on compact intervals: if `F 0 = 1` and `F`
has Fréchet derivative `G` at `0`, then `(F (t / n)) ^ n` converges to `exp (t • G)` uniformly
for `t ∈ Set.Icc a b`. -/
theorem chernoff_theorem_bounded_uniformOn (F : ℝ → 𝔸) (G : 𝔸) (hF0 : F 0 = 1)
    (hF : HasDerivAt F G 0) (a b : ℝ) :
    TendstoUniformlyOn (fun (n : ℕ) (t : ℝ) ↦ (F (t / (n : ℝ))) ^ n)
      (fun t ↦ exp (t • G)) atTop (Set.Icc a b) := by
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set T : ℝ := max (max |a| |b|) 1
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  set K : ℝ := ‖G‖
  have hK_nn : 0 ≤ K := norm_nonneg G
  set B : ℝ := Real.exp (T * K + 1)
  have hB_pos : 0 < B := Real.exp_pos _
  set η : ℝ := min 1 (ε / (3 * B))
  have hη_pos : 0 < η := lt_min zero_lt_one (div_pos hε (by positivity))
  obtain ⟨N₁, hN₁⟩ := chernoff_remainder_uniform_bound F G hF0 hF hT_pos hη_pos
  have hquad_tendsto :
      Tendsto (fun n : ℕ ↦ (B * (T * K) ^ 2 * Real.exp (T * K)) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.mp hquad_tendsto (ε / 3) (by positivity)
  rw [eventually_atTop]
  refine ⟨max (max N₁ N₂) 1, fun n hn t ht ↦ ?_⟩
  have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans ((le_max_left _ 1).trans hn)
  have hn_one : 1 ≤ n := (le_max_right _ 1).trans hn
  have hn_ne : n ≠ 0 := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have ht_abs : |t| ≤ T := by
    refine (abs_le.mpr ⟨?_, ?_⟩).trans (le_max_left _ _)
    · linarith [ht.1, neg_abs_le a, le_max_left |a| |b|]
    · linarith [ht.2, le_abs_self b, le_max_right |a| |b|]
  set x : 𝔸 := F (t / (n : ℝ))
  set y : 𝔸 := exp ((t / (n : ℝ)) • G)
  set ρ : ℝ := ‖x - 1 - (t / (n : ℝ)) • G‖
  set σ : ℝ := ‖y - 1 - (t / (n : ℝ)) • G‖
  have hnρ : (n : ℝ) * ρ ≤ η := hN₁ n hn1 t ht_abs
  have hnρ_one : (n : ℝ) * ρ ≤ 1 := hnρ.trans (min_le_left _ _)
  have hρ_le : ρ ≤ 1 / (n : ℝ) := (le_div_iff₀' hn_pos).mpr hnρ_one
  have hstep_norm : ‖(t / (n : ℝ)) • G‖ ≤ T * K / (n : ℝ) := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hn_pos, div_mul_eq_mul_div]
    gcongr
  set M : ℝ := Real.exp ((T * K + 1) / (n : ℝ))
  have hxM : 1 + ‖x - 1‖ ≤ M := by
    have hsplit : x - 1 = (t / (n : ℝ)) • G + (x - 1 - (t / (n : ℝ)) • G) := by abel
    have h1 : ‖x - 1‖ ≤ T * K / (n : ℝ) + 1 / (n : ℝ) := by
      rw [hsplit]
      exact (norm_add_le _ _).trans (add_le_add hstep_norm hρ_le)
    calc
      1 + ‖x - 1‖ ≤ 1 + (T * K / (n : ℝ) + 1 / (n : ℝ)) := by linarith
      _ = (T * K + 1) / (n : ℝ) + 1 := by ring
      _ ≤ M := Real.add_one_le_exp _
  have hyM : 1 + ‖y - 1‖ ≤ M := by
    calc
      1 + ‖y - 1‖ ≤ 1 + (Real.exp ‖(t / (n : ℝ)) • G‖ - 1) :=
        add_le_add_right (norm_exp_sub_one_le _) 1
      _ = Real.exp ‖(t / (n : ℝ)) • G‖ := by ring
      _ ≤ M := by
        apply Real.exp_le_exp.mpr
        calc
          ‖(t / (n : ℝ)) • G‖ ≤ T * K / (n : ℝ) := hstep_norm
          _ ≤ (T * K + 1) / (n : ℝ) := by gcongr; linarith
  have hxy : ‖x - y‖ ≤ ρ + σ := by
    have hsub : x - y = (x - 1 - (t / (n : ℝ)) • G) - (y - 1 - (t / (n : ℝ)) • G) := by abel
    rw [hsub]
    exact norm_sub_le _ _
  have hσ : σ ≤ (T * K / (n : ℝ)) ^ 2 * Real.exp (T * K) := by
    have h0 := norm_exp_sub_one_sub_le ((t / (n : ℝ)) • G)
    refine h0.trans ?_
    have hexp_le : Real.exp ‖(t / (n : ℝ)) • G‖ ≤ Real.exp (T * K) := by
      apply Real.exp_le_exp.mpr
      refine hstep_norm.trans ?_
      exact div_le_self (by positivity) (by exact_mod_cast hn_one)
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hstep_norm 2) hexp_le
      (Real.exp_nonneg _) (by positivity)
  have hMn : M ^ (n - 1) ≤ B := by
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have hle : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.sub_le n 1
    calc
      ((n - 1 : ℕ) : ℝ) * ((T * K + 1) / (n : ℝ))
        ≤ (n : ℝ) * ((T * K + 1) / (n : ℝ)) :=
          mul_le_mul_of_nonneg_right hle (by positivity)
      _ = T * K + 1 := mul_div_cancel₀ _ hn_pos.ne'
  have hpow : ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * B * (ρ + σ) := by
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h0 := norm_pow_sub_pow_le_of_sub_one x y M hxM hyM m
    simp only [Nat.add_sub_cancel] at hMn
    calc
      ‖x ^ (m + 1) - y ^ (m + 1)‖ ≤ ((m : ℝ) + 1) * M ^ m * ‖x - y‖ := by
        simpa [Nat.cast_add, Nat.cast_one] using h0
      _ ≤ ((m : ℝ) + 1) * B * (ρ + σ) := by gcongr
      _ = ((m + 1 : ℕ) : ℝ) * B * (ρ + σ) := by push_cast; ring
  have hterm1 : B * ((n : ℝ) * ρ) ≤ ε / 3 := by
    calc
      B * ((n : ℝ) * ρ) ≤ B * η := by gcongr
      _ ≤ B * (ε / (3 * B)) := by gcongr; exact min_le_right _ _
      _ = ε / 3 := by field_simp
  have hterm2 : B * ((n : ℝ) * σ) < ε / 3 := by
    have hq := hN₂ n hn2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hq
    calc
      B * ((n : ℝ) * σ) ≤ B * ((n : ℝ) * ((T * K / (n : ℝ)) ^ 2 * Real.exp (T * K))) := by
        gcongr
      _ = (B * (T * K) ^ 2 * Real.exp (T * K)) / (n : ℝ) := by field_simp
      _ < ε / 3 := hq
  rw [← exp_div_pow G t hn_ne, dist_eq_norm_sub']
  calc
    ‖x ^ n - y ^ n‖ ≤ (n : ℝ) * B * (ρ + σ) := hpow
    _ = B * ((n : ℝ) * ρ) + B * ((n : ℝ) * σ) := by ring
    _ < ε / 3 + ε / 3 := add_lt_add_of_le_of_lt hterm1 hterm2
    _ < ε := by linarith

/-- Pointwise Banach-algebra Chernoff product formula: if `F 0 = 1` and `F` has Fréchet
derivative `G` at `0`, then `(F (t / n)) ^ n` converges in norm to `exp (t • G)` as `n → ∞`. -/
theorem chernoff_theorem_bounded (F : ℝ → 𝔸) (G : 𝔸) (hF0 : F 0 = 1)
    (hF : HasDerivAt F G 0) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (F (t / (n : ℝ))) ^ n) atTop (𝓝 (exp (t • G))) :=
  (chernoff_theorem_bounded_uniformOn F G hF0 hF t t).tendsto_at (Set.left_mem_Icc.mpr le_rfl)

private theorem hasDerivAt_exp_mul_exp_zero (A B : 𝔸) :
    HasDerivAt (fun t : ℝ ↦ exp (t • A) * exp (t • B)) (A + B) 0 := by
  have hA : HasDerivAt (fun t : ℝ ↦ exp (t • A)) A 0 := by
    simpa using (hasStrictDerivAt_exp_smul_const A (0 : ℝ)).hasDerivAt
  have hB : HasDerivAt (fun t : ℝ ↦ exp (t • B)) B 0 := by
    simpa using (hasStrictDerivAt_exp_smul_const B (0 : ℝ)).hasDerivAt
  have hmul := hA.mul hB
  simpa only [Pi.mul_def, zero_smul, NormedSpace.exp_zero, one_mul, mul_one] using hmul

/-- Lie--Trotter product formula in any complete real normed algebra:
`(exp ((t / N) • A) * exp ((t / N) • B)) ^ N` converges in norm to `exp (t • (A + B))`. -/
theorem lieTrotter_banachAlgebra (A B : 𝔸) (t : ℝ) :
    Tendsto (fun N : ℕ ↦ (exp ((t / (N : ℝ)) • A) * exp ((t / (N : ℝ)) • B)) ^ N)
      atTop (𝓝 (exp (t • (A + B)))) :=
  chernoff_theorem_bounded (fun s : ℝ ↦ exp (s • A) * exp (s • B)) (A + B)
    (by simp) (hasDerivAt_exp_mul_exp_zero A B) t

end BanachAlgebra

/-! ## One-Step Splitting Operator, Strong Chernoff Families, and Strong Splitting -/

section HilbertSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The one-step Lie--Trotter/Chernoff splitting operator
`F_λ(t) = exp(t • A₀) * exp(t • B_λ)` associated with bounded generators `A₀` and `Blam` on a
complex Hilbert space `H`. -/
def chernoffOneStep (A₀ Blam : H →L[ℂ] H) (t : ℝ) : H →L[ℂ] H :=
  exp (t • A₀) * exp (t • Blam)

omit [CompleteSpace H] in
/-- Operator-level unfolding equation for `chernoffOneStep`. -/
theorem chernoffOneStep_def (A₀ Blam : H →L[ℂ] H) (t : ℝ) :
    chernoffOneStep A₀ Blam t = exp (t • A₀) * exp (t • Blam) := by
  rfl

omit [CompleteSpace H] in
/-- Vector-application simp rule for `chernoffOneStep`. -/
@[simp, grind =]
theorem chernoffOneStep_apply (A₀ Blam : H →L[ℂ] H) (t : ℝ) (psi : H) :
    chernoffOneStep A₀ Blam t psi = exp (t • A₀) (exp (t • Blam) psi) := by
  rfl

omit [CompleteSpace H] in
/-- At `t = 0`, the one-step splitting operator equals the identity operator `1`. -/
@[simp]
theorem chernoffOneStep_zero (A₀ Blam : H →L[ℂ] H) :
    chernoffOneStep A₀ Blam 0 = 1 := by
  simp [chernoffOneStep_def]

/-- The one-step splitting family `chernoffOneStep A₀ Blam` is differentiable at `0` with
derivative `A₀ + Blam`. -/
theorem hasDerivAt_chernoffOneStep_zero (A₀ Blam : H →L[ℂ] H) :
    HasDerivAt (chernoffOneStep A₀ Blam) (A₀ + Blam) 0 :=
  hasDerivAt_exp_mul_exp_zero A₀ Blam

/-- Predicate characterizing a bounded-generator strong Chernoff family `F : ℝ → H →L[ℂ] H`
with generator `G : H →L[ℂ] H`: normalization `F 0 = 1` and norm-differentiability at `0` with
derivative `G`. -/
def IsStrongChernoffFamily (F : ℝ → H →L[ℂ] H) (G : H →L[ℂ] H) : Prop :=
  F 0 = 1 ∧ HasDerivAt F G 0

omit [CompleteSpace H] in
/-- Definitional unfolding of `IsStrongChernoffFamily`. -/
theorem isStrongChernoffFamily_def (F : ℝ → H →L[ℂ] H) (G : H →L[ℂ] H) :
    IsStrongChernoffFamily F G = (F 0 = 1 ∧ HasDerivAt F G 0) := by
  rfl

omit [CompleteSpace H] in
/-- Equivalence characterization of `IsStrongChernoffFamily`. -/
@[simp, grind =]
theorem isStrongChernoffFamily_iff (F : ℝ → H →L[ℂ] H) (G : H →L[ℂ] H) :
    IsStrongChernoffFamily F G ↔ F 0 = 1 ∧ HasDerivAt F G 0 := by
  rfl

omit [CompleteSpace H] in
/-- Every strong Chernoff family with bounded generator `G` has strong derivative `G psi` at
`t = 0` along each state `psi : H`. -/
theorem IsStrongChernoffFamily.hasStrongDerivAt {F : ℝ → H →L[ℂ] H} {G : H →L[ℂ] H}
    (hF : IsStrongChernoffFamily F G) (psi : H) :
    HasDerivAt (fun t : ℝ ↦ F t psi) (G psi) 0 := by
  have heval :=
    ((ContinuousLinearMap.apply ℂ H psi).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt 0 hF.2
  simpa [Function.comp_def] using heval

omit [CompleteSpace H] in
/-- Every strong Chernoff family is strongly continuous at `t = 0`. -/
theorem IsStrongChernoffFamily.strongContinuousAt {F : ℝ → H →L[ℂ] H} {G : H →L[ℂ] H}
    (hF : IsStrongChernoffFamily F G) (psi : H) :
    ContinuousAt (fun t : ℝ ↦ F t psi) 0 :=
  (hF.hasStrongDerivAt psi).continuousAt

/-- The Lie--Trotter one-step operator `chernoffOneStep A₀ Blam` forms a strong Chernoff family
with generator `A₀ + Blam`. -/
theorem isStrongChernoffFamily_chernoffOneStep (A₀ Blam : H →L[ℂ] H) :
    IsStrongChernoffFamily (chernoffOneStep A₀ Blam) (A₀ + Blam) :=
  ⟨chernoffOneStep_zero A₀ Blam, hasDerivAt_chernoffOneStep_zero A₀ Blam⟩

/-- Strong-operator-topology Chernoff product theorem for bounded generators: if `F` is a
strong Chernoff family with bounded generator `G`, then `((F (t / N)) ^ N) psi` converges to
`(exp (t • G)) psi` for every `t : ℝ` and `psi : H`. -/
theorem strong_chernoff_bounded (F : ℝ → H →L[ℂ] H) (G : H →L[ℂ] H)
    (hF : IsStrongChernoffFamily F G) (t : ℝ) (psi : H) :
    Tendsto (fun N : ℕ ↦ ((F (t / (N : ℝ))) ^ N) psi) atTop (𝓝 ((exp (t • G)) psi)) := by
  have hnorm : Tendsto (fun N : ℕ ↦ (F (t / (N : ℝ))) ^ N) atTop (𝓝 (exp (t • G))) :=
    chernoff_theorem_bounded F G hF.1 hF.2 t
  exact ((ContinuousLinearMap.apply ℂ H psi).continuous.tendsto (exp (t • G))).comp hnorm

/-- Strong-operator-topology Lie--Trotter product formula for bounded operators on a complex
Hilbert space. -/
theorem strong_lieTrotter (A₀ Blam : H →L[ℂ] H) (t : ℝ) (psi : H) :
    Tendsto (fun N : ℕ ↦ ((exp ((t / (N : ℝ)) • A₀) * exp ((t / (N : ℝ)) • Blam)) ^ N) psi)
      atTop (𝓝 ((exp (t • (A₀ + Blam))) psi)) :=
  strong_chernoff_bounded (chernoffOneStep A₀ Blam) (A₀ + Blam)
    (isStrongChernoffFamily_chernoffOneStep A₀ Blam) t psi

/-- Strong Chernoff/Lie--Trotter splitting for non-Gaussian dynamics generated by a bounded
free generator `A₀` and bounded non-Gaussian perturbation `Blam` on a complex Hilbert space. -/
theorem nonGaussianChernoffSplitting (A₀ Blam : H →L[ℂ] H) (t : ℝ) (psi : H) :
    Tendsto (fun N : ℕ ↦ ((exp ((t / (N : ℝ)) • A₀) * exp ((t / (N : ℝ)) • Blam)) ^ N) psi)
      atTop (𝓝 ((exp (t • (A₀ + Blam))) psi)) :=
  strong_lieTrotter A₀ Blam t psi

/-- Reformulation of `nonGaussianChernoffSplitting` directly in terms of the one-step splitting
operator `chernoffOneStep`. -/
theorem nonGaussianChernoffSplitting_oneStep (A₀ Blam : H →L[ℂ] H) (t : ℝ) (psi : H) :
    Tendsto (fun N : ℕ ↦ ((chernoffOneStep A₀ Blam (t / (N : ℝ))) ^ N) psi)
      atTop (𝓝 ((exp (t • (A₀ + Blam))) psi)) :=
  strong_lieTrotter A₀ Blam t psi

/-! ## Second-Order Commutator Defect and Non-Commuting Two-Level Witness -/

private theorem isBigO_exp_smul_sub_quadratic (X : H →L[ℂ] H) :
    (fun t : ℝ ↦ exp (t • X) - (1 + t • X + (t ^ 2 / 2 : ℝ) • X ^ 2)) =O[𝓝 0]
      (fun t : ℝ ↦ |t| ^ 3) := by
  have hbase :
      (fun x : H →L[ℂ] H ↦ exp x - (1 + x + (2⁻¹ : ℝ) • x ^ 2)) =O[𝓝 (0 : H →L[ℂ] H)]
        (fun x : H →L[ℂ] H ↦ ‖x‖ ^ 3) :=
    NormedSpace.isBigO_exp_sub_quadratic (𝕂 := ℝ) (A := H →L[ℂ] H)
  have hcont : ContinuousAt (fun t : ℝ ↦ t • X) 0 :=
    (continuous_id.smul continuous_const).continuousAt
  have h0 : Tendsto (fun t : ℝ ↦ t • X) (𝓝 0) (𝓝 (0 : H →L[ℂ] H)) := by
    simpa using hcont.tendsto
  have hcomp := hbase.comp_tendsto h0
  have hnorm : (fun t : ℝ ↦ ‖t • X‖ ^ 3) =O[𝓝 0] (fun t : ℝ ↦ |t| ^ 3) := by
    refine IsBigO.of_bound (‖X‖ ^ 3) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, mul_pow,
      abs_of_nonneg (by positivity : 0 ≤ |t| ^ 3 * ‖X‖ ^ 3),
      abs_of_nonneg (by positivity : 0 ≤ |t| ^ 3)]
    ring_nf
    rfl
  refine (hcomp.trans hnorm).congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  have hsq : (2⁻¹ : ℝ) • (t • X) ^ 2 = (t ^ 2 / 2 : ℝ) • X ^ 2 := by
    rw [smul_pow, smul_smul]
    congr 1
    ring
  rw [Function.comp_apply, hsq]

/-- Explicit second-order Baker--Campbell--Hausdorff defect of a single splitting step:
`chernoffOneStep A₀ Blam t - exp (t • (A₀ + Blam)) - (t ^ 2 / 2) • [A₀, Blam] = O(|t| ^ 3)`
as `t → 0`. -/
theorem isBigO_chernoffOneStep_sub_exp_sub_commutator (A₀ Blam : H →L[ℂ] H) :
    (fun t : ℝ ↦
      chernoffOneStep A₀ Blam t - exp (t • (A₀ + Blam)) -
        ((t ^ 2 / 2 : ℝ) • (A₀ * Blam - Blam * A₀))) =O[𝓝 0]
      (fun t : ℝ ↦ |t| ^ 3) := by
  let Q : (H →L[ℂ] H) → ℝ → H →L[ℂ] H := fun X t ↦ 1 + t • X + (t ^ 2 / 2 : ℝ) • X ^ 2
  let R : (H →L[ℂ] H) → ℝ → H →L[ℂ] H := fun X t ↦ exp (t • X) - Q X t
  have hRA : R A₀ =O[𝓝 0] (fun t : ℝ ↦ |t| ^ 3) := isBigO_exp_smul_sub_quadratic A₀
  have hRB : R Blam =O[𝓝 0] (fun t : ℝ ↦ |t| ^ 3) := isBigO_exp_smul_sub_quadratic Blam
  have hRAB : R (A₀ + Blam) =O[𝓝 0] (fun t : ℝ ↦ |t| ^ 3) :=
    isBigO_exp_smul_sub_quadratic (A₀ + Blam)
  have hexpB_bdd : (fun t : ℝ ↦ exp (t • Blam)) =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hexp_cont : Continuous (exp : (H →L[ℂ] H) → H →L[ℂ] H) :=
      (NormedSpace.contDiff_exp (𝕂 := ℝ) (A := H →L[ℂ] H) (k := 1)).continuous
    have hc : Continuous (fun t : ℝ ↦ exp (t • Blam)) :=
      hexp_cont.comp (continuous_id.smul continuous_const)
    exact hc.continuousAt.norm.isBoundedUnder_le.isBigO_const (one_ne_zero : (1 : ℝ) ≠ 0)
  have hQA_bdd : Q A₀ =O[𝓝 0] (fun _ : ℝ ↦ (1 : ℝ)) := by
    have hc : Continuous (Q A₀) :=
      (continuous_const.add (continuous_id.smul continuous_const)).add
        (((continuous_pow 2).div_const 2).smul continuous_const)
    exact hc.continuousAt.norm.isBoundedUnder_le.isBigO_const (one_ne_zero : (1 : ℝ) ≠ 0)
  have hterm1 : (fun t : ℝ ↦ R A₀ t * exp (t • Blam)) =O[𝓝 0] (fun t : ℝ ↦ |t| ^ 3) := by
    simpa [mul_one] using hRA.mul hexpB_bdd
  have hterm2 : (fun t : ℝ ↦ Q A₀ t * R Blam t) =O[𝓝 0] (fun t : ℝ ↦ |t| ^ 3) := by
    simpa [one_mul] using hQA_bdd.mul hRB
  have hcub :
      (fun t : ℝ ↦
        (t ^ 3 / 2 : ℝ) • (A₀ ^ 2 * Blam + A₀ * Blam ^ 2) +
          (t ^ 4 / 4 : ℝ) • (A₀ ^ 2 * Blam ^ 2)) =O[𝓝 0] (fun t : ℝ ↦ |t| ^ 3) := by
    have ht3 :
        (fun t : ℝ ↦ (t ^ 3 / 2 : ℝ) • (A₀ ^ 2 * Blam + A₀ * Blam ^ 2)) =O[𝓝 0]
          (fun t : ℝ ↦ |t| ^ 3) := by
      refine IsBigO.of_bound (‖A₀ ^ 2 * Blam + A₀ * Blam ^ 2‖ / 2)
        (Filter.Eventually.of_forall fun t ↦ ?_)
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < 2),
        abs_of_nonneg (by positivity : 0 ≤ |t| ^ 3)]
      ring_nf
      rfl
    have ht4 :
        (fun t : ℝ ↦ (t ^ 4 / 4 : ℝ) • (A₀ ^ 2 * Blam ^ 2)) =O[𝓝 0]
          (fun t : ℝ ↦ |t| ^ 3) := by
      refine IsBigO.of_bound (‖A₀ ^ 2 * Blam ^ 2‖ / 4) ?_
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
      have htabs : |t| ≤ 1 := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
        exact ht.le
      rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div, abs_pow,
        abs_of_pos (by positivity : (0 : ℝ) < 4),
        abs_of_nonneg (by positivity : 0 ≤ |t| ^ 3)]
      have hpow4 : |t| ^ 4 ≤ |t| ^ 3 := by
        calc
          |t| ^ 4 = |t| ^ 3 * |t| := by ring
          _ ≤ |t| ^ 3 * 1 := mul_le_mul_of_nonneg_left htabs (by positivity)
          _ = |t| ^ 3 := mul_one _
      calc
        |t| ^ 4 / 4 * ‖A₀ ^ 2 * Blam ^ 2‖
          ≤ |t| ^ 3 / 4 * ‖A₀ ^ 2 * Blam ^ 2‖ := by gcongr
        _ = ‖A₀ ^ 2 * Blam ^ 2‖ / 4 * |t| ^ 3 := by ring
    exact ht3.add ht4
  have hsum := ((hterm1.add hterm2).sub hRAB).add hcub
  refine hsum.congr' (Filter.Eventually.of_forall fun t ↦ ?_) EventuallyEq.rfl
  have hsplit :
      exp (t • A₀) * exp (t • Blam) - exp (t • (A₀ + Blam)) -
          (t ^ 2 / 2 : ℝ) • (A₀ * Blam - Blam * A₀) =
        R A₀ t * exp (t • Blam) + Q A₀ t * R Blam t - R (A₀ + Blam) t +
          (Q A₀ t * Q Blam t - Q (A₀ + Blam) t -
            (t ^ 2 / 2 : ℝ) • (A₀ * Blam - Blam * A₀)) := by
    dsimp only [R]
    noncomm_ring
  have hsqAB : (A₀ + Blam) ^ 2 = A₀ ^ 2 + A₀ * Blam + Blam * A₀ + Blam ^ 2 := by
    noncomm_ring
  have hpoly :
      Q A₀ t * Q Blam t - Q (A₀ + Blam) t - (t ^ 2 / 2 : ℝ) • (A₀ * Blam - Blam * A₀) =
        (t ^ 3 / 2 : ℝ) • (A₀ ^ 2 * Blam + A₀ * Blam ^ 2) +
          (t ^ 4 / 4 : ℝ) • (A₀ ^ 2 * Blam ^ 2) := by
    dsimp only [Q]
    rw [hsqAB]
    simp only [add_mul, mul_add, one_mul, mul_one, smul_add, smul_sub, smul_mul_assoc,
      mul_smul_comm, smul_smul]
    module
  dsimp only
  rw [chernoffOneStep_def, hsplit, hpoly]

/-- Single-step splitting error order: `chernoffOneStep A₀ Blam t - exp (t • (A₀ + Blam))` is
`O(t ^ 2)` as `t → 0`. -/
theorem isBigO_chernoffOneStep_sub_exp_sq (A₀ Blam : H →L[ℂ] H) :
    (fun t : ℝ ↦ chernoffOneStep A₀ Blam t - exp (t • (A₀ + Blam))) =O[𝓝 0]
      (fun t : ℝ ↦ t ^ 2) := by
  have hcub := isBigO_chernoffOneStep_sub_exp_sub_commutator A₀ Blam
  have h32 : (fun t : ℝ ↦ |t| ^ 3) =O[𝓝 0] (fun t : ℝ ↦ t ^ 2) := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    have htabs : |t| ≤ 1 := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      exact ht.le
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ |t| ^ 3),
      abs_of_nonneg (sq_nonneg t), one_mul]
    calc
      |t| ^ 3 = t ^ 2 * |t| := by rw [← sq_abs]; ring
      _ ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left htabs (sq_nonneg t)
      _ = t ^ 2 := mul_one _
  have hcomm :
      (fun t : ℝ ↦ (t ^ 2 / 2 : ℝ) • (A₀ * Blam - Blam * A₀)) =O[𝓝 0]
        (fun t : ℝ ↦ t ^ 2) := by
    refine IsBigO.of_bound (‖A₀ * Blam - Blam * A₀‖ / 2) (Filter.Eventually.of_forall fun t ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_div,
      abs_of_nonneg (sq_nonneg t), abs_of_pos (by positivity : (0 : ℝ) < 2)]
    ring_nf
    rfl
  exact ((hcub.trans h32).add hcomm).congr' (Filter.Eventually.of_forall fun t ↦ by abel_nf)
    EventuallyEq.rfl

/-- Exactness of the one-step splitting for all `t : ℝ` forces the commutator `[A₀, Blam]` to
vanish: if `chernoffOneStep A₀ Blam t = exp (t • (A₀ + Blam))` for every `t`, then
`A₀ * Blam - Blam * A₀ = 0`. -/
theorem commutator_eq_zero_of_chernoffOneStep_eq_exp (A₀ Blam : H →L[ℂ] H)
    (h : ∀ t : ℝ, chernoffOneStep A₀ Blam t = exp (t • (A₀ + Blam))) :
    A₀ * Blam - Blam * A₀ = 0 := by
  set C : H →L[ℂ] H := A₀ * Blam - Blam * A₀
  by_contra hC
  have hCpos : 0 < ‖C‖ := norm_pos_iff.mpr hC
  have hbig := isBigO_chernoffOneStep_sub_exp_sub_commutator A₀ Blam
  obtain ⟨K, hKpos, hbound⟩ := hbig.exists_pos
  obtain ⟨δ, hδpos, hball⟩ := Metric.eventually_nhds_iff.mp hbound.bound
  set s : ℝ := min (δ / 2) (‖C‖ / (4 * K))
  have hspos : 0 < s := lt_min (half_pos hδpos) (div_pos hCpos (by positivity))
  have hsδ : dist s 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hspos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδpos)
  have hineq := hball hsδ
  rw [h s, sub_self, zero_sub, norm_neg, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos (by positivity : 0 < s ^ 2 / 2), abs_of_pos hspos,
    abs_of_pos (pow_pos hspos 3)] at hineq
  have hsK : s ≤ ‖C‖ / (4 * K) := min_le_right _ _
  have hmulK : K * s ≤ ‖C‖ / 4 := by
    calc
      K * s ≤ K * (‖C‖ / (4 * K)) := mul_le_mul_of_nonneg_left hsK hKpos.le
      _ = ‖C‖ / 4 := by field_simp
  have hdiv : ‖C‖ / 2 ≤ K * s := by
    have hs2 : 0 < s ^ 2 := sq_pos_of_pos hspos
    nlinarith [hineq]
  linarith

end HilbertSplitting

section TwoLevelWitness

/-- Pauli-`X` (bit-flip) bounded linear operator on the two-dimensional complex Hilbert space
`EuclideanSpace ℂ (Fin 2)`. -/
def twoLevelPauliX : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
    (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))

/-- Operator-level unfolding equation for `twoLevelPauliX`. -/
theorem twoLevelPauliX_def :
    twoLevelPauliX =
      (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) +
        (EuclideanSpace.proj (0 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
  rfl

/-- Vector-application simp rule for `twoLevelPauliX`. -/
@[simp, grind =]
theorem twoLevelPauliX_apply (psi : EuclideanSpace ℂ (Fin 2)) :
    twoLevelPauliX psi =
      psi.ofLp 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) +
        psi.ofLp 0 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rfl

/-- Pauli-`Z` (phase-flip) bounded linear operator on the two-dimensional complex Hilbert space
`EuclideanSpace ℂ (Fin 2)`. -/
def twoLevelPauliZ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) -
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 2) (1 : ℂ))

/-- Operator-level unfolding equation for `twoLevelPauliZ`. -/
theorem twoLevelPauliZ_def :
    twoLevelPauliZ =
      (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 2) (1 : ℂ)) -
        (EuclideanSpace.proj (1 : Fin 2)).smulRight
          (EuclideanSpace.single (1 : Fin 2) (1 : ℂ)) := by
  rfl

/-- Vector-application simp rule for `twoLevelPauliZ`. -/
@[simp, grind =]
theorem twoLevelPauliZ_apply (psi : EuclideanSpace ℂ (Fin 2)) :
    twoLevelPauliZ psi =
      psi.ofLp 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℂ) -
        psi.ofLp 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℂ) := by
  rfl

/-- `twoLevelPauliX` and `twoLevelPauliZ` do not commute on `EuclideanSpace ℂ (Fin 2)`. -/
theorem twoLevelPauliX_mul_twoLevelPauliZ_ne :
    twoLevelPauliX * twoLevelPauliZ ≠ twoLevelPauliZ * twoLevelPauliX := by
  intro hcomm
  let e₀ : EuclideanSpace ℂ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℂ)
  have heval :
      (twoLevelPauliX (twoLevelPauliZ e₀)).ofLp (1 : Fin 2) =
        (twoLevelPauliZ (twoLevelPauliX e₀)).ofLp (1 : Fin 2) :=
    congrArg (fun T : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) ↦
      (T e₀).ofLp (1 : Fin 2)) hcomm
  simp [e₀] at heval
  norm_num at heval

/-- Concrete non-commuting two-level Hilbert space witness: there exist bounded operators
`A₀, Blam` on `EuclideanSpace ℂ (Fin 2)` such that `A₀ * Blam ≠ Blam * A₀`, the single-step
splitting operator strictly differs from the exact evolution at some time `t`, and the `N`-step
Chernoff splitting converges strongly to `exp (t • (A₀ + Blam))` for every time and state. -/
theorem exists_noncommuting_chernoffSplitting_witness :
    ∃ A₀ Blam : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
      A₀ * Blam ≠ Blam * A₀ ∧
      (∃ t : ℝ, chernoffOneStep A₀ Blam t ≠ exp (t • (A₀ + Blam))) ∧
      ∀ (t : ℝ) (psi : EuclideanSpace ℂ (Fin 2)),
        Tendsto
          (fun N : ℕ ↦ ((exp ((t / (N : ℝ)) • A₀) * exp ((t / (N : ℝ)) • Blam)) ^ N) psi)
          atTop (𝓝 ((exp (t • (A₀ + Blam))) psi)) := by
  refine ⟨twoLevelPauliX, twoLevelPauliZ, twoLevelPauliX_mul_twoLevelPauliZ_ne, ?_,
    fun t psi ↦ nonGaussianChernoffSplitting twoLevelPauliX twoLevelPauliZ t psi⟩
  by_contra h_all
  push Not at h_all
  have hzero := commutator_eq_zero_of_chernoffOneStep_eq_exp twoLevelPauliX twoLevelPauliZ h_all
  exact twoLevelPauliX_mul_twoLevelPauliZ_ne (sub_eq_zero.mp hzero)

end TwoLevelWitness

end Papers.arxiv_2609_10793
