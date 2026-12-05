module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elana F Todd-Miller, Eva-Maria Graefe,
   "Action on the Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer",
   arXiv:2606.30276 (v2), https://arxiv.org/abs/2606.30276v2, DOI:
   https://doi.org/10.1088/1751-8121/aea277. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30276.InterferingPropagator

import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Time-Sliced Interfering Mean-Field Propagator

Formalizes Section 4 (`\label{sec-TS}`, `RESUMBIT.tex`, lines 429–493) of *Action on the
Sphere: An Interfering Mean-Field Propagator for the Bose-Hubbard Dimer* (`arXiv:2606.30276v2`),
together with an auxiliary exact finite-`N` pure-Kerr comparison against Appendix F Table 1
(`\label{sec-appendix-Scaling}`, lines 847–893):

* Time-sliced IMF propagator `tsImfPropagator` (`\label{TSpropexpression}`, line 437) and its
  quadrature discretization `tsImfPropagatorQuad`, with zero-step and zero-timestep identity
  reductions.
* Pure-interaction (Kerr) time-sliced propagator `tsImfKerrPropagator` (lines 478–479), exact
  diagonal $\hat{J}_z$-matrix elements `tsImfKerrPropagator_matrix`, and vanishing-parameter
  reductions.
* Auxiliary exact fixed-$N$ $M \to \infty$ pure-Kerr limit `tendsto_tsImfKerrPropagator_matrix`,
  unitarity restoration (`norm_tsImfKerrPropagator_limit_eq_one`,
  `tendsto_norm_tsImfKerrPropagator`), and comparison of the paper's large-$j$ scaling factor
  `largeJKappaRatio` (`\label{scaling-large-j}`, line 491) against the formalization-added
  pure-Kerr finite-$N$ scaling factor `finiteJKappaRatio` (crossing `1` at $j = 3$ and closely
  approximating Appendix F Table 1's numerical least-squares optimal ratios for the full
  Bose–Hubbard dimer).
* Large-$j$ time-sliced limit `tsLargeJLimit` and the formalization note
  (`ts_largeJ_missing_t_counterexample`, see `README.md ## Formalization Notes`), recording the
  missing $t$ factor in `RESUMBIT.tex:487`.

All results hold under standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2606_30276

open Complex Filter
open scoped InnerProductSpace Topology

/-! ### 1. General and Discretized Time-Sliced IMF Propagators -/

/-- Time-sliced interfering mean-field (TS-IMF) propagator
$\hat{U}^{\mathrm{TS}}(t) = (\hat{U}^{\mathrm{IMF}}(\delta t))^M$ for $t = M \delta t$
(`RESUMBIT.tex`, Section 4, line 437). -/
def tsImfPropagator (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ) (δt : ℝ) (M : ℕ) :
    SpinSpace N →L[ℂ] SpinSpace N :=
  (imfPropagator N z φ c δt) ^ M

theorem tsImfPropagator_def (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ)
    (δt : ℝ) (M : ℕ) :
    tsImfPropagator N z φ c δt M = (imfPropagator N z φ c δt) ^ M := by
  unfold tsImfPropagator; rfl

@[simp] theorem tsImfPropagator_apply (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ → ℂ) (δt : ℝ) (M : ℕ) (ψ : SpinSpace N) :
    tsImfPropagator N z φ c δt M ψ = ((imfPropagator N z φ c δt) ^ M) ψ := by
  rw [tsImfPropagator_def]

/-- Zero time slices (`M = 0`) yield the identity operator. -/
@[simp] theorem tsImfPropagator_zero_steps (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ → ℂ) (δt : ℝ) :
    tsImfPropagator N z φ c δt 0 = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [tsImfPropagator_def, pow_zero]; rfl

theorem tsImfPropagator_succ (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ)
    (δt : ℝ) (M : ℕ) :
    tsImfPropagator N z φ c δt (M + 1) =
      imfPropagator N z φ c δt ∘L tsImfPropagator N z φ c δt M := by
  rw [tsImfPropagator_def, tsImfPropagator_def, pow_succ']; rfl

/-- At vanishing step size `δt = 0` under initial conditions `z(0) = z₀`, `φ(0) = φ₀`,
`c(0) = 1`, the time-sliced IMF propagator reduces to the identity for any `M`. -/
theorem tsImfPropagator_zero_dt (N : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ) (M : ℕ)
    (hz : ∀ z₀ φ₀, z 0 z₀ φ₀ = z₀) (hφ : ∀ z₀ φ₀, φ 0 z₀ φ₀ = φ₀)
    (hc : ∀ z₀ φ₀, c 0 z₀ φ₀ = 1) :
    tsImfPropagator N z φ c 0 M = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [tsImfPropagator_def, imfPropagator_zero_eq_id N z φ c hz hφ hc]
  exact one_pow M

/-- Spherical Gauss–Legendre × azimuthal quadrature discretization of the time-sliced IMF
propagator (Sections 3.2 and 4, `RESUMBIT.tex`, lines 372 and 437). -/
def tsImfPropagatorQuad (N M_z M_phi : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ → ℂ) (δt : ℝ) (M : ℕ) : SpinSpace N →L[ℂ] SpinSpace N :=
  (imfPropagatorQuad N M_z M_phi z φ c δt) ^ M

theorem tsImfPropagatorQuad_def (N M_z M_phi : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ → ℂ) (δt : ℝ) (M : ℕ) :
    tsImfPropagatorQuad N M_z M_phi z φ c δt M =
      (imfPropagatorQuad N M_z M_phi z φ c δt) ^ M := by
  unfold tsImfPropagatorQuad; rfl

@[simp] theorem tsImfPropagatorQuad_apply (N M_z M_phi : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ → ℂ) (δt : ℝ) (M : ℕ) (ψ : SpinSpace N) :
    tsImfPropagatorQuad N M_z M_phi z φ c δt M ψ =
      ((imfPropagatorQuad N M_z M_phi z φ c δt) ^ M) ψ := by
  rw [tsImfPropagatorQuad_def]

@[simp] theorem tsImfPropagatorQuad_zero_steps (N M_z M_phi : ℕ) (z φ : ℝ → ℝ → ℝ → ℝ)
    (c : ℝ → ℝ → ℝ → ℂ) (δt : ℝ) :
    tsImfPropagatorQuad N M_z M_phi z φ c δt 0 = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [tsImfPropagatorQuad_def, pow_zero]; rfl

/-- At `δt = 0` with `N ≤ 2 * M_z + 1` and `N ≤ M_phi`, the quadrature time-sliced propagator
reduces exactly to the identity for any number of steps `M`. -/
theorem tsImfPropagatorQuad_zero_dt {N M_z M_phi : ℕ} (hNz : N ≤ 2 * M_z + 1)
    (hNp : N ≤ M_phi) (z φ : ℝ → ℝ → ℝ → ℝ) (c : ℝ → ℝ → ℝ → ℂ) (M : ℕ)
    (hz : ∀ z₀ φ₀, z 0 z₀ φ₀ = z₀) (hφ : ∀ z₀ φ₀, φ 0 z₀ φ₀ = φ₀)
    (hc : ∀ z₀ φ₀, c 0 z₀ φ₀ = 1) :
    tsImfPropagatorQuad N M_z M_phi z φ c 0 M = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [tsImfPropagatorQuad_def, imfPropagatorQuad_zero_eq_id hNz hNp z φ c hz hφ hc]
  exact one_pow M

/-! ### 2. Pure-Interaction (Kerr) Time-Sliced Propagator -/

/-- Pure-interaction (Kerr) time-sliced IMF propagator
$\hat{U}^{\mathrm{TS}}_{\mathrm{Kerr}}(t) = (\hat{U}^{\mathrm{IMF}}_{\mathrm{Kerr}}(t/M))^M$
(`RESUMBIT.tex`, Section 4, lines 478–479). -/
def tsImfKerrPropagator (N : ℕ) (κ t : ℝ) (M : ℕ) : SpinSpace N →L[ℂ] SpinSpace N :=
  (imfKerrPropagator N κ (t / (M : ℝ))) ^ M

theorem tsImfKerrPropagator_def (N : ℕ) (κ t : ℝ) (M : ℕ) :
    tsImfKerrPropagator N κ t M = (imfKerrPropagator N κ (t / (M : ℝ))) ^ M := by
  unfold tsImfKerrPropagator; rfl

@[simp] theorem tsImfKerrPropagator_apply (N : ℕ) (κ t : ℝ) (M : ℕ) (ψ : SpinSpace N) :
    tsImfKerrPropagator N κ t M ψ = ((imfKerrPropagator N κ (t / (M : ℝ))) ^ M) ψ := by
  rw [tsImfKerrPropagator_def]

theorem tsImfKerrPropagator_eq_tsImfPropagator (N : ℕ) (κ t : ℝ) (M : ℕ) :
    tsImfKerrPropagator N κ t M =
      tsImfPropagator N kerrZ (kerrPhi κ) (kerrAmp N κ) (t / (M : ℝ)) M := by
  rw [tsImfKerrPropagator_def, tsImfPropagator_def, imfKerrPropagator_def]

private lemma imfKerrPropagator_pow_spinBasis (N : ℕ) (hN : 1 ≤ N) (κ δt : ℝ) (m : ℕ)
    (k : Fin (N + 1)) :
    ((imfKerrPropagator N κ δt) ^ m) (spinBasis N k) =
      (Complex.exp (-Complex.I * (2 * κ * δt * (spinM N k) ^ 2 / spinVal N)) *
        imfKernel N k (2 * κ * δt)) ^ m • spinBasis N k := by
  induction m with
  | zero => rw [pow_zero, pow_zero, one_smul]; rfl
  | succ m ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul,
      imfKerrPropagator_spinBasis N hN κ δt k, smul_smul, ← pow_succ]

/-- Action of `tsImfKerrPropagator` on a $\hat{J}_z$-eigenbasis vector for `1 ≤ N`. -/
theorem tsImfKerrPropagator_spinBasis (N : ℕ) (hN : 1 ≤ N) (κ t : ℝ) (M : ℕ)
    (k : Fin (N + 1)) :
    tsImfKerrPropagator N κ t M (spinBasis N k) =
      (Complex.exp (-Complex.I * (2 * κ * (t / M) * (spinM N k) ^ 2 / spinVal N)) *
        imfKernel N k (2 * κ * (t / M))) ^ M • spinBasis N k := by
  rw [tsImfKerrPropagator_def, imfKerrPropagator_pow_spinBasis N hN κ (t / (M : ℝ)) M k]
  push_cast; rfl

/-- Exact $\hat{J}_z$-matrix elements of the pure-interaction time-sliced IMF propagator for
`1 ≤ N` (`RESUMBIT.tex`, Section 4, line 478). -/
theorem tsImfKerrPropagator_matrix (N : ℕ) (hN : 1 ≤ N) (κ t : ℝ) (M : ℕ)
    (k' k : Fin (N + 1)) :
    ⟪spinBasis N k', tsImfKerrPropagator N κ t M (spinBasis N k)⟫_ℂ =
      if k' = k then
        (Complex.exp (-Complex.I * (2 * κ * (t / M) * (spinM N k) ^ 2 / spinVal N)) *
          imfKernel N k (2 * κ * (t / M))) ^ M
      else 0 := by
  rw [tsImfKerrPropagator_spinBasis N hN κ t M k, inner_smul_right,
    orthonormal_iff_ite.mp (spinBasis N).orthonormal]
  split_ifs <;> simp

@[simp] theorem tsImfKerrPropagator_zero (N : ℕ) (κ : ℝ) (M : ℕ) :
    tsImfKerrPropagator N κ 0 M = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [tsImfKerrPropagator_def, zero_div, imfKerrPropagator_zero]; exact one_pow M

@[simp] theorem tsImfKerrPropagator_kappa_zero (N : ℕ) (t : ℝ) (M : ℕ) :
    tsImfKerrPropagator N 0 t M = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [tsImfKerrPropagator_def, imfKerrPropagator_kappa_zero]; exact one_pow M

@[simp] theorem tsImfKerrPropagator_N_zero (κ t : ℝ) (M : ℕ) :
    tsImfKerrPropagator 0 κ t M = ContinuousLinearMap.id ℂ (SpinSpace 0) := by
  rw [tsImfKerrPropagator_def, imfKerrPropagator_N_zero]; exact one_pow M

@[simp] theorem tsImfKerrPropagator_M_zero (N : ℕ) (κ t : ℝ) :
    tsImfKerrPropagator N κ t 0 = ContinuousLinearMap.id ℂ (SpinSpace N) := by
  rw [tsImfKerrPropagator_def, pow_zero]; rfl

/-! ### 3. Large-$j$ Limit (`RESUMBIT.tex:478-493`) and Auxiliary Finite-$N$ Comparison -/

/-- Large-$j$ effective interaction scaling factor $\kappa_{\mathrm{eff}} / \kappa =
(1 + 1 / (2j))^{-1}$ (`RESUMBIT.tex`, line 491). -/
def largeJKappaRatio (j : ℝ) : ℝ := (1 + 1 / (2 * j))⁻¹

theorem largeJKappaRatio_def : largeJKappaRatio = fun j : ℝ ↦ (1 + 1 / (2 * j))⁻¹ := by
  unfold largeJKappaRatio; rfl

@[simp] theorem largeJKappaRatio_apply (j : ℝ) :
    largeJKappaRatio j = (1 + 1 / (2 * j))⁻¹ := by rw [largeJKappaRatio_def]

/-- Equivalent form $(1 + 1 / (2j))^{-1} = 1 - 1 / (2j + 1)$ for $j > 0$
(`RESUMBIT.tex`, line 491). -/
theorem largeJKappaRatio_eq (j : ℝ) (hj : 0 < j) :
    largeJKappaRatio j = 1 - 1 / (2 * j + 1) := by
  rw [largeJKappaRatio_apply, effective_scaling_eq j hj]

theorem largeJKappaRatio_pos {j : ℝ} (hj : 0 < j) : 0 < largeJKappaRatio j := by
  rw [largeJKappaRatio_apply]; positivity

theorem largeJKappaRatio_lt_one {j : ℝ} (hj : 0 < j) : largeJKappaRatio j < 1 := by
  rw [largeJKappaRatio_eq j hj]
  have hpos : 0 < 1 / (2 * j + 1) := by positivity
  linarith

theorem tendsto_largeJKappaRatio : Tendsto largeJKappaRatio atTop (𝓝 1) := by
  simpa only [largeJKappaRatio_def] using tendsto_effective_scaling

/-- At $j = \mathrm{spinVal}\, N = N / 2$, `largeJKappaRatio (spinVal N) = 1 - 1 / (N + 1)`. -/
theorem largeJKappaRatio_spinVal (N : ℕ) (hN : 1 ≤ N) :
    largeJKappaRatio (spinVal N) = 1 - 1 / ((N : ℝ) + 1) := by
  have hj : 0 < spinVal N := by
    rw [spinVal_apply]; exact div_pos (Nat.cast_pos.mpr (by omega)) two_pos
  rw [largeJKappaRatio_eq (spinVal N) hj, spinVal_apply]; congr 2; ring

/-- Auxiliary formalization-added finite-$N$ ($N = 2j$) pure-Kerr scaling ratio
$\kappa_{\mathrm{eff}} / \kappa = (1 + (N - 6) / ((N + 2)(N + 3)))^{-1}$ arising from the
$M \to \infty$ time-sliced limit of `imfKernel` (distinct from Appendix F Table 1's numerical
full Bose–Hubbard least-squares fit, which it closely approximates). -/
def finiteJKappaRatio (N : ℕ) : ℝ :=
  (1 + ((N : ℝ) - 6) / (((N : ℝ) + 2) * ((N : ℝ) + 3)))⁻¹

theorem finiteJKappaRatio_def :
    finiteJKappaRatio = fun N : ℕ ↦
      (1 + ((N : ℝ) - 6) / (((N : ℝ) + 2) * ((N : ℝ) + 3)))⁻¹ := by
  unfold finiteJKappaRatio; rfl

@[simp] theorem finiteJKappaRatio_apply (N : ℕ) :
    finiteJKappaRatio N = (1 + ((N : ℝ) - 6) / (((N : ℝ) + 2) * ((N : ℝ) + 3)))⁻¹ := by
  rw [finiteJKappaRatio_def]

/-- Rational closed form `finiteJKappaRatio N = (N + 2)(N + 3) / (N(N + 6))` for `1 ≤ N`. -/
theorem finiteJKappaRatio_eq (N : ℕ) (hN : 1 ≤ N) :
    finiteJKappaRatio N = ((N : ℝ) + 2) * ((N : ℝ) + 3) / ((N : ℝ) * ((N : ℝ) + 6)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have hN3 : (N : ℝ) + 3 ≠ 0 := by positivity
  rw [finiteJKappaRatio_apply]
  have hid : 1 + ((N : ℝ) - 6) / (((N : ℝ) + 2) * ((N : ℝ) + 3)) =
      ((N : ℝ) * ((N : ℝ) + 6)) / (((N : ℝ) + 2) * ((N : ℝ) + 3)) := by field_simp; ring
  rw [hid, inv_div]

theorem finiteJKappaRatio_pos {N : ℕ} (hN : 1 ≤ N) : 0 < finiteJKappaRatio N := by
  rw [finiteJKappaRatio_eq N hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  positivity

/-- For `1 ≤ N < 6` ($1/2 \le j \le 2.5$), the exact finite-$N$ scaling ratio exceeds `1`. -/
theorem finiteJKappaRatio_gt_one {N : ℕ} (hN1 : 1 ≤ N) (hN6 : N < 6) :
    1 < finiteJKappaRatio N := by
  rw [finiteJKappaRatio_eq N hN1]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [one_lt_div (by positivity)]
  have hlt : (N : ℝ) < 6 := by exact_mod_cast hN6
  nlinarith

/-- At `N = 6` ($j = 3$), the auxiliary pure-Kerr scaling ratio equals `1` (matching Appendix F
Table 1's empirical $j = 3$ crossing `1.000`). -/
theorem finiteJKappaRatio_six : finiteJKappaRatio 6 = 1 := by
  rw [finiteJKappaRatio_apply]; norm_num

/-- For `6 < N` ($j > 3$), the exact finite-$N$ scaling ratio is strictly less than `1`. -/
theorem finiteJKappaRatio_lt_one {N : ℕ} (hN : 6 < N) : finiteJKappaRatio N < 1 := by
  rw [finiteJKappaRatio_eq N (by omega)]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_lt_one (by positivity)]
  have hgt : (6 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  nlinarith

/-- Exact rational evaluations of the auxiliary pure-Kerr ratio `finiteJKappaRatio` at the
sample sizes `N = 4, 5, 10, 14, 100` (cf. Appendix F Table 1's empirical least-squares
Bose–Hubbard values `1.053`, `1.018`, `0.975`, `0.971`, and `0.991`). -/
theorem finiteJKappaRatio_four : finiteJKappaRatio 4 = 21 / 20 := by
  rw [finiteJKappaRatio_apply]; norm_num

theorem finiteJKappaRatio_five : finiteJKappaRatio 5 = 56 / 55 := by
  rw [finiteJKappaRatio_apply]; norm_num

theorem finiteJKappaRatio_ten : finiteJKappaRatio 10 = 39 / 40 := by
  rw [finiteJKappaRatio_apply]; norm_num

theorem finiteJKappaRatio_fourteen : finiteJKappaRatio 14 = 34 / 35 := by
  rw [finiteJKappaRatio_apply]; norm_num

theorem finiteJKappaRatio_hundred : finiteJKappaRatio 100 = 5253 / 5300 := by
  rw [finiteJKappaRatio_apply]; norm_num

/-- Qualitative contrast for $j = 2$ ($N = 4$) and $j = 2.5$ ($N = 5$): the large-$j$
asymptotic ratio (`RESUMBIT.tex`, line 491) lies strictly below `1`, whereas the auxiliary
finite-$N$ pure-Kerr ratio exceeds `1`, mirroring the crossover above `1` seen in Appendix F
Table 1's empirical Bose–Hubbard least-squares values. -/
theorem largeJKappaRatio_spinVal_lt_one_lt_finiteJKappaRatio {N : ℕ} (hN1 : 1 ≤ N)
    (hN6 : N < 6) :
    largeJKappaRatio (spinVal N) < 1 ∧ 1 < finiteJKappaRatio N := by
  have hj : 0 < spinVal N := by
    rw [spinVal_apply]; exact div_pos (Nat.cast_pos.mpr (by omega)) two_pos
  exact ⟨largeJKappaRatio_lt_one hj, finiteJKappaRatio_gt_one hN1 hN6⟩

theorem tendsto_finiteJKappaRatio : Tendsto finiteJKappaRatio atTop (𝓝 1) := by
  have hinv : Tendsto (fun N : ℕ ↦ (N : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hnum : Tendsto (fun N : ℕ ↦ (1 + 2 * (N : ℝ)⁻¹) * (1 + 3 * (N : ℝ)⁻¹))
      atTop (𝓝 ((1 + 2 * 0) * (1 + 3 * 0))) :=
    (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).mul
      (tendsto_const_nhds.add (tendsto_const_nhds.mul hinv))
  have hden : Tendsto (fun N : ℕ ↦ 1 + 6 * (N : ℝ)⁻¹) atTop (𝓝 (1 + 6 * 0)) :=
    tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)
  have hlim := hnum.div hden (by norm_num)
  norm_num at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [finiteJKappaRatio_eq N hN, Pi.div_apply]; field_simp

/-- Exact rational comparison between the finite-$N$ and large-$j$ shift terms around `1`. -/
theorem finiteJKappaRatio_inv_sub (N : ℕ) (hN : 1 ≤ N) :
    ((N : ℝ) - 6) / (((N : ℝ) + 2) * ((N : ℝ) + 3)) - 1 / (N : ℝ) =
      -(11 * (N : ℝ) + 6) / ((N : ℝ) * ((N : ℝ) + 2) * ((N : ℝ) + 3)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN2 : (N : ℝ) + 2 ≠ 0 := by positivity
  have hN3 : (N : ℝ) + 3 ≠ 0 := by positivity
  field_simp; ring

/-- Exact rational difference between `finiteJKappaRatio N` and `largeJKappaRatio (spinVal N)`. -/
theorem finiteJKappaRatio_sub_largeJKappaRatio (N : ℕ) (hN : 1 ≤ N) :
    finiteJKappaRatio N - largeJKappaRatio (spinVal N) =
      (11 * (N : ℝ) + 6) / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 6)) := by
  rw [finiteJKappaRatio_eq N hN, largeJKappaRatio_spinVal N hN]
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : (N : ℝ) + 1 ≠ 0 := by positivity
  have hN6 : (N : ℝ) + 6 ≠ 0 := by positivity
  field_simp; ring

theorem finiteJKappaRatio_gt_largeJKappaRatio (N : ℕ) (hN : 1 ≤ N) :
    largeJKappaRatio (spinVal N) < finiteJKappaRatio N := by
  have hdiff := finiteJKappaRatio_sub_largeJKappaRatio N hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hpos : 0 < (11 * (N : ℝ) + 6) / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 6)) := by
    positivity
  linarith

/-- Both `largeJKappaRatio (spinVal N)` and `finiteJKappaRatio N` are `1 - 1/(N+1) + O(1/N^2)`. -/
theorem finiteJKappaRatio_sub_isBigO :
    (fun N : ℕ ↦ finiteJKappaRatio N - (1 - 1 / ((N : ℝ) + 1))) =O[atTop]
      (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ) ^ 2) := by
  refine Asymptotics.isBigO_iff.mpr ⟨17, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [← largeJKappaRatio_spinVal N hN, finiteJKappaRatio_sub_largeJKappaRatio N hN]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  calc (11 * (N : ℝ) + 6) / ((N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 6))
      ≤ (17 * (N : ℝ)) / (N : ℝ) ^ 3 :=
        div_le_div₀ (by positivity) (by linarith) (by positivity) (by nlinarith)
    _ = 17 * ((1 : ℝ) / (N : ℝ) ^ 2) := by field_simp [hNpos.ne']

/-- Auxiliary exact fixed-`N` (`1 ≤ N`) $M \to \infty$ limit of the $\hat{J}_z$-matrix elements
of `tsImfKerrPropagator` (cf. `RESUMBIT.tex`, lines 478–488, with auxiliary finite-$N$ factor
`finiteJKappaRatio N`). -/
theorem tendsto_tsImfKerrPropagator_matrix (N : ℕ) (hN : 1 ≤ N) (κ t : ℝ)
    (k' k : Fin (N + 1)) :
    Tendsto (fun M : ℕ ↦ ⟪spinBasis N k', tsImfKerrPropagator N κ t M (spinBasis N k)⟫_ℂ)
      atTop
      (𝓝 (if k' = k then
        Complex.exp (-2 * Complex.I * (κ : ℂ) * ((finiteJKappaRatio N : ℝ)⁻¹ : ℂ) *
            ((spinM N k : ℝ) : ℂ) ^ 2 * (t : ℂ) / ((spinVal N : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ) * ((N : ℂ) / ((N : ℂ) + 3)))
      else 0)) := by
  by_cases hkk : k' = k
  · simp only [hkk, ↓reduceIte]
    have hfac := tendsto_ts_finiteJ_factor N k.val hN (Nat.le_of_lt_succ k.isLt) κ t
    have hlim_eq :
        Complex.exp (-2 * Complex.I * (κ : ℂ) *
            (1 + ((N : ℂ) - 6) / (((N : ℂ) + 2) * ((N : ℂ) + 3))) *
            ((N : ℂ) / 2 - (k.val : ℂ)) ^ 2 * (t : ℂ) / ((N : ℂ) / 2)) *
          Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ) * ((N : ℂ) / ((N : ℂ) + 3))) =
        Complex.exp (-2 * Complex.I * (κ : ℂ) * ((finiteJKappaRatio N : ℝ)⁻¹ : ℂ) *
            ((spinM N k : ℝ) : ℂ) ^ 2 * (t : ℂ) / ((spinVal N : ℝ) : ℂ)) *
          Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ) * ((N : ℂ) / ((N : ℂ) + 3))) := by
      rw [finiteJKappaRatio_apply, Complex.ofReal_inv, inv_inv, spinM_apply, spinVal_apply]
      push_cast; rfl
    rw [hlim_eq] at hfac
    refine hfac.congr fun M ↦ ?_
    rw [tsImfKerrPropagator_matrix N hN κ t M k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      spinM_apply, spinVal_apply]
    congr 1; congr 1
    · congr 1; push_cast; ring
    · rw [mul_div_assoc]
  · simp only [hkk, ↓reduceIte]
    refine tendsto_const_nhds.congr fun M ↦ ?_
    rw [tsImfKerrPropagator_matrix N hN κ t M k' k, ite_eq_right_iff.mpr (fun h ↦ absurd h hkk)]

/-- Each limiting diagonal matrix element of `tsImfKerrPropagator` as $M \to \infty$ has unit
modulus (`‖lim‖ = 1`), restoring unitarity in contrast to single-slice `imfKerrPropagator`. -/
theorem norm_tsImfKerrPropagator_limit_eq_one (N : ℕ) (κ t : ℝ) (k : Fin (N + 1)) :
    ‖Complex.exp (-2 * Complex.I * (κ : ℂ) * ((finiteJKappaRatio N : ℝ)⁻¹ : ℂ) *
          ((spinM N k : ℝ) : ℂ) ^ 2 * (t : ℂ) / ((spinVal N : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ) * ((N : ℂ) / ((N : ℂ) + 3)))‖ = 1 := by
  have h1 :
      -2 * Complex.I * (κ : ℂ) * ((finiteJKappaRatio N : ℝ)⁻¹ : ℂ) *
          ((spinM N k : ℝ) : ℂ) ^ 2 * (t : ℂ) / ((spinVal N : ℝ) : ℂ) =
        (((-2 * κ * (finiteJKappaRatio N)⁻¹ * (spinM N k) ^ 2 * t / spinVal N : ℝ) : ℂ)) *
          Complex.I := by push_cast; ring
  have h2 : Complex.I * (κ : ℂ) * (t : ℂ) * ((N : ℂ) / ((N : ℂ) + 3)) =
      (((κ * t * ((N : ℝ) / ((N : ℝ) + 3)) : ℝ) : ℂ)) * Complex.I := by push_cast; ring
  rw [norm_mul, h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma tendsto_finset_sum_seq {ι E : Type*} [TopologicalSpace E] [AddCommMonoid E]
    [ContinuousAdd E] (s : Finset ι) {f : ι → ℕ → E} {g : ι → E}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Time slicing restores unitarity in the $M \to \infty$ limit: for every `1 ≤ N` and state
`ψ : SpinSpace N`, `‖tsImfKerrPropagator N κ t M ψ‖ → ‖ψ‖` (in contrast to single-slice
`norm_imfKerrPropagator_lt_one` and `imfKerrPropagator_not_isometry`). -/
theorem tendsto_norm_tsImfKerrPropagator (N : ℕ) (hN : 1 ≤ N) (κ t : ℝ) (ψ : SpinSpace N) :
    Tendsto (fun M : ℕ ↦ ‖tsImfKerrPropagator N κ t M ψ‖) atTop (𝓝 ‖ψ‖) := by
  let diagLim : Fin (N + 1) → ℂ := fun k ↦
    Complex.exp (-2 * Complex.I * (κ : ℂ) * ((finiteJKappaRatio N : ℝ)⁻¹ : ℂ) *
        ((spinM N k : ℝ) : ℂ) ^ 2 * (t : ℂ) / ((spinVal N : ℝ) : ℂ)) *
      Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ) * ((N : ℂ) / ((N : ℂ) + 3)))
  let diagM : ℕ → Fin (N + 1) → ℂ := fun M k ↦
    (Complex.exp (-Complex.I * (2 * κ * (t / M) * (spinM N k) ^ 2 / spinVal N)) *
      imfKernel N k (2 * κ * (t / M))) ^ M
  have hdiag : ∀ k : Fin (N + 1), Tendsto (fun M ↦ diagM M k) atTop (𝓝 (diagLim k)) := by
    intro k
    have hmat := tendsto_tsImfKerrPropagator_matrix N hN κ t k k
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)] at hmat
    refine hmat.congr fun M ↦ ?_
    rw [tsImfKerrPropagator_matrix N hN κ t M k k, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h)]
  have hvec : Tendsto (fun M ↦ tsImfKerrPropagator N κ t M ψ) atTop
      (𝓝 (∑ k : Fin (N + 1), (((spinBasis N).repr ψ k * diagLim k) • spinBasis N k))) := by
    have hsum : Tendsto (fun M ↦ ∑ k : Fin (N + 1),
        (((spinBasis N).repr ψ k * diagM M k) • spinBasis N k)) atTop
        (𝓝 (∑ k : Fin (N + 1), (((spinBasis N).repr ψ k * diagLim k) • spinBasis N k))) :=
      tendsto_finset_sum_seq Finset.univ fun k _ ↦
        (tendsto_const_nhds.mul (hdiag k)).smul tendsto_const_nhds
    refine hsum.congr fun M ↦ ?_
    conv_rhs => rw [← (spinBasis N).sum_repr ψ]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, tsImfKerrPropagator_spinBasis N hN κ t M k, smul_smul]
  have hnorm_eq : ‖∑ k : Fin (N + 1), (((spinBasis N).repr ψ k * diagLim k) •
      spinBasis N k)‖ = ‖ψ‖ := by
    let vLim : SpinSpace N :=
      ∑ k : Fin (N + 1), (((spinBasis N).repr ψ k * diagLim k) • spinBasis N k)
    have hvLim_k : ∀ k : Fin (N + 1), vLim k = ψ k * diagLim k := fun k ↦ by
      rw [← inner_spinBasis_left, inner_sum, Finset.sum_eq_single k
        (fun j _ hjk ↦ by
          rw [inner_smul_right, orthonormal_iff_ite.mp (spinBasis N).orthonormal,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hjk.symm), mul_zero])
        (fun hk ↦ absurd (Finset.mem_univ k) hk),
        inner_smul_right, orthonormal_iff_ite.mp (spinBasis N).orthonormal,
        ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, spinBasis_repr]
    have hsq : ‖vLim‖ ^ 2 = ‖ψ‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hvLim_k k, norm_mul, norm_tsImfKerrPropagator_limit_eq_one N κ t k, mul_one]
    exact sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _) |>.mp hsq
  simpa only [hnorm_eq] using hvec.norm

theorem tendsto_norm_tsImfKerrPropagator_spinBasis (N : ℕ) (hN : 1 ≤ N) (κ t : ℝ)
    (k : Fin (N + 1)) :
    Tendsto (fun M : ℕ ↦ ‖tsImfKerrPropagator N κ t M (spinBasis N k)‖) atTop (𝓝 1) := by
  simpa only [(spinBasis N).orthonormal.norm_eq_one] using
    tendsto_norm_tsImfKerrPropagator N hN κ t (spinBasis N k)

/-- Direct contrast with single-slice non-unitarity (`norm_imfKerrPropagator_lt_one`,
`imfKerrPropagator_not_isometry`): for `2 ≤ N` and `κ * t ≠ 0`, a single IMF slice is not an
isometry and strictly shrinks `spinBasis N ⟨1, _⟩`, whereas the `M → ∞` time-sliced limit
restores norm `1`. -/
theorem norm_imfKerrPropagator_lt_one_and_ts_limit_eq_one (N : ℕ) (hN : 2 ≤ N) {κ t : ℝ}
    (hkt : κ * t ≠ 0) :
    ‖imfKerrPropagator N κ t (spinBasis N ⟨1, by omega⟩)‖ < 1 ∧
      ¬ Isometry (imfKerrPropagator N κ t) ∧
      Tendsto (fun M : ℕ ↦ ‖tsImfKerrPropagator N κ t M (spinBasis N ⟨1, by omega⟩)‖)
        atTop (𝓝 1) :=
  ⟨norm_imfKerrPropagator_lt_one N hN hkt, imfKerrPropagator_not_isometry N hN hkt,
    tendsto_norm_tsImfKerrPropagator_spinBasis N (by omega) κ t ⟨1, by omega⟩⟩

/-- Large-$j$ asymptotic limit of the pure-interaction time-sliced matrix element
`e^{-2 i κ (1 + 1/(2j)) m^2 t / j} e^{i κ t}` (`RESUMBIT.tex`, lines 479–488). -/
def tsLargeJLimit (κ t j m : ℝ) : ℂ :=
  Complex.exp (-2 * Complex.I * (κ : ℂ) * (1 + 1 / (2 * (j : ℂ))) *
      (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)) *
    Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ))

theorem tsLargeJLimit_def :
    tsLargeJLimit = fun κ t j m : ℝ ↦
      Complex.exp (-2 * Complex.I * (κ : ℂ) * (1 + 1 / (2 * (j : ℂ))) *
          (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)) *
        Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) := by
  unfold tsLargeJLimit; rfl

@[simp] theorem tsLargeJLimit_apply (κ t j m : ℝ) :
    tsLargeJLimit κ t j m =
      Complex.exp (-2 * Complex.I * (κ : ℂ) * (1 + 1 / (2 * (j : ℂ))) *
          (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)) *
        Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) := by
  rw [tsLargeJLimit_def]

theorem tsLargeJLimit_eq_largeJKappaRatio (κ t j m : ℝ) :
    tsLargeJLimit κ t j m =
      Complex.exp (-2 * Complex.I * (κ : ℂ) * ((largeJKappaRatio j : ℝ)⁻¹ : ℂ) *
          (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)) *
        Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ)) := by
  rw [tsLargeJLimit_apply, largeJKappaRatio_apply, Complex.ofReal_inv, inv_inv]
  push_cast; rfl

/-- Convergence of the large-$j$ time-sliced expression (`RESUMBIT.tex`, lines 478–479) to
`tsLargeJLimit`. -/
theorem tendsto_tsLargeJLimit (κ t j m : ℝ) (hj : j ≠ 0) :
    Tendsto (fun M : ℕ ↦
        Complex.exp (-2 * Complex.I * (κ : ℂ) * (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ)) *
          (1 - 2 * Complex.I * (κ : ℂ) * ((t : ℂ) / (M : ℂ)) *
            (1 - (m : ℂ) ^ 2 / (j : ℂ) ^ 2)) ^ (-(M : ℂ) / 2))
      atTop (𝓝 (tsLargeJLimit κ t j m)) := by
  simpa only [tsLargeJLimit_apply] using tendsto_ts_largeJ_factor κ t j m hj

/-- The large-$j$ time-sliced limit `tsLargeJLimit` has unit modulus (`‖lim‖ = 1`). -/
theorem norm_tsLargeJLimit_eq_one (κ t j m : ℝ) : ‖tsLargeJLimit κ t j m‖ = 1 := by
  rw [tsLargeJLimit_apply, norm_mul]
  have h1 :
      -2 * Complex.I * (κ : ℂ) * (1 + 1 / (2 * (j : ℂ))) *
          (m : ℂ) ^ 2 * (t : ℂ) / (j : ℂ) =
        (((-2 * κ * (1 + 1 / (2 * j)) * m ^ 2 * t / j : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  have h2 : Complex.I * (κ : ℂ) * (t : ℂ) = (((κ * t : ℝ) : ℂ)) * Complex.I := by
    push_cast; ring
  rw [h1, h2, Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-! ### 4. Formalization Note: Missing `t` Factor in `RESUMBIT.tex:487` -/

private lemma cexp_ofReal_mul_I_ne_one {r : ℝ} (hr0 : r ≠ 0) (hr : |r| < 2 * Real.pi) :
    Complex.exp ((r : ℂ) * Complex.I) ≠ 1 := by
  intro h
  rcases Complex.exp_eq_one_iff.mp h with ⟨n, hn⟩
  have hC : (r : ℂ) = (n : ℂ) * (2 * (Real.pi : ℂ)) :=
    mul_right_cancel₀ Complex.I_ne_zero (by
      calc (r : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) := hn
        _ = (n * (2 * Real.pi)) * Complex.I := by ring)
  have hR : r = (n : ℝ) * (2 * Real.pi) := by exact_mod_cast hC
  rcases eq_or_ne n 0 with rfl | hn0
  · rw [Int.cast_zero, zero_mul] at hR; exact hr0 hR
  · have habs : |r| = |(n : ℝ)| * (2 * Real.pi) := by
      rw [hR, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]
    have hn_ge : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn0
    have hpi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
    nlinarith

/-- Formalization note (`RESUMBIT.tex:487`, Section 4; see `README.md ## Formalization Notes`):
the printed right-hand side at `RESUMBIT.tex:487` omits the factor `t` in the first exponential
and disagrees with the true `M → ∞` limit `tsLargeJLimit` both at `κ = 1, j = 1, m = 1, t = 0`
and at nonzero time `t = Real.pi`. -/
theorem ts_largeJ_missing_t_counterexample :
    let printedRHS (κ t j m : ℝ) : ℂ :=
      Complex.exp (-2 * Complex.I * (κ : ℂ) * (1 + 1 / (2 * (j : ℂ))) *
          (m : ℂ) ^ 2 / (j : ℂ)) *
        Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ))
    printedRHS 1 0 1 1 ≠ tsLargeJLimit 1 0 1 1 ∧
      printedRHS 1 Real.pi 1 1 ≠ tsLargeJLimit 1 Real.pi 1 1 := by
  intro printedRHS
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hne1 : Complex.exp (-3 * Complex.I) ≠ 1 := by
    have h := cexp_ofReal_mul_I_ne_one (r := -3) (by norm_num)
      (by rw [abs_neg]; norm_num; linarith)
    simpa only [Complex.ofReal_neg, Complex.ofReal_ofNat] using h
  have hne_neg1 : -Complex.exp (-3 * Complex.I) ≠ 1 := by
    intro h
    have hexp : Complex.exp (-3 * Complex.I) = -1 := by linear_combination -h
    have h1 : Complex.exp ((-(3 + Real.pi) : ℝ) * Complex.I) = 1 := by
      push_cast
      rw [show -(3 + (Real.pi : ℂ)) * Complex.I = -3 * Complex.I + -(Real.pi * Complex.I) by
          ring,
        Complex.exp_add, Complex.exp_neg, hexp, Complex.exp_pi_mul_I]
      norm_num
    exact cexp_ofReal_mul_I_ne_one (r := -(3 + Real.pi)) (by linarith)
      (by rw [abs_neg, abs_of_pos (by linarith)]; linarith) h1
  constructor
  · have hlim : tsLargeJLimit 1 0 1 1 = 1 := by simp [tsLargeJLimit_apply]
    have hpr : printedRHS 1 0 1 1 = Complex.exp (-3 * Complex.I) := by
      simp only [printedRHS, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, mul_one]
      congr 1; ring
    rw [hlim, hpr]; exact hne1
  · have hlim : tsLargeJLimit 1 Real.pi 1 1 = 1 := by
      rw [tsLargeJLimit_apply]; simp only [Complex.ofReal_one]
      have harg : -2 * Complex.I * 1 * (1 + 1 / (2 * 1)) * 1 ^ 2 * (Real.pi : ℂ) / 1 +
            Complex.I * 1 * (Real.pi : ℂ) = ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast; ring
      rw [← Complex.exp_add, harg, Complex.exp_int_mul_two_pi_mul_I]
    have hpr : printedRHS 1 Real.pi 1 1 = -Complex.exp (-3 * Complex.I) := by
      simp only [printedRHS, Complex.ofReal_one]
      rw [show Complex.I * 1 * (Real.pi : ℂ) = Real.pi * Complex.I by ring,
        Complex.exp_pi_mul_I, mul_neg_one]
      congr 2; ring
    rw [hlim, hpr]; exact hne_neg1

/-- Consequently, the `RESUMBIT.tex:478-479` sequence does not converge to the printed
`RESUMBIT.tex:487` RHS at `κ = 1, j = 1, m = 1` for `t = 0` or `t = Real.pi`. -/
theorem ts_largeJ_missing_t_not_tendsto :
    let printedRHS (κ t j m : ℝ) : ℂ :=
      Complex.exp (-2 * Complex.I * (κ : ℂ) * (1 + 1 / (2 * (j : ℂ))) *
          (m : ℂ) ^ 2 / (j : ℂ)) *
        Complex.exp (Complex.I * (κ : ℂ) * (t : ℂ))
    (¬ Tendsto (fun M : ℕ ↦
        Complex.exp (-2 * Complex.I * (1 : ℂ) * (1 : ℂ) ^ 2 * ((0 : ℝ) : ℂ) / (1 : ℂ)) *
          (1 - 2 * Complex.I * (1 : ℂ) * (((0 : ℝ) : ℂ) / (M : ℂ)) *
            (1 - (1 : ℂ) ^ 2 / (1 : ℂ) ^ 2)) ^ (-(M : ℂ) / 2))
        atTop (𝓝 (printedRHS 1 0 1 1))) ∧
      (¬ Tendsto (fun M : ℕ ↦
        Complex.exp (-2 * Complex.I * (1 : ℂ) * (1 : ℂ) ^ 2 * (Real.pi : ℂ) / (1 : ℂ)) *
          (1 - 2 * Complex.I * (1 : ℂ) * ((Real.pi : ℂ) / (M : ℂ)) *
            (1 - (1 : ℂ) ^ 2 / (1 : ℂ) ^ 2)) ^ (-(M : ℂ) / 2))
        atTop (𝓝 (printedRHS 1 Real.pi 1 1))) := by
  intro printedRHS
  rcases ts_largeJ_missing_t_counterexample with ⟨h0, hpi⟩
  refine ⟨fun hlim ↦ h0 ?_, fun hlim ↦ hpi ?_⟩
  · have ht := tendsto_tsLargeJLimit 1 0 1 1 one_ne_zero
    simp only [Complex.ofReal_one, Complex.ofReal_zero] at ht
    exact tendsto_nhds_unique hlim ht
  · have ht := tendsto_tsLargeJLimit 1 Real.pi 1 1 one_ne_zero
    simp only [Complex.ofReal_one] at ht
    exact tendsto_nhds_unique hlim ht

end Papers.arxiv_2606_30276

end
