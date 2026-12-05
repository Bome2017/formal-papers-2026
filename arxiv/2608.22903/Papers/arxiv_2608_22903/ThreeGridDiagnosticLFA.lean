module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shubin Fu, "A Fully Matrix-Free Three-Grid
   Preconditioner for the Time-Harmonic Maxwell Equations at Extreme Scale", arXiv:2608.22903
   (v1), https://arxiv.org/abs/2608.22903v1. Original paper copyright (c) 2026 Shubin Fu, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_22903.TwoCoarseHarmonicLFA

import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Complete Three-Grid Sampled Diagnostic Factor and Bottom-Level GMRES Invariance

This module completes Section 4.4 of Shubin Fu's paper
(`arXiv:2608.22903v1`) under standard Lean axioms, building on `TwoCoarseHarmonicLFA`:

1. **Sampled single-cycle three-grid diagnostic factor (`\label{eq:lfa-complete-cycle-factor}`,
   `sampledThreeGridDiagFactor`)**: Evaluates the relative single-cycle residual
   $\|\bm r - \widehat{\bm A}_h(\bm\theta) \widehat{\mathcal{M}}_h^{-1}(\bm\theta; \bm\vartheta)
   [\bm r]\|_2 / \|\bm r\|_2$ (`threeGridModeRelResidual`) via exact finite maximization
   (`Finset.sup'`) over the midpoint frequency grid `lfaMidpointGrid`
   $\Theta_{n_\theta} \subset [-\pi/4, \pi/4)^3$ and any nonempty finite probe set
   $\mathcal R_{\mathrm{probe}}$, proving nonnegativity, upper-bound dominance, attainment, and
   post-smoothing residual monotonicity.
2. **Exact bottom $3 \times 3$ GMRES solve and $\omega_{4h}$-invariance for $m_{4h} \ge 3$**:
   For the isotropic scalar-diagonal Jacobi symbol `jacobiApproxInvSymbol` on
   $\widehat B_{4h}(4\bm\theta)$ with $\sigma > 0$, $h > 0$, $k_0 \ne 0$, $\tau \in [0, 1]$, and
   either $\nu_{4h} = 1$ ($\omega_{4h} \ne 0$) or $\nu_{4h} = 2$ ($\omega_{4h} \ne 0$ and
   $\omega_{4h} < 2 a_\tau^2$, covering $2 a_{1/2}^2 = 25/18 > 0.8 > 0.4$), the $3 \times 3$
   preconditioner `jacobiApproxInvSymbol` is invertible, so `gmresPrecondSmoother` with
   $m_{4h} \ge 3$ reduces to the exact inverse $\widehat B_{4h}(4\bm\theta)^{-1}$ independently of
   $\omega_{4h}$ and $x_0$ (`gmresPrecondSmoother_bottom_symbol_eq_inv`,
   `threeGridSymbolPreconditioner_indep_omega4h`, `sampledThreeGridDiagFactor_indep_omega4h`).
3. **Joint intended-domain synthesis witness**: Verification on the $16^3 \leftarrow 8^3 \leftarrow
   4^3$ periodic hierarchy ($N = 4$, $\tau = 1/2$, $h = 1$, $k_0 = 2\pi / 8$,
   `benchmarkThreeGridSchedule`), including unitary orthonormality, end-to-end periodic-to-symbol
   preconditioner equality, exact bottom $3 \times 3$ GMRES solve, probe residual dominance, and
   $\omega_{4h}$-invariance.

## Main declarations

- `lfaMidpoint1D`, `lfaMidpointGrid`, `lfaMidpoint1D_mem_Ico`, `threeGridModeResidualNorm`,
  `threeGridModeRelResidual`, `sampledThreeGridDiagFactor`, `sampledThreeGridDiagFactor_nonneg`,
  `threeGridModeRelResidual_le_sampledThreeGridDiagFactor`,
  `threeGridModeResidualNorm_le_sampledThreeGridDiagFactor_mul`,
  `exists_mem_eq_sampledThreeGridDiagFactor`, `threeGridModeResidualNorm_le_postSmooth`
- `isUnit_jacobiApproxInvSymbol_one`, `isUnit_jacobiApproxInvSymbol_two`,
  `gmresPrecondSmoother_bottom_symbol_eq_inv`, `threeGridSymbolPreconditioner_indep_omega4h`,
  `sampledThreeGridDiagFactor_indep_omega4h`
- `exists_threeGridDiagnosticLFA_witness`

## Source correspondence

- `maxwell3g.tex` (`arXiv:2608.22903v1`), Section 4.4
  (`\label{sec:lfa-parameter-guidance}`, lines 968--1065: `\label{eq:lfa-complete-cycle-factor}`,
  exact bottom $3\times 3$ GMRES invariance for $m_{4h} \ge 3$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_22903

open Complex Matrix Electromagnetism
open scoped Matrix InnerProductSpace

/-! ### 1. Midpoint Frequency Grid and Sampled Three-Grid Diagnostic Factor -/

section DiagnosticFactor

/-- One-dimensional LFA midpoint sample points on $[-\pi/4, \pi/4)$:
$t_j = -\pi/4 + (j + 1/2) \cdot (\pi / (2 n_\theta))$. -/
noncomputable def lfaMidpoint1D (n_θ : ℕ) (j : Fin n_θ) : ℝ :=
  -(Real.pi / 4) + ((j.val : ℝ) + 1 / 2) * (Real.pi / (2 * (n_θ : ℝ)))

/-- Three-dimensional midpoint frequency grid $\Theta_{n_\theta} \subset [-\pi/4, \pi/4)^3$
indexed by `Fin n_θ × Fin n_θ × Fin n_θ`. -/
noncomputable def lfaMidpointGrid (n_θ : ℕ) (idx : Fin n_θ × Fin n_θ × Fin n_θ) : Fin 3 → ℝ :=
  ![lfaMidpoint1D n_θ idx.1, lfaMidpoint1D n_θ idx.2.1, lfaMidpoint1D n_θ idx.2.2]

lemma lfaMidpoint1D_mem_Ico {n_θ : ℕ} (hn : 0 < n_θ) (j : Fin n_θ) :
    lfaMidpoint1D n_θ j ∈ Set.Ico (-(Real.pi / 4)) (Real.pi / 4) := by
  have hn_pos : (0 : ℝ) < (n_θ : ℝ) := Nat.cast_pos.mpr hn
  have hj_lt : (j.val : ℝ) + 1 / 2 < (n_θ : ℝ) := by
    have hlt : j.val + 1 ≤ n_θ := j.isLt
    have hcast : (j.val : ℝ) + 1 ≤ (n_θ : ℝ) := by exact_mod_cast hlt
    linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · rw [lfaMidpoint1D]
    have hpos : 0 < ((j.val : ℝ) + 1 / 2) * (Real.pi / (2 * (n_θ : ℝ))) := by positivity
    linarith
  · rw [lfaMidpoint1D]
    have hstep : ((j.val : ℝ) + 1 / 2) * (Real.pi / (2 * (n_θ : ℝ))) < Real.pi / 2 := by
      rw [show ((j.val : ℝ) + 1 / 2) * (Real.pi / (2 * (n_θ : ℝ))) =
          (((j.val : ℝ) + 1 / 2) / (n_θ : ℝ)) * (Real.pi / 2) by ring]
      have hfrac : ((j.val : ℝ) + 1 / 2) / (n_θ : ℝ) < 1 := (div_lt_one hn_pos).mpr hj_lt
      nlinarith
    linarith

/-- Single-frequency three-grid symbol residual norm at $(\bm\theta, \bm r)$:
$\|\bm r - \widehat{\bm A}_h(\bm\theta)\widehat{\mathcal{M}}_h^{-1}(\bm\theta)[\bm r]\|_2$. -/
noncomputable def threeGridModeResidualNorm (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (θ : Fin 3 → ℝ) (r : EuclideanSpace ℂ TwoCoarseEdgeIdx) : ℝ :=
  ‖r - (twoCoarseMaxwellSymbol τ h k₀ 0 θ).toEuclideanLin
    (threeGridSymbolPreconditioner τ h k₀ p θ r)‖

lemma threeGridModeResidualNorm_def (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (θ : Fin 3 → ℝ) (r : EuclideanSpace ℂ TwoCoarseEdgeIdx) :
    threeGridModeResidualNorm τ h k₀ p θ r =
      ‖r - (twoCoarseMaxwellSymbol τ h k₀ 0 θ).toEuclideanLin
        (threeGridSymbolPreconditioner τ h k₀ p θ r)‖ := by rfl

lemma threeGridModeResidualNorm_nonneg (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (θ : Fin 3 → ℝ) (r : EuclideanSpace ℂ TwoCoarseEdgeIdx) :
    0 ≤ threeGridModeResidualNorm τ h k₀ p θ r := norm_nonneg _

/-- Relative single-cycle residual factor at frequency $\bm\theta$ and probe vector $\bm r$:
$\|\bm r - \widehat{\bm A}_h(\bm\theta)\widehat{\mathcal{M}}_h^{-1}(\bm\theta)[\bm r]\|_2 /
\|\bm r\|_2$. -/
noncomputable def threeGridModeRelResidual (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (θ : Fin 3 → ℝ) (r : EuclideanSpace ℂ TwoCoarseEdgeIdx) : ℝ :=
  threeGridModeResidualNorm τ h k₀ p θ r / ‖r‖

lemma threeGridModeRelResidual_def (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (θ : Fin 3 → ℝ) (r : EuclideanSpace ℂ TwoCoarseEdgeIdx) :
    threeGridModeRelResidual τ h k₀ p θ r =
      threeGridModeResidualNorm τ h k₀ p θ r / ‖r‖ := by rfl

lemma threeGridModeRelResidual_nonneg (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (θ : Fin 3 → ℝ) (r : EuclideanSpace ℂ TwoCoarseEdgeIdx) :
    0 ≤ threeGridModeRelResidual τ h k₀ p θ r :=
  div_nonneg (threeGridModeResidualNorm_nonneg τ h k₀ p θ r) (norm_nonneg r)

/-- Sampled three-grid single-cycle worst-case diagnostic factor
$\rho_{\mathrm{3G}}(\bm\vartheta) = \max_{\bm\theta \in \Theta_{n_\theta}}
\max_{\bm r \in \mathcal R_{\mathrm{probe}}}
\|\bm r - \widehat{\bm A}_h(\bm\theta) \widehat{\mathcal{M}}_h^{-1}(\bm\theta; \bm\vartheta)
[\bm r]\|_2 / \|\bm r\|_2$ over the midpoint frequency grid $\Theta_{n_\theta}$ and finite probe
set $\mathcal R_{\mathrm{probe}}$. -/
noncomputable def sampledThreeGridDiagFactor (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (n_θ : ℕ) (hn : 0 < n_θ)
    (probes : Finset (EuclideanSpace ℂ TwoCoarseEdgeIdx)) (hprobes : probes.Nonempty) : ℝ :=
  (Finset.univ : Finset (Fin n_θ × Fin n_θ × Fin n_θ)).sup'
    ⟨(⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    (fun idx ↦ probes.sup' hprobes
      (fun r ↦ threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ idx) r))

/-- Every sampled frequency index and probe vector in `probes` has relative residual bounded by
`sampledThreeGridDiagFactor`. -/
theorem threeGridModeRelResidual_le_sampledThreeGridDiagFactor (τ h k₀ : ℝ)
    (p : ThreeGridSchedule) {n_θ : ℕ} (hn : 0 < n_θ)
    {probes : Finset (EuclideanSpace ℂ TwoCoarseEdgeIdx)} (hprobes : probes.Nonempty)
    (idx : Fin n_θ × Fin n_θ × Fin n_θ) {r : EuclideanSpace ℂ TwoCoarseEdgeIdx}
    (hr : r ∈ probes) :
    threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ idx) r ≤
      sampledThreeGridDiagFactor τ h k₀ p n_θ hn probes hprobes := by
  have h1 : threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ idx) r ≤
      probes.sup' hprobes
        (fun q ↦ threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ idx) q) :=
    Finset.le_sup' (f := fun q ↦
      threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ idx) q) hr
  have h2 : probes.sup' hprobes
        (fun q ↦ threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ idx) q) ≤
      sampledThreeGridDiagFactor τ h k₀ p n_θ hn probes hprobes :=
    Finset.le_sup' (f := fun j ↦ probes.sup' hprobes
      (fun q ↦ threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ j) q)) (Finset.mem_univ idx)
  exact le_trans h1 h2

/-- Nonnegativity of `sampledThreeGridDiagFactor`. -/
theorem sampledThreeGridDiagFactor_nonneg (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    {n_θ : ℕ} (hn : 0 < n_θ)
    {probes : Finset (EuclideanSpace ℂ TwoCoarseEdgeIdx)} (hprobes : probes.Nonempty) :
    0 ≤ sampledThreeGridDiagFactor τ h k₀ p n_θ hn probes hprobes := by
  rcases hprobes with ⟨r₀, hr₀⟩
  let idx₀ : Fin n_θ × Fin n_θ × Fin n_θ := (⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩)
  exact le_trans (threeGridModeRelResidual_nonneg τ h k₀ p (lfaMidpointGrid n_θ idx₀) r₀)
    (threeGridModeRelResidual_le_sampledThreeGridDiagFactor τ h k₀ p hn ⟨r₀, hr₀⟩ idx₀ hr₀)

/-- Norm-dominance form of `sampledThreeGridDiagFactor` for nonzero probe vectors:
$\|\bm r - \widehat{\bm A}_h(\bm\theta) \widehat{\mathcal{M}}_h^{-1}(\bm\theta)[\bm r]\|_2
\le \rho_{\mathrm{3G}} \|\bm r\|_2$. -/
theorem threeGridModeResidualNorm_le_sampledThreeGridDiagFactor_mul (τ h k₀ : ℝ)
    (p : ThreeGridSchedule) {n_θ : ℕ} (hn : 0 < n_θ)
    {probes : Finset (EuclideanSpace ℂ TwoCoarseEdgeIdx)} (hprobes : probes.Nonempty)
    (idx : Fin n_θ × Fin n_θ × Fin n_θ) {r : EuclideanSpace ℂ TwoCoarseEdgeIdx}
    (hr : r ∈ probes) (hr_ne : r ≠ 0) :
    threeGridModeResidualNorm τ h k₀ p (lfaMidpointGrid n_θ idx) r ≤
      sampledThreeGridDiagFactor τ h k₀ p n_θ hn probes hprobes * ‖r‖ := by
  have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr_ne
  exact (div_le_iff₀ hr_pos).mp
    (threeGridModeRelResidual_le_sampledThreeGridDiagFactor τ h k₀ p hn hprobes idx hr)

/-- Exact attainment of `sampledThreeGridDiagFactor` at some midpoint frequency and probe vector. -/
theorem exists_mem_eq_sampledThreeGridDiagFactor (τ h k₀ : ℝ)
    (p : ThreeGridSchedule) {n_θ : ℕ} (hn : 0 < n_θ)
    {probes : Finset (EuclideanSpace ℂ TwoCoarseEdgeIdx)} (hprobes : probes.Nonempty) :
    ∃ (idx : Fin n_θ × Fin n_θ × Fin n_θ), ∃ r ∈ probes,
      threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ idx) r =
        sampledThreeGridDiagFactor τ h k₀ p n_θ hn probes hprobes := by
  obtain ⟨idx, _, hidx⟩ := Finset.exists_mem_eq_sup'
    ⟨(⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩
    (fun j ↦ probes.sup' hprobes
      (fun q ↦ threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ j) q))
  obtain ⟨r, hr, hr_eq⟩ := Finset.exists_mem_eq_sup' hprobes
    (fun q ↦ threeGridModeRelResidual τ h k₀ p (lfaMidpointGrid n_θ idx) q)
  exact ⟨idx, r, hr, (hidx.trans hr_eq).symm⟩

/-- Post-smoothing residual monotonicity: at every frequency $\bm\theta$ and probe vector $\bm r$,
the final three-grid symbol residual norm is bounded by the pre-post-smoothing residual norm. -/
theorem threeGridModeResidualNorm_le_postSmooth (τ h k₀ : ℝ) (p : ThreeGridSchedule)
    (θ : Fin 3 → ℝ) (r : EuclideanSpace ℂ TwoCoarseEdgeIdx) :
    let Ah := twoCoarseMaxwellSymbol τ h k₀ 0 θ
    let Jh := twoCoarseJacobiApproxInvSymbol τ h k₀ 0 p.ω_h p.ν_h θ
    let A2 := harmonicMaxwellSymbol τ (2 * h) k₀ 0 (doubleFreq θ)
    let B2 := harmonicMaxwellSymbol τ (2 * h) k₀ p.σ (doubleFreq θ)
    let J2 := harmonicShiftedJacobiApproxInvSymbol τ (2 * h) k₀ p.σ p.ω_2h p.ν_2h (doubleFreq θ)
    let B4 := edgeMaxwellSymbol τ (4 * h) k₀ p.σ (quadFreq θ)
    let J4 := jacobiApproxInvSymbol τ (4 * h) k₀ p.σ p.ω_4h p.ν_4h (quadFreq θ)
    let Ph := twoCoarseUnitaryProlongation θ
    let P2 := middleUnitaryProlongation θ
    let z_pre := gmresPrecondSmoother Ah Jh p.m_h r 0
    let e_2h := symbolMiddleKrylovCorrection A2 B2 J2 B4 J4 P2 p.m_2h p.m_4h p.m_mid
      (Phᴴ.toEuclideanLin (r - Ah.toEuclideanLin z_pre))
    threeGridModeResidualNorm τ h k₀ p θ r ≤
      ‖r - Ah.toEuclideanLin (z_pre + Ph.toEuclideanLin e_2h)‖ := by
  rw [threeGridModeResidualNorm_def, threeGridSymbolPreconditioner_def]
  exact norm_sub_gmresPrecondSmoother_le _ _ _ _ _

end DiagnosticFactor

/-! ### 2. Exact Bottom $3 \times 3$ GMRES Invariance for $m_{4h} \ge 3$ -/

section BottomGMRESInvariance

/-- Real diagonal entry $q_e(\tau, \bm\varphi)_i$ of the normalized edge-mass symbol $Q_e$. -/
private noncomputable def edgeMassDiagReal (τ : ℝ) (φ : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  ![oneDimMassSymbol τ (φ 1) * oneDimMassSymbol τ (φ 2),
    oneDimMassSymbol τ (φ 0) * oneDimMassSymbol τ (φ 2),
    oneDimMassSymbol τ (φ 0) * oneDimMassSymbol τ (φ 1)] i

private lemma edgeMassDiagReal_pos {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (φ : Fin 3 → ℝ)
    (i : Fin 3) : 0 < edgeMassDiagReal τ φ i := by
  fin_cases i
  · exact mul_pos (oneDimMassSymbol_pos hτ hτ1 (φ 1)) (oneDimMassSymbol_pos hτ hτ1 (φ 2))
  · exact mul_pos (oneDimMassSymbol_pos hτ hτ1 (φ 0)) (oneDimMassSymbol_pos hτ hτ1 (φ 2))
  · exact mul_pos (oneDimMassSymbol_pos hτ hτ1 (φ 0)) (oneDimMassSymbol_pos hτ hτ1 (φ 1))

private lemma oneDimMassSymbol_le_one {τ : ℝ} (hτ1 : τ ≤ 1) (t : ℝ) :
    oneDimMassSymbol τ t ≤ 1 := by
  rw [oneDimMassSymbol_def]
  have hb : 0 ≤ blendCoeffB τ := by simp only [blendCoeffB_def]; linarith
  have hcos : Real.cos t ≤ 1 := Real.cos_le_one t
  have hab : blendCoeffA τ + blendCoeffB τ = 1 := blendCoeffA_add_blendCoeffB τ
  nlinarith

private lemma edgeMassDiagReal_le_one {τ : ℝ} (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (φ : Fin 3 → ℝ)
    (i : Fin 3) : edgeMassDiagReal τ φ i ≤ 1 := by
  fin_cases i
  · change oneDimMassSymbol τ (φ 1) * oneDimMassSymbol τ (φ 2) ≤ 1
    nlinarith [oneDimMassSymbol_le_one hτ1 (φ 1), oneDimMassSymbol_le_one hτ1 (φ 2),
      oneDimMassSymbol_pos hτ hτ1 (φ 2)]
  · change oneDimMassSymbol τ (φ 0) * oneDimMassSymbol τ (φ 2) ≤ 1
    nlinarith [oneDimMassSymbol_le_one hτ1 (φ 0), oneDimMassSymbol_le_one hτ1 (φ 2),
      oneDimMassSymbol_pos hτ hτ1 (φ 2)]
  · change oneDimMassSymbol τ (φ 0) * oneDimMassSymbol τ (φ 1) ≤ 1
    nlinarith [oneDimMassSymbol_le_one hτ1 (φ 0), oneDimMassSymbol_le_one hτ1 (φ 1),
      oneDimMassSymbol_pos hτ hτ1 (φ 1)]

private lemma edgeMassSymbolDiag_diag_eq (τ : ℝ) (φ : Fin 3 → ℝ) (i : Fin 3) :
    edgeMassSymbolDiag τ φ i i = (edgeMassDiagReal τ φ i : ℂ) := by
  fin_cases i <;> simp [edgeMassSymbolDiag_def, edgeMassDiagReal]

private lemma im_quadForm_edgeMaxwellSymbol (τ h k₀ σ : ℝ) (φ : Fin 3 → ℝ) (v : Vec3C) :
    (star v ⬝ᵥ (edgeMaxwellSymbol τ h k₀ σ φ *ᵥ v)).im =
      -(σ * k₀ ^ 2 * h ^ 3 * ∑ i : Fin 3, edgeMassDiagReal τ φ i * Complex.normSq (v i)) := by
  have hC_real : (star v ⬝ᵥ (edgeCurlCurlSymbol τ h φ *ᵥ v)).im = 0 := by
    have hH := isHermitian_edgeCurlCurlSymbol τ h φ
    have hconj : star (star v ⬝ᵥ (edgeCurlCurlSymbol τ h φ *ᵥ v)) =
        star v ⬝ᵥ (edgeCurlCurlSymbol τ h φ *ᵥ v) := by
      calc star (star v ⬝ᵥ (edgeCurlCurlSymbol τ h φ *ᵥ v))
          = star (edgeCurlCurlSymbol τ h φ *ᵥ v) ⬝ᵥ v := by
              simpa [star_star] using (star_dotProduct (edgeCurlCurlSymbol τ h φ *ᵥ v) v).symm
        _ = (star v ᵥ* (edgeCurlCurlSymbol τ h φ)ᴴ) ⬝ᵥ v := by
            rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (edgeCurlCurlSymbol τ h φ *ᵥ v) := by
            rw [hH.eq, Matrix.dotProduct_mulVec]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have hM_eq : star v ⬝ᵥ (edgeMassSymbol τ h φ *ᵥ v) =
      ((h ^ 3 * ∑ i : Fin 3, edgeMassDiagReal τ φ i * Complex.normSq (v i) : ℝ) : ℂ) := by
    have hMe : edgeMassSymbolDiag τ φ = Matrix.diagonal (fun i ↦ (edgeMassDiagReal τ φ i : ℂ)) := by
      ext i j
      by_cases hij : i = j
      · subst hij; rw [edgeMassSymbolDiag_diag_eq, Matrix.diagonal_apply_eq]
      · simp [edgeMassSymbolDiag_def, Matrix.diagonal_apply_ne _ hij]
    rw [edgeMassSymbol_def, hMe, Matrix.smul_mulVec, dotProduct_smul, dotProduct,
      Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
    simp only [Matrix.mulVec_diagonal, smul_eq_mul, Finset.mul_sum, Pi.star_apply,
      Complex.ofReal_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_left_comm (star (v i)), mul_comm (star (v i)), Complex.star_def, Complex.mul_conj]
    push_cast; ring
  rw [edgeMaxwellSymbol_def, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub,
    dotProduct_smul, Complex.sub_im, hC_real, zero_sub, smul_eq_mul, hM_eq,
    ← Complex.ofReal_pow k₀ 2]
  simp only [Complex.mul_im, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.one_re,
    Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

/-- For $\nu = 1$, $\tau > -2$, $h \ne 0$, $k_0 \ne 0$, $\sigma \ne 0$, and $\omega \ne 0$, the
isotropic Jacobi approximate inverse symbol `jacobiApproxInvSymbol τ h k₀ σ ω 1 φ` is invertible. -/
theorem isUnit_jacobiApproxInvSymbol_one {τ h k₀ σ ω : ℝ}
    (hτ : -2 < τ) (hh : h ≠ 0) (hk₀ : k₀ ≠ 0) (hσ : σ ≠ 0) (hω : ω ≠ 0)
    (φ : Fin 3 → ℝ) :
    IsUnit (jacobiApproxInvSymbol τ h k₀ σ ω 1 φ) := by
  rw [jacobiApproxInvSymbol_def, Finset.sum_range_one, pow_zero, Matrix.one_mul,
    Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
  refine pow_ne_zero _ (mul_ne_zero (Complex.ofReal_ne_zero.mpr hω) ?_)
  exact inv_ne_zero (isotropicJacobiDiag_ne_zero hτ hh hk₀ hσ)

/-- **Invertibility of the 2-sweep isotropic Jacobi symbol on $\widehat B_{4h}(\bm\varphi)$**:
whenever $\tau \in (-1/2, 1]$, $h > 0$, $k_0 \ne 0$, $\sigma > 0$, $\omega \ne 0$, and
$\omega < 2 a_\tau^2$ (for $\tau = 1/2$, $2 a_\tau^2 = 25/18 > 0.8 > 0.4$), the $3 \times 3$ matrix
`jacobiApproxInvSymbol τ h k₀ σ ω 2 φ` is invertible. -/
theorem isUnit_jacobiApproxInvSymbol_two {τ h k₀ σ ω : ℝ}
    (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 < h) (hk₀ : k₀ ≠ 0) (hσ : 0 < σ)
    (hω0 : ω ≠ 0) (hω_ub : ω < 2 * blendCoeffA τ ^ 2) (φ : Fin 3 → ℝ) :
    IsUnit (jacobiApproxInvSymbol τ h k₀ σ ω 2 φ) := by
  set B := edgeMaxwellSymbol τ h k₀ σ φ
  set d := isotropicJacobiDiag τ h k₀ σ
  have hd_ne : d ≠ 0 := isotropicJacobiDiag_ne_zero (by linarith) hh.ne' hk₀ hσ.ne'
  set c : ℂ := (ω : ℂ) * d⁻¹
  have hc_ne : c ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hω0) (inv_ne_zero hd_ne)
  have hfac : jacobiApproxInvSymbol τ h k₀ σ ω 2 φ =
      (d⁻¹ • ((2 : ℂ) • (d • (1 : Mat3C)) - (ω : ℂ) • B)) * (c • (1 : Mat3C)) := by
    rw [jacobiApproxInvSymbol_def, Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one,
      Matrix.one_mul, jacobiSweepSymbol_def]
    have h1 : (1 : Mat3C) * (c • (1 : Mat3C)) + (1 - c • B) * (c • (1 : Mat3C)) =
        ((2 : ℂ) • (1 : Mat3C) - c • B) * (c • (1 : Mat3C)) := by
      rw [← Matrix.add_mul]
      congr 1; ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    have h2 : (2 : ℂ) • (1 : Mat3C) - c • B =
        d⁻¹ • ((2 : ℂ) • (d • (1 : Mat3C)) - (ω : ℂ) • B) := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, c]
      linear_combination (2 : ℂ) * (1 : Mat3C) i j * (inv_mul_cancel₀ hd_ne).symm
    calc c • (1 : Mat3C) + (1 - c • B) * (c • (1 : Mat3C))
        = (1 : Mat3C) * (c • (1 : Mat3C)) + (1 - c • B) * (c • (1 : Mat3C)) := by
            rw [Matrix.one_mul]
      _ = ((2 : ℂ) • (1 : Mat3C) - c • B) * (c • (1 : Mat3C)) := h1
      _ = (d⁻¹ • ((2 : ℂ) • (d • (1 : Mat3C)) - (ω : ℂ) • B)) * (c • (1 : Mat3C)) := by
            rw [h2]
  have hM_unit : IsUnit ((2 : ℂ) • (d • (1 : Mat3C)) - (ω : ℂ) • B) := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hdet
    obtain ⟨v, hv_ne, hv_ker⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    have hq0 : (star v ⬝ᵥ (((2 : ℂ) • (d • (1 : Mat3C)) - (ω : ℂ) • B) *ᵥ v)).im = 0 := by
      rw [hv_ker, dotProduct_zero, Complex.zero_im]
    have hv_sum : star v ⬝ᵥ v = ((∑ i : Fin 3, Complex.normSq (v i) : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Pi.star_apply, mul_comm, Complex.star_def, Complex.mul_conj]
    have hd_im : ((2 : ℂ) * (d * (star v ⬝ᵥ v))).im =
        -(2 * σ * k₀ ^ 2 * h ^ 3 * blendCoeffA τ ^ 2 * ∑ i : Fin 3, Complex.normSq (v i)) := by
      rw [hv_sum, ← mul_assoc]
      have h2 : ((2 : ℂ) * d * ((∑ i : Fin 3, Complex.normSq (v i) : ℝ) : ℂ)).im =
          2 * d.im * ∑ i : Fin 3, Complex.normSq (v i) := by
        simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat]
        ring
      rw [h2, isotropicJacobiDiag_im]
      ring
    have hq_im : (star v ⬝ᵥ (((2 : ℂ) • (d • (1 : Mat3C)) - (ω : ℂ) • B) *ᵥ v)).im =
        -(σ * k₀ ^ 2 * h ^ 3 *
          ∑ i : Fin 3, (2 * blendCoeffA τ ^ 2 - ω * edgeMassDiagReal τ φ i) *
            Complex.normSq (v i)) := by
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, dotProduct_smul, dotProduct_smul,
        Complex.sub_im, smul_eq_mul, smul_eq_mul, smul_eq_mul, hd_im]
      have hωB : ((ω : ℂ) * (star v ⬝ᵥ (B *ᵥ v))).im = ω * (star v ⬝ᵥ (B *ᵥ v)).im := by
        simp [Complex.mul_im]
      rw [hωB, im_quadForm_edgeMaxwellSymbol, Finset.mul_sum, Finset.mul_sum]
      have hsub_sum :
          -(2 * σ * k₀ ^ 2 * h ^ 3 * blendCoeffA τ ^ 2 * ∑ i : Fin 3, Complex.normSq (v i)) -
            ω * -(σ * k₀ ^ 2 * h ^ 3 *
              ∑ i : Fin 3, edgeMassDiagReal τ φ i * Complex.normSq (v i)) =
          -(σ * k₀ ^ 2 * h ^ 3 *
            ((2 * blendCoeffA τ ^ 2) * ∑ i : Fin 3, Complex.normSq (v i) -
              ω * ∑ i : Fin 3, edgeMassDiagReal τ φ i * Complex.normSq (v i))) := by ring
      rw [← Finset.mul_sum, ← Finset.mul_sum, hsub_sum]
      congr 2
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hcoeff_pos : ∀ i : Fin 3, 0 < 2 * blendCoeffA τ ^ 2 - ω * edgeMassDiagReal τ φ i := by
      intro i
      have hq_pos := edgeMassDiagReal_pos hτ hτ1 φ i
      have hq_le := edgeMassDiagReal_le_one hτ hτ1 φ i
      by_cases hω_pos : 0 ≤ ω
      · have hle : ω * edgeMassDiagReal τ φ i ≤ ω :=
          mul_le_of_le_one_right hω_pos hq_le
        linarith
      · push Not at hω_pos
        have ha_pos : 0 < blendCoeffA τ := by simp only [blendCoeffA_def]; linarith
        have ha2_pos : 0 < blendCoeffA τ ^ 2 := sq_pos_of_pos ha_pos
        nlinarith [mul_neg_of_neg_of_pos hω_pos hq_pos]
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin 3, v i₀ ≠ 0 := by
      by_contra hall; push Not at hall; exact hv_ne (funext hall)
    have hsum_pos : 0 < ∑ i : Fin 3,
        (2 * blendCoeffA τ ^ 2 - ω * edgeMassDiagReal τ φ i) * Complex.normSq (v i) :=
      Finset.sum_pos' (fun i _ ↦ mul_nonneg (hcoeff_pos i).le (Complex.normSq_nonneg _))
        ⟨i₀, Finset.mem_univ _, mul_pos (hcoeff_pos i₀) (Complex.normSq_pos.mpr hi₀)⟩
    have hk2 : 0 < k₀ ^ 2 := sq_pos_of_ne_zero hk₀
    have hh3 : 0 < h ^ 3 := pow_pos hh 3
    have hneg : (star v ⬝ᵥ (((2 : ℂ) • (d • (1 : Mat3C)) - (ω : ℂ) • B) *ᵥ v)).im < 0 := by
      rw [hq_im]
      nlinarith [mul_pos (mul_pos (mul_pos hσ hk2) hh3) hsum_pos]
    linarith
  have hdM_unit : IsUnit (d⁻¹ • ((2 : ℂ) • (d • (1 : Mat3C)) - (ω : ℂ) • B)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hd_ne))
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hM_unit))
  have hc_unit : IsUnit (c • (1 : Mat3C)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
    exact pow_ne_zero _ hc_ne
  rw [hfac]
  exact hdM_unit.mul hc_unit

/-- **Exact bottom $3 \times 3$ GMRES solve for $m_{4h} \ge 3$**:
whenever $\tau \in (-1/2, 1]$, $h > 0$, $k_0 \ne 0$, $\sigma > 0$, $3 \le m_{4h}$, and either
$\nu_{4h} = 1$ ($\omega_{4h} \ne 0$) or $\nu_{4h} = 2$ ($\omega_{4h} \ne 0$ and
$\omega_{4h} < 2 a_\tau^2$), the coarsest-level $3 \times 3$ GMRES--Jacobi symbol smoother
`gmresPrecondSmoother` equals the exact inverse $\widehat B_{4h}(4\bm\theta)^{-1}$ for every
right-hand side and initial guess, independently of $\omega_{4h}$. -/
theorem gmresPrecondSmoother_bottom_symbol_eq_inv {τ h k₀ σ ω : ℝ} {ν m : ℕ}
    (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 < h) (hk₀ : k₀ ≠ 0) (hσ : 0 < σ)
    (hω0 : ω ≠ 0) (hν : ν = 1 ∨ (ν = 2 ∧ ω < 2 * blendCoeffA τ ^ 2)) (hm : 3 ≤ m)
    (φ : Fin 3 → ℝ) (g x₀ : EuclideanSpace ℂ (Fin 3)) :
    gmresPrecondSmoother (edgeMaxwellSymbol τ h k₀ σ φ)
        (jacobiApproxInvSymbol τ h k₀ σ ω ν φ) m g x₀ =
      (edgeMaxwellSymbol τ h k₀ σ φ)⁻¹.toEuclideanLin g := by
  have hB : IsUnit (edgeMaxwellSymbol τ h k₀ σ φ) :=
    isUnit_edgeMaxwellSymbol_of_shift_pos hτ hτ1 hh hk₀ hσ.ne' φ
  have hJ : IsUnit (jacobiApproxInvSymbol τ h k₀ σ ω ν φ) := by
    rcases hν with rfl | ⟨rfl, hω2⟩
    · exact isUnit_jacobiApproxInvSymbol_one (by linarith) hh.ne' hk₀ hσ.ne' hω0 φ
    · exact isUnit_jacobiApproxInvSymbol_two hτ hτ1 hh hk₀ hσ hω0 hω2 φ
  exact gmresPrecondSmoother_eq_inv_of_card_le hB hJ g x₀ (by simpa using hm)

/-- **Exact $\omega_{4h}$-invariance of the complete three-grid symbol preconditioner**:
for any two schedules `p₁, p₂` differing only in `ω_4h` (both nonzero, and $< 2 a_\tau^2$ if
`ν_4h = 2`) with `3 ≤ p₁.m_4h` and `0 < p₁.σ`, the complete 192-dimensional symbol preconditioner
`threeGridSymbolPreconditioner` is identical. -/
theorem threeGridSymbolPreconditioner_indep_omega4h {τ h k₀ : ℝ}
    (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 < h) (hk₀ : k₀ ≠ 0)
    (p₁ p₂ : ThreeGridSchedule)
    (hσ : 0 < p₁.σ) (hσ_eq : p₁.σ = p₂.σ) (hωh : p₁.ω_h = p₂.ω_h) (hω2 : p₁.ω_2h = p₂.ω_2h)
    (hmh : p₁.m_h = p₂.m_h) (hνh : p₁.ν_h = p₂.ν_h) (hmmid : p₁.m_mid = p₂.m_mid)
    (hm2 : p₁.m_2h = p₂.m_2h) (hν2 : p₁.ν_2h = p₂.ν_2h) (hm4 : p₁.m_4h = p₂.m_4h)
    (hν4 : p₁.ν_4h = p₂.ν_4h) (hm4_ge : 3 ≤ p₁.m_4h)
    (hω4_1 : p₁.ω_4h ≠ 0) (hω4_2 : p₂.ω_4h ≠ 0)
    (hν4_ok : p₁.ν_4h = 1 ∨
      (p₁.ν_4h = 2 ∧ p₁.ω_4h < 2 * blendCoeffA τ ^ 2 ∧ p₂.ω_4h < 2 * blendCoeffA τ ^ 2))
    (θ : Fin 3 → ℝ) (w : EuclideanSpace ℂ TwoCoarseEdgeIdx) :
    threeGridSymbolPreconditioner τ h k₀ p₁ θ w =
      threeGridSymbolPreconditioner τ h k₀ p₂ θ w := by
  have hbot : ∀ q : EuclideanSpace ℂ (Fin 3),
      gmresPrecondSmoother
          (edgeMaxwellSymbol τ (4 * h) k₀ p₁.σ (quadFreq θ))
          (jacobiApproxInvSymbol τ (4 * h) k₀ p₁.σ p₁.ω_4h p₁.ν_4h (quadFreq θ))
          p₁.m_4h q 0 =
        gmresPrecondSmoother
          (edgeMaxwellSymbol τ (4 * h) k₀ p₁.σ (quadFreq θ))
          (jacobiApproxInvSymbol τ (4 * h) k₀ p₁.σ p₂.ω_4h p₁.ν_4h (quadFreq θ))
          p₁.m_4h q 0 := fun q ↦ by
    have h4h : 0 < 4 * h := by linarith
    have h1 : p₁.ν_4h = 1 ∨ (p₁.ν_4h = 2 ∧ p₁.ω_4h < 2 * blendCoeffA τ ^ 2) :=
      hν4_ok.imp id fun ⟨h2, hlt1, _⟩ ↦ ⟨h2, hlt1⟩
    have h2 : p₁.ν_4h = 1 ∨ (p₁.ν_4h = 2 ∧ p₂.ω_4h < 2 * blendCoeffA τ ^ 2) :=
      hν4_ok.imp id fun ⟨h2, _, hlt2⟩ ↦ ⟨h2, hlt2⟩
    rw [gmresPrecondSmoother_bottom_symbol_eq_inv hτ hτ1 h4h hk₀ hσ hω4_1 h1 hm4_ge,
      gmresPrecondSmoother_bottom_symbol_eq_inv hτ hτ1 h4h hk₀ hσ hω4_2 h2 hm4_ge]
  have hV : symbolShiftedVCycle
        (harmonicMaxwellSymbol τ (2 * h) k₀ p₁.σ (doubleFreq θ))
        (harmonicShiftedJacobiApproxInvSymbol τ (2 * h) k₀ p₁.σ p₁.ω_2h p₁.ν_2h (doubleFreq θ))
        (edgeMaxwellSymbol τ (4 * h) k₀ p₁.σ (quadFreq θ))
        (jacobiApproxInvSymbol τ (4 * h) k₀ p₁.σ p₁.ω_4h p₁.ν_4h (quadFreq θ))
        (middleUnitaryProlongation θ) p₁.m_2h p₁.m_4h =
      symbolShiftedVCycle
        (harmonicMaxwellSymbol τ (2 * h) k₀ p₂.σ (doubleFreq θ))
        (harmonicShiftedJacobiApproxInvSymbol τ (2 * h) k₀ p₂.σ p₂.ω_2h p₂.ν_2h (doubleFreq θ))
        (edgeMaxwellSymbol τ (4 * h) k₀ p₂.σ (quadFreq θ))
        (jacobiApproxInvSymbol τ (4 * h) k₀ p₂.σ p₂.ω_4h p₂.ν_4h (quadFreq θ))
        (middleUnitaryProlongation θ) p₂.m_2h p₂.m_4h := by
    funext q
    rw [symbolShiftedVCycle_def, symbolShiftedVCycle_def,
      ← hσ_eq, ← hω2, ← hν2, ← hm2, ← hν4, ← hm4]
    dsimp only
    rw [hbot]
  rw [threeGridSymbolPreconditioner_def, threeGridSymbolPreconditioner_def]
  dsimp only
  rw [symbolMiddleKrylovCorrection_def, symbolMiddleKrylovCorrection_def, hV,
    ← hωh, ← hνh, ← hmh, ← hmmid]

/-- Corollary: `sampledThreeGridDiagFactor` is strictly independent of $\omega_{4h}$ across
$(0, 2 a_\tau^2)$ when $m_{4h} \ge 3$ and $\nu_{4h} \in \{1, 2\}$. -/
theorem sampledThreeGridDiagFactor_indep_omega4h {τ h k₀ : ℝ}
    (hτ : -1 / 2 < τ) (hτ1 : τ ≤ 1) (hh : 0 < h) (hk₀ : k₀ ≠ 0)
    (p₁ p₂ : ThreeGridSchedule)
    (hσ : 0 < p₁.σ) (hσ_eq : p₁.σ = p₂.σ) (hωh : p₁.ω_h = p₂.ω_h) (hω2 : p₁.ω_2h = p₂.ω_2h)
    (hmh : p₁.m_h = p₂.m_h) (hνh : p₁.ν_h = p₂.ν_h) (hmmid : p₁.m_mid = p₂.m_mid)
    (hm2 : p₁.m_2h = p₂.m_2h) (hν2 : p₁.ν_2h = p₂.ν_2h) (hm4 : p₁.m_4h = p₂.m_4h)
    (hν4 : p₁.ν_4h = p₂.ν_4h) (hm4_ge : 3 ≤ p₁.m_4h)
    (hω4_1 : p₁.ω_4h ≠ 0) (hω4_2 : p₂.ω_4h ≠ 0)
    (hν4_ok : p₁.ν_4h = 1 ∨
      (p₁.ν_4h = 2 ∧ p₁.ω_4h < 2 * blendCoeffA τ ^ 2 ∧ p₂.ω_4h < 2 * blendCoeffA τ ^ 2))
    {n_θ : ℕ} (hn : 0 < n_θ)
    {probes : Finset (EuclideanSpace ℂ TwoCoarseEdgeIdx)} (hprobes : probes.Nonempty) :
    sampledThreeGridDiagFactor τ h k₀ p₁ n_θ hn probes hprobes =
      sampledThreeGridDiagFactor τ h k₀ p₂ n_θ hn probes hprobes := by
  unfold sampledThreeGridDiagFactor threeGridModeRelResidual threeGridModeResidualNorm
  refine Finset.sup'_congr ⟨(⟨0, hn⟩, ⟨0, hn⟩, ⟨0, hn⟩), Finset.mem_univ _⟩ rfl fun idx _ ↦ ?_
  refine Finset.sup'_congr hprobes rfl fun r _ ↦ ?_
  rw [threeGridSymbolPreconditioner_indep_omega4h hτ hτ1 hh hk₀ p₁ p₂ hσ hσ_eq hωh hω2 hmh hνh
    hmmid hm2 hν2 hm4 hν4 hm4_ge hω4_1 hω4_2 hν4_ok]

end BottomGMRESInvariance

/-! ### 3. Concrete Intended-Domain Synthesis Witness ($16^3 \leftarrow 8^3 \leftarrow 4^3$) -/

section NonVacuity

/-- Joint intended-domain witness on the $16^3 \leftarrow 8^3 \leftarrow 4^3$ periodic hierarchy
(`N = 4`, $\tau = 1/2$, $h = 1$, $k_0 = 2\pi / 8$, `benchmarkThreeGridSchedule`):
1. Unitary orthonormality $U_h^* U_h = I_{192}$, $U_{2h}^* U_{2h} = I_{24}$, and
   $U_{4h}^* U_{4h} = I_3$.
2. Exact end-to-end periodic-to-symbol equivalence of `threeGridPreconditioner` and
   `threeGridSymbolPreconditioner` on $\bm\theta = (\pi/8, 0, 0)$ ($4\bm\theta = (\pi/2, 0, 0)$).
3. Exact bottom $3 \times 3$ GMRES--Jacobi solve at the benchmark parameters
   ($\sigma = 0.4$, $\omega_{4h} = 0.4$, $\nu_{4h} = 2$, $m_{4h} = 10 \ge 3$), probe residual
   dominance, and invariance of `sampledThreeGridDiagFactor` under changing $\omega_{4h}$ from
   $0.4$ to $0.8$. -/
theorem exists_threeGridDiagnosticLFA_witness :
    let θ : Fin 3 → ℝ := ![Real.pi / 8, 0, 0]
    let k₀ : ℝ := 2 * Real.pi / 8
    let p₁ : ThreeGridSchedule :=
      { σ := 0.4, ω_h := 0.55, ω_2h := 0.55, ω_4h := 0.4,
        m_h := 4, ν_h := 2, m_mid := 4, m_2h := 4, ν_2h := 2, m_4h := 10, ν_4h := 2 }
    let p₂ : ThreeGridSchedule := { p₁ with ω_4h := 0.8 }
    let r₀ : EuclideanSpace ℂ TwoCoarseEdgeIdx :=
      EuclideanSpace.single ((0, 0, 0), (0, 0, 0), 0) 1
    let probes : Finset (EuclideanSpace ℂ TwoCoarseEdgeIdx) := {r₀}
    let U_h := unitaryFineBasisMat 4 4 4 θ
    Fintype.card TwoCoarseEdgeIdx = 192 ∧
      U_hᴴ * U_h = 1 ∧
      (unitaryMidBasisMat 4 4 4 θ)ᴴ * unitaryMidBasisMat 4 4 4 θ = 1 ∧
      (unitaryCoarseBasisMat 4 4 4 θ)ᴴ * unitaryCoarseBasisMat 4 4 4 θ = 1 ∧
      threeGridPreconditioner
          (periodicPhysicalMatrix 16 16 16 (1 / 2) 1 k₀)
          (periodicPhysicalMatrix 8 8 8 (1 / 2) 2 k₀)
          (periodicShiftedMatrix 8 8 8 (1 / 2) 2 k₀ p₁.σ)
          (periodicShiftedMatrix 4 4 4 (1 / 2) 4 k₀ p₁.σ)
          (midToFineProlongation 4 4 4)
          (coarseToMidProlongation 4 4 4)
          p₁ (U_h.toEuclideanLin r₀) =
        U_h.toEuclideanLin (threeGridSymbolPreconditioner (1 / 2) 1 k₀ p₁ θ r₀) ∧
      (∀ g : EuclideanSpace ℂ (Fin 3),
        gmresPrecondSmoother (edgeMaxwellSymbol (1 / 2) 4 k₀ p₁.σ (quadFreq θ))
            (jacobiApproxInvSymbol (1 / 2) 4 k₀ p₁.σ p₁.ω_4h p₁.ν_4h (quadFreq θ))
            p₁.m_4h g 0 =
          (edgeMaxwellSymbol (1 / 2) 4 k₀ p₁.σ (quadFreq θ))⁻¹.toEuclideanLin g) ∧
      threeGridModeResidualNorm (1 / 2) 1 k₀ p₁ (lfaMidpointGrid 4 (0, 0, 0)) r₀ ≤
        sampledThreeGridDiagFactor (1 / 2) 1 k₀ p₁ 4 (by decide) probes
          (Finset.singleton_nonempty r₀) * ‖r₀‖ ∧
      sampledThreeGridDiagFactor (1 / 2) 1 k₀ p₁ 4 (by decide) probes
          (Finset.singleton_nonempty r₀) =
        sampledThreeGridDiagFactor (1 / 2) 1 k₀ p₂ 4 (by decide) probes
          (Finset.singleton_nonempty r₀) := by
  let θ : Fin 3 → ℝ := ![Real.pi / 8, 0, 0]
  let k₀ : ℝ := 2 * Real.pi / 8
  let p₁ : ThreeGridSchedule :=
    { σ := 0.4, ω_h := 0.55, ω_2h := 0.55, ω_4h := 0.4,
      m_h := 4, ν_h := 2, m_mid := 4, m_2h := 4, ν_2h := 2, m_4h := 10, ν_4h := 2 }
  let p₂ : ThreeGridSchedule := { p₁ with ω_4h := 0.8 }
  let r₀ : EuclideanSpace ℂ TwoCoarseEdgeIdx :=
    EuclideanSpace.single ((0, 0, 0), (0, 0, 0), 0) 1
  let probes : Finset (EuclideanSpace ℂ TwoCoarseEdgeIdx) := {r₀}
  have hθ_fn : quadFreq θ = fun k ↦ match k with
      | 0 => 2 * Real.pi * ((1 : ℤ) : ℝ) / ((4 : ℕ) : ℝ)
      | 1 => 2 * Real.pi * ((0 : ℤ) : ℝ) / ((4 : ℕ) : ℝ)
      | 2 => 2 * Real.pi * ((0 : ℤ) : ℝ) / ((4 : ℕ) : ℝ) := by
    ext k; fin_cases k <;> simp [quadFreq_def, θ]; ring
  have hθ_grid : IsPeriodicGridFreq 4 4 4 (quadFreq θ) := by
    rw [hθ_fn]; exact isPeriodicGridFreq_of_int_mul 1 0 0
  have hτ : (-1 / 2 : ℝ) < 1 / 2 := by norm_num
  have hτ1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  have hτ_icc : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hk₀ : k₀ ≠ 0 := by positivity
  have hσ : 0 < p₁.σ := by norm_num [p₁]
  have hω1 : p₁.ω_4h ≠ 0 := by norm_num [p₁]
  have hω2 : p₂.ω_4h ≠ 0 := by norm_num [p₂]
  have ha_ub1 : p₁.ω_4h < 2 * blendCoeffA (1 / 2) ^ 2 := by
    rw [blendCoeffA_half]; norm_num [p₁]
  have ha_ub2 : p₂.ω_4h < 2 * blendCoeffA (1 / 2) ^ 2 := by
    rw [blendCoeffA_half]; norm_num [p₂]
  have hν_ok : p₁.ν_4h = 1 ∨
      (p₁.ν_4h = 2 ∧ p₁.ω_4h < 2 * blendCoeffA (1 / 2) ^ 2 ∧
        p₂.ω_4h < 2 * blendCoeffA (1 / 2) ^ 2) :=
    Or.inr ⟨rfl, ha_ub1, ha_ub2⟩
  have hr₀_ne : r₀ ≠ 0 := by
    intro h0
    have h1 := congrArg (fun v : EuclideanSpace ℂ TwoCoarseEdgeIdx ↦
      v.ofLp ((0, 0, 0), (0, 0, 0), 0)) h0
    simp [r₀] at h1
  have hper := threeGridPreconditioner_periodic_eq_symbol
    (N₁ := 4) (N₂ := 4) (N₃ := 4) (by decide) (by decide) (by decide)
    hτ_icc (by norm_num : (0 : ℝ) < 1) k₀ p₁ hθ_grid r₀
  refine ⟨card_twoCoarseEdgeIdx,
    unitaryFineBasisMat_conjTranspose_mul 4 4 4 θ,
    unitaryMidBasisMat_conjTranspose_mul 4 4 4 θ,
    unitaryCoarseBasisMat_conjTranspose_mul 4 4 4 θ,
    by simpa [one_mul] using hper,
    fun g ↦ gmresPrecondSmoother_bottom_symbol_eq_inv hτ hτ1 (by norm_num) hk₀ hσ hω1
      (Or.inr ⟨rfl, ha_ub1⟩) (by decide : 3 ≤ p₁.m_4h) (quadFreq θ) g 0,
    threeGridModeResidualNorm_le_sampledThreeGridDiagFactor_mul (1 / 2) 1 k₀ p₁
      (by decide) (Finset.singleton_nonempty r₀) (0, 0, 0) (Finset.mem_singleton_self r₀) hr₀_ne,
    sampledThreeGridDiagFactor_indep_omega4h hτ hτ1 (by norm_num) hk₀ p₁ p₂ hσ rfl rfl rfl rfl rfl
      rfl rfl rfl rfl rfl (by decide) hω1 hω2 hν_ok (by decide) (Finset.singleton_nonempty r₀)⟩

end NonVacuity

end Papers.arxiv_2608_22903
