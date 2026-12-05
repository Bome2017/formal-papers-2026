module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Wu, Tomás Arias, "Vacuum Wannier
   Functions for First-Principles Scattering and Photoemission", arXiv:2603.14105 (v1),
   https://arxiv.org/abs/2603.14105v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Analytic 1D Souza--Marzari--Vanderbilt Vacuum Disentanglement

Formalizes the analytic one-dimensional empty-lattice disentanglement theory of Wu and Arias
(`arXiv:2603.14105v1`, Main Text & End Matter):

1. **Entangled projector discontinuity**: On the plane-wave Hilbert space $\ell^2(\mathbb{Z},
   \mathbb{C})$ spanned by $|m G_0\rangle$ ($G_0 = 2\pi / a$, $N = 2M \ge 2$), the lowest-$N$
   empty-lattice projector $P_{\mathrm{ent}}(k)$ switches its $N$-th band between $|M G_0\rangle$
   ($k < 0$) and $|-M G_0\rangle$ ($k > 0$), creating a jump discontinuity at $k = 0$ that makes
   $\Omega_I$ diverge.
2. **Two-state smooth mixing & Euler--Lagrange optimality**: Parameterizing the supplemental band
   across $[-k_0, k_0]$ ($0 < k_0 \le \pi / a$) by
   $|u_N(k)\rangle = \cos\theta(k)\,|M G_0\rangle + \sin\theta(k)\,|-M G_0\rangle$ with
   $\theta(-k_0) = 0$ and $\theta(k_0) = \pi/2$, the gauge-invariant spread reduces to
   $\Omega_I[\theta] = \frac{a}{2\pi} \int_{-k_0}^{k_0} (\theta'(k))^2\,dk$ and the
   stationarity commutator evaluates to
   $[\partial_k^2 P_\theta(k), P_\theta(k)] = \theta''(k)\bigl(|-M G_0\rangle\langle M G_0| -
   |M G_0\rangle\langle -M G_0|\bigr)$. Thus stationarity holds iff $\theta''(k) = 0$, uniquely
   selecting the linear interpolation $\theta(k) = \frac{\pi}{4k_0}(k + k_0)$, which globally
   minimizes $\Omega_I[\theta]$ at $\frac{a\pi}{16 k_0}$.
3. **Exact 1D disentangled Wannier function and finite variance**: Fourier transforming the
   disentangled band produces the closed-form real-space Wannier function $W(x)$ (Eq.
   `eqn:exact 1d`), which is continuous across its removable singularities $x = 0, \pm
   \frac{\pi}{4k_0}$, decays as $O(1/x^2)$, and has finite second moment
   $\int_{\mathbb{R}} x^2 |W(x)|^2\,dx < \infty$.

## Main declarations

- `PlaneWaveSpace`: the separable plane-wave Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$.
- `planeWaveBasis` & `rankOneProj`: normalized plane-wave basis vectors $|m G_0\rangle$ and
  rank-1 orthogonal projectors.
- `entangledProjector` & `entangledProjector_discontinuous_at_zero`: jump discontinuity of the
  un-disentangled $N$-band projector at $k = 0$ (`submission.tex:197-200`).
- `supplementalBandState` & `disentangledProjector`: smooth two-state mixing ansatz (Eq. (8),
  `eq:mix`).
- `spreadOmegaI1D`, `commutator_secondDeriv_projector`,
  `optimal_mixing_unique_of_stationary`, & `optimal_mixing_global_min`: Euler--Lagrange
  commutator (Eqs. (9)--(10)) and uniqueness/global optimality of linear interpolation
  $\theta(k) = \frac{\pi}{4k_0}(k + k_0)$ (Eq. (11)).
- `disentangledWannier1D`, `disentangledWannier1D_eq_formula`,
  `disentangledWannier1D_continuous`, `disentangledWannier1D_decay_bound`, &
  `disentangledWannier1D_finite_second_moment`: closed-form 1D disentangled Wannier function
  (Eq. `eqn:exact 1d`), continuity, $O(1/x^2)$ decay, and finite variance.

## Source correspondence

- `submission.tex:57-61` (Eq. `eq:Omega_I`, gauge-invariant spread functional $\Omega_I$).
- `submission.tex:195-219` (unnumbered $P(k)$ display at `submission.tex:197-200`, Eq. (8)
  (`eq:mix`), and Eqs. (9)--(11): discontinuity at $k = 0$, two-state mixing, commutator
  $[\partial_k^2 P(k), P(k)] = 0$, and linear $\theta(k)$).
- `submission.tex:221-238` (Eq. `eqn:exact 1d`, exact 1D real-space Wannier function and
  $1/x^2$ decay curing the second-moment divergence).
-/

public section

namespace Papers.arxiv_2603_14105

open scoped BigOperators
open MeasureTheory intervalIntegral

section PlaneWaveProjectors

/-- Plane-wave Hilbert space $\ell^2(\mathbb{Z}, \mathbb{C})$ spanned by the periodic Bloch
harmonics $|m G_0\rangle$ ($G_0 = 2\pi / a$, $m \in \mathbb{Z}$). -/
noncomputable abbrev PlaneWaveSpace := lp (fun _ : ℤ ↦ ℂ) 2

/-- Normalized plane-wave basis state $|m G_0\rangle \in \ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def planeWaveBasis (m : ℤ) : PlaneWaveSpace :=
  lp.single 2 m (1 : ℂ)

/-- Orthonormality of the plane-wave basis states $\langle m G_0 | n G_0 \rangle = \delta_{mn}$. -/
theorem planeWaveBasis_inner (m n : ℤ) :
    inner ℂ (planeWaveBasis m) (planeWaveBasis n) = if m = n then 1 else 0 := by
  unfold planeWaveBasis
  rw [lp.inner_single_left]
  by_cases hmn : m = n
  · subst hmn
    simp [lp.single_apply]
  · simp [hmn, lp.single_apply]

/-- Unit norm of each plane-wave basis vector $\| |m G_0\rangle \| = 1$. -/
theorem norm_planeWaveBasis (m : ℤ) : ‖planeWaveBasis m‖ = 1 := by
  unfold planeWaveBasis
  rw [lp.norm_single (by norm_num)]
  simp

/-- Orthogonal rank-1 projector $|\psi\rangle\langle\psi|$ onto a state $\psi$ via
`InnerProductSpace.rankOne`. -/
noncomputable def rankOneProj (ψ : PlaneWaveSpace) : PlaneWaveSpace →L[ℂ] PlaneWaveSpace :=
  InnerProductSpace.rankOne ℂ ψ ψ

@[simp]
theorem rankOneProj_apply (ψ χ : PlaneWaveSpace) :
    rankOneProj ψ χ = inner ℂ ψ χ • ψ :=
  InnerProductSpace.rankOne_apply ψ ψ χ

/-- Idempotence of $|\psi\rangle\langle\psi|$ for unit-norm states $\|\psi\| = 1$. -/
theorem rankOneProj_idempotent {ψ : PlaneWaveSpace} (hψ : ‖ψ‖ = 1) :
    rankOneProj ψ * rankOneProj ψ = rankOneProj ψ :=
  InnerProductSpace.isIdempotentElem_rankOne_self hψ

/-- Commutator $[A, B] = A B - B A$ of bounded linear operators on
$\ell^2(\mathbb{Z}, \mathbb{C})$. -/
noncomputable def opCommutator (A B : PlaneWaveSpace →L[ℂ] PlaneWaveSpace) :
    PlaneWaveSpace →L[ℂ] PlaneWaveSpace :=
  A * B - B * A

/-- Harmonic index of the $N$-th lowest empty-lattice band ($N = 2M$) at momentum $k$:
$+M$ for $k \le 0$ and $-M$ for $k > 0$, matching $\mathrm{sgn}(-k)\frac{N}{2}$ away
from $k = 0$. -/
noncomputable def entangledTopIndex (M : ℕ) (k : ℝ) : ℤ :=
  if k ≤ 0 then (M : ℤ) else -(M : ℤ)

/-- Un-disentangled projector $P_{\mathrm{ent}}(k)$ onto the lowest $N = 2M$ empty-lattice
bands (unnumbered $P(k)$ display, `submission.tex:197-200`). -/
noncomputable def entangledProjector (M : ℕ) (k : ℝ) :
    PlaneWaveSpace →L[ℂ] PlaneWaveSpace :=
  rankOneProj (planeWaveBasis (entangledTopIndex M k)) +
    ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), rankOneProj (planeWaveBasis m)

private lemma sum_planeWaveBasis_core_eq_zero (M : ℕ) :
    ∑ x ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      (if x = (M : ℤ) then (1 : ℂ) else 0) • planeWaveBasis x = 0 := by
  have hnot_mem : (M : ℤ) ∉ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1) := by
    simp only [Finset.mem_Icc]; omega
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hne : x ≠ (M : ℤ) := fun h ↦ hnot_mem (h ▸ hx)
  rw [ite_eq_right (fun h ↦ absurd h hne), zero_smul]

/-- Jump discontinuity of the entangled projector $P_{\mathrm{ent}}(k)$ at $k = 0$ for every
$N = 2M \ge 2$: $\|P_{\mathrm{ent}}(k) - P_{\mathrm{ent}}(0)\| \ge 1$ for all $k > 0$. -/
theorem entangledProjector_discontinuous_at_zero {M : ℕ} (hM : 1 ≤ M) {k : ℝ} (hk : 0 < k) :
    1 ≤ ‖entangledProjector M k - entangledProjector M 0‖ := by
  have hM_ne : (M : ℤ) ≠ -(M : ℤ) := by omega
  have h0 : entangledProjector M 0 (planeWaveBasis (M : ℤ)) = planeWaveBasis (M : ℤ) := by
    unfold entangledProjector entangledTopIndex
    simp only [le_refl, ↓reduceIte, add_apply, FunLike.coe_sum, Finset.sum_apply,
      rankOneProj_apply, planeWaveBasis_inner, sum_planeWaveBasis_core_eq_zero, add_zero, one_smul]
  have hk_val : entangledProjector M k (planeWaveBasis (M : ℤ)) = 0 := by
    unfold entangledProjector entangledTopIndex
    have hnot_le : ¬ k ≤ 0 := not_le.mpr hk
    simp only [hnot_le, ↓reduceIte, add_apply, FunLike.coe_sum, Finset.sum_apply,
      rankOneProj_apply, planeWaveBasis_inner, sum_planeWaveBasis_core_eq_zero]
    rw [ite_eq_right (fun h ↦ absurd h (Ne.symm hM_ne)), zero_smul, zero_add]
  have hdiff : (entangledProjector M k - entangledProjector M 0) (planeWaveBasis (M : ℤ)) =
      -planeWaveBasis (M : ℤ) := by
    rw [sub_apply, hk_val, h0, zero_sub]
  have hle := ContinuousLinearMap.le_opNorm
    (entangledProjector M k - entangledProjector M 0) (planeWaveBasis (M : ℤ))
  rw [hdiff, norm_neg, norm_planeWaveBasis, mul_one] at hle
  exact hle

/-- Symmetric jump discontinuity across $k = 0$: for every $N = 2M \ge 2$ and every $k > 0$,
$\|P_{\mathrm{ent}}(k) - P_{\mathrm{ent}}(-k)\| \ge 1$, independent of convention at $k = 0$. -/
theorem entangledProjector_jump_left_right {M : ℕ} (hM : 1 ≤ M) {k : ℝ} (hk : 0 < k) :
    1 ≤ ‖entangledProjector M k - entangledProjector M (-k)‖ := by
  have hM_ne : (M : ℤ) ≠ -(M : ℤ) := by omega
  have hneg : entangledProjector M (-k) (planeWaveBasis (M : ℤ)) = planeWaveBasis (M : ℤ) := by
    unfold entangledProjector entangledTopIndex
    simp only [neg_nonpos.mpr hk.le, ↓reduceIte, add_apply, FunLike.coe_sum, Finset.sum_apply,
      rankOneProj_apply, planeWaveBasis_inner, sum_planeWaveBasis_core_eq_zero, add_zero, one_smul]
  have hpos : entangledProjector M k (planeWaveBasis (M : ℤ)) = 0 := by
    unfold entangledProjector entangledTopIndex
    have hnot_le : ¬ k ≤ 0 := not_le.mpr hk
    simp only [hnot_le, ↓reduceIte, add_apply, FunLike.coe_sum, Finset.sum_apply,
      rankOneProj_apply, planeWaveBasis_inner, sum_planeWaveBasis_core_eq_zero]
    rw [ite_eq_right (fun h ↦ absurd h (Ne.symm hM_ne)), zero_smul, zero_add]
  have hdiff : (entangledProjector M k - entangledProjector M (-k)) (planeWaveBasis (M : ℤ)) =
      -planeWaveBasis (M : ℤ) := by
    rw [sub_apply, hpos, hneg, zero_sub]
  have hle := ContinuousLinearMap.le_opNorm
    (entangledProjector M k - entangledProjector M (-k)) (planeWaveBasis (M : ℤ))
  rw [hdiff, norm_neg, norm_planeWaveBasis, mul_one] at hle
  exact hle

end PlaneWaveProjectors

section TwoStateDisentanglement

/-- Supplemental $N$-th Bloch band state formed by real unitary mixing of
$|\pm \frac{N}{2} G_0\rangle$ ($N = 2M$, Eq. (8), `eq:mix`):
$|u_N(k)\rangle = \cos\theta(k)\,|M G_0\rangle + \sin\theta(k)\,|-M G_0\rangle$. -/
noncomputable def supplementalBandState (M : ℕ) (θ : ℝ → ℝ) (k : ℝ) : PlaneWaveSpace :=
  (Real.cos (θ k) : ℂ) • planeWaveBasis (M : ℤ) +
    (Real.sin (θ k) : ℂ) • planeWaveBasis (-(M : ℤ))

/-- Orthogonal partner state in the two-state outer subspace:
$|u_\perp(k)\rangle = -\sin\theta(k)\,|M G_0\rangle + \cos\theta(k)\,|-M G_0\rangle$. -/
noncomputable def orthogonalBandState (M : ℕ) (θ : ℝ → ℝ) (k : ℝ) : PlaneWaveSpace :=
  (-(Real.sin (θ k) : ℂ)) • planeWaveBasis (M : ℤ) +
    (Real.cos (θ k) : ℂ) • planeWaveBasis (-(M : ℤ))

/-- Normalization $\| |u_N(k)\rangle \| = 1$ for $M \ge 1$. -/
theorem norm_supplementalBandState {M : ℕ} (hM : 1 ≤ M) (θ : ℝ → ℝ) (k : ℝ) :
    ‖supplementalBandState M θ k‖ = 1 := by
  have hM_ne : (M : ℤ) ≠ -(M : ℤ) := by omega
  have hsq : ‖supplementalBandState M θ k‖ ^ 2 = 1 := by
    have hre : ((‖supplementalBandState M θ k‖ ^ 2 : ℝ) : ℂ) = 1 := by
      have hin : inner ℂ (supplementalBandState M θ k) (supplementalBandState M θ k) = 1 := by
        unfold supplementalBandState
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          Complex.conj_ofReal]
        rw [planeWaveBasis_inner, planeWaveBasis_inner, planeWaveBasis_inner, planeWaveBasis_inner]
        simp only [↓reduceIte, hM_ne, Ne.symm hM_ne]
        norm_cast
        have htrig : Real.cos (θ k) * Real.cos (θ k) + Real.sin (θ k) * Real.sin (θ k) = 1 := by
          rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
        linarith
      rw [← hin, inner_self_eq_norm_sq_to_K]
      norm_cast
    exact Complex.ofReal_injective hre
  nlinarith [norm_nonneg (supplementalBandState M θ k)]

/-- Boundary agreement at $\theta(k) = 0$ ($k \le -k_0$): $|u_N(k)\rangle = |M G_0\rangle$. -/
theorem supplementalBandState_of_angle_zero {M : ℕ} {θ : ℝ → ℝ} {k : ℝ} (hθ : θ k = 0) :
    supplementalBandState M θ k = planeWaveBasis (M : ℤ) := by
  unfold supplementalBandState
  simp [hθ]

/-- Boundary agreement at $\theta(k) = \pi/2$ ($k \ge k_0$): $|u_N(k)\rangle = |-M G_0\rangle$. -/
theorem supplementalBandState_of_angle_pi_div_two {M : ℕ} {θ : ℝ → ℝ} {k : ℝ}
    (hθ : θ k = Real.pi / 2) :
    supplementalBandState M θ k = planeWaveBasis (-(M : ℤ)) := by
  unfold supplementalBandState
  simp [hθ]

/-- Disentangled rank-$N$ Bloch projector $P_\theta(k)$ combining the frozen inner bands
$|m G_0\rangle$ ($|m| \le M - 1$) with the smooth supplemental band $|u_N(k)\rangle$. -/
noncomputable def disentangledProjector (M : ℕ) (θ : ℝ → ℝ) (k : ℝ) :
    PlaneWaveSpace →L[ℂ] PlaneWaveSpace :=
  rankOneProj (supplementalBandState M θ k) +
    ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), rankOneProj (planeWaveBasis m)

private lemma inner_supplementalBandState_planeWaveBasis {M : ℕ} (θ : ℝ → ℝ) (k : ℝ)
    {m : ℤ} (hm : m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)) :
    inner ℂ (supplementalBandState M θ k) (planeWaveBasis m) = 0 := by
  simp only [Finset.mem_Icc] at hm
  have hm1 : (M : ℤ) ≠ m := by omega
  have hm2 : -(M : ℤ) ≠ m := by omega
  unfold supplementalBandState
  simp only [inner_add_left, inner_smul_left]
  rw [planeWaveBasis_inner, planeWaveBasis_inner]
  simp [hm1, hm2]

private lemma inner_orthogonalBandState_planeWaveBasis {M : ℕ} (θ : ℝ → ℝ) (k : ℝ)
    {m : ℤ} (hm : m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1)) :
    inner ℂ (orthogonalBandState M θ k) (planeWaveBasis m) = 0 := by
  simp only [Finset.mem_Icc] at hm
  have hm1 : (M : ℤ) ≠ m := by omega
  have hm2 : -(M : ℤ) ≠ m := by omega
  unfold orthogonalBandState
  simp only [inner_add_left, inner_smul_left]
  rw [planeWaveBasis_inner, planeWaveBasis_inner]
  simp [hm1, hm2]

private lemma inner_supplementalBandState_self {M : ℕ} (hM : 1 ≤ M) (θ : ℝ → ℝ) (k : ℝ) :
    inner ℂ (supplementalBandState M θ k) (supplementalBandState M θ k) = 1 := by
  rw [inner_self_eq_norm_sq_to_K, norm_supplementalBandState hM θ k]
  simp

private lemma inner_orthogonalBandState_self {M : ℕ} (hM : 1 ≤ M) (θ : ℝ → ℝ) (k : ℝ) :
    inner ℂ (orthogonalBandState M θ k) (orthogonalBandState M θ k) = 1 := by
  have hM_ne : (M : ℤ) ≠ -(M : ℤ) := by omega
  unfold orthogonalBandState
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    map_neg, Complex.conj_ofReal]
  rw [planeWaveBasis_inner, planeWaveBasis_inner, planeWaveBasis_inner, planeWaveBasis_inner]
  simp only [↓reduceIte, hM_ne, Ne.symm hM_ne]
  norm_cast
  have htrig : Real.sin (θ k) * Real.sin (θ k) + Real.cos (θ k) * Real.cos (θ k) = 1 := by
    rw [← sq, ← sq, Real.sin_sq_add_cos_sq]
  linarith

private lemma inner_supplementalBandState_orthogonalBandState {M : ℕ} (hM : 1 ≤ M)
    (θ : ℝ → ℝ) (k : ℝ) :
    inner ℂ (supplementalBandState M θ k) (orthogonalBandState M θ k) = 0 := by
  have hM_ne : (M : ℤ) ≠ -(M : ℤ) := by omega
  unfold supplementalBandState orthogonalBandState
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal]
  rw [planeWaveBasis_inner, planeWaveBasis_inner, planeWaveBasis_inner, planeWaveBasis_inner]
  simp only [↓reduceIte, hM_ne, Ne.symm hM_ne]
  norm_cast
  ring

/-- Idempotence $P_\theta(k)^2 = P_\theta(k)$ of the disentangled rank-$N$ projector. -/
theorem disentangledProjector_idempotent {M : ℕ} (hM : 1 ≤ M) (θ : ℝ → ℝ) (k : ℝ) :
    disentangledProjector M θ k * disentangledProjector M θ k = disentangledProjector M θ k := by
  have horth_u_core : ∀ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      inner ℂ (supplementalBandState M θ k) (planeWaveBasis m) = 0 :=
    fun _ hm ↦ inner_supplementalBandState_planeWaveBasis θ k hm
  have horth_core_u : ∀ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      inner ℂ (planeWaveBasis m) (supplementalBandState M θ k) = 0 := by
    intro m hm
    rw [← inner_conj_symm, horth_u_core m hm, map_zero]
  refine ContinuousLinearMap.ext fun χ ↦ ?_
  unfold disentangledProjector
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  simp only [add_apply, FunLike.coe_sum, Finset.sum_apply, rankOneProj_apply]
  have h1 : inner ℂ (supplementalBandState M θ k)
      (inner ℂ (supplementalBandState M θ k) χ • supplementalBandState M θ k +
        ∑ x ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          inner ℂ (planeWaveBasis x) χ • planeWaveBasis x) =
      inner ℂ (supplementalBandState M θ k) χ := by
    rw [inner_add_right, inner_sum, inner_smul_right, inner_self_eq_norm_sq_to_K,
      norm_supplementalBandState hM θ k]
    have hsum0 : ∑ x ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        inner ℂ (supplementalBandState M θ k)
          (inner ℂ (planeWaveBasis x) χ • planeWaveBasis x) = 0 := by
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [inner_smul_right, horth_u_core x hx, mul_zero]
    simp [hsum0]
  rw [h1]
  congr 1
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  congr 1
  rw [inner_add_right, inner_sum, inner_smul_right, horth_core_u m hm, mul_zero, zero_add]
  rw [Finset.sum_eq_single m]
  · rw [inner_smul_right, planeWaveBasis_inner, ite_eq_left (rfl : m = m), mul_one]
  · intro b hb hbm
    rw [inner_smul_right, planeWaveBasis_inner, ite_eq_right (fun h ↦ absurd h (Ne.symm hbm)),
      mul_zero]
  · intro hnot
    exact absurd hm hnot

/-- First momentum derivative $\partial_k P_\theta(k)$ of the disentangled projector
(Eq. `eq:Omega_I` integrand):
$\partial_k P_\theta(k) = \theta'(k)\bigl(|u_\perp(k)\rangle\langle u_N(k)| +
|u_N(k)\rangle\langle u_\perp(k)|\bigr)$. -/
noncomputable def firstDerivDisentangledProjector (M : ℕ) (θ θ' : ℝ → ℝ) (k : ℝ) :
    PlaneWaveSpace →L[ℂ] PlaneWaveSpace :=
  (θ' k : ℂ) •
    (InnerProductSpace.rankOne ℂ (orthogonalBandState M θ k) (supplementalBandState M θ k) +
      InnerProductSpace.rankOne ℂ (supplementalBandState M θ k) (orthogonalBandState M θ k))

/-- Boundary agreement of the disentangled projector at $\theta(k) = 0$ ($k < 0$):
$P_\theta(k) = P_{\mathrm{ent}}(k)$ for all $k \le 0$. -/
theorem disentangledProjector_eq_entangledProjector_of_angle_zero {M : ℕ} {θ : ℝ → ℝ}
    {k : ℝ} (hθ : θ k = 0) (hk : k ≤ 0) :
    disentangledProjector M θ k = entangledProjector M k := by
  unfold disentangledProjector entangledProjector entangledTopIndex
  simp only [hk, ↓reduceIte, supplementalBandState_of_angle_zero hθ]

/-- Boundary agreement of the disentangled projector at $\theta(k) = \pi / 2$ ($k > 0$):
$P_\theta(k) = P_{\mathrm{ent}}(k)$ for all $k > 0$. -/
theorem disentangledProjector_eq_entangledProjector_of_angle_pi_div_two {M : ℕ} {θ : ℝ → ℝ}
    {k : ℝ} (hθ : θ k = Real.pi / 2) (hk : 0 < k) :
    disentangledProjector M θ k = entangledProjector M k := by
  unfold disentangledProjector entangledProjector entangledTopIndex
  simp only [not_le.mpr hk, ↓reduceIte, supplementalBandState_of_angle_pi_div_two hθ]

/-- Exact action of $(\partial_k P_\theta(k))^2$ on the two-state outer subspace and the frozen
core harmonics: $(\partial_k P_\theta(k))^2 = (\theta'(k))^2 \bigl(|u_N(k)\rangle\langle u_N(k)| +
|u_\perp(k)\rangle\langle u_\perp(k)|\bigr)$, proving
$\mathrm{Tr}(\partial_k P_\theta(k)\,\partial_k P_\theta(k)) = 2(\theta'(k))^2$ (the reduction from
Eq. `eq:Omega_I` to `spreadOmegaI1D`). -/
theorem firstDerivDisentangledProjector_sq_eq {M : ℕ} (hM : 1 ≤ M) (θ θ' : ℝ → ℝ) (k : ℝ) :
    firstDerivDisentangledProjector M θ θ' k * firstDerivDisentangledProjector M θ θ' k =
      ((θ' k) ^ 2 : ℂ) • (rankOneProj (supplementalBandState M θ k) +
        rankOneProj (orthogonalBandState M θ k)) := by
  have hu_u := inner_supplementalBandState_self hM θ k
  have hperp_perp := inner_orthogonalBandState_self hM θ k
  have hu_perp := inner_supplementalBandState_orthogonalBandState hM θ k
  have hperp_u : inner ℂ (orthogonalBandState M θ k) (supplementalBandState M θ k) = 0 := by
    rw [← inner_conj_symm, hu_perp, map_zero]
  refine ContinuousLinearMap.ext fun χ ↦ ?_
  unfold firstDerivDisentangledProjector
  rw [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  simp only [smul_apply, add_apply, rankOneProj_apply, InnerProductSpace.rankOne_apply,
    inner_smul_right, inner_add_right, hu_u, hperp_perp, hu_perp, hperp_u]
  rw [sq]
  module

/-- Trace identity $\mathrm{Tr}(\partial_k P_\theta(k)\,\partial_k P_\theta(k)) = 2(\theta'(k))^2$
summed over the outer states $\{|u_N(k)\rangle, |u_\perp(k)\rangle\}$ and all frozen core states
$|m G_0\rangle$ ($|m| \le M - 1$, indeed all $|m| \in \mathbb{Z}$), linking Eq. `eq:Omega_I`
directly to `spreadOmegaI1D`. -/
theorem firstDerivDisentangledProjector_sq_trace {M : ℕ} (hM : 1 ≤ M) (θ θ' : ℝ → ℝ) (k : ℝ) :
    inner ℂ (supplementalBandState M θ k)
        ((firstDerivDisentangledProjector M θ θ' k *
          firstDerivDisentangledProjector M θ θ' k) (supplementalBandState M θ k)) +
      inner ℂ (orthogonalBandState M θ k)
        ((firstDerivDisentangledProjector M θ θ' k *
          firstDerivDisentangledProjector M θ θ' k) (orthogonalBandState M θ k)) +
      ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        inner ℂ (planeWaveBasis m)
          ((firstDerivDisentangledProjector M θ θ' k *
            firstDerivDisentangledProjector M θ θ' k) (planeWaveBasis m)) =
      (2 * (θ' k) ^ 2 : ℂ) := by
  have hu_u := inner_supplementalBandState_self hM θ k
  have hperp_perp := inner_orthogonalBandState_self hM θ k
  have hu_perp := inner_supplementalBandState_orthogonalBandState hM θ k
  have hperp_u : inner ℂ (orthogonalBandState M θ k) (supplementalBandState M θ k) = 0 := by
    rw [← inner_conj_symm, hu_perp, map_zero]
  rw [firstDerivDisentangledProjector_sq_eq hM θ θ' k]
  simp only [smul_apply, add_apply, rankOneProj_apply, inner_smul_right, inner_add_right,
    hu_u, hperp_perp, hu_perp, hperp_u]
  have hcore0 : ∑ x ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      ((θ' k : ℂ) ^ 2) *
        (inner ℂ (supplementalBandState M θ k) (planeWaveBasis x) *
            inner ℂ (planeWaveBasis x) (supplementalBandState M θ k) +
          inner ℂ (orthogonalBandState M θ k) (planeWaveBasis x) *
            inner ℂ (planeWaveBasis x) (orthogonalBandState M θ k)) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [inner_supplementalBandState_planeWaveBasis θ k hx,
      inner_orthogonalBandState_planeWaveBasis θ k hx]
    simp
  rw [hcore0, add_zero]
  ring

/-- Second momentum derivative $\partial_k^2 P_\theta(k)$ of the disentangled projector:
$\partial_k^2 P_\theta(k) = \theta''(k)\bigl(|u_\perp(k)\rangle\langle u_N(k)| +
|u_N(k)\rangle\langle u_\perp(k)|\bigr) + 2(\theta'(k))^2\bigl(|u_\perp(k)\rangle\langle u_\perp(k)|
- |u_N(k)\rangle\langle u_N(k)|\bigr)$. -/
noncomputable def secondDerivDisentangledProjector (M : ℕ) (θ θ' θ'' : ℝ → ℝ) (k : ℝ) :
    PlaneWaveSpace →L[ℂ] PlaneWaveSpace :=
  (θ'' k : ℂ) •
      (InnerProductSpace.rankOne ℂ (orthogonalBandState M θ k) (supplementalBandState M θ k) +
        InnerProductSpace.rankOne ℂ (supplementalBandState M θ k) (orthogonalBandState M θ k)) +
    (2 * (θ' k) ^ 2 : ℂ) • (rankOneProj (orthogonalBandState M θ k) -
      rankOneProj (supplementalBandState M θ k))

/-- Exact Euler--Lagrange commutator identity (Eq. (10)):
$[\partial_k^2 P_\theta(k), P_\theta(k)] = \theta''(k)\bigl(|-M G_0\rangle\langle M G_0| -
|M G_0\rangle\langle -M G_0|\bigr)$ for all $N = 2M \ge 2$. -/
theorem commutator_secondDeriv_projector {M : ℕ} (hM : 1 ≤ M) (θ θ' θ'' : ℝ → ℝ) (k : ℝ) :
    opCommutator (secondDerivDisentangledProjector M θ θ' θ'' k)
        (disentangledProjector M θ k) =
      (θ'' k : ℂ) •
        (InnerProductSpace.rankOne ℂ (planeWaveBasis (-(M : ℤ))) (planeWaveBasis (M : ℤ)) -
          InnerProductSpace.rankOne ℂ (planeWaveBasis (M : ℤ)) (planeWaveBasis (-(M : ℤ)))) := by
  have hu_u := inner_supplementalBandState_self hM θ k
  have hu_perp := inner_supplementalBandState_orthogonalBandState hM θ k
  have hperp_u : inner ℂ (orthogonalBandState M θ k) (supplementalBandState M θ k) = 0 := by
    rw [← inner_conj_symm, hu_perp, map_zero]
  have hu_core : ∀ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      inner ℂ (supplementalBandState M θ k) (planeWaveBasis m) = 0 :=
    fun _ hm ↦ inner_supplementalBandState_planeWaveBasis θ k hm
  have hcore_u : ∀ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      inner ℂ (planeWaveBasis m) (supplementalBandState M θ k) = 0 := by
    intro m hm
    rw [← inner_conj_symm, hu_core m hm, map_zero]
  have hperp_core : ∀ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      inner ℂ (orthogonalBandState M θ k) (planeWaveBasis m) = 0 :=
    fun _ hm ↦ inner_orthogonalBandState_planeWaveBasis θ k hm
  have hcore_perp : ∀ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
      inner ℂ (planeWaveBasis m) (orthogonalBandState M θ k) = 0 := by
    intro m hm
    rw [← inner_conj_symm, hperp_core m hm, map_zero]
  refine ContinuousLinearMap.ext fun χ ↦ ?_
  have hsum_u : inner ℂ (supplementalBandState M θ k)
      (∑ x ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        inner ℂ (planeWaveBasis x) χ • planeWaveBasis x) = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [inner_smul_right, hu_core x hx, mul_zero]
  have hsum_perp : inner ℂ (orthogonalBandState M θ k)
      (∑ x ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        inner ℂ (planeWaveBasis x) χ • planeWaveBasis x) = 0 := by
    rw [inner_sum]
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [inner_smul_right, hperp_core x hx, mul_zero]
  have hcore_term :
      ∑ x ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
        (inner ℂ (planeWaveBasis x)
            ((θ'' k : ℂ) •
                (inner ℂ (supplementalBandState M θ k) χ • orthogonalBandState M θ k +
                  inner ℂ (orthogonalBandState M θ k) χ • supplementalBandState M θ k) +
              (2 * (θ' k : ℂ) ^ 2) •
                (inner ℂ (orthogonalBandState M θ k) χ • orthogonalBandState M θ k -
                  inner ℂ (supplementalBandState M θ k) χ • supplementalBandState M θ k)) •
          planeWaveBasis x) = 0 := by
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    simp only [inner_add_right, inner_smul_right, inner_sub_right, hcore_u x hx,
      hcore_perp x hx, mul_zero, add_zero, sub_zero]
    exact zero_smul ℂ _
  have hleft_eval :
      secondDerivDisentangledProjector M θ θ' θ'' k (disentangledProjector M θ k χ) =
        (θ'' k : ℂ) • (inner ℂ (supplementalBandState M θ k) χ • orthogonalBandState M θ k) -
          (2 * (θ' k) ^ 2 : ℂ) •
            (inner ℂ (supplementalBandState M θ k) χ • supplementalBandState M θ k) := by
    unfold secondDerivDisentangledProjector disentangledProjector
    simp only [add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      rankOneProj_apply, InnerProductSpace.rankOne_apply, inner_add_right, inner_smul_right,
      hsum_u, hsum_perp, hu_u, hperp_u]
    module
  have hright_eval :
      disentangledProjector M θ k (secondDerivDisentangledProjector M θ θ' θ'' k χ) =
        (θ'' k : ℂ) • (inner ℂ (orthogonalBandState M θ k) χ • supplementalBandState M θ k) -
          (2 * (θ' k) ^ 2 : ℂ) •
            (inner ℂ (supplementalBandState M θ k) χ • supplementalBandState M θ k) := by
    unfold disentangledProjector secondDerivDisentangledProjector
    simp only [add_apply, smul_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply,
      rankOneProj_apply, InnerProductSpace.rankOne_apply]
    rw [hcore_term, add_zero]
    simp only [inner_add_right, inner_smul_right, inner_sub_right, hu_u, hu_perp]
    module
  have hrot :
      inner ℂ (supplementalBandState M θ k) χ • orthogonalBandState M θ k -
        inner ℂ (orthogonalBandState M θ k) χ • supplementalBandState M θ k =
      inner ℂ (planeWaveBasis (M : ℤ)) χ • planeWaveBasis (-(M : ℤ)) -
        inner ℂ (planeWaveBasis (-(M : ℤ))) χ • planeWaveBasis (M : ℤ) := by
    have hcs : ((Real.cos (θ k) : ℂ) * (Real.cos (θ k) : ℂ) +
        (Real.sin (θ k) : ℂ) * (Real.sin (θ k) : ℂ)) = 1 := by
      norm_cast; rw [← sq, ← sq, Real.cos_sq_add_sin_sq]
    have h1 :
        inner ℂ (supplementalBandState M θ k) χ • orthogonalBandState M θ k -
          inner ℂ (orthogonalBandState M θ k) χ • supplementalBandState M θ k =
        ((Real.cos (θ k) : ℂ) * (Real.cos (θ k) : ℂ) +
            (Real.sin (θ k) : ℂ) * (Real.sin (θ k) : ℂ)) •
          (inner ℂ (planeWaveBasis (M : ℤ)) χ • planeWaveBasis (-(M : ℤ)) -
            inner ℂ (planeWaveBasis (-(M : ℤ))) χ • planeWaveBasis (M : ℤ)) := by
      unfold supplementalBandState orthogonalBandState
      simp only [inner_add_left, inner_smul_left, map_neg, Complex.conj_ofReal]
      module
    rw [h1, hcs, one_smul]
  unfold opCommutator
  rw [sub_apply, ContinuousLinearMap.mul_def, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, hleft_eval, hright_eval]
  simp only [smul_apply, sub_apply, InnerProductSpace.rankOne_apply]
  rw [← hrot]
  module

/-- Characterization of Euler--Lagrange stationarity $[\partial_k^2 P_\theta(k), P_\theta(k)] = 0$:
for $N = 2M \ge 2$, the commutator vanishes at $k$ if and only if $\theta''(k) = 0$. -/
theorem commutator_secondDeriv_eq_zero_iff {M : ℕ} (hM : 1 ≤ M) (θ θ' θ'' : ℝ → ℝ) (k : ℝ) :
    opCommutator (secondDerivDisentangledProjector M θ θ' θ'' k)
        (disentangledProjector M θ k) = 0 ↔ θ'' k = 0 := by
  rw [commutator_secondDeriv_projector hM]
  constructor
  · intro h0
    have happ := congr_arg (fun T : PlaneWaveSpace →L[ℂ] PlaneWaveSpace ↦
      inner ℂ (planeWaveBasis (-(M : ℤ))) (T (planeWaveBasis (M : ℤ)))) h0
    have hM_ne : (M : ℤ) ≠ -(M : ℤ) := by omega
    rw [smul_apply, sub_apply, zero_apply, InnerProductSpace.rankOne_apply,
      InnerProductSpace.rankOne_apply, planeWaveBasis_inner, planeWaveBasis_inner,
      ite_eq_left (rfl : (M : ℤ) = (M : ℤ)), ite_eq_right (fun h ↦ absurd h (Ne.symm hM_ne)),
      one_smul, zero_smul, sub_zero, inner_smul_right, planeWaveBasis_inner,
      ite_eq_left (rfl : -(M : ℤ) = -(M : ℤ)), mul_one, inner_zero_right] at happ
    exact Complex.ofReal_eq_zero.mp happ
  · intro hθ''
    rw [hθ'', Complex.ofReal_zero]
    exact zero_smul ℂ
      (InnerProductSpace.rankOne ℂ (planeWaveBasis (-(M : ℤ))) (planeWaveBasis (M : ℤ)) -
        InnerProductSpace.rankOne ℂ (planeWaveBasis (M : ℤ)) (planeWaveBasis (-(M : ℤ))))

private lemma rankOneProj_supplementalBandState_eq (M : ℕ) (θ : ℝ → ℝ) (k : ℝ) :
    rankOneProj (supplementalBandState M θ k) =
      ((Real.cos (θ k) ^ 2 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (planeWaveBasis (M : ℤ)) (planeWaveBasis (M : ℤ)) +
        ((Real.cos (θ k) * Real.sin (θ k) : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ (planeWaveBasis (M : ℤ)) (planeWaveBasis (-(M : ℤ))) +
            InnerProductSpace.rankOne ℂ (planeWaveBasis (-(M : ℤ))) (planeWaveBasis (M : ℤ))) +
        ((Real.sin (θ k) ^ 2 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ
            (planeWaveBasis (-(M : ℤ))) (planeWaveBasis (-(M : ℤ))) := by
  refine ContinuousLinearMap.ext fun χ ↦ ?_
  unfold supplementalBandState
  simp only [add_apply, smul_apply, rankOneProj_apply, InnerProductSpace.rankOne_apply,
    inner_add_left, inner_smul_left, Complex.conj_ofReal, Complex.ofReal_pow, Complex.ofReal_mul]
  module

private lemma outerCrossOp_eq (M : ℕ) (θ : ℝ → ℝ) (k : ℝ) :
    InnerProductSpace.rankOne ℂ (orthogonalBandState M θ k) (supplementalBandState M θ k) +
        InnerProductSpace.rankOne ℂ (supplementalBandState M θ k) (orthogonalBandState M θ k) =
      ((-(2 * Real.sin (θ k) * Real.cos (θ k)) : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (planeWaveBasis (M : ℤ)) (planeWaveBasis (M : ℤ)) +
        ((Real.cos (θ k) ^ 2 - Real.sin (θ k) ^ 2 : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ (planeWaveBasis (M : ℤ)) (planeWaveBasis (-(M : ℤ))) +
            InnerProductSpace.rankOne ℂ (planeWaveBasis (-(M : ℤ))) (planeWaveBasis (M : ℤ))) +
        ((2 * Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ
            (planeWaveBasis (-(M : ℤ))) (planeWaveBasis (-(M : ℤ))) := by
  refine ContinuousLinearMap.ext fun χ ↦ ?_
  unfold supplementalBandState orthogonalBandState
  simp only [add_apply, smul_apply, InnerProductSpace.rankOne_apply, inner_add_left,
    inner_smul_left, map_neg, Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_mul,
    Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_pow]
  module

private lemma outerDiffProj_eq (M : ℕ) (θ : ℝ → ℝ) (k : ℝ) :
    rankOneProj (orthogonalBandState M θ k) - rankOneProj (supplementalBandState M θ k) =
      ((Real.sin (θ k) ^ 2 - Real.cos (θ k) ^ 2 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ (planeWaveBasis (M : ℤ)) (planeWaveBasis (M : ℤ)) +
        ((-(2 * Real.sin (θ k) * Real.cos (θ k)) : ℝ) : ℂ) •
          (InnerProductSpace.rankOne ℂ (planeWaveBasis (M : ℤ)) (planeWaveBasis (-(M : ℤ))) +
            InnerProductSpace.rankOne ℂ (planeWaveBasis (-(M : ℤ))) (planeWaveBasis (M : ℤ))) +
        ((Real.cos (θ k) ^ 2 - Real.sin (θ k) ^ 2 : ℝ) : ℂ) •
          InnerProductSpace.rankOne ℂ
            (planeWaveBasis (-(M : ℤ))) (planeWaveBasis (-(M : ℤ))) := by
  refine ContinuousLinearMap.ext fun χ ↦ ?_
  unfold supplementalBandState orthogonalBandState
  simp only [add_apply, sub_apply, smul_apply, rankOneProj_apply,
    InnerProductSpace.rankOne_apply, inner_add_left, inner_smul_left, map_neg,
    Complex.conj_ofReal, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_pow]
  module

/-- Exact Fréchet/momentum derivative of the disentangled Bloch projector: whenever $\theta$ is
differentiable at $k$ with derivative $\theta'(k)$, the map
$t \mapsto P_\theta(t) \in \mathcal{B}(\ell^2(\mathbb{Z}, \mathbb{C}))$ has derivative
`firstDerivDisentangledProjector M θ θ' k` at $k$. -/
theorem hasDerivAt_disentangledProjector (M : ℕ) {θ θ' : ℝ → ℝ} {k : ℝ}
    (hθ : HasDerivAt θ (θ' k) k) :
    HasDerivAt (disentangledProjector M θ) (firstDerivDisentangledProjector M θ θ' k) k := by
  let eP := planeWaveBasis (M : ℤ)
  let eM := planeWaveBasis (-(M : ℤ))
  let Epp := InnerProductSpace.rankOne ℂ eP eP
  let Epm := InnerProductSpace.rankOne ℂ eP eM
  let Emp := InnerProductSpace.rankOne ℂ eM eP
  let Emm := InnerProductSpace.rankOne ℂ eM eM
  let Pcore : PlaneWaveSpace →L[ℂ] PlaneWaveSpace :=
    ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1), rankOneProj (planeWaveBasis m)
  have hfn : disentangledProjector M θ = fun t : ℝ ↦
      ((Real.cos (θ t) ^ 2 : ℝ) : ℂ) • Epp +
        ((Real.cos (θ t) * Real.sin (θ t) : ℝ) : ℂ) • (Epm + Emp) +
        ((Real.sin (θ t) ^ 2 : ℝ) : ℂ) • Emm + Pcore := by
    ext t χ
    unfold disentangledProjector
    rw [add_apply, rankOneProj_supplementalBandState_eq M θ t]
    rfl
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (θ t)) (-Real.sin (θ k) * θ' k) k :=
    ((Real.hasDerivAt_cos (θ k)).comp k hθ).congr_deriv (by ring)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (θ t)) (Real.cos (θ k) * θ' k) k :=
    ((Real.hasDerivAt_sin (θ k)).comp k hθ).congr_deriv (by ring)
  have hd1 : HasDerivAt (fun t : ℝ ↦ ((Real.cos (θ t) ^ 2 : ℝ) : ℂ))
      (((-(2 * θ' k * Real.sin (θ k) * Real.cos (θ k)) : ℝ) : ℂ)) k := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.cos (θ t) ^ 2)
        (-(2 * θ' k * Real.sin (θ k) * Real.cos (θ k))) k := by
      convert hcos.pow 2 using 1
      ring
    exact h0.ofReal_comp
  have hd2 : HasDerivAt (fun t : ℝ ↦ ((Real.cos (θ t) * Real.sin (θ t) : ℝ) : ℂ))
      (((θ' k * (Real.cos (θ k) ^ 2 - Real.sin (θ k) ^ 2) : ℝ) : ℂ)) k := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.cos (θ t) * Real.sin (θ t))
        (θ' k * (Real.cos (θ k) ^ 2 - Real.sin (θ k) ^ 2)) k := by
      convert hcos.mul hsin using 1
      ring
    exact h0.ofReal_comp
  have hd3 : HasDerivAt (fun t : ℝ ↦ ((Real.sin (θ t) ^ 2 : ℝ) : ℂ))
      (((2 * θ' k * Real.sin (θ k) * Real.cos (θ k) : ℝ) : ℂ)) k := by
    have h0 : HasDerivAt (fun t : ℝ ↦ Real.sin (θ t) ^ 2)
        (2 * θ' k * Real.sin (θ k) * Real.cos (θ k)) k := by
      convert hsin.pow 2 using 1
      ring
    exact h0.ofReal_comp
  have hsum := ((hd1.smul_const Epp).add (hd2.smul_const (Epm + Emp))).add
    (hd3.smul_const Emm) |>.add_const Pcore
  rw [hfn]
  refine hsum.congr_deriv ?_
  unfold firstDerivDisentangledProjector
  rw [outerCrossOp_eq M θ k]
  simp only [smul_add, smul_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_pow]
  module

/-- Exact second momentum derivative of the disentangled Bloch projector: whenever $\theta$ and
$\theta'$ are differentiable at $k$ with derivatives $\theta'(k)$ and $\theta''(k)$, the map
$t \mapsto \partial_k P_\theta(t)$ has derivative `secondDerivDisentangledProjector M θ θ' θ'' k`
at $k$. -/
theorem hasDerivAt_firstDerivDisentangledProjector (M : ℕ) {θ θ' θ'' : ℝ → ℝ} {k : ℝ}
    (hθ : HasDerivAt θ (θ' k) k) (hθ' : HasDerivAt θ' (θ'' k) k) :
    HasDerivAt (firstDerivDisentangledProjector M θ θ')
      (secondDerivDisentangledProjector M θ θ' θ'' k) k := by
  let eP := planeWaveBasis (M : ℤ)
  let eM := planeWaveBasis (-(M : ℤ))
  let Epp := InnerProductSpace.rankOne ℂ eP eP
  let Epm := InnerProductSpace.rankOne ℂ eP eM
  let Emp := InnerProductSpace.rankOne ℂ eM eP
  let Emm := InnerProductSpace.rankOne ℂ eM eM
  have hfn : firstDerivDisentangledProjector M θ θ' = fun t : ℝ ↦
      ((-(2 * θ' t * Real.sin (θ t) * Real.cos (θ t)) : ℝ) : ℂ) • Epp +
        ((θ' t * (Real.cos (θ t) ^ 2 - Real.sin (θ t) ^ 2) : ℝ) : ℂ) • (Epm + Emp) +
        ((2 * θ' t * Real.sin (θ t) * Real.cos (θ t) : ℝ) : ℂ) • Emm := by
    funext t
    unfold firstDerivDisentangledProjector
    rw [outerCrossOp_eq M θ t]
    simp only [smul_add, smul_smul, Complex.ofReal_neg, Complex.ofReal_mul,
      Complex.ofReal_ofNat, Complex.ofReal_sub, Complex.ofReal_pow]
    module
  have hcos : HasDerivAt (fun t : ℝ ↦ Real.cos (θ t)) (-Real.sin (θ k) * θ' k) k :=
    ((Real.hasDerivAt_cos (θ k)).comp k hθ).congr_deriv (by ring)
  have hsin : HasDerivAt (fun t : ℝ ↦ Real.sin (θ t)) (Real.cos (θ k) * θ' k) k :=
    ((Real.hasDerivAt_sin (θ k)).comp k hθ).congr_deriv (by ring)
  have h2sc : HasDerivAt (fun t : ℝ ↦ 2 * θ' t * Real.sin (θ t) * Real.cos (θ t))
      (2 * θ'' k * Real.sin (θ k) * Real.cos (θ k) +
        2 * θ' k ^ 2 * (Real.cos (θ k) ^ 2 - Real.sin (θ k) ^ 2)) k := by
    have h1 := ((hθ'.const_mul 2).mul hsin).mul hcos
    refine h1.congr_deriv ?_
    simp only [Pi.mul_apply]
    ring
  have hcs2 : HasDerivAt (fun t : ℝ ↦ θ' t * (Real.cos (θ t) ^ 2 - Real.sin (θ t) ^ 2))
      (θ'' k * (Real.cos (θ k) ^ 2 - Real.sin (θ k) ^ 2) +
        2 * θ' k ^ 2 * (-(2 * Real.sin (θ k) * Real.cos (θ k)))) k := by
    have hdiff := (hcos.pow 2).sub (hsin.pow 2)
    have h1 := hθ'.mul hdiff
    refine h1.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.pow_apply]
    ring
  have hd1 := h2sc.neg.ofReal_comp
  have hd2 := hcs2.ofReal_comp
  have hd3 := h2sc.ofReal_comp
  have hsum := ((hd1.smul_const Epp).add (hd2.smul_const (Epm + Emp))).add (hd3.smul_const Emm)
  rw [hfn]
  refine hsum.congr_deriv ?_
  unfold secondDerivDisentangledProjector
  rw [outerCrossOp_eq M θ k, outerDiffProj_eq M θ k]
  simp only [smul_add, smul_smul, Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_sub, Complex.ofReal_pow]
  module

/-- Reduced 1D gauge-invariant spread functional $\Omega_I[\theta'] =
\frac{a}{2\pi} \int_{-k_0}^{k_0} (\theta'(k))^2\,dk$ obtained from Eq. `eq:Omega_I` via
$\mathrm{Tr}(\partial_k P_\theta(k)\,\partial_k P_\theta(k)) = 2(\theta'(k))^2$. -/
noncomputable def spreadOmegaI1D (a k₀ : ℝ) (θ' : ℝ → ℝ) : ℝ :=
  (a / (2 * Real.pi)) * ∫ k in (-k₀)..k₀, (θ' k) ^ 2

/-- Analytic linear mixing profile $\theta_{\mathrm{opt}}(k) = \frac{\pi}{4k_0}(k + k_0)$ on
$[-k_0, k_0]$ (Eq. (11)). -/
noncomputable def optimalMixingAngle (k₀ k : ℝ) : ℝ :=
  (Real.pi / (4 * k₀)) * (k + k₀)

/-- Definitional unfolding of `optimalMixingAngle`. -/
theorem optimalMixingAngle_def (k₀ k : ℝ) :
    optimalMixingAngle k₀ k = (Real.pi / (4 * k₀)) * (k + k₀) := by
  unfold optimalMixingAngle
  rfl

/-- Value of the optimal gauge-invariant spread $\Omega_I[\theta_{\mathrm{opt}}'] =
\frac{a\pi}{16 k_0}$ for $k_0 > 0$. -/
theorem spreadOmegaI1D_optimal {a k₀ : ℝ} (hk₀ : 0 < k₀) :
    spreadOmegaI1D a k₀ (fun _ : ℝ ↦ Real.pi / (4 * k₀)) = (a * Real.pi) / (16 * k₀) := by
  unfold spreadOmegaI1D
  simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hk₀.ne', hpi]
  ring

/-- Uniqueness of the linear interpolation $\theta(k) = \frac{\pi}{4k_0}(k + k_0)$ among all
solutions continuous on $[-k_0, k_0]$ and $C^2$ on $(-k_0, k_0)$ with $\theta''(k) = 0$ on
$(-k_0, k_0)$ satisfying $\theta(-k_0) = 0$ and $\theta(k_0) = \pi/2$ (Eq. (11)). -/
theorem optimal_mixing_unique_of_stationary {k₀ : ℝ} (hk₀ : 0 < k₀) {θ θ' : ℝ → ℝ}
    (hθ_cont : ContinuousOn θ (Set.Icc (-k₀) k₀))
    (hθ : ∀ k ∈ Set.Ioo (-k₀) k₀, HasDerivAt θ (θ' k) k)
    (hθ' : ∀ k ∈ Set.Ioo (-k₀) k₀, HasDerivAt θ' 0 k)
    (hleft : θ (-k₀) = 0) (hright : θ k₀ = Real.pi / 2) :
    ∀ k ∈ Set.Icc (-k₀) k₀, θ k = optimalMixingAngle k₀ k := by
  obtain ⟨c, hc⟩ : ∃ c : ℝ, ∀ k ∈ Set.Ioo (-k₀) k₀, θ' k = c :=
    isOpen_Ioo.exists_is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun k hk ↦ (hθ' k hk).differentiableAt.differentiableWithinAt)
      (fun k hk ↦ (hθ' k hk).deriv)
  let f : ℝ → ℝ := fun t ↦ θ t - c * t
  have hlin : ∀ k ∈ Set.Icc (-k₀) k₀, f k = f (-k₀) := by
    intro k hk
    have hf_cont : ContinuousOn f (Set.Icc (-k₀) k) :=
      (hθ_cont.mono (Set.Icc_subset_Icc_right hk.2)).sub
        (continuous_const.mul continuous_id).continuousOn
    have hf_deriv : ∀ t ∈ Set.Ioo (-k₀) k, HasDerivAt f 0 t := fun t ht ↦ by
      have ht_oo : t ∈ Set.Ioo (-k₀) k₀ := ⟨ht.1, lt_of_lt_of_le ht.2 hk.2⟩
      have h1 := hθ t ht_oo
      rw [hc t ht_oo] at h1
      have h2 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact (h1.sub h2).congr_deriv (sub_self c)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hk.1 hf_cont hf_deriv
      intervalIntegrable_const
    simp only [intervalIntegral.integral_zero] at hftc
    linarith
  have hc_val : c = Real.pi / (4 * k₀) := by
    have hr := hlin k₀ (Set.right_mem_Icc.mpr (by linarith))
    simp only [f, hleft, hright] at hr
    have h2 : c * (2 * k₀) = Real.pi / 2 := by linarith
    field_simp [hk₀.ne'] at h2 ⊢
    linarith
  intro k hk
  have hk_eq := hlin k hk
  simp only [f, hleft, hc_val] at hk_eq
  unfold optimalMixingAngle
  linarith

/-- Global variational optimality of the linear interpolation slope $\theta_{\mathrm{opt}}'(k) =
\frac{\pi}{4k_0}$: for every mixing profile $\theta$ continuous on $[-k_0, k_0]$ and
differentiable on $(-k_0, k_0)$ ($a > 0, k_0 > 0$) with $\theta(-k_0) = 0$ and $\theta(k_0) =
\pi/2$, $\Omega_I[\theta'] \ge \Omega_I[\theta_{\mathrm{opt}}'] = \frac{a\pi}{16 k_0}$. -/
theorem optimal_mixing_global_min {a k₀ : ℝ} (ha : 0 < a) (hk₀ : 0 < k₀)
    {θ θ' : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Set.Icc (-k₀) k₀))
    (hθ : ∀ k ∈ Set.Ioo (-k₀) k₀, HasDerivAt θ (θ' k) k)
    (hint : IntervalIntegrable θ' volume (-k₀) k₀)
    (hint_sq : IntervalIntegrable (fun k : ℝ ↦ (θ' k) ^ 2) volume (-k₀) k₀)
    (hleft : θ (-k₀) = 0) (hright : θ k₀ = Real.pi / 2) :
    spreadOmegaI1D a k₀ (fun _ : ℝ ↦ Real.pi / (4 * k₀)) ≤ spreadOmegaI1D a k₀ θ' := by
  let c : ℝ := Real.pi / (4 * k₀)
  have hftc : ∫ k in (-k₀)..k₀, θ' k = Real.pi / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hθ_cont hθ hint,
      hright, hleft, sub_zero]
  have hsq_nonneg :
      0 ≤ ∫ k in (-k₀)..k₀, (θ' k - c) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by linarith) (fun k _ ↦ sq_nonneg (θ' k - c))
  have hexpand :
      (∫ k in (-k₀)..k₀, (θ' k - c) ^ 2) =
      (∫ k in (-k₀)..k₀, (θ' k) ^ 2) - 2 * c * (∫ k in (-k₀)..k₀, θ' k) +
        ∫ _ in (-k₀)..k₀, c ^ 2 := by
    have hfn : (fun k : ℝ ↦ (θ' k - c) ^ 2) =
        fun k : ℝ ↦ ((θ' k) ^ 2 - (2 * c) * θ' k) + c ^ 2 := by
      ext k
      ring
    rw [hfn, intervalIntegral.integral_add (hint_sq.sub (hint.const_mul (2 * c)))
      intervalIntegrable_const, intervalIntegral.integral_sub hint_sq (hint.const_mul (2 * c)),
      intervalIntegral.integral_const_mul]
  rw [hexpand, hftc] at hsq_nonneg
  have hc_int : (∫ _ in (-k₀)..k₀, c ^ 2) = c * (Real.pi / 2) := by
    simp only [intervalIntegral.integral_const, sub_neg_eq_add, smul_eq_mul, c]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp [hk₀.ne', hpi]
    ring
  rw [hc_int] at hsq_nonneg
  have hle_int : (∫ _ in (-k₀)..k₀, c ^ 2) ≤ ∫ k in (-k₀)..k₀, (θ' k) ^ 2 := by
    linarith
  unfold spreadOmegaI1D
  have hpref : 0 ≤ a / (2 * Real.pi) := by positivity
  exact mul_le_mul_of_nonneg_left hle_int hpref

/-- Reduction of the gauge-invariant spread integral
$\Omega_I = \frac{a}{4\pi} \int_{-\pi/a}^{\pi/a}
\mathrm{Tr}(\partial_k P_\theta(k)\,\partial_k P_\theta(k))\,dk$ (Eq. `eq:Omega_I`) to
`spreadOmegaI1D a k₀ θ'` when $0 < k_0 \le \pi/a$ and $\theta'(k) = 0$ for $|k| > k_0$. -/
theorem spreadOmegaI1D_eq_trace_integral {M : ℕ} (hM : 1 ≤ M) {a k₀ : ℝ} (ha : 0 < a)
    (hk₀ : 0 < k₀) (hk₀_le : k₀ ≤ Real.pi / a) {θ θ' : ℝ → ℝ}
    (hint : IntervalIntegrable (fun k : ℝ ↦ (θ' k) ^ 2) volume (-Real.pi / a) (Real.pi / a))
    (hsupp : ∀ k : ℝ, k₀ < |k| → θ' k = 0) :
    ((a / (4 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi / a)..(Real.pi / a),
        (inner ℂ (supplementalBandState M θ k)
            ((firstDerivDisentangledProjector M θ θ' k *
              firstDerivDisentangledProjector M θ θ' k) (supplementalBandState M θ k)) +
          inner ℂ (orthogonalBandState M θ k)
            ((firstDerivDisentangledProjector M θ θ' k *
              firstDerivDisentangledProjector M θ θ' k) (orthogonalBandState M θ k)) +
          ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
            inner ℂ (planeWaveBasis m)
              ((firstDerivDisentangledProjector M θ θ' k *
                firstDerivDisentangledProjector M θ θ' k) (planeWaveBasis m))) =
      (spreadOmegaI1D a k₀ θ' : ℂ) := by
  have htr : (fun k : ℝ ↦
      inner ℂ (supplementalBandState M θ k)
          ((firstDerivDisentangledProjector M θ θ' k *
            firstDerivDisentangledProjector M θ θ' k) (supplementalBandState M θ k)) +
        inner ℂ (orthogonalBandState M θ k)
          ((firstDerivDisentangledProjector M θ θ' k *
            firstDerivDisentangledProjector M θ θ' k) (orthogonalBandState M θ k)) +
        ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
          inner ℂ (planeWaveBasis m)
            ((firstDerivDisentangledProjector M θ θ' k *
              firstDerivDisentangledProjector M θ θ' k) (planeWaveBasis m))) =
      fun k : ℝ ↦ ((2 * (θ' k) ^ 2 : ℝ) : ℂ) := by
    ext k
    simpa [Complex.ofReal_mul, Complex.ofReal_pow] using
      firstDerivDisentangledProjector_sq_trace hM θ θ' k
  rw [htr, intervalIntegral.integral_ofReal]
  have hneg_pi : -Real.pi / a = -(Real.pi / a) := neg_div _ _
  have hpa_pos : 0 < Real.pi / a := div_pos Real.pi_pos ha
  have hle_full : -Real.pi / a ≤ Real.pi / a := by linarith
  have hle_left : -Real.pi / a ≤ -k₀ := by linarith
  have hle_mid : -k₀ ≤ k₀ := by linarith
  have hint_sub : IntervalIntegrable (fun k : ℝ ↦ (θ' k) ^ 2) volume (-k₀) k₀ :=
    hint.mono_set (by
      rw [Set.uIcc_of_le hle_mid, Set.uIcc_of_le hle_full]
      exact Set.Icc_subset_Icc hle_left hk₀_le)
  have hint_l : ∫ k in (-Real.pi / a)..(-k₀), (θ' k) ^ 2 = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    have hne : ∀ᵐ k ∂volume, k ≠ -k₀ := ae_iff.mpr (by simp)
    filter_upwards [hne] with k hk_ne hk_mem
    rw [Set.uIoc_of_le hle_left] at hk_mem
    have hk_lt : k < -k₀ := lt_of_le_of_ne hk_mem.2 hk_ne
    have hlt : k₀ < |k| := by
      rw [abs_of_neg (by linarith)]
      linarith
    rw [hsupp k hlt, zero_pow two_ne_zero]
  have hint_r : ∫ k in k₀..(Real.pi / a), (θ' k) ^ 2 = 0 := by
    refine intervalIntegral.integral_zero_ae ?_
    refine Filter.Eventually.of_forall fun k hk_mem ↦ ?_
    rw [Set.uIoc_of_le hk₀_le] at hk_mem
    have hlt : k₀ < |k| := by
      rw [abs_of_pos (lt_trans hk₀ hk_mem.1)]
      exact hk_mem.1
    rw [hsupp k hlt, zero_pow two_ne_zero]
  have hsplit : ∫ k in (-Real.pi / a)..(Real.pi / a), (θ' k) ^ 2 =
      ∫ k in (-k₀)..k₀, (θ' k) ^ 2 := by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [Set.uIcc_of_le hle_left, Set.uIcc_of_le hle_full]
        exact Set.Icc_subset_Icc le_rfl (by linarith)))
      hint_sub
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hint.mono_set (by
        rw [Set.uIcc_of_le (by linarith : -Real.pi / a ≤ k₀), Set.uIcc_of_le hle_full]
        exact Set.Icc_subset_Icc le_rfl hk₀_le))
      (hint.mono_set (by
        rw [Set.uIcc_of_le hk₀_le, Set.uIcc_of_le hle_full]
        exact Set.Icc_subset_Icc (by linarith) le_rfl))
    rw [hint_l, zero_add] at h1
    rw [← h2, h1, hint_r, add_zero]
  rw [intervalIntegral.integral_const_mul, hsplit]
  unfold spreadOmegaI1D
  push_cast
  ring

/-- End-to-end uniqueness from Euler--Lagrange projector stationarity: if $\theta$ is continuous
on $[-k_0, k_0]$, $C^2$ on $(-k_0, k_0)$, and $[\partial_k^2 P_\theta(k), P_\theta(k)] = 0$ for
all $k \in (-k_0, k_0)$ ($N = 2M \ge 2$, $k_0 > 0$) with $\theta(-k_0) = 0$ and $\theta(k_0) =
\pi/2$, then $\theta(k) = \frac{\pi}{4k_0}(k + k_0)$ identically on $[-k_0, k_0]$. -/
theorem optimal_mixing_unique_of_commutator_zero {M : ℕ} (hM : 1 ≤ M) {k₀ : ℝ} (hk₀ : 0 < k₀)
    {θ θ' θ'' : ℝ → ℝ} (hθ_cont : ContinuousOn θ (Set.Icc (-k₀) k₀))
    (hθ : ∀ k ∈ Set.Ioo (-k₀) k₀, HasDerivAt θ (θ' k) k)
    (hθ' : ∀ k ∈ Set.Ioo (-k₀) k₀, HasDerivAt θ' (θ'' k) k)
    (hcomm : ∀ k ∈ Set.Ioo (-k₀) k₀,
      opCommutator (secondDerivDisentangledProjector M θ θ' θ'' k)
        (disentangledProjector M θ k) = 0)
    (hleft : θ (-k₀) = 0) (hright : θ k₀ = Real.pi / 2) :
    ∀ k ∈ Set.Icc (-k₀) k₀, θ k = optimalMixingAngle k₀ k := by
  have hθ''0 : ∀ k ∈ Set.Ioo (-k₀) k₀, θ'' k = 0 := fun k hk ↦
    (commutator_secondDeriv_eq_zero_iff hM θ θ' θ'' k).mp (hcomm k hk)
  have hθ'0 : ∀ k ∈ Set.Ioo (-k₀) k₀, HasDerivAt θ' 0 k := fun k hk ↦ by
    simpa [hθ''0 k hk] using hθ' k hk
  exact optimal_mixing_unique_of_stationary hk₀ hθ_cont hθ hθ'0 hleft hright

/-- Non-vacuity witness for the 1D analytic disentanglement problem ($a = 1$, $M = 1$,
$k_0 = \pi/4 < \pi/a$): the clamped piecewise linear profile $\theta$ jointly satisfies global
continuity, $C^2$ regularity and projector differentiability away from $\pm k_0$, vanishing
Euler--Lagrange commutator $[\partial_k^2 P_\theta, P_\theta] = 0$, boundary agreement
$P_\theta = P_{\mathrm{ent}}$ on the outer constant tails, trace reduction of $\Omega_I$, exact
minimum value $\Omega_I = \frac{1}{4}$, and global minimality against all admissible competitors. -/
theorem disentanglement1D_joint_satisfiability :
    let a : ℝ := 1
    let M : ℕ := 1
    let k₀ : ℝ := Real.pi / 4
    let θ : ℝ → ℝ := fun k ↦
      if k < -k₀ then 0 else if k ≤ k₀ then optimalMixingAngle k₀ k else Real.pi / 2
    let θ' : ℝ → ℝ := fun k ↦ if -k₀ ≤ k ∧ k ≤ k₀ then Real.pi / (4 * k₀) else 0
    let θ'' : ℝ → ℝ := fun _ ↦ 0
    0 < a ∧ 0 < k₀ ∧ 1 ≤ M ∧ k₀ < Real.pi / a ∧
      Continuous θ ∧ ContinuousOn θ (Set.Icc (-k₀) k₀) ∧
      (∀ k ∈ Set.Ioo (-k₀) k₀, HasDerivAt θ (θ' k) k ∧ HasDerivAt θ' (θ'' k) k) ∧
      (∀ k : ℝ, k₀ < |k| → HasDerivAt θ (θ' k) k ∧ HasDerivAt θ' (θ'' k) k ∧ θ' k = 0) ∧
      (∀ k : ℝ, k ≠ -k₀ → k ≠ k₀ →
        HasDerivAt (disentangledProjector M θ) (firstDerivDisentangledProjector M θ θ' k) k ∧
        HasDerivAt (firstDerivDisentangledProjector M θ θ')
          (secondDerivDisentangledProjector M θ θ' θ'' k) k) ∧
      (∀ k : ℝ, opCommutator (secondDerivDisentangledProjector M θ θ' θ'' k)
        (disentangledProjector M θ k) = 0) ∧
      ((∀ k ≤ -k₀, θ k = 0 ∧ disentangledProjector M θ k = entangledProjector M k) ∧
        (∀ k ≥ k₀, θ k = Real.pi / 2) ∧
        (∀ k > k₀, disentangledProjector M θ k = entangledProjector M k)) ∧
      (((a / (4 * Real.pi) : ℝ) : ℂ) * ∫ k in (-Real.pi / a)..(Real.pi / a),
          (inner ℂ (supplementalBandState M θ k)
              ((firstDerivDisentangledProjector M θ θ' k *
                firstDerivDisentangledProjector M θ θ' k) (supplementalBandState M θ k)) +
            inner ℂ (orthogonalBandState M θ k)
              ((firstDerivDisentangledProjector M θ θ' k *
                firstDerivDisentangledProjector M θ θ' k) (orthogonalBandState M θ k)) +
            ∑ m ∈ Finset.Icc (-(M : ℤ) + 1) ((M : ℤ) - 1),
              inner ℂ (planeWaveBasis m)
                ((firstDerivDisentangledProjector M θ θ' k *
                  firstDerivDisentangledProjector M θ θ' k) (planeWaveBasis m))) =
        (spreadOmegaI1D a k₀ θ' : ℂ)) ∧
      spreadOmegaI1D a k₀ θ' = (a * Real.pi) / (16 * k₀) ∧
      (∀ {ψ ψ' : ℝ → ℝ}, ContinuousOn ψ (Set.Icc (-k₀) k₀) →
        (∀ k ∈ Set.Ioo (-k₀) k₀, HasDerivAt ψ (ψ' k) k) →
        IntervalIntegrable ψ' volume (-k₀) k₀ →
        IntervalIntegrable (fun k ↦ (ψ' k) ^ 2) volume (-k₀) k₀ →
        ψ (-k₀) = 0 → ψ k₀ = Real.pi / 2 → spreadOmegaI1D a k₀ θ' ≤ spreadOmegaI1D a k₀ ψ') := by
  intro a M k₀ θ θ' θ''
  have ha : 0 < a := by dsimp only [a]; norm_num
  have hk₀ : 0 < k₀ := by dsimp only [k₀]; positivity
  have hk₀_lt : k₀ < Real.pi / a := by dsimp only [a, k₀]; linarith [Real.pi_pos]
  have hopt_neg : optimalMixingAngle k₀ (-k₀) = 0 := by simp [optimalMixingAngle]
  have hopt_pos : optimalMixingAngle k₀ k₀ = Real.pi / 2 := by
    simp only [optimalMixingAngle]; field_simp [hk₀.ne']; ring
  have hθ_eq : θ = fun k ↦ min (Real.pi / 2) (max 0 (optimalMixingAngle k₀ k)) := by
    ext k; dsimp only [θ]
    have hpos_slope : 0 < Real.pi / (4 * k₀) := by positivity
    have hpi2 : (0 : ℝ) ≤ Real.pi / 2 := by positivity
    by_cases h1 : k < -k₀
    · have hlt : optimalMixingAngle k₀ k < 0 := mul_neg_of_pos_of_neg hpos_slope (by linarith)
      simp [h1, hlt.le, hpi2]
    · by_cases h2 : k ≤ k₀
      · have hlo : 0 ≤ optimalMixingAngle k₀ k := mul_nonneg hpos_slope.le (by linarith)
        have hhi : optimalMixingAngle k₀ k ≤ Real.pi / 2 := by
          have : optimalMixingAngle k₀ k ≤ optimalMixingAngle k₀ k₀ := by
            unfold optimalMixingAngle; nlinarith [hpos_slope]
          linarith [hopt_pos]
        simp [h1, h2, hlo, hhi]
      · have hgt : Real.pi / 2 < optimalMixingAngle k₀ k := by
          have : optimalMixingAngle k₀ k₀ < optimalMixingAngle k₀ k := by
            unfold optimalMixingAngle; nlinarith [hpos_slope]
          linarith [hopt_pos]
        simp [h1, h2, hpi2.trans hgt.le, hgt.le]
  have hcont : Continuous θ := by
    rw [hθ_eq]; unfold optimalMixingAngle; fun_prop
  have hderiv_oo :
      ∀ k ∈ Set.Ioo (-k₀) k₀, HasDerivAt θ (θ' k) k ∧ HasDerivAt θ' (θ'' k) k := by
    intro k hk
    have hev : Set.Ioo (-k₀) k₀ ∈ nhds k := isOpen_Ioo.mem_nhds hk
    have hθ_loc : θ =ᶠ[nhds k] optimalMixingAngle k₀ := by
      filter_upwards [hev] with t ht; dsimp only [θ]
      simp only [not_lt.mpr ht.1.le, ht.2.le, ↓reduceIte]
    have hθ'_loc : θ' =ᶠ[nhds k] fun _ ↦ Real.pi / (4 * k₀) := by
      filter_upwards [hev] with t ht; dsimp only [θ']
      simp only [ht.1.le, ht.2.le, and_self, ↓reduceIte]
    have hd_opt : HasDerivAt (optimalMixingAngle k₀) (Real.pi / (4 * k₀)) k := by
      have h1 : HasDerivAt (fun t : ℝ ↦ t + k₀) 1 k := by
        simpa using (hasDerivAt_id k).add_const k₀
      have h2 : HasDerivAt (fun t : ℝ ↦ (Real.pi / (4 * k₀)) * (t + k₀))
          (Real.pi / (4 * k₀)) k := by
        simpa using h1.const_mul (Real.pi / (4 * k₀))
      exact h2
    have hθ'k : θ' k = Real.pi / (4 * k₀) := by
      dsimp only [θ']; simp only [hk.1.le, hk.2.le, and_self, ↓reduceIte]
    exact ⟨hθ'k ▸ hd_opt.congr_of_eventuallyEq hθ_loc,
      (hasDerivAt_const k (Real.pi / (4 * k₀))).congr_of_eventuallyEq hθ'_loc⟩
  have hderiv_out :
      ∀ k : ℝ, k₀ < |k| → HasDerivAt θ (θ' k) k ∧ HasDerivAt θ' (θ'' k) k ∧ θ' k = 0 := by
    intro k hk
    have hθ'k : θ' k = 0 := ite_eq_right_iff.mpr fun ⟨h1, h2⟩ ↦
      absurd (abs_le.mpr ⟨h1, h2⟩) (not_le.mpr hk)
    rcases lt_abs.mp hk with hgt | hlt
    · have hev : Set.Ioi k₀ ∈ nhds k := isOpen_Ioi.mem_nhds hgt
      have hθ_loc : θ =ᶠ[nhds k] fun _ ↦ Real.pi / 2 := by
        filter_upwards [hev] with t ht; dsimp only [θ]
        have ht_gt : k₀ < t := ht
        simp only [show ¬ t < -k₀ by linarith, not_le.mpr ht_gt, ↓reduceIte]
      have hθ'_loc : θ' =ᶠ[nhds k] fun _ ↦ 0 := by
        filter_upwards [hev] with t ht; dsimp only [θ']
        exact ite_eq_right_iff.mpr fun ⟨_, h2⟩ ↦ absurd h2 (not_le.mpr ht)
      exact ⟨hθ'k ▸ (hasDerivAt_const k (Real.pi / 2)).congr_of_eventuallyEq hθ_loc,
        (hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq hθ'_loc, hθ'k⟩
    · have hev : Set.Iio (-k₀) ∈ nhds k := isOpen_Iio.mem_nhds (by linarith : k < -k₀)
      have hθ_loc : θ =ᶠ[nhds k] fun _ ↦ 0 := by
        filter_upwards [hev] with t ht; dsimp only [θ]
        simp only [Set.mem_Iio.mp ht, ↓reduceIte]
      have hθ'_loc : θ' =ᶠ[nhds k] fun _ ↦ 0 := by
        filter_upwards [hev] with t ht; dsimp only [θ']
        exact ite_eq_right_iff.mpr fun ⟨h1, _⟩ ↦ absurd h1 (not_le.mpr ht)
      exact ⟨hθ'k ▸ (hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq hθ_loc,
        (hasDerivAt_const k (0 : ℝ)).congr_of_eventuallyEq hθ'_loc, hθ'k⟩
  have hproj_deriv : ∀ k : ℝ, k ≠ -k₀ → k ≠ k₀ →
      HasDerivAt (disentangledProjector M θ) (firstDerivDisentangledProjector M θ θ' k) k ∧
      HasDerivAt (firstDerivDisentangledProjector M θ θ')
        (secondDerivDisentangledProjector M θ θ' θ'' k) k := by
    intro k hk1 hk2
    have hd : HasDerivAt θ (θ' k) k ∧ HasDerivAt θ' (θ'' k) k := by
      rcases lt_or_gt_of_ne hk1 with hlt1 | hgt1
      · have h_abs : k₀ < |k| := by rw [abs_of_neg (by linarith)]; linarith
        exact ⟨(hderiv_out k h_abs).1, (hderiv_out k h_abs).2.1⟩
      · rcases lt_or_gt_of_ne hk2 with hlt2 | hgt2
        · exact hderiv_oo k ⟨hgt1, hlt2⟩
        · have h_abs : k₀ < |k| := by rw [abs_of_pos (by linarith)]; exact hgt2
          exact ⟨(hderiv_out k h_abs).1, (hderiv_out k h_abs).2.1⟩
    exact ⟨hasDerivAt_disentangledProjector M hd.1,
      hasDerivAt_firstDerivDisentangledProjector M hd.1 hd.2⟩
  have hleft_bdy : ∀ k ≤ -k₀, θ k = 0 ∧ disentangledProjector M θ k = entangledProjector M k := by
    intro k hk
    have hθk : θ k = 0 := by
      dsimp only [θ]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · simp [show -k₀ ≤ k₀ by linarith, hopt_neg]
      · simp only [hlt, ↓reduceIte]
    exact ⟨hθk, disentangledProjector_eq_entangledProjector_of_angle_zero hθk (by linarith)⟩
  have hright_θ : ∀ k ≥ k₀, θ k = Real.pi / 2 := by
    intro k hk
    dsimp only [θ]
    rcases eq_or_lt_of_le hk with rfl | hgt
    · simp [show ¬ k₀ < -k₀ by linarith, hopt_pos]
    · simp only [show ¬ k < -k₀ by linarith, not_le.mpr hgt, ↓reduceIte]
  have hspread_eq :
      spreadOmegaI1D a k₀ θ' = spreadOmegaI1D a k₀ (fun _ : ℝ ↦ Real.pi / (4 * k₀)) := by
    unfold spreadOmegaI1D; congr 1
    refine intervalIntegral.integral_congr fun k hk ↦ ?_
    rw [Set.uIcc_of_le (by linarith : -k₀ ≤ k₀)] at hk
    dsimp only [θ']; simp only [hk.1, hk.2, and_self, ↓reduceIte]
  have hint_sq :
      IntervalIntegrable (fun k : ℝ ↦ (θ' k) ^ 2) volume (-Real.pi / a) (Real.pi / a) := by
    have hmeas : Measurable (fun k : ℝ ↦ (θ' k) ^ 2) :=
      (Measurable.ite measurableSet_Icc measurable_const measurable_const).pow_const 2
    refine (intervalIntegrable_const (c := (Real.pi / (4 * k₀)) ^ 2)).mono_fun
      hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun k ↦ ?_)
    dsimp only [θ']; split_ifs <;> simp [sq_nonneg]
  refine ⟨ha, hk₀, le_rfl, hk₀_lt, hcont, hcont.continuousOn, hderiv_oo, hderiv_out,
    hproj_deriv, fun k ↦ (commutator_secondDeriv_eq_zero_iff le_rfl θ θ' θ'' k).mpr rfl,
    ⟨hleft_bdy, hright_θ, fun k hk ↦
      disentangledProjector_eq_entangledProjector_of_angle_pi_div_two
        (hright_θ k hk.le) (lt_trans hk₀ hk)⟩,
    spreadOmegaI1D_eq_trace_integral le_rfl ha hk₀ hk₀_lt.le hint_sq
      (fun k hk ↦ (hderiv_out k hk).2.2),
    hspread_eq.trans (spreadOmegaI1D_optimal hk₀), fun hψ_cont hψ hint hint_sq h0 hpi2 ↦
      hspread_eq ▸ optimal_mixing_global_min ha hk₀ hψ_cont hψ hint hint_sq h0 hpi2⟩

end TwoStateDisentanglement

section Exact1DWannier

/-- Exact closed-form 1D disentangled vacuum Wannier function $W(x)$ (Eq. `eqn:exact 1d`,
extended continuously across its removable singularities $x = 0$ and $x = \pm \frac{\pi}{4k_0}$),
for supercell lattice constant $a > 0$, mixing half-width $k_0 > 0$, and $N \ge 1$ bands
($G_0 = 2\pi / a$). -/
noncomputable def disentangledWannier1D (a k₀ : ℝ) (N : ℕ) (x : ℝ) : ℝ :=
  let G₀ := 2 * Real.pi / a
  let Q₀ := (N : ℝ) * G₀ / 2
  let α := Real.pi / (4 * k₀)
  let normFac := (1 / (2 * Real.pi)) * Real.sqrt (a / (N : ℝ))
  if x = 0 then
    normFac * (2 * (Q₀ - k₀) + 2 / α)
  else if x = α ∨ x = -α then
    normFac * ((Real.sin ((Q₀ - k₀) * α) + (Real.pi / 2) * Real.cos ((Q₀ - k₀) * α)) / α)
  else
    normFac *
      (Real.sin ((Q₀ - k₀) * x) * (2 / x - 2 * x / (x ^ 2 - α ^ 2)) -
        Real.cos ((Q₀ + k₀) * x) * ((Real.pi / (2 * k₀)) / (x ^ 2 - α ^ 2)))

/-- Verbatim agreement of `disentangledWannier1D` with Eq. `eqn:exact 1d` (`submission.tex:224-235`)
for all $x \notin \{0, \pm \frac{\pi}{4k_0}\}$. -/
theorem disentangledWannier1D_eq_formula (a k₀ : ℝ) (N : ℕ) {x : ℝ}
    (hx0 : x ≠ 0) (hx_pos : x ≠ Real.pi / (4 * k₀)) (hx_neg : x ≠ -(Real.pi / (4 * k₀))) :
    disentangledWannier1D a k₀ N x =
      ((1 / (2 * Real.pi)) * Real.sqrt (a / (N : ℝ))) *
        (Real.sin (((N : ℝ) * (2 * Real.pi / a) / 2 - k₀) * x) *
            (2 / x - 2 * x / (x ^ 2 - (Real.pi / (4 * k₀)) ^ 2)) -
          Real.cos (((N : ℝ) * (2 * Real.pi / a) / 2 + k₀) * x) *
            ((Real.pi / (2 * k₀)) / (x ^ 2 - (Real.pi / (4 * k₀)) ^ 2))) := by
  unfold disentangledWannier1D
  have hor : ¬ (x = Real.pi / (4 * k₀) ∨ x = -(Real.pi / (4 * k₀))) :=
    not_or.mpr ⟨hx_pos, hx_neg⟩
  simp only [hx0, hor, ↓reduceIte]

/-- Even parity $W(-x) = W(x)$ of the 1D disentangled vacuum Wannier function on $\mathbb{R}$. -/
theorem disentangledWannier1D_even (a k₀ : ℝ) (N : ℕ) (x : ℝ) :
    disentangledWannier1D a k₀ N (-x) = disentangledWannier1D a k₀ N x := by
  unfold disentangledWannier1D
  by_cases hx0 : x = 0
  · subst hx0
    simp
  · have hnx0 : -x ≠ 0 := neg_ne_zero.mpr hx0
    by_cases hsing : x = Real.pi / (4 * k₀) ∨ x = -(Real.pi / (4 * k₀))
    · have hnsing : -x = Real.pi / (4 * k₀) ∨ -x = -(Real.pi / (4 * k₀)) := by
        rcases hsing with h1 | h2
        · exact Or.inr (by linarith)
        · exact Or.inl (by linarith)
      simp only [hx0, hnx0, hsing, hnsing, ↓reduceIte]
    · have hnsing : ¬ (-x = Real.pi / (4 * k₀) ∨ -x = -(Real.pi / (4 * k₀))) := by
        rintro (h1 | h2)
        · exact hsing (Or.inr (by linarith))
        · exact hsing (Or.inl (by linarith))
      simp only [hx0, hnx0, hsing, hnsing, ↓reduceIte]
      congr 1
      have hsin : Real.sin (((N : ℝ) * (2 * Real.pi / a) / 2 - k₀) * -x) =
          -Real.sin (((N : ℝ) * (2 * Real.pi / a) / 2 - k₀) * x) := by
        rw [mul_neg, Real.sin_neg]
      have hcos : Real.cos (((N : ℝ) * (2 * Real.pi / a) / 2 + k₀) * -x) =
          Real.cos (((N : ℝ) * (2 * Real.pi / a) / 2 + k₀) * x) := by
        rw [mul_neg, Real.cos_neg]
      rw [hsin, hcos]
      ring

/-- Algebraic $O(1/x^2)$ decay bound for the 1D disentangled Wannier function: for $a > 0$,
$k_0 > 0$, $N \ge 1$, and all $|x| \ge 2 \alpha$ ($\alpha = \frac{\pi}{4k_0}$),
$|W(x)| \le \frac{C}{x^2}$ where
$C = \frac{1}{2\pi}\sqrt{\frac{a}{N}} \cdot 4\alpha = \frac{1}{2 k_0}\sqrt{\frac{a}{N}}$. -/
theorem disentangledWannier1D_decay_bound {a k₀ : ℝ} (ha : 0 < a) (hk₀ : 0 < k₀)
    {N : ℕ} (hN : 1 ≤ N) {x : ℝ} (hx : 2 * (Real.pi / (4 * k₀)) ≤ |x|) :
    |disentangledWannier1D a k₀ N x| ≤
      (((1 / (2 * Real.pi)) * Real.sqrt (a / (N : ℝ))) *
        (4 * (Real.pi / (4 * k₀)))) / x ^ 2 := by
  let α : ℝ := Real.pi / (4 * k₀)
  have hα_pos : 0 < α := by positivity
  have hx_abs : 2 * α ≤ |x| := hx
  have hx_pos : 0 < |x| := by linarith
  have hx0 : x ≠ 0 := abs_pos.mp hx_pos
  have hx_ne1 : x ≠ α := by
    intro h
    rw [h, abs_of_pos hα_pos] at hx_abs
    linarith
  have hx_ne2 : x ≠ -α := by
    intro h
    rw [h, abs_neg, abs_of_pos hα_pos] at hx_abs
    linarith
  rw [disentangledWannier1D_eq_formula a k₀ N hx0 hx_ne1 hx_ne2]
  have hden_ge : (3 / 4 : ℝ) * x ^ 2 ≤ x ^ 2 - α ^ 2 := by
    have h4α : 4 * α ^ 2 ≤ x ^ 2 := by
      have : (2 * α) ^ 2 ≤ |x| ^ 2 := pow_le_pow_left₀ (by positivity) hx_abs 2
      rw [sq_abs] at this
      linarith
    linarith
  have hden_pos : 0 < x ^ 2 - α ^ 2 := by
    have : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
    linarith
  have hfrac_combine : 2 / x - 2 * x / (x ^ 2 - α ^ 2) =
      (-2 * α ^ 2) / (x * (x ^ 2 - α ^ 2)) := by
    field_simp [hx0, hden_pos.ne']
    ring
  have hpi2k : Real.pi / (2 * k₀) = 2 * α := by
    simp only [α]
    field_simp [hk₀.ne']
    ring
  rw [hfrac_combine, hpi2k, abs_mul]
  have hnorm_nonneg : 0 ≤ (1 / (2 * Real.pi)) * Real.sqrt (a / (N : ℝ)) := by positivity
  rw [abs_of_nonneg hnorm_nonneg]
  have htri :
      |Real.sin (((N : ℝ) * (2 * Real.pi / a) / 2 - k₀) * x) *
          ((-2 * α ^ 2) / (x * (x ^ 2 - α ^ 2))) -
        Real.cos (((N : ℝ) * (2 * Real.pi / a) / 2 + k₀) * x) *
          ((2 * α) / (x ^ 2 - α ^ 2))| ≤
      |(-2 * α ^ 2) / (x * (x ^ 2 - α ^ 2))| + |(2 * α) / (x ^ 2 - α ^ 2)| := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul]
    calc |Real.sin (((N : ℝ) * (2 * Real.pi / a) / 2 - k₀) * x)| *
          |(-2 * α ^ 2) / (x * (x ^ 2 - α ^ 2))| +
        |Real.cos (((N : ℝ) * (2 * Real.pi / a) / 2 + k₀) * x)| *
          |(2 * α) / (x ^ 2 - α ^ 2)|
      _ ≤ 1 * |(-2 * α ^ 2) / (x * (x ^ 2 - α ^ 2))| +
          1 * |(2 * α) / (x ^ 2 - α ^ 2)| := by
        gcongr
        · exact Real.abs_sin_le_one _
        · exact Real.abs_cos_le_one _
      _ = _ := by ring
  have hterm1 : |(-2 * α ^ 2) / (x * (x ^ 2 - α ^ 2))| ≤ ((4 / 3) * α) / x ^ 2 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_neg (by norm_num : (-2 : ℝ) < 0), neg_neg,
      abs_of_nonneg (sq_nonneg α), abs_of_pos hden_pos,
      div_le_div_iff₀ (mul_pos hx_pos hden_pos) (sq_pos_of_ne_zero hx0)]
    have h1 : 2 * α * ((3 / 4 : ℝ) * x ^ 2) ≤ |x| * (x ^ 2 - α ^ 2) :=
      mul_le_mul hx_abs hden_ge (by positivity) hx_pos.le
    nlinarith [sq_nonneg α]
  have hterm2 : |(2 * α) / (x ^ 2 - α ^ 2)| ≤ ((8 / 3) * α) / x ^ 2 := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * α), abs_of_pos hden_pos,
      div_le_div_iff₀ hden_pos (sq_pos_of_ne_zero hx0)]
    nlinarith
  have hsum_le : |(-2 * α ^ 2) / (x * (x ^ 2 - α ^ 2))| + |(2 * α) / (x ^ 2 - α ^ 2)| ≤
      (4 * α) / x ^ 2 := by
    have h4 : ((4 / 3) * α) / x ^ 2 + ((8 / 3) * α) / x ^ 2 = (4 * α) / x ^ 2 := by
      rw [← add_div]; congr 1; ring
    linarith [hterm1, hterm2]
  exact (mul_le_mul_of_nonneg_left (htri.trans hsum_le) hnorm_nonneg).trans_eq (by ring)

/-- Global continuity of the 1D disentangled vacuum Wannier function $W : \mathbb{R} \to
\mathbb{R}$ across all removable singularities $x = 0$ and $x = \pm \frac{\pi}{4k_0}$. -/
theorem disentangledWannier1D_continuous {a k₀ : ℝ} (ha : 0 < a) (hk₀ : 0 < k₀) (N : ℕ) :
    Continuous (disentangledWannier1D a k₀ N) := by
  let G₀ : ℝ := 2 * Real.pi / a
  let Q₀ : ℝ := (N : ℝ) * G₀ / 2
  let α : ℝ := Real.pi / (4 * k₀)
  let normFac : ℝ := (1 / (2 * Real.pi)) * Real.sqrt (a / (N : ℝ))
  have hα_pos : 0 < α := by positivity
  have hα_ne : α ≠ 0 := hα_pos.ne'
  have hkα : k₀ * α = Real.pi / 4 := by simp only [α]; field_simp [hk₀.ne']
  have h2α : Real.pi / (2 * k₀) = 2 * α := by simp only [α]; field_simp [hk₀.ne']; ring
  let g : ℝ → ℝ := fun t ↦
    -2 * t * Real.sin ((Q₀ - k₀) * t) - 2 * α * Real.cos ((Q₀ + k₀) * t)
  have hg_α : g α = 0 := by
    simp only [g]
    have h1 : (Q₀ - k₀) * α = Q₀ * α - Real.pi / 4 := by linarith
    have h2 : (Q₀ + k₀) * α = Q₀ * α + Real.pi / 4 := by linarith
    rw [h1, h2, Real.sin_sub, Real.cos_add, Real.sin_pi_div_four, Real.cos_pi_div_four]; ring
  let g'α : ℝ :=
    -2 * Real.sin ((Q₀ - k₀) * α) - 2 * α * (Q₀ - k₀) * Real.cos ((Q₀ - k₀) * α) +
      2 * α * (Q₀ + k₀) * Real.sin ((Q₀ + k₀) * α)
  have hg_deriv_α : HasDerivAt g g'α α := by
    have hd_lin : HasDerivAt (fun t : ℝ ↦ -2 * t) (-2) α := by
      simpa using (hasDerivAt_id α).const_mul (-2 : ℝ)
    have hd_sin := Real.hasDerivAt_sin ((Q₀ - k₀) * α) |>.comp α
      ((hasDerivAt_id α).const_mul (Q₀ - k₀))
    have hd_cos := (Real.hasDerivAt_cos ((Q₀ + k₀) * α) |>.comp α
      ((hasDerivAt_id α).const_mul (Q₀ + k₀))).const_mul (2 * α)
    exact ((hd_lin.mul hd_sin).sub hd_cos).congr_deriv
      (by simp only [g'α, Function.comp_apply]; ring)
  have hg'α_simp :
      g'α = -2 * Real.sin ((Q₀ - k₀) * α) + Real.pi * Real.cos ((Q₀ - k₀) * α) := by
    have h1 : (Q₀ - k₀) * α = Q₀ * α - Real.pi / 4 := by linarith
    have h2 : (Q₀ + k₀) * α = Q₀ * α + Real.pi / 4 := by linarith
    have h4k : 4 * k₀ * α = Real.pi := by linarith
    simp only [g'α]; rw [h1, h2, Real.cos_sub, Real.sin_add, Real.sin_pi_div_four,
      Real.cos_pi_div_four]
    linear_combination (Real.cos (Q₀ * α) * (√2 / 2) + Real.sin (Q₀ * α) * (√2 / 2)) * h4k
  have hcont_at_0 : ContinuousAt (disentangledWannier1D a k₀ N) 0 := by
    rw [continuousAt_iff_punctured_nhds]
    have hnhds : ∀ᶠ x in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ,
        disentangledWannier1D a k₀ N x =
          normFac * (2 * (Q₀ - k₀) * Real.sinc ((Q₀ - k₀) * x) + g x / (x ^ 2 - α ^ 2)) := by
      have hopen : IsOpen ({α, -α} : Set ℝ)ᶜ :=
        (isClosed_singleton.union isClosed_singleton).isOpen_compl
      have hmem : ({α, -α} : Set ℝ)ᶜ ∈ nhds (0 : ℝ) := hopen.mem_nhds <| by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hα_ne.symm, by linarith⟩
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx_not_α hx_ne0
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_not_α
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx_ne0
      rw [disentangledWannier1D_eq_formula a k₀ N hx_ne0 hx_not_α.1 hx_not_α.2]
      have hden_ne : x ^ 2 - α ^ 2 ≠ 0 := fun h0 ↦ by
        rcases mul_eq_zero.mp (by linarith : (x - α) * (x + α) = 0) with h1 | h2
        · exact hx_not_α.1 (sub_eq_zero.mp h1)
        · exact hx_not_α.2 (eq_neg_of_add_eq_zero_left h2)
      have hsinc_eq : Real.sin ((Q₀ - k₀) * x) * (2 / x) =
          2 * (Q₀ - k₀) * Real.sinc ((Q₀ - k₀) * x) := by
        by_cases hq : Q₀ - k₀ = 0
        · simp [hq]
        · rw [Real.sinc_of_ne_zero (mul_ne_zero hq hx_ne0)]; field_simp [hq, hx_ne0]
      change normFac *
          (Real.sin ((Q₀ - k₀) * x) * (2 / x - 2 * x / (x ^ 2 - α ^ 2)) -
            Real.cos ((Q₀ + k₀) * x) * ((Real.pi / (2 * k₀)) / (x ^ 2 - α ^ 2))) =
        normFac * (2 * (Q₀ - k₀) * Real.sinc ((Q₀ - k₀) * x) + g x / (x ^ 2 - α ^ 2))
      rw [h2α, show Real.sin ((Q₀ - k₀) * x) * (2 / x - 2 * x / (x ^ 2 - α ^ 2)) -
          Real.cos ((Q₀ + k₀) * x) * ((2 * α) / (x ^ 2 - α ^ 2)) =
        Real.sin ((Q₀ - k₀) * x) * (2 / x) + g x / (x ^ 2 - α ^ 2) by
          simp only [g]; field_simp [hx_ne0, hden_ne]; ring, hsinc_eq]
    rw [Filter.tendsto_congr' hnhds]
    have hlim_rhs : Filter.Tendsto
        (fun x : ℝ ↦ normFac * (2 * (Q₀ - k₀) * Real.sinc ((Q₀ - k₀) * x) + g x / (x ^ 2 - α ^ 2)))
        (nhds (0 : ℝ)) (nhds (disentangledWannier1D a k₀ N 0)) := by
      have hval0 : disentangledWannier1D a k₀ N 0 =
          normFac * (2 * (Q₀ - k₀) * Real.sinc ((Q₀ - k₀) * 0) + g 0 / (0 ^ 2 - α ^ 2)) := by
        unfold disentangledWannier1D; dsimp only [normFac, Q₀, G₀, α, g]
        simp only [↓reduceIte, mul_zero, Real.sinc_zero, mul_one, Real.sin_zero, Real.cos_zero]
        congr 1; field_simp [hα_ne]; ring
      rw [hval0]
      have hg_cont : Continuous g := by unfold g; fun_prop
      have hden0 : (0 : ℝ) ^ 2 - α ^ 2 ≠ 0 := by nlinarith [sq_pos_of_ne_zero hα_ne]
      refine ContinuousAt.tendsto ?_; fun_prop (disch := assumption)
    exact hlim_rhs.mono_left nhdsWithin_le_nhds
  have hcont_at_α : ContinuousAt (disentangledWannier1D a k₀ N) α := by
    rw [continuousAt_iff_punctured_nhds]
    have hnhds : ∀ᶠ x in nhdsWithin α {α}ᶜ,
        disentangledWannier1D a k₀ N x =
          normFac * (Real.sin ((Q₀ - k₀) * x) * (2 / x) + slope g α x * (1 / (x + α))) := by
      have hopen : IsOpen ({0, -α} : Set ℝ)ᶜ :=
        (isClosed_singleton.union isClosed_singleton).isOpen_compl
      have hmem : ({0, -α} : Set ℝ)ᶜ ∈ nhds α := hopen.mem_nhds <| by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hα_ne, by linarith⟩
      filter_upwards [nhdsWithin_le_nhds hmem, self_mem_nhdsWithin] with x hx_not0 hx_neα
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hx_not0
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx_neα
      rw [disentangledWannier1D_eq_formula a k₀ N hx_not0.1 hx_neα hx_not0.2]
      have hx_sub : x - α ≠ 0 := sub_ne_zero.mpr hx_neα
      have hx_add : x + α ≠ 0 := fun h0 ↦ hx_not0.2 (eq_neg_of_add_eq_zero_left h0)
      have hden_ne : x ^ 2 - α ^ 2 ≠ 0 :=
        (show x ^ 2 - α ^ 2 = (x - α) * (x + α) by ring) ▸ mul_ne_zero hx_sub hx_add
      change normFac *
          (Real.sin ((Q₀ - k₀) * x) * (2 / x - 2 * x / (x ^ 2 - α ^ 2)) -
            Real.cos ((Q₀ + k₀) * x) * ((Real.pi / (2 * k₀)) / (x ^ 2 - α ^ 2))) =
        normFac * (Real.sin ((Q₀ - k₀) * x) * (2 / x) + slope g α x * (1 / (x + α)))
      rw [h2α, slope_def_field, hg_α, sub_zero]; simp only [g]
      field_simp [hx_not0.1, hx_sub, hx_add, hden_ne]; ring
    rw [Filter.tendsto_congr' hnhds]
    have hvalα : disentangledWannier1D a k₀ N α =
        normFac * (Real.sin ((Q₀ - k₀) * α) * (2 / α) + g'α * (1 / (α + α))) := by
      unfold disentangledWannier1D; dsimp only
      rw [ite_eq_right (fun h ↦ absurd h hα_ne),
        ite_eq_left (Or.inl (rfl : α = Real.pi / (4 * k₀))), hg'α_simp]
      congr 1
      change (Real.sin ((Q₀ - k₀) * α) + Real.pi / 2 * Real.cos ((Q₀ - k₀) * α)) / α =
        Real.sin ((Q₀ - k₀) * α) * (2 / α) +
          (-2 * Real.sin ((Q₀ - k₀) * α) + Real.pi * Real.cos ((Q₀ - k₀) * α)) * (1 / (α + α))
      field_simp [hα_ne]; ring
    rw [hvalα]
    have hsl : Filter.Tendsto (slope g α) (nhdsWithin α {α}ᶜ) (nhds g'α) :=
      hasDerivAt_iff_tendsto_slope.mp hg_deriv_α
    have hsin_t : Filter.Tendsto (fun x : ℝ ↦ Real.sin ((Q₀ - k₀) * x) * (2 / x))
        (nhdsWithin α {α}ᶜ) (nhds (Real.sin ((Q₀ - k₀) * α) * (2 / α))) :=
      (ContinuousAt.tendsto (by fun_prop (disch := assumption))).mono_left nhdsWithin_le_nhds
    have h2α_ne : α + α ≠ 0 := by linarith
    have hadd_t : Filter.Tendsto (fun x : ℝ ↦ (1 : ℝ) / (x + α))
        (nhdsWithin α {α}ᶜ) (nhds ((1 : ℝ) / (α + α))) :=
      (ContinuousAt.tendsto (by fun_prop (disch := assumption))).mono_left nhdsWithin_le_nhds
    exact tendsto_const_nhds.mul (hsin_t.add (hsl.mul hadd_t))
  have hcont_at_neg_α : ContinuousAt (disentangledWannier1D a k₀ N) (-α) := by
    have hev : disentangledWannier1D a k₀ N = fun x : ℝ ↦ disentangledWannier1D a k₀ N (-x) :=
      funext fun x ↦ (disentangledWannier1D_even a k₀ N x).symm
    rw [hev]
    exact (by simpa using hcont_at_α : ContinuousAt (disentangledWannier1D a k₀ N) (-(-α))).comp
      continuous_neg.continuousAt
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx0 : x = 0; · subst hx0; exact hcont_at_0
  by_cases hx1 : x = α; · subst hx1; exact hcont_at_α
  by_cases hx2 : x = -α; · subst hx2; exact hcont_at_neg_α
  have hopen : IsOpen ({0, α, -α} : Set ℝ)ᶜ :=
    (isClosed_singleton.union (isClosed_singleton.union isClosed_singleton)).isOpen_compl
  have heq : Set.EqOn (disentangledWannier1D a k₀ N)
      (fun t : ℝ ↦ normFac * (Real.sin ((Q₀ - k₀) * t) * (2 / t - 2 * t / (t ^ 2 - α ^ 2)) -
        Real.cos ((Q₀ + k₀) * t) * ((Real.pi / (2 * k₀)) / (t ^ 2 - α ^ 2))))
      ({0, α, -α} : Set ℝ)ᶜ := fun t ht ↦ by
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ht
    exact disentangledWannier1D_eq_formula a k₀ N ht.1 ht.2.1 ht.2.2
  have hden_x : x ^ 2 - α ^ 2 ≠ 0 := fun h0 ↦ by
    rcases mul_eq_zero.mp (by linarith : (x - α) * (x + α) = 0) with h1 | h2
    · exact hx1 (sub_eq_zero.mp h1)
    · exact hx2 (eq_neg_of_add_eq_zero_left h2)
  have hcont_f : ContinuousAt (fun t : ℝ ↦ normFac *
      (Real.sin ((Q₀ - k₀) * t) * (2 / t - 2 * t / (t ^ 2 - α ^ 2)) -
        Real.cos ((Q₀ + k₀) * t) * ((Real.pi / (2 * k₀)) / (t ^ 2 - α ^ 2)))) x := by
    fun_prop (disch := assumption)
  exact hcont_f.congr_of_eventuallyEq
    (Filter.eventuallyEq_of_mem (hopen.mem_nhds (by simp [hx0, hx1, hx2])) heq)

/-- Finite second moment of the 1D disentangled vacuum Wannier function: for every $a > 0$,
$k_0 > 0$, and $N \ge 1$, the second-moment integrand $x \mapsto x^2 W(x)^2$ is Lebesgue
integrable on $\mathbb{R}$ (curing the canonical $1/x$ divergence). -/
theorem disentangledWannier1D_finite_second_moment {a k₀ : ℝ} (ha : 0 < a) (hk₀ : 0 < k₀)
    {N : ℕ} (hN : 1 ≤ N) :
    Integrable (fun x : ℝ ↦ x ^ 2 * (disentangledWannier1D a k₀ N x) ^ 2) volume := by
  let α : ℝ := Real.pi / (4 * k₀)
  let R : ℝ := max 1 (2 * α)
  let C : ℝ := ((1 / (2 * Real.pi)) * Real.sqrt (a / (N : ℝ))) * (4 * α)
  have hR_ge_2α : 2 * α ≤ R := le_max_right 1 (2 * α)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left 1 (2 * α))
  have hcont_int : Continuous (fun x : ℝ ↦ x ^ 2 * (disentangledWannier1D a k₀ N x) ^ 2) :=
    (continuous_id.pow 2).mul ((disentangledWannier1D_continuous ha hk₀ N).pow 2)
  have htail_Ioi : IntegrableOn
      (fun x : ℝ ↦ x ^ 2 * (disentangledWannier1D a k₀ N x) ^ 2) (Set.Ioi R) volume := by
    refine ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) hR_pos).const_mul
        (C ^ 2)).mono' hcont_int.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have hx_pos : 0 < x := lt_trans hR_pos hx
    have hx_abs : 2 * α ≤ |x| := by rw [abs_of_pos hx_pos]; linarith [show R < x from hx]
    have hsq : (disentangledWannier1D a k₀ N x) ^ 2 ≤ (C / x ^ 2) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (disentangledWannier1D_decay_bound ha hk₀ hN hx_abs) 2
    rw [Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left hsq (sq_nonneg x)).trans_eq ?_
    rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
    field_simp [hx_pos.ne']
  have htail_Iic : IntegrableOn
      (fun x : ℝ ↦ x ^ 2 * (disentangledWannier1D a k₀ N x) ^ 2) (Set.Iic (-R)) volume := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding
      (f := fun x : ℝ ↦ x ^ 2 * (disentangledWannier1D a k₀ N x) ^ 2) (s := Set.Ioi R)
    rw [show (Neg.neg : ℝ → ℝ) ⁻¹' Set.Ioi R = Set.Iio (-R) by ext x; simp [lt_neg]] at hcomp
    have hIio : IntegrableOn
        (fun x : ℝ ↦ x ^ 2 * (disentangledWannier1D a k₀ N x) ^ 2) (Set.Iio (-R)) volume :=
      (hcomp.mpr htail_Ioi).congr_fun (fun x _ ↦ by simp [disentangledWannier1D_even])
        measurableSet_Iio
    exact hIio.congr_set_ae Iio_ae_eq_Iic.symm
  have hunion1 : IntegrableOn
      (fun x : ℝ ↦ x ^ 2 * (disentangledWannier1D a k₀ N x) ^ 2) (Set.Iic R) volume := by
    rw [← Set.Iic_union_Ioc_eq_Iic (by linarith : -R ≤ R)]
    exact htail_Iic.union hcont_int.integrableOn_Ioc
  refine integrableOn_univ.mp ?_
  rw [← Set.Iic_union_Ioi]
  exact hunion1.union htail_Ioi

end Exact1DWannier

end Papers.arxiv_2603_14105
