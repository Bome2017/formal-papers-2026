module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guang Lin, Christian Moya, Di Qi, Xuda Ye,
   "Jeffreys Flow: Robust Boltzmann Generators for Rare Event Sampling via Parallel Tempering
   Distillation", arXiv:2604.05303 (v1), https://arxiv.org/abs/2604.05303. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Path Integral Monte Carlo Normal Modes and Mode Truncation

This module formalizes the Path Integral Monte Carlo (PIMC) discrete ring-polymer formulation,
the normal-mode Fourier transformation, its exact orthogonality and harmonic interaction
diagonalization, physics-informed low-frequency mode truncation, and the decoupled classical
Gaussian approximation studied in the Jeffreys Flow framework.

## Main declarations

* `Papers.«arxiv-2604.05303».ringPolymerHarmonic` and
  `Papers.«arxiv-2604.05303».ringPolymerPotential`: the discrete imaginary-time ring-polymer
  harmonic interaction $\frac{N}{2\beta} \sum_{j=1}^N \|x_j - x_{j+1}\|^2$ and full discretized
  Euclidean action potential $U_N(x_{1:N})$.
* `Papers.«arxiv-2604.05303».normalModeMatrix` and `Papers.«arxiv-2604.05303».ringPolymerFreq`:
  the normal-mode orthogonal transformation matrix elements $c_{j,k}$ and intrinsic ring-polymer
  frequencies $\omega_k$ for even bead number $N = 2m$.
* `Papers.«arxiv-2604.05303».normalModeMatrix_orthogonality` and
  `Papers.«arxiv-2604.05303».normalModeMatrix_row_orthogonality`: column and row orthogonality
  $\frac{\beta}{2m} \sum_{j=1}^{2m} c_{j,k} c_{j,k'} = \delta_{k,k'}$ and
  $\frac{\beta}{2m} \sum_{k=0}^{2m-1} c_{j,k} c_{j',k} = \delta_{j,j'}$.
* `Papers.«arxiv-2604.05303».toNormalModes`, `Papers.«arxiv-2604.05303».fromNormalModes`,
  `Papers.«arxiv-2604.05303».fromNormalModes_toNormalModes`, and
  `Papers.«arxiv-2604.05303».toNormalModes_fromNormalModes`: forward and inverse normal-mode
  coordinate transforms and their mutual inversion identities.
* `Papers.«arxiv-2604.05303».ringPolymerHarmonic_eq_normalModeHarmonic` and
  `Papers.«arxiv-2604.05303».ringPolymerPotential_eq_normalModePotential`: exact diagonalization
  $\frac{2m}{2\beta} \sum_{j=1}^{2m} \|x_j - x_{j+1}\|^2 = \frac{1}{2} \sum_{k=0}^{2m-1}
  \omega_k^2 \|\xi_k\|^2$ of the stiff harmonic interaction and the normal-mode representation of
  $U_N$ (together with $d$-dimensional vector extensions
  `ringPolymerHarmonicVec_eq_normalModeHarmonicVec` and
  `ringPolymerPotentialVec_eq_normalModePotentialVec`).
* `Papers.«arxiv-2604.05303».pimcModeTruncatedFlow`,
  `Papers.«arxiv-2604.05303».pimcClassicalApproxPotential`,
  `Papers.«arxiv-2604.05303».exp_neg_pimcClassicalApproxPotential_eq_mul_prod`,
  `Papers.«arxiv-2604.05303».exp_neg_pimcClassicalApproxPotential_eq_mul_prod_erase`,
  `Papers.«arxiv-2604.05303».normalModePotential_eq_beta_mul_of_high_zero`, and
  `Papers.«arxiv-2604.05303».normalModePotential_eq_beta_mul_classicalApprox_of_centroid`:
  physics-informed low-frequency mode truncation, decoupled Gaussian factorization of the
  classical approximation, and exact pure-centroid potential relation.

## Source correspondence

* Section VI.A (`\label{section: PIMC}`), Eq. (23) (`\label{eq: UNx}`): `ringPolymerHarmonic`,
  `ringPolymerPotential`, `ringPolymerHarmonicVec`, `ringPolymerPotentialVec`.
* Section VI.A, Eq. (24) and normal-mode orthogonality: `normalModeMatrix`,
  `normalModeMatrix_orthogonality`, `normalModeMatrix_row_orthogonality`, `toNormalModes`,
  `fromNormalModes`, `fromNormalModes_toNormalModes`, `toNormalModes_fromNormalModes`.
* Section VI.A, Eqs. (25)-(26): `ringPolymerFreq`, `normalModeHarmonic`,
  `ringPolymerHarmonic_eq_normalModeHarmonic`, `normalModePotential`,
  `ringPolymerPotential_eq_normalModePotential`.
* Section VI.B, Physics-informed mode truncation and classical decoupled approximation:
  `pimcModeTruncatedFlow`, `pimcClassicalApproxPotential`,
  `pimcClassicalApproxPotential_eq_sum_erase`,
  `exp_neg_pimcClassicalApproxPotential_eq_mul_prod`,
  `exp_neg_pimcClassicalApproxPotential_eq_mul_prod_erase`,
  `normalModePotential_eq_beta_mul_of_high_zero`,
  `normalModePotential_eq_beta_mul_classicalApprox_of_centroid`,
  `normalModePotential_eq_classicalApprox_of_centroid`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2604_05303

variable {α : Type*}

/-! ### Section VI.A: Discrete Ring-Polymer Potential and Normal Mode Transformation -/

/-- The integer frequency index $\lfloor (k + 1) / 2 \rfloor$ of the $k$-th normal mode in an
even-bead ring polymer ($N = 2m$): mode $0$ has frequency index $0$, paired sine/cosine modes
$2r - 1$ and $2r$ share frequency index $r$, and the Nyquist mode $2m - 1$ has frequency index
$m$. -/
def normalModeFreqIndex (k : ℕ) : ℕ := (k + 1) / 2

theorem normalModeFreqIndex_def (k : ℕ) : normalModeFreqIndex k = (k + 1) / 2 := by rfl

@[simp, grind =]
theorem normalModeFreqIndex_zero : normalModeFreqIndex 0 = 0 := by rfl

/-- For an even mode index $k = 2r$, `normalModeFreqIndex k` equals $k / 2 = r$. -/
theorem normalModeFreqIndex_of_even {k : ℕ} (hk : k % 2 = 0) :
    normalModeFreqIndex k = k / 2 := by
  dsimp [normalModeFreqIndex]; omega

/-- For mode index $k = 2m - 1$ with $0 < m$, `normalModeFreqIndex k` equals the Nyquist frequency
index $m$. -/
theorem normalModeFreqIndex_nyquist {m : ℕ} (hm : 0 < m) :
    normalModeFreqIndex (2 * m - 1) = m := by
  dsimp [normalModeFreqIndex]; omega

/-- For any $k \in \mathrm{Fin}(2m)$, the frequency index satisfies
$\mathrm{normalModeFreqIndex}(k) \le m$. -/
theorem normalModeFreqIndex_le {m : ℕ} (k : Fin (2 * m)) :
    normalModeFreqIndex (k : ℕ) ≤ m := by
  have hk := k.isLt; dsimp [normalModeFreqIndex]; omega

/-- The angular frequency step $\theta_k = \frac{2\pi \,\mathrm{freq}(k)}{2m}$ per bead for the
$k$-th normal mode of a $2m$-bead ring polymer. -/
noncomputable def normalModeAngle (m : ℕ) (k : Fin (2 * m)) : ℝ :=
  2 * Real.pi * (normalModeFreqIndex (k : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ)

@[simp, grind =]
theorem normalModeAngle_def (m : ℕ) (k : Fin (2 * m)) :
    normalModeAngle m k =
      2 * Real.pi * (normalModeFreqIndex (k : ℕ) : ℝ) / ((2 * m : ℕ) : ℝ) := by rfl

/-- The normal-mode orthogonal transformation matrix elements $c_{j,k}$ for an even number of
beads $N = 2m$ at inverse temperature $\beta$:
* $c_{j,0} = 1 / \sqrt{\beta}$,
* $c_{j,2m-1} = (-1)^j / \sqrt{\beta}$,
* $c_{j,2r-1} = \sqrt{2 / \beta} \sin(2\pi r j / (2m))$ for odd $0 < k < 2m - 1$,
* $c_{j,2r} = \sqrt{2 / \beta} \cos(2\pi r j / (2m))$ for even $0 < k < 2m - 1$. -/
noncomputable def normalModeMatrix (β : ℝ) (m : ℕ) (j : ℕ) (k : Fin (2 * m)) : ℝ :=
  if (k : ℕ) = 0 then 1 / Real.sqrt β
  else if (k : ℕ) = 2 * m - 1 then (-1 : ℝ) ^ j / Real.sqrt β
  else if (k : ℕ) % 2 = 1 then
    Real.sqrt (2 / β) *
      Real.sin (2 * Real.pi * ((((k : ℕ) + 1) / 2 : ℕ) : ℝ) * (j : ℝ) / ((2 * m : ℕ) : ℝ))
  else
    Real.sqrt (2 / β) *
      Real.cos (2 * Real.pi * (((k : ℕ) / 2 : ℕ) : ℝ) * (j : ℝ) / ((2 * m : ℕ) : ℝ))

@[simp, grind =]
theorem normalModeMatrix_def (β : ℝ) (m : ℕ) (j : ℕ) (k : Fin (2 * m)) :
    normalModeMatrix β m j k =
      if (k : ℕ) = 0 then 1 / Real.sqrt β
      else if (k : ℕ) = 2 * m - 1 then (-1 : ℝ) ^ j / Real.sqrt β
      else if (k : ℕ) % 2 = 1 then
        Real.sqrt (2 / β) *
          Real.sin (2 * Real.pi * ((((k : ℕ) + 1) / 2 : ℕ) : ℝ) * (j : ℝ) / ((2 * m : ℕ) : ℝ))
      else
        Real.sqrt (2 / β) *
          Real.cos (2 * Real.pi * (((k : ℕ) / 2 : ℕ) : ℝ) * (j : ℝ) / ((2 * m : ℕ) : ℝ)) := by
  rfl

/-- Unified trigonometric representation of `normalModeMatrix` in terms of `normalModeAngle m k`:
interior odd modes are sine waves $\sqrt{2 / \beta} \sin(\theta_k j)$, while mode $0$, mode
$2m - 1$, and interior even modes are cosine waves $a_k \cos(\theta_k j)$. -/
theorem normalModeMatrix_eq_trig (β : ℝ) {m : ℕ} (hm : 0 < m) (j : ℕ) (k : Fin (2 * m)) :
    normalModeMatrix β m j k =
      if (k : ℕ) = 0 then (1 / Real.sqrt β) * Real.cos (normalModeAngle m k * (j : ℝ))
      else if (k : ℕ) = 2 * m - 1 then (1 / Real.sqrt β) * Real.cos (normalModeAngle m k * (j : ℝ))
      else if (k : ℕ) % 2 = 1 then Real.sqrt (2 / β) * Real.sin (normalModeAngle m k * (j : ℝ))
      else Real.sqrt (2 / β) * Real.cos (normalModeAngle m k * (j : ℝ)) := by
  dsimp [normalModeMatrix, normalModeAngle]
  split_ifs with h0 hnyq hodd
  · rw [h0, normalModeFreqIndex_zero, Nat.cast_zero, mul_zero, zero_div, zero_mul, Real.cos_zero,
      mul_one]
  · rw [hnyq, normalModeFreqIndex_nyquist hm]
    have hangle : 2 * Real.pi * (m : ℝ) / ((2 * m : ℕ) : ℝ) * (j : ℝ) = (j : ℝ) * Real.pi := by
      push_cast
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
      field_simp
    rw [hangle, Real.cos_nat_mul_pi]; ring
  · congr 2; dsimp [normalModeFreqIndex]; ring
  · have heven : (k : ℕ) % 2 = 0 := by omega
    rw [normalModeFreqIndex_of_even heven]; congr 2; ring

/-- The intrinsic ring-polymer frequencies $\omega_k$ governing the normal modes of an even-bead
ring polymer ($N = 2m$): $\omega_0 = 0$ and
$\omega_k = \frac{4m}{\beta} \sin\left(\frac{\mathrm{freq}(k)\,\pi}{2m}\right)$. -/
noncomputable def ringPolymerFreq (β : ℝ) (m : ℕ) (k : Fin (2 * m)) : ℝ :=
  (2 * ((2 * m : ℕ) : ℝ) / β) *
    Real.sin ((normalModeFreqIndex (k : ℕ) : ℝ) * Real.pi / ((2 * m : ℕ) : ℝ))

@[simp, grind =]
theorem ringPolymerFreq_def (β : ℝ) (m : ℕ) (k : Fin (2 * m)) :
    ringPolymerFreq β m k =
      (2 * ((2 * m : ℕ) : ℝ) / β) *
        Real.sin ((normalModeFreqIndex (k : ℕ) : ℝ) * Real.pi / ((2 * m : ℕ) : ℝ)) := by rfl

/-- The centroid normal mode $k = 0$ has zero intrinsic ring-polymer frequency ($\omega_0 = 0$). -/
theorem ringPolymerFreq_zero (β : ℝ) {m : ℕ} (k : Fin (2 * m)) (hk : (k : ℕ) = 0) :
    ringPolymerFreq β m k = 0 := by
  rw [ringPolymerFreq_def, hk, normalModeFreqIndex_zero]; simp

/-- Paired sine and cosine modes $2r - 1$ and $2r$ share the same intrinsic ring-polymer frequency
$\omega_{2r-1} = \omega_{2r} = \frac{2(2m)}{\beta} \sin\left(\frac{r\pi}{2m}\right)$. -/
theorem ringPolymerFreq_odd_eq_even (β : ℝ) {m : ℕ} (k₁ k₂ : Fin (2 * m)) {r : ℕ}
    (hk₁ : (k₁ : ℕ) = 2 * r - 1) (hk₂ : (k₂ : ℕ) = 2 * r) (hr : 0 < r) :
    ringPolymerFreq β m k₁ = ringPolymerFreq β m k₂ := by
  have hfreq : normalModeFreqIndex (k₁ : ℕ) = normalModeFreqIndex (k₂ : ℕ) := by
    rw [hk₁, hk₂]; dsimp [normalModeFreqIndex]; omega
  rw [ringPolymerFreq_def, ringPolymerFreq_def, hfreq]

private theorem cos_two_mul_eq_one_sub_two_sin_sq (x : ℝ) :
    Real.cos (2 * x) = 1 - 2 * Real.sin x ^ 2 := by
  rw [Real.cos_two_mul']; linarith [Real.sin_sq_add_cos_sq x]

/-- Key trigonometric identity linking the dimensionless squared ring-polymer frequency
$(\frac{\beta}{2m} \omega_k)^2$ to $2(1 - \cos \theta_k)$. -/
theorem sq_mul_ringPolymerFreq_eq (β : ℝ) (hβ : β ≠ 0) {m : ℕ} (k : Fin (2 * m)) :
    (((β / ((2 * m : ℕ) : ℝ)) * ringPolymerFreq β m k) ^ 2) =
      2 * (1 - Real.cos (normalModeAngle m k)) := by
  by_cases hm : m = 0
  · subst hm; exact Fin.elim0 k
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
    let φ := (normalModeFreqIndex (k : ℕ) : ℝ) * Real.pi / ((2 * m : ℕ) : ℝ)
    have hangle : normalModeAngle m k = 2 * φ := by dsimp [normalModeAngle, φ]; ring
    have hscale : (β / ((2 * m : ℕ) : ℝ)) * ringPolymerFreq β m k = 2 * Real.sin φ := by
      dsimp [ringPolymerFreq, φ]; field_simp
    rw [hscale, hangle, cos_two_mul_eq_one_sub_two_sin_sq]; ring

/-- The normal-mode transformation matrix elements $c_{j,k}$ are $2m$-periodic in the bead index
$j$: $c_{j + 2m, k} = c_{j, k}$. -/
theorem normalModeMatrix_periodic (β : ℝ) (m : ℕ) (j : ℕ) (k : Fin (2 * m)) :
    normalModeMatrix β m (j + 2 * m) k = normalModeMatrix β m j k := by
  by_cases hm : m = 0
  · subst hm; exact Fin.elim0 k
  · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
    have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
    rw [normalModeMatrix_eq_trig β hm_pos (j + 2 * m) k, normalModeMatrix_eq_trig β hm_pos j k]
    have hshift :
        normalModeAngle m k * ((j + 2 * m : ℕ) : ℝ) =
          normalModeAngle m k * (j : ℝ) +
            (normalModeFreqIndex (k : ℕ) : ℝ) * (2 * Real.pi) := by
      dsimp [normalModeAngle]; push_cast; field_simp
    rw [hshift, Real.cos_add_nat_mul_two_pi, Real.sin_add_nat_mul_two_pi]

/-- Pointwise discrete second-difference eigenvalue identity for the normal-mode basis:
$2 c_{j+1,k} - c_{j+2,k} - c_{j,k} = 2(1 - \cos \theta_k) c_{j+1,k} =
(\frac{\beta}{2m} \omega_k)^2 c_{j+1,k}$. -/
theorem normalModeMatrix_second_diff (β : ℝ) {m : ℕ} (hm : 0 < m) (j : ℕ) (k : Fin (2 * m)) :
    2 * normalModeMatrix β m (j + 1) k -
        normalModeMatrix β m (j + 2) k -
        normalModeMatrix β m j k =
      2 * (1 - Real.cos (normalModeAngle m k)) * normalModeMatrix β m (j + 1) k := by
  let θ := normalModeAngle m k
  have hcos :
      Real.cos (θ * ((j + 2 : ℕ) : ℝ)) + Real.cos (θ * (j : ℝ)) =
        2 * Real.cos θ * Real.cos (θ * ((j + 1 : ℕ) : ℝ)) := by
    have h1 : θ * ((j + 2 : ℕ) : ℝ) = θ * ((j + 1 : ℕ) : ℝ) + θ := by push_cast; ring
    have h2 : θ * (j : ℝ) = θ * ((j + 1 : ℕ) : ℝ) - θ := by push_cast; ring
    rw [h1, h2, Real.cos_add, Real.cos_sub]; ring
  have hsin :
      Real.sin (θ * ((j + 2 : ℕ) : ℝ)) + Real.sin (θ * (j : ℝ)) =
        2 * Real.cos θ * Real.sin (θ * ((j + 1 : ℕ) : ℝ)) := by
    have h1 : θ * ((j + 2 : ℕ) : ℝ) = θ * ((j + 1 : ℕ) : ℝ) + θ := by push_cast; ring
    have h2 : θ * (j : ℝ) = θ * ((j + 1 : ℕ) : ℝ) - θ := by push_cast; ring
    rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
  have hcos_scale (a : ℝ) :
      2 * (a * Real.cos (θ * ((j + 1 : ℕ) : ℝ))) -
          a * Real.cos (θ * ((j + 2 : ℕ) : ℝ)) - a * Real.cos (θ * (j : ℝ)) =
        2 * (1 - Real.cos θ) * (a * Real.cos (θ * ((j + 1 : ℕ) : ℝ))) := by
    calc
      2 * (a * Real.cos (θ * ((j + 1 : ℕ) : ℝ))) -
          a * Real.cos (θ * ((j + 2 : ℕ) : ℝ)) - a * Real.cos (θ * (j : ℝ))
        = 2 * a * Real.cos (θ * ((j + 1 : ℕ) : ℝ)) -
            a * (Real.cos (θ * ((j + 2 : ℕ) : ℝ)) + Real.cos (θ * (j : ℝ))) := by ring
      _ = 2 * a * Real.cos (θ * ((j + 1 : ℕ) : ℝ)) -
            a * (2 * Real.cos θ * Real.cos (θ * ((j + 1 : ℕ) : ℝ))) := by rw [hcos]
      _ = 2 * (1 - Real.cos θ) * (a * Real.cos (θ * ((j + 1 : ℕ) : ℝ))) := by ring
  have hsin_scale (a : ℝ) :
      2 * (a * Real.sin (θ * ((j + 1 : ℕ) : ℝ))) -
          a * Real.sin (θ * ((j + 2 : ℕ) : ℝ)) - a * Real.sin (θ * (j : ℝ)) =
        2 * (1 - Real.cos θ) * (a * Real.sin (θ * ((j + 1 : ℕ) : ℝ))) := by
    calc
      2 * (a * Real.sin (θ * ((j + 1 : ℕ) : ℝ))) -
          a * Real.sin (θ * ((j + 2 : ℕ) : ℝ)) - a * Real.sin (θ * (j : ℝ))
        = 2 * a * Real.sin (θ * ((j + 1 : ℕ) : ℝ)) -
            a * (Real.sin (θ * ((j + 2 : ℕ) : ℝ)) + Real.sin (θ * (j : ℝ))) := by ring
      _ = 2 * a * Real.sin (θ * ((j + 1 : ℕ) : ℝ)) -
            a * (2 * Real.cos θ * Real.sin (θ * ((j + 1 : ℕ) : ℝ))) := by rw [hsin]
      _ = 2 * (1 - Real.cos θ) * (a * Real.sin (θ * ((j + 1 : ℕ) : ℝ))) := by ring
  rw [normalModeMatrix_eq_trig β hm (j + 1) k,
    normalModeMatrix_eq_trig β hm (j + 2) k,
    normalModeMatrix_eq_trig β hm j k]
  split_ifs
  · exact hcos_scale (1 / Real.sqrt β)
  · exact hcos_scale (1 / Real.sqrt β)
  · exact hsin_scale (Real.sqrt (2 / β))
  · exact hcos_scale (Real.sqrt (2 / β))

/-- Shift invariance of a finite sum over `Finset.range N` for any $N$-periodic sequence
$f : \mathbb{N} \to \mathbb{R}$. -/
theorem sum_range_shift_one {N : ℕ} {f : ℕ → ℝ} (hper : ∀ j, f (j + N) = f j) :
    (∑ j ∈ Finset.range N, f (j + 1)) = ∑ j ∈ Finset.range N, f j := by
  have h1 := Finset.sum_range_succ f N
  have h2 := Finset.sum_range_succ' f N
  have hN : f N = f 0 := by simpa using hper 0
  linarith

/-- Discrete summation-by-parts identity for any two $N$-periodic sequences $a, b : \mathbb{N} \to
\mathbb{R}$: $\sum_{j=0}^{N-1} (a_{j+1} - a_{j+2})(b_{j+1} - b_{j+2}) =
\sum_{j=0}^{N-1} a_{j+1} (2 b_{j+1} - b_{j+2} - b_j)$. -/
theorem sum_periodic_diff_mul_diff {N : ℕ} {a b : ℕ → ℝ}
    (ha : ∀ j, a (j + N) = a j) (hb : ∀ j, b (j + N) = b j) :
    (∑ j ∈ Finset.range N, (a (j + 1) - a (j + 2)) * (b (j + 1) - b (j + 2))) =
      ∑ j ∈ Finset.range N, a (j + 1) * (2 * b (j + 1) - b (j + 2) - b j) := by
  have hshift2 : (∑ j ∈ Finset.range N, a (j + 2) * b (j + 2)) =
      ∑ j ∈ Finset.range N, a (j + 1) * b (j + 1) :=
    sum_range_shift_one (f := fun j => a (j + 1) * b (j + 1)) (fun j => by
      rw [Nat.add_right_comm j N 1, ha, hb])
  have hshift_cross : (∑ j ∈ Finset.range N, a (j + 2) * b (j + 1)) =
      ∑ j ∈ Finset.range N, a (j + 1) * b j :=
    sum_range_shift_one (f := fun j => a (j + 1) * b j) (fun j => by
      rw [Nat.add_right_comm j N 1, ha, hb])
  have hexp₁ : (∑ j ∈ Finset.range N, (a (j + 1) - a (j + 2)) * (b (j + 1) - b (j + 2))) =
      (∑ j ∈ Finset.range N, a (j + 1) * b (j + 1)) -
        (∑ j ∈ Finset.range N, a (j + 1) * b (j + 2)) -
        (∑ j ∈ Finset.range N, a (j + 2) * b (j + 1)) +
        (∑ j ∈ Finset.range N, a (j + 2) * b (j + 2)) := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hexp₂ : (∑ j ∈ Finset.range N, a (j + 1) * (2 * b (j + 1) - b (j + 2) - b j)) =
      2 * (∑ j ∈ Finset.range N, a (j + 1) * b (j + 1)) -
        (∑ j ∈ Finset.range N, a (j + 1) * b (j + 2)) -
        (∑ j ∈ Finset.range N, a (j + 1) * b j) := by
    rw [Finset.mul_sum]; simp_rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  linarith

/-- Trigonometric sum identity over a full period: for any angle $\alpha$ that is an integer
multiple of $2\pi / N$ with $\cos \alpha \ne 1$, both $\sum_{j=0}^{N-1} \cos(\alpha j) = 0$ and
$\sum_{j=0}^{N-1} \sin(\alpha j) = 0$. -/
private theorem sum_cos_sin_eq_zero_of_periodic {N : ℕ} {α : ℝ}
    (hcos_per : ∀ j : ℕ, Real.cos (α * ((j + N : ℕ) : ℝ)) = Real.cos (α * (j : ℝ)))
    (hsin_per : ∀ j : ℕ, Real.sin (α * ((j + N : ℕ) : ℝ)) = Real.sin (α * (j : ℝ)))
    (hcos_ne : Real.cos α ≠ 1) :
    (∑ j ∈ Finset.range N, Real.cos (α * (j : ℝ))) = 0 ∧
      (∑ j ∈ Finset.range N, Real.sin (α * (j : ℝ))) = 0 := by
  let S := ∑ j ∈ Finset.range N, Real.cos (α * (j : ℝ))
  let T := ∑ j ∈ Finset.range N, Real.sin (α * (j : ℝ))
  have hS_shift : (∑ j ∈ Finset.range N, Real.cos (α * ((j + 1 : ℕ) : ℝ))) = S :=
    sum_range_shift_one (f := fun j => Real.cos (α * (j : ℝ))) hcos_per
  have hT_shift : (∑ j ∈ Finset.range N, Real.sin (α * ((j + 1 : ℕ) : ℝ))) = T :=
    sum_range_shift_one (f := fun j => Real.sin (α * (j : ℝ))) hsin_per
  have hS_rot : Real.cos α * S - Real.sin α * T = S := by
    calc Real.cos α * S - Real.sin α * T
      _ = ∑ j ∈ Finset.range N,
            (Real.cos (α * (j : ℝ)) * Real.cos α - Real.sin (α * (j : ℝ)) * Real.sin α) := by
          dsimp [S, T]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ j ∈ Finset.range N, Real.cos (α * ((j + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hadd : α * ((j + 1 : ℕ) : ℝ) = α * (j : ℝ) + α := by push_cast; ring
          rw [hadd, Real.cos_add]
      _ = S := hS_shift
  have hT_rot : Real.sin α * S + Real.cos α * T = T := by
    calc Real.sin α * S + Real.cos α * T
      _ = ∑ j ∈ Finset.range N,
            (Real.sin (α * (j : ℝ)) * Real.cos α + Real.cos (α * (j : ℝ)) * Real.sin α) := by
          dsimp [S, T]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ∑ j ∈ Finset.range N, Real.sin (α * ((j + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hadd : α * ((j + 1 : ℕ) : ℝ) = α * (j : ℝ) + α := by push_cast; ring
          rw [hadd, Real.sin_add]
      _ = T := hT_shift
  have hdet : (1 - Real.cos α) ^ 2 + Real.sin α ^ 2 = 2 * (1 - Real.cos α) := by
    linarith [Real.sin_sq_add_cos_sq α]
  have hne : 2 * (1 - Real.cos α) ≠ 0 := fun h => hcos_ne (by linarith)
  have hS0 : (2 * (1 - Real.cos α)) * S = 0 := by
    calc (2 * (1 - Real.cos α)) * S
      _ = ((1 - Real.cos α) ^ 2 + Real.sin α ^ 2) * S := by rw [hdet]
      _ = (1 - Real.cos α) * (S - (Real.cos α * S - Real.sin α * T)) -
            Real.sin α * (T - (Real.sin α * S + Real.cos α * T)) := by ring
      _ = 0 := by rw [hS_rot, hT_rot, sub_self, sub_self, mul_zero, mul_zero, sub_self]
  have hT0 : (2 * (1 - Real.cos α)) * T = 0 := by
    calc (2 * (1 - Real.cos α)) * T
      _ = ((1 - Real.cos α) ^ 2 + Real.sin α ^ 2) * T := by rw [hdet]
      _ = Real.sin α * (S - (Real.cos α * S - Real.sin α * T)) +
            (1 - Real.cos α) * (T - (Real.sin α * S + Real.cos α * T)) := by ring
      _ = 0 := by rw [hS_rot, hT_rot, sub_self, sub_self, mul_zero, mul_zero, add_zero]
  exact ⟨(mul_eq_zero.mp hS0).resolve_left hne, (mul_eq_zero.mp hT0).resolve_left hne⟩

/-- Exact column orthogonality of the ring-polymer normal-mode transformation matrix:
for $\beta > 0$, $m > 0$, and any modes $k, k' \in \mathrm{Fin}(2m)$,
$\frac{\beta}{2m} \sum_{j=1}^{2m} c_{j,k} c_{j,k'} = \delta_{k,k'}$. -/
theorem normalModeMatrix_orthogonality {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    (k k' : Fin (2 * m)) :
    (β / ((2 * m : ℕ) : ℝ)) *
        (∑ j ∈ Finset.range (2 * m),
          normalModeMatrix β m (j + 1) k * normalModeMatrix β m (j + 1) k') =
      if k = k' then 1 else 0 := by
  have h2m_pos : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := ne_of_gt h2m_pos
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have hshift_prod : (∑ j ∈ Finset.range (2 * m),
        normalModeMatrix β m (j + 1) k * normalModeMatrix β m (j + 1) k') =
      ∑ j ∈ Finset.range (2 * m), normalModeMatrix β m j k * normalModeMatrix β m j k' :=
    sum_range_shift_one (f := fun j => normalModeMatrix β m j k * normalModeMatrix β m j k')
      (fun j => by rw [normalModeMatrix_periodic, normalModeMatrix_periodic])
  by_cases hfreq : normalModeFreqIndex (k : ℕ) = normalModeFreqIndex (k' : ℕ)
  · rw [hshift_prod]
    by_cases hk0 : (k : ℕ) = 0
    · have hk'0 : (k' : ℕ) = 0 := by
        have : normalModeFreqIndex (k' : ℕ) = 0 := by rw [← hfreq, hk0, normalModeFreqIndex_zero]
        dsimp [normalModeFreqIndex] at this; omega
      have hkk' : k = k' := Fin.ext (hk0.trans hk'0.symm)
      simp only [hkk', ↓reduceIte]
      have hterm : ∀ j ∈ Finset.range (2 * m),
          normalModeMatrix β m j k' * normalModeMatrix β m j k' = 1 / β := by
        intro j _; simp only [normalModeMatrix_def, hk'0, ↓reduceIte]
        rw [div_mul_div_comm, one_mul, Real.mul_self_sqrt (le_of_lt hβ)]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp
    · by_cases hknyq : (k : ℕ) = 2 * m - 1
      · have hk'nyq : (k' : ℕ) = 2 * m - 1 := by
          have : normalModeFreqIndex (k' : ℕ) = m := by
            rw [← hfreq, hknyq, normalModeFreqIndex_nyquist hm]
          have hk'_lt := k'.isLt; dsimp [normalModeFreqIndex] at this; omega
        have hkk' : k = k' := Fin.ext (hknyq.trans hk'nyq.symm)
        have h2m1_ne : 2 * m - 1 ≠ 0 := hknyq ▸ hk0
        simp only [hkk', ↓reduceIte]
        have hterm : ∀ j ∈ Finset.range (2 * m),
            normalModeMatrix β m j k' * normalModeMatrix β m j k' = 1 / β := by
          intro j _; simp only [normalModeMatrix_def, hk'nyq, h2m1_ne, ↓reduceIte]
          rw [div_mul_div_comm, ← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul j),
            Real.mul_self_sqrt (le_of_lt hβ)]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp
      · let r := normalModeFreqIndex (k : ℕ)
        have hr_ge : 1 ≤ r := by dsimp [r, normalModeFreqIndex]; omega
        have hr_lt : r < m := by have := k.isLt; dsimp [r, normalModeFreqIndex]; omega
        have hk'0 : (k' : ℕ) ≠ 0 := fun h => by
          have : r = 0 := by dsimp [r]; rw [hfreq, h, normalModeFreqIndex_zero]
          omega
        have hk'nyq : (k' : ℕ) ≠ 2 * m - 1 := fun h => by
          have : r = m := by dsimp [r]; rw [hfreq, h, normalModeFreqIndex_nyquist hm]
          omega
        let θ := normalModeAngle m k
        have hθ_eq : normalModeAngle m k' = θ := by dsimp [θ, normalModeAngle]; rw [hfreq]
        have h2θ_shift (j : ℕ) : (2 * θ) * ((j + 2 * m : ℕ) : ℝ) =
            (2 * θ) * (j : ℝ) + ((2 * r : ℕ) : ℝ) * (2 * Real.pi) := by
          dsimp [θ, normalModeAngle, r]; push_cast; field_simp
        have h2θ_cos_per (j : ℕ) :
            Real.cos ((2 * θ) * ((j + 2 * m : ℕ) : ℝ)) = Real.cos ((2 * θ) * (j : ℝ)) := by
          rw [h2θ_shift, Real.cos_add_nat_mul_two_pi]
        have h2θ_sin_per (j : ℕ) :
            Real.sin ((2 * θ) * ((j + 2 * m : ℕ) : ℝ)) = Real.sin ((2 * θ) * (j : ℝ)) := by
          rw [h2θ_shift, Real.sin_add_nat_mul_two_pi]
        have hθ_pos : 0 < θ := by
          dsimp [θ, normalModeAngle]
          have : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr_ge
          positivity
        have hθ_lt_pi : θ < Real.pi := by
          dsimp [θ, normalModeAngle]; rw [div_lt_iff₀ h2m_pos]
          have : (r : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hr_lt
          have : 0 < Real.pi := Real.pi_pos
          push_cast; nlinarith
        have hsinθ_pos : 0 < Real.sin θ := Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt_pi
        have hcos2θ_ne : Real.cos (2 * θ) ≠ 1 := by
          rw [cos_two_mul_eq_one_sub_two_sin_sq]; intro h
          have : Real.sin θ = 0 := sq_eq_zero_iff.mp (by linarith)
          linarith
        obtain ⟨hsum_cos2θ, hsum_sin2θ⟩ :=
          sum_cos_sin_eq_zero_of_periodic h2θ_cos_per h2θ_sin_per hcos2θ_ne
        have hsqrt_sq : Real.sqrt (2 / β) * Real.sqrt (2 / β) = 2 / β :=
          Real.mul_self_sqrt (by positivity)
        by_cases hk_odd : (k : ℕ) % 2 = 1
        · by_cases hk'_odd : (k' : ℕ) % 2 = 1
          · have hkk' : k = k' := by apply Fin.ext; dsimp [normalModeFreqIndex] at hfreq; omega
            simp only [hkk', ↓reduceIte]
            have hterm : ∀ j ∈ Finset.range (2 * m),
                normalModeMatrix β m j k' * normalModeMatrix β m j k' =
                  (1 / β) * (1 - Real.cos ((2 * θ) * (j : ℝ))) := by
              intro j _; rw [normalModeMatrix_eq_trig β hm j k']
              simp only [hk'0, hk'nyq, hk'_odd, ↓reduceIte, hθ_eq]
              have h2j : (2 * θ) * (j : ℝ) = 2 * (θ * (j : ℝ)) := by ring
              rw [h2j, cos_two_mul_eq_one_sub_two_sin_sq]
              calc (Real.sqrt (2 / β) * Real.sin (θ * (j : ℝ))) *
                    (Real.sqrt (2 / β) * Real.sin (θ * (j : ℝ)))
                _ = (Real.sqrt (2 / β) * Real.sqrt (2 / β)) * Real.sin (θ * (j : ℝ)) ^ 2 := by ring
                _ = (1 / β) * (1 - (1 - 2 * Real.sin (θ * (j : ℝ)) ^ 2)) := by rw [hsqrt_sq]; ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib,
              hsum_cos2θ, sub_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            field_simp
          · have hkk' : k ≠ k' := fun h => hk'_odd (h ▸ hk_odd)
            simp only [hkk', ↓reduceIte]
            have hterm : ∀ j ∈ Finset.range (2 * m),
                normalModeMatrix β m j k * normalModeMatrix β m j k' =
                  (1 / β) * Real.sin ((2 * θ) * (j : ℝ)) := by
              intro j _; rw [normalModeMatrix_eq_trig β hm j k, normalModeMatrix_eq_trig β hm j k']
              simp only [hk0, hknyq, hk_odd, hk'0, hk'nyq, hk'_odd, ↓reduceIte, hθ_eq]
              have h2j : (2 * θ) * (j : ℝ) = 2 * (θ * (j : ℝ)) := by ring
              rw [h2j, Real.sin_two_mul]
              calc (Real.sqrt (2 / β) * Real.sin (θ * (j : ℝ))) *
                    (Real.sqrt (2 / β) * Real.cos (θ * (j : ℝ)))
                _ = (Real.sqrt (2 / β) * Real.sqrt (2 / β)) *
                      (Real.sin (θ * (j : ℝ)) * Real.cos (θ * (j : ℝ))) := by ring
                _ = (1 / β) * (2 * Real.sin (θ * (j : ℝ)) * Real.cos (θ * (j : ℝ))) := by
                    rw [hsqrt_sq]; ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_sin2θ, mul_zero, mul_zero]
        · by_cases hk'_odd : (k' : ℕ) % 2 = 1
          · have hkk' : k ≠ k' := fun h => hk_odd (h ▸ hk'_odd)
            simp only [hkk', ↓reduceIte]
            have hterm : ∀ j ∈ Finset.range (2 * m),
                normalModeMatrix β m j k * normalModeMatrix β m j k' =
                  (1 / β) * Real.sin ((2 * θ) * (j : ℝ)) := by
              intro j _; rw [normalModeMatrix_eq_trig β hm j k, normalModeMatrix_eq_trig β hm j k']
              simp only [hk0, hknyq, hk_odd, hk'0, hk'nyq, hk'_odd, ↓reduceIte, hθ_eq]
              have h2j : (2 * θ) * (j : ℝ) = 2 * (θ * (j : ℝ)) := by ring
              rw [h2j, Real.sin_two_mul]
              calc (Real.sqrt (2 / β) * Real.cos (θ * (j : ℝ))) *
                    (Real.sqrt (2 / β) * Real.sin (θ * (j : ℝ)))
                _ = (Real.sqrt (2 / β) * Real.sqrt (2 / β)) *
                      (Real.sin (θ * (j : ℝ)) * Real.cos (θ * (j : ℝ))) := by ring
                _ = (1 / β) * (2 * Real.sin (θ * (j : ℝ)) * Real.cos (θ * (j : ℝ))) := by
                    rw [hsqrt_sq]; ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, hsum_sin2θ, mul_zero, mul_zero]
          · have hkk' : k = k' := by apply Fin.ext; dsimp [normalModeFreqIndex] at hfreq; omega
            simp only [hkk', ↓reduceIte]
            have hterm : ∀ j ∈ Finset.range (2 * m),
                normalModeMatrix β m j k' * normalModeMatrix β m j k' =
                  (1 / β) * (1 + Real.cos ((2 * θ) * (j : ℝ))) := by
              intro j _; rw [normalModeMatrix_eq_trig β hm j k']
              simp only [hk'0, hk'nyq, hk'_odd, ↓reduceIte, hθ_eq]
              have h2j : (2 * θ) * (j : ℝ) = 2 * (θ * (j : ℝ)) := by ring
              rw [h2j, Real.cos_two_mul]
              calc (Real.sqrt (2 / β) * Real.cos (θ * (j : ℝ))) *
                    (Real.sqrt (2 / β) * Real.cos (θ * (j : ℝ)))
                _ = (Real.sqrt (2 / β) * Real.sqrt (2 / β)) * Real.cos (θ * (j : ℝ)) ^ 2 := by ring
                _ = (1 / β) * (1 + (2 * Real.cos (θ * (j : ℝ)) ^ 2 - 1)) := by rw [hsqrt_sq]; ring
            rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib,
              hsum_cos2θ, add_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            field_simp
  · have hkk' : k ≠ k' := fun h => hfreq (h ▸ rfl)
    simp only [hkk', ↓reduceIte]
    let IP := ∑ j ∈ Finset.range (2 * m),
      normalModeMatrix β m (j + 1) k * normalModeMatrix β m (j + 1) k'
    have hsbp₁ := sum_periodic_diff_mul_diff (N := 2 * m)
      (a := fun j => normalModeMatrix β m j k) (b := fun j => normalModeMatrix β m j k')
      (fun j => normalModeMatrix_periodic β m j k) (fun j => normalModeMatrix_periodic β m j k')
    have hsbp₂ := sum_periodic_diff_mul_diff (N := 2 * m)
      (a := fun j => normalModeMatrix β m j k') (b := fun j => normalModeMatrix β m j k)
      (fun j => normalModeMatrix_periodic β m j k') (fun j => normalModeMatrix_periodic β m j k)
    have hsymm : (∑ j ∈ Finset.range (2 * m),
          (normalModeMatrix β m (j + 1) k - normalModeMatrix β m (j + 2) k) *
            (normalModeMatrix β m (j + 1) k' - normalModeMatrix β m (j + 2) k')) =
        ∑ j ∈ Finset.range (2 * m),
          (normalModeMatrix β m (j + 1) k' - normalModeMatrix β m (j + 2) k') *
            (normalModeMatrix β m (j + 1) k - normalModeMatrix β m (j + 2) k) :=
      Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have heig₁ : (∑ j ∈ Finset.range (2 * m), normalModeMatrix β m (j + 1) k *
          (2 * normalModeMatrix β m (j + 1) k' -
            normalModeMatrix β m (j + 2) k' - normalModeMatrix β m j k')) =
        2 * (1 - Real.cos (normalModeAngle m k')) * IP := by
      dsimp [IP]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [normalModeMatrix_second_diff β hm j k']; ring
    have heig₂ : (∑ j ∈ Finset.range (2 * m), normalModeMatrix β m (j + 1) k' *
          (2 * normalModeMatrix β m (j + 1) k -
            normalModeMatrix β m (j + 2) k - normalModeMatrix β m j k)) =
        2 * (1 - Real.cos (normalModeAngle m k)) * IP := by
      dsimp [IP]; rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [normalModeMatrix_second_diff β hm j k]; ring
    have heq_eig : 2 * (1 - Real.cos (normalModeAngle m k')) * IP =
        2 * (1 - Real.cos (normalModeAngle m k)) * IP := by
      linarith [hsbp₁, hsbp₂, hsymm, heig₁, heig₂]
    have hangle_mem (q : Fin (2 * m)) : normalModeAngle m q ∈ Set.Icc (0 : ℝ) Real.pi := by
      refine ⟨by dsimp [normalModeAngle]; positivity, ?_⟩
      dsimp [normalModeAngle]; rw [div_le_iff₀ h2m_pos]
      have : (normalModeFreqIndex (q : ℕ) : ℝ) ≤ (m : ℝ) :=
        Nat.cast_le.mpr (normalModeFreqIndex_le q)
      have : 0 < Real.pi := Real.pi_pos
      push_cast; nlinarith
    have hangle_ne : normalModeAngle m k ≠ normalModeAngle m k' := by
      intro h; dsimp [normalModeAngle] at h
      have hpi_ne : 2 * Real.pi ≠ 0 := by positivity
      exact hfreq (Nat.cast_injective (mul_left_cancel₀ hpi_ne ((div_left_inj₀ h2m_ne).mp h)))
    have hcos_ne : Real.cos (normalModeAngle m k) ≠ Real.cos (normalModeAngle m k') :=
      fun h => hangle_ne (Real.strictAntiOn_cos.injOn (hangle_mem k) (hangle_mem k') h)
    have hIP_zero : IP = 0 := by
      have hdiff :
          2 * (Real.cos (normalModeAngle m k) - Real.cos (normalModeAngle m k')) * IP = 0 := by
        linarith [heq_eig]
      exact (mul_eq_zero.mp hdiff).resolve_left
        (mul_ne_zero two_ne_zero (sub_ne_zero.mpr hcos_ne))
    change (β / ((2 * m : ℕ) : ℝ)) * IP = 0
    rw [hIP_zero, mul_zero]

/-- Normalized $2m \times 2m$ orthogonal matrix $\sqrt{\frac{\beta}{2m}} c_{j+1, k}$ associated
with the ring-polymer normal-mode transformation. -/
noncomputable def normalModeOrthogonalMatrix (β : ℝ) (m : ℕ) :
    Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ :=
  fun j k => Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * normalModeMatrix β m ((j : ℕ) + 1) k

/-- The normalized normal-mode matrix $O$ satisfies $O^\top O = I$. -/
theorem normalModeOrthogonalMatrix_transpose_mul_self {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m) :
    (normalModeOrthogonalMatrix β m).transpose * normalModeOrthogonalMatrix β m = 1 := by
  ext k k'
  rw [Matrix.mul_apply, Matrix.one_apply]; dsimp [normalModeOrthogonalMatrix]
  have hsq : Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * Real.sqrt (β / ((2 * m : ℕ) : ℝ)) =
      β / ((2 * m : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
  have hfactor : (∑ j : Fin (2 * m),
        (Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * normalModeMatrix β m ((j : ℕ) + 1) k) *
          (Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * normalModeMatrix β m ((j : ℕ) + 1) k')) =
      (β / ((2 * m : ℕ) : ℝ)) * ∑ j ∈ Finset.range (2 * m),
        normalModeMatrix β m (j + 1) k * normalModeMatrix β m (j + 1) k' := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun j => normalModeMatrix β m (j + 1) k * normalModeMatrix β m (j + 1) k'), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    calc (Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * normalModeMatrix β m ((j : ℕ) + 1) k) *
          (Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * normalModeMatrix β m ((j : ℕ) + 1) k')
      _ = (Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * Real.sqrt (β / ((2 * m : ℕ) : ℝ))) *
            (normalModeMatrix β m ((j : ℕ) + 1) k * normalModeMatrix β m ((j : ℕ) + 1) k') := by
          ring
      _ = (β / ((2 * m : ℕ) : ℝ)) *
            (normalModeMatrix β m ((j : ℕ) + 1) k * normalModeMatrix β m ((j : ℕ) + 1) k') := by
          rw [hsq]
  rw [hfactor, normalModeMatrix_orthogonality hβ hm k k']

/-- Dual row orthogonality of the normal-mode transformation matrix:
for $\beta > 0$, $m > 0$, and any $j, j' \in \mathrm{Fin}(2m)$,
$\frac{\beta}{2m} \sum_{k=0}^{2m-1} c_{j+1, k} c_{j'+1, k} = \delta_{j, j'}$. -/
theorem normalModeMatrix_row_orthogonality {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    (j j' : Fin (2 * m)) :
    (β / ((2 * m : ℕ) : ℝ)) *
        (∑ k : Fin (2 * m),
          normalModeMatrix β m ((j : ℕ) + 1) k * normalModeMatrix β m ((j' : ℕ) + 1) k) =
      if j = j' then 1 else 0 := by
  have hmul : normalModeOrthogonalMatrix β m * (normalModeOrthogonalMatrix β m).transpose = 1 :=
    mul_eq_one_comm.mp (normalModeOrthogonalMatrix_transpose_mul_self hβ hm)
  have hentry := congr_fun (congr_fun hmul j) j'
  rw [Matrix.mul_apply, Matrix.one_apply] at hentry; dsimp [normalModeOrthogonalMatrix] at hentry
  have hsq : Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * Real.sqrt (β / ((2 * m : ℕ) : ℝ)) =
      β / ((2 * m : ℕ) : ℝ) := Real.mul_self_sqrt (by positivity)
  rw [← hentry, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  calc (β / ((2 * m : ℕ) : ℝ)) *
        (normalModeMatrix β m ((j : ℕ) + 1) k * normalModeMatrix β m ((j' : ℕ) + 1) k)
    _ = (Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * Real.sqrt (β / ((2 * m : ℕ) : ℝ))) *
          (normalModeMatrix β m ((j : ℕ) + 1) k * normalModeMatrix β m ((j' : ℕ) + 1) k) := by
        rw [hsq]
    _ = (Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * normalModeMatrix β m ((j : ℕ) + 1) k) *
          (Real.sqrt (β / ((2 * m : ℕ) : ℝ)) * normalModeMatrix β m ((j' : ℕ) + 1) k) := by ring

/-- Forward normal-mode coordinate transformation
$\xi_k = \frac{\beta}{2m} \sum_{j=1}^{2m} x_j c_{j,k}$ mapping Cartesian bead positions to normal
modes. -/
noncomputable def toNormalModes (β : ℝ) (m : ℕ) (x : ℕ → ℝ) (k : Fin (2 * m)) : ℝ :=
  (β / ((2 * m : ℕ) : ℝ)) *
    ∑ j ∈ Finset.range (2 * m), x (j + 1) * normalModeMatrix β m (j + 1) k

@[simp, grind =]
theorem toNormalModes_def (β : ℝ) (m : ℕ) (x : ℕ → ℝ) (k : Fin (2 * m)) :
    toNormalModes β m x k =
      (β / ((2 * m : ℕ) : ℝ)) *
        ∑ j ∈ Finset.range (2 * m), x (j + 1) * normalModeMatrix β m (j + 1) k := by rfl

/-- Inverse normal-mode coordinate transformation
$x_j = \sum_{k=0}^{2m-1} \xi_k c_{j,k}$ reconstructing Cartesian bead positions from normal modes
$\xi$. -/
noncomputable def fromNormalModes (β : ℝ) (m : ℕ) (ξ : Fin (2 * m) → ℝ) (j : ℕ) : ℝ :=
  ∑ k : Fin (2 * m), ξ k * normalModeMatrix β m j k

@[simp, grind =]
theorem fromNormalModes_def (β : ℝ) (m : ℕ) (ξ : Fin (2 * m) → ℝ) (j : ℕ) :
    fromNormalModes β m ξ j = ∑ k : Fin (2 * m), ξ k * normalModeMatrix β m j k := by rfl

/-- Bead configurations reconstructed via `fromNormalModes` automatically satisfy the periodic
boundary condition $x_{j + 2m} = x_j$. -/
theorem fromNormalModes_periodic (β : ℝ) (m : ℕ) (ξ : Fin (2 * m) → ℝ) (j : ℕ) :
    fromNormalModes β m ξ (j + 2 * m) = fromNormalModes β m ξ j := by
  dsimp [fromNormalModes]
  exact Finset.sum_congr rfl fun k _ => by rw [normalModeMatrix_periodic]

/-- Applying `toNormalModes` after `fromNormalModes` is the identity on normal-mode coordinates
$\xi : \mathrm{Fin}(2m) \to \mathbb{R}$. -/
@[simp]
theorem toNormalModes_fromNormalModes {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    (ξ : Fin (2 * m) → ℝ) :
    toNormalModes β m (fromNormalModes β m ξ) = ξ := by
  ext k; dsimp [toNormalModes, fromNormalModes]
  have hswap : (∑ j ∈ Finset.range (2 * m),
        (∑ k' : Fin (2 * m), ξ k' * normalModeMatrix β m (j + 1) k') *
          normalModeMatrix β m (j + 1) k) =
      ∑ k' : Fin (2 * m), ξ k' * ∑ j ∈ Finset.range (2 * m),
        normalModeMatrix β m (j + 1) k' * normalModeMatrix β m (j + 1) k := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap, Finset.mul_sum]
  have horth (k' : Fin (2 * m)) :
      (β / ((2 * m : ℕ) : ℝ)) * (ξ k' * ∑ j ∈ Finset.range (2 * m),
        normalModeMatrix β m (j + 1) k' * normalModeMatrix β m (j + 1) k) =
      if k' = k then ξ k' else 0 := by
    calc (β / ((2 * m : ℕ) : ℝ)) * (ξ k' * ∑ j ∈ Finset.range (2 * m),
          normalModeMatrix β m (j + 1) k' * normalModeMatrix β m (j + 1) k)
      _ = ξ k' * ((β / ((2 * m : ℕ) : ℝ)) * ∑ j ∈ Finset.range (2 * m),
            normalModeMatrix β m (j + 1) k' * normalModeMatrix β m (j + 1) k) := by ring
      _ = ξ k' * (if k' = k then 1 else 0) := by rw [normalModeMatrix_orthogonality hβ hm k' k]
      _ = if k' = k then ξ k' else 0 := by split_ifs <;> ring
  simp_rw [horth]; simp

/-- Reconstructing bead positions via `fromNormalModes` from `toNormalModes β m x` recovers every
bead $x_{j+1}$ for $j \in \mathrm{Fin}(2m)$. -/
theorem fromNormalModes_toNormalModes_fin {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    (x : ℕ → ℝ) (j : Fin (2 * m)) :
    fromNormalModes β m (toNormalModes β m x) ((j : ℕ) + 1) = x ((j : ℕ) + 1) := by
  dsimp [fromNormalModes, toNormalModes]
  simp_rw [← Fin.sum_univ_eq_sum_range (fun j' => x (j' + 1) * normalModeMatrix β m (j' + 1) _)]
  have hswap : (∑ k : Fin (2 * m),
        ((β / ((2 * m : ℕ) : ℝ)) *
          ∑ j' : Fin (2 * m), x ((j' : ℕ) + 1) * normalModeMatrix β m ((j' : ℕ) + 1) k) *
        normalModeMatrix β m ((j : ℕ) + 1) k) =
      ∑ j' : Fin (2 * m), x ((j' : ℕ) + 1) * ((β / ((2 * m : ℕ) : ℝ)) * ∑ k : Fin (2 * m),
        normalModeMatrix β m ((j' : ℕ) + 1) k * normalModeMatrix β m ((j : ℕ) + 1) k) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap]
  have horth (j' : Fin (2 * m)) :
      x ((j' : ℕ) + 1) * ((β / ((2 * m : ℕ) : ℝ)) * ∑ k : Fin (2 * m),
        normalModeMatrix β m ((j' : ℕ) + 1) k * normalModeMatrix β m ((j : ℕ) + 1) k) =
      if j' = j then x ((j' : ℕ) + 1) else 0 := by
    rw [normalModeMatrix_row_orthogonality hβ hm j' j]; split_ifs <;> ring
  simp_rw [horth]; simp

/-- For any $2m$-periodic bead sequence $x : \mathbb{N} \to \mathbb{R}$, `fromNormalModes` applied
to `toNormalModes β m x` recovers $x_j$ for all $j \in \mathbb{N}$. -/
theorem fromNormalModes_toNormalModes {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    {x : ℕ → ℝ} (hper : ∀ j, x (j + 2 * m) = x j) (j : ℕ) :
    fromNormalModes β m (toNormalModes β m x) j = x j := by
  have h2m_pos : 0 < 2 * m := by omega
  have hper_iter (f : ℕ → ℝ) (hf : ∀ i, f (i + 2 * m) = f i) :
      ∀ q r, f (r + (2 * m) * q) = f r := by
    intro q; induction q with
    | zero => intro r; simp
    | succ q ih =>
      intro r
      have hstep : r + (2 * m) * (q + 1) = (r + (2 * m) * q) + 2 * m := by ring
      rw [hstep, hf, ih]
  let r := (j + (2 * m - 1)) % (2 * m)
  let q := (j + (2 * m - 1)) / (2 * m)
  have hr_lt : r < 2 * m := Nat.mod_lt _ h2m_pos
  have hj_decomp : j + 2 * m = (r + 1) + (2 * m) * q := by
    have hdiv := Nat.mod_add_div (j + (2 * m - 1)) (2 * m)
    dsimp [r, q]; omega
  have hlhs : fromNormalModes β m (toNormalModes β m x) j =
      fromNormalModes β m (toNormalModes β m x) (r + 1) := by
    rw [← fromNormalModes_periodic β m (toNormalModes β m x) j, hj_decomp,
      hper_iter (fromNormalModes β m (toNormalModes β m x))
        (fromNormalModes_periodic β m (toNormalModes β m x)) q (r + 1)]
  have hrhs : x j = x (r + 1) := by rw [← hper j, hj_decomp, hper_iter x hper q (r + 1)]
  rw [hlhs, hrhs]
  exact fromNormalModes_toNormalModes_fin hβ hm x ⟨r, hr_lt⟩

/-! ### Diagonalization of the Ring-Polymer Harmonic Interaction and Potential -/

/-- The discrete ring-polymer harmonic spring interaction
$\frac{2m}{2\beta} \sum_{j=1}^{2m} (x_j - x_{j+1})^2$ for $2m$ beads in 1D. -/
noncomputable def ringPolymerHarmonic (β : ℝ) (m : ℕ) (x : ℕ → ℝ) : ℝ :=
  (((2 * m : ℕ) : ℝ) / (2 * β)) * ∑ j ∈ Finset.range (2 * m), (x (j + 1) - x (j + 2)) ^ 2

@[simp, grind =]
theorem ringPolymerHarmonic_def (β : ℝ) (m : ℕ) (x : ℕ → ℝ) :
    ringPolymerHarmonic β m x =
      (((2 * m : ℕ) : ℝ) / (2 * β)) *
        ∑ j ∈ Finset.range (2 * m), (x (j + 1) - x (j + 2)) ^ 2 := by rfl

/-- The diagonalized normal-mode harmonic energy
$\frac{1}{2} \sum_{k=0}^{2m-1} \omega_k^2 \xi_k^2$. -/
noncomputable def normalModeHarmonic (β : ℝ) (m : ℕ) (ξ : Fin (2 * m) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin (2 * m), ringPolymerFreq β m k ^ 2 * ξ k ^ 2

@[simp, grind =]
theorem normalModeHarmonic_def (β : ℝ) (m : ℕ) (ξ : Fin (2 * m) → ℝ) :
    normalModeHarmonic β m ξ =
      (1 / 2 : ℝ) * ∑ k : Fin (2 * m), ringPolymerFreq β m k ^ 2 * ξ k ^ 2 := by rfl

/-- Exact diagonalization of the stiff harmonic interaction on normal-mode reconstructions:
$\frac{2m}{2\beta} \sum_{j=1}^{2m} (x_j - x_{j+1})^2 =
\frac{1}{2} \sum_{k=0}^{2m-1} \omega_k^2 \xi_k^2$ for $x =
\mathrm{fromNormalModes}\;\beta\;m\;\xi$. -/
theorem ringPolymerHarmonic_fromNormalModes {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    (ξ : Fin (2 * m) → ℝ) :
    ringPolymerHarmonic β m (fromNormalModes β m ξ) = normalModeHarmonic β m ξ := by
  have hβ_ne : β ≠ 0 := ne_of_gt hβ
  have h2m_ne : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
  let x := fromNormalModes β m ξ
  have hx_per : ∀ j, x (j + 2 * m) = x j := fromNormalModes_periodic β m ξ
  have hsbp := sum_periodic_diff_mul_diff hx_per hx_per
  have hsq_eq : (∑ j ∈ Finset.range (2 * m), (x (j + 1) - x (j + 2)) ^ 2) =
      ∑ j ∈ Finset.range (2 * m), x (j + 1) * (2 * x (j + 1) - x (j + 2) - x j) := by
    convert hsbp using 2; ring
  have hsecond_diff_x (j : ℕ) : 2 * x (j + 1) - x (j + 2) - x j =
      ∑ k : Fin (2 * m), ξ k * (((β / ((2 * m : ℕ) : ℝ)) * ringPolymerFreq β m k) ^ 2) *
        normalModeMatrix β m (j + 1) k := by
    dsimp [x, fromNormalModes]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hdiff := normalModeMatrix_second_diff β hm j k
    have hfreq := sq_mul_ringPolymerFreq_eq β hβ_ne k
    calc 2 * (ξ k * normalModeMatrix β m (j + 1) k) -
          ξ k * normalModeMatrix β m (j + 2) k - ξ k * normalModeMatrix β m j k
      _ = ξ k * (2 * normalModeMatrix β m (j + 1) k -
            normalModeMatrix β m (j + 2) k - normalModeMatrix β m j k) := by ring
      _ = ξ k * (2 * (1 - Real.cos (normalModeAngle m k)) * normalModeMatrix β m (j + 1) k) := by
          rw [hdiff]
      _ = ξ k * (((β / ((2 * m : ℕ) : ℝ)) * ringPolymerFreq β m k) ^ 2) *
            normalModeMatrix β m (j + 1) k := by rw [← hfreq]; ring
  dsimp [ringPolymerHarmonic, normalModeHarmonic]
  change (((2 * m : ℕ) : ℝ) / (2 * β)) *
      (∑ j ∈ Finset.range (2 * m), (x (j + 1) - x (j + 2)) ^ 2) =
    (1 / 2 : ℝ) * ∑ k : Fin (2 * m), ringPolymerFreq β m k ^ 2 * ξ k ^ 2
  rw [hsq_eq]; simp_rw [hsecond_diff_x]
  have hswap : (∑ j ∈ Finset.range (2 * m), x (j + 1) * ∑ k : Fin (2 * m),
        ξ k * (((β / ((2 * m : ℕ) : ℝ)) * ringPolymerFreq β m k) ^ 2) *
          normalModeMatrix β m (j + 1) k) =
      ∑ k : Fin (2 * m), ξ k * (((β / ((2 * m : ℕ) : ℝ)) * ringPolymerFreq β m k) ^ 2) *
        ∑ j ∈ Finset.range (2 * m), x (j + 1) * normalModeMatrix β m (j + 1) k := by
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hswap, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hto :
      (∑ j ∈ Finset.range (2 * m), x (j + 1) * normalModeMatrix β m (j + 1) k) =
        (((2 * m : ℕ) : ℝ) / β) * ξ k := by
    have h1 : toNormalModes β m x k = ξ k :=
      congr_fun (toNormalModes_fromNormalModes hβ hm ξ) k
    dsimp [toNormalModes] at h1
    calc
      (∑ j ∈ Finset.range (2 * m), x (j + 1) * normalModeMatrix β m (j + 1) k)
        = (((2 * m : ℕ) : ℝ) / β) *
            ((β / ((2 * m : ℕ) : ℝ)) *
              ∑ j ∈ Finset.range (2 * m), x (j + 1) * normalModeMatrix β m (j + 1) k) := by
          field_simp
      _ = (((2 * m : ℕ) : ℝ) / β) * ξ k := by rw [h1]
  rw [hto]; field_simp

/-- Exact diagonalization of the stiff harmonic interaction for any $2m$-periodic bead
configuration $x : \mathbb{N} \to \mathbb{R}$:
$\frac{2m}{2\beta} \sum_{j=1}^{2m} (x_j - x_{j+1})^2 =
\frac{1}{2} \sum_{k=0}^{2m-1} \omega_k^2 \xi_k^2$ where
$\xi = \mathrm{toNormalModes}\;\beta\;m\;x$. -/
theorem ringPolymerHarmonic_eq_normalModeHarmonic {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    {x : ℕ → ℝ} (hper : ∀ j, x (j + 2 * m) = x j) :
    ringPolymerHarmonic β m x = normalModeHarmonic β m (toNormalModes β m x) := by
  have hx_eq : x = fromNormalModes β m (toNormalModes β m x) :=
    funext fun j => (fromNormalModes_toNormalModes hβ hm hper j).symm
  conv_lhs => rw [hx_eq]
  exact ringPolymerHarmonic_fromNormalModes hβ hm (toNormalModes β m x)

/-- The discrete ring-polymer potential
$U_{2m}(x) = \frac{2m}{2\beta} \sum_{j=1}^{2m} (x_j - x_{j+1})^2 +
\frac{\beta}{2m} \sum_{j=1}^{2m} V(x_j)$ for a 1D quantum system with external potential $V$. -/
noncomputable def ringPolymerPotential (β : ℝ) (m : ℕ) (V : ℝ → ℝ) (x : ℕ → ℝ) : ℝ :=
  ringPolymerHarmonic β m x +
    (β / ((2 * m : ℕ) : ℝ)) * ∑ j ∈ Finset.range (2 * m), V (x (j + 1))

@[simp, grind =]
theorem ringPolymerPotential_def (β : ℝ) (m : ℕ) (V : ℝ → ℝ) (x : ℕ → ℝ) :
    ringPolymerPotential β m V x =
      ringPolymerHarmonic β m x +
        (β / ((2 * m : ℕ) : ℝ)) * ∑ j ∈ Finset.range (2 * m), V (x (j + 1)) := by rfl

/-- The normal-mode representation
$U_{2m}(\xi) = \frac{1}{2} \sum_{k=0}^{2m-1} \omega_k^2 \xi_k^2 +
\frac{\beta}{2m} \sum_{j=1}^{2m} V(\sum_{k=0}^{2m-1} \xi_k c_{j,k})$ of the discrete ring-polymer
potential. -/
noncomputable def normalModePotential (β : ℝ) (m : ℕ) (V : ℝ → ℝ) (ξ : Fin (2 * m) → ℝ) : ℝ :=
  normalModeHarmonic β m ξ +
    (β / ((2 * m : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range (2 * m), V (fromNormalModes β m ξ (j + 1))

@[simp, grind =]
theorem normalModePotential_def (β : ℝ) (m : ℕ) (V : ℝ → ℝ) (ξ : Fin (2 * m) → ℝ) :
    normalModePotential β m V ξ =
      normalModeHarmonic β m ξ +
        (β / ((2 * m : ℕ) : ℝ)) *
          ∑ j ∈ Finset.range (2 * m), V (fromNormalModes β m ξ (j + 1)) := by rfl

/-- Equivalence of the Cartesian and normal-mode formulations of the discrete ring-polymer
potential $U_{2m}$ for any $2m$-periodic bead configuration $x$. -/
theorem ringPolymerPotential_eq_normalModePotential {β : ℝ} (hβ : 0 < β) {m : ℕ} (hm : 0 < m)
    (V : ℝ → ℝ) {x : ℕ → ℝ} (hper : ∀ j, x (j + 2 * m) = x j) :
    ringPolymerPotential β m V x = normalModePotential β m V (toNormalModes β m x) := by
  dsimp [ringPolymerPotential, normalModePotential]
  rw [ringPolymerHarmonic_eq_normalModeHarmonic hβ hm hper]
  congr 2
  exact Finset.sum_congr rfl fun j _ => by rw [fromNormalModes_toNormalModes hβ hm hper (j + 1)]

/-! ### Multi-Dimensional ($d$-Dimensional) Ring-Polymer Extensions -/

/-- Component-wise forward normal-mode coordinate transform for $d$-dimensional beads
$x : \mathbb{N} \to (\mathrm{Fin}\; d \to \mathbb{R})$. -/
noncomputable def toNormalModesVec {d : ℕ} (β : ℝ) (m : ℕ) (x : ℕ → Fin d → ℝ)
    (k : Fin (2 * m)) (i : Fin d) : ℝ :=
  toNormalModes β m (fun j => x j i) k

/-- Component-wise inverse normal-mode coordinate transform for $d$-dimensional normal modes
$\xi : \mathrm{Fin}(2m) \to (\mathrm{Fin}\; d \to \mathbb{R})$. -/
noncomputable def fromNormalModesVec {d : ℕ} (β : ℝ) (m : ℕ) (ξ : Fin (2 * m) → Fin d → ℝ)
    (j : ℕ) (i : Fin d) : ℝ :=
  fromNormalModes β m (fun k => ξ k i) j

/-- Multi-dimensional ring-polymer harmonic interaction
$\frac{2m}{2\beta} \sum_{j=1}^{2m} \sum_{i=1}^d (x_{j,i} - x_{j+1,i})^2$. -/
noncomputable def ringPolymerHarmonicVec {d : ℕ} (β : ℝ) (m : ℕ) (x : ℕ → Fin d → ℝ) : ℝ :=
  (((2 * m : ℕ) : ℝ) / (2 * β)) *
    ∑ j ∈ Finset.range (2 * m), ∑ i : Fin d, (x (j + 1) i - x (j + 2) i) ^ 2

/-- Multi-dimensional normal-mode harmonic energy
$\frac{1}{2} \sum_{k=0}^{2m-1} \omega_k^2 \sum_{i=1}^d \xi_{k,i}^2$. -/
noncomputable def normalModeHarmonicVec {d : ℕ} (β : ℝ) (m : ℕ)
    (ξ : Fin (2 * m) → Fin d → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ k : Fin (2 * m), ringPolymerFreq β m k ^ 2 * ∑ i : Fin d, ξ k i ^ 2

/-- Exact diagonalization of the stiff harmonic ring-polymer interaction for $d$-dimensional
periodic bead configurations $x : \mathbb{N} \to (\mathrm{Fin}\; d \to \mathbb{R})$. -/
theorem ringPolymerHarmonicVec_eq_normalModeHarmonicVec {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) {x : ℕ → Fin d → ℝ} (hper : ∀ j, x (j + 2 * m) = x j) :
    ringPolymerHarmonicVec β m x = normalModeHarmonicVec β m (toNormalModesVec β m x) := by
  have h1 :
      ringPolymerHarmonicVec β m x = ∑ i : Fin d, ringPolymerHarmonic β m (fun j => x j i) := by
    dsimp [ringPolymerHarmonicVec, ringPolymerHarmonic]
    rw [Finset.sum_comm, Finset.mul_sum]
  have h2 :
      normalModeHarmonicVec β m (toNormalModesVec β m x) =
        ∑ i : Fin d, normalModeHarmonic β m (toNormalModes β m (fun j => x j i)) := by
    dsimp [normalModeHarmonicVec, normalModeHarmonic, toNormalModesVec]
    simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
  rw [h1, h2]
  exact Finset.sum_congr rfl fun i _ =>
    ringPolymerHarmonic_eq_normalModeHarmonic hβ hm (fun j => congr_fun (hper j) i)

/-- Multi-dimensional discrete ring-polymer potential
$U_{2m}(x) = \frac{2m}{2\beta} \sum_{j=1}^{2m} \|x_j - x_{j+1}\|^2 +
\frac{\beta}{2m} \sum_{j=1}^{2m} V(x_j)$ for $V : (\mathrm{Fin}\; d \to \mathbb{R}) \to
\mathbb{R}$. -/
noncomputable def ringPolymerPotentialVec {d : ℕ} (β : ℝ) (m : ℕ)
    (V : (Fin d → ℝ) → ℝ) (x : ℕ → Fin d → ℝ) : ℝ :=
  ringPolymerHarmonicVec β m x +
    (β / ((2 * m : ℕ) : ℝ)) * ∑ j ∈ Finset.range (2 * m), V (x (j + 1))

/-- Multi-dimensional normal-mode ring-polymer potential. -/
noncomputable def normalModePotentialVec {d : ℕ} (β : ℝ) (m : ℕ)
    (V : (Fin d → ℝ) → ℝ) (ξ : Fin (2 * m) → Fin d → ℝ) : ℝ :=
  normalModeHarmonicVec β m ξ +
    (β / ((2 * m : ℕ) : ℝ)) *
      ∑ j ∈ Finset.range (2 * m), V (fromNormalModesVec β m ξ (j + 1))

/-- Equivalence of the Cartesian and normal-mode formulations of the $d$-dimensional discrete
ring-polymer potential $U_{2m}$ for any $2m$-periodic bead configuration. -/
theorem ringPolymerPotentialVec_eq_normalModePotentialVec {d : ℕ} {β : ℝ} (hβ : 0 < β)
    {m : ℕ} (hm : 0 < m) (V : (Fin d → ℝ) → ℝ) {x : ℕ → Fin d → ℝ}
    (hper : ∀ j, x (j + 2 * m) = x j) :
    ringPolymerPotentialVec β m V x =
      normalModePotentialVec β m V (toNormalModesVec β m x) := by
  dsimp [ringPolymerPotentialVec, normalModePotentialVec]
  rw [ringPolymerHarmonicVec_eq_normalModeHarmonicVec hβ hm hper]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  congr 1; ext i
  exact (fromNormalModes_toNormalModes hβ hm (x := fun q => x q i)
    (fun q => congr_fun (hper q) i) (j + 1)).symm

/-! ### Section VI.B: Physics-Informed Mode Truncation and Classical Decoupled Approximation -/

/-- Physics-informed mode-truncated flow map on $N$ normal modes: applies a learned transport map
$F_0$ to the $N_0$ low-frequency modes $k < N_0$ and acts as the identity on all high-frequency
modes $k \ge N_0$. -/
def pimcModeTruncatedFlow {N : ℕ} (N₀ : ℕ) (F₀ : (Fin N → α) → (Fin N → α))
    (ξ : Fin N → α) (k : Fin N) : α :=
  if (k : ℕ) < N₀ then F₀ ξ k else ξ k

@[simp, grind =]
theorem pimcModeTruncatedFlow_def {N : ℕ} (N₀ : ℕ) (F₀ : (Fin N → α) → (Fin N → α))
    (ξ : Fin N → α) (k : Fin N) :
    pimcModeTruncatedFlow N₀ F₀ ξ k = if (k : ℕ) < N₀ then F₀ ξ k else ξ k := by rfl

/-- On low-frequency modes $k < N_0$, `pimcModeTruncatedFlow` coincides with $F_0(\xi)_k$. -/
theorem pimcModeTruncatedFlow_of_lt {N : ℕ} {N₀ : ℕ} (F₀ : (Fin N → α) → (Fin N → α))
    (ξ : Fin N → α) {k : Fin N} (hk : (k : ℕ) < N₀) :
    pimcModeTruncatedFlow N₀ F₀ ξ k = F₀ ξ k := by
  simp [pimcModeTruncatedFlow, hk]

/-- On high-frequency modes $k \ge N_0$, `pimcModeTruncatedFlow` acts as the identity. -/
theorem pimcModeTruncatedFlow_of_ge {N : ℕ} {N₀ : ℕ} (F₀ : (Fin N → α) → (Fin N → α))
    (ξ : Fin N → α) {k : Fin N} (hk : N₀ ≤ (k : ℕ)) :
    pimcModeTruncatedFlow N₀ F₀ ξ k = ξ k := by
  rw [pimcModeTruncatedFlow_def, ite_eq_right_iff]
  exact fun hlt => False.elim (not_lt_of_ge hk hlt)

/-- When $N_0 = 0$, `pimcModeTruncatedFlow` is the identity map on all normal modes. -/
@[simp]
theorem pimcModeTruncatedFlow_zero {N : ℕ} (F₀ : (Fin N → α) → (Fin N → α))
    (ξ : Fin N → α) :
    pimcModeTruncatedFlow 0 F₀ ξ = ξ := by
  ext k; simp [pimcModeTruncatedFlow]

/-- When $N \le N_0$, `pimcModeTruncatedFlow` coincides with the full map $F_0$. -/
theorem pimcModeTruncatedFlow_of_le {N N₀ : ℕ} (hNN₀ : N ≤ N₀)
    (F₀ : (Fin N → α) → (Fin N → α)) (ξ : Fin N → α) :
    pimcModeTruncatedFlow N₀ F₀ ξ = F₀ ξ :=
  funext fun k => pimcModeTruncatedFlow_of_lt F₀ ξ (lt_of_lt_of_le k.isLt hNN₀)

/-- If $F_0$ and $F_0^{-1}$ depend only on the low-frequency modes $k < N_0$ and are mutually
inverse on those modes, then `pimcModeTruncatedFlow N₀ F₀Inv` is a left inverse to
`pimcModeTruncatedFlow N₀ F₀`. -/
theorem pimcModeTruncatedFlow_left_inv {N : ℕ} (N₀ : ℕ)
    (F₀ F₀Inv : (Fin N → α) → (Fin N → α))
    (hdep : ∀ (η₁ η₂ : Fin N → α), (∀ k : Fin N, (k : ℕ) < N₀ → η₁ k = η₂ k) →
      ∀ k : Fin N, (k : ℕ) < N₀ → F₀Inv η₁ k = F₀Inv η₂ k)
    (hinv : ∀ (ξ : Fin N → α) (k : Fin N), (k : ℕ) < N₀ → F₀Inv (F₀ ξ) k = ξ k)
    (ξ : Fin N → α) :
    pimcModeTruncatedFlow N₀ F₀Inv (pimcModeTruncatedFlow N₀ F₀ ξ) = ξ := by
  ext k
  by_cases hk : (k : ℕ) < N₀
  · rw [pimcModeTruncatedFlow_of_lt _ _ hk,
      hdep _ (F₀ ξ) (fun q hq => pimcModeTruncatedFlow_of_lt F₀ ξ hq) k hk, hinv ξ k hk]
  · rw [pimcModeTruncatedFlow_of_ge _ _ (le_of_not_gt hk),
      pimcModeTruncatedFlow_of_ge _ _ (le_of_not_gt hk)]

/-- The decoupled classical approximation
$U_{2m}^{\mathrm{class}}(\xi) = \frac{1}{2} \sum_{k=0}^{2m-1} \omega_k^2 \xi_k^2 +
V(\xi_0 / \sqrt{\beta})$ to the normal-mode ring-polymer potential, in which the centroid mode
$\xi_0$ is governed by the classical potential $V$ and all non-centroid modes follow independent
Gaussian distributions. -/
noncomputable def pimcClassicalApproxPotential (β : ℝ) {m : ℕ} (hm : 0 < m)
    (V : ℝ → ℝ) (ξ : Fin (2 * m) → ℝ) : ℝ :=
  normalModeHarmonic β m ξ + V (ξ ⟨0, by omega⟩ / Real.sqrt β)

@[simp, grind =]
theorem pimcClassicalApproxPotential_def (β : ℝ) {m : ℕ} (hm : 0 < m)
    (V : ℝ → ℝ) (ξ : Fin (2 * m) → ℝ) :
    pimcClassicalApproxPotential β hm V ξ =
      normalModeHarmonic β m ξ + V (ξ ⟨0, by omega⟩ / Real.sqrt β) := by rfl

/-- When all non-centroid normal modes vanish ($\xi_k = 0$ for all $k \ne 0$), every bead position
reconstructed via `fromNormalModes` collapses to the constant classical centroid position
$\xi_0 / \sqrt{\beta}$. -/
theorem fromNormalModes_eq_centroid_of_high_zero (β : ℝ) {m : ℕ} (hm : 0 < m)
    {ξ : Fin (2 * m) → ℝ} (hzero : ∀ k : Fin (2 * m), (k : ℕ) ≠ 0 → ξ k = 0) (j : ℕ) :
    fromNormalModes β m ξ j = ξ ⟨0, by omega⟩ / Real.sqrt β := by
  dsimp [fromNormalModes]
  let k₀ : Fin (2 * m) := ⟨0, by omega⟩
  rw [Finset.sum_eq_single k₀]
  · simp [k₀, normalModeMatrix, div_eq_mul_inv]
  · intro k _ hk; rw [hzero k (fun h => hk (Fin.ext h)), zero_mul]
  · intro hmem; exact False.elim (hmem (Finset.mem_univ k₀))

/-- When all non-centroid normal modes vanish ($\xi_k = 0$ for all $k \ne 0$), the normal-mode
harmonic energy `normalModeHarmonic` vanishes identically (since $\omega_0 = 0$). -/
theorem normalModeHarmonic_eq_zero_of_high_zero (β : ℝ) {m : ℕ}
    {ξ : Fin (2 * m) → ℝ} (hzero : ∀ k : Fin (2 * m), (k : ℕ) ≠ 0 → ξ k = 0) :
    normalModeHarmonic β m ξ = 0 := by
  dsimp [normalModeHarmonic]
  have hsum : (∑ k : Fin (2 * m), ringPolymerFreq β m k ^ 2 * ξ k ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk : (k : ℕ) = 0
    · rw [ringPolymerFreq_zero β k hk]; ring
    · rw [hzero k hk]; ring
  rw [hsum, mul_zero]

/-- On pure centroid configurations ($\xi_k = 0$ for all $k \ne 0$), the exact normal-mode
ring-polymer potential reduces to $\beta V(\xi_0 / \sqrt{\beta})$, coinciding with
`pimcClassicalApproxPotential` at unit inverse temperature $\beta = 1$. -/
theorem normalModePotential_eq_beta_mul_of_high_zero (β : ℝ) {m : ℕ} (hm : 0 < m)
    (V : ℝ → ℝ) {ξ : Fin (2 * m) → ℝ} (hzero : ∀ k : Fin (2 * m), (k : ℕ) ≠ 0 → ξ k = 0) :
    normalModePotential β m V ξ = β * V (ξ ⟨0, by omega⟩ / Real.sqrt β) := by
  dsimp [normalModePotential]
  rw [normalModeHarmonic_eq_zero_of_high_zero β hzero, zero_add]
  have hconst :
      ∀ j ∈ Finset.range (2 * m),
        V (fromNormalModes β m ξ (j + 1)) = V (ξ ⟨0, by omega⟩ / Real.sqrt β) :=
    fun j _ => by rw [fromNormalModes_eq_centroid_of_high_zero β hm hzero (j + 1)]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp

/-- At unit inverse temperature $\beta = 1$, the exact normal-mode ring-polymer potential and
`pimcClassicalApproxPotential` coincide identically on all pure centroid configurations. -/
theorem normalModePotential_eq_classicalApprox_of_centroid {m : ℕ} (hm : 0 < m)
    (V : ℝ → ℝ) {ξ : Fin (2 * m) → ℝ} (hzero : ∀ k : Fin (2 * m), (k : ℕ) ≠ 0 → ξ k = 0) :
    normalModePotential 1 m V ξ = pimcClassicalApproxPotential 1 hm V ξ := by
  rw [normalModePotential_eq_beta_mul_of_high_zero 1 hm V hzero, one_mul,
    pimcClassicalApproxPotential_def, normalModeHarmonic_eq_zero_of_high_zero 1 hzero, zero_add]
/-- For any inverse temperature $\beta$, on pure centroid configurations ($\xi_k = 0$ for all
$k \ne 0$), the exact normal-mode ring-polymer potential equals $\beta$ times
`pimcClassicalApproxPotential` (recovering exact equality at $\beta = 1$). -/
theorem normalModePotential_eq_beta_mul_classicalApprox_of_centroid (β : ℝ) {m : ℕ} (hm : 0 < m)
    (V : ℝ → ℝ) {ξ : Fin (2 * m) → ℝ} (hzero : ∀ k : Fin (2 * m), (k : ℕ) ≠ 0 → ξ k = 0) :
    normalModePotential β m V ξ = β * pimcClassicalApproxPotential β hm V ξ := by
  rw [normalModePotential_eq_beta_mul_of_high_zero β hm V hzero,
    pimcClassicalApproxPotential_def, normalModeHarmonic_eq_zero_of_high_zero β hzero, zero_add]

/-- Excluding the zero-frequency centroid mode $k = 0$ ($\omega_0 = 0$) from the harmonic sum in
`pimcClassicalApproxPotential` yields the strictly decoupled form
$\frac{1}{2} \sum_{k=1}^{2m-1} \omega_k^2 \xi_k^2 + V(\xi_0 / \sqrt{\beta})$. -/
theorem pimcClassicalApproxPotential_eq_sum_erase (β : ℝ) {m : ℕ} (hm : 0 < m)
    (V : ℝ → ℝ) (ξ : Fin (2 * m) → ℝ) :
    pimcClassicalApproxPotential β hm V ξ =
      (1 / 2 : ℝ) *
          ∑ k ∈ Finset.univ.erase ⟨0, by omega⟩, ringPolymerFreq β m k ^ 2 * ξ k ^ 2 +
        V (ξ ⟨0, by omega⟩ / Real.sqrt β) := by
  dsimp [pimcClassicalApproxPotential, normalModeHarmonic]
  have h0 : ringPolymerFreq β m ⟨0, by omega⟩ = 0 := ringPolymerFreq_zero β ⟨0, by omega⟩ rfl
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨0, by omega⟩), h0]
  ring

/-- Decoupled Gaussian factorization of the unnormalized Boltzmann weight for the classical
ring-polymer approximation:
$\exp(-U_{2m}^{\mathrm{class}}(\xi)) = \exp(-V(\xi_0 / \sqrt{\beta})) \prod_{k=0}^{2m-1}
\exp(-\frac{1}{2} \omega_k^2 \xi_k^2)$. -/
theorem exp_neg_pimcClassicalApproxPotential_eq_mul_prod (β : ℝ) {m : ℕ} (hm : 0 < m)
    (V : ℝ → ℝ) (ξ : Fin (2 * m) → ℝ) :
    Real.exp (-pimcClassicalApproxPotential β hm V ξ) =
      Real.exp (-V (ξ ⟨0, by omega⟩ / Real.sqrt β)) *
        ∏ k : Fin (2 * m), Real.exp (-(1 / 2 : ℝ) * ringPolymerFreq β m k ^ 2 * ξ k ^ 2) := by
  dsimp [pimcClassicalApproxPotential, normalModeHarmonic]
  rw [← Real.exp_sum, ← Real.exp_add, Finset.mul_sum]
  congr 1
  have hsum :
      (∑ k : Fin (2 * m), -(1 / 2 : ℝ) * ringPolymerFreq β m k ^ 2 * ξ k ^ 2) =
        -(∑ k : Fin (2 * m), (1 / 2 : ℝ) * (ringPolymerFreq β m k ^ 2 * ξ k ^ 2)) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum]; ring

/-- Because the centroid mode has zero intrinsic frequency ($\omega_0 = 0$, so its harmonic
Gaussian factor equals $1$), the Boltzmann weight of `pimcClassicalApproxPotential` factors
strictly into the classical centroid density $\exp(-V(\xi_0 / \sqrt{\beta}))$ times independent
Gaussian densities over all non-centroid modes $k \ne 0$. -/
theorem exp_neg_pimcClassicalApproxPotential_eq_mul_prod_erase (β : ℝ) {m : ℕ} (hm : 0 < m)
    (V : ℝ → ℝ) (ξ : Fin (2 * m) → ℝ) :
    Real.exp (-pimcClassicalApproxPotential β hm V ξ) =
      Real.exp (-V (ξ ⟨0, by omega⟩ / Real.sqrt β)) *
        ∏ k ∈ Finset.univ.erase ⟨0, by omega⟩,
          Real.exp (-(1 / 2 : ℝ) * ringPolymerFreq β m k ^ 2 * ξ k ^ 2) := by
  rw [exp_neg_pimcClassicalApproxPotential_eq_mul_prod]
  congr 1
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ⟨0, by omega⟩)]
  simp

end Papers.arxiv_2604_05303
