module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vitali Vougalter, "Solvability in the sense
   of sequences for certain non-Fredholm operators with a drift and Laplace and bi-Laplace
   operators", arXiv:2606.31922, https://arxiv.org/abs/2606.31922v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2606_31922/README.md.
-/

public import Papers.arxiv_2606_31922.PeriodicInterval
public import Papers.arxiv_2606_31922.RealLinePositiveMass
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-!
# Spectral Properties, Drift Regularization, and Concrete Solvability Witnesses

This module formalizes the Section 1 spectral and regularization properties of the fourth-order
operators $L_{a,b}$ on $\mathbb{R}$ and $l_{a,b}$ on $I = [0, 2\pi]$ with periodic boundary
conditions, proves sharpness of the transport hypothesis $b \ne 0$ and the zero-mean constraint
$H_0^4(I)$, and constructs concrete non-degenerate intended-domain witnesses for positive-mass and
zero-mass solvability in the sense of sequences.

## Main declarations

- `Papers.arxiv_2606_31922.periodicHarmonic`,
  `Papers.arxiv_2606_31922.periodicOpSobolev_periodicHarmonic`,
  `Papers.arxiv_2606_31922.periodicOp_periodicHarmonic`,
  `Papers.arxiv_2606_31922.periodicOpSobolev_eigenvalue_iff`: Fourier harmonic eigenfunctions
  $e^{i n x}$ in $H^4(I)$ and exact eigenvalue set $\{\lambda_{a,b}(n) \mid n \in \mathbb{Z}\}$.
- `Papers.arxiv_2606_31922.symbol_int_injective`,
  `Papers.arxiv_2606_31922.periodicOp_eigenvector_eq_smul_periodicHarmonic`,
  `Papers.arxiv_2606_31922.periodicOp_l2_eigenvector_eq_smul_periodicHarmonic`: injectivity of
  $n \mapsto \lambda_{a,b}(n)$ and simplicity of all eigenvalues of $l_{a,b}$ when $b \ne 0$.
- `Papers.arxiv_2606_31922.symbol_zero_drift_has_real_root`,
  `Papers.arxiv_2606_31922.drift_regularizes_essential_spectrum`,
  `Papers.arxiv_2606_31922.periodicOp_zero_drift_resonant_kernel`,
  `Papers.arxiv_2606_31922.periodicOp_zero_mass_unconstrained_not_injective`: drift
  regularization of the essential spectrum, resonant driftless kernel modes for
  $a = n_0^2 + n_0^4$, and non-injectivity of unconstrained $l_{0,b}$ on $H^4(I)$.
- `Papers.arxiv_2606_31922.exists_nonzero_realLine_pos_mass_seq_witness`,
  `Papers.arxiv_2606_31922.exists_nonzero_periodic_zero_mass_seq_witness`,
  `Papers.arxiv_2606_31922.exists_unsolvable_periodic_zero_mass_witness`: concrete
  non-degenerate sequence-solvability and non-existence witnesses on $\mathbb{R}$ and $[0, 2\pi]$.

## Source correspondence

- Source paper: Vitali Vougalter, `arXiv:2606.31922v1` (`seqdrnbif.tex`).
- Essential spectrum of $L_{a,b}$ and regularization by the drift term: `seqdrnbif.tex`,
  Section 1, lines 164–180.
- Eigenvalues $\lambda_{a,b}(n)$, Fourier harmonic eigenfunctions, and simple spectrum of
  $l_{a,b}$: `seqdrnbif.tex`, Section 1, lines 311–321.
- Restriction of $l_{0,b}$ to $H_0^4(I)$ and singular resonant modes when $b = 0$ with
  $a = n_0^2 + n_0^4$: `seqdrnbif.tex`, Section 1, lines 337–342 and 417–421.

## Formalization Notes

None. Formalized under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2606_31922

open scoped BesselPotentialSpace ENNReal Topology
open Filter MeasureTheory Set

/-! ### Fourier Harmonic Eigenfunctions and Simple Spectrum of $l_{a,b}$ on $H^4(I)$ -/

/-- The $n$-th periodic Fourier harmonic in $H^4(I)$ (`TauCeti.CircleSobolev 4 ℂ`), whose $k$-th
Fourier coefficient is $\delta_{k,n}$ and whose continuous representative on
$\mathbb{R} / 2\pi\mathbb{Z}$ is $x \mapsto e^{i n x}$. -/
def periodicHarmonic (n : ℤ) : TauCeti.CircleSobolev 4 ℂ :=
  TauCeti.CircleSobolev.single n 1

theorem periodicHarmonic_def (n : ℤ) :
    periodicHarmonic n = TauCeti.CircleSobolev.single n 1 := by rfl

@[simp]
theorem coeff_periodicHarmonic (n k : ℤ) :
    (periodicHarmonic n).coeff k = if k = n then 1 else 0 := by
  rw [periodicHarmonic_def, TauCeti.CircleSobolev.coeff_single, Pi.single_apply]

/-- Every Fourier harmonic `periodicHarmonic n` is a nonzero element of $H^4(I)$. -/
theorem periodicHarmonic_ne_zero (n : ℤ) : periodicHarmonic n ≠ 0 := fun h ↦ by
  have hcoeff := congrArg (fun u : TauCeti.CircleSobolev 4 ℂ ↦ u.coeff n) h; simp at hcoeff

/-- A Fourier harmonic `periodicHarmonic n` belongs to the zero-mean subspace $H_0^4(I)$ if and
only if $n \ne 0$. -/
theorem mem_periodicH4ZeroMean_periodicHarmonic_iff (n : ℤ) :
    periodicHarmonic n ∈ periodicH4ZeroMean ↔ n ≠ 0 := by
  rw [mem_periodicH4ZeroMean_iff, coeff_periodicHarmonic]; simp [eq_comm]

/-- The continuous representative of `periodicHarmonic n` on $\mathbb{R} / 2\pi\mathbb{Z}$ is the
character `@fourier (2 * Real.pi) n`. -/
@[simp]
theorem toContinuousMap_periodicHarmonic (n : ℤ) :
    TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) (periodicHarmonic n) =
      @fourier (2 * Real.pi) n := by
  rw [periodicHarmonic_def, TauCeti.CircleSobolev.toContinuousMap_single]; ext z; simp

/-- Evaluated at any real point $x \in \mathbb{R}$, the continuous representative of
`periodicHarmonic n` equals $e^{i n x}$. -/
theorem toContinuousMap_periodicHarmonic_coe_apply (n : ℤ) (x : ℝ) :
    TauCeti.CircleSobolev.toContinuousMap (2 * Real.pi) (by norm_num) (periodicHarmonic n)
      (x : AddCircle (2 * Real.pi)) = Complex.exp (Complex.I * (n : ℂ) * (x : ℂ)) := by
  rw [toContinuousMap_periodicHarmonic, fourier_coe_apply]; congr 1
  have hpi : (2 * (Real.pi : ℂ)) ≠ 0 := by norm_cast; exact Real.two_pi_pos.ne'
  field_simp [hpi]; push_cast; ring

/-- Each Fourier harmonic `periodicHarmonic n` is an eigenfunction of `periodicOpSobolev a b` with
eigenvalue $\lambda_{a,b}(n) = n^2 + n^4 - a - i b n$. -/
theorem periodicOpSobolev_periodicHarmonic (a b : ℝ) (n : ℤ) :
    periodicOpSobolev a b (periodicHarmonic n) =
      symbol a b (n : ℝ) •
        TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) (periodicHarmonic n) := by
  ext k
  simp only [coeff_periodicOpSobolev, TauCeti.CircleSobolev.coeff_smul,
    TauCeti.CircleSobolev.coeff_inclusion, Pi.smul_apply, smul_eq_mul, coeff_periodicHarmonic]
  split_ifs with hk
  · subst hk; rfl
  · simp

/-- Action of $l_{a,b} : H^4(I) \to L^2(\mathbb{R} / 2\pi\mathbb{Z})$ on `periodicHarmonic n`:
$l_{a,b}(e^{i n x}) = \lambda_{a,b}(n) e^{i n x}$. -/
theorem periodicOp_periodicHarmonic (a b : ℝ) (n : ℤ) :
    periodicOp a b (periodicHarmonic n) =
      symbol a b (n : ℝ) •
        ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (@fourier (2 * Real.pi) n) := by
  rw [periodicOp_def, periodicOpSobolev_periodicHarmonic, map_smul,
    TauCeti.CircleSobolev.toLpₗᵢ_inclusion_eq_toLp_toContinuousMap (2 * Real.pi) (by norm_num),
    toContinuousMap_periodicHarmonic]

/-- A complex number $\mu \in \mathbb{C}$ is an eigenvalue of $l_{a,b}$ on $H^4(I)$ if and only if
$\mu = \lambda_{a,b}(n)$ for some $n \in \mathbb{Z}$. -/
theorem periodicOpSobolev_eigenvalue_iff (a b : ℝ) (μ : ℂ) :
    (∃ u : TauCeti.CircleSobolev 4 ℂ, u ≠ 0 ∧
      periodicOpSobolev a b u =
        μ • TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) u) ↔
      ∃ n : ℤ, μ = symbol a b (n : ℝ) := by
  refine ⟨fun ⟨u, hu_ne, hu_eig⟩ ↦ ?_, fun ⟨n, hμ⟩ ↦ hμ ▸
    ⟨periodicHarmonic n, periodicHarmonic_ne_zero n, periodicOpSobolev_periodicHarmonic a b n⟩⟩
  have hex : ∃ n : ℤ, u.coeff n ≠ 0 := by
    by_contra! hall
    exact hu_ne (TauCeti.CircleSobolev.ext (funext hall))
  obtain ⟨n, hn⟩ := hex
  have hmode := congrArg (fun v : TauCeti.CircleSobolev 0 ℂ ↦ v.coeff n) hu_eig
  simp only [coeff_periodicOpSobolev, TauCeti.CircleSobolev.coeff_smul,
    TauCeti.CircleSobolev.coeff_inclusion, Pi.smul_apply, smul_eq_mul] at hmode
  exact ⟨n, (mul_right_cancel₀ hn hmode).symm⟩

/-- When $b \ne 0$, the characteristic symbol $p \mapsto \lambda_{a,b}(p)$ is injective on
$\mathbb{R}$. -/
theorem symbol_injective {a b : ℝ} (hb : b ≠ 0) :
    Function.Injective (symbol a b) := by
  intro p q hpq
  have him := congrArg Complex.im hpq
  simp only [symbol_im, neg_inj] at him
  exact mul_left_cancel₀ hb him

/-- When $b \ne 0$, the discrete eigenvalue map $n \mapsto \lambda_{a,b}(n)$ is injective on
$\mathbb{Z}$, so distinct Fourier modes have distinct eigenvalues. -/
theorem symbol_int_injective {a b : ℝ} (hb : b ≠ 0) :
    Function.Injective (fun n : ℤ ↦ symbol a b (n : ℝ)) :=
  (symbol_injective hb).comp Int.cast_injective

/-- Simplicity of every eigenvalue $\lambda_{a,b}(n)$ of `periodicOpSobolev a b` when $b \ne 0$:
the $\lambda_{a,b}(n)$-eigenspace in $H^4(I)$ is spanned by `periodicHarmonic n`. -/
theorem periodicOp_eigenvector_eq_smul_periodicHarmonic {a b : ℝ} (hb : b ≠ 0) (n : ℤ)
    (u : TauCeti.CircleSobolev 4 ℂ) :
    periodicOpSobolev a b u =
      symbol a b (n : ℝ) •
        TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) u ↔
      u = u.coeff n • periodicHarmonic n := by
  refine ⟨fun heig ↦ ?_, fun hu ↦ ?_⟩
  · ext k
    simp only [TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
      coeff_periodicHarmonic]
    split_ifs with hk
    · subst hk; simp
    · rw [mul_zero]
      have hmode := congrArg (fun v : TauCeti.CircleSobolev 0 ℂ ↦ v.coeff k) heig
      simp only [coeff_periodicOpSobolev, TauCeti.CircleSobolev.coeff_smul,
        TauCeti.CircleSobolev.coeff_inclusion, Pi.smul_apply, smul_eq_mul] at hmode
      have hsub : (symbol a b (k : ℝ) - symbol a b (n : ℝ)) * u.coeff k = 0 := by
        linear_combination hmode
      have hsym_ne : symbol a b (k : ℝ) - symbol a b (n : ℝ) ≠ 0 :=
        sub_ne_zero.mpr fun h ↦ hk (symbol_int_injective hb h)
      exact (mul_eq_zero.mp hsub).resolve_left hsym_ne
  · let c : ℂ := u.coeff n
    have hu' : u = c • periodicHarmonic n := hu
    rw [hu', map_smul, periodicOpSobolev_periodicHarmonic, map_smul, smul_comm]

/-- $L^2(\mathbb{R} / 2\pi\mathbb{Z})$ formulation of eigenvalue simplicity for $l_{a,b}$ when
$b \ne 0$: any $u \in H^4(I)$ satisfying $l_{a,b} u = \lambda_{a,b}(n) u$ in $L^2$ is a scalar
multiple of `periodicHarmonic n`. -/
theorem periodicOp_l2_eigenvector_eq_smul_periodicHarmonic {a b : ℝ} (hb : b ≠ 0) (n : ℤ)
    (u : TauCeti.CircleSobolev 4 ℂ) :
    periodicOp a b u =
      symbol a b (n : ℝ) •
        TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi)
          (TauCeti.CircleSobolev.inclusion (show (0 : ℝ) ≤ 4 by norm_num) u) ↔
      u = u.coeff n • periodicHarmonic n := by
  rw [periodicOp_def, ← map_smul, (TauCeti.CircleSobolev.toLpₗᵢ (2 * Real.pi)).injective.eq_iff,
    periodicOp_eigenvector_eq_smul_periodicHarmonic hb n u]

/-! ### Drift Regularization ($b \ne 0$) and Sharpness of the Zero-Mean Constraint -/

/-- For every $a \ge 0$, the driftless symbol $\lambda_{a,0}(p) = p^2 + p^4 - a$ vanishes at the
nonnegative real frequency $p = \sqrt{(\sqrt{1 + 4a} - 1) / 2}$, so $0$ belongs to the essential
spectrum curve $\{\lambda_{a,0}(p) \mid p \in \mathbb{R}\}$. -/
theorem symbol_zero_drift_has_real_root {a : ℝ} (ha : 0 ≤ a) :
    ∃ p : ℝ, 0 ≤ p ∧ symbol a 0 p = 0 := by
  let r : ℝ := (Real.sqrt (1 + 4 * a) - 1) / 2
  have h1 : 1 ≤ Real.sqrt (1 + 4 * a) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 4 * a) := Real.sqrt_le_sqrt (by linarith)
  have hr_nonneg : 0 ≤ r := by dsimp [r]; linarith
  refine ⟨Real.sqrt r, Real.sqrt_nonneg r, ?_⟩
  have hsq_14a : Real.sqrt (1 + 4 * a) ^ 2 = 1 + 4 * a := Real.sq_sqrt (by linarith)
  have hr_eq : r + r ^ 2 - a = 0 := by
    dsimp [r]
    nlinarith [hsq_14a]
  have hp2 : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr_nonneg
  have hp4 : Real.sqrt r ^ 4 = r ^ 2 := by
    calc Real.sqrt r ^ 4 = (Real.sqrt r ^ 2) ^ 2 := by ring
      _ = r ^ 2 := by rw [hp2]
  rw [symbol_def, hp2, hp4, hr_eq]
  simp

/-- When $a = 0$, the origin $0 \in \mathbb{C}$ lies in the range of $p \mapsto \lambda_{0,b}(p)$
at frequency $p = 0$ for every drift $b \in \mathbb{R}$. -/
theorem symbol_zero_mass_mem_range (b : ℝ) :
    (0 : ℂ) ∈ Set.range (symbol 0 b) :=
  ⟨0, by simp⟩

/-- Regularization of the essential-spectrum curve by a nonzero drift $b \ne 0$ for $a > 0$:
without drift ($b = 0$) the symbol $\lambda_{a,0}$ vanishes at nonzero symmetric real frequencies
$\pm p$, whereas with drift ($b \ne 0$) the symbol $\lambda_{a,b}$ is uniformly bounded away from
$0$ on $\mathbb{R}$. -/
theorem drift_regularizes_essential_spectrum {a b : ℝ} (ha : 0 < a) (hb : b ≠ 0) :
    (∃ p : ℝ, p ≠ 0 ∧ symbol a 0 p = 0 ∧ symbol a 0 (-p) = 0) ∧
      (∀ p : ℝ, symbol a b p ≠ 0) ∧
      ∃ δ > 0, ∀ p : ℝ, δ ≤ ‖symbol a b p‖ := by
  obtain ⟨p, _, hp0⟩ := symbol_zero_drift_has_real_root ha.le
  have hp_ne : p ≠ 0 := by
    intro hp_zero
    subst hp_zero
    have ha0 : ((-a : ℝ) : ℂ) = 0 := by simpa using hp0
    exact ha.ne' (neg_eq_zero.mp (Complex.ofReal_eq_zero.mp ha0))
  have hneg : symbol a 0 (-p) = 0 := by
    have heven : symbol a 0 (-p) = symbol a 0 p := by
      rw [symbol_def, symbol_def]
      push_cast
      ring
    exact heven.trans hp0
  obtain ⟨c, hc, hbound⟩ := exists_pos_lower_bound_symbol ha hb
  refine ⟨⟨p, hp_ne, hp0, hneg⟩, fun q ↦ symbol_ne_zero hb (Or.inl ha),
    Real.sqrt c, Real.sqrt_pos.mpr hc, fun q ↦ ?_⟩
  rw [← Real.sqrt_sq (norm_nonneg (symbol a b q)), Complex.sq_norm]
  exact Real.sqrt_le_sqrt (hbound q)

/-- Resonant kernel modes in the absence of drift ($b = 0$): for every integer $n_0 \ge 1$ and
$a = n_0^2 + n_0^4 > 0$, the distinct harmonics $e^{i n_0 x}$ and $e^{-i n_0 x}$ both lie in
$H_0^4(I) \cap \ker(l_{a,0})$, so $l_{a,0}$ fails to be injective even on $H_0^4(I)$. -/
theorem periodicOp_zero_drift_resonant_kernel {n₀ : ℕ} (hn₀ : 1 ≤ n₀) :
    let a : ℝ := (n₀ : ℝ) ^ 2 + (n₀ : ℝ) ^ 4
    0 < a ∧
      periodicHarmonic (n₀ : ℤ) ∈ periodicH4ZeroMean ∧
      periodicHarmonic (-(n₀ : ℤ)) ∈ periodicH4ZeroMean ∧
      periodicHarmonic (n₀ : ℤ) ≠ periodicHarmonic (-(n₀ : ℤ)) ∧
      periodicOp a 0 (periodicHarmonic (n₀ : ℤ)) = 0 ∧
      periodicOp a 0 (periodicHarmonic (-(n₀ : ℤ))) = 0 ∧
      ¬ Function.Injective (fun u : periodicH4ZeroMean ↦ periodicOp a 0 u.1) := by
  intro a
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := by exact_mod_cast (Nat.succ_le_iff.mp hn₀)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  have hmem_pos : periodicHarmonic (n₀ : ℤ) ∈ periodicH4ZeroMean :=
    (mem_periodicH4ZeroMean_periodicHarmonic_iff (n₀ : ℤ)).mpr (by omega)
  have hmem_neg : periodicHarmonic (-(n₀ : ℤ)) ∈ periodicH4ZeroMean :=
    (mem_periodicH4ZeroMean_periodicHarmonic_iff (-(n₀ : ℤ))).mpr (by omega)
  have hdistinct : periodicHarmonic (n₀ : ℤ) ≠ periodicHarmonic (-(n₀ : ℤ)) := fun heq ↦ by
    have hcoeff := congrArg (fun u : TauCeti.CircleSobolev 4 ℂ ↦ u.coeff (n₀ : ℤ)) heq
    have hne_pair : (n₀ : ℤ) ≠ -(n₀ : ℤ) := by omega
    simp [hne_pair] at hcoeff
  have hsym_pos : symbol a 0 ((n₀ : ℤ) : ℝ) = 0 := by rw [symbol_def]; dsimp [a]; push_cast; ring
  have hsym_neg : symbol a 0 (Int.cast (-(n₀ : ℤ))) = 0 := by
    rw [symbol_def]; dsimp [a]; push_cast; ring
  have hker_pos : periodicOp a 0 (periodicHarmonic (n₀ : ℤ)) = 0 := by
    rw [periodicOp_periodicHarmonic, hsym_pos, zero_smul]
  have hker_neg : periodicOp a 0 (periodicHarmonic (-(n₀ : ℤ))) = 0 := by
    rw [periodicOp_periodicHarmonic, hsym_neg, zero_smul]
  have hnot_inj : ¬ Function.Injective (fun u : periodicH4ZeroMean ↦ periodicOp a 0 u.1) :=
    fun hinj ↦ hdistinct (congrArg Subtype.val
      (hinj (a₁ := ⟨_, hmem_pos⟩) (a₂ := ⟨_, hmem_neg⟩) (hker_pos.trans hker_neg.symm)))
  exact ⟨ha_pos, hmem_pos, hmem_neg, hdistinct, hker_pos, hker_neg, hnot_inj⟩

/-- Necessity of the zero-mean subspace $H_0^4(I)$ when $a = 0$: for every $b \in \mathbb{R}$, the
nonzero constant harmonic `periodicHarmonic 0` belongs to $\ker(l_{0,b})$, so $l_{0,b}$ is not
injective on the full space $H^4(I)$. -/
theorem periodicOp_zero_mass_unconstrained_not_injective (b : ℝ) :
    periodicHarmonic 0 ≠ 0 ∧
      periodicOp 0 b (periodicHarmonic 0) = 0 ∧
      ¬ Function.Injective (periodicOp 0 b) := by
  have hker : periodicOp 0 b (periodicHarmonic 0) = 0 := by
    rw [periodicOp_periodicHarmonic, Int.cast_zero, symbol_zero_freq, neg_zero,
      Complex.ofReal_zero, zero_smul]
  exact ⟨periodicHarmonic_ne_zero 0, hker, fun hinj ↦
    periodicHarmonic_ne_zero 0 (hinj (hker.trans (map_zero (periodicOp 0 b)).symm))⟩

/-! ### Concrete Non-Degenerate Intended-Domain Witnesses -/

private def approxScalar (m : ℕ) : ℂ := ((1 + 1 / ((m : ℝ) + 1) : ℝ) : ℂ)

private theorem approxScalar_ne_one (m : ℕ) : approxScalar m ≠ 1 := fun h ↦ by
  have hreal : (1 : ℝ) + 1 / ((m : ℝ) + 1) = 1 :=
    Complex.ofReal_injective (by simpa [approxScalar] using h)
  linarith [show (0 : ℝ) < 1 / ((m : ℝ) + 1) by positivity]

private theorem approxScalar_smul_ne_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {v : E} (hv : v ≠ 0) (m : ℕ) : approxScalar m • v ≠ v := fun h ↦ by
  have hsub : (approxScalar m - 1) • v = 0 := by rw [sub_smul, one_smul, h, sub_self]
  exact (smul_eq_zero.mp hsub).elim (fun hc ↦ approxScalar_ne_one m (sub_eq_zero.mp hc)) hv

private theorem tendsto_approxScalar_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (v : E) : Tendsto (fun m : ℕ ↦ approxScalar m • v) atTop (𝓝 v) := by
  have hreal : Tendsto (fun m : ℕ ↦ (1 : ℝ) + 1 / ((m : ℝ) + 1)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hcplx : Tendsto approxScalar atTop (𝓝 (1 : ℂ)) :=
    ((Complex.continuous_ofReal.tendsto 1).comp hreal).congr fun m ↦ by
      simp [approxScalar, one_div]
  simpa using hcplx.smul_const v

/-- Concrete non-degenerate positive-mass witness on $\mathbb{R}$ ($a = 1$, $b = 1$): the unit
indicator $f = \mathbf{1}_{[0,1]} \in L^2(\mathbb{R}; \mathbb{C})$ and non-stationary sequence
$f_m = (1 + (m + 1)^{-1}) f$ satisfy $f_m \to f$ in $L^2(\mathbb{R})$ and yield nonzero solutions
$u_m \to u \ne 0$ in $H^4(\mathbb{R})$ of $L_{1,1} u_m = f_m$ and $L_{1,1} u = f$. -/
theorem exists_nonzero_realLine_pos_mass_seq_witness :
    ∃ (f : Lp ℂ 2 (volume : Measure ℝ)) (f_m : ℕ → Lp ℂ 2 (volume : Measure ℝ))
      (u : H^{4}(ℝ)) (u_m : ℕ → H^{4}(ℝ)),
      f ≠ 0 ∧ u ≠ 0 ∧ (∀ m : ℕ, f_m m ≠ f) ∧ Tendsto f_m atTop (𝓝 f) ∧
        realLineOp 1 1 u = f ∧ (∀ m : ℕ, realLineOp 1 1 (u_m m) = f_m m) ∧
        Tendsto u_m atTop (𝓝 u) := by
  have hvol : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) = 1 := by rw [Real.volume_Icc]; norm_num
  have hfin : (volume : Measure ℝ) (Set.Icc (0 : ℝ) 1) ≠ ∞ := hvol ▸ ENNReal.one_ne_top
  let f : Lp ℂ 2 (volume : Measure ℝ) :=
    MeasureTheory.indicatorConstLp 2 measurableSet_Icc hfin (1 : ℂ)
  have hf_norm : ‖f‖ = 1 := by
    rw [MeasureTheory.norm_indicatorConstLp (by norm_num) (by norm_num)]
    simp [Measure.real_def, hvol]
  have hf_ne : f ≠ 0 := fun hf0 ↦ by linarith [show ‖f‖ = 0 by simp [hf0]]
  let f_m : ℕ → Lp ℂ 2 (volume : Measure ℝ) := fun m ↦ approxScalar m • f
  have hfm_tend : Tendsto f_m atTop (𝓝 f) := tendsto_approxScalar_smul f
  obtain ⟨u, u_m, ⟨hu, _⟩, hum, hu_tend, _⟩ :=
    realLine_tendsto_of_pos (a := 1) (b := 1) one_pos one_ne_zero hfm_tend
  have hu_ne : u ≠ 0 := fun hu0 ↦ hf_ne (by rw [← hu, hu0, map_zero])
  exact ⟨f, f_m, u, u_m, hf_ne, hu_ne, approxScalar_smul_ne_self hf_ne, hfm_tend, hu,
    fun m ↦ (hum m).1, hu_tend⟩

/-- The concrete non-constant periodic continuous function $f(x) = e^{i x}$ on $I = [0, 2\pi]$. -/
def periodicFirstHarmonicI : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ) :=
  ⟨fun x ↦ Complex.exp (Complex.I * (x.1 : ℂ)), by fun_prop⟩

@[simp]
theorem periodicFirstHarmonicI_apply (x : Set.Icc (0 : ℝ) (2 * Real.pi)) :
    periodicFirstHarmonicI x = Complex.exp (Complex.I * (x.1 : ℂ)) := by rfl

/-- Endpoint periodicity $f(0) = f(2\pi)$ for $f(x) = e^{i x}$ on $[0, 2\pi]$. -/
theorem isPeriodicOnI_periodicFirstHarmonicI : IsPeriodicOnI periodicFirstHarmonicI := by
  rw [isPeriodicOnI_iff, periodicFirstHarmonicI_apply, periodicFirstHarmonicI_apply]
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  rw [show Complex.I * ((2 * Real.pi : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * Complex.I by
    push_cast; ring, Complex.exp_two_pi_mul_I]

private theorem isPeriodicOnI_smul (c : ℂ) {f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    (hf : IsPeriodicOnI f) : IsPeriodicOnI (c • f) := by
  rw [isPeriodicOnI_iff] at hf ⊢; simp [hf]

private theorem liftPeriodicI_smul (c : ℂ) {f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)}
    (hf : IsPeriodicOnI f) :
    liftPeriodicI (c • f) (isPeriodicOnI_smul c hf) = c • liftPeriodicI f hf := by
  ext z; obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico z
  simp [show x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) from ⟨hx.1, hx.2.le⟩]

private theorem liftPeriodicI_periodicFirstHarmonicI :
    liftPeriodicI periodicFirstHarmonicI isPeriodicOnI_periodicFirstHarmonicI =
      @fourier (2 * Real.pi) 1 := by
  ext z; obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico z
  have hxIcc : x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := ⟨hx.1, hx.2.le⟩
  rw [liftPeriodicI_coe_apply _ _ hxIcc, ← toContinuousMap_periodicHarmonic 1,
    toContinuousMap_periodicHarmonic_coe_apply 1 x, periodicFirstHarmonicI_apply]; simp

/-- Concrete non-degenerate periodic zero-mass sequence witness on $I = [0, 2\pi]$ for $b \ne 0$:
the non-constant periodic function $f(x) = e^{i x}$ and zero-mean sequence
$f_m(x) = (1 + (m + 1)^{-1}) e^{i x}$ converge uniformly in $C(I)$ and have unique solutions
$u_m \to u = \lambda_{0,b}(1)^{-1} e^{i x} \ne 0$ in $H_0^4(I)$. -/
theorem exists_nonzero_periodic_zero_mass_seq_witness {b : ℝ} (hb : b ≠ 0) :
    ∃ (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ))
      (f_m : ℕ → C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ))
      (hf : IsPeriodicOnI f) (hfm : ∀ m : ℕ, IsPeriodicOnI (f_m m))
      (u : periodicH4ZeroMean) (u_m : ℕ → periodicH4ZeroMean),
      (∃ x y : Set.Icc (0 : ℝ) (2 * Real.pi), f x ≠ f y) ∧
        Tendsto f_m atTop (𝓝 f) ∧
        u.1 = (symbol 0 b 1)⁻¹ • periodicHarmonic 1 ∧
        u.1 ≠ 0 ∧
        periodicOp 0 b u.1 =
          ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf) ∧
        (∀ m : ℕ, ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI (f_m m) (hfm m) x = 0 ∧
          periodicOp 0 b (u_m m).1 =
            ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI (f_m m) (hfm m))) ∧
        Tendsto u_m atTop (𝓝 u) := by
  let f := periodicFirstHarmonicI
  have hf : IsPeriodicOnI f := isPeriodicOnI_periodicFirstHarmonicI
  let f_m : ℕ → C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ) := fun m ↦ approxScalar m • f
  have hfm : ∀ m : ℕ, IsPeriodicOnI (f_m m) := fun m ↦ isPeriodicOnI_smul (approxScalar m) hf
  have hfm_tend : Tendsto f_m atTop (𝓝 f) := tendsto_approxScalar_smul f
  have hint_fourier : ∫ x in (0 : ℝ)..2 * Real.pi, (@fourier (2 * Real.pi) 1) x = 0 := by
    have hmem : periodicHarmonic 1 ∈ periodicH4ZeroMean := by simp
    simpa [toContinuousMap_periodicHarmonic] using
      (mem_periodicH4ZeroMean_iff_integral_eq_zero (periodicHarmonic 1)).mp hmem
  have horth_m : ∀ m : ℕ, ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI (f_m m) (hfm m) x = 0 := by
    intro m
    have hlift : liftPeriodicI (f_m m) (hfm m) = approxScalar m • @fourier (2 * Real.pi) 1 :=
      (liftPeriodicI_smul (approxScalar m) hf).trans
        (congrArg (approxScalar m • ·) liftPeriodicI_periodicFirstHarmonicI)
    rw [hlift]
    simp only [ContinuousMap.smul_apply, intervalIntegral.integral_smul, hint_fourier, smul_zero]
  obtain ⟨hf', u, u_m, _, ⟨hu_op, hu_uniq⟩, hum_spec, hu_tend, _⟩ :=
    periodic_tendsto_of_zero hb hfm hfm_tend horth_m
  have hsym_ne : symbol 0 b 1 ≠ 0 := symbol_ne_zero hb (Or.inr one_ne_zero)
  let u_exp : periodicH4ZeroMean :=
    ⟨(symbol 0 b 1)⁻¹ • periodicHarmonic 1, by
      rw [mem_periodicH4ZeroMean_iff, TauCeti.CircleSobolev.coeff_smul, Pi.smul_apply]; simp⟩
  have hu_exp_op : periodicOp 0 b u_exp.1 =
      ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf') := by
    have hprf : liftPeriodicI f hf' = @fourier (2 * Real.pi) 1 :=
      liftPeriodicI_periodicFirstHarmonicI
    rw [show u_exp.1 = (symbol 0 b 1)⁻¹ • periodicHarmonic 1 from rfl, map_smul,
      periodicOp_periodicHarmonic, Int.cast_one, smul_smul, inv_mul_cancel₀ hsym_ne, one_smul,
      hprf]
  have hu_val : u.1 = (symbol 0 b 1)⁻¹ • periodicHarmonic 1 :=
    congrArg Subtype.val (hu_uniq u_exp hu_exp_op).symm
  have hu_ne : u.1 ≠ 0 :=
    hu_val ▸ smul_ne_zero (inv_ne_zero hsym_ne) (periodicHarmonic_ne_zero 1)
  have hnonconst : ∃ x y : Set.Icc (0 : ℝ) (2 * Real.pi), f x ≠ f y := by
    refine ⟨⟨0, le_rfl, Real.two_pi_pos.le⟩,
      ⟨Real.pi, Real.pi_pos.le, by linarith [Real.pi_pos]⟩, ?_⟩
    simp only [f, periodicFirstHarmonicI_apply, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    rw [show Complex.I * (Real.pi : ℂ) = (Real.pi : ℂ) * Complex.I by ring, Complex.exp_pi_mul_I]
    norm_num
  exact ⟨f, f_m, hf', hfm, u, u_m, hnonconst, hfm_tend, hu_val, hu_ne, hu_op,
    fun m ↦ ⟨horth_m m, (hum_spec m).1⟩, hu_tend⟩

/-- Concrete unsolvable periodic zero-mass witness on $I = [0, 2\pi]$: the constant periodic
function $f \equiv 1$ satisfies $\int_0^{2\pi} f(x)\,dx = 2\pi \ne 0$, and for every $b \in
\mathbb{R}$ the equation $l_{0,b} u = f$ admits no solution in $H^4(I)$ (hence none in
$H_0^4(I)$). -/
theorem exists_unsolvable_periodic_zero_mass_witness (b : ℝ) :
    ∃ (f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ)) (hf : IsPeriodicOnI f),
      ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x = (2 * Real.pi : ℂ) ∧
        ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x ≠ 0 ∧
        (¬ ∃ u : TauCeti.CircleSobolev 4 ℂ,
          periodicOp 0 b u =
            ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf)) ∧
        (¬ ∃ u : periodicH4ZeroMean,
          periodicOp 0 b u.1 =
            ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf)) := by
  let f : C(Set.Icc (0 : ℝ) (2 * Real.pi), ℂ) := ContinuousMap.const _ 1
  have hf : IsPeriodicOnI f := by rw [isPeriodicOnI_iff]; rfl
  have hlift : liftPeriodicI f hf = @fourier (2 * Real.pi) 0 := by
    ext z; obtain ⟨x, hx, rfl⟩ := AddCircle.eq_coe_Ico z
    simp [f, show x ∈ Set.Icc (0 : ℝ) (2 * Real.pi) from ⟨hx.1, hx.2.le⟩]
  have hint : ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x = (2 * Real.pi : ℂ) := by
    rw [hlift]; simp [Complex.real_smul]
  have hint_ne : ∫ x in (0 : ℝ)..2 * Real.pi, liftPeriodicI f hf x ≠ 0 := by
    rw [hint]; norm_cast; exact Real.two_pi_pos.ne'
  have hno_h4 : ¬ ∃ u : TauCeti.CircleSobolev 4 ℂ,
      periodicOp 0 b u =
        ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ (liftPeriodicI f hf) := by
    rintro ⟨u, hu⟩
    have hmode :=
      congrArg (fun g : Lp ℂ 2 (AddCircle.haarAddCircle (T := 2 * Real.pi)) ↦ fourierCoeff g 0) hu
    rw [fourierCoeff_periodicOp, Int.cast_zero, symbol_zero_freq, neg_zero, Complex.ofReal_zero,
      zero_mul, fourierCoeff_toLp, hlift, ← toContinuousMap_periodicHarmonic 0,
      TauCeti.CircleSobolev.fourierCoeff_toContinuousMap, coeff_periodicHarmonic] at hmode
    simp at hmode
  exact ⟨f, hf, hint, hint_ne, hno_h4, fun ⟨u, hu⟩ ↦ hno_h4 ⟨u.1, hu⟩⟩

end Papers.arxiv_2606_31922
