module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingchen Xia, Kewei Zhang, "A
   counterexample to the bounded mass property", arXiv:2608.21053,
   https://arxiv.org/abs/2608.21053. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_21053.Defs
public import Mathlib.Analysis.Fourier.AddCircle

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Geometry.Manifold.Complex.Orientation
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.ChangeOfVariables
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Prod.Basic

/-!
# Heat Kernel and Fourier Analysis on the Elliptic Fiber for `arXiv:2608.21053`

Heat kernel `k_t`, normalized Haar area integral `∫_E · dA_E`, Fourier characters `χ_{p,q}`,
orthonormality, Parseval's identity, Fourier expansion `\eqref{eq:heat-Fourier}`, heat equation
`\eqref{eq:heat-equation}`, joint smoothness, and exponential convergence `k_t → 1` as `t → ∞`.

## Source correspondence

- Compiled source `main.tex` (`arXiv:2608.21053`), §§2.2, 3.1:
  `\eqref{eq:def-dA}`, `\eqref{eq:heat-kernel}`, `\eqref{eq:character-derivatives}`,
  `\eqref{eq:heat-Fourier}`, `\eqref{eq:heat-equation}`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TauCeti.SmoothForm
open scoped ComplexConjugate ContDiff Manifold Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2608_21053

/-! ### 1. Lattice Coordinates, Heat Kernel `k_t`, Positivity, and Continuity -/

private def ellipticLatticeMap (mn : ℤ × ℤ) : ellipticLattice :=
  ⟨(mn.1 : ℂ) + (mn.2 : ℂ) * ((2 * Real.pi : ℝ) * Complex.I),
    (mem_ellipticLattice_iff _).mpr ⟨mn.1, mn.2, by push_cast; ring⟩⟩

private lemma ellipticLatticeMap_bijective : Function.Bijective ellipticLatticeMap := by
  refine ⟨fun ⟨m₁, n₁⟩ ⟨m₂, n₂⟩ h ↦ ?_, fun ⟨z, hz⟩ ↦ ?_⟩
  · have hc := congrArg Subtype.val h
    have hre := congrArg Complex.re hc
    have him := congrArg Complex.im hc
    simp only [ellipticLatticeMap, Complex.add_re, Complex.intCast_re, Complex.mul_re,
      Complex.intCast_im, Complex.ofReal_im, Complex.I_re, mul_zero, sub_zero, Complex.ofReal_re,
      Complex.I_im, mul_one, Complex.mul_im, zero_mul, add_zero] at hre him
    have hm : m₁ = m₂ := Int.cast_injective hre
    have him' : (n₁ : ℝ) * (2 * Real.pi) = (n₂ : ℝ) * (2 * Real.pi) := by
      simpa [mul_assoc] using him
    have hn : n₁ = n₂ := Int.cast_injective (mul_right_cancel₀ Real.two_pi_pos.ne' him')
    exact Prod.ext hm hn
  · obtain ⟨m, n, rfl⟩ := (mem_ellipticLattice_iff z).mp hz
    exact ⟨(m, n), Subtype.ext (by simp [ellipticLatticeMap, mul_assoc])⟩

private def ellipticLatticeEquiv : ℤ × ℤ ≃ ellipticLattice :=
  Equiv.ofBijective ellipticLatticeMap ellipticLatticeMap_bijective

private lemma ellipticLatticeEquiv_apply (m n : ℤ) :
    (ellipticLatticeEquiv (m, n) : ℂ) =
      (m : ℂ) + (n : ℂ) * ((2 * Real.pi : ℝ) * Complex.I) := rfl

private lemma norm_sub_ellipticLattice_sq (z : ℂ) (m n : ℤ) :
    ‖z - (ellipticLatticeEquiv (m, n) : ℂ)‖ ^ 2 =
      (z.re - m) ^ 2 + (z.im - 2 * Real.pi * n) ^ 2 := by
  rw [ellipticLatticeEquiv_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im, Complex.intCast_re,
    Complex.intCast_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, sub_zero, mul_one, zero_mul, add_zero, zero_add, sq]
  ring

private lemma summable_nat_pow_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ k * Real.exp (-c * (n : ℝ) ^ 2) := by
  have hc2 : 0 < c / 2 := half_pos hc
  let K : ℝ := (k.factorial : ℝ) / (c / 2) ^ k
  have hle (n : ℕ) : (n : ℝ) ^ k * Real.exp (-c * (n : ℝ) ^ 2) ≤ K * (Real.exp (-(c / 2))) ^ n := by
    have hpow_le : (n : ℝ) ^ k ≤ (n : ℝ) ^ (2 * k) := by
      rcases eq_or_ne n 0 with rfl | hn
      · by_cases hk : k = 0 <;> simp [hk]
      · exact pow_le_pow_right₀ (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero hn))
          (by omega)
    have h1 : (n : ℝ) ^ k * Real.exp (-(c / 2) * (n : ℝ) ^ 2) ≤ K := by
      have hpow := Real.pow_div_factorial_le_exp ((c / 2) * (n : ℝ) ^ 2) (by positivity) k
      have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      have h2k : (n : ℝ) ^ (2 * k) ≤ K * Real.exp ((c / 2) * (n : ℝ) ^ 2) := by
        rw [mul_pow, ← pow_mul] at hpow
        have hdiv : (c / 2) ^ k * ((n : ℝ) ^ (2 * k)) / (k.factorial : ℝ) ≤
            Real.exp ((c / 2) * (n : ℝ) ^ 2) := by
          simpa using hpow
        dsimp only [K]; rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
        rw [div_le_iff₀ hfac] at hdiv; linarith
      calc (n : ℝ) ^ k * Real.exp (-(c / 2) * (n : ℝ) ^ 2)
          ≤ (n : ℝ) ^ (2 * k) * Real.exp (-(c / 2) * (n : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right hpow_le (Real.exp_pos _).le
        _ ≤ K * (Real.exp ((c / 2) * (n : ℝ) ^ 2) * Real.exp (-(c / 2) * (n : ℝ) ^ 2)) := by
            rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right h2k (Real.exp_pos _).le
        _ = K := by
            rw [← Real.exp_add, show c / 2 * (n : ℝ) ^ 2 + -(c / 2) * (n : ℝ) ^ 2 = 0 by ring,
              Real.exp_zero, mul_one]
    have hn_sq : (n : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast Nat.le_self_pow two_ne_zero n
    have hexp : Real.exp (-(c / 2) * (n : ℝ) ^ 2) ≤ (Real.exp (-(c / 2))) ^ n := by
      rw [← Real.exp_nat_mul]; exact Real.exp_le_exp.mpr (by nlinarith)
    calc (n : ℝ) ^ k * Real.exp (-c * (n : ℝ) ^ 2)
        = ((n : ℝ) ^ k * Real.exp (-(c / 2) * (n : ℝ) ^ 2)) *
            Real.exp (-(c / 2) * (n : ℝ) ^ 2) := by
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      _ ≤ K * (Real.exp (-(c / 2))) ^ n := mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
  exact Summable.of_nonneg_of_le (fun _ ↦ by positivity) hle
    ((summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (by linarith))).mul_left K)

private lemma summable_int_abs_pow_mul_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) (k : ℕ) :
    Summable fun m : ℤ ↦ |(m : ℝ)| ^ k * Real.exp (-c * (m : ℝ) ^ 2) := by
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨?_, ?_⟩
  · simpa [abs_of_nonneg] using summable_nat_pow_mul_exp_neg_mul_sq hc k
  · simpa [abs_neg, abs_of_nonneg] using summable_nat_pow_mul_exp_neg_mul_sq hc k

private lemma summable_exp_neg_mul_int_sq {c : ℝ} (hc : 0 < c) (a : ℝ) :
    Summable fun m : ℤ ↦ Real.exp (-c * (a - m) ^ 2) := by
  have hle (m : ℤ) : Real.exp (-c * (a - m) ^ 2) ≤
      Real.exp (c * a ^ 2) * Real.exp (-(c / 2) * (m : ℝ) ^ 2) := by
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hsq : (0 : ℝ) ≤ (2 * a - m) ^ 2 / 2 := by positivity
    linarith [show c * a ^ 2 + -(c / 2) * (m : ℝ) ^ 2 - (-c * (a - m) ^ 2) =
        c * ((2 * a - m) ^ 2 / 2) by ring, mul_nonneg hc.le hsq]
  have h0 :=
    (summable_int_abs_pow_mul_exp_neg_mul_sq (half_pos hc) 0).mul_left (Real.exp (c * a ^ 2))
  simp only [pow_zero, one_mul] at h0
  exact Summable.of_nonneg_of_le (fun _ ↦ (Real.exp_pos _).le) hle h0

/-- Lift to `ℂ` of the elliptic fiber heat kernel `k_t(w)` (`\eqref{eq:heat-kernel}`). -/
def heatKernelLift (t : ℝ) (z : ℂ) : ℝ :=
  (2 / t) * ∑' l : ellipticLattice, Real.exp (- ‖z - (l : ℂ)‖ ^ 2 / t)

/-- Definitional formula for `heatKernelLift`. -/
theorem heatKernelLift_def (t : ℝ) (z : ℂ) :
    heatKernelLift t z = (2 / t) * ∑' l : ellipticLattice, Real.exp (- ‖z - (l : ℂ)‖ ^ 2 / t) := by
  rw [heatKernelLift]

/-- Summability of the lattice heat-kernel series for `0 < t`. -/
theorem summable_heatKernelLift {t : ℝ} (ht : 0 < t) (z : ℂ) :
    Summable fun l : ellipticLattice ↦ Real.exp (- ‖z - (l : ℂ)‖ ^ 2 / t) := by
  rw [← ellipticLatticeEquiv.summable_iff]
  have hre := summable_exp_neg_mul_int_sq (inv_pos.mpr ht) z.re
  have him : Summable fun n : ℤ ↦
      Real.exp (- (4 * Real.pi ^ 2 / t) * (z.im / (2 * Real.pi) - n) ^ 2) :=
    summable_exp_neg_mul_int_sq (by positivity) (z.im / (2 * Real.pi))
  have hprod := hre.mul_of_nonneg him (fun _ ↦ (Real.exp_pos _).le) (fun _ ↦ (Real.exp_pos _).le)
  refine hprod.congr fun ⟨m, n⟩ ↦ ?_
  simp only [Function.comp_apply, norm_sub_ellipticLattice_sq, ← Real.exp_add]
  congr 1
  have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
  field_simp; ring

/-- Factorization of `heatKernelLift t z` into real and imaginary 1D theta sums for `0 < t`. -/
theorem heatKernelLift_factor {t : ℝ} (ht : 0 < t) (z : ℂ) :
    heatKernelLift t z =
      (2 / t) * (∑' m : ℤ, Real.exp (- (z.re - m) ^ 2 / t)) *
        (∑' n : ℤ, Real.exp (- (z.im - 2 * Real.pi * n) ^ 2 / t)) := by
  rw [heatKernelLift_def, ← ellipticLatticeEquiv.tsum_eq]
  have h1 : Summable fun m : ℤ ↦ Real.exp (- (z.re - m) ^ 2 / t) := by
    simpa [neg_mul, div_eq_inv_mul] using summable_exp_neg_mul_int_sq (inv_pos.mpr ht) z.re
  have h2 : Summable fun n : ℤ ↦ Real.exp (- (z.im - 2 * Real.pi * n) ^ 2 / t) := by
    have h2' := summable_exp_neg_mul_int_sq (c := 4 * Real.pi ^ 2 / t) (by positivity)
      (z.im / (2 * Real.pi))
    refine h2'.congr fun n ↦ ?_
    congr 1
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    field_simp; ring
  have htsum : (∑' mn : ℤ × ℤ, Real.exp (- ‖z - (ellipticLatticeEquiv mn : ℂ)‖ ^ 2 / t)) =
      (∑' m : ℤ, Real.exp (- (z.re - m) ^ 2 / t)) *
        (∑' n : ℤ, Real.exp (- (z.im - 2 * Real.pi * n) ^ 2 / t)) := by
    have hmul := tsum_mul_tsum_of_summable_norm h1.norm h2.norm
    refine Eq.trans ?_ hmul.symm
    congr 1 with ⟨m, n⟩
    rw [norm_sub_ellipticLattice_sq, ← Real.exp_add]
    congr 1
    ring
  rw [htsum, mul_assoc]

/-- `heatKernelLift t` is invariant under shifts by `ellipticLattice`. -/
theorem heatKernelLift_add_lattice (t : ℝ) (z : ℂ) (l : ellipticLattice) :
    heatKernelLift t (z + (l : ℂ)) = heatKernelLift t z := by
  simp only [heatKernelLift_def]
  congr 1
  rw [← (Equiv.addRight l).tsum_eq]
  congr 1 with l'
  have hsub : z + (l : ℂ) - ((Equiv.addRight l l' : ellipticLattice) : ℂ) = z - (l' : ℂ) := by
    change z + (l : ℂ) - ((l' : ℂ) + (l : ℂ)) = z - (l' : ℂ)
    ring
  rw [hsub]

/-- The heat kernel `k_t` on `EllipticFiber = ℂ / Λ` (`\eqref{eq:heat-kernel}`). -/
def heatKernel (t : ℝ) : EllipticFiber → ℝ :=
  Quotient.lift (heatKernelLift t) fun z₁ z₂ ⟨l, hl⟩ ↦ by
    have hl' : (l : ℂ) + z₂ = z₁ := hl
    rw [← hl', add_comm (l : ℂ) z₂, heatKernelLift_add_lattice]

/-- Evaluating `heatKernel t` at `ellipticProj z`. -/
@[simp, grind =]
theorem heatKernel_ellipticProj (t : ℝ) (z : ℂ) :
    heatKernel t (ellipticProj z) = heatKernelLift t z := by
  rw [heatKernel]
  rfl

/-- Strict positivity of `heatKernel t` for `0 < t`. -/
theorem heatKernel_pos {t : ℝ} (ht : 0 < t) (w : EllipticFiber) :
    0 < heatKernel t w := by
  induction w using Quotient.inductionOn with | h z =>
  rw [heatKernel_ellipticProj, heatKernelLift_def]
  refine mul_pos (div_pos zero_lt_two ht) ?_
  exact (summable_heatKernelLift ht z).tsum_pos (fun _ ↦ (Real.exp_pos _).le) 0
    (Real.exp_pos _)

/-- Continuity of `heatKernelLift t` for `0 < t`. -/
theorem continuous_heatKernelLift {t : ℝ} (ht : 0 < t) :
    Continuous (heatKernelLift t) := by
  rw [continuous_iff_continuousAt]
  intro z₀
  let R : ℝ := ‖z₀‖ + 1
  have hR : 0 < R := by positivity
  let bound : ellipticLattice → ℝ := fun l ↦
    Real.exp (R ^ 2 / t) * Real.exp (- ‖(l : ℂ)‖ ^ 2 / (2 * t))
  have hbound_sum : Summable bound := by
    rw [← ellipticLatticeEquiv.summable_iff]
    refine Summable.mul_left _ ?_
    have h1 := summable_int_abs_pow_mul_exp_neg_mul_sq (c := (2 * t)⁻¹) (by positivity) 0
    have h2 := summable_int_abs_pow_mul_exp_neg_mul_sq (c := 4 * Real.pi ^ 2 / (2 * t))
      (by positivity) 0
    simp only [pow_zero, one_mul] at h1 h2
    refine (h1.mul_of_nonneg h2 (fun _ ↦ (Real.exp_pos _).le)
      (fun _ ↦ (Real.exp_pos _).le)).congr fun ⟨m, n⟩ ↦ ?_
    have hnorm : ‖(ellipticLatticeEquiv (m, n) : ℂ)‖ ^ 2 = (m : ℝ) ^ 2 + (2 * Real.pi * n) ^ 2 := by
      simpa using norm_sub_ellipticLattice_sq 0 m n
    change Real.exp (-(2 * t)⁻¹ * (m : ℝ) ^ 2) *
        Real.exp (-(4 * Real.pi ^ 2 / (2 * t)) * (n : ℝ) ^ 2) =
      Real.exp (-‖(ellipticLatticeEquiv (m, n) : ℂ)‖ ^ 2 / (2 * t))
    rw [hnorm, ← Real.exp_add]
    congr 1; ring
  have hterm_cont : ∀ l : ellipticLattice,
      Continuous fun z : ℂ ↦ Real.exp (- ‖z - (l : ℂ)‖ ^ 2 / t) := fun l ↦ by
    have hnsq : Continuous fun z : ℂ ↦ ‖z - (l : ℂ)‖ ^ 2 :=
      (continuous_id.sub continuous_const).norm.pow 2
    exact (hnsq.neg.div_const t).rexp
  have hle : ∀ l : ellipticLattice, ∀ z ∈ Metric.ball (0 : ℂ) R,
      ‖Real.exp (- ‖z - (l : ℂ)‖ ^ 2 / t)‖ ≤ bound l := by
    intro l z hz
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    dsimp only [bound]
    rw [← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have hzR : ‖z‖ ≤ R := (mem_ball_zero_iff.mp hz).le
    have htri : ‖(l : ℂ)‖ ^ 2 ≤ 2 * ‖z - (l : ℂ)‖ ^ 2 + 2 * ‖z‖ ^ 2 := by
      have h1 : ‖(l : ℂ)‖ ≤ ‖z - (l : ℂ)‖ + ‖z‖ := by
        simpa [norm_sub_rev] using norm_add_le ((l : ℂ) - z) z
      nlinarith [sq_nonneg (‖z - (l : ℂ)‖ - ‖z‖), norm_nonneg (l : ℂ)]
    have hsq : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z) hzR 2
    have hsub : -‖z - (l : ℂ)‖ ^ 2 / t ≤ R ^ 2 / t + -‖(l : ℂ)‖ ^ 2 / (2 * t) := by
      have ht2 : 0 < 2 * t := by positivity
      calc -‖z - (l : ℂ)‖ ^ 2 / t = (-‖z - (l : ℂ)‖ ^ 2 * 2) / (2 * t) := by ring
        _ ≤ (R ^ 2 * 2 + -‖(l : ℂ)‖ ^ 2) / (2 * t) := by
          gcongr; linarith
        _ = R ^ 2 / t + -‖(l : ℂ)‖ ^ 2 / (2 * t) := by ring
    exact hsub
  have hcont_on :
      ContinuousOn (fun z : ℂ ↦ ∑' l : ellipticLattice, Real.exp (- ‖z - (l : ℂ)‖ ^ 2 / t))
        (Metric.ball (0 : ℂ) R) :=
    (tendstoUniformlyOn_tsum hbound_sum hle).continuousOn
      (Eventually.of_forall fun s ↦ by
        have hc : Continuous fun z : ℂ ↦ ∑ l ∈ s, Real.exp (- ‖z - (l : ℂ)‖ ^ 2 / t) := by
          fun_prop
        exact hc.continuousOn).frequently
  have hmem : z₀ ∈ Metric.ball (0 : ℂ) R := by simp [R]
  have hcat := hcont_on.continuousAt (Metric.isOpen_ball.mem_nhds hmem)
  exact continuousAt_const.mul hcat

/-- Continuity of `heatKernel t : EllipticFiber → ℝ` for `0 < t`. -/
theorem continuous_heatKernel {t : ℝ} (ht : 0 < t) :
    Continuous (heatKernel t) := by
  rw [heatKernel]
  exact Continuous.quotient_lift (continuous_heatKernelLift ht) _

/-! ### 2. Normalized Area Integral `∫_E · dA_E` and `dAE` Bridge -/

/-- Normalized Haar area integral `∫_E f dA_E` on `EllipticFiber = ℂ / (ℤ + 2π i ℤ)`,
computed over the fundamental domain `[0, 1) × [0, 1)` in coordinates `(a, s) ↦ a + 2π i s`. -/
def fiberIntegral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EllipticFiber → F) : F :=
  ∫ x in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
    f (ellipticProj ((x.1 : ℂ) + ((2 * Real.pi * x.2 : ℝ) : ℂ) * Complex.I))

/-- Definitional formula for `fiberIntegral`. -/
theorem fiberIntegral_def {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EllipticFiber → F) :
    fiberIntegral f = ∫ x in Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1,
      f (ellipticProj ((x.1 : ℂ) + ((2 * Real.pi * x.2 : ℝ) : ℂ) * Complex.I)) := by
  rw [fiberIntegral]

private lemma volume_unitAddCircle_eq_haarAddCircle :
    (volume : Measure UnitAddCircle) = AddCircle.haarAddCircle := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

private lemma ellipticFiberDiffeomorphUnitTorus_symm_coe (x y : ℝ) :
    ellipticFiberDiffeomorphUnitTorus.symm ((x : UnitAddCircle), (y : UnitAddCircle)) =
      ellipticProj ((x : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I) := by
  apply ellipticFiberDiffeomorphUnitTorus.injective
  change ellipticFiberDiffeomorphUnitTorus
      (ellipticFiberDiffeomorphUnitTorus.symm ((x : UnitAddCircle), (y : UnitAddCircle))) =
    ellipticFiberDiffeomorphUnitTorus
      (ellipticProj ((x : ℂ) + ((2 * Real.pi * y : ℝ) : ℂ) * Complex.I))
  rw [ellipticFiberDiffeomorphUnitTorus.apply_symm_apply,
    ellipticFiberDiffeomorphUnitTorus_ellipticProj]
  simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

/-- Identifying `fiberIntegral f` with the Haar integral on `UnitAddCircle × UnitAddCircle`
via `ellipticFiberDiffeomorphUnitTorus`. -/
theorem fiberIntegral_eq_integral_unitTorus {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : EllipticFiber → F) :
    fiberIntegral f =
      ∫ p : UnitAddCircle × UnitAddCircle, f (ellipticFiberDiffeomorphUnitTorus.symm p)
        ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
  have hvol : (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
      Measure (UnitAddCircle × UnitAddCircle)) = volume := by
    rw [← volume_unitAddCircle_eq_haarAddCircle, Measure.volume_eq_prod]
  rw [hvol]
  let e₁ : UnitAddCircle ≃ᵐ Set.Ioc (0 : ℝ) (0 + 1) := AddCircle.measurableEquivIoc (1 : ℝ) 0
  let e₂ : UnitAddCircle × UnitAddCircle ≃ᵐ
      (Set.Ioc (0 : ℝ) (0 + 1) ×ˢ Set.Ioc (0 : ℝ) (0 + 1) : Set (ℝ × ℝ)) :=
    (e₁.prodCongr e₁).trans
      (MeasurableEquiv.Set.prod (Set.Ioc (0 : ℝ) (0 + 1)) (Set.Ioc (0 : ℝ) (0 + 1))).symm
  have hm_prod : MeasurableSet (Set.Ioc (0 : ℝ) (0 + 1) ×ˢ Set.Ioc (0 : ℝ) (0 + 1) : Set (ℝ × ℝ)) :=
    measurableSet_Ioc.prod measurableSet_Ioc
  have hmp_mk : MeasurePreserving
      (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle))
      (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1) ×ˢ Set.Ioc (0 : ℝ) (0 + 1)))
      (volume : Measure (UnitAddCircle × UnitAddCircle)) := by
    have hmp1 := UnitAddCircle.measurePreserving_mk 0
    simpa only [Measure.prod_restrict, ← Measure.volume_eq_prod] using hmp1.prod hmp1
  have hmp_sub : MeasurePreserving
      (Subtype.val : (Set.Ioc (0 : ℝ) (0 + 1) ×ˢ Set.Ioc (0 : ℝ) (0 + 1) : Set (ℝ × ℝ)) → ℝ × ℝ)
      (Measure.comap Subtype.val volume)
      (volume.restrict (Set.Ioc (0 : ℝ) (0 + 1) ×ˢ Set.Ioc (0 : ℝ) (0 + 1))) :=
    measurePreserving_subtype_coe hm_prod
  have hmp_e₂ : MeasurePreserving e₂.symm (Measure.comap Subtype.val volume)
      (volume : Measure (UnitAddCircle × UnitAddCircle)) := by
    have hcomp : ⇑e₂.symm =
        Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) ∘ Subtype.val := by
      ext z
      · rfl
      · rfl
    rw [hcomp]
    exact hmp_mk.comp hmp_sub
  have hint_eq := hmp_e₂.integral_comp'
    (fun p : UnitAddCircle × UnitAddCircle ↦ f (ellipticFiberDiffeomorphUnitTorus.symm p))
  have hfn :
      (fun x : ↑(Set.Ioc (0 : ℝ) (0 + 1) ×ˢ Set.Ioc (0 : ℝ) (0 + 1)) ↦
          f (ellipticFiberDiffeomorphUnitTorus.symm (e₂.symm x))) =
        fun x ↦ f (ellipticProj ((x.1.1 : ℂ) + ((2 * Real.pi * x.1.2 : ℝ) : ℂ) * Complex.I)) := by
    ext x
    have hval : e₂.symm x = ((x.1.1 : UnitAddCircle), (x.1.2 : UnitAddCircle)) := by
      ext <;> rfl
    rw [hval, ellipticFiberDiffeomorphUnitTorus_symm_coe]
  have hsub := hmp_sub.integral_comp (MeasurableEmbedding.subtype_coe hm_prod)
    (fun x : ℝ × ℝ ↦ f (ellipticProj ((x.1 : ℂ) + ((2 * Real.pi * x.2 : ℝ) : ℂ) * Complex.I)))
  rw [← hint_eq, hfn, hsub]
  have hvol_ico : (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) : Measure (ℝ × ℝ)) =
      volume.restrict (Set.Ioc (0 : ℝ) (0 + 1) ×ˢ Set.Ioc (0 : ℝ) (0 + 1)) := by
    have h1 : (Set.Ico (0 : ℝ) 1 : Set ℝ) =ᵐ[volume] Set.Ioc (0 : ℝ) (0 + 1) := by
      rw [zero_add]; exact Ico_ae_eq_Ioc
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
      Measure.restrict_congr_set h1]
  rw [fiberIntegral_def, hvol_ico]

/-- Linearity: `fiberIntegral` of a sum. -/
theorem fiberIntegral_add {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : EllipticFiber → F}
    (hf : Integrable (fun p ↦ f (ellipticFiberDiffeomorphUnitTorus.symm p))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle))
    (hg : Integrable (fun p ↦ g (ellipticFiberDiffeomorphUnitTorus.symm p))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)) :
    fiberIntegral (fun w ↦ f w + g w) = fiberIntegral f + fiberIntegral g := by
  simp only [fiberIntegral_eq_integral_unitTorus]
  exact integral_add hf hg

/-- Linearity: `fiberIntegral` of a scalar multiple. -/
theorem fiberIntegral_smul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 F] [SMulCommClass ℝ 𝕜 F]
    (c : 𝕜) (f : EllipticFiber → F) :
    fiberIntegral (fun w ↦ c • f w) = c • fiberIntegral f := by
  simp only [fiberIntegral_def, integral_smul]

/-- `fiberIntegral` of a constant function on `EllipticFiber` equals the constant. -/
theorem fiberIntegral_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (c : F) :
    fiberIntegral (fun _ ↦ c) = c := by
  rw [fiberIntegral_eq_integral_unitTorus]
  have : IsProbabilityMeasure (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle :
      Measure (UnitAddCircle × UnitAddCircle)) := inferInstance
  rw [integral_const, probReal_univ, one_smul]

private def latticeScaleCLE : (ℝ × ℝ) ≃L[ℝ] ℂ where
  toFun p := (p.1 : ℂ) + ((2 * Real.pi * p.2 : ℝ) : ℂ) * Complex.I
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add]; push_cast; ring
  map_smul' r p := by simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul,
    Complex.real_smul]; push_cast; ring
  invFun z := (z.re, z.im / (2 * Real.pi))
  left_inv p := by ext <;> simp [mul_div_cancel_left₀ _ Real.two_pi_pos.ne']
  right_inv z := by
    dsimp only
    rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']
    apply Complex.ext <;> simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private lemma mfderiv_ellipticTorusSymm_apply (x y : ℝ) (v : ℝ × ℝ) :
    mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ellipticFiberDiffeomorphUnitTorus.symm
        ((x : UnitAddCircle), (y : UnitAddCircle)) v =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ellipticProj (latticeScaleCLE (x, y)) (latticeScaleCLE v) := by
  have hcomp :
      (ellipticFiberDiffeomorphUnitTorus.symm : UnitAddCircle × UnitAddCircle → EllipticFiber) ∘
        Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle) =
      ellipticProj ∘ latticeScaleCLE := by
    funext ⟨u, w⟩
    exact ellipticFiberDiffeomorphUnitTorus_symm_coe u w
  have hd_coe : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ).prod 𝓘(ℝ))
      (Prod.map ((↑) : ℝ → UnitAddCircle) ((↑) : ℝ → UnitAddCircle)) (x, y)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) :=
    AddCircle.hasMFDerivAt_prodMap_coe 1 1 (x, y)
  have hd_e : HasMFDerivAt (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ellipticFiberDiffeomorphUnitTorus.symm
      ((x : UnitAddCircle), (y : UnitAddCircle))
      (mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ellipticFiberDiffeomorphUnitTorus.symm
        ((x : UnitAddCircle), (y : UnitAddCircle))) :=
    (ellipticFiberDiffeomorphUnitTorus.symm.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hd_lhs := hd_e.comp (x, y) hd_coe
  have hd_proj : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ellipticProj (latticeScaleCLE (x, y))
      (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ellipticProj (latticeScaleCLE (x, y))) :=
    ((isLocalDiffeomorph_ellipticProj.restrictScalars ℝ).contMDiff.mdifferentiableAt
      (by simp)).hasMFDerivAt
  have hd_lin : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) latticeScaleCLE (x, y)
      (latticeScaleCLE.toContinuousLinearMap) :=
    latticeScaleCLE.hasFDerivAt.hasMFDerivAt
  have hd_rhs := hd_proj.comp (x, y) hd_lin
  rw [hcomp] at hd_lhs
  have heq := hd_lhs.mfderiv.symm.trans hd_rhs.mfderiv
  exact DFunLike.congr_fun heq v

private lemma isOrientationPreservingAt_ellipticTorusSymm (p : UnitAddCircle × UnitAddCircle) :
    TauCeti.Manifold.Orientation.IsOrientationPreservingAt
      ((AddCircle.orientation 1).prod (AddCircle.orientation 1))
      ellipticOrientation ellipticFiberDiffeomorphUnitTorus.symm p := by
  obtain ⟨x, hx⟩ := QuotientAddGroup.mk_surjective p.1
  obtain ⟨y, hy⟩ := QuotientAddGroup.mk_surjective p.2
  have hp : p = ((x : UnitAddCircle), (y : UnitAddCircle)) := Prod.ext hx.symm hy.symm
  subst hp
  set z₀ : ℂ := latticeScaleCLE (x, y)
  have hloc := isLocalDiffeomorph_ellipticProj.restrictScalars ℝ z₀
  let E_proj : ℂ ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (ellipticProj z₀) :=
    hloc.mfderivToContinuousLinearEquiv (by simp)
  have hE_proj : (E_proj : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (ellipticProj z₀)) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ellipticProj z₀ :=
    hloc.mfderivToContinuousLinearEquiv_coe (by simp)
  let b : Module.Basis (Fin 2) ℝ (TangentSpace (𝓘(ℝ).prod 𝓘(ℝ))
      ((x : UnitAddCircle), (y : UnitAddCircle))) := Module.Basis.finTwoProd ℝ
  let b_C : Module.Basis (Fin 2) ℝ ℂ :=
    (Module.Basis.finTwoProd ℝ).map latticeScaleCLE.toLinearEquiv
  let b' : Module.Basis (Fin 2) ℝ (TangentSpace 𝓘(ℝ, ℂ) (ellipticProj z₀)) :=
    b_C.map E_proj.toLinearEquiv
  have hbb' (i : Fin 2) :
      mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ellipticFiberDiffeomorphUnitTorus.symm
        ((x : UnitAddCircle), (y : UnitAddCircle)) (b i) = b' i := by
    have hmf := mfderiv_ellipticTorusSymm_apply x y (b i)
    rw [hmf, ← hE_proj]
    rfl
  have hsym : ellipticFiberDiffeomorphUnitTorus.symm ((x : UnitAddCircle), (y : UnitAddCircle)) =
      ellipticProj z₀ := ellipticFiberDiffeomorphUnitTorus_symm_coe x y
  have hor := TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff_of_basis
    (o := (AddCircle.orientation 1).prod (AddCircle.orientation 1)) (o' := ellipticOrientation)
    b b' (fun i ↦ hsym ▸ hbb' i)
  have hb_eq : b.orientation =
      ((AddCircle.orientation 1).prod (AddCircle.orientation 1)).orientationAt
        ((x : UnitAddCircle), (y : UnitAddCircle)) := by
    rw [AddCircle.orientationAt_orientation_prod_orientation]
    rfl
  rw [hor, iff_true_left hb_eq]
  have hbC_det : 0 < Complex.basisOneI.det b_C := by
    rw [Module.Basis.det_apply]
    have h0 : b_C 0 = 1 := by simp [b_C, latticeScaleCLE]
    have h1 : b_C 1 = (2 * Real.pi : ℝ) • Complex.I := by
      simp [b_C, latticeScaleCLE, Complex.real_smul]
    have hM : Complex.basisOneI.toMatrix b_C = !![(1 : ℝ), 0; 0, 2 * Real.pi] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Module.Basis.toMatrix_apply, h0, h1]
    rw [hM, Matrix.det_fin_two]
    norm_num
    exact Real.pi_pos
  have hbC_or : b_C.orientation = Complex.orientation :=
    ((Complex.basisOneI.orientation_eq_iff_det_pos b_C).mpr hbC_det).symm
  have hcx : b_C.orientation =
      _root_.Orientation.reindex ℝ ℂ (finCongr (by simp)) (TauCeti.complexOrientation ℂ) := by
    rw [hbC_or, ← TauCeti.reindex_complexOrientation_complex]
  have hpres :=
    (isLocalDiffeomorph_ellipticProj z₀).isOrientationPreservingAt_complexManifoldOrientation ∞
  rw [TauCeti.Manifold.Orientation.isOrientationPreservingAt_iff] at hpres
  obtain ⟨E_c, hE_c, hE_or⟩ := hpres
  have hEeq : (E_c : TangentSpace 𝓘(ℝ, ℂ) z₀ ≃L[ℝ] TangentSpace 𝓘(ℝ, ℂ) (ellipticProj z₀)) =
      E_proj :=
    ContinuousLinearEquiv.coe_injective (hE_c.trans hE_proj.symm)
  rw [hEeq] at hE_or
  rw [TauCeti.orientationAt_complexManifoldOrientation_eq_complexOrientation] at hE_or
  have hb'_eq : b'.orientation =
      _root_.Orientation.reindex ℝ _ (finCongr (by simp))
        ((TauCeti.complexManifoldOrientation ℂ EllipticFiber).orientationAt (ellipticProj z₀)) := by
    rw [show b' = b_C.map E_proj.toLinearEquiv from rfl, Module.Basis.orientation_map, hcx,
      _root_.Orientation.map_reindex]
    exact congrArg (_root_.Orientation.reindex ℝ _ (finCongr (by simp))) hE_or
  simp only [ellipticOrientation_def, TauCeti.Manifold.Orientation.orientationAt_reindex]
  rw [← hsym] at hb'_eq
  exact hb'_eq

/-- For every smooth function `f : EllipticFiber → ℝ`, the top-form integral `∫_E f dA_E`
equals `fiberIntegral f`. -/
theorem integralTopForm_funSMul_dAE_eq (f : C^∞⟮𝓘(ℝ, ℂ), EllipticFiber; 𝓘(ℝ, ℝ), ℝ⟯) :
    integralTopForm ellipticOrientation (SmoothForm.funSMulₗ f dAE).1 = fiberIntegral f := by
  let e := ellipticFiberDiffeomorphUnitTorus.symm
  let oT := (AddCircle.orientation 1).prod (AddCircle.orientation 1)
  let φ : SmoothForm (𝓘(ℝ).prod 𝓘(ℝ)) (UnitAddCircle × UnitAddCircle) ℝ 2 :=
    SmoothForm.mpullback (e : UnitAddCircle × UnitAddCircle → EllipticFiber) e.contMDiff
      (SmoothForm.funSMulₗ f dAE)
  have hrange : _root_.tsupport (α := ℂ [⋀^Fin 2]→L[ℝ] ℝ) (SmoothForm.funSMulₗ f dAE).1 ⊆
      range (e.toHomeomorph : UnitAddCircle × UnitAddCircle → EllipticFiber) := by
    have hr : range (e.toHomeomorph : UnitAddCircle × UnitAddCircle → EllipticFiber) = univ :=
      e.surjective.range_eq
    rw [hr]
    exact subset_univ _
  have hmp := e.toHomeomorph.isOpenEmbedding.integralTopForm_mpullback_of_isOrientationPreservingAt
    (o := oT) (o' := ellipticOrientation) isOrientationPreservingAt_ellipticTorusSymm
    (φ := (SmoothForm.funSMulₗ f dAE).1) hrange
  rw [Diffeomorph.coe_toHomeomorph] at hmp
  rw [← hmp, ← SmoothForm.coe_mpullback (e : UnitAddCircle × UnitAddCircle → EllipticFiber)
    e.contMDiff (SmoothForm.funSMulₗ f dAE)]
  have hint : IntegrableTopForm φ.1 :=
    φ.isSmoothForm.integrableTopForm
      (isCompact_univ.of_isClosed_subset (isClosed_tsupport _) (subset_univ _))
      (Module.Basis.finTwoProd ℝ)
  rw [AddCircle.integralTopForm_prod_eq_setIntegral 1 1 hint 0 0, zero_add]
  refine setIntegral_congr_fun (measurableSet_Ico.prod measurableSet_Ico) fun x _ ↦ ?_
  dsimp only [φ]
  rw [SmoothForm.coe_mpullback]
  let v1 : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle)) :=
    ((1 : ℝ), (0 : ℝ))
  let v2 : TangentSpace (𝓘(ℝ).prod 𝓘(ℝ)) ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle)) :=
    ((0 : ℝ), (1 : ℝ))
  change (TauCeti.mpullback (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ)
      (e : UnitAddCircle × UnitAddCircle → EllipticFiber)
      (SmoothForm.funSMulₗ f dAE).1 ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle)))
      ![v1, v2] = _
  rw [TauCeti.mpullback_apply_pair, SmoothForm.coe_funSMulₗ]
  dsimp only
  rw [ContinuousAlternatingMap.smul_apply, smul_eq_mul, ← SmoothBundleForm.eval₂_apply dAE]
  have he_eq : e ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle)) =
      ellipticProj (latticeScaleCLE (x.1, x.2)) :=
    ellipticFiberDiffeomorphUnitTorus_symm_coe x.1 x.2
  have h1 := mfderiv_ellipticTorusSymm_apply x.1 x.2 (1, 0)
  have h2 := mfderiv_ellipticTorusSymm_apply x.1 x.2 (0, 1)
  have hL1 : latticeScaleCLE (1, 0) = (1 : ℂ) := by simp [latticeScaleCLE]
  have hL2 : latticeScaleCLE (0, 1) = ((2 * Real.pi : ℝ) : ℂ) * Complex.I := by
    simp [latticeScaleCLE]
  let u1 : ℂ := mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) e ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle))
    v1
  let u2 : ℂ := mfderiv (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) e ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle))
    v2
  let w1 : TangentSpace 𝓘(ℝ, ℂ) (latticeScaleCLE (x.1, x.2)) := (1 : ℂ)
  let w2 : TangentSpace 𝓘(ℝ, ℂ) (latticeScaleCLE (x.1, x.2)) :=
    ((2 * Real.pi : ℝ) : ℂ) * Complex.I
  have hu1 : u1 =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ellipticProj (latticeScaleCLE (x.1, x.2)) w1 := by
    dsimp only [u1, v1, w1]; rw [h1, hL1]
  have hu2 : u2 =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ellipticProj (latticeScaleCLE (x.1, x.2)) w2 := by
    dsimp only [u2, v2, w2]; rw [h2, hL2]
  have heval : dAE.eval₂ (e ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle))) u1 u2 = 1 := by
    rw [he_eq]
    rw [hu1, hu2, dAE_eval₂ _ w1 w2]
    change (2 * Real.pi)⁻¹ * ((1 : ℂ).re * (((2 * Real.pi : ℝ) : ℂ) * Complex.I).im -
      (1 : ℂ).im * (((2 * Real.pi : ℝ) : ℂ) * Complex.I).re) = 1
    simp
    field_simp
  change f (e ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle))) *
      dAE.eval₂ (e ((x.1 : UnitAddCircle), (x.2 : UnitAddCircle))) u1 u2 = _
  rw [heval, he_eq, mul_one]
  rfl

/-! ### 3. Fourier Characters `χ_{p,q}`, Derivatives, Orthonormality, and Parseval -/

/-- Complex frequency `ν_{p,q} = p + i q / (2π)` on `EllipticFiber`. -/
def nuCoeff (p q : ℤ) : ℂ :=
  (p : ℂ) + Complex.I * (q : ℂ) / (2 * Real.pi)

/-- Definitional formula for `nuCoeff`. -/
theorem nuCoeff_def (p q : ℤ) :
    nuCoeff p q = (p : ℂ) + Complex.I * (q : ℂ) / (2 * Real.pi) := by
  rw [nuCoeff]

/-- Squared modulus `|ν_{p,q}|² = p² + q² / (4π²)`. -/
@[simp, grind =]
theorem norm_nuCoeff_sq (p q : ℤ) :
    ‖nuCoeff p q‖ ^ 2 = (p : ℝ) ^ 2 + (q : ℝ) ^ 2 / (4 * Real.pi ^ 2) := by
  have hnu : nuCoeff p q = ((p : ℝ) : ℂ) + ((q / (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
    rw [nuCoeff_def]
    push_cast
    ring
  rw [hnu, ← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
  ring

/-- Spectral gap on `E`: `π² |ν_{p,q}|² ≥ 1/4` for `(p, q) ≠ (0, 0)`. -/
theorem quarter_le_pi_sq_mul_norm_nuCoeff_sq {p q : ℤ} (hpq : (p, q) ≠ (0, 0)) :
    (1 / 4 : ℝ) ≤ Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 := by
  rw [norm_nuCoeff_sq]
  have hpi0 : Real.pi ≠ 0 := Real.pi_ne_zero
  have hpi2 : (1 : ℝ) ≤ Real.pi ^ 2 := by
    nlinarith [Real.two_le_pi]
  have hid : Real.pi ^ 2 * ((p : ℝ) ^ 2 + (q : ℝ) ^ 2 / (4 * Real.pi ^ 2)) =
      Real.pi ^ 2 * (p : ℝ) ^ 2 + (q : ℝ) ^ 2 / 4 := by
    field_simp
  rw [hid]
  by_cases hp : p = 0
  · have hq : q ≠ 0 := fun h ↦ hpq (Prod.ext hp h)
    have hq1 : (1 : ℝ) ≤ (q : ℝ) ^ 2 := by
      have hq' : (1 : ℤ) ≤ q ^ 2 := by rcases lt_or_gt_of_ne hq with h | h <;> nlinarith
      exact_mod_cast hq'
    nlinarith [sq_nonneg (p : ℝ)]
  · have hp1 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by
      have hp' : (1 : ℤ) ≤ p ^ 2 := by rcases lt_or_gt_of_ne hp with h | h <;> nlinarith
      exact_mod_cast hp'
    nlinarith [sq_nonneg (q : ℝ)]

/-- Lift to `ℂ` of the Fourier character `χ_{p,q}(w) = exp(2π i p Re w + i q Im w)`. -/
def ellipticCharLift (p q : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * p * z.re + Complex.I * q * z.im)

/-- Definitional formula for `ellipticCharLift`. -/
theorem ellipticCharLift_def (p q : ℤ) (z : ℂ) :
    ellipticCharLift p q z =
      Complex.exp (2 * Real.pi * Complex.I * p * z.re + Complex.I * q * z.im) := by
  rw [ellipticCharLift]

/-- `ellipticCharLift p q` is invariant under shifts by `ellipticLattice`. -/
theorem ellipticCharLift_add_lattice (p q : ℤ) (z : ℂ) (l : ellipticLattice) :
    ellipticCharLift p q (z + (l : ℂ)) = ellipticCharLift p q z := by
  obtain ⟨⟨m, n⟩, rfl⟩ := ellipticLatticeEquiv.surjective l
  rw [ellipticCharLift_def, ellipticCharLift_def, ellipticLatticeEquiv_apply]
  have hre : (z + ((m : ℂ) + (n : ℂ) * ((2 * Real.pi : ℝ) * Complex.I))).re = z.re + m := by
    simp
  have him : (z + ((m : ℂ) + (n : ℂ) * ((2 * Real.pi : ℝ) * Complex.I))).im =
      z.im + 2 * Real.pi * n := by
    simp; ring
  rw [hre, him]
  have hexp :
      2 * Real.pi * Complex.I * p * (z.re + m : ℝ) + Complex.I * q * (z.im + 2 * Real.pi * n : ℝ) =
        (2 * Real.pi * Complex.I * p * z.re + Complex.I * q * z.im) +
          ((p * m + q * n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Fourier character `χ_{p,q} : EllipticFiber → ℂ`. -/
def ellipticChar (p q : ℤ) : EllipticFiber → ℂ :=
  Quotient.lift (ellipticCharLift p q) fun z₁ z₂ ⟨l, hl⟩ ↦ by
    have hl' : (l : ℂ) + z₂ = z₁ := hl
    rw [← hl', add_comm (l : ℂ) z₂, ellipticCharLift_add_lattice]

/-- Evaluating `ellipticChar p q` at `ellipticProj z`. -/
@[simp, grind =]
theorem ellipticChar_ellipticProj (p q : ℤ) (z : ℂ) :
    ellipticChar p q (ellipticProj z) = ellipticCharLift p q z := by
  rw [ellipticChar]; rfl

/-- `χ_{0,0} = 1`. -/
@[simp]
theorem ellipticChar_zero (w : EllipticFiber) :
    ellipticChar 0 0 w = 1 := by
  induction w using Quotient.inductionOn with | h z =>
  simp [ellipticCharLift_def]

/-- `χ_{-p,-q} = star (χ_{p,q})`. -/
@[simp]
theorem ellipticChar_neg (p q : ℤ) (w : EllipticFiber) :
    ellipticChar (-p) (-q) w = star (ellipticChar p q w) := by
  induction w using Quotient.inductionOn with | h z =>
  rw [ellipticChar_ellipticProj, ellipticChar_ellipticProj, ellipticCharLift_def,
    ellipticCharLift_def, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_add, map_mul, map_ofNat, map_intCast, Complex.conj_ofReal, Complex.conj_I]
  push_cast; ring

/-- Multiplicativity: `χ_{p₁+p₂, q₁+q₂} = χ_{p₁,q₁} * χ_{p₂,q₂}`. -/
theorem ellipticChar_add (p₁ q₁ p₂ q₂ : ℤ) (w : EllipticFiber) :
    ellipticChar (p₁ + p₂) (q₁ + q₂) w = ellipticChar p₁ q₁ w * ellipticChar p₂ q₂ w := by
  induction w using Quotient.inductionOn with | h z =>
  simp only [ellipticChar_ellipticProj, ellipticCharLift_def, ← Complex.exp_add]
  congr 1
  push_cast; ring

/-- Unit modulus `‖χ_{p,q}(w)‖ = 1`. -/
@[simp]
theorem norm_ellipticChar (p q : ℤ) (w : EllipticFiber) :
    ‖ellipticChar p q w‖ = 1 := by
  induction w using Quotient.inductionOn with | h z =>
  rw [ellipticChar_ellipticProj, ellipticCharLift_def]
  have hre : (2 * (Real.pi : ℂ) * Complex.I * p * (z.re : ℂ) +
      Complex.I * q * (z.im : ℂ)).re = 0 := by
    simp
  rw [Complex.norm_exp, hre, Real.exp_zero]

/-- Smoothness of `ellipticCharLift p q` on `ℂ`. -/
theorem contDiff_ellipticCharLift (p q : ℤ) :
    ContDiff ℝ ∞ (ellipticCharLift p q) := by
  have hfn : ellipticCharLift p q =
      fun z ↦ Complex.exp (2 * Real.pi * Complex.I * p * z.re + Complex.I * q * z.im) :=
    funext (ellipticCharLift_def p q)
  rw [hfn]
  have hre : ContDiff ℝ ∞ (fun z : ℂ ↦ (z.re : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.reCLM.contDiff
  have him : ContDiff ℝ ∞ (fun z : ℂ ↦ (z.im : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp Complex.imCLM.contDiff
  exact ((contDiff_const.mul hre).add (contDiff_const.mul him)).cexp

/-- Continuity of `ellipticChar p q : EllipticFiber → ℂ`. -/
theorem continuous_ellipticChar (p q : ℤ) :
    Continuous (ellipticChar p q) := by
  rw [ellipticChar]
  exact Continuous.quotient_lift (contDiff_ellipticCharLift p q).continuous _

/-- Identifying `χ_{p,q}` on `UnitAddCircle × UnitAddCircle` with `fourier p a * fourier q s`. -/
@[simp]
theorem ellipticChar_symm_ellipticFiberDiffeomorphUnitTorus (p q : ℤ) (a s : UnitAddCircle) :
    ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm (a, s)) =
      fourier p a * fourier q s := by
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective a
  obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective s
  rw [ellipticFiberDiffeomorphUnitTorus_symm_coe, ellipticChar_ellipticProj, ellipticCharLift_def,
    fourier_coe_apply, fourier_coe_apply, ← Complex.exp_add]
  congr 1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero, sub_zero,
    Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_im, mul_one, zero_add, add_zero]
  push_cast; ring

/-- Complex-valued real coordinate derivative `∂_a f` on `EllipticFiber`. -/
def fiberDerivReC (f : EllipticFiber → ℂ) (w : EllipticFiber) : ℂ :=
  fderiv ℝ (fun z : ℂ ↦ f (ellipticProj z)) (Quotient.out w) 1

/-- Definitional formula for `fiberDerivReC`. -/
theorem fiberDerivReC_def (f : EllipticFiber → ℂ) (w : EllipticFiber) :
    fiberDerivReC f w = fderiv ℝ (fun z : ℂ ↦ f (ellipticProj z)) (Quotient.out w) 1 := by
  rw [fiberDerivReC]

/-- Complex-valued imaginary coordinate derivative `∂_b f` on `EllipticFiber`. -/
def fiberDerivImC (f : EllipticFiber → ℂ) (w : EllipticFiber) : ℂ :=
  fderiv ℝ (fun z : ℂ ↦ f (ellipticProj z)) (Quotient.out w) Complex.I

/-- Definitional formula for `fiberDerivImC`. -/
theorem fiberDerivImC_def (f : EllipticFiber → ℂ) (w : EllipticFiber) :
    fiberDerivImC f w =
      fderiv ℝ (fun z : ℂ ↦ f (ellipticProj z)) (Quotient.out w) Complex.I := by
  rw [fiberDerivImC]

/-- Complex Wirtinger derivative `∂_w f = (1/2)(∂_a f - i ∂_b f)` on `EllipticFiber → ℂ`. -/
def fiberDelC (f : EllipticFiber → ℂ) (w : EllipticFiber) : ℂ :=
  (2⁻¹ : ℂ) * (fiberDerivReC f w - Complex.I * fiberDerivImC f w)

/-- Definitional formula for `fiberDelC`. -/
theorem fiberDelC_def (f : EllipticFiber → ℂ) (w : EllipticFiber) :
    fiberDelC f w = (2⁻¹ : ℂ) * (fiberDerivReC f w - Complex.I * fiberDerivImC f w) := by
  rw [fiberDelC]

/-- Complex Wirtinger derivative `∂_{\bar w} f = (1/2)(∂_a f + i ∂_b f)` on `EllipticFiber → ℂ`. -/
def fiberDelBarC (f : EllipticFiber → ℂ) (w : EllipticFiber) : ℂ :=
  (2⁻¹ : ℂ) * (fiberDerivReC f w + Complex.I * fiberDerivImC f w)

/-- Definitional formula for `fiberDelBarC`. -/
theorem fiberDelBarC_def (f : EllipticFiber → ℂ) (w : EllipticFiber) :
    fiberDelBarC f w = (2⁻¹ : ℂ) * (fiberDerivReC f w + Complex.I * fiberDerivImC f w) := by
  rw [fiberDelBarC]

/-- Complex fiber Laplacian `f_{w\bar w} = (1/4)(∂_{aa} f + ∂_{bb} f)` on `EllipticFiber → ℂ`. -/
def fiberLaplacianC (f : EllipticFiber → ℂ) (w : EllipticFiber) : ℂ :=
  (4⁻¹ : ℂ) *
    (fderiv ℝ (fun z : ℂ ↦ fiberDerivReC f (ellipticProj z)) (Quotient.out w) 1 +
     fderiv ℝ (fun z : ℂ ↦ fiberDerivImC f (ellipticProj z)) (Quotient.out w) Complex.I)

/-- Definitional formula for `fiberLaplacianC`. -/
theorem fiberLaplacianC_def (f : EllipticFiber → ℂ) (w : EllipticFiber) :
    fiberLaplacianC f w = (4⁻¹ : ℂ) *
      (fderiv ℝ (fun z : ℂ ↦ fiberDerivReC f (ellipticProj z)) (Quotient.out w) 1 +
       fderiv ℝ (fun z : ℂ ↦ fiberDerivImC f (ellipticProj z)) (Quotient.out w) Complex.I) := by
  rw [fiberLaplacianC]

private lemma fderiv_comp_ellipticProj_outC {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (g : EllipticFiber → F) (z : ℂ) :
    fderiv ℝ (fun u : ℂ ↦ g (ellipticProj u)) (Quotient.out (ellipticProj z)) =
      fderiv ℝ (fun u : ℂ ↦ g (ellipticProj u)) z := by
  obtain ⟨a, ha⟩ := Quotient.exact (Quotient.out_eq (ellipticProj z))
  have hshift : z + (a : ℂ) = Quotient.out (ellipticProj z) := by
    have : (a : ℂ) +ᵥ z = Quotient.out (ellipticProj z) := ha
    change (a : ℂ) + z = Quotient.out (ellipticProj z) at this
    linear_combination this
  have hcomp : (fun u : ℂ ↦ g (ellipticProj (u + (a : ℂ)))) =
      fun u : ℂ ↦ g (ellipticProj u) := by
    ext u
    congr 1
    exact Quotient.sound ⟨a, add_comm (a : ℂ) u⟩
  have hf :=
    fderiv_comp_add_right (𝕜 := ℝ) (f := fun u : ℂ ↦ g (ellipticProj u)) (a : ℂ) (x := z)
  rw [hshift, hcomp] at hf
  exact hf.symm

/-- `fiberDerivReC f` evaluated at `ellipticProj z` uses `fderiv` at `z`. -/
@[simp, grind =]
theorem fiberDerivReC_ellipticProj (f : EllipticFiber → ℂ) (z : ℂ) :
    fiberDerivReC f (ellipticProj z) = fderiv ℝ (fun u : ℂ ↦ f (ellipticProj u)) z 1 := by
  rw [fiberDerivReC_def, fderiv_comp_ellipticProj_outC]

/-- `fiberDerivImC f` evaluated at `ellipticProj z` uses `fderiv` at `z`. -/
@[simp, grind =]
theorem fiberDerivImC_ellipticProj (f : EllipticFiber → ℂ) (z : ℂ) :
    fiberDerivImC f (ellipticProj z) =
      fderiv ℝ (fun u : ℂ ↦ f (ellipticProj u)) z Complex.I := by
  rw [fiberDerivImC_def, fderiv_comp_ellipticProj_outC]

/-- `fiberLaplacianC f` evaluated at `ellipticProj z` uses `fderiv` directly at `z`. -/
@[simp, grind =]
theorem fiberLaplacianC_ellipticProj (f : EllipticFiber → ℂ) (z : ℂ) :
    fiberLaplacianC f (ellipticProj z) = (4⁻¹ : ℂ) *
      (fderiv ℝ (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ f (ellipticProj v)) u 1) z 1 +
       fderiv ℝ
         (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ f (ellipticProj v)) u Complex.I) z Complex.I) := by
  rw [fiberLaplacianC_def]
  have h1 : (fun u : ℂ ↦ fiberDerivReC f (ellipticProj u)) =
      fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ f (ellipticProj v)) u 1 :=
    funext (fiberDerivReC_ellipticProj f)
  have h2 : (fun u : ℂ ↦ fiberDerivImC f (ellipticProj u)) =
      fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ f (ellipticProj v)) u Complex.I :=
    funext (fiberDerivImC_ellipticProj f)
  rw [fderiv_comp_ellipticProj_outC, fderiv_comp_ellipticProj_outC, h1, h2]

private def charPhaseCLM (p q : ℤ) : ℂ →L[ℝ] ℂ :=
  (2 * Real.pi * Complex.I * p) • (Complex.ofRealCLM.comp Complex.reCLM) +
    (Complex.I * q) • (Complex.ofRealCLM.comp Complex.imCLM)

private lemma charPhaseCLM_apply (p q : ℤ) (z : ℂ) :
    charPhaseCLM p q z = 2 * Real.pi * Complex.I * p * z.re + Complex.I * q * z.im := by
  simp [charPhaseCLM, smul_eq_mul, mul_assoc]

private lemma fderiv_ellipticCharLift (p q : ℤ) (z : ℂ) :
    fderiv ℝ (ellipticCharLift p q) z = ellipticCharLift p q z • charPhaseCLM p q := by
  have hfn : ellipticCharLift p q = fun u ↦ Complex.exp (charPhaseCLM p q u) := by
    ext u; rw [ellipticCharLift_def, charPhaseCLM_apply]
  rw [hfn]
  exact ((charPhaseCLM p q).hasFDerivAt.cexp).fderiv

/-- `∂_a χ_{p,q} = 2π i p χ_{p,q}`. -/
theorem fiberDerivReC_ellipticChar (p q : ℤ) (w : EllipticFiber) :
    fiberDerivReC (ellipticChar p q) w =
      (2 * Real.pi * Complex.I * p) * ellipticChar p q w := by
  induction w using Quotient.inductionOn with | h z =>
  have hfn : (fun u : ℂ ↦ ellipticChar p q (ellipticProj u)) = ellipticCharLift p q :=
    funext (ellipticChar_ellipticProj p q)
  rw [fiberDerivReC_ellipticProj, hfn, fderiv_ellipticCharLift, ellipticChar_ellipticProj]
  simp [charPhaseCLM_apply, smul_eq_mul, mul_comm]

/-- `∂_b χ_{p,q} = i q χ_{p,q}`. -/
theorem fiberDerivImC_ellipticChar (p q : ℤ) (w : EllipticFiber) :
    fiberDerivImC (ellipticChar p q) w = (Complex.I * q) * ellipticChar p q w := by
  induction w using Quotient.inductionOn with | h z =>
  have hfn : (fun u : ℂ ↦ ellipticChar p q (ellipticProj u)) = ellipticCharLift p q :=
    funext (ellipticChar_ellipticProj p q)
  rw [fiberDerivImC_ellipticProj, hfn, fderiv_ellipticCharLift, ellipticChar_ellipticProj]
  simp [charPhaseCLM_apply, smul_eq_mul, mul_comm]

/-- `\eqref{eq:character-derivatives}`: `∂_w χ_{p,q} = (π i p + q / 2) χ_{p,q}`. -/
theorem fiberDelC_ellipticChar (p q : ℤ) (w : EllipticFiber) :
    fiberDelC (ellipticChar p q) w =
      (Real.pi * Complex.I * p + (q : ℂ) / 2) * ellipticChar p q w := by
  rw [fiberDelC_def, fiberDerivReC_ellipticChar, fiberDerivImC_ellipticChar]
  ring_nf; rw [Complex.I_sq]; ring

/-- `\eqref{eq:character-derivatives}`: `∂_{\bar w} χ_{p,q} = (π i p - q / 2) χ_{p,q}`. -/
theorem fiberDelBarC_ellipticChar (p q : ℤ) (w : EllipticFiber) :
    fiberDelBarC (ellipticChar p q) w =
      (Real.pi * Complex.I * p - (q : ℂ) / 2) * ellipticChar p q w := by
  rw [fiberDelBarC_def, fiberDerivReC_ellipticChar, fiberDerivImC_ellipticChar]
  ring_nf; rw [Complex.I_sq]; ring

/-- `\eqref{eq:character-derivatives}`: `(χ_{p,q})_{w\bar w} = -π² |ν_{p,q}|² χ_{p,q}`. -/
theorem fiberLaplacianC_ellipticChar (p q : ℤ) (w : EllipticFiber) :
    fiberLaplacianC (ellipticChar p q) w =
      -((Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 : ℝ) : ℂ) * ellipticChar p q w := by
  induction w using Quotient.inductionOn with | h z =>
  have hfn : (fun u : ℂ ↦ ellipticChar p q (ellipticProj u)) = ellipticCharLift p q :=
    funext (ellipticChar_ellipticProj p q)
  have hre : (fun u : ℂ ↦ fderiv ℝ (ellipticCharLift p q) u 1) =
      fun u ↦ (2 * Real.pi * Complex.I * p) * ellipticCharLift p q u := by
    ext u; rw [fderiv_ellipticCharLift]; simp [charPhaseCLM_apply, smul_eq_mul, mul_comm]
  have him : (fun u : ℂ ↦ fderiv ℝ (ellipticCharLift p q) u Complex.I) =
      fun u ↦ (Complex.I * q) * ellipticCharLift p q u := by
    ext u; rw [fderiv_ellipticCharLift]; simp [charPhaseCLM_apply, smul_eq_mul, mul_comm]
  have hdf1 : fderiv ℝ (fun u ↦ (2 * Real.pi * Complex.I * p) * ellipticCharLift p q u) z 1 =
      (2 * Real.pi * Complex.I * p) * ((2 * Real.pi * Complex.I * p) * ellipticCharLift p q z) := by
    have hd := ((contDiff_ellipticCharLift p q).differentiable (by simp) z).hasFDerivAt
    rw [(hd.const_mul (2 * Real.pi * Complex.I * p)).fderiv]
    simp [fderiv_ellipticCharLift, charPhaseCLM_apply, smul_eq_mul, mul_comm]
  have hdf2 : fderiv ℝ (fun u ↦ (Complex.I * q) * ellipticCharLift p q u) z Complex.I =
      (Complex.I * q) * ((Complex.I * q) * ellipticCharLift p q z) := by
    have hd := ((contDiff_ellipticCharLift p q).differentiable (by simp) z).hasFDerivAt
    rw [(hd.const_mul (Complex.I * q)).fderiv]
    simp [fderiv_ellipticCharLift, charPhaseCLM_apply, smul_eq_mul, mul_comm]
  rw [fiberLaplacianC_ellipticProj, hfn, hre, him, hdf1, hdf2, ellipticChar_ellipticProj,
    norm_nuCoeff_sq]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hid : (4⁻¹ : ℂ) * ((2 * Real.pi * Complex.I * p) * (2 * Real.pi * Complex.I * p) +
        (Complex.I * q) * (Complex.I * q)) =
      -(Real.pi ^ 2 * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2 / (4 * Real.pi ^ 2))) := by
    calc (4⁻¹ : ℂ) * ((2 * Real.pi * Complex.I * p) * (2 * Real.pi * Complex.I * p) +
          (Complex.I * q) * (Complex.I * q))
        = (Real.pi ^ 2 * (p : ℂ) ^ 2 + (q : ℂ) ^ 2 / 4) * Complex.I ^ 2 := by ring
      _ = -(Real.pi ^ 2 * (p : ℂ) ^ 2 + (q : ℂ) ^ 2 / 4) := by rw [Complex.I_sq]; ring
      _ = -(Real.pi ^ 2 * ((p : ℂ) ^ 2 + (q : ℂ) ^ 2 / (4 * Real.pi ^ 2))) := by field_simp
  calc (4⁻¹ : ℂ) * ((2 * Real.pi * Complex.I * p) *
          ((2 * Real.pi * Complex.I * p) * ellipticCharLift p q z) +
          (Complex.I * q) * ((Complex.I * q) * ellipticCharLift p q z))
      = ((4⁻¹ : ℂ) * ((2 * Real.pi * Complex.I * p) * (2 * Real.pi * Complex.I * p) +
          (Complex.I * q) * (Complex.I * q))) * ellipticCharLift p q z := by ring
    _ = _ := by rw [hid]

private lemma apply_fiberLaplacianC_eq (L : ℂ →L[ℝ] ℝ) {g : EllipticFiber → ℂ}
    (hg : ContDiff ℝ 2 (fun u : ℂ ↦ g (ellipticProj u))) (w : EllipticFiber) :
    L (fiberLaplacianC g w) = fiberLaplacian (fun u ↦ L (g u)) w := by
  induction w using Quotient.inductionOn with | h z =>
  have hg1 : ContDiff ℝ 1 (fderiv ℝ (fun v : ℂ ↦ g (ellipticProj v))) :=
    hg.fderiv_right (m := 1) (by norm_num)
  have hd_val : ∀ u, DifferentiableAt ℝ (fun v : ℂ ↦ g (ellipticProj v)) u :=
    fun u ↦ hg.differentiable (by norm_num) u
  have hd_dir (v₀ : ℂ) :
      DifferentiableAt ℝ (fun u : ℂ ↦ fderiv ℝ (fun v : ℂ ↦ g (ellipticProj v)) u v₀) z :=
    (hg1.differentiable one_ne_zero z).clm_apply (differentiableAt_const v₀)
  have hdir (v₀ : ℂ) :
      (fun u ↦ fderiv ℝ (fun v : ℂ ↦ L (g (ellipticProj v))) u v₀) =
        L ∘ (fun u ↦ fderiv ℝ (fun v : ℂ ↦ g (ellipticProj v)) u v₀) := by
    ext u
    exact congrArg (· v₀) (L.hasFDerivAt.comp u (hd_val u).hasFDerivAt).fderiv
  rw [fiberLaplacianC_ellipticProj, fiberLaplacian_ellipticProj, hdir 1, hdir Complex.I,
    (L.hasFDerivAt.comp z (hd_dir 1).hasFDerivAt).fderiv,
    (L.hasFDerivAt.comp z (hd_dir Complex.I).hasFDerivAt).fderiv]
  have hsm (c : ℂ) : (4⁻¹ : ℂ) * c = (4⁻¹ : ℝ) • c := by simp [Complex.real_smul]
  rw [hsm, L.map_smul, map_add, smul_eq_mul]
  rfl

/-- Real part of complex fiber Laplacian equals `fiberLaplacian` of the real part. -/
theorem fiberLaplacian_re_eq {g : EllipticFiber → ℂ}
    (hg : ContDiff ℝ 2 (fun u : ℂ ↦ g (ellipticProj u))) (w : EllipticFiber) :
    fiberLaplacian (fun u ↦ (g u).re) w = (fiberLaplacianC g w).re :=
  (apply_fiberLaplacianC_eq Complex.reCLM hg w).symm

/-- Imaginary part of complex fiber Laplacian equals `fiberLaplacian` of the imaginary part. -/
theorem fiberLaplacian_im_eq {g : EllipticFiber → ℂ}
    (hg : ContDiff ℝ 2 (fun u : ℂ ↦ g (ellipticProj u))) (w : EllipticFiber) :
    fiberLaplacian (fun u ↦ (g u).im) w = (fiberLaplacianC g w).im :=
  (apply_fiberLaplacianC_eq Complex.imCLM hg w).symm

/-- Real part Laplacian of `χ_{p,q}`: `(Re χ_{p,q})_{w\bar w} = -π² |ν_{p,q}|² Re χ_{p,q}`. -/
theorem fiberLaplacian_re_ellipticChar (p q : ℤ) (w : EllipticFiber) :
    fiberLaplacian (fun u ↦ (ellipticChar p q u).re) w =
      -Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * (ellipticChar p q w).re := by
  have hc : ContDiff ℝ 2 (fun u : ℂ ↦ ellipticChar p q (ellipticProj u)) := by
    simpa [funext (ellipticChar_ellipticProj p q)] using
      (contDiff_ellipticCharLift p q).of_le (by simp)
  rw [fiberLaplacian_re_eq hc, fiberLaplacianC_ellipticChar, ← Complex.ofReal_neg,
    Complex.re_ofReal_mul]
  ring

/-- Imaginary part Laplacian of `χ_{p,q}`:
`(Im χ_{p,q})_{w\bar w} = -π² |ν_{p,q}|² Im χ_{p,q}`. -/
theorem fiberLaplacian_im_ellipticChar (p q : ℤ) (w : EllipticFiber) :
    fiberLaplacian (fun u ↦ (ellipticChar p q u).im) w =
      -Real.pi ^ 2 * ‖nuCoeff p q‖ ^ 2 * (ellipticChar p q w).im := by
  have hc : ContDiff ℝ 2 (fun u : ℂ ↦ ellipticChar p q (ellipticProj u)) := by
    simpa [funext (ellipticChar_ellipticProj p q)] using
      (contDiff_ellipticCharLift p q).of_le (by simp)
  rw [fiberLaplacian_im_eq hc, fiberLaplacianC_ellipticChar, ← Complex.ofReal_neg,
    Complex.im_ofReal_mul]
  ring

private lemma integral_fourier_unitAddCircle (m : ℤ) :
    ∫ a : UnitAddCircle, fourier m a ∂AddCircle.haarAddCircle = if m = 0 then 1 else 0 := by
  have h1 : (∫ a : UnitAddCircle, fourier m a ∂AddCircle.haarAddCircle) =
      fourierCoeff (fourier 0 : UnitAddCircle → ℂ) (-m) := by
    simp [fourierCoeff]
  rw [h1, fourierCoeff_fourier, Pi.single_apply]
  by_cases hm : m = 0 <;> simp [hm]

/-- Orthonormality of `{χ_{p,q}}` in `L²(E, dA_E)`. -/
theorem fiberIntegral_ellipticChar_mul_star (p q p' q' : ℤ) :
    fiberIntegral (fun w ↦ ellipticChar p q w * star (ellipticChar p' q' w)) =
      if (p, q) = (p', q') then 1 else 0 := by
  rw [fiberIntegral_eq_integral_unitTorus]
  have hfn :
      (fun u : UnitAddCircle × UnitAddCircle ↦
          ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u) *
            star (ellipticChar p' q' (ellipticFiberDiffeomorphUnitTorus.symm u))) =
        fun u ↦ fourier (p - p') u.1 * fourier (q - q') u.2 := by
    ext ⟨a, s⟩
    rw [← ellipticChar_neg, ellipticChar_symm_ellipticFiberDiffeomorphUnitTorus,
      ellipticChar_symm_ellipticFiberDiffeomorphUnitTorus, sub_eq_add_neg, sub_eq_add_neg,
      fourier_add, fourier_add]
    ring
  rw [hfn, MeasureTheory.integral_prod_mul, integral_fourier_unitAddCircle,
    integral_fourier_unitAddCircle]
  by_cases hp : p = p' <;> by_cases hq : q = q' <;> simp [hp, hq, sub_eq_zero]

/-- Fourier coefficient `∫_E f(w) \overline{χ_{p,q}(w)} dA_E` of `f : EllipticFiber → ℂ`. -/
def fiberFourierCoeff (f : EllipticFiber → ℂ) (p q : ℤ) : ℂ :=
  fiberIntegral (fun w ↦ f w * star (ellipticChar p q w))

/-- Definitional formula for `fiberFourierCoeff`. -/
theorem fiberFourierCoeff_def (f : EllipticFiber → ℂ) (p q : ℤ) :
    fiberFourierCoeff f p q = fiberIntegral (fun w ↦ f w * star (ellipticChar p q w)) := by
  rw [fiberFourierCoeff]

private lemma integrable_torus_of_continuous {f : EllipticFiber → ℂ} (hf : Continuous f) :
    Integrable (fun p ↦ f (ellipticFiberDiffeomorphUnitTorus.symm p))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
  (hf.comp ellipticFiberDiffeomorphUnitTorus.symm.continuous).integrable_of_hasCompactSupport
    (.of_compactSpace _)

private lemma fiberIntegral_sub_of_continuous {f g : EllipticFiber → ℂ}
    (hf : Continuous f) (hg : Continuous g) :
    fiberIntegral (fun w ↦ f w - g w) = fiberIntegral f - fiberIntegral g := by
  simp only [fiberIntegral_eq_integral_unitTorus]
  exact integral_sub (integrable_torus_of_continuous hf) (integrable_torus_of_continuous hg)

private lemma fiberIntegral_finset_sum_of_continuous {ι : Type*} (s : Finset ι)
    (g : ι → EllipticFiber → ℂ) (hg : ∀ i ∈ s, Continuous (g i)) :
    fiberIntegral (fun w ↦ ∑ i ∈ s, g i w) = ∑ i ∈ s, fiberIntegral (g i) := by
  simp only [fiberIntegral_eq_integral_unitTorus]
  exact MeasureTheory.integral_finsetSum s fun i hi ↦ integrable_torus_of_continuous (hg i hi)

private lemma fiberIntegral_ofReal (g : EllipticFiber → ℝ) :
    ((fiberIntegral g : ℝ) : ℂ) = fiberIntegral (fun w ↦ (g w : ℂ)) := by
  rw [fiberIntegral_def, fiberIntegral_def]
  exact (integral_ofReal (𝕜 := ℂ)).symm

/-- Bessel identity for finite Fourier partial sums on `EllipticFiber`. -/
theorem fiberIntegral_fourierPartialSum_sq {f : EllipticFiber → ℂ} (hf : Continuous f)
    (s : Finset (ℤ × ℤ)) :
    fiberIntegral (fun w ↦
        ‖f w - ∑ pq ∈ s, fiberFourierCoeff f pq.1 pq.2 * ellipticChar pq.1 pq.2 w‖ ^ 2) =
      fiberIntegral (fun w ↦ ‖f w‖ ^ 2) - ∑ pq ∈ s, ‖fiberFourierCoeff f pq.1 pq.2‖ ^ 2 := by
  let S : EllipticFiber → ℂ :=
    fun w ↦ ∑ pq ∈ s, fiberFourierCoeff f pq.1 pq.2 * ellipticChar pq.1 pq.2 w
  have hS : Continuous S := continuous_finsetSum s fun pq _ ↦
    continuous_const.mul (continuous_ellipticChar pq.1 pq.2)
  have hnorm_eq : ∀ w, ((‖f w - S w‖ ^ 2 : ℝ) : ℂ) =
      ((‖f w‖ ^ 2 : ℝ) : ℂ) -
        ∑ pq ∈ s, fiberFourierCoeff f pq.1 pq.2 * (ellipticChar pq.1 pq.2 w * star (f w)) -
        ∑ pq ∈ s, star (fiberFourierCoeff f pq.1 pq.2) * (f w * star (ellipticChar pq.1 pq.2 w)) +
        ∑ pq ∈ s, ∑ pq' ∈ s,
          (fiberFourierCoeff f pq.1 pq.2 * star (fiberFourierCoeff f pq'.1 pq'.2)) *
            (ellipticChar pq.1 pq.2 w * star (ellipticChar pq'.1 pq'.2 w)) := fun w ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
    change star (f w - S w) * (f w - S w) = star (f w) * f w - _ - _ + _
    simp only [S, star_sub, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum, sub_mul, mul_sub,
      Finset.sum_sub_distrib]
    have h1 : (∑ i ∈ s, star (ellipticChar i.1 i.2 w) * star (fiberFourierCoeff f i.1 i.2) * f w) =
        ∑ pq ∈ s, star (fiberFourierCoeff f pq.1 pq.2) * (f w * star (ellipticChar pq.1 pq.2 w)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h2 : (∑ x ∈ s, star (f w) * (fiberFourierCoeff f x.1 x.2 * ellipticChar x.1 x.2 w)) =
        ∑ pq ∈ s, fiberFourierCoeff f pq.1 pq.2 * (ellipticChar pq.1 pq.2 w * star (f w)) :=
      Finset.sum_congr rfl fun _ _ ↦ by ring
    have h3 : (∑ x ∈ s, ∑ i ∈ s,
          star (ellipticChar i.1 i.2 w) * star (fiberFourierCoeff f i.1 i.2) *
            (fiberFourierCoeff f x.1 x.2 * ellipticChar x.1 x.2 w)) =
        ∑ pq ∈ s, ∑ pq' ∈ s,
          (fiberFourierCoeff f pq.1 pq.2 * star (fiberFourierCoeff f pq'.1 pq'.2)) *
            (ellipticChar pq.1 pq.2 w * star (ellipticChar pq'.1 pq'.2 w)) :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [h1, h2, h3]
    ring
  have hcross (pq : ℤ × ℤ) :
      fiberIntegral (fun w ↦ ellipticChar pq.1 pq.2 w * star (f w)) =
        star (fiberFourierCoeff f pq.1 pq.2) := by
    rw [fiberFourierCoeff_def, fiberIntegral_def, fiberIntegral_def, Complex.star_def,
      ← integral_conj]
    congr 1 with x; simp [mul_comm]
  let g0 : EllipticFiber → ℂ := fun w ↦ ((‖f w‖ ^ 2 : ℝ) : ℂ)
  let g1 : EllipticFiber → ℂ := fun w ↦ ∑ pq ∈ s,
    fiberFourierCoeff f pq.1 pq.2 * (ellipticChar pq.1 pq.2 w * star (f w))
  let g2 : EllipticFiber → ℂ := fun w ↦ ∑ pq ∈ s,
    star (fiberFourierCoeff f pq.1 pq.2) * (f w * star (ellipticChar pq.1 pq.2 w))
  let g3 : EllipticFiber → ℂ := fun w ↦ ∑ pq ∈ s, ∑ pq' ∈ s,
    (fiberFourierCoeff f pq.1 pq.2 * star (fiberFourierCoeff f pq'.1 pq'.2)) *
      (ellipticChar pq.1 pq.2 w * star (ellipticChar pq'.1 pq'.2 w))
  have h0c : Continuous g0 := Complex.continuous_ofReal.comp (hf.norm.pow 2)
  have h1c : Continuous g1 := continuous_finsetSum s fun pq _ ↦
    continuous_const.mul ((continuous_ellipticChar _ _).mul hf.star)
  have h2c : Continuous g2 := continuous_finsetSum s fun pq _ ↦
    continuous_const.mul (hf.mul (continuous_ellipticChar _ _).star)
  have h3c : Continuous g3 := continuous_finsetSum s fun pq _ ↦ continuous_finsetSum s fun pq' _ ↦
    continuous_const.mul ((continuous_ellipticChar _ _).mul (continuous_ellipticChar _ _).star)
  have hC : ((fiberIntegral (fun w ↦ ‖f w - S w‖ ^ 2) : ℝ) : ℂ) =
      ((fiberIntegral (fun w ↦ ‖f w‖ ^ 2) : ℝ) : ℂ) -
        ∑ pq ∈ s, ((‖fiberFourierCoeff f pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) := by
    rw [fiberIntegral_ofReal]
    have hfun : (fun w ↦ ((‖f w - S w‖ ^ 2 : ℝ) : ℂ)) =
        fun w ↦ ((g0 w - g1 w) - g2 w) + g3 w := funext hnorm_eq
    rw [hfun, fiberIntegral_add (f := fun w ↦ (g0 w - g1 w) - g2 w) (g := g3)
        (integrable_torus_of_continuous ((h0c.sub h1c).sub h2c))
        (integrable_torus_of_continuous h3c),
      fiberIntegral_sub_of_continuous (f := fun w ↦ g0 w - g1 w) (g := g2) (h0c.sub h1c) h2c,
      fiberIntegral_sub_of_continuous (f := g0) (g := g1) h0c h1c]
    dsimp only [g0, g1, g2, g3]
    rw [fiberIntegral_finset_sum_of_continuous s (g := fun pq w ↦
          fiberFourierCoeff f pq.1 pq.2 * (ellipticChar pq.1 pq.2 w * star (f w)))
        (fun pq _ ↦ continuous_const.mul ((continuous_ellipticChar _ _).mul hf.star)),
      fiberIntegral_finset_sum_of_continuous s (g := fun pq w ↦
          star (fiberFourierCoeff f pq.1 pq.2) * (f w * star (ellipticChar pq.1 pq.2 w)))
        (fun pq _ ↦ continuous_const.mul (hf.mul (continuous_ellipticChar _ _).star)),
      fiberIntegral_finset_sum_of_continuous s (g := fun pq w ↦ ∑ pq' ∈ s,
          (fiberFourierCoeff f pq.1 pq.2 * star (fiberFourierCoeff f pq'.1 pq'.2)) *
            (ellipticChar pq.1 pq.2 w * star (ellipticChar pq'.1 pq'.2 w)))
        (fun pq _ ↦ continuous_finsetSum s fun pq' _ ↦ continuous_const.mul
          ((continuous_ellipticChar _ _).mul (continuous_ellipticChar _ _).star))]
    have hsm (c : ℂ) (g : EllipticFiber → ℂ) :
        fiberIntegral (fun w ↦ c * g w) = c * fiberIntegral g := fiberIntegral_smul c g
    simp_rw [hsm, hcross, ← fiberFourierCoeff_def]
    have hdouble :
        ∑ pq ∈ s, fiberIntegral (fun w ↦ ∑ pq' ∈ s,
            (fiberFourierCoeff f pq.1 pq.2 * star (fiberFourierCoeff f pq'.1 pq'.2)) *
              (ellipticChar pq.1 pq.2 w * star (ellipticChar pq'.1 pq'.2 w))) =
          ∑ pq ∈ s, ((‖fiberFourierCoeff f pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) := by
      refine Finset.sum_congr rfl fun pq hpq ↦ ?_
      rw [fiberIntegral_finset_sum_of_continuous s (g := fun pq' w ↦
            (fiberFourierCoeff f pq.1 pq.2 * star (fiberFourierCoeff f pq'.1 pq'.2)) *
              (ellipticChar pq.1 pq.2 w * star (ellipticChar pq'.1 pq'.2 w)))
          (fun pq' _ ↦ continuous_const.mul
            ((continuous_ellipticChar _ _).mul (continuous_ellipticChar _ _).star))]
      simp_rw [hsm, fiberIntegral_ellipticChar_mul_star, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq, ite_eq_left_iff.mpr (fun h ↦ absurd hpq h),
        Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsq (pq : ℤ × ℤ) :
        fiberFourierCoeff f pq.1 pq.2 * star (fiberFourierCoeff f pq.1 pq.2) =
          ((‖fiberFourierCoeff f pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hsq' (pq : ℤ × ℤ) :
        star (fiberFourierCoeff f pq.1 pq.2) * fiberFourierCoeff f pq.1 pq.2 =
          ((‖fiberFourierCoeff f pq.1 pq.2‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, hsq]
    rw [hdouble, ← fiberIntegral_ofReal]
    simp_rw [hsq, hsq']
    push_cast; ring
  exact_mod_cast hC

/-- Summability of squared Fourier coefficients for continuous functions on `EllipticFiber`. -/
theorem summable_sq_fiberFourierCoeff {f : EllipticFiber → ℂ} (hf : Continuous f) :
    Summable fun pq : ℤ × ℤ ↦ ‖fiberFourierCoeff f pq.1 pq.2‖ ^ 2 := by
  refine summable_of_sum_le (c := fiberIntegral (fun w ↦ ‖f w‖ ^ 2))
    (fun _ ↦ sq_nonneg _) fun s ↦ ?_
  have hnonneg : 0 ≤ fiberIntegral (fun w ↦
      ‖f w - ∑ pq ∈ s, fiberFourierCoeff f pq.1 pq.2 * ellipticChar pq.1 pq.2 w‖ ^ 2) := by
    rw [fiberIntegral_eq_integral_unitTorus]
    exact integral_nonneg fun _ ↦ sq_nonneg _
  linarith [fiberIntegral_fourierPartialSum_sq hf s]

private def torusSliceCoeff (f : EllipticFiber → ℂ) (a : UnitAddCircle) (q : ℤ) : ℂ :=
  fourierCoeff (fun s ↦ f (ellipticFiberDiffeomorphUnitTorus.symm (a, s))) q

private lemma continuous_torusSliceCoeff {f : EllipticFiber → ℂ} (hf : Continuous f) (q : ℤ) :
    Continuous fun a ↦ torusSliceCoeff f a q := by
  have hg : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
      f (ellipticFiberDiffeomorphUnitTorus.symm p) :=
    hf.comp ellipticFiberDiffeomorphUnitTorus.symm.continuous
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  refine MeasureTheory.continuous_of_dominated (bound := fun _ : UnitAddCircle ↦ M)
    (fun a ↦ ?_) (fun a ↦ Eventually.of_forall fun s ↦ ?_) (integrable_const M)
    (Eventually.of_forall fun s ↦ ?_)
  · exact ((map_continuous (fourier (-q))).smul
      (hg.comp (continuous_const.prodMk continuous_id))).aestronglyMeasurable
  · rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact hM (a, s) (mem_univ _)
  · exact (continuous_const (y := fourier (-q) s)).smul
      (hg.comp (continuous_id.prodMk continuous_const))

private lemma fourierCoeff_torusSliceCoeff {f : EllipticFiber → ℂ} (hf : Continuous f)
    (p q : ℤ) :
    fourierCoeff (fun a ↦ torusSliceCoeff f a q) p = fiberFourierCoeff f p q := by
  have hg : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
      f (ellipticFiberDiffeomorphUnitTorus.symm p) :=
    hf.comp ellipticFiberDiffeomorphUnitTorus.symm.continuous
  have hint_prod : Integrable (fun z : UnitAddCircle × UnitAddCircle ↦
      (fourier (-p) z.1 * fourier (-q) z.2) *
        f (ellipticFiberDiffeomorphUnitTorus.symm z))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    ((((map_continuous (fourier (-p))).comp continuous_fst).mul
      ((map_continuous (fourier (-q))).comp continuous_snd)).mul
        hg).integrable_of_hasCompactSupport (.of_compactSpace _)
  calc fourierCoeff (fun a ↦ torusSliceCoeff f a q) p
      = ∫ a, ∫ s, (fourier (-p) a * fourier (-q) s) *
          f (ellipticFiberDiffeomorphUnitTorus.symm (a, s))
          ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
        dsimp only [torusSliceCoeff, fourierCoeff]
        rw [← integral_smul]
        congr 1 with s
        simp only [smul_eq_mul]; ring
    _ = ∫ z : UnitAddCircle × UnitAddCircle, (fourier (-p) z.1 * fourier (-q) z.2) *
          f (ellipticFiberDiffeomorphUnitTorus.symm z)
          ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
        (MeasureTheory.integral_prod _ hint_prod).symm
    _ = fiberFourierCoeff f p q := by
        rw [fiberFourierCoeff_def, fiberIntegral_eq_integral_unitTorus]
        congr 1 with ⟨a, s⟩
        rw [← ellipticChar_neg, ellipticChar_symm_ellipticFiberDiffeomorphUnitTorus]
        ring

private lemma parseval_unitAddCircle (g : C(UnitAddCircle, ℂ)) :
    ∑' n : ℤ, ‖fourierCoeff g n‖ ^ 2 =
      ∫ a : UnitAddCircle, ‖g a‖ ^ 2 ∂AddCircle.haarAddCircle := by
  let lg : Lp ℂ 2 (AddCircle.haarAddCircle : Measure UnitAddCircle) :=
    ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g
  have hparse := tsum_sq_fourierCoeff lg
  have hcoeff (n : ℤ) : fourierCoeff (lg : UnitAddCircle → ℂ) n = fourierCoeff g n :=
    fourierCoeff_toLp (T := (1 : ℝ)) g n
  simp_rw [hcoeff] at hparse
  rw [hparse]
  refine integral_congr_ae ?_
  filter_upwards [ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) AddCircle.haarAddCircle g] with a ha
  rw [ha]

private lemma parseval_torusSliceCoeff_row {f : EllipticFiber → ℂ} (hf : Continuous f)
    (q : ℤ) :
    ∑' p : ℤ, ‖fiberFourierCoeff f p q‖ ^ 2 =
      ∫ a : UnitAddCircle, ‖torusSliceCoeff f a q‖ ^ 2 ∂AddCircle.haarAddCircle := by
  let Cq : C(UnitAddCircle, ℂ) := ⟨fun a ↦ torusSliceCoeff f a q, continuous_torusSliceCoeff hf q⟩
  have hparse := parseval_unitAddCircle Cq
  have hcoeff (p : ℤ) : fourierCoeff Cq p = fiberFourierCoeff f p q :=
    fourierCoeff_torusSliceCoeff hf p q
  simp_rw [hcoeff] at hparse
  exact hparse

private lemma parseval_torusSliceCoeff_col {f : EllipticFiber → ℂ} (hf : Continuous f)
    (a : UnitAddCircle) :
    ∑' q : ℤ, ‖torusSliceCoeff f a q‖ ^ 2 =
      ∫ s : UnitAddCircle, ‖f (ellipticFiberDiffeomorphUnitTorus.symm (a, s))‖ ^ 2
        ∂AddCircle.haarAddCircle := by
  let Ga : C(UnitAddCircle, ℂ) :=
    ⟨fun s ↦ f (ellipticFiberDiffeomorphUnitTorus.symm (a, s)),
      (hf.comp ellipticFiberDiffeomorphUnitTorus.symm.continuous).comp
        (continuous_const.prodMk continuous_id)⟩
  exact parseval_unitAddCircle Ga

private lemma integral_tsum_torusSliceCoeff {f : EllipticFiber → ℂ} (hf : Continuous f)
    (hsum_q : Summable fun q : ℤ ↦ ∑' p : ℤ, ‖fiberFourierCoeff f p q‖ ^ 2) :
    ∫ a : UnitAddCircle, ∑' q : ℤ, ‖torusSliceCoeff f a q‖ ^ 2 ∂AddCircle.haarAddCircle =
      ∑' q : ℤ, ∫ a : UnitAddCircle, ‖torusSliceCoeff f a q‖ ^ 2 ∂AddCircle.haarAddCircle := by
  refine MeasureTheory.integral_tsum
    (fun q ↦ ((continuous_torusSliceCoeff hf q).norm.pow 2).aestronglyMeasurable) ?_
  have hlin (q : ℤ) :
      ∫⁻ a : UnitAddCircle, ‖‖torusSliceCoeff f a q‖ ^ 2‖ₑ ∂AddCircle.haarAddCircle =
        ENNReal.ofReal (∑' p : ℤ, ‖fiberFourierCoeff f p q‖ ^ 2) := by
    have h1 : (fun a ↦ ‖‖torusSliceCoeff f a q‖ ^ 2‖ₑ) =
        fun a ↦ ENNReal.ofReal (‖torusSliceCoeff f a q‖ ^ 2) := by
      ext a; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
    have hc : Continuous fun a : UnitAddCircle ↦ ‖torusSliceCoeff f a q‖ ^ 2 :=
      (continuous_torusSliceCoeff hf q).norm.pow 2
    have hi : Integrable (fun a : UnitAddCircle ↦ ‖torusSliceCoeff f a q‖ ^ 2)
        AddCircle.haarAddCircle := hc.integrable_of_hasCompactSupport (.of_compactSpace _)
    rw [h1, ← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ sq_nonneg _),
      parseval_torusSliceCoeff_row hf q]
  simp_rw [hlin, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ tsum_nonneg fun _ ↦ sq_nonneg _) hsum_q]
  exact ENNReal.ofReal_ne_top

private lemma tsum_prod_swap_comm (F : ℤ → ℤ → ℝ)
    (hsum : Summable fun pq : ℤ × ℤ ↦ F pq.1 pq.2) :
    ∑' pq : ℤ × ℤ, F pq.1 pq.2 = ∑' q : ℤ, ∑' p : ℤ, F p q := by
  have h1 : Summable (Function.uncurry F) := hsum
  exact h1.tsum_prod.trans h1.tsum_comm.symm

private lemma summable_swap_prod (F : ℤ → ℤ → ℝ)
    (hsum : Summable fun pq : ℤ × ℤ ↦ F pq.1 pq.2) :
    Summable fun q : ℤ ↦ ∑' p : ℤ, F p q :=
  hsum.prod_symm.prod

private lemma integral_sq_torus_eq_iterated {f : EllipticFiber → ℂ} (hf : Continuous f) :
    ∫ a : UnitAddCircle, ∫ s : UnitAddCircle,
        ‖f (ellipticFiberDiffeomorphUnitTorus.symm (a, s))‖ ^ 2
        ∂AddCircle.haarAddCircle ∂AddCircle.haarAddCircle =
      fiberIntegral (fun w ↦ ‖f w‖ ^ 2) := by
  have hc : Continuous fun z : UnitAddCircle × UnitAddCircle ↦
      ‖f (ellipticFiberDiffeomorphUnitTorus.symm z)‖ ^ 2 :=
    (hf.comp ellipticFiberDiffeomorphUnitTorus.symm.continuous).norm.pow 2
  have hint_sq :
      Integrable (fun z : UnitAddCircle × UnitAddCircle ↦
          ‖f (ellipticFiberDiffeomorphUnitTorus.symm z)‖ ^ 2)
        (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) :=
    hc.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hprod := (MeasureTheory.integral_prod _ hint_sq).symm
  rw [hprod, fiberIntegral_eq_integral_unitTorus]

/-- Parseval's identity on `EllipticFiber`: `∑' (p, q), |c_{p,q}|² = ∫_E |f|² dA_E`. -/
theorem hasSum_sq_fiberFourierCoeff {f : EllipticFiber → ℂ} (hf : Continuous f) :
    HasSum (fun pq : ℤ × ℤ ↦ ‖fiberFourierCoeff f pq.1 pq.2‖ ^ 2)
      (fiberIntegral (fun w ↦ ‖f w‖ ^ 2)) := by
  have hsum := summable_sq_fiberFourierCoeff hf
  have hsum_q := summable_swap_prod (fun p q ↦ ‖fiberFourierCoeff f p q‖ ^ 2) hsum
  have htsum_eq :
      ∑' pq : ℤ × ℤ, ‖fiberFourierCoeff f pq.1 pq.2‖ ^ 2 = fiberIntegral (fun w ↦ ‖f w‖ ^ 2) := by
    rw [tsum_prod_swap_comm (fun p q ↦ ‖fiberFourierCoeff f p q‖ ^ 2) hsum,
      tsum_congr (parseval_torusSliceCoeff_row hf),
      ← integral_tsum_torusSliceCoeff hf hsum_q,
      integral_congr_ae (Eventually.of_forall (parseval_torusSliceCoeff_col hf)),
      integral_sq_torus_eq_iterated hf]
  rw [← htsum_eq]
  exact hsum.hasSum

/-- `L²` convergence of finite Fourier partial sums for continuous functions on `EllipticFiber`. -/
theorem tendsto_fiberIntegral_fourierPartialSum_sq {f : EllipticFiber → ℂ} (hf : Continuous f) :
    Tendsto (fun s : Finset (ℤ × ℤ) ↦
        fiberIntegral (fun w ↦
          ‖f w - ∑ pq ∈ s, fiberFourierCoeff f pq.1 pq.2 * ellipticChar pq.1 pq.2 w‖ ^ 2))
      atTop (𝓝 0) := by
  have hsub :
      (fun s : Finset (ℤ × ℤ) ↦
          fiberIntegral (fun w ↦
            ‖f w - ∑ pq ∈ s, fiberFourierCoeff f pq.1 pq.2 * ellipticChar pq.1 pq.2 w‖ ^ 2)) =
        fun s ↦ fiberIntegral (fun w ↦ ‖f w‖ ^ 2) - ∑ pq ∈ s, ‖fiberFourierCoeff f pq.1 pq.2‖ ^ 2 :=
    funext (fiberIntegral_fourierPartialSum_sq hf)
  rw [hsub]
  have hhs := hasSum_sq_fiberFourierCoeff hf
  rw [HasSum, SummationFilter.unconditional_filter] at hhs
  have h0 := (tendsto_const_nhds (x := fiberIntegral (fun w ↦ ‖f w‖ ^ 2))).sub hhs
  rwa [sub_self] at h0

private lemma fiberFourierCoeff_tsum_char {c : ℤ × ℤ → ℂ} (hc : Summable fun pq ↦ ‖c pq‖)
    (p q : ℤ) :
    fiberFourierCoeff (fun u ↦ ∑' pq : ℤ × ℤ, c pq • ellipticChar pq.1 pq.2 u) p q = c (p, q) := by
  have hterm (u : EllipticFiber) : Summable fun pq : ℤ × ℤ ↦ c pq • ellipticChar pq.1 pq.2 u :=
    Summable.of_norm_bounded hc fun pq ↦ by rw [norm_smul, norm_ellipticChar, mul_one]
  rw [fiberFourierCoeff_def, fiberIntegral_eq_integral_unitTorus]
  have hfun : (fun u : UnitAddCircle × UnitAddCircle ↦
      (∑' pq : ℤ × ℤ, c pq • ellipticChar pq.1 pq.2 (ellipticFiberDiffeomorphUnitTorus.symm u)) *
        star (ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u))) =
      fun u ↦ ∑' pq : ℤ × ℤ,
        (c pq • ellipticChar pq.1 pq.2 (ellipticFiberDiffeomorphUnitTorus.symm u)) *
          star (ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u)) := by
    ext u; rw [← (hterm (ellipticFiberDiffeomorphUnitTorus.symm u)).tsum_mul_right]
  rw [hfun]
  have hsw :
      ∫ u : UnitAddCircle × UnitAddCircle,
          ∑' pq : ℤ × ℤ,
            (c pq • ellipticChar pq.1 pq.2 (ellipticFiberDiffeomorphUnitTorus.symm u)) *
              star (ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u))
          ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) =
        ∑' pq : ℤ × ℤ, ∫ u : UnitAddCircle × UnitAddCircle,
          (c pq • ellipticChar pq.1 pq.2 (ellipticFiberDiffeomorphUnitTorus.symm u)) *
            star (ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u))
          ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    refine MeasureTheory.integral_tsum (fun pq ↦ ?_) ?_
    · exact (((continuous_const (y := c pq)).smul (continuous_ellipticChar _ _)).mul
        (continuous_ellipticChar _ _).star |>.comp
        ellipticFiberDiffeomorphUnitTorus.symm.continuous).aestronglyMeasurable
    · have hle (pq : ℤ × ℤ) :
          ∫⁻ u : UnitAddCircle × UnitAddCircle,
            ‖(c pq • ellipticChar pq.1 pq.2 (ellipticFiberDiffeomorphUnitTorus.symm u)) *
              star (ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u))‖ₑ
            ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) = ENNReal.ofReal ‖c pq‖ := by
        have hconst : (fun u : UnitAddCircle × UnitAddCircle ↦
            ‖(c pq • ellipticChar pq.1 pq.2 (ellipticFiberDiffeomorphUnitTorus.symm u)) *
              star (ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u))‖ₑ) =
            fun _ ↦ ENNReal.ofReal ‖c pq‖ := by
          ext u
          rw [← ofReal_norm, norm_mul, norm_smul, norm_star, norm_ellipticChar, norm_ellipticChar,
            mul_one, mul_one]
        rw [hconst, lintegral_const, measure_univ, mul_one]
      simp_rw [hle, ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ norm_nonneg _) hc]
      exact ENNReal.ofReal_ne_top
  rw [hsw]
  have hterm_int (pq : ℤ × ℤ) :
      ∫ u : UnitAddCircle × UnitAddCircle,
        (c pq • ellipticChar pq.1 pq.2 (ellipticFiberDiffeomorphUnitTorus.symm u)) *
          star (ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u))
        ∂(AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) =
      if pq = (p, q) then c (p, q) else 0 := by
    have hmul : (fun u : UnitAddCircle × UnitAddCircle ↦
        (c pq • ellipticChar pq.1 pq.2 (ellipticFiberDiffeomorphUnitTorus.symm u)) *
          star (ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u))) =
        fun u ↦ c pq * (ellipticChar pq.1 pq.2 (ellipticFiberDiffeomorphUnitTorus.symm u) *
          star (ellipticChar p q (ellipticFiberDiffeomorphUnitTorus.symm u))) := by
      ext u; simp [smul_eq_mul, mul_assoc]
    rw [hmul, integral_const_mul,
      ← fiberIntegral_eq_integral_unitTorus
        (fun w ↦ ellipticChar pq.1 pq.2 w * star (ellipticChar p q w)),
      fiberIntegral_ellipticChar_mul_star]
    split_ifs with hpq
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpq; simp
    · simp
  simp_rw [hterm_int, tsum_ite_eq]

/-- Pointwise convergence of the Fourier series of a continuous function on `EllipticFiber`
when its Fourier coefficients are summable. -/
theorem hasSum_fiberFourier_of_summable {f : EllipticFiber → ℂ} (hf : Continuous f)
    (hsum : Summable fun pq : ℤ × ℤ ↦ fiberFourierCoeff f pq.1 pq.2) (w : EllipticFiber) :
    HasSum (fun pq : ℤ × ℤ ↦ fiberFourierCoeff f pq.1 pq.2 • ellipticChar pq.1 pq.2 w)
      (f w) := by
  have hnorm_sum : Summable fun pq : ℤ × ℤ ↦ ‖fiberFourierCoeff f pq.1 pq.2‖ := hsum.norm
  have hterm_sum (u : EllipticFiber) :
      Summable fun pq : ℤ × ℤ ↦ fiberFourierCoeff f pq.1 pq.2 • ellipticChar pq.1 pq.2 u :=
    Summable.of_norm_bounded hnorm_sum fun pq ↦ by
      rw [norm_smul, norm_ellipticChar, mul_one]
  let F : EllipticFiber → ℂ :=
    fun u ↦ ∑' pq : ℤ × ℤ, fiberFourierCoeff f pq.1 pq.2 • ellipticChar pq.1 pq.2 u
  have hF_cont : Continuous F :=
    continuous_tsum
      (fun pq ↦ (continuous_const (y := fiberFourierCoeff f pq.1 pq.2)).smul
        (continuous_ellipticChar pq.1 pq.2))
      hnorm_sum fun pq u ↦ by rw [norm_smul, norm_ellipticChar, mul_one]
  have hdiff_coeff (pq : ℤ × ℤ) : fiberFourierCoeff (fun u ↦ f u - F u) pq.1 pq.2 = 0 := by
    rw [fiberFourierCoeff_def]
    have hsub : (fun u : EllipticFiber ↦ (f u - F u) * star (ellipticChar pq.1 pq.2 u)) =
        fun u ↦ f u * star (ellipticChar pq.1 pq.2 u) -
          F u * star (ellipticChar pq.1 pq.2 u) := by ext u; ring
    rw [hsub, fiberIntegral_sub_of_continuous (f := fun u ↦ f u * star (ellipticChar pq.1 pq.2 u))
        (g := fun u ↦ F u * star (ellipticChar pq.1 pq.2 u))
        (hf.mul (continuous_ellipticChar _ _).star)
        (hF_cont.mul (continuous_ellipticChar _ _).star),
      ← fiberFourierCoeff_def, ← fiberFourierCoeff_def,
      fiberFourierCoeff_tsum_char hnorm_sum pq.1 pq.2, sub_self]
  have hL2_zero : fiberIntegral (fun u ↦ ‖f u - F u‖ ^ 2) = 0 := by
    have hp := (hasSum_sq_fiberFourierCoeff (hf.sub hF_cont)).tsum_eq
    change ∑' pq : ℤ × ℤ, ‖fiberFourierCoeff (fun u ↦ f u - F u) pq.1 pq.2‖ ^ 2 =
        fiberIntegral (fun u ↦ ‖f u - F u‖ ^ 2) at hp
    have hzero :
        (fun pq : ℤ × ℤ ↦ ‖fiberFourierCoeff (fun u ↦ f u - F u) pq.1 pq.2‖ ^ 2) =
          fun _ ↦ 0 := by ext pq; simp [hdiff_coeff pq]
    rw [hzero, tsum_zero] at hp
    exact hp.symm
  rw [fiberIntegral_eq_integral_unitTorus] at hL2_zero
  have hcont_sq : Continuous fun p : UnitAddCircle × UnitAddCircle ↦
      ‖f (ellipticFiberDiffeomorphUnitTorus.symm p) -
        F (ellipticFiberDiffeomorphUnitTorus.symm p)‖ ^ 2 :=
    (hf.sub hF_cont).norm.pow 2 |>.comp ellipticFiberDiffeomorphUnitTorus.symm.continuous
  have hae : (fun p : UnitAddCircle × UnitAddCircle ↦
      ‖f (ellipticFiberDiffeomorphUnitTorus.symm p) -
        F (ellipticFiberDiffeomorphUnitTorus.symm p)‖ ^ 2) =ᵐ[AddCircle.haarAddCircle.prod
      AddCircle.haarAddCircle] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hcont_sq.integrable_of_hasCompactSupport (.of_compactSpace _))).mp hL2_zero
  have heq := (Continuous.ae_eq_iff_eq (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle)
    hcont_sq continuous_zero).mp hae
  have hfw := congrFun heq (ellipticFiberDiffeomorphUnitTorus w)
  simp only [ellipticFiberDiffeomorphUnitTorus.symm_apply_apply, Pi.zero_apply,
    sq_eq_zero_iff, norm_eq_zero, sub_eq_zero] at hfw
  rw [hfw]
  exact (hterm_sum w).hasSum

end Papers.arxiv_2608_21053

end
