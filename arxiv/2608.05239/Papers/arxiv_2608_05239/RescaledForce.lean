module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Li, Yi Liu, Lin Wang, "Persistence of
   invariant graphs for twist maps under analytic perturbations", arXiv:2608.05239,
   https://arxiv.org/abs/2608.05239v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Papers.arxiv_2608_05239.Defs
public import Papers.arxiv_2608_05239.StripAlg
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Instances.ENNReal.Lemmas
import TauCeti.Analysis.Fourier.AddCircle

/-!
# Rescaled Force Estimates and Gevrey Norm Asymptotics

Ultra-analytic Fourier decay, entire periodic extensions, uniform complex-strip norms for rescaled
perturbations, and Gevrey-$\alpha$ convergence versus Gevrey-$(\alpha - \varepsilon)$ divergence
for Qi Li, Yi Liu, and Lin Wang, *Persistence of invariant graphs for twist maps under analytic
perturbations* (`arXiv:2608.05239`), proved under standard Lean axioms.

## Main declarations

- `norm_fourierCoeff_le_c0CircleNorm`, `norm_fourierCoeff_le_c0CircleNorm_iteratedCircleDeriv`,
  `ultraAnalytic_fourier_decay`: integration-by-parts Fourier decay and stretched-exponential
  Fourier bounds for $G^{\gamma, R_\varphi}(\mathbb{T})$ ($0 < \gamma$).
- `entireGevreyExt`, `entireTrigPolyExt`, `differentiable_entireGevreyExt`,
  `periodic_entireGevreyExt`, `entireGevreyExt_ofReal`, `isRealOnCircleC_entireGevreyExt`,
  `memStripAlg_entireGevreyExt`, `stripAvg_entireGevreyExt`: entire $1$-periodic extensions of
  functions in $G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$).
- `rescaledForce_stripNorm_bound`: uniform strip-norm bound
  $|\varphi(N \cdot)|_{4s} \le F_0 \exp(F_1 (Ns)^{1/(1-\gamma)})$ for $N \ge 1$ and $s > 0$.
- `c0CircleNorm_iteratedCircleDeriv_rescaledProfile`, `tsum_pow_div_factorial_rpow_le`,
  `gevreyNorm_rescaledProfile_lt_top`, `planarGevreyNorm_perturbedTwistLift_sub_lt_top`,
  `weak_gevrey_norm_tendsto_zero`, `exists_ne_zero_fourierCoeff_ne_zero`, `log_factorial_le`,
  `strong_gevrey_norm_tendsto_top`, `gevrey_norm_asymptotics`: exact rescaled $C^0$ derivative
  scaling, Gevrey finiteness, convergence to $0$ in Gevrey-$\alpha$, and divergence to $+\infty$
  in Gevrey-$(\alpha - \varepsilon)$.

## Source correspondence

From `Persistence_Analytic_IG_10.14.tex`:
- Subsection 4.2 (`\label{sec:newton-rescaled-force}`, lines 1249–1330):
  `\label{eq:newton-ultra-fourier}` (`ultraAnalytic_fourier_decay`),
  entire periodic extension (`entireGevreyExt`, `entireTrigPolyExt`),
  `\label{eq:newton-force-width}` (`rescaledForce_stripNorm_bound`).
- Subsection 4.4 (`\label{sec:newton-gevrey-asymptotics}`, lines 1486–1602):
  `\label{eq:integer-rescaling-derivatives}` (`c0CircleNorm_iteratedCircleDeriv_rescaledProfile`),
  `\label{eq:newton-weak-gevrey}` (`weak_gevrey_norm_tendsto_zero`),
  `\label{eq:newton-strong-gevrey}` (`strong_gevrey_norm_tendsto_top`, `gevrey_norm_asymptotics`).

## Formalization Notes

None.
-/

public section
open Filter MeasureTheory Set
open scoped Topology ENNReal
namespace Papers.arxiv_2608_05239

/-! ### 1. Integration-by-parts Fourier decay and ultra-analytic bounds -/

/-- Uniform Fourier coefficient bound $\|\widehat{\varphi}(j)\| \le \|\varphi\|_{C^0(\mathbb{T})}$
for any continuous $\varphi : \mathbb{T} \to \mathbb{R}$ and $j \in \mathbb{Z}$. -/
theorem norm_fourierCoeff_le_c0CircleNorm {φ : UnitAddCircle → ℝ} (hφ : Continuous φ) (j : ℤ) :
    ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ ≤ c0CircleNorm φ := by
  rw [fourierCoeff_eq_intervalIntegral _ j 0, one_div, inv_one, one_smul]
  have hle : ‖∫ x in (0 : ℝ)..0 + 1,
      @fourier 1 (-j) x • ((Complex.ofReal ∘ φ) x)‖ ≤ c0CircleNorm φ * |0 + 1 - (0 : ℝ)| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun x _ ↦ ?_
    rw [smul_eq_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul]
    simpa [Complex.norm_real, Real.norm_eq_abs] using abs_le_c0CircleNorm hφ (x : UnitAddCircle)
  simpa using hle

private lemma norm_fourierCoeff_circleDeriv {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) {j : ℤ} (hj : j ≠ 0) :
    ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ * (2 * Real.pi * |(j : ℝ)|) =
      ‖fourierCoeff (Complex.ofReal ∘ circleDeriv φ) j‖ := by
  have hcont_d : Continuous (circleLift (circleDeriv φ)) := by
    rw [circleLift_circleDeriv]; exact hφ.continuous_deriv (by simp)
  let F : ℝ → ℂ := fun x ↦ ((circleLift φ x : ℝ) : ℂ)
  let F' : ℝ → ℂ := fun x ↦ ((circleLift (circleDeriv φ) x : ℝ) : ℂ)
  let G : ℝ → ℂ := fun x ↦
    ((1 : ℂ) / (-2 * Real.pi * Complex.I * (j : ℂ))) * @fourier 1 (-j) (x : UnitAddCircle)
  let G' : ℝ → ℂ := fun x ↦ @fourier 1 (-j) (x : UnitAddCircle)
  have hF_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (F' x) x := fun x _ ↦ by
    have hd : HasDerivAt (circleLift φ) (circleLift (circleDeriv φ) x) x := by
      rw [circleLift_circleDeriv]; exact (hφ.differentiable (by simp) x).hasDerivAt
    exact hd.ofReal_comp
  have hG_deriv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt G (G' x) x := fun x _ ↦ by
    simpa [G, G'] using has_antideriv_at_fourier_neg (T := (1 : ℝ)) inferInstance hj x
  have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul hF_deriv hG_deriv
    ((Complex.continuous_ofReal.comp hcont_d).intervalIntegrable 0 1)
    (((map_continuous (@fourier 1 (-j))).comp (AddCircle.continuous_mk' 1)).intervalIntegrable 0 1)
  have hbd : F 1 * G 1 - F 0 * G 0 = 0 := by
    have hF10 : F 1 = F 0 := by
      dsimp only [F]; simpa using congrArg Complex.ofReal (circleLift_add_one φ 0)
    have hcoe : ((1 : ℝ) : UnitAddCircle) = ((0 : ℝ) : UnitAddCircle) := by simp
    have hG10 : G 1 = G 0 := by dsimp only [G]; rw [hcoe]
    rw [hF10, hG10, sub_self]
  rw [hbd, zero_sub] at hIBP
  have hfc1 : fourierCoeff (Complex.ofReal ∘ φ) j = ∫ x in (0 : ℝ)..1, F x * G' x := by
    rw [fourierCoeff_eq_intervalIntegral _ j 0, div_self one_ne_zero, one_smul, zero_add]
    exact intervalIntegral.integral_congr fun x _ ↦ by
      simp [F, G', smul_eq_mul, mul_comm, circleLift_def]
  have hfc2 : (∫ x in (0 : ℝ)..1, F' x * G x) =
      ((1 : ℂ) / (-2 * Real.pi * Complex.I * (j : ℂ))) *
        fourierCoeff (Complex.ofReal ∘ circleDeriv φ) j := by
    rw [fourierCoeff_eq_intervalIntegral _ j 0, div_self one_ne_zero, one_smul, zero_add,
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp only [F', G, smul_eq_mul, Function.comp_apply, circleLift_def]; ring
  rw [hfc1, hIBP, hfc2, norm_neg, norm_mul, norm_div, norm_one]
  have hden : ‖(-2 : ℂ) * Real.pi * Complex.I * (j : ℂ)‖ = 2 * Real.pi * |(j : ℝ)| := by
    rw [norm_mul, norm_mul, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  rw [hden, one_div]
  have hpos : 0 < 2 * Real.pi * |(j : ℝ)| := by
    have : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj); positivity
  rw [mul_comm (2 * Real.pi * |(j : ℝ)|)⁻¹, mul_assoc, inv_mul_cancel₀ hpos.ne', mul_one]

private lemma iteratedCircleDeriv_succ' (k : ℕ) (φ : UnitAddCircle → ℝ) :
    iteratedCircleDeriv (k + 1) φ = iteratedCircleDeriv k (circleDeriv φ) := by
  ext θ
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [iteratedCircleDeriv_coe, iteratedCircleDeriv_coe, circleLift_circleDeriv, iteratedDeriv_succ']

private lemma contDiff_circleLift_circleDeriv {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) :
    ContDiff ℝ (⊤ : ℕ∞) (circleLift (circleDeriv φ)) := by
  rw [circleLift_circleDeriv]; simpa using hφ.iterate_deriv 1

/-- Integration-by-parts Fourier decay bound
$\|\widehat{\varphi}(j)\| (2\pi |j|)^k \le \|\partial^k \varphi\|_{C^0(\mathbb{T})}$ for
$C^\infty$ $\varphi : \mathbb{T} \to \mathbb{R}$, $j \ne 0$, and $k \in \mathbb{N}$. -/
theorem norm_fourierCoeff_le_c0CircleNorm_iteratedCircleDeriv {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) {j : ℤ} (hj : j ≠ 0) (k : ℕ) :
    ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ * (2 * Real.pi * |(j : ℝ)|) ^ k ≤
      c0CircleNorm (iteratedCircleDeriv k φ) := by
  have heq : ∀ k : ℕ, ∀ {g : UnitAddCircle → ℝ}, ContDiff ℝ (⊤ : ℕ∞) (circleLift g) →
      ‖fourierCoeff (Complex.ofReal ∘ g) j‖ * (2 * Real.pi * |(j : ℝ)|) ^ k =
        ‖fourierCoeff (Complex.ofReal ∘ iteratedCircleDeriv k g) j‖ := by
    intro k
    induction k with
    | zero => intro g _; simp
    | succ k ih =>
      intro g hg
      rw [pow_succ', ← mul_assoc, norm_fourierCoeff_circleDeriv hg hj,
        ih (contDiff_circleLift_circleDeriv hg), ← iteratedCircleDeriv_succ']
  rw [heq k hφ]
  exact norm_fourierCoeff_le_c0CircleNorm
    (continuous_iteratedCircleDeriv (hφ.of_le (WithTop.coe_le_coe.mpr le_top))) j

private lemma c0CircleNorm_iteratedCircleDeriv_le_of_gevreySpace {γ Rφ : ℝ}
    (hR : 0 < Rφ) {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreySpace γ Rφ) (k : ℕ) :
    c0CircleNorm (iteratedCircleDeriv k φ) ≤
      (gevreyNorm γ Rφ φ).toReal * Rφ ^ (-((k : ℝ) * γ)) * (k.factorial : ℝ) ^ γ := by
  obtain ⟨hsm, hfin⟩ := mem_gevreySpace_iff.mp hφ
  have hterm : ENNReal.ofReal (Rφ ^ ((k : ℝ) * γ) / (k.factorial : ℝ) ^ γ) *
      ENNReal.ofReal (c0CircleNorm (iteratedCircleDeriv k φ)) ≤ gevreyNorm γ Rφ φ := by
    rw [gevreyNorm_eq_tsum_c0CircleNorm γ Rφ hsm]
    exact le_tsum (fun m : ℕ ↦ ENNReal.ofReal (Rφ ^ ((m : ℝ) * γ) / (m.factorial : ℝ) ^ γ) *
      ENNReal.ofReal (c0CircleNorm (iteratedCircleDeriv m φ))) k
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_toReal hfin.ne,
    ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg] at hterm
  have hpos : 0 < Rφ ^ ((k : ℝ) * γ) / (k.factorial : ℝ) ^ γ := by
    have : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k); positivity
  refine ((le_div_iff₀' hpos).mpr hterm).trans_eq ?_
  rw [div_div_eq_mul_div, div_eq_mul_inv, ← Real.rpow_neg hR.le]; ring

/-- Stretched-exponential Fourier decay for ultra-analytic functions $\varphi \in G^{\gamma,
R_\varphi}(\mathbb{T})$ ($0 < \gamma$, $R_\varphi > 0$): there exist $C_\varphi,
a_\varphi > 0$ such that $\|\widehat{\varphi}(j)\| \le C_\varphi \exp(-a_\varphi
|j|^{1/\gamma})$ for all $j \in \mathbb{Z}$. -/
theorem ultraAnalytic_fourier_decay {γ Rφ : ℝ} (hγ0 : 0 < γ) (hR : 0 < Rφ)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreySpace γ Rφ) :
    ∃ Cφ > 0, ∃ aφ > 0, ∀ j : ℤ,
      ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ ≤ Cφ * Real.exp (-aφ * |(j : ℝ)| ^ (1 / γ)) := by
  obtain ⟨hsm, _⟩ := mem_gevreySpace_iff.mp hφ
  have hcont : Continuous φ := continuous_circleLift_iff.mp hsm.continuous
  set M : ℝ := (gevreyNorm γ Rφ φ).toReal
  have hM_nn : 0 ≤ M := ENNReal.toReal_nonneg
  set aφ : ℝ := (γ * Real.log 2) * Rφ * (2 * Real.pi) ^ (1 / γ) / 4
  set Cφ : ℝ := max 1 (M * (2 : ℝ) ^ γ)
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have ha_pos : 0 < aφ := by positivity
  have hC_pos : 0 < Cφ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨Cφ, hC_pos, aφ, ha_pos, fun j ↦ ?_⟩
  set T : ℝ := Rφ * (2 * Real.pi * |(j : ℝ)|) ^ (1 / γ)
  have hT_exp : T = Rφ * (2 * Real.pi) ^ (1 / γ) * |(j : ℝ)| ^ (1 / γ) := by
    dsimp only [T]; rw [Real.mul_rpow (by positivity) (abs_nonneg _), mul_assoc]
  by_cases hT : 4 ≤ T
  · have hj0 : j ≠ 0 := by
      rintro rfl
      have h0 : T = 0 := by simp [T, hγ0.ne']
      linarith
    have hj_pos : 0 < 2 * Real.pi * |(j : ℝ)| := by
      have : 0 < |(j : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj0); positivity
    set k : ℕ := ⌊T / 2⌋₊
    have hk_le : (k : ℝ) ≤ T / 2 := Nat.floor_le (by linarith)
    have hk_ge : T / 4 ≤ (k : ℝ) := by linarith [Nat.lt_floor_add_one (T / 2)]
    have hcomb := (norm_fourierCoeff_le_c0CircleNorm_iteratedCircleDeriv hsm hj0 k).trans
      (c0CircleNorm_iteratedCircleDeriv_le_of_gevreySpace hR hφ k)
    have hpow_pos : 0 < (2 * Real.pi * |(j : ℝ)|) ^ k := pow_pos hj_pos k
    have hRγ : Rφ ^ (-((k : ℝ) * γ)) = ((Rφ ^ γ) ^ k)⁻¹ := by
      rw [Real.rpow_neg hR.le, ← Real.rpow_natCast (Rφ ^ γ) k, ← Real.rpow_mul hR.le,
        mul_comm (γ : ℝ) k]
    have hTγ : T ^ γ = Rφ ^ γ * (2 * Real.pi * |(j : ℝ)|) := by
      dsimp only [T]
      rw [Real.mul_rpow hR.le (Real.rpow_nonneg hj_pos.le _), ← Real.rpow_mul hj_pos.le,
        one_div_mul_cancel hγ0.ne', Real.rpow_one]
    have hfac : (k.factorial : ℝ) ^ γ ≤ ((k : ℝ) ^ γ) ^ k := by
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have h1 : (k.factorial : ℝ) ^ γ ≤ ((k : ℝ) ^ k) ^ γ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast Nat.factorial_le_pow k) hγ0.le
      refine h1.trans_eq ?_
      rw [← Real.rpow_natCast (k : ℝ) k, ← Real.rpow_mul hk_nn, mul_comm,
        Real.rpow_mul hk_nn, Real.rpow_natCast]
    have hratio : Rφ ^ (-((k : ℝ) * γ)) * (k.factorial : ℝ) ^ γ /
        (2 * Real.pi * |(j : ℝ)|) ^ k ≤ ((1 / 2 : ℝ) ^ γ) ^ k := by
      rw [hRγ, inv_mul_eq_div, div_div, ← mul_pow, ← hTγ]
      have hTγ_pos : 0 < T ^ γ := Real.rpow_pos_of_pos (by linarith) γ
      calc
        (k.factorial : ℝ) ^ γ / (T ^ γ) ^ k ≤ ((k : ℝ) ^ γ) ^ k / (T ^ γ) ^ k :=
          div_le_div_of_nonneg_right hfac (pow_nonneg hTγ_pos.le k)
        _ = (((k : ℝ) / T) ^ γ) ^ k := by
          rw [← div_pow, Real.div_rpow (Nat.cast_nonneg k) (by linarith)]
        _ ≤ ((1 / 2 : ℝ) ^ γ) ^ k := by
          refine pow_le_pow_left₀ (by positivity)
            (Real.rpow_le_rpow (by positivity) ((div_le_iff₀ (by linarith)).mpr (by linarith))
              hγ0.le) k
    have hexp_half : ((1 / 2 : ℝ) ^ γ) ^ k = Real.exp (-(γ * Real.log 2) * (k : ℝ)) := by
      have h12 : (1 / 2 : ℝ) ^ γ = Real.exp (-(γ * Real.log 2)) := by
        rw [Real.rpow_def_of_pos (by positivity), one_div, Real.log_inv]; congr 1; ring
      rw [h12, ← Real.exp_nat_mul]; congr 1; ring
    have hexp_le : Real.exp (-(γ * Real.log 2) * (k : ℝ)) ≤
        Real.exp (-aφ * |(j : ℝ)| ^ (1 / γ)) := by
      refine Real.exp_le_exp.mpr ?_
      have heq : aφ * |(j : ℝ)| ^ (1 / γ) = (γ * Real.log 2) * (T / 4) := by
        rw [hT_exp]; dsimp only [aφ]; ring
      linarith [mul_le_mul_of_nonneg_left hk_ge (by positivity : 0 ≤ γ * Real.log 2)]
    have hnorm_le : ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ ≤
        M * (Rφ ^ (-((k : ℝ) * γ)) * (k.factorial : ℝ) ^ γ / (2 * Real.pi * |(j : ℝ)|) ^ k) :=
      ((le_div_iff₀ hpow_pos).mpr hcomb).trans_eq (by ring)
    calc
      ‖fourierCoeff (Complex.ofReal ∘ φ) j‖
        ≤ M * ((1 / 2 : ℝ) ^ γ) ^ k :=
          hnorm_le.trans (mul_le_mul_of_nonneg_left hratio hM_nn)
      _ ≤ M * Real.exp (-aφ * |(j : ℝ)| ^ (1 / γ)) := by
          rw [hexp_half]; exact mul_le_mul_of_nonneg_left hexp_le hM_nn
      _ ≤ Cφ * Real.exp (-aφ * |(j : ℝ)| ^ (1 / γ)) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_nonneg _)
          exact (le_mul_of_one_le_right hM_nn (Real.one_le_rpow (by norm_num) hγ0.le)).trans
            (le_max_right _ _)
  · push Not at hT
    have ha_lt : aφ * |(j : ℝ)| ^ (1 / γ) < γ * Real.log 2 := by
      rw [show aφ * |(j : ℝ)| ^ (1 / γ) = (γ * Real.log 2 / 4) * T by
        rw [hT_exp]; dsimp only [aφ]; ring]
      linarith [mul_lt_mul_of_pos_left hT (by positivity : 0 < γ * Real.log 2 / 4)]
    have hexp_gt : (2 : ℝ) ^ (-γ) < Real.exp (-aφ * |(j : ℝ)| ^ (1 / γ)) := by
      rw [show (2 : ℝ) ^ (-γ) = Real.exp (-(γ * Real.log 2)) by
        rw [Real.rpow_def_of_pos zero_lt_two]; congr 1; ring, Real.exp_lt_exp]
      linarith
    have hc0_le : c0CircleNorm φ ≤ M := by
      simpa [M] using c0CircleNorm_iteratedCircleDeriv_le_of_gevreySpace hR hφ 0
    calc
      ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ ≤ M :=
        (norm_fourierCoeff_le_c0CircleNorm hcont j).trans hc0_le
      _ = (M * (2 : ℝ) ^ γ) * (2 : ℝ) ^ (-γ) := by
          rw [mul_assoc, Real.rpow_neg zero_le_two,
            mul_inv_cancel₀ (Real.rpow_pos_of_pos zero_lt_two γ).ne', mul_one]
      _ ≤ Cφ * Real.exp (-aφ * |(j : ℝ)| ^ (1 / γ)) :=
          mul_le_mul (le_max_right _ _) hexp_gt.le (Real.rpow_nonneg zero_le_two _) hC_pos.le

/-! ### 2. Entire periodic extensions and rescaled strip bounds -/

private lemma linear_sub_rpow_le {γ c d x : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc : 0 ≤ c)
    (hd : 0 < d) (hx : 0 ≤ x) :
    c * x - d * x ^ (1 / γ) ≤ (1 - γ) * (γ / d) ^ (γ / (1 - γ)) * c ^ (1 / (1 - γ)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  set P : ℝ := 1 / γ
  set Q : ℝ := 1 / (1 - γ)
  have hPQ : P.HolderConjugate Q := by
    rw [Real.holderConjugate_iff]
    refine ⟨one_lt_one_div hγ0 hγ1, ?_⟩
    dsimp [P, Q]; field_simp [hγ0.ne', h1γ.ne']; ring
  let a : ℝ := (d / γ) ^ γ * x
  let b : ℝ := c * (γ / d) ^ γ
  have hy := Real.young_inequality_of_nonneg (by positivity : 0 ≤ a) (by positivity : 0 ≤ b) hPQ
  have hcancel : d / γ * (γ / d) = 1 := by field_simp [hγ0.ne', hd.ne']
  have hab : a * b = c * x := by
    calc a * b = c * x * ((d / γ) ^ γ * (γ / d) ^ γ) := by dsimp [a, b]; ring
      _ = c * x * (d / γ * (γ / d)) ^ γ := by rw [← Real.mul_rpow (by positivity) (by positivity)]
      _ = c * x := by rw [hcancel, Real.one_rpow, mul_one]
  have haP : a ^ P / P = d * x ^ (1 / γ) := by
    dsimp [a, P]
    rw [Real.mul_rpow (by positivity) hx, ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hγ0.ne', Real.rpow_one]
    field_simp [hγ0.ne']
  have hbQ : b ^ Q / Q = (1 - γ) * (γ / d) ^ (γ / (1 - γ)) * c ^ (1 / (1 - γ)) := by
    dsimp [b, Q]
    rw [Real.mul_rpow hc (by positivity), ← Real.rpow_mul (by positivity),
      show γ * (1 / (1 - γ)) = γ / (1 - γ) by ring]
    field_simp [h1γ.ne']
  linarith [hy, hab, haP, hbQ]

private lemma summable_exp_neg_rpow {γ b : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) (hb : 0 < b) :
    Summable (fun j : ℤ ↦ Real.exp (-b * |(j : ℝ)| ^ (1 / γ))) := by
  have hgeom_nat := summable_geometric_of_lt_one (Real.exp_nonneg _)
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have hgeom : Summable (fun j : ℤ ↦ (Real.exp (-b)) ^ j.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨hgeom_nat.congr fun n ↦ by simp, hgeom_nat.congr fun n ↦ by simp⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) (fun j ↦ ?_) hgeom
  have habs : |(j : ℝ)| = (j.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hrpow : |(j : ℝ)| ≤ |(j : ℝ)| ^ (1 / γ) := by
    by_cases hj : j = 0
    · subst hj; simpa using Real.rpow_nonneg le_rfl (1 / γ)
    · have hj1 : (1 : ℝ) ≤ |(j : ℝ)| := by rw [habs]; exact_mod_cast Int.natAbs_pos.mpr hj
      exact Real.self_le_rpow_of_one_le hj1 ((one_le_div hγ0).mpr hγ1.le)
  rw [← Real.exp_nat_mul, ← habs]
  exact Real.exp_le_exp.mpr (by nlinarith)

/-- Canonical entire extension
$\Phi(z) = \sum_{j \in \mathbb{Z}} \widehat{\varphi}(j) e^{2\pi i j z}$ of a $1$-periodic
function $\varphi : \mathbb{T} \to \mathbb{R}$. -/
noncomputable def entireGevreyExt (φ : UnitAddCircle → ℝ) (z : ℂ) : ℂ :=
  ∑' j : ℤ, fourierCoeff (Complex.ofReal ∘ φ) j *
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z)

/-- Definitional formula for `entireGevreyExt`. -/
theorem entireGevreyExt_def (φ : UnitAddCircle → ℝ) (z : ℂ) :
    entireGevreyExt φ z = ∑' j : ℤ, fourierCoeff (Complex.ofReal ∘ φ) j *
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z) := by rfl

/-- Finite trigonometric-polynomial extension
$\Phi_J(z) = \sum_{|j| \le J} \widehat{\varphi}(j) e^{2\pi i j z}$ for
$\varphi \in G^0(\mathbb{T})$. -/
noncomputable def entireTrigPolyExt (φ : UnitAddCircle → ℝ) (J : ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ Finset.Icc (-(J : ℤ)) J, fourierCoeff (Complex.ofReal ∘ φ) j *
    Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z)

/-- Definitional formula for `entireTrigPolyExt`. -/
theorem entireTrigPolyExt_def (φ : UnitAddCircle → ℝ) (J : ℕ) (z : ℂ) :
    entireTrigPolyExt φ J z = ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      fourierCoeff (Complex.ofReal ∘ φ) j *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z) := by rfl

private lemma norm_mul_exp_twoPi_I_le {S : ℝ} (a : ℂ) (j : ℤ) {z : ℂ} (hz : |z.im| ≤ S) :
    ‖a * Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z)‖ ≤
      ‖a‖ * Real.exp (2 * Real.pi * S * |(j : ℝ)|) := by
  rw [norm_mul, Complex.norm_exp]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _)
  have hre : (2 * Real.pi * Complex.I * (j : ℂ) * z).re = -2 * Real.pi * (j : ℝ) * z.im := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]
  calc
    -2 * Real.pi * (j : ℝ) * z.im ≤ |2 * Real.pi * (j : ℝ) * z.im| := by
      rw [show -2 * Real.pi * (j : ℝ) * z.im = -(2 * Real.pi * (j : ℝ) * z.im) by ring]
      exact neg_le_abs _
    _ = 2 * Real.pi * |z.im| * |(j : ℝ)| := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos]; ring
    _ ≤ 2 * Real.pi * S * |(j : ℝ)| := by gcongr

private lemma summable_fourier_exp_of_gevreySpace {γ Rφ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hR : 0 < Rφ) {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreySpace γ Rφ) {S : ℝ} (hS : 0 ≤ S) :
    Summable (fun j : ℤ ↦
      ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ * Real.exp (2 * Real.pi * S * |(j : ℝ)|)) := by
  obtain ⟨Cφ, hC, aφ, ha, hdec⟩ := ultraAnalytic_fourier_decay hγ0 hR hφ
  set K : ℝ := (1 - γ) * (γ / (aφ / 2)) ^ (γ / (1 - γ)) * (2 * Real.pi * S) ^ (1 / (1 - γ))
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
    (fun j ↦ ?_) ((summable_exp_neg_rpow hγ0 hγ1 (half_pos ha)).mul_left (Cφ * Real.exp K))
  have hopt := linear_sub_rpow_le (c := 2 * Real.pi * S) hγ0 hγ1 (by positivity) (half_pos ha)
    (abs_nonneg (j : ℝ))
  calc
    ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ * Real.exp (2 * Real.pi * S * |(j : ℝ)|)
      ≤ Cφ * Real.exp (-aφ * |(j : ℝ)| ^ (1 / γ)) * Real.exp (2 * Real.pi * S * |(j : ℝ)|) :=
        mul_le_mul_of_nonneg_right (hdec j) (Real.exp_nonneg _)
    _ = Cφ * (Real.exp (2 * Real.pi * S * |(j : ℝ)| - (aφ / 2) * |(j : ℝ)| ^ (1 / γ)) *
          Real.exp (-(aφ / 2) * |(j : ℝ)| ^ (1 / γ))) := by
        rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    _ ≤ Cφ * (Real.exp K * Real.exp (-(aφ / 2) * |(j : ℝ)| ^ (1 / γ))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hopt) (Real.exp_nonneg _)) hC.le
    _ = Cφ * Real.exp K * Real.exp (-(aφ / 2) * |(j : ℝ)| ^ (1 / γ)) := by ring

private lemma fourierCoeff_eq_zero_of_trigPoly_outside {φ : UnitAddCircle → ℝ} {J : ℕ}
    (hJ : ∀ θ : UnitAddCircle, ((φ θ : ℝ) : ℂ) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      fourierCoeff (Complex.ofReal ∘ φ) j * fourier j θ)
    {k : ℤ} (hk : k ∉ Finset.Icc (-(J : ℤ)) J) :
    fourierCoeff (Complex.ofReal ∘ φ) k = 0 := by
  let S := Finset.Icc (-(J : ℤ)) J
  have hΦ_eq : (Complex.ofReal ∘ φ) = ∑ j ∈ S,
      fun θ : UnitAddCircle ↦ fourierCoeff (Complex.ofReal ∘ φ) j * fourier j θ := by
    ext θ; simp [S, hJ θ]
  have hint : ∀ j ∈ S, Integrable
      (fun θ : UnitAddCircle ↦ fourierCoeff (Complex.ofReal ∘ φ) j * fourier j θ)
      AddCircle.haarAddCircle := fun j _ ↦
    (continuous_const.mul (fourier j).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsum := congr_fun (fourierCoeff.sum S
    (fun j (θ : UnitAddCircle) ↦ fourierCoeff (Complex.ofReal ∘ φ) j * fourier j θ) hint) k
  rw [← hΦ_eq] at hsum
  rw [hsum, Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj ↦ ?_
  have hne : k ≠ j := fun h ↦ hk (h ▸ hj)
  rw [fourierCoeff.const_mul, fourierCoeff_fourier, Pi.single_apply,
    ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]

/-- For a trigonometric polynomial $\varphi$ represented up to degree $J$, `entireTrigPolyExt φ J`
agrees everywhere with `entireGevreyExt φ`. -/
theorem entireTrigPolyExt_eq_entireGevreyExt {φ : UnitAddCircle → ℝ} {J : ℕ}
    (hJ : ∀ θ : UnitAddCircle, ((φ θ : ℝ) : ℂ) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      fourierCoeff (Complex.ofReal ∘ φ) j * fourier j θ) :
    entireTrigPolyExt φ J = entireGevreyExt φ := by
  ext z
  rw [entireTrigPolyExt_def, entireGevreyExt_def]
  exact (tsum_eq_sum fun k hk ↦ by
    rw [fourierCoeff_eq_zero_of_trigPoly_outside hJ hk, zero_mul]).symm

/-- The trigonometric-polynomial extension `entireTrigPolyExt φ J` is entire, $1$-periodic,
matches `((circleLift φ x : ℝ) : ℂ)` on $\mathbb{R}$, satisfies `IsRealOnCircleC`, belongs to
`MemStripAlg S` for all $S > 0$, and has `stripAvg` equal to `(circleAvg φ : ℂ)`. -/
theorem entireTrigPolyExt_props {φ : UnitAddCircle → ℝ} {J : ℕ}
    (hJ : ∀ θ : UnitAddCircle, ((φ θ : ℝ) : ℂ) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      fourierCoeff (Complex.ofReal ∘ φ) j * fourier j θ) :
    Differentiable ℂ (entireTrigPolyExt φ J) ∧
      Function.Periodic (entireTrigPolyExt φ J) 1 ∧
      (∀ x : ℝ, entireTrigPolyExt φ J (x : ℂ) = ((circleLift φ x : ℝ) : ℂ)) ∧
      IsRealOnCircleC (entireTrigPolyExt φ J) ∧
      (∀ {S : ℝ}, 0 < S → MemStripAlg S (entireTrigPolyExt φ J)) ∧
      stripAvg (entireTrigPolyExt φ J) = (circleAvg φ : ℂ) := by
  have hdiff : Differentiable ℂ (entireTrigPolyExt φ J) :=
    Differentiable.fun_sum fun j _ ↦ ((differentiable_id.const_mul _).cexp).const_mul _
  have hper : Function.Periodic (entireTrigPolyExt φ J) 1 := fun z ↦ by
    simp only [entireTrigPolyExt_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : 2 * Real.pi * Complex.I * (j : ℂ) * (z + 1) =
        2 * Real.pi * Complex.I * (j : ℂ) * z + (j : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hreal_val : ∀ x : ℝ, entireTrigPolyExt φ J (x : ℂ) = ((circleLift φ x : ℝ) : ℂ) := fun x ↦ by
    rw [entireTrigPolyExt_def, circleLift_def, hJ (x : UnitAddCircle)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fourier_coe_apply]; simp
  have hreal : IsRealOnCircleC (entireTrigPolyExt φ J) := fun x ↦ by
    rw [hreal_val x, Complex.ofReal_im]
  have hmem : ∀ {S : ℝ}, 0 < S → MemStripAlg S (entireTrigPolyExt φ J) := fun {_} _ ↦
    MemStripAlg.of_bound hper hdiff.differentiableOn
      (M := ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
        ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ * Real.exp (2 * Real.pi * _ * |(j : ℝ)|))
      fun z hz ↦ by
        rw [entireTrigPolyExt_def]
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦
          norm_mul_exp_twoPi_I_le _ j (mem_stripC_iff.mp hz).le)
  have havg : stripAvg (entireTrigPolyExt φ J) = (circleAvg φ : ℂ) := by
    rw [stripAvg_def]; simp_rw [hreal_val]; rw [intervalIntegral.integral_ofReal, circleAvg_def]
  exact ⟨hdiff, hper, hreal_val, hreal, hmem, havg⟩

private lemma entireGevreyExt_props_of_gevreySpace {γ Rφ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hR : 0 < Rφ) {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreySpace γ Rφ) :
    Differentiable ℂ (entireGevreyExt φ) ∧
      Function.Periodic (entireGevreyExt φ) 1 ∧
      (∀ x : ℝ, entireGevreyExt φ (x : ℂ) = ((circleLift φ x : ℝ) : ℂ)) ∧
      IsRealOnCircleC (entireGevreyExt φ) ∧
      (∀ {S : ℝ}, 0 < S → MemStripAlg S (entireGevreyExt φ)) ∧
      stripAvg (entireGevreyExt φ) = (circleAvg φ : ℂ) := by
  obtain ⟨hsm, -⟩ := mem_gevreySpace_iff.mp hφ
  have hcont : Continuous φ := continuous_circleLift_iff.mp hsm.continuous
  have hsum_all : ∀ {S : ℝ}, 0 ≤ S → Summable (fun j : ℤ ↦
      ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ * Real.exp (2 * Real.pi * S * |(j : ℝ)|)) :=
    fun hS ↦ summable_fourier_exp_of_gevreySpace hγ0 hγ1 hR hφ hS
  have hper : Function.Periodic (entireGevreyExt φ) 1 := fun z ↦ by
    simp only [entireGevreyExt_def]
    refine tsum_congr fun j ↦ ?_
    have heq : 2 * Real.pi * Complex.I * (j : ℂ) * (z + 1) =
        2 * Real.pi * Complex.I * (j : ℂ) * z + (j : ℂ) * (2 * Real.pi * Complex.I) := by ring
    rw [heq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hmem : ∀ {S : ℝ}, 0 < S → MemStripAlg S (entireGevreyExt φ) := by
    intro S hS
    have hsumS := hsum_all hS.le
    refine MemStripAlg.of_bound hper (fun z₀ hz₀ ↦ ?_)
      (M := ∑' j : ℤ, ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ *
        Real.exp (2 * Real.pi * S * |(j : ℝ)|))
      fun z hz ↦ ?_
    · let t : ℝ := (S - |z₀.im|) / 2
      have ht : 0 < t := by dsimp [t]; linarith [mem_stripC_iff.mp hz₀]
      have hball : Metric.ball z₀ t ⊆ stripC S :=
        ball_subset_stripC (by rw [mem_stripC_iff] at hz₀ ⊢; dsimp [t]; linarith)
      have hunif : TendstoUniformlyOn (fun s : Finset ℤ ↦ fun z : ℂ ↦
          ∑ j ∈ s, fourierCoeff (Complex.ofReal ∘ φ) j *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z))
          (entireGevreyExt φ) atTop (Metric.ball z₀ t) :=
        tendstoUniformlyOn_tsum hsumS fun j z hz ↦
          norm_mul_exp_twoPi_I_le _ j (mem_stripC_iff.mp (hball hz)).le
      have hdiff_ball : DifferentiableOn ℂ (entireGevreyExt φ) (Metric.ball z₀ t) :=
        hunif.tendstoLocallyUniformlyOn.differentiableOn
          (Filter.Eventually.of_forall fun s ↦ DifferentiableOn.fun_sum fun j _ ↦
            (((differentiable_id.const_mul _).cexp).const_mul _).differentiableOn)
          Metric.isOpen_ball
      exact (hdiff_ball.differentiableAt
        (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self ht))).differentiableWithinAt
    · have hpt : ∀ j : ℤ,
          ‖fourierCoeff (Complex.ofReal ∘ φ) j *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z)‖ ≤
            ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ * Real.exp (2 * Real.pi * S * |(j : ℝ)|) :=
        fun j ↦ norm_mul_exp_twoPi_I_le _ j (mem_stripC_iff.mp hz).le
      have hsum_z : Summable (fun j : ℤ ↦ fourierCoeff (Complex.ofReal ∘ φ) j *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * z)) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hpt hsumS)
      rw [entireGevreyExt_def]
      exact (norm_tsum_le_tsum_norm hsum_z.norm).trans (hsum_z.norm.tsum_le_tsum hpt hsumS)
  have hdiff : Differentiable ℂ (entireGevreyExt φ) := fun z₀ ↦
    (hmem (by positivity : 0 < |z₀.im| + 1)).differentiableAt (by simp [mem_stripC_iff])
  have hreal_val : ∀ x : ℝ, entireGevreyExt φ (x : ℂ) = ((circleLift φ x : ℝ) : ℂ) := fun x ↦ by
    have hsum0 : Summable (fourierCoeff (Complex.ofReal ∘ φ)) :=
      Summable.of_norm (by simpa using hsum_all le_rfl)
    let F : C(UnitAddCircle, ℂ) := ⟨Complex.ofReal ∘ φ, Complex.continuous_ofReal.comp hcont⟩
    have htsum := (has_pointwise_sum_fourier_series_of_summable (f := F) hsum0
      (x : UnitAddCircle)).tsum_eq
    rw [entireGevreyExt_def]
    refine Eq.trans (tsum_congr fun j ↦ ?_) htsum
    rw [smul_eq_mul, mul_comm, fourier_coe_apply]; simp [F, mul_comm]
  have hreal : IsRealOnCircleC (entireGevreyExt φ) := fun x ↦ by
    rw [hreal_val x, Complex.ofReal_im]
  have havg : stripAvg (entireGevreyExt φ) = (circleAvg φ : ℂ) := by
    rw [stripAvg_def]; simp_rw [hreal_val]; rw [intervalIntegral.integral_ofReal, circleAvg_def]
  exact ⟨hdiff, hper, hreal_val, hreal, hmem, havg⟩

private lemma entireGevreyExt_props {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) :
    Differentiable ℂ (entireGevreyExt φ) ∧
      Function.Periodic (entireGevreyExt φ) 1 ∧
      (∀ x : ℝ, entireGevreyExt φ (x : ℂ) = ((circleLift φ x : ℝ) : ℂ)) ∧
      IsRealOnCircleC (entireGevreyExt φ) ∧
      (∀ {S : ℝ}, 0 < S → MemStripAlg S (entireGevreyExt φ)) ∧
      stripAvg (entireGevreyExt φ) = (circleAvg φ : ℂ) := by
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · rw [gevreyClass_zero, mem_trigPolyClass_iff] at hφ
    obtain ⟨_, J, hJ⟩ := hφ
    rw [← entireTrigPolyExt_eq_entireGevreyExt hJ]
    exact entireTrigPolyExt_props hJ
  · rw [gevreyClass_of_pos hγ_pos, Set.mem_iUnion] at hφ
    obtain ⟨Rφ, hφ'⟩ := hφ
    simp only [Set.mem_iUnion, exists_prop] at hφ'
    exact entireGevreyExt_props_of_gevreySpace hγ_pos hγ1 hφ'.1 hφ'.2

/-- For $\varphi \in G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), `entireGevreyExt φ` is complex
differentiable on all of $\mathbb{C}$. -/
theorem differentiable_entireGevreyExt {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) :
    Differentiable ℂ (entireGevreyExt φ) :=
  (entireGevreyExt_props hγ0 hγ1 hφ).1

/-- For $\varphi \in G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), `entireGevreyExt φ` is
$1$-periodic on $\mathbb{C}$. -/
theorem periodic_entireGevreyExt {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) :
    Function.Periodic (entireGevreyExt φ) 1 :=
  (entireGevreyExt_props hγ0 hγ1 hφ).2.1

/-- For $\varphi \in G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), `entireGevreyExt φ` restricts on
$\mathbb{R}$ to `((circleLift φ x : ℝ) : ℂ)`. -/
theorem entireGevreyExt_ofReal {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) (x : ℝ) :
    entireGevreyExt φ (x : ℂ) = ((circleLift φ x : ℝ) : ℂ) :=
  (entireGevreyExt_props hγ0 hγ1 hφ).2.2.1 x

/-- For $\varphi \in G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), `entireGevreyExt φ` is
real-valued on $\mathbb{R}$. -/
theorem isRealOnCircleC_entireGevreyExt {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) :
    IsRealOnCircleC (entireGevreyExt φ) :=
  (entireGevreyExt_props hγ0 hγ1 hφ).2.2.2.1

/-- For $\varphi \in G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), `entireGevreyExt φ` belongs to
`MemStripAlg S` for every strip width $S > 0$. -/
theorem memStripAlg_entireGevreyExt {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) {S : ℝ} (hS : 0 < S) :
    MemStripAlg S (entireGevreyExt φ) :=
  (entireGevreyExt_props hγ0 hγ1 hφ).2.2.2.2.1 hS

/-- For $\varphi \in G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), the strip average of
`entireGevreyExt φ` equals `(circleAvg φ : ℂ)`. -/
theorem stripAvg_entireGevreyExt {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) :
    stripAvg (entireGevreyExt φ) = (circleAvg φ : ℂ) :=
  (entireGevreyExt_props hγ0 hγ1 hφ).2.2.2.2.2

private lemma abs_im_natCast_mul_le (N : ℕ) {s : ℝ} {z : ℂ} (hz : z ∈ stripC (4 * s)) :
    |((N : ℂ) * z).im| ≤ 4 * (N : ℝ) * s := by
  have h1 : ((N : ℂ) * z).im = (N : ℝ) * z.im := by simp [Complex.mul_im]
  rw [h1, abs_mul, Nat.abs_cast]
  exact (mul_le_mul_of_nonneg_left (mem_stripC_iff.mp hz).le (Nat.cast_nonneg N)).trans_eq
    (by ring)

/-- Rescaled perturbation strip estimate: for $\varphi \in
G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), there exist constants $F_0, F_1 > 0$ depending only on
$\gamma$ and $\varphi$ such that for all integers $N \ge 1$ and strip parameters $s > 0$ (in
particular $0 < s \le 1/8$), $\Phi_N(z) := \Phi(Nz)$ satisfies $\Phi_N \in \mathcal{A}_{4s}$,
reality on $\mathbb{R}$, $\langle \Phi_N \rangle = \langle \varphi \rangle$, agreement with
$\varphi(N \cdot)$ on $\mathbb{R}$, and
$|\Phi_N|_{4s} \le F_0 \exp\bigl(F_1 (Ns)^{1/(1-\gamma)}\bigr)$. -/
theorem rescaledForce_stripNorm_bound {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) :
    ∃ F₀ > 0, ∃ F₁ > 0, ∀ {N : ℕ}, 1 ≤ N → ∀ {s : ℝ}, 0 < s →
      let ΦN : ℂ → ℂ := fun z ↦ entireGevreyExt φ ((N : ℂ) * z)
      MemStripAlg (4 * s) ΦN ∧ IsRealOnCircleC ΦN ∧
        stripAvg ΦN = (circleAvg φ : ℂ) ∧
        (∀ x : ℝ, ΦN (x : ℂ) = ((circleLift (rescaledProfile φ N) x : ℝ) : ℂ)) ∧
        stripNorm (4 * s) ΦN ≤ F₀ * Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ))) := by
  have hcont : Continuous φ :=
    continuous_circleLift_iff.mp (contDiff_circleLift_of_mem_gevreyClass hφ).continuous
  have hdiff := differentiable_entireGevreyExt hγ0 hγ1 hφ
  have hper := periodic_entireGevreyExt hγ0 hγ1 hφ
  have hofReal := entireGevreyExt_ofReal hγ0 hγ1 hφ
  have hcommon : ∀ {N : ℕ}, 1 ≤ N → ∀ {s : ℝ}, 0 < s →
      let ΦN : ℂ → ℂ := fun z ↦ entireGevreyExt φ ((N : ℂ) * z)
      Function.Periodic ΦN 1 ∧ Differentiable ℂ ΦN ∧
        (∀ x : ℝ, ΦN (x : ℂ) = ((circleLift (rescaledProfile φ N) x : ℝ) : ℂ)) ∧
        IsRealOnCircleC ΦN ∧ stripAvg ΦN = (circleAvg φ : ℂ) := by
    intro N hN s _ ΦN
    have hperN : Function.Periodic ΦN 1 := fun z ↦ by
      dsimp only [ΦN]; rw [mul_add, mul_one]; simpa using hper.int_mul (N : ℤ) ((N : ℂ) * z)
    have hofRealN : ∀ x : ℝ, ΦN (x : ℂ) = ((circleLift (rescaledProfile φ N) x : ℝ) : ℂ) :=
      fun x ↦ by
        dsimp only [ΦN]
        have hcast : ((N : ℂ) * (x : ℂ)) = (((N : ℝ) * x : ℝ) : ℂ) := by push_cast; rfl
        rw [hcast, hofReal ((N : ℝ) * x), circleLift_rescaledProfile]
    have havgN : stripAvg ΦN = (circleAvg φ : ℂ) := by
      rw [stripAvg_def]; simp_rw [hofRealN]
      rw [intervalIntegral.integral_ofReal, ← circleAvg_def, circleAvg_rescaledProfile hcont hN]
    exact ⟨hperN, hdiff.comp (differentiable_id.const_mul (N : ℂ)), hofRealN,
      fun x ↦ by rw [hofRealN x, Complex.ofReal_im], havgN⟩
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · rw [gevreyClass_zero, mem_trigPolyClass_iff] at hφ
    obtain ⟨_, J, hJ⟩ := hφ
    set F₀ : ℝ := max 1 (∑ j ∈ Finset.Icc (-(J : ℤ)) J, ‖fourierCoeff (Complex.ofReal ∘ φ) j‖)
    set F₁ : ℝ := 8 * Real.pi * ((J : ℝ) + 1)
    refine ⟨F₀, lt_of_lt_of_le zero_lt_one (le_max_left _ _), F₁, by positivity,
      fun {N} hN {s} hs ↦ ?_⟩
    obtain ⟨hperN, hdiffN, hofRealN, hrealN, havgN⟩ := hcommon hN hs
    set B : ℝ := F₀ * Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - (0 : ℝ))))
    have hpt : ∀ z ∈ stripC (4 * s), ‖entireGevreyExt φ ((N : ℂ) * z)‖ ≤ B := by
      intro z hz
      rw [← entireTrigPolyExt_eq_entireGevreyExt hJ, entireTrigPolyExt_def]
      have him := abs_im_natCast_mul_le N hz
      have hterm : ∀ j ∈ Finset.Icc (-(J : ℤ)) J,
          ‖fourierCoeff (Complex.ofReal ∘ φ) j *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((N : ℂ) * z))‖ ≤
            ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ *
              Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - (0 : ℝ)))) := fun j hj ↦ by
        rw [Finset.mem_Icc] at hj
        have hj_le : |(j : ℝ)| ≤ (J : ℝ) + 1 := by
          have h1 : -((J : ℕ) : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj.1
          have h2 : (j : ℝ) ≤ ((J : ℕ) : ℝ) := by exact_mod_cast hj.2
          linarith [abs_le.mpr ⟨h1, h2⟩]
        refine (norm_mul_exp_twoPi_I_le _ j him).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (norm_nonneg _))
        rw [sub_zero, div_one, Real.rpow_one,
          show 2 * Real.pi * (4 * (N : ℝ) * s) * |(j : ℝ)| =
            8 * Real.pi * |(j : ℝ)| * ((N : ℝ) * s) by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hj_le (by positivity))
          (by positivity)
      calc
        ‖∑ j ∈ Finset.Icc (-(J : ℤ)) J, fourierCoeff (Complex.ofReal ∘ φ) j *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((N : ℂ) * z))‖
          ≤ ∑ j ∈ Finset.Icc (-(J : ℤ)) J, ‖fourierCoeff (Complex.ofReal ∘ φ) j‖ *
              Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - (0 : ℝ)))) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hterm)
        _ = (∑ j ∈ Finset.Icc (-(J : ℤ)) J, ‖fourierCoeff (Complex.ofReal ∘ φ) j‖) *
              Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - (0 : ℝ)))) := (Finset.sum_mul ..).symm
        _ ≤ B := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_nonneg _)
    exact ⟨MemStripAlg.of_bound hperN hdiffN.differentiableOn hpt,
      hrealN, havgN, hofRealN, stripNorm_le_of_forall_le (by positivity) hpt⟩
  · rw [gevreyClass_of_pos hγ_pos, Set.mem_iUnion] at hφ
    obtain ⟨Rφ, hφ'⟩ := hφ
    simp only [Set.mem_iUnion, exists_prop] at hφ'
    obtain ⟨Cφ, hC, aφ, ha, hdec⟩ := ultraAnalytic_fourier_decay hγ_pos hφ'.1 hφ'.2
    have hsum_half := summable_exp_neg_rpow hγ_pos hγ1 (half_pos ha)
    set S₀ : ℝ := ∑' j : ℤ, Real.exp (-(aφ / 2) * |(j : ℝ)| ^ (1 / γ))
    have hS₀_ge1 : 1 ≤ S₀ := by
      have h0 := hsum_half.le_tsum 0 (fun _ _ ↦ Real.exp_nonneg _)
      simpa [S₀, hγ_pos.ne'] using h0
    set F₀ : ℝ := Cφ * S₀
    set F₁ : ℝ := (1 - γ) * (2 * γ / aφ) ^ (γ / (1 - γ)) * (8 * Real.pi) ^ (1 / (1 - γ))
    have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
    refine ⟨F₀, mul_pos hC (lt_of_lt_of_le zero_lt_one hS₀_ge1), F₁, by positivity,
      fun {N} hN {s} hs ↦ ?_⟩
    obtain ⟨hperN, hdiffN, hofRealN, hrealN, havgN⟩ := hcommon hN hs
    set E : ℝ := Real.exp (F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)))
    set B : ℝ := F₀ * E
    have hpt : ∀ z ∈ stripC (4 * s), ‖entireGevreyExt φ ((N : ℂ) * z)‖ ≤ B := by
      intro z hz
      have him := abs_im_natCast_mul_le N hz
      have hopt : ∀ j : ℤ,
          2 * Real.pi * (4 * (N : ℝ) * s) * |(j : ℝ)| - (aφ / 2) * |(j : ℝ)| ^ (1 / γ) ≤
            F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)) := fun j ↦ by
        have hlin := linear_sub_rpow_le (c := 8 * Real.pi * ((N : ℝ) * s)) hγ_pos hγ1
          (by positivity) (half_pos ha) (abs_nonneg (j : ℝ))
        have hrew2 : (1 - γ) * (γ / (aφ / 2)) ^ (γ / (1 - γ)) *
            (8 * Real.pi * ((N : ℝ) * s)) ^ (1 / (1 - γ)) =
            F₁ * ((N : ℝ) * s) ^ (1 / (1 - γ)) := by
          dsimp only [F₁]
          rw [Real.mul_rpow (by positivity) (by positivity),
            show γ / (aφ / 2) = 2 * γ / aφ by ring]; ring
        linarith [hlin, hrew2,
          show 2 * Real.pi * (4 * (N : ℝ) * s) * |(j : ℝ)| =
            8 * Real.pi * ((N : ℝ) * s) * |(j : ℝ)| by ring]
      have hterm : ∀ j : ℤ,
          ‖fourierCoeff (Complex.ofReal ∘ φ) j *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((N : ℂ) * z))‖ ≤
            (Cφ * E) * Real.exp (-(aφ / 2) * |(j : ℝ)| ^ (1 / γ)) := fun j ↦ by
        calc
          ‖fourierCoeff (Complex.ofReal ∘ φ) j *
              Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((N : ℂ) * z))‖
            ≤ (Cφ * Real.exp (-aφ * |(j : ℝ)| ^ (1 / γ))) *
                Real.exp (2 * Real.pi * (4 * (N : ℝ) * s) * |(j : ℝ)|) :=
              (norm_mul_exp_twoPi_I_le _ j him).trans
                (mul_le_mul_of_nonneg_right (hdec j) (Real.exp_nonneg _))
          _ = Cφ * (Real.exp (2 * Real.pi * (4 * (N : ℝ) * s) * |(j : ℝ)| -
                (aφ / 2) * |(j : ℝ)| ^ (1 / γ)) *
                Real.exp (-(aφ / 2) * |(j : ℝ)| ^ (1 / γ))) := by
              rw [mul_assoc, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
          _ ≤ (Cφ * E) * Real.exp (-(aφ / 2) * |(j : ℝ)| ^ (1 / γ)) :=
              (mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (hopt j)) (Real.exp_nonneg _))
                hC.le).trans_eq (by ring)
      have hmaj := hsum_half.mul_left (Cφ * E)
      have hsum_z : Summable (fun j : ℤ ↦ fourierCoeff (Complex.ofReal ∘ φ) j *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((N : ℂ) * z))) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm hmaj)
      rw [entireGevreyExt_def]
      calc
        ‖∑' j : ℤ, fourierCoeff (Complex.ofReal ∘ φ) j *
            Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * ((N : ℂ) * z))‖
          ≤ ∑' j : ℤ, (Cφ * E) * Real.exp (-(aφ / 2) * |(j : ℝ)| ^ (1 / γ)) :=
            (norm_tsum_le_tsum_norm hsum_z.norm).trans (hsum_z.norm.tsum_le_tsum hterm hmaj)
        _ = B := by rw [tsum_mul_left]; dsimp only [B, F₀, S₀]; ring
    exact ⟨MemStripAlg.of_bound hperN hdiffN.differentiableOn hpt,
      hrealN, havgN, hofRealN, stripNorm_le_of_forall_le (by positivity) hpt⟩

/-! ### 3. Derivative rescaling, Gevrey finiteness, and asymptotic limits -/

private lemma iteratedCircleDeriv_rescaledProfile_coe {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) (N k : ℕ) (x : ℝ) :
    iteratedCircleDeriv k (rescaledProfile φ N) (x : UnitAddCircle) =
      (N : ℝ) ^ k * iteratedCircleDeriv k φ (N • (x : UnitAddCircle)) := by
  rw [iteratedCircleDeriv_coe]
  have hfn : circleLift (rescaledProfile φ N) = fun t ↦ circleLift φ ((N : ℝ) * t) := by
    ext t; exact circleLift_rescaledProfile φ N t
  rw [hfn, iteratedDeriv_comp_const_mul (hφ.of_le (WithTop.coe_le_coe.mpr le_top)) (N : ℝ)]
  dsimp only
  rw [← iteratedCircleDeriv_coe, ← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]

/-- Exact $C^0$ scaling identity:
$\|\partial^k (\varphi(N \cdot))\|_{C^0(\mathbb{T})} = N^k \|\partial^k \varphi\|_{C^0(\mathbb{T})}$
for $C^\infty$ $\varphi : \mathbb{T} \to \mathbb{R}$, integer $N \ge 1$, and $k \in \mathbb{N}$. -/
theorem c0CircleNorm_iteratedCircleDeriv_rescaledProfile {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    c0CircleNorm (iteratedCircleDeriv k (rescaledProfile φ N)) =
      (N : ℝ) ^ k * c0CircleNorm (iteratedCircleDeriv k φ) := by
  have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsurj : Function.Surjective (fun θ : UnitAddCircle ↦ N • θ) := fun ψ ↦ by
    obtain ⟨y, rfl⟩ := QuotientAddGroup.mk_surjective ψ
    refine ⟨((y / (N : ℝ) : ℝ) : UnitAddCircle), ?_⟩
    dsimp only; rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_div_cancel₀ y hN_ne]
  have hsm : iteratedCircleDeriv k (rescaledProfile φ N) =
      fun θ ↦ ((N : ℝ) ^ k • iteratedCircleDeriv k φ) (N • θ) := by
    ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
    exact iteratedCircleDeriv_rescaledProfile_coe hφ N k x
  have him : ((fun θ ↦ |((N : ℝ) ^ k • iteratedCircleDeriv k φ) (N • θ)|) '' Set.univ) =
      ((fun ψ ↦ |((N : ℝ) ^ k • iteratedCircleDeriv k φ) ψ|) '' Set.univ) := by
    ext r; constructor
    · rintro ⟨θ, -, rfl⟩; exact ⟨N • θ, Set.mem_univ _, rfl⟩
    · rintro ⟨ψ, -, rfl⟩; obtain ⟨θ, rfl⟩ := hsurj ψ; exact ⟨θ, Set.mem_univ _, rfl⟩
  rw [hsm]
  conv_lhs => rw [c0CircleNorm_def, him, ← c0CircleNorm_def]
  rw [c0CircleNorm_smul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg N) k)]

private lemma c0CircleNorm_iteratedCircleDeriv_rescaledProfile_le {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) (N k : ℕ) :
    c0CircleNorm (iteratedCircleDeriv k (rescaledProfile φ N)) ≤
      (N : ℝ) ^ k * c0CircleNorm (iteratedCircleDeriv k φ) := by
  by_cases hN : 1 ≤ N
  · exact (c0CircleNorm_iteratedCircleDeriv_rescaledProfile hφ hN k).le
  · have hN0 : N = 0 := by omega
    subst hN0
    cases k with
    | zero =>
      simp only [Nat.cast_zero, pow_zero, one_mul, iteratedCircleDeriv_zero]
      have hres : rescaledProfile φ 0 = fun _ ↦ φ 0 := by ext θ; simp [rescaledProfile_def]
      rw [hres]
      exact (c0CircleNorm_le_iff continuous_const).mpr fun _ ↦
        abs_le_c0CircleNorm (continuous_circleLift_iff.mp hφ.continuous) 0
    | succ k =>
      have hzero : iteratedCircleDeriv (k + 1) (rescaledProfile φ 0) = 0 := by
        ext θ; obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
        rw [iteratedCircleDeriv_rescaledProfile_coe hφ 0 (k + 1) x]; simp
      rw [hzero, c0CircleNorm_zero]; simp

/-- Exponential series domination for Gevrey weights: for $a \ge 1$ and $X \ge 0$,
$\sum_{k \ge 0} \frac{X^k}{(k!)^a} \le \exp(a X^{1/a})$. -/
theorem tsum_pow_div_factorial_rpow_le {a X : ℝ} (ha : 1 ≤ a) (hX : 0 ≤ X) :
    Summable (fun k : ℕ ↦ X ^ k / (k.factorial : ℝ) ^ a) ∧
      ∑' k : ℕ, X ^ k / (k.factorial : ℝ) ^ a ≤ Real.exp (a * X ^ (1 / a)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le zero_lt_one ha
  set y : ℝ := X ^ (1 / a)
  have hy_nn : 0 ≤ y := Real.rpow_nonneg hX _
  have hya : y ^ a = X := by
    dsimp only [y]; rw [← Real.rpow_mul hX, one_div_mul_cancel ha_pos.ne', Real.rpow_one]
  set E : ℝ := Real.exp y
  have hE_pos : 0 < E := Real.exp_pos y
  have hEa : E ^ (a - 1) * E = E ^ a := by
    calc E ^ (a - 1) * E = E ^ (a - 1) * E ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = E ^ a := by rw [← Real.rpow_add hE_pos, sub_add_cancel]
  let p : ℕ → ℝ := fun k ↦ y ^ k / (k.factorial : ℝ)
  have hp_has : HasSum p E := by
    simpa [p, E, Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) y
  have hp_nn : ∀ k : ℕ, 0 ≤ p k := fun k ↦ by positivity
  have hterm_eq : ∀ k : ℕ, X ^ k / (k.factorial : ℝ) ^ a = (p k) ^ a := fun k ↦ by
    dsimp only [p]
    rw [Real.div_rpow (pow_nonneg hy_nn k) (Nat.cast_nonneg _), ← Real.rpow_natCast y k,
      ← Real.rpow_mul hy_nn, mul_comm (k : ℝ) a, Real.rpow_mul hy_nn, Real.rpow_natCast, hya]
  have hp_le : ∀ k : ℕ, (p k) ^ a ≤ E ^ (a - 1) * p k := fun k ↦ by
    have hrpow : (p k / E) ^ a ≤ p k / E := by
      simpa using Real.rpow_le_rpow_of_exponent_ge' (div_nonneg (hp_nn k) hE_pos.le)
        ((div_le_one hE_pos).mpr (Real.pow_div_factorial_le_exp y hy_nn k)) zero_le_one ha
    rw [Real.div_rpow (hp_nn k) hE_pos.le,
      div_le_div_iff₀ (Real.rpow_pos_of_pos hE_pos a) hE_pos] at hrpow
    rw [← hEa] at hrpow
    exact le_of_mul_le_mul_right (by linarith) hE_pos
  have hmaj_sum : Summable (fun k : ℕ ↦ E ^ (a - 1) * p k) := hp_has.summable.mul_left _
  have hsum : Summable (fun k : ℕ ↦ X ^ k / (k.factorial : ℝ) ^ a) := by
    simp_rw [hterm_eq]
    exact Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (hp_nn k) a) hp_le hmaj_sum
  refine ⟨hsum, ?_⟩
  have hle_sum : ∑' k : ℕ, X ^ k / (k.factorial : ℝ) ^ a ≤ ∑' k : ℕ, E ^ (a - 1) * p k := by
    simp_rw [hterm_eq]
    exact (Summable.of_nonneg_of_le (fun k ↦ Real.rpow_nonneg (hp_nn k) a) hp_le
      hmaj_sum).tsum_le_tsum hp_le hmaj_sum
  refine hle_sum.trans_eq ?_
  rw [tsum_mul_left, hp_has.tsum_eq, hEa]
  dsimp only [E]
  rw [Real.rpow_def_of_pos (Real.exp_pos y), Real.log_exp, mul_comm]

private lemma summable_pow_div_factorial_rpow_of_pos {p X : ℝ} (hp : 0 < p) (hX : 0 ≤ X) :
    Summable (fun k : ℕ ↦ X ^ k / (k.factorial : ℝ) ^ p) := by
  let f : ℕ → ℝ := fun k ↦ X ^ k / (k.factorial : ℝ) ^ p
  have hf_nn : ∀ k : ℕ, 0 ≤ f k := fun k ↦ by positivity
  have htend : Tendsto (fun k : ℕ ↦ (k + 1 : ℝ) ^ p) atTop atTop :=
    (tendsto_rpow_atTop hp).comp
      ((tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).congr fun k ↦ by simp)
  refine summable_of_ratio_norm_eventually_le (r := (1 / 2 : ℝ)) (by norm_num) ?_
  filter_upwards [htend.eventually_ge_atTop (2 * X)] with k hk
  rw [Real.norm_of_nonneg (hf_nn (k + 1)), Real.norm_of_nonneg (hf_nn k)]
  have hfac_eq : ((k + 1).factorial : ℝ) ^ p = (k + 1 : ℝ) ^ p * (k.factorial : ℝ) ^ p := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.mul_rpow (by positivity) (Nat.cast_nonneg _)]
  have hk_pos : 0 < (k + 1 : ℝ) ^ p := Real.rpow_pos_of_pos (by positivity) p
  have hratio : X / (k + 1 : ℝ) ^ p ≤ 1 / 2 :=
    (div_le_div_iff₀ hk_pos zero_lt_two).mpr (by linarith)
  calc
    f (k + 1) = (X / (k + 1 : ℝ) ^ p) * f k := by
      dsimp only [f]; rw [pow_succ', hfac_eq]; ring
    _ ≤ (1 / 2) * f k := mul_le_mul_of_nonneg_right hratio (hf_nn k)

private lemma ofReal_iteratedDeriv {f : ℝ → ℝ} (hf : ContDiff ℝ (⊤ : ℕ∞) f) (k : ℕ) (x : ℝ) :
    ((iteratedDeriv k f x : ℝ) : ℂ) = iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x := by
  induction k generalizing f with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ', iteratedDeriv_succ', ih (by simpa using hf.iterate_deriv 1)]
    congr 1; ext t; exact ((hf.differentiable (by simp) t).hasDerivAt.ofReal_comp.deriv).symm

private lemma iteratedDeriv_cexp_const_mul (a : ℂ) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) x =
      a ^ k * Complex.exp (a * (x : ℂ)) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, show iteratedDeriv k (fun t : ℝ ↦ Complex.exp (a * (t : ℂ))) =
      fun t : ℝ ↦ a ^ k * Complex.exp (a * (t : ℂ)) from funext (ih)]
    have hlin : HasDerivAt (fun y : ℝ ↦ a * (y : ℂ)) a x := by
      simpa using (hasDerivAt_id x).ofReal_comp.const_mul a
    refine (((Complex.hasDerivAt_exp (a * (x : ℂ))).comp x hlin).const_mul (a ^ k)).congr_deriv
      ?_ |>.deriv
    rw [pow_succ']; ring

private lemma c0CircleNorm_iteratedCircleDeriv_le_of_trigPoly {φ : UnitAddCircle → ℝ} {J : ℕ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ))
    (hJ : ∀ θ : UnitAddCircle, ((φ θ : ℝ) : ℂ) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      fourierCoeff (Complex.ofReal ∘ φ) j * fourier j θ) (k : ℕ) :
    c0CircleNorm (iteratedCircleDeriv k φ) ≤
      (∑ j ∈ Finset.Icc (-(J : ℤ)) J, ‖fourierCoeff (Complex.ofReal ∘ φ) j‖) *
        (2 * Real.pi * (J : ℝ)) ^ k := by
  refine (c0CircleNorm_le_iff
    (continuous_iteratedCircleDeriv (hφ.of_le (WithTop.coe_le_coe.mpr le_top)))).mpr fun θ ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective θ
  rw [iteratedCircleDeriv_coe]
  have hfn : (fun t : ℝ ↦ ((circleLift φ t : ℝ) : ℂ)) = fun t : ℝ ↦
      ∑ j ∈ Finset.Icc (-(J : ℤ)) J, fourierCoeff (Complex.ofReal ∘ φ) j *
        Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ)) := by
    ext t; rw [circleLift_def, hJ (t : UnitAddCircle)]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [fourier_coe_apply]; simp
  have hder_c : ((iteratedDeriv k (circleLift φ) x : ℝ) : ℂ) =
      ∑ j ∈ Finset.Icc (-(J : ℤ)) J, fourierCoeff (Complex.ofReal ∘ φ) j *
        ((2 * Real.pi * Complex.I * (j : ℂ)) ^ k *
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ))) := by
    rw [ofReal_iteratedDeriv hφ k x, hfn, iteratedDeriv_fun_sum fun j _ ↦ ?_]
    · exact Finset.sum_congr rfl fun j _ ↦ by
        rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
    · have hcexp : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦
          Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) * (t : ℂ))) :=
        Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)
      exact (contDiff_const.mul hcexp).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
  rw [show |iteratedDeriv k (circleLift φ) x| = ‖((iteratedDeriv k (circleLift φ) x : ℝ) : ℂ)‖ by
    rw [Complex.norm_real, Real.norm_eq_abs], hder_c]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j hj ↦ ?_
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp,
    show (2 * Real.pi * Complex.I * (j : ℂ) * (x : ℂ)).re = 0 by
      simp [Complex.mul_re, Complex.mul_im], Real.exp_zero, mul_one]
  have hbase : ‖2 * Real.pi * Complex.I * (j : ℂ)‖ ≤ 2 * Real.pi * (J : ℝ) := by
    rw [norm_mul, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Complex.norm_I, mul_one, Complex.norm_intCast, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
    rw [Finset.mem_Icc] at hj
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩) (by positivity)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hbase k) (norm_nonneg _)

private lemma contDiff_circleLift_rescaledProfile {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) (N : ℕ) :
    ContDiff ℝ (⊤ : ℕ∞) (circleLift (rescaledProfile φ N)) := by
  have hfn : circleLift (rescaledProfile φ N) = fun t ↦ circleLift φ ((N : ℝ) * t) := by
    ext t; exact circleLift_rescaledProfile φ N t
  rw [hfn]
  exact hφ.comp (contDiff_const.mul contDiff_id)

private lemma gevreyNorm_rescaledProfile_le_of_coeff_bound {φ : UnitAddCircle → ℝ}
    (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) {s L M X q : ℝ}
    (hL : 0 < L) (hM : 0 ≤ M) (hX : 0 ≤ X) (hq : 0 < q) (N : ℕ)
    (hbd : ∀ k : ℕ, L ^ ((k : ℝ) * s) / (k.factorial : ℝ) ^ s *
      ((N : ℝ) ^ k * c0CircleNorm (iteratedCircleDeriv k φ)) ≤
        M * (X ^ k / (k.factorial : ℝ) ^ q)) :
    gevreyNorm s L (rescaledProfile φ N) ≤
      ENNReal.ofReal (M * ∑' k : ℕ, X ^ k / (k.factorial : ℝ) ^ q) := by
  rw [gevreyNorm_eq_tsum_c0CircleNorm s L (contDiff_circleLift_rescaledProfile hφ N)]
  have hw_nn : ∀ k : ℕ, 0 ≤ L ^ ((k : ℝ) * s) / (k.factorial : ℝ) ^ s := fun k ↦
    div_nonneg (Real.rpow_nonneg hL.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hterm : ∀ k : ℕ,
      ENNReal.ofReal (L ^ ((k : ℝ) * s) / (k.factorial : ℝ) ^ s) *
        ENNReal.ofReal (c0CircleNorm (iteratedCircleDeriv k (rescaledProfile φ N))) ≤
        ENNReal.ofReal (M * (X ^ k / (k.factorial : ℝ) ^ q)) := fun k ↦ by
    rw [← ENNReal.ofReal_mul (hw_nn k)]
    refine ENNReal.ofReal_le_ofReal ?_
    exact (mul_le_mul_of_nonneg_left (c0CircleNorm_iteratedCircleDeriv_rescaledProfile_le hφ N k)
      (hw_nn k)).trans (hbd k)
  calc
    ∑' k : ℕ, ENNReal.ofReal (L ^ ((k : ℝ) * s) / (k.factorial : ℝ) ^ s) *
        ENNReal.ofReal (c0CircleNorm (iteratedCircleDeriv k (rescaledProfile φ N)))
      ≤ ∑' k : ℕ, ENNReal.ofReal (M * (X ^ k / (k.factorial : ℝ) ^ q)) :=
        tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' k : ℕ, M * (X ^ k / (k.factorial : ℝ) ^ q)) :=
        (ENNReal.ofReal_tsum_of_nonneg
          (fun k ↦ mul_nonneg hM (div_nonneg (pow_nonneg hX k)
            (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
          ((summable_pow_div_factorial_rpow_of_pos hq hX).mul_left M)).symm
    _ = ENNReal.ofReal (M * ∑' k : ℕ, X ^ k / (k.factorial : ℝ) ^ q) := by rw [tsum_mul_left]

private lemma gevreyNorm_rescaledProfile_le_trigPoly {s L : ℝ} (hs : 0 < s) (hL : 0 < L)
    {φ : UnitAddCircle → ℝ} (hφ : ContDiff ℝ (⊤ : ℕ∞) (circleLift φ)) {J : ℕ}
    (hJ : ∀ θ : UnitAddCircle, ((φ θ : ℝ) : ℂ) = ∑ j ∈ Finset.Icc (-(J : ℤ)) J,
      fourierCoeff (Complex.ofReal ∘ φ) j * fourier j θ) (N : ℕ) :
    let F₀ : ℝ := ∑ j ∈ Finset.Icc (-(J : ℤ)) J, ‖fourierCoeff (Complex.ofReal ∘ φ) j‖
    let X : ℝ := 2 * Real.pi * (J : ℝ) * L ^ s * (N : ℝ)
    gevreyNorm s L (rescaledProfile φ N) ≤
      ENNReal.ofReal (F₀ * ∑' k : ℕ, X ^ k / (k.factorial : ℝ) ^ s) := by
  intro F₀ X
  refine gevreyNorm_rescaledProfile_le_of_coeff_bound hφ hL
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) (by positivity) hs N fun k ↦ ?_
  have hX_pow : L ^ ((k : ℝ) * s) * ((N : ℝ) ^ k * (F₀ * (2 * Real.pi * (J : ℝ)) ^ k)) =
      F₀ * X ^ k := by
    dsimp only [X]; rw [mul_comm (k : ℝ) s, Real.rpow_mul hL.le, Real.rpow_natCast]; ring
  calc
    L ^ ((k : ℝ) * s) / (k.factorial : ℝ) ^ s *
        ((N : ℝ) ^ k * c0CircleNorm (iteratedCircleDeriv k φ))
      ≤ L ^ ((k : ℝ) * s) / (k.factorial : ℝ) ^ s *
          ((N : ℝ) ^ k * (F₀ * (2 * Real.pi * (J : ℝ)) ^ k)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (c0CircleNorm_iteratedCircleDeriv_le_of_trigPoly hφ hJ k)
            (pow_nonneg (Nat.cast_nonneg N) k)) (by positivity)
    _ = F₀ * (X ^ k / (k.factorial : ℝ) ^ s) := by rw [div_mul_eq_mul_div, hX_pow, mul_div_assoc]

private lemma gevreyNorm_rescaledProfile_le_gevreySpace {γ Rφ s L : ℝ} (hγs : γ < s)
    (hR : 0 < Rφ) (hL : 0 < L) {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreySpace γ Rφ) (N : ℕ) :
    let M : ℝ := (gevreyNorm γ Rφ φ).toReal
    let X : ℝ := L ^ s * Rφ ^ (-γ) * (N : ℝ)
    gevreyNorm s L (rescaledProfile φ N) ≤
      ENNReal.ofReal (M * ∑' k : ℕ, X ^ k / (k.factorial : ℝ) ^ (s - γ)) := by
  obtain ⟨hsm, _⟩ := mem_gevreySpace_iff.mp hφ
  intro M X
  refine gevreyNorm_rescaledProfile_le_of_coeff_bound hsm hL ENNReal.toReal_nonneg (by positivity)
    (sub_pos.mpr hγs) N fun k ↦ ?_
  have hfac_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hfac_eq : (k.factorial : ℝ) ^ γ / (k.factorial : ℝ) ^ s =
      ((k.factorial : ℝ) ^ (s - γ))⁻¹ := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hfac_pos.le, ← Real.rpow_add hfac_pos,
      ← Real.rpow_neg hfac_pos.le]
    congr 1; ring
  have hpow_eq : L ^ ((k : ℝ) * s) * Rφ ^ (-((k : ℝ) * γ)) * (N : ℝ) ^ k = X ^ k := by
    dsimp only [X]
    rw [mul_comm (k : ℝ) s, Real.rpow_mul hL.le, Real.rpow_natCast,
      show -((k : ℝ) * γ) = (-γ) * (k : ℝ) by ring, Real.rpow_mul hR.le, Real.rpow_natCast]
    ring
  calc
    L ^ ((k : ℝ) * s) / (k.factorial : ℝ) ^ s *
        ((N : ℝ) ^ k * c0CircleNorm (iteratedCircleDeriv k φ))
      ≤ L ^ ((k : ℝ) * s) / (k.factorial : ℝ) ^ s *
          ((N : ℝ) ^ k * (M * Rφ ^ (-((k : ℝ) * γ)) * (k.factorial : ℝ) ^ γ)) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (c0CircleNorm_iteratedCircleDeriv_le_of_gevreySpace hR hφ k)
            (pow_nonneg (Nat.cast_nonneg N) k)) (by positivity)
    _ = M * ((L ^ ((k : ℝ) * s) * Rφ ^ (-((k : ℝ) * γ)) * (N : ℝ) ^ k) *
          ((k.factorial : ℝ) ^ γ / (k.factorial : ℝ) ^ s)) := by ring
    _ = M * (X ^ k / (k.factorial : ℝ) ^ (s - γ)) := by rw [hpow_eq, hfac_eq, div_eq_mul_inv]

/-- Finiteness of the Gevrey-$(s, L)$ norm of $\varphi(N \cdot)$ for every $s > 1$, $L > 0$,
$\varphi \in G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), and $N \in \mathbb{N}$. -/
theorem gevreyNorm_rescaledProfile_lt_top {γ s L : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hs : 1 < s)
    (hL : 0 < L) {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) (N : ℕ) :
    gevreyNorm s L (rescaledProfile φ N) < ⊤ := by
  have hsm := contDiff_circleLift_of_mem_gevreyClass hφ
  rcases hγ0.eq_or_lt with rfl | hγ_pos
  · rw [gevreyClass_zero, mem_trigPolyClass_iff] at hφ
    obtain ⟨_, J, hJ⟩ := hφ
    exact (gevreyNorm_rescaledProfile_le_trigPoly (zero_lt_one.trans hs) hL hsm hJ N).trans_lt
      ENNReal.ofReal_lt_top
  · rw [gevreyClass_of_pos hγ_pos, Set.mem_iUnion] at hφ
    obtain ⟨Rφ, hφ'⟩ := hφ
    simp only [Set.mem_iUnion, exists_prop] at hφ'
    exact (gevreyNorm_rescaledProfile_le_gevreySpace (hγ1.trans hs) hφ'.1 hL hφ'.2 N).trans_lt
      ENNReal.ofReal_lt_top

/-- Finiteness of the planar Gevrey-$(s, L)$ norm of the rescaled perturbation
$\tilde{f}_{\omega, \delta, \varphi, N} - \tilde{T}_\omega$ for $s > 1$, $L > 0$,
$\varphi \in G^\gamma(\mathbb{T})$ ($0 \le \gamma < 1$), $\delta \ge 0$, and $N \in \mathbb{N}$.
-/
theorem planarGevreyNorm_perturbedTwistLift_sub_lt_top {γ s L : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hs : 1 < s) (hL : 0 < L) {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ)
    (ω : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) (N : ℕ) :
    planarGevreyNorm s L (perturbedTwistLift ω δ φ N - integrableTwistLift ω) < ⊤ := by
  rw [planarGevreyNorm_perturbedTwistLift_sub ω hδ s L φ N]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
    (gevreyNorm_rescaledProfile_lt_top hγ0 hγ1 hs hL hφ N)

private lemma tendsto_exp_neg_rpow_add_rpow {τ κ C : ℝ} (hκ0 : 0 < κ) (hκτ : κ < τ)
    {Nseq : ℕ → ℕ} (hN : Tendsto Nseq atTop atTop) :
    Tendsto (fun m ↦ Real.exp (-((Nseq m : ℝ) ^ τ) + C * (Nseq m : ℝ) ^ κ)) atTop (𝓝 0) := by
  have hN_real : Tendsto (fun m ↦ (Nseq m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  have hpow : Tendsto (fun n : ℝ ↦ n ^ τ) atTop atTop := tendsto_rpow_atTop (hκ0.trans hκτ)
  have hrem : Tendsto (fun n : ℝ ↦ -1 + C * n ^ (-(τ - κ))) atTop (𝓝 (-1)) := by
    simpa using tendsto_const_nhds.add ((tendsto_rpow_neg_atTop (sub_pos.mpr hκτ)).const_mul C)
  have hev : (fun n : ℝ ↦ -(n ^ τ) + C * n ^ κ) =ᶠ[atTop]
      (fun n : ℝ ↦ n ^ τ * (-1 + C * n ^ (-(τ - κ)))) := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
    rw [mul_add, mul_neg_one, ← mul_assoc, mul_comm (n ^ τ) C, mul_assoc, ← Real.rpow_add hn_pos]
    congr 2; ring
  exact Real.tendsto_exp_atBot.comp
    (((hpow.atTop_mul_neg (by norm_num : (-1 : ℝ) < 0) hrem).congr' hev.symm).comp hN_real)

/-- Gevrey-$\alpha$ convergence: for $0 \le \gamma < 1$,
$\alpha - \gamma > 1$, $\tau_* > 1/(\alpha - \gamma)$, $L > 0$, $\varphi \in G^\gamma(\mathbb{T})$,
and any sequence $N_m \to \infty$, the perturbations have finite Gevrey-$(\alpha, L)$ norm for
every $m$ and converge to $0$ in both $\mathbb{R}_{\ge 0}^\infty$ and `.toReal`. -/
theorem weak_gevrey_norm_tendsto_zero {α γ τ_star L ω : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hαγ : 1 < α - γ) (hτ : 1 / (α - γ) < τ_star) (hL : 0 < L) {φ : UnitAddCircle → ℝ}
    (hφ : φ ∈ gevreyClass γ) {Nseq : ℕ → ℕ} (hN : Tendsto Nseq atTop atTop) :
    (∀ m : ℕ, planarGevreyNorm α L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) < ⊤) ∧
      Tendsto (fun m ↦ planarGevreyNorm α L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ (planarGevreyNorm α L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)).toReal) atTop (𝓝 0) := by
  have hα : 1 < α := by linarith
  have hfin : ∀ m : ℕ, planarGevreyNorm α L
      (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) < ⊤ := fun m ↦
    planarGevreyNorm_perturbedTwistLift_sub_lt_top hγ0 hγ1 hα hL hφ ω
      (deltaAmp_pos τ_star (Nseq m)).le (Nseq m)
  have hsm := contDiff_circleLift_of_mem_gevreyClass hφ
  have hgev_exp : ∃ M ≥ (0 : ℝ), ∃ A ≥ (0 : ℝ), ∀ N : ℕ,
      gevreyNorm α L (rescaledProfile φ N) ≤
        ENNReal.ofReal (M * Real.exp ((α - γ) * (A * (N : ℝ)) ^ (1 / (α - γ)))) := by
    rcases hγ0.eq_or_lt with rfl | hγ_pos
    · rw [gevreyClass_zero, mem_trigPolyClass_iff] at hφ
      obtain ⟨_, J, hJ⟩ := hφ
      set F₀ : ℝ := ∑ j ∈ Finset.Icc (-(J : ℤ)) J, ‖fourierCoeff (Complex.ofReal ∘ φ) j‖
      have hF₀_nn : 0 ≤ F₀ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
      refine ⟨F₀, hF₀_nn, 2 * Real.pi * (J : ℝ) * L ^ α, by positivity, fun N ↦ ?_⟩
      rw [sub_zero]
      exact (gevreyNorm_rescaledProfile_le_trigPoly (zero_lt_one.trans hα) hL hsm hJ N).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (tsum_pow_div_factorial_rpow_le hα.le (by positivity)).2 hF₀_nn))
    · rw [gevreyClass_of_pos hγ_pos, Set.mem_iUnion] at hφ
      obtain ⟨Rφ, hφ'⟩ := hφ
      simp only [Set.mem_iUnion, exists_prop] at hφ'
      obtain ⟨hR, hspace⟩ := hφ'
      refine ⟨(gevreyNorm γ Rφ φ).toReal, ENNReal.toReal_nonneg, L ^ α * Rφ ^ (-γ),
        by positivity, fun N ↦ ?_⟩
      exact (gevreyNorm_rescaledProfile_le_gevreySpace (hγ1.trans hα) hR hL hspace N).trans
        (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
          (tsum_pow_div_factorial_rpow_le hαγ.le (by positivity)).2 ENNReal.toReal_nonneg))
  obtain ⟨M, _, A, hA, hgev_le⟩ := hgev_exp
  set C : ℝ := (α - γ) * A ^ (1 / (α - γ))
  have hm_bd : ∀ m : ℕ,
      planarGevreyNorm α L
          (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) ≤
        ENNReal.ofReal (M * Real.exp (-((Nseq m : ℝ) ^ τ_star) +
          C * (Nseq m : ℝ) ^ (1 / (α - γ)))) := fun m ↦ by
    set N := Nseq m
    rw [perturbedTwistLiftSeq_def,
      planarGevreyNorm_perturbedTwistLift_sub ω (deltaAmp_pos τ_star N).le α L φ N]
    refine (mul_le_mul_right (hgev_le N) _).trans ?_
    rw [← ENNReal.ofReal_mul (deltaAmp_pos τ_star N).le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [deltaAmp_def, Real.mul_rpow hA (Nat.cast_nonneg N), mul_left_comm, ← Real.exp_add]
    exact le_of_eq (by dsimp only [C]; congr 2; ring)
  have ht_real : Tendsto (fun m ↦ M * Real.exp (-((Nseq m : ℝ) ^ τ_star) +
      C * (Nseq m : ℝ) ^ (1 / (α - γ)))) atTop (𝓝 0) := by
    simpa using (tendsto_exp_neg_rpow_add_rpow (C := C)
      (one_div_pos.mpr (zero_lt_one.trans hαγ)) hτ hN).const_mul M
  exact ⟨hfin,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.tendsto_ofReal ht_real) (fun _ ↦ bot_le) hm_bd,
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_real
      (fun _ ↦ ENNReal.toReal_nonneg) fun m ↦
        ENNReal.toReal_le_of_le_ofReal (by positivity) (hm_bd m)⟩

/-- Every continuous, nonzero, zero-average function $\varphi : \mathbb{T} \to \mathbb{R}$ has a
nonzero Fourier mode $\widehat{\varphi}(j_*) \ne 0$ for some $j_* \in \mathbb{Z} \setminus \{0\}$.
-/
theorem exists_ne_zero_fourierCoeff_ne_zero {φ : UnitAddCircle → ℝ} (hφ : Continuous φ)
    (hne : φ ≠ 0) (havg : circleAvg φ = 0) :
    ∃ j : ℤ, j ≠ 0 ∧ fourierCoeff (Complex.ofReal ∘ φ) j ≠ 0 := by
  by_contra h
  push Not at h
  have hall : ∀ j : ℤ, fourierCoeff (Complex.ofReal ∘ φ) j = 0 := fun j ↦ by
    by_cases hj : j = 0
    · subst hj; rw [fourierCoeff_zero_eq_circleAvg, havg, Complex.ofReal_zero]
    · exact h j hj
  let F : C(UnitAddCircle, ℂ) := ⟨Complex.ofReal ∘ φ, Complex.continuous_ofReal.comp hφ⟩
  have hF0 : F = 0 := ContinuousMap.eq_zero_of_forall_fourierCoeff_eq_zero F hall
  apply hne
  ext θ
  simpa [F] using congrArg (fun f : C(UnitAddCircle, ℂ) ↦ f θ) hF0

/-- Elementary factorial upper bound: for every integer $k \ge 1$,
$\log(k!) \le k \log k - k + 1 + \log k$. -/
theorem log_factorial_le {k : ℕ} (hk : 1 ≤ k) :
    Real.log (k.factorial : ℝ) ≤ (k : ℝ) * Real.log (k : ℝ) - (k : ℝ) + 1 + Real.log (k : ℝ) := by
  induction k, hk using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
    have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hfac_pos : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hlog_step : 1 / ((k : ℝ) + 1) ≤ Real.log ((k : ℝ) + 1) - Real.log (k : ℝ) := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
      rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
      have hdiv : (k : ℝ) / ((k : ℝ) + 1) - 1 = -(1 / ((k : ℝ) + 1)) := by
        field_simp [hk1_pos.ne']; ring
      linarith
    have hmul : 1 ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
      calc
        1 = ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) := by field_simp [hk1_pos.ne']
        _ ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hlog_step hk1_pos.le
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      Real.log_mul hk1_pos.ne' hfac_pos.ne']
    linarith

private lemma tendsto_log_div_rpow_atTop {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℝ ↦ Real.log n / n ^ p) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using (tendsto_rpow_neg_atTop (half_pos hp)).const_mul (2 / p)) ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
    exact div_nonneg (Real.log_nonneg hn) (Real.rpow_nonneg (zero_le_one.trans hn) _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hn_pos (p / 2))
    rw [Real.log_rpow hn_pos] at h1
    have hlog_le : Real.log n ≤ (2 / p) * n ^ (p / 2) := by
      rw [show Real.log n = (2 / p) * ((p / 2) * Real.log n) by field_simp [hp.ne']]
      exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc
      Real.log n / n ^ p ≤ ((2 / p) * n ^ (p / 2)) / n ^ p :=
          div_le_div_of_nonneg_right hlog_le (Real.rpow_nonneg hn_pos.le _)
      _ = (2 / p) * n ^ (-(p / 2)) := by
          rw [mul_div_assoc, ← Real.rpow_sub hn_pos]; congr 2; ring

/-- Gevrey-$(\alpha - \varepsilon)$ divergence: for
$\alpha > 1$, $0 < \varepsilon < \min\{1, \alpha - 1\}$, $0 \le \gamma < \varepsilon / \alpha$,
$\tau_* < 1 / (\alpha - \varepsilon)$, $L > 0$, nonzero zero-average $\varphi \in
G^\gamma(\mathbb{T})$, and $N_m \to \infty$, the perturbations have finite Gevrey-$(\alpha -
\varepsilon, L)$ norm for every $m$ and diverge to $+\infty$ in both `.toReal` and
$\mathbb{R}_{\ge 0}^\infty$. -/
theorem strong_gevrey_norm_tendsto_top {α ε γ τ_star L ω : ℝ} (hα : 1 < α) (hε0 : 0 < ε)
    (hε_lt : ε < min 1 (α - 1)) (hγ0 : 0 ≤ γ) (hγ_lt : γ < ε / α)
    (hτ : τ_star < 1 / (α - ε)) (hL : 0 < L) {φ : UnitAddCircle → ℝ}
    (hφ : φ ∈ gevreyClass γ) (hne : φ ≠ 0) (havg : circleAvg φ = 0)
    {Nseq : ℕ → ℕ} (hN : Tendsto Nseq atTop atTop) :
    (∀ m : ℕ, planarGevreyNorm (α - ε) L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) < ⊤) ∧
      Tendsto (fun m ↦ (planarGevreyNorm (α - ε) L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)).toReal)
        atTop atTop ∧
      Tendsto (fun m ↦ planarGevreyNorm (α - ε) L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω))
        atTop (𝓝 ⊤) := by
  have hε1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hα_sub : 1 < α - ε := by linarith [lt_of_lt_of_le hε_lt (min_le_right _ _)]
  have hγ1 : γ < 1 := lt_trans hγ_lt ((div_lt_self hε0 hα).trans hε1)
  have hfin : ∀ m : ℕ, planarGevreyNorm (α - ε) L
      (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) < ⊤ := fun m ↦
    planarGevreyNorm_perturbedTwistLift_sub_lt_top hγ0 hγ1 hα_sub hL hφ ω
      (deltaAmp_pos τ_star (Nseq m)).le (Nseq m)
  have hsm := contDiff_circleLift_of_mem_gevreyClass hφ
  obtain ⟨j_star, hj_ne, hj_fc⟩ := exists_ne_zero_fourierCoeff_ne_zero
    (continuous_circleLift_iff.mp hsm.continuous) hne havg
  set c_star : ℝ := ‖fourierCoeff (Complex.ofReal ∘ φ) j_star‖
  have hc_pos : 0 < c_star := norm_pos_iff.mpr hj_fc
  set α_minus : ℝ := α - ε
  have hα_minus_pos : 0 < α_minus := zero_lt_one.trans hα_sub
  set C₀ : ℝ := 2 * Real.pi * |(j_star : ℝ)| * L ^ α_minus
  have hj_abs_pos : 0 < |(j_star : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hj_ne)
  have hC₀_pos : 0 < C₀ := by positivity
  have hN_real : Tendsto (fun m ↦ (Nseq m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hN
  set κ_minus : ℝ := 1 / α_minus
  have hκ_pos : 0 < κ_minus := one_div_pos.mpr hα_minus_pos
  have hX_tend : Tendsto (fun m ↦ (C₀ * (Nseq m : ℝ)) ^ κ_minus) atTop atTop :=
    (tendsto_rpow_atTop hκ_pos).comp (hN_real.const_mul_atTop hC₀_pos)
  set τ_pos : ℝ := max 0 τ_star
  have hτ_pos_lt : τ_pos < κ_minus := max_lt hκ_pos hτ
  have hcoeff_pos : 0 < α_minus * C₀ ^ κ_minus :=
    mul_pos hα_minus_pos (Real.rpow_pos_of_pos hC₀_pos _)
  have hτ_div : Tendsto (fun n : ℝ ↦ n ^ τ_pos / n ^ κ_minus) atTop (𝓝 0) := by
    refine (tendsto_rpow_neg_atTop (sub_pos.mpr hτ_pos_lt)).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
    have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one hn
    rw [div_eq_mul_inv, ← Real.rpow_neg hn_pos.le, ← Real.rpow_add hn_pos]; congr 1; ring
  let D : ℝ := α_minus * (2 + Real.log (C₀ ^ κ_minus)) - Real.log c_star
  let E_lb : ℝ → ℝ := fun n ↦ α_minus * C₀ ^ κ_minus * n ^ κ_minus - n ^ τ_pos - Real.log n - D
  have hrate : Tendsto E_lb atTop atTop := by
    have hconst_tend : Tendsto (fun n : ℝ ↦ α_minus * C₀ ^ κ_minus -
        n ^ τ_pos / n ^ κ_minus - Real.log n / n ^ κ_minus - D / n ^ κ_minus)
        atTop (𝓝 (α_minus * C₀ ^ κ_minus)) := by
      simpa using (((tendsto_const_nhds.sub hτ_div).sub (tendsto_log_div_rpow_atTop hκ_pos)).sub
        (tendsto_const_nhds.div_atTop (tendsto_rpow_atTop hκ_pos)))
    refine ((tendsto_rpow_atTop hκ_pos).atTop_mul_pos hcoeff_pos hconst_tend).congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with n hn
    have hNκ_ne : (n ^ κ_minus) ≠ 0 := (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one hn) _).ne'
    dsimp only [E_lb]; field_simp [hNκ_ne]
  have hev_lb : ∀ᶠ m : ℕ in atTop,
      Real.exp (E_lb (Nseq m : ℝ)) ≤ (planarGevreyNorm α_minus L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)).toReal := by
    filter_upwards [hN.eventually_ge_atTop 1, hX_tend.eventually_ge_atTop 2] with m hmN hmX
    set N := Nseq m
    set B : ℝ := C₀ * (N : ℝ)
    set X : ℝ := B ^ κ_minus
    set k : ℕ := ⌊X⌋₊
    have hN_ge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hmN
    have hB_pos : 0 < B := mul_pos hC₀_pos (by linarith)
    have hX_pos : 0 < X := by linarith
    have hk_ge1 : 1 ≤ k := Nat.le_floor (by norm_num; linarith)
    have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk_ge1
    have hk_le : (k : ℝ) ≤ X := Nat.floor_le hX_pos.le
    have hk_gt : X - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one X]
    have hterm_ge : ENNReal.ofReal (c_star * Real.exp (-((N : ℝ) ^ τ_star)) *
        (B ^ k / (k.factorial : ℝ) ^ α_minus)) ≤
        planarGevreyNorm α_minus L
          (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) := by
      rw [perturbedTwistLiftSeq_def,
        planarGevreyNorm_perturbedTwistLift_sub ω (deltaAmp_pos τ_star N).le α_minus L φ N,
        gevreyNorm_eq_tsum_c0CircleNorm α_minus L (contDiff_circleLift_rescaledProfile hsm N)]
      have hk_term := le_tsum (fun r : ℕ ↦
        ENNReal.ofReal (L ^ ((r : ℝ) * α_minus) / (r.factorial : ℝ) ^ α_minus) *
          ENNReal.ofReal (c0CircleNorm (iteratedCircleDeriv r (rescaledProfile φ N)))) k
      refine le_trans ?_ (mul_le_mul_right hk_term (ENNReal.ofReal (deltaAmp τ_star N)))
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (deltaAmp_pos τ_star N).le]
      refine ENNReal.ofReal_le_ofReal ?_
      have hc0 := c0CircleNorm_iteratedCircleDeriv_rescaledProfile hsm hmN k
      have hibp := norm_fourierCoeff_le_c0CircleNorm_iteratedCircleDeriv hsm hj_ne k
      have hc0_lb : c_star * (N : ℝ) ^ k * (2 * Real.pi * |(j_star : ℝ)|) ^ k ≤
          c0CircleNorm (iteratedCircleDeriv k (rescaledProfile φ N)) := by
        rw [hc0]; nlinarith [pow_nonneg (Nat.cast_nonneg (α := ℝ) N) k]
      have hpow_eq : L ^ ((k : ℝ) * α_minus) * ((N : ℝ) ^ k * (2 * Real.pi * |(j_star : ℝ)|) ^ k) =
          B ^ k := by
        dsimp only [B, C₀]; rw [mul_comm (k : ℝ) α_minus, Real.rpow_mul hL.le, Real.rpow_natCast]
        ring
      rw [deltaAmp_def]
      calc
        c_star * Real.exp (-((N : ℝ) ^ τ_star)) * (B ^ k / (k.factorial : ℝ) ^ α_minus)
          = Real.exp (-((N : ℝ) ^ τ_star)) *
              (L ^ ((k : ℝ) * α_minus) / (k.factorial : ℝ) ^ α_minus *
                (c_star * (N : ℝ) ^ k * (2 * Real.pi * |(j_star : ℝ)|) ^ k)) := by
            rw [← hpow_eq]; ring
        _ ≤ Real.exp (-((N : ℝ) ^ τ_star)) *
              (L ^ ((k : ℝ) * α_minus) / (k.factorial : ℝ) ^ α_minus *
                c0CircleNorm (iteratedCircleDeriv k (rescaledProfile φ N))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc0_lb (by positivity))
              (Real.exp_nonneg _)
    have hreal_ge : c_star * Real.exp (-((N : ℝ) ^ τ_star)) *
        (B ^ k / (k.factorial : ℝ) ^ α_minus) ≤
        (planarGevreyNorm α_minus L
          (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)).toReal := by
      simpa [ENNReal.toReal_ofReal (by positivity :
        0 ≤ c_star * Real.exp (-((N : ℝ) ^ τ_star)) * (B ^ k / (k.factorial : ℝ) ^ α_minus))]
        using ENNReal.toReal_mono (hfin m).ne hterm_ge
    have hfac_pos : 0 < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hval_pos : 0 < c_star * Real.exp (-((N : ℝ) ^ τ_star)) *
        (B ^ k / (k.factorial : ℝ) ^ α_minus) := by positivity
    have hlogB : Real.log B = α_minus * Real.log X := by
      dsimp only [X, κ_minus]; rw [Real.log_rpow hB_pos]; field_simp [hα_minus_pos.ne']
    have hlog_fac := log_factorial_le hk_ge1
    have hlog_ratio : α_minus * X - α_minus * (2 + Real.log X) ≤
        Real.log (B ^ k / (k.factorial : ℝ) ^ α_minus) := by
      rw [Real.log_div (pow_pos hB_pos k).ne' (Real.rpow_pos_of_pos hfac_pos _).ne',
        Real.log_pow, Real.log_rpow hfac_pos, hlogB]
      have hlog_k_le : Real.log (k : ℝ) ≤ Real.log X := Real.log_le_log hk_pos hk_le
      have hk_log : (k : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) * Real.log X :=
        mul_le_mul_of_nonneg_left hlog_k_le hk_pos.le
      have hinner : X - (2 + Real.log X) ≤ (k : ℝ) * Real.log X - Real.log (k.factorial : ℝ) := by
        linarith
      calc
        α_minus * X - α_minus * (2 + Real.log X)
          = α_minus * (X - (2 + Real.log X)) := by ring
        _ ≤ α_minus * ((k : ℝ) * Real.log X - Real.log (k.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hinner hα_minus_pos.le
        _ = (k : ℝ) * (α_minus * Real.log X) - α_minus * Real.log (k.factorial : ℝ) := by ring
    have hτ_le : (N : ℝ) ^ τ_star ≤ (N : ℝ) ^ τ_pos :=
      Real.rpow_le_rpow_of_exponent_le hN_ge1 (le_max_right _ _)
    have hX_eq : X = C₀ ^ κ_minus * (N : ℝ) ^ κ_minus :=
      Real.mul_rpow hC₀_pos.le (by positivity)
    have hlog_X : Real.log X = Real.log (C₀ ^ κ_minus) + κ_minus * Real.log (N : ℝ) := by
      rw [hX_eq, Real.log_mul (Real.rpow_pos_of_pos hC₀_pos _).ne'
        (Real.rpow_pos_of_pos (by positivity) _).ne']
      congr 1
      exact Real.log_rpow (by positivity : (0 : ℝ) < (N : ℝ)) κ_minus
    have hακ : α_minus * κ_minus = 1 := mul_one_div_cancel hα_minus_pos.ne'
    have hexp_eq : Real.log (c_star * Real.exp (-((N : ℝ) ^ τ_star)) *
        (B ^ k / (k.factorial : ℝ) ^ α_minus)) =
        Real.log c_star - (N : ℝ) ^ τ_star + Real.log (B ^ k / (k.factorial : ℝ) ^ α_minus) := by
      rw [Real.log_mul (mul_pos hc_pos (Real.exp_pos _)).ne' (by positivity),
        Real.log_mul hc_pos.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hpow_le_log : E_lb (N : ℝ) ≤
        Real.log (c_star * Real.exp (-((N : ℝ) ^ τ_star)) *
          (B ^ k / (k.factorial : ℝ) ^ α_minus)) := by
      have hE_rew : E_lb (N : ℝ) =
          α_minus * X - (N : ℝ) ^ τ_pos - α_minus * (2 + Real.log X) + Real.log c_star := by
        conv_rhs => rw [hlog_X, hX_eq]
        dsimp only [E_lb, D]
        calc
          α_minus * C₀ ^ κ_minus * (N : ℝ) ^ κ_minus - (N : ℝ) ^ τ_pos - Real.log (N : ℝ) -
              (α_minus * (2 + Real.log (C₀ ^ κ_minus)) - Real.log c_star)
            = α_minus * (C₀ ^ κ_minus * (N : ℝ) ^ κ_minus) - (N : ℝ) ^ τ_pos -
                α_minus * (2 + Real.log (C₀ ^ κ_minus)) - (α_minus * κ_minus) * Real.log (N : ℝ) +
                Real.log c_star := by rw [hακ, one_mul]; ring
          _ = α_minus * (C₀ ^ κ_minus * (N : ℝ) ^ κ_minus) - (N : ℝ) ^ τ_pos -
                α_minus * (2 + (Real.log (C₀ ^ κ_minus) + κ_minus * Real.log (N : ℝ))) +
                Real.log c_star := by ring
      rw [hE_rew, hexp_eq]
      linarith [hlog_ratio, hτ_le]
    have hexp_le := Real.exp_le_exp.mpr hpow_le_log
    rw [Real.exp_log hval_pos] at hexp_le
    exact hexp_le.trans hreal_ge
  have ht_real : Tendsto (fun m ↦ (planarGevreyNorm α_minus L
      (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)).toReal) atTop atTop :=
    tendsto_atTop_mono' atTop hev_lb ((Real.tendsto_exp_atTop.comp hrate).comp hN_real)
  exact ⟨hfin, ht_real, tendsto_nhds_top_mono (ENNReal.tendsto_ofReal_nhds_top.mpr ht_real)
    (Filter.Eventually.of_forall fun _ ↦ ENNReal.ofReal_toReal_le)⟩

/-- Combined Gevrey-norm asymptotic dichotomy (Subsection 4.4): under the standing hypotheses
$\alpha > 1$, $0 < \varepsilon < \min\{1, \alpha - 1\}$, $0 \le \gamma < \varepsilon / \alpha$,
$1 / (\alpha - \gamma) < \tau_* < 1 / (\alpha - \varepsilon)$, nonzero zero-average
$\varphi \in G^\gamma(\mathbb{T})$, fixed $L > 0$, and $N_m \to \infty$, the perturbations have
finite Gevrey norms for all $m$ in both orders $\alpha$ and $\alpha - \varepsilon$, converge to
$0$ in Gevrey-$\alpha$, and diverge to $+\infty$ in Gevrey-$(\alpha - \varepsilon)$. -/
theorem gevrey_norm_asymptotics {α ε γ τ_star L ω : ℝ} (hα : 1 < α) (hε0 : 0 < ε)
    (hε_lt : ε < min 1 (α - 1)) (hγ0 : 0 ≤ γ) (hγ_lt : γ < ε / α)
    (hτ_lo : 1 / (α - γ) < τ_star) (hτ_hi : τ_star < 1 / (α - ε)) (hL : 0 < L)
    {φ : UnitAddCircle → ℝ} (hφ : φ ∈ gevreyClass γ) (hne : φ ≠ 0) (havg : circleAvg φ = 0)
    {Nseq : ℕ → ℕ} (hN : Tendsto Nseq atTop atTop) :
    (∀ m : ℕ, planarGevreyNorm α L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) < ⊤) ∧
      Tendsto (fun m ↦ planarGevreyNorm α L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)) atTop (𝓝 0) ∧
      Tendsto (fun m ↦ (planarGevreyNorm α L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)).toReal) atTop (𝓝 0) ∧
      (∀ m : ℕ, planarGevreyNorm (α - ε) L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω) < ⊤) ∧
      Tendsto (fun m ↦ (planarGevreyNorm (α - ε) L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)).toReal)
        atTop atTop ∧
      Tendsto (fun m ↦ planarGevreyNorm (α - ε) L
        (perturbedTwistLiftSeq ω τ_star φ Nseq m - integrableTwistLift ω)) atTop (𝓝 ⊤) := by
  have hε1 : ε < 1 := lt_of_lt_of_le hε_lt (min_le_left _ _)
  have hε_sub : ε < α - 1 := lt_of_lt_of_le hε_lt (min_le_right _ _)
  have hγ_ε : γ < ε := lt_trans hγ_lt (div_lt_self hε0 hα)
  have hγ1 : γ < 1 := lt_trans hγ_ε hε1
  have hαγ : 1 < α - γ := by linarith
  have hw := weak_gevrey_norm_tendsto_zero (ω := ω) hγ0 hγ1 hαγ hτ_lo hL hφ hN
  have hs := strong_gevrey_norm_tendsto_top (ω := ω) hα hε0 hε_lt hγ0 hγ_lt hτ_hi hL hφ
    hne havg hN
  exact ⟨hw.1, hw.2.1, hw.2.2, hs.1, hs.2.1, hs.2.2⟩

end Papers.arxiv_2608_05239
