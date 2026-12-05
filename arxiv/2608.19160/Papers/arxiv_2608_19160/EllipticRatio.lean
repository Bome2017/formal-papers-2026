module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michel Planat, Patrick Solé, "Second-Level
   Concavity of the Riemann Ξ Kernel", arXiv:2608.19160, https://arxiv.org/abs/2608.19160.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_19160.Defs
public import Papers.arxiv_2608_19160.EllipticConcavity
public import Papers.arxiv_2608_19160.JacobiOrbit

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Papers.arxiv_2608_19160.IntervalCert

/-!
# Kernel Factorization, Sharp Elliptic Ratio, and Invariant Wedge

Building on `Papers.«arxiv-2608.19160».JacobiOrbit` and
`Papers.«arxiv-2608.19160».EllipticConcavity` (both publicly re-exported here), this module
establishes:

- Kernel factorization expressing $\Phi(L/4)$ in terms of $A(L)$, $U(L)$, and $a(L)$.
- The elliptic ratio $R(L) = U(L)/(1 - a(L)^2)$ and logarithmic slope $\kappa(L) = R'(L)/R(L)$.
- The sharp elliptic ratio theorem: $R(L) \ge R_* = \Gamma(1/4)^8 / (64\pi^4) > 4.7$ for $L \ge 0$,
  with equality only at $L = 0$ and $R'(L) > 0$ for $L > 0$.
- Strict decrease of $R(L)/A(L)$ for $L > 0$ and the invariant wedge
  $0 < \kappa(L) < a(L) < 1$ and $R_* \le R(L)$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology

/-! ### 1. Kernel Factorization and Elliptic Ratio Variables -/

/-- Kernel factorization in Jacobi phase-space coordinates:
$$\Phi(L / 4) = \frac{A(L)^{1/4}}{8 \pi^{1/4}} \left(U(L) + \frac{3}{2}(a(L)^2 - 1)\right).$$ -/
theorem riemannThetaKernel_eq_AU (L : ℝ) :
    riemannThetaKernel (L / 4) =
      (orbitA_big L) ^ ((1 : ℝ) / 4) / (8 * Real.pi ^ ((1 : ℝ) / 4)) *
        (orbitU L + (3 / 2 : ℝ) * (orbitA L ^ 2 - 1)) := by
  have hx : 0 < Real.exp L := Real.exp_pos L
  have hY : 0 < Real.jacobiTheta₃ (Real.exp L) := Real.jacobiTheta₃_pos hx
  have h4 : 4 * (L / 4) = L := by ring
  have hpowA : (orbitA_big L) ^ ((1 : ℝ) / 4) =
      Real.pi ^ ((1 : ℝ) / 4) * (Real.exp L) ^ ((1 : ℝ) / 4) * Real.jacobiTheta₃ (Real.exp L) := by
    rw [orbitA_big_def, orbitY_def, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow Real.pi_pos.le hx.le,
      ← Real.rpow_natCast (Real.jacobiTheta₃ (Real.exp L)) 4, ← Real.rpow_mul hY.le]
    norm_num
  have h54 : (Real.exp L) ^ ((5 : ℝ) / 4) = (Real.exp L) ^ ((1 : ℝ) / 4) * Real.exp L := by
    rw [show (5 : ℝ) / 4 = (1 : ℝ) / 4 + 1 by norm_num, Real.rpow_add hx, Real.rpow_one]
  rw [riemannThetaKernel_eq_theta3_op, h4, h54, hpowA, orbitU_eq_theta3_deriv,
    orbitA_eq_theta3_deriv]
  have hpi4 : Real.pi ^ ((1 : ℝ) / 4) ≠ 0 := (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  field_simp [hpi4, hY.ne']; ring

/-- The elliptic ratio $R(L) = U(L) / (1 - a(L)^2)$. -/
noncomputable def ellipticRatioR (L : ℝ) : ℝ := orbitU L / (1 - orbitA L ^ 2)

/-- Definitional expansion of `ellipticRatioR`. -/
theorem ellipticRatioR_def (L : ℝ) : ellipticRatioR L = orbitU L / (1 - orbitA L ^ 2) := by rfl

/-- Logarithmic slope $\kappa(L) = R'(L) / R(L)$. -/
noncomputable def orbitKappa (L : ℝ) : ℝ := deriv ellipticRatioR L / ellipticRatioR L

/-- Definitional expansion of `orbitKappa`. -/
theorem orbitKappa_def (L : ℝ) : orbitKappa L = deriv ellipticRatioR L / ellipticRatioR L := by rfl

private lemma one_sub_orbitA_sq_pos (L : ℝ) : 0 < 1 - orbitA L ^ 2 := by
  have h := abs_lt.mp (orbitA_abs_lt_one L)
  nlinarith

/-- `ellipticRatioR` is strictly positive on $\mathbb{R}$. -/
theorem ellipticRatioR_pos (L : ℝ) : 0 < ellipticRatioR L := by
  rw [ellipticRatioR_def]; exact div_pos (orbitU_pos L) (one_sub_orbitA_sq_pos L)

/-- `ellipticRatioR` is even: $R(-L) = R(L)$. -/
theorem ellipticRatioR_neg (L : ℝ) : ellipticRatioR (-L) = ellipticRatioR L := by
  rw [ellipticRatioR_def, ellipticRatioR_def, orbitU_neg, orbitA_neg, neg_sq]

/-- `ellipticRatioR` is smooth on $\mathbb{R}$. -/
theorem contDiff_ellipticRatioR : ContDiff ℝ ⊤ ellipticRatioR := by
  rw [show ellipticRatioR = fun L ↦ orbitU L / (1 - orbitA L ^ 2) from funext ellipticRatioR_def]
  exact contDiff_orbitU.div (contDiff_const.sub (contDiff_orbitA.pow 2))
    fun L ↦ (one_sub_orbitA_sq_pos L).ne'

/-- `orbitKappa` is smooth on $\mathbb{R}$. -/
theorem contDiff_orbitKappa : ContDiff ℝ ⊤ orbitKappa := by
  rw [show orbitKappa = fun L ↦ deriv ellipticRatioR L / ellipticRatioR L from
    funext orbitKappa_def]
  exact contDiff_ellipticRatioR.deriv'.div contDiff_ellipticRatioR
    fun L ↦ (ellipticRatioR_pos L).ne'

/-- Factorization $R(L) = (\rho(m(L)) \rho(1 - m(L)))^{-1}$. -/
theorem ellipticRatioR_eq_rho_inv (L : ℝ) :
    ellipticRatioR L = (ellipticRho (modularParam L) * ellipticRho (1 - modularParam L))⁻¹ := by
  have hm := modularParam_mem_Ioo L
  have hmc : 1 - modularParam L ∈ Set.Ioo 0 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  rw [ellipticRatioR_def, orbitU_eq_A_big_sq_mul,
    show 1 - orbitA L ^ 2 = (1 - orbitA L) * (1 + orbitA L) by ring,
    one_sub_orbitA_eq, one_add_orbitA_eq, orbitA_big_eq_elliptic, ellipticRho_def, ellipticRho_def]
  field_simp [(ellipticK_pos hm).ne', (ellipticK_pos hmc).ne', (ellipticX_pos hm).ne',
    (ellipticX_pos hmc).ne', hm.1.ne', hmc.1.ne', Real.pi_ne_zero]

/-! ### 2. Sharp Elliptic Ratio Monotonicity and Lower Bound -/

/-- Value of the elliptic ratio at $L = 0$: $R(0) = R_*$. -/
theorem ellipticRatioR_zero : ellipticRatioR 0 = rStar := by
  rw [ellipticRatioR_def, orbitU_zero, orbitA_zero]; ring

/-- Strict monotonicity of $R(L)$ for $L > 0$: $R'(L) > 0$. -/
theorem deriv_ellipticRatioR_pos {L : ℝ} (hL : 0 < L) : 0 < deriv ellipticRatioR L := by
  let g : ℝ → ℝ := fun u ↦ Real.log (ellipticRho u)
  have hg_cd : ContDiffOn ℝ ⊤ g (Set.Ioo 0 1) :=
    contDiffOn_ellipticRho.log fun u hu ↦ (ellipticRho_pos hu).ne'
  have hg1_cd : ContDiffOn ℝ ⊤ (deriv g) (Set.Ioo 0 1) :=
    hg_cd.deriv_of_isOpen isOpen_Ioo (by simp)
  have hg'_anti : StrictAntiOn (deriv g) (Set.Ioo 0 1) :=
    strictAntiOn_of_deriv_neg (convex_Ioo 0 1) hg1_cd.continuousOn fun u hu ↦ by
      rw [interior_Ioo] at hu; exact deriv_deriv_log_ellipticRho_neg hu
  set m := modularParam L
  have hm : m ∈ Set.Ioo 0 1 := modularParam_mem_Ioo L
  have hmc : 1 - m ∈ Set.Ioo 0 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hdg_gt : deriv g (1 - m) < deriv g m :=
    hg'_anti hm hmc (by linarith [modularParam_lt_half_of_pos hL])
  have hmd : HasDerivAt modularParam (-orbitA_big L * (m * (1 - m))) L := by
    rw [← deriv_modularParam L]
    exact ((contDiff_modularParam.differentiable (by simp)) L).hasDerivAt
  have hg_m : HasDerivAt g (deriv g m) m :=
    ((hg_cd.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hm)).hasDerivAt
  have hg_mc : HasDerivAt (fun u ↦ g (1 - u)) (-deriv g (1 - m)) m := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) m :=
      ((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m)).congr_deriv (by ring)
    exact (((hg_cd.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hmc)).hasDerivAt.comp m h1).congr_deriv (by ring)
  have hlogR_eq : ∀ t : ℝ, Real.log (ellipticRatioR t) =
      -(g (modularParam t) + g (1 - modularParam t)) := fun t ↦ by
    have ht := modularParam_mem_Ioo t
    have htc : 1 - modularParam t ∈ Set.Ioo 0 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    rw [ellipticRatioR_eq_rho_inv, Real.log_inv,
      Real.log_mul (ellipticRho_pos ht).ne' (ellipticRho_pos htc).ne']
  have hd_logR1 : HasDerivAt (fun t ↦ Real.log (ellipticRatioR t))
      (deriv ellipticRatioR L / ellipticRatioR L) L :=
    (((contDiff_ellipticRatioR.differentiable (by simp)) L).hasDerivAt).log
      (ellipticRatioR_pos L).ne'
  have hd_u : HasDerivAt (fun u ↦ -(g u + g (1 - u))) (-(deriv g m - deriv g (1 - m))) m :=
    (hg_m.fun_add hg_mc).fun_neg.congr_deriv (by ring)
  have hd_comp0 := hd_u.comp L hmd
  have hd_logR2 : HasDerivAt (fun t ↦ Real.log (ellipticRatioR t))
      (-(deriv g m - deriv g (1 - m)) * (-orbitA_big L * (m * (1 - m)))) L :=
    hd_comp0.congr_of_eventuallyEq (Filter.Eventually.of_forall hlogR_eq)
  have heq := hd_logR1.unique hd_logR2
  have hpos_rhs : 0 < -(deriv g m - deriv g (1 - m)) * (-orbitA_big L * (m * (1 - m))) := by
    have hm' : 0 < orbitA_big L * (m * (1 - m)) :=
      mul_pos (orbitA_big_pos L) (mul_pos hm.1 hmc.1)
    nlinarith
  have hdiv_pos : 0 < deriv ellipticRatioR L / ellipticRatioR L := heq ▸ hpos_rhs
  exact (div_pos_iff_of_pos_right (ellipticRatioR_pos L)).mp hdiv_pos

/-- Sharp lower bound $R(L) \ge R_*$ for $L \ge 0$. -/
theorem ellipticRatioR_ge_rStar {L : ℝ} (hL : 0 ≤ L) : rStar ≤ ellipticRatioR L := by
  have hmono : StrictMonoOn ellipticRatioR (Set.Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_ellipticRatioR.continuous.continuousOn
      fun t ht ↦ by rw [interior_Ici] at ht; exact deriv_ellipticRatioR_pos ht
  rw [← ellipticRatioR_zero]
  rcases eq_or_lt_of_le hL with rfl | hpos
  · exact le_rfl
  · exact (hmono le_rfl hL hpos).le

/-- Equality characterization for $L \ge 0$: $R(L) = R_* \iff L = 0$. -/
theorem ellipticRatioR_eq_rStar_iff {L : ℝ} (hL : 0 ≤ L) : ellipticRatioR L = rStar ↔ L = 0 := by
  constructor
  · intro heq
    by_contra hne
    have hpos : 0 < L := lt_of_le_of_ne hL (Ne.symm hne)
    have hmono : StrictMonoOn ellipticRatioR (Set.Ici 0) :=
      strictMonoOn_of_deriv_pos (convex_Ici 0) contDiff_ellipticRatioR.continuous.continuousOn
        fun t ht ↦ by rw [interior_Ici] at ht; exact deriv_ellipticRatioR_pos ht
    have hlt := hmono le_rfl hL hpos
    rw [ellipticRatioR_zero] at hlt
    linarith
  · rintro rfl; exact ellipticRatioR_zero

/-- Certified numerical lower bound $R_* > 4.7$. -/
theorem rStar_gt_four_point_seven : (47 / 10 : ℝ) < rStar := by
  have hR : rStar = (1 / 4 : ℝ) * Real.pi ^ 2 * Real.jacobiTheta₃ 1 ^ 8 := by
    rw [← orbitU_zero, orbitU_eq_A_big_sq_mul, modularParam_zero, orbitA_big_def, orbitY_def,
      Real.exp_zero]; ring
  have hexp : (43 / 1000 : ℝ) ≤ Real.exp (-Real.pi) := by
    have hS : (0 : ℕ) < 10 ^ 6 := by decide
    simpa using le_of_mem_le hS (p := 43) (q := 1000) (by decide) (by decide) (mem_expNegPiIv hS)
  have hpsi : Real.exp (-Real.pi) ≤ Real.riemannPsi 1 := by
    rw [Real.riemannPsi_def]
    have h0 := (Real.summable_exp_neg_pi_mul_sq_nat (x := 1) zero_lt_one).le_tsum 0
      fun _ _ ↦ (Real.exp_pos _).le
    simpa using h0
  have hth3 : (1086 / 1000 : ℝ) ≤ Real.jacobiTheta₃ 1 := by
    rw [Real.jacobiTheta₃_eq_one_add_two_mul_riemannPsi zero_lt_one]; linarith
  have hpi : (31415 / 10000 : ℝ) < Real.pi := by linarith [Real.pi_gt_d4]
  rw [hR]
  have hpi2 : (31415 / 10000 : ℝ) ^ 2 < Real.pi ^ 2 := by nlinarith
  have hth8 : (1086 / 1000 : ℝ) ^ 8 ≤ Real.jacobiTheta₃ 1 ^ 8 :=
    pow_le_pow_left₀ (by norm_num) hth3 8
  have hprod : (1 / 4 : ℝ) * (31415 / 10000 : ℝ) ^ 2 * (1086 / 1000 : ℝ) ^ 8 <
      (1 / 4 : ℝ) * Real.pi ^ 2 * Real.jacobiTheta₃ 1 ^ 8 := by
    have h1 : (1 / 4 : ℝ) * (31415 / 10000 : ℝ) ^ 2 < (1 / 4 : ℝ) * Real.pi ^ 2 := by linarith
    exact lt_of_lt_of_le (mul_lt_mul_of_pos_right h1 (by positivity))
      (mul_le_mul_of_nonneg_left hth8 (by positivity))
  linarith [show (47 / 10 : ℝ) < (1 / 4 : ℝ) * (31415 / 10000 : ℝ) ^ 2 * (1086 / 1000 : ℝ) ^ 8
    by norm_num]

/-! ### 3. Decrease of $R / A$ and the Invariant Wedge -/

/-- Ratio identity $R(L) / A(L) = \pi / (4 \sigma(m(L)) \sigma(1 - m(L)))$. -/
theorem ellipticRatioR_div_orbitA_big (L : ℝ) :
    ellipticRatioR L / orbitA_big L =
      Real.pi / (4 * ellipticSigma (modularParam L) * ellipticSigma (1 - modularParam L)) := by
  have hm := modularParam_mem_Ioo L
  have hmc : 1 - modularParam L ∈ Set.Ioo 0 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  rw [ellipticRatioR_eq_rho_inv, orbitA_big_eq_elliptic, ellipticRho_def, ellipticRho_def,
    ellipticSigma_def, ellipticSigma_def]
  field_simp [(ellipticK_pos hm).ne', (ellipticK_pos hmc).ne', (ellipticX_pos hm).ne',
    (ellipticX_pos hmc).ne', hm.1.ne', hmc.1.ne', Real.pi_ne_zero]

/-- For $L > 0$, the ratio $R(L) / A(L)$ is strictly decreasing: $(R / A)'(L) < 0$. -/
theorem deriv_ellipticRatioR_div_orbitA_big_neg {L : ℝ} (hL : 0 < L) :
    deriv (fun x ↦ ellipticRatioR x / orbitA_big x) L < 0 := by
  let h : ℝ → ℝ := fun u ↦ Real.log (ellipticSigma u)
  have hh_cd : ContDiffOn ℝ ⊤ h (Set.Ioo 0 1) :=
    contDiffOn_ellipticSigma.log fun u hu ↦ (ellipticSigma_pos hu).ne'
  have hh1_cd : ContDiffOn ℝ ⊤ (deriv h) (Set.Ioo 0 1) :=
    hh_cd.deriv_of_isOpen isOpen_Ioo (by simp)
  have hh'_mono : StrictMonoOn (deriv h) (Set.Ioo 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1) hh1_cd.continuousOn fun u hu ↦ by
      rw [interior_Ioo] at hu; exact deriv_deriv_log_ellipticSigma_pos hu
  set m := modularParam L
  have hm : m ∈ Set.Ioo 0 1 := modularParam_mem_Ioo L
  have hmc : 1 - m ∈ Set.Ioo 0 1 := ⟨by linarith [hm.2], by linarith [hm.1]⟩
  have hdh_lt : deriv h m < deriv h (1 - m) :=
    hh'_mono hm hmc (by linarith [modularParam_lt_half_of_pos hL])
  have hmd : HasDerivAt modularParam (-orbitA_big L * (m * (1 - m))) L := by
    rw [← deriv_modularParam L]
    exact ((contDiff_modularParam.differentiable (by simp)) L).hasDerivAt
  have hh_m : HasDerivAt h (deriv h m) m :=
    ((hh_cd.differentiableOn (by simp)).differentiableAt (isOpen_Ioo.mem_nhds hm)).hasDerivAt
  have hh_mc : HasDerivAt (fun u ↦ h (1 - u)) (-deriv h (1 - m)) m := by
    have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) m :=
      ((hasDerivAt_const m (1 : ℝ)).fun_sub (hasDerivAt_id' m)).congr_deriv (by ring)
    exact (((hh_cd.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hmc)).hasDerivAt.comp m h1).congr_deriv (by ring)
  have hlogRA_eq : ∀ t : ℝ, Real.log (ellipticRatioR t / orbitA_big t) =
      Real.log (Real.pi / 4) - (h (modularParam t) + h (1 - modularParam t)) := fun t ↦ by
    have ht := modularParam_mem_Ioo t
    have htc : 1 - modularParam t ∈ Set.Ioo 0 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hs1 := (ellipticSigma_pos ht).ne'
    have hs2 := (ellipticSigma_pos htc).ne'
    rw [ellipticRatioR_div_orbitA_big,
      show Real.pi / (4 * ellipticSigma (modularParam t) * ellipticSigma (1 - modularParam t)) =
        (Real.pi / 4) / (ellipticSigma (modularParam t) * ellipticSigma (1 - modularParam t))
        by ring,
      Real.log_div (by positivity) (mul_ne_zero hs1 hs2), Real.log_mul hs1 hs2]
  have hRA_pos : 0 < ellipticRatioR L / orbitA_big L :=
    div_pos (ellipticRatioR_pos L) (orbitA_big_pos L)
  have hRA_cd : ContDiff ℝ ⊤ (fun x ↦ ellipticRatioR x / orbitA_big x) :=
    contDiff_ellipticRatioR.div contDiff_orbitA_big fun x ↦ (orbitA_big_pos x).ne'
  have hd1 : HasDerivAt (fun t ↦ Real.log (ellipticRatioR t / orbitA_big t))
      (deriv (fun x ↦ ellipticRatioR x / orbitA_big x) L / (ellipticRatioR L / orbitA_big L)) L :=
    (((hRA_cd.differentiable (by simp)) L).hasDerivAt).log hRA_pos.ne'
  have hd_u : HasDerivAt (fun u ↦ Real.log (Real.pi / 4) - (h u + h (1 - u)))
      (deriv h (1 - m) - deriv h m) m :=
    ((hasDerivAt_const m _).fun_sub (hh_m.fun_add hh_mc)).congr_deriv (by ring)
  have hd2 : HasDerivAt (fun t ↦ Real.log (ellipticRatioR t / orbitA_big t))
      ((deriv h (1 - m) - deriv h m) * (-orbitA_big L * (m * (1 - m)))) L :=
    (hd_u.comp L hmd).congr_of_eventuallyEq (Filter.Eventually.of_forall hlogRA_eq)
  have heq := hd1.unique hd2
  have hneg : (deriv h (1 - m) - deriv h m) * (-orbitA_big L * (m * (1 - m))) < 0 := by
    have hm' : 0 < orbitA_big L * (m * (1 - m)) :=
      mul_pos (orbitA_big_pos L) (mul_pos hm.1 hmc.1)
    nlinarith
  have hdiv_neg : deriv (fun x ↦ ellipticRatioR x / orbitA_big x) L /
      (ellipticRatioR L / orbitA_big L) < 0 := heq ▸ hneg
  have hlt := (div_lt_iff₀ hRA_pos).mp hdiv_neg
  linarith

/-- **Invariant wedge** along the Jacobi orbit for $L > 0$:
$0 < \kappa(L) < a(L) < 1$ and $R_* \le R(L)$. -/
theorem invariant_wedge {L : ℝ} (hL : 0 < L) :
    0 < orbitKappa L ∧ orbitKappa L < orbitA L ∧ orbitA L < 1 ∧ rStar ≤ ellipticRatioR L := by
  have hk_pos : 0 < orbitKappa L := by
    rw [orbitKappa_def]; exact div_pos (deriv_ellipticRatioR_pos hL) (ellipticRatioR_pos L)
  have hk_lt_a : orbitKappa L < orbitA L := by
    have hneg := deriv_ellipticRatioR_div_orbitA_big_neg hL
    have hd : HasDerivAt (fun x ↦ ellipticRatioR x / orbitA_big x)
        ((ellipticRatioR L / orbitA_big L) * (orbitKappa L - orbitA L)) L := by
      have hR := ((contDiff_ellipticRatioR.differentiable (by simp)) L).hasDerivAt
      have hA := ((contDiff_orbitA_big.differentiable (by simp)) L).hasDerivAt
      refine (hR.fun_div hA (orbitA_big_pos L).ne').congr_deriv ?_
      rw [orbitKappa_def, orbitA_def]
      field_simp [(ellipticRatioR_pos L).ne', (orbitA_big_pos L).ne']
    rw [hd.deriv] at hneg
    have hRA_pos : 0 < ellipticRatioR L / orbitA_big L :=
      div_pos (ellipticRatioR_pos L) (orbitA_big_pos L)
    nlinarith
  exact ⟨hk_pos, hk_lt_a, (abs_lt.mp (orbitA_abs_lt_one L)).2, ellipticRatioR_ge_rStar hL.le⟩

end Papers.arxiv_2608_19160
