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

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2608_19160.ConeAlgebra
public import Papers.arxiv_2608_19160.DirectTail

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2608_19160.IntervalCert
import Papers.arxiv_2608_19160.LocalCertificate

/-!
# Section 5.6: Certified Compact Cone Barrier

This module formalizes the compact cone-barrier step of the Jacobi-orbit proof (Proof II) on
$L_0 = 0.5932 \le L \le 0.80$:

1. **Exact first-summand $L$-derivatives**: closed-form expressions for the first five
   $L$-derivatives of $G_1(L) = \log \phi_1(L / 4)$ in terms of $y = \pi e^L$ and
   $u = (2 y - 3)^{-1}$, combined with the splitting $G(L) = G_1(L) + \ell(L)$.
2. **Certified all-contact cone certificate (`cone_contact_margin_cert`)**: adaptive 2D
   scaled-interval bisection (`bisect2D`) over $(y, \delta) \in [5.68, 7.00] \times [0, 1]$ proving
   that every contact point $\mathcal{F}(\delta; L) = 0$ satisfies $\delta > 0$ and the inward
   normal margin $\Gamma_{C(L)}(\delta, \alpha(L) / \delta) - \gamma(L) > 0.18957$.
3. **First-contact barrier theorem (`quarticF_neg_on_compact_interval`)**: combines the handoff
   $\mathcal{F}(\delta(L_0); L_0) < 0$ from `LocalCertificate`, the inward normal derivative
   identity from `ConeAlgebra`, and `cone_contact_margin_cert` to conclude
   $\mathcal{F}(\delta(L); L) < 0$ throughout $[0.5932, 0.80]$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology

/-! ### 1. Exact First-Summand $L$-Derivatives and Kernel Splitting -/

/-- Leading-summand logarithmic kernel $G_1(L) = \log \phi_1(L / 4)$. -/
noncomputable def logPhi1L (L : ℝ) : ℝ := Real.log (phi1 (L / 4))

/-- Definitional expansion of `logPhi1L`. -/
theorem logPhi1L_def (L : ℝ) : logPhi1L L = Real.log (phi1 (L / 4)) := by rfl

private def coneDomain : Set ℝ := {L : ℝ | 3 / 2 < Real.pi * Real.exp L}

private lemma isOpen_coneDomain : IsOpen coneDomain :=
  isOpen_lt continuous_const (continuous_const.mul Real.continuous_exp)

private lemma phi1_pos_of_mem_coneDomain {L : ℝ} (hL : L ∈ coneDomain) : 0 < phi1 (L / 4) := by
  have h4 : Real.pi * Real.exp (4 * (L / 4)) = Real.pi * Real.exp L := by congr 2; ring
  exact phi1_pos_of_gt (by rw [h4]; exact hL)

private lemma contDiffOn_logPhi1L : ContDiffOn ℝ ⊤ logPhi1L coneDomain := by
  rw [show logPhi1L = fun L ↦ Real.log (phi1 (L / 4)) from funext logPhi1L_def]
  exact (contDiff_phi1.comp (contDiff_id.div_const 4)).contDiffOn.log fun _ hL ↦
    (phi1_pos_of_mem_coneDomain hL).ne'

private lemma contDiffOn_iteratedDeriv_coneDomain {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ ⊤ f coneDomain) (k : ℕ) :
    ContDiffOn ℝ ⊤ (iteratedDeriv k f) coneDomain := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    have hEq : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := by
      ext x; simp [iteratedDeriv_succ]
    rw [hEq]
    exact ih.deriv_of_isOpen (m := ⊤) isOpen_coneDomain (by simp)

private lemma hasDerivAt_yL (L : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.pi * Real.exp t) (Real.pi * Real.exp L) L := by
  simpa using (Real.hasDerivAt_exp L).const_mul Real.pi

private lemma hasDerivAt_uL {L : ℝ} (hL : L ∈ coneDomain) :
    HasDerivAt (fun t : ℝ ↦ (2 * (Real.pi * Real.exp t) - 3)⁻¹)
      (-(2 * (Real.pi * Real.exp L) - 3)⁻¹ - 3 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 2) L := by
  have hd : 2 * (Real.pi * Real.exp L) - 3 ≠ 0 := by change 3 / 2 < _ at hL; linarith
  have hden : HasDerivAt (fun t : ℝ ↦ 2 * (Real.pi * Real.exp t) - 3)
      (2 * (Real.pi * Real.exp L)) L :=
    ((hasDerivAt_yL L).const_mul 2).sub_const 3
  refine (hden.inv hd).congr_deriv ?_
  generalize Real.pi * Real.exp L = y at hd ⊢
  field_simp [hd]; ring

/-- Splitting identity for the logarithmic kernel: $G(L) = G_1(L) + \ell(L)$ whenever
$\pi e^L > 3 / 2$. -/
theorem logKernelG_eq_logPhi1L_add_tailLogL {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    logKernelG L = logPhi1L L + tailLogL L := by
  rw [logKernelG_def, logPhi1L_def, tailLogL_def, riemannThetaKernel_eq_of_gt hy,
    Real.log_mul (phi1_pos_of_mem_coneDomain hy).ne' (by linarith [tailEpsL_pos_of_gt hy])]

private lemma iteratedDeriv_logKernelG_eq_add (k : ℕ) {L : ℝ} (hL : L ∈ coneDomain) :
    iteratedDeriv k logKernelG L = iteratedDeriv k logPhi1L L + iteratedDeriv k tailLogL L := by
  induction k generalizing L with
  | zero => simpa [iteratedDeriv_zero] using logKernelG_eq_logPhi1L_add_tailLogL hL
  | succ k ih =>
    have heq : iteratedDeriv k logKernelG =ᶠ[𝓝 L]
        fun t ↦ iteratedDeriv k logPhi1L t + iteratedDeriv k tailLogL t :=
      Filter.eventually_of_mem (isOpen_coneDomain.mem_nhds hL) fun _ ht ↦ ih ht
    have hd1 : DifferentiableAt ℝ (iteratedDeriv k logPhi1L) L :=
      ((contDiffOn_iteratedDeriv_coneDomain contDiffOn_logPhi1L k).differentiableOn
        (by simp)).differentiableAt (isOpen_coneDomain.mem_nhds hL)
    have hd2 : DifferentiableAt ℝ (iteratedDeriv k tailLogL) L :=
      ((contDiffOn_iteratedDeriv_coneDomain contDiffOn_tailLogL_of_gt k).differentiableOn
        (by simp)).differentiableAt (isOpen_coneDomain.mem_nhds hL)
    rw [iteratedDeriv_succ, heq.deriv_eq, (hd1.hasDerivAt.fun_add hd2.hasDerivAt).deriv,
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]

/-- Derivative splitting $P_j(L) = G_1^{(j+1)}(L) + \ell^{(j+1)}(L)$ whenever $\pi e^L > 3 / 2$. -/
theorem phasePj_eq_logPhi1L_add_tailLogL (j : ℕ) {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    phasePj j L = iteratedDeriv (j + 1) logPhi1L L + iteratedDeriv (j + 1) tailLogL L := by
  rw [phasePj_def]; exact iteratedDeriv_logKernelG_eq_add (j + 1) hy

/-- First $L$-derivative of $G_1$: $G_1'(L) = \frac{9}{4} - y + 3 u$, where $y = \pi e^L$ and
$u = (2 y - 3)^{-1}$. -/
theorem iteratedDeriv_one_logPhi1L {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    iteratedDeriv 1 logPhi1L L =
      9 / 4 - Real.pi * Real.exp L + 3 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ := by
  have heq : logPhi1L =ᶠ[𝓝 L]
      fun t ↦ Real.log Real.pi + Real.log (2 * (Real.pi * Real.exp t) - 3) +
        5 / 4 * t - Real.pi * Real.exp t := by
    filter_upwards [isOpen_coneDomain.mem_nhds hy] with t ht
    have h4 : 4 * (t / 4) = t := by ring
    have hd : 0 < 2 * (Real.pi * Real.exp t) - 3 := by change 3 / 2 < _ at ht; linarith
    rw [logPhi1L_def, phi1_eq, h4,
      show 2 * Real.pi * Real.exp t - 3 = 2 * (Real.pi * Real.exp t) - 3 by ring,
      Real.log_mul (mul_pos Real.pi_pos hd).ne' (Real.exp_pos _).ne',
      Real.log_mul Real.pi_pos.ne' hd.ne', Real.log_exp]
    ring
  have hd : 2 * (Real.pi * Real.exp L) - 3 ≠ 0 := by linarith
  have hlog : HasDerivAt (fun t : ℝ ↦ Real.log (2 * (Real.pi * Real.exp t) - 3))
      (2 * (Real.pi * Real.exp L) / (2 * (Real.pi * Real.exp L) - 3)) L :=
    (((hasDerivAt_yL L).const_mul 2).sub_const 3).log hd
  have hlin : HasDerivAt (fun t : ℝ ↦ (5 / 4 : ℝ) * t) (5 / 4) L := by
    simpa using (hasDerivAt_id L).const_mul (5 / 4 : ℝ)
  have hall := (((hasDerivAt_const L (Real.log Real.pi)).fun_add hlog).fun_add hlin).fun_sub
    (hasDerivAt_yL L)
  rw [iteratedDeriv_one, heq.deriv_eq, hall.deriv]
  generalize Real.pi * Real.exp L = y at hd ⊢
  field_simp [hd]; ring

/-- Second $L$-derivative of $G_1$: $G_1''(L) = -y - 3 u - 9 u^2$. -/
theorem iteratedDeriv_two_logPhi1L {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    iteratedDeriv 2 logPhi1L L =
      -(Real.pi * Real.exp L) - 3 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ -
        9 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 2 := by
  have heq : iteratedDeriv 1 logPhi1L =ᶠ[𝓝 L]
      fun t ↦ 9 / 4 - Real.pi * Real.exp t + 3 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ :=
    Filter.eventually_of_mem (isOpen_coneDomain.mem_nhds hy) fun _ ht ↦
      iteratedDeriv_one_logPhi1L ht
  have hd := ((hasDerivAt_const L (9 / 4 : ℝ)).fun_sub (hasDerivAt_yL L)).fun_add
    ((hasDerivAt_uL hy).const_mul 3)
  rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]; ring

/-- Third $L$-derivative of $G_1$: $G_1'''(L) = -y + 3 u + 27 u^2 + 54 u^3$. -/
theorem iteratedDeriv_three_logPhi1L {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    iteratedDeriv 3 logPhi1L L =
      -(Real.pi * Real.exp L) + 3 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ +
        27 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 2 +
        54 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 3 := by
  have heq : iteratedDeriv 2 logPhi1L =ᶠ[𝓝 L]
      fun t ↦ -(Real.pi * Real.exp t) - 3 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ -
        9 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ ^ 2 :=
    Filter.eventually_of_mem (isOpen_coneDomain.mem_nhds hy) fun _ ht ↦
      iteratedDeriv_two_logPhi1L ht
  have hu := hasDerivAt_uL hy
  have hd := (((hasDerivAt_yL L).fun_neg).fun_sub (hu.const_mul 3)).fun_sub
    ((hu.fun_pow 2).const_mul 9)
  rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]; ring

/-- Fourth $L$-derivative of $G_1$: $G_1^{(4)}(L) = -y - 3 u - 63 u^2 - 324 u^3 - 486 u^4$. -/
theorem iteratedDeriv_four_logPhi1L {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    iteratedDeriv 4 logPhi1L L =
      -(Real.pi * Real.exp L) - 3 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ -
        63 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 2 -
        324 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 3 -
        486 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 4 := by
  have heq : iteratedDeriv 3 logPhi1L =ᶠ[𝓝 L]
      fun t ↦ -(Real.pi * Real.exp t) + 3 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ +
        27 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ ^ 2 +
        54 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ ^ 3 :=
    Filter.eventually_of_mem (isOpen_coneDomain.mem_nhds hy) fun _ ht ↦
      iteratedDeriv_three_logPhi1L ht
  have hu := hasDerivAt_uL hy
  have hd := ((((hasDerivAt_yL L).fun_neg).fun_add (hu.const_mul 3)).fun_add
    ((hu.fun_pow 2).const_mul 27)).fun_add ((hu.fun_pow 3).const_mul 54)
  rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]; ring

/-- Fifth $L$-derivative of $G_1$:
$G_1^{(5)}(L) = -y + 3 u + 135 u^2 + 1350 u^3 + 4860 u^4 + 5832 u^5$. -/
theorem iteratedDeriv_five_logPhi1L {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    iteratedDeriv 5 logPhi1L L =
      -(Real.pi * Real.exp L) + 3 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ +
        135 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 2 +
        1350 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 3 +
        4860 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 4 +
        5832 * (2 * (Real.pi * Real.exp L) - 3)⁻¹ ^ 5 := by
  have heq : iteratedDeriv 4 logPhi1L =ᶠ[𝓝 L]
      fun t ↦ -(Real.pi * Real.exp t) - 3 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ -
        63 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ ^ 2 -
        324 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ ^ 3 -
        486 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ ^ 4 :=
    Filter.eventually_of_mem (isOpen_coneDomain.mem_nhds hy) fun _ ht ↦
      iteratedDeriv_four_logPhi1L ht
  have hu := hasDerivAt_uL hy
  have hd := (((((hasDerivAt_yL L).fun_neg).fun_sub (hu.const_mul 3)).fun_sub
    ((hu.fun_pow 2).const_mul 63)).fun_sub ((hu.fun_pow 3).const_mul 324)).fun_sub
    ((hu.fun_pow 4).const_mul 486)
  rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv]; ring

/-! ### 2. Certified All-Contact 2D Cone Certificate -/

private def sCone : ℕ := 10 ^ 5

private def forceIv {α : Type*} (I : ScaledInterval) (k : ScaledInterval → α) : α :=
  match I with
  | ⟨Int.ofNat a, Int.ofNat b⟩ => k ⟨Int.ofNat a, Int.ofNat b⟩
  | ⟨Int.ofNat a, Int.negSucc b⟩ => k ⟨Int.ofNat a, Int.negSucc b⟩
  | ⟨Int.negSucc a, Int.ofNat b⟩ => k ⟨Int.negSucc a, Int.ofNat b⟩
  | ⟨Int.negSucc a, Int.negSucc b⟩ => k ⟨Int.negSucc a, Int.negSucc b⟩

private lemma forceIv_eq {α : Type*} (I : ScaledInterval) (k : ScaledInterval → α) :
    forceIv I k = k I := by
  cases I with | mk a b => cases a <;> cases b <;> rfl

private lemma mem_mulNat_left {S : ℕ} {I : ScaledInterval} {x : ℝ} (c : ℕ) (hx : I.mem S x) :
    (mulNat I c).mem S ((c : ℝ) * x) := by
  simpa [mul_comm] using mem_mulNat c hx

private lemma mem_sq_mul {S : ℕ} (hS : 0 < S) {I : ScaledInterval} {x y : ℝ}
    (h0 : 0 ≤ I.lo) (hx : I.mem S x) (hy : I.mem S y) :
    (I.sq S).mem S (x * y) := by
  have hS' : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  have hlo_nn : (0 : ℝ) ≤ (I.lo : ℝ) / S := div_nonneg (by exact_mod_cast h0) hS'.le
  have hx_nn : 0 ≤ x := le_trans hlo_nn hx.1
  have hle : I.lo ≤ I.hi :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hS').mp (le_trans hx.1 hx.2))
  have hlo_sq : ((I.sq S).lo : ℝ) / S ≤ ((I.lo : ℝ) / S) ^ 2 :=
    (ScaledInterval.mem_sq hS ((ScaledInterval.mem_mk S I.lo I.hi ((I.lo : ℝ) / S)).mpr
      ⟨le_rfl, (div_le_div_iff_of_pos_right hS').mpr (by exact_mod_cast hle)⟩)).1
  have hhi_sq : ((I.hi : ℝ) / S) ^ 2 ≤ ((I.sq S).hi : ℝ) / S :=
    (ScaledInterval.mem_sq hS ((ScaledInterval.mem_mk S I.lo I.hi ((I.hi : ℝ) / S)).mpr
      ⟨(div_le_div_iff_of_pos_right hS').mpr (by exact_mod_cast hle), le_rfl⟩)).2
  have hhi_mul : x * y ≤ ((I.hi : ℝ) / S) ^ 2 := by
    rw [sq]; exact mul_le_mul hx.2 hy.2 (le_trans hlo_nn hy.1) (le_trans hx_nn hx.2)
  exact ⟨le_trans hlo_sq (by rw [sq]; exact mul_le_mul hx.1 hy.1 hlo_nn hx_nn),
    le_trans hhi_mul hhi_sq⟩

private lemma mem_mulNat_sum2 {S : ℕ} {I : ScaledInterval} {x₁ x₂ : ℝ}
    (h1 : I.mem S x₁) (h2 : I.mem S x₂) : (mulNat I 2).mem S (x₁ + x₂) := by
  have havg : I.mem S ((x₁ + x₂) / 2) := ⟨by linarith [h1.1, h2.1], by linarith [h1.2, h2.2]⟩
  have hm := mem_mulNat 2 havg
  rwa [show (x₁ + x₂) / 2 * ((2 : ℕ) : ℝ) = x₁ + x₂ by push_cast; ring] at hm

private lemma mem_mulNat_sum3 {S : ℕ} {I : ScaledInterval} {x₁ x₂ x₃ : ℝ}
    (h1 : I.mem S x₁) (h2 : I.mem S x₂) (h3 : I.mem S x₃) :
    (mulNat I 3).mem S (x₁ + x₂ + x₃) := by
  have havg : I.mem S ((x₁ + x₂ + x₃) / 3) :=
    ⟨by linarith [h1.1, h2.1, h3.1], by linarith [h1.2, h2.2, h3.2]⟩
  have hm := mem_mulNat 3 havg
  rwa [show (x₁ + x₂ + x₃) / 3 * ((3 : ℕ) : ℝ) = x₁ + x₂ + x₃ by push_cast; ring] at hm

private lemma mem_mulNat_sum4 {S : ℕ} {I : ScaledInterval} {x₁ x₂ x₃ x₄ : ℝ}
    (h1 : I.mem S x₁) (h2 : I.mem S x₂) (h3 : I.mem S x₃) (h4 : I.mem S x₄) :
    (mulNat I 4).mem S (x₁ + x₂ + x₃ + x₄) := by
  have havg : I.mem S ((x₁ + x₂ + x₃ + x₄) / 4) :=
    ⟨by linarith [h1.1, h2.1, h3.1, h4.1], by linarith [h1.2, h2.2, h3.2, h4.2]⟩
  have hm := mem_mulNat 4 havg
  rwa [show (x₁ + x₂ + x₃ + x₄) / 4 * ((4 : ℕ) : ℝ) = x₁ + x₂ + x₃ + x₄ by push_cast; ring] at hm

private def evalInvariantsIv (Iy : ScaledInterval) :
    Option (ScaledInterval × ScaledInterval × ScaledInterval × ScaledInterval) :=
  match ((mulNat Iy 2).sub (ScaledInterval.ofInt sCone 3)).inv? sCone with
  | none => none
  | some u =>
    forceIv u fun u ↦
    forceIv (u.sq sCone) fun u2 ↦
    forceIv (u2.mul sCone u) fun u3 ↦
    forceIv (u2.sq sCone) fun u4 ↦
    forceIv (u4.mul sCone u) fun u5 ↦
    forceIv (((ScaledInterval.mk 225000 225000).sub Iy).add (mulNat u 3) |>.add ⟨-2, 2⟩) fun p0 ↦
    forceIv (((Iy.neg.sub (mulNat u 3)).sub (mulNat u2 9)).add ⟨-26, 26⟩) fun p1 ↦
    forceIv ((((Iy.neg.add (mulNat u 3)).add (mulNat u2 27)).add (mulNat u3 54)).add
      ⟨-401, 401⟩) fun p2 ↦
    forceIv (((((Iy.neg.sub (mulNat u 3)).sub (mulNat u2 63)).sub (mulNat u3 324)).sub
      (mulNat u4 486)).add ⟨-5501, 5501⟩) fun p3 ↦
    forceIv ((((((Iy.neg.add (mulNat u 3)).add (mulNat u2 135)).add (mulNat u3 1350)).add
      (mulNat u4 4860)).add (mulNat u5 5832)).add ⟨-70100, 70100⟩) fun p4 ↦
    forceIv (p0.sq sCone) fun p02 ↦
    forceIv (p02.mul sCone p0) fun p03 ↦
    forceIv (p1.sq sCone) fun p12 ↦
    forceIv (p12.mul sCone p1) fun p13 ↦
    forceIv (p12.sq sCone) fun p14 ↦
    match p02.neg.div? sCone p1, (p0.mul sCone p2).div? sCone p12,
      (p02.mul sCone p3).div? sCone p13, (p03.mul sCone p4).div? sCone p14 with
    | some ivC, some ivAl, some ivBe, some ivGa => some (ivC, ivAl, ivBe, ivGa)
    | _, _, _, _ => none

private def evalFPtIv (ivC ivAl ivBe d : ScaledInterval) : ScaledInterval :=
  forceIv (d.sq sCone) fun d2 ↦
  forceIv (d2.mul sCone d) fun d3 ↦
  forceIv ((ScaledInterval.ofInt sCone 1).sub d) fun omd ↦
    (((mulNat (d2.mul sCone (omd.sq sCone)) 6).sub
      (mulNat (ivC.mul sCone d3) 2)).add (ivBe.mul sCone d)).sub (ivAl.sq sCone)

private def evalFCenteredIv (ivC ivAl ivBe Id : ScaledInterval) : Option ScaledInterval :=
  if 0 ≤ Id.lo then
    let m : ℤ := (Id.lo + Id.hi) / 2
    let dm : ScaledInterval := ⟨m, m⟩
    let fm := evalFPtIv ivC ivAl ivBe dm
    forceIv (Id.sq sCone) fun d2 ↦
    forceIv (d2.mul sCone Id) fun d3 ↦
    let c2 := (ScaledInterval.ofInt sCone 12).add (mulNat ivC 2)
    let slope := (((mulNat (mulNat d3 4) 6).sub (c2.mul sCone (mulNat d2 3))).add
      (mulNat (mulNat Id 2) 6)).add ivBe
    some (fm.add (slope.mul sCone ⟨Id.lo - m, Id.hi - m⟩))
  else none

private def evalGPtIv (ivC ivAl d : ScaledInterval) : Option ScaledInterval :=
  forceIv (ivAl.sq sCone) fun al2 ↦
  forceIv (al2.mul sCone ivAl) fun al3 ↦
  forceIv (d.sq sCone) fun d2 ↦
  forceIv (d2.mul sCone d) fun d3 ↦
  forceIv (d2.sq sCone) fun d4 ↦
  match al2.div? sCone d, al3.div? sCone d2 with
  | some r1, some r2 =>
    let c3 := (mulNat ivC 4).add (ScaledInterval.ofInt sCone 54)
    let c2 := ((mulNat ivC 4).add (mulNat ivAl 18)).add (ScaledInterval.ofInt sCone 54)
    let c1 := ((mulNat (ivC.mul sCone ivAl) 8).add (mulNat ivAl 36)).add
      (ScaledInterval.ofInt sCone 18)
    let c0 := al2.add (mulNat ivAl 18)
    let poly := ((((c3.mul sCone d3).sub (mulNat d4 18)).sub
      (c2.mul sCone d2)).add (c1.mul sCone d)).sub c0
    some (poly.add (r1.add r2))
  | _, _ => none

private def evalMarginCenteredIv (ivC ivAl ivGa Id : ScaledInterval) : Option ScaledInterval :=
  if 0 < Id.lo then
    let m : ℤ := (Id.lo + Id.hi) / 2
    match evalGPtIv ivC ivAl ⟨m, m⟩ with
    | none => none
    | some gm =>
      forceIv (ivAl.sq sCone) fun al2 ↦
      forceIv (al2.mul sCone ivAl) fun al3 ↦
      forceIv (Id.sq sCone) fun d2 ↦
      forceIv (d2.mul sCone Id) fun d3 ↦
      match al2.div? sCone d2, al3.div? sCone d3 with
      | some q1, some q2 =>
        let c3 := (mulNat ivC 4).add (ScaledInterval.ofInt sCone 54)
        let c2 := ((mulNat ivC 4).add (mulNat ivAl 18)).add (ScaledInterval.ofInt sCone 54)
        let c1 := ((mulNat (ivC.mul sCone ivAl) 8).add (mulNat ivAl 36)).add
          (ScaledInterval.ofInt sCone 18)
        let slope := (((((c3.mul sCone (mulNat d2 3)).sub (mulNat (mulNat d3 4) 18)).sub
          (c2.mul sCone (mulNat Id 2))).add c1).sub q1).sub (mulNat q2 2)
        some ((gm.add (slope.mul sCone ⟨Id.lo - m, Id.hi - m⟩)).sub ivGa)
      | _, _ => none
  else none

private def checkConeBox (Iy Id : ScaledInterval) : Bool :=
  match evalInvariantsIv Iy with
  | none => false
  | some (ivC, ivAl, ivBe, ivGa) =>
    match evalFCenteredIv ivC ivAl ivBe Id with
    | none => false
    | some ivF =>
      if ivF.hi < 0 || 0 < ivF.lo then true
      else
        match evalMarginCenteredIv ivC ivAl ivGa Id with
        | none => false
        | some ivM => decide (0 < Id.lo) && decide (18957 < ivM.lo)

private theorem cone_bisect_ok :
    bisect2D 16 checkConeBox 568000 700000 0 100000 = true := by
  decide +kernel

private lemma mem_evalInvariantsIv {Iy ivC ivAl ivBe ivGa : ScaledInterval} {L : ℝ}
    (hy568 : 568 / 100 ≤ Real.pi * Real.exp L)
    (hy : Iy.mem sCone (Real.pi * Real.exp L))
    (heval : evalInvariantsIv Iy = some (ivC, ivAl, ivBe, ivGa)) :
    ivC.mem sCone (normC L) ∧ ivAl.mem sCone (normAlpha L) ∧
      ivBe.mem sCone (normBeta L) ∧ ivGa.mem sCone (normGamma L) := by
  have hS : 0 < sCone := by decide
  have hy32 : 3 / 2 < Real.pi * Real.exp L := by linarith
  set y : ℝ := Real.pi * Real.exp L
  set u : ℝ := (2 * y - 3)⁻¹
  obtain ⟨ht1, ht2, ht3, ht4, ht5⟩ := tailLogL_deriv_bounds_568 hy568
  have h2y3 : ((mulNat Iy 2).sub (ScaledInterval.ofInt sCone 3)).mem sCone (2 * y - 3) :=
    ScaledInterval.mem_sub (mem_mulNat_left 2 hy) (ScaledInterval.mem_ofInt hS 3)
  rw [evalInvariantsIv] at heval
  cases hu_eq : ((mulNat Iy 2).sub (ScaledInterval.ofInt sCone 3)).inv? sCone with
  | none => rw [hu_eq] at heval; simp at heval
  | some iu =>
    rw [hu_eq] at heval
    simp only [forceIv_eq] at heval
    have hu : iu.mem sCone u := ScaledInterval.mem_inv? hS hu_eq h2y3
    have hu2 : (iu.sq sCone).mem sCone (u ^ 2) := ScaledInterval.mem_sq hS hu
    have hu3 : ((iu.sq sCone).mul sCone iu).mem sCone (u ^ 3) := by
      simpa [pow_succ] using ScaledInterval.mem_mul hS hu2 hu
    have hu4 : ((iu.sq sCone).sq sCone).mem sCone (u ^ 4) := by
      rw [show u ^ 4 = (u ^ 2) ^ 2 by ring]; exact ScaledInterval.mem_sq hS hu2
    have hu5 : (((iu.sq sCone).sq sCone).mul sCone iu).mem sCone (u ^ 5) := by
      rw [show u ^ 5 = u ^ 4 * u by ring]; exact ScaledInterval.mem_mul hS hu4 hu
    have h94 : (ScaledInterval.mk 225000 225000).mem sCone (9 / 4 : ℝ) := by
      rw [ScaledInterval.mem_mk]; dsimp [sCone]; norm_num
    have hpad1 : (ScaledInterval.mk (-2) 2).mem sCone (iteratedDeriv 1 tailLogL L) := by
      rw [ScaledInterval.mem_mk]; dsimp [sCone]; push_cast
      have := abs_lt.mp ht1; constructor <;> linarith
    have hpad2 : (ScaledInterval.mk (-26) 26).mem sCone (iteratedDeriv 2 tailLogL L) := by
      rw [ScaledInterval.mem_mk]; dsimp [sCone]; push_cast
      have := abs_lt.mp ht2; constructor <;> linarith
    have hpad3 : (ScaledInterval.mk (-401) 401).mem sCone (iteratedDeriv 3 tailLogL L) := by
      rw [ScaledInterval.mem_mk]; dsimp [sCone]; push_cast
      have := abs_lt.mp ht3; constructor <;> linarith
    have hpad4 : (ScaledInterval.mk (-5501) 5501).mem sCone (iteratedDeriv 4 tailLogL L) := by
      rw [ScaledInterval.mem_mk]; dsimp [sCone]; push_cast
      have := abs_lt.mp ht4; constructor <;> linarith
    have hpad5 : (ScaledInterval.mk (-70100) 70100).mem sCone (iteratedDeriv 5 tailLogL L) := by
      rw [ScaledInterval.mem_mk]; dsimp [sCone]; push_cast
      have := abs_lt.mp ht5; constructor <;> linarith
    have hp0 : (((ScaledInterval.mk 225000 225000).sub Iy).add (mulNat iu 3) |>.add
        ⟨-2, 2⟩).mem sCone (phaseP L) := by
      rw [← phasePj_zero, phasePj_eq_logPhi1L_add_tailLogL 0 hy32, iteratedDeriv_one_logPhi1L hy32]
      exact ScaledInterval.mem_add
        (ScaledInterval.mem_add (ScaledInterval.mem_sub h94 hy) (mem_mulNat_left 3 hu)) hpad1
    have hp1 : (((Iy.neg.sub (mulNat iu 3)).sub (mulNat (iu.sq sCone) 9)).add
        ⟨-26, 26⟩).mem sCone (phasePj 1 L) := by
      rw [phasePj_eq_logPhi1L_add_tailLogL 1 hy32, iteratedDeriv_two_logPhi1L hy32]
      exact ScaledInterval.mem_add (ScaledInterval.mem_sub
        (ScaledInterval.mem_sub (ScaledInterval.mem_neg hy) (mem_mulNat_left 3 hu))
        (mem_mulNat_left 9 hu2)) hpad2
    have hp2 : ((((Iy.neg.add (mulNat iu 3)).add (mulNat (iu.sq sCone) 27)).add
        (mulNat ((iu.sq sCone).mul sCone iu) 54)).add ⟨-401, 401⟩).mem sCone (phasePj 2 L) := by
      rw [phasePj_eq_logPhi1L_add_tailLogL 2 hy32, iteratedDeriv_three_logPhi1L hy32]
      exact ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_add
        (ScaledInterval.mem_add (ScaledInterval.mem_neg hy) (mem_mulNat_left 3 hu))
        (mem_mulNat_left 27 hu2)) (mem_mulNat_left 54 hu3)) hpad3
    have hp3 : (((((Iy.neg.sub (mulNat iu 3)).sub (mulNat (iu.sq sCone) 63)).sub
        (mulNat ((iu.sq sCone).mul sCone iu) 324)).sub
        (mulNat ((iu.sq sCone).sq sCone) 486)).add ⟨-5501, 5501⟩).mem sCone (phasePj 3 L) := by
      rw [phasePj_eq_logPhi1L_add_tailLogL 3 hy32, iteratedDeriv_four_logPhi1L hy32]
      exact ScaledInterval.mem_add (ScaledInterval.mem_sub (ScaledInterval.mem_sub
        (ScaledInterval.mem_sub (ScaledInterval.mem_sub (ScaledInterval.mem_neg hy)
          (mem_mulNat_left 3 hu)) (mem_mulNat_left 63 hu2))
        (mem_mulNat_left 324 hu3)) (mem_mulNat_left 486 hu4)) hpad4
    have hp4 : ((((((Iy.neg.add (mulNat iu 3)).add (mulNat (iu.sq sCone) 135)).add
        (mulNat ((iu.sq sCone).mul sCone iu) 1350)).add
        (mulNat ((iu.sq sCone).sq sCone) 4860)).add
        (mulNat (((iu.sq sCone).sq sCone).mul sCone iu) 5832)).add
        ⟨-70100, 70100⟩).mem sCone (phasePj 4 L) := by
      rw [phasePj_eq_logPhi1L_add_tailLogL 4 hy32, iteratedDeriv_five_logPhi1L hy32]
      exact ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_add
        (ScaledInterval.mem_add (ScaledInterval.mem_add
          (ScaledInterval.mem_add (ScaledInterval.mem_neg hy) (mem_mulNat_left 3 hu))
          (mem_mulNat_left 135 hu2)) (mem_mulNat_left 1350 hu3))
        (mem_mulNat_left 4860 hu4)) (mem_mulNat_left 5832 hu5)) hpad5
    generalize hP0 : (((ScaledInterval.mk 225000 225000).sub Iy).add (mulNat iu 3) |>.add
      ⟨-2, 2⟩) = p0 at hp0 heval
    generalize hP1 : (((Iy.neg.sub (mulNat iu 3)).sub (mulNat (iu.sq sCone) 9)).add
      ⟨-26, 26⟩) = p1 at hp1 heval
    generalize hP2 : ((((Iy.neg.add (mulNat iu 3)).add (mulNat (iu.sq sCone) 27)).add
      (mulNat ((iu.sq sCone).mul sCone iu) 54)).add ⟨-401, 401⟩) = p2 at hp2 heval
    generalize hP3 : (((((Iy.neg.sub (mulNat iu 3)).sub (mulNat (iu.sq sCone) 63)).sub
      (mulNat ((iu.sq sCone).mul sCone iu) 324)).sub
      (mulNat ((iu.sq sCone).sq sCone) 486)).add ⟨-5501, 5501⟩) = p3 at hp3 heval
    generalize hP4 : ((((((Iy.neg.add (mulNat iu 3)).add (mulNat (iu.sq sCone) 135)).add
      (mulNat ((iu.sq sCone).mul sCone iu) 1350)).add
      (mulNat ((iu.sq sCone).sq sCone) 4860)).add
      (mulNat (((iu.sq sCone).sq sCone).mul sCone iu) 5832)).add ⟨-70100, 70100⟩) = p4 at hp4 heval
    have hp02 : (p0.sq sCone).mem sCone (phaseP L ^ 2) := ScaledInterval.mem_sq hS hp0
    have hp03 : ((p0.sq sCone).mul sCone p0).mem sCone (phaseP L ^ 3) := by
      simpa [pow_succ] using ScaledInterval.mem_mul hS hp02 hp0
    have hp12 : (p1.sq sCone).mem sCone (phasePj 1 L ^ 2) := ScaledInterval.mem_sq hS hp1
    have hp13 : ((p1.sq sCone).mul sCone p1).mem sCone (phasePj 1 L ^ 3) := by
      simpa [pow_succ] using ScaledInterval.mem_mul hS hp12 hp1
    have hp14 : ((p1.sq sCone).sq sCone).mem sCone (phasePj 1 L ^ 4) := by
      rw [show phasePj 1 L ^ 4 = (phasePj 1 L ^ 2) ^ 2 by ring]; exact ScaledInterval.mem_sq hS hp12
    cases hC : (p0.sq sCone).neg.div? sCone p1 with
    | none => rw [hC] at heval; simp at heval
    | some c0 =>
      cases hAl : (p0.mul sCone p2).div? sCone (p1.sq sCone) with
      | none => rw [hC, hAl] at heval; simp at heval
      | some al0 =>
        cases hBe : ((p0.sq sCone).mul sCone p3).div? sCone ((p1.sq sCone).mul sCone p1) with
        | none => rw [hC, hAl, hBe] at heval; simp at heval
        | some be0 =>
          cases hGa : (((p0.sq sCone).mul sCone p0).mul sCone p4).div? sCone
              ((p1.sq sCone).sq sCone) with
          | none => rw [hC, hAl, hBe, hGa] at heval; simp at heval
          | some ga0 =>
            rw [hC, hAl, hBe, hGa] at heval
            simp only [Option.some.injEq, Prod.mk.injEq] at heval
            rcases heval with ⟨rfl, rfl, rfl, rfl⟩
            refine ⟨?_, ?_, ?_, ?_⟩
            · rw [normC_def]
              exact ScaledInterval.mem_div? hS hC (ScaledInterval.mem_neg hp02) hp1
            · rw [normAlpha_def]
              exact ScaledInterval.mem_div? hS hAl (ScaledInterval.mem_mul hS hp0 hp2) hp12
            · rw [normBeta_def]
              exact ScaledInterval.mem_div? hS hBe (ScaledInterval.mem_mul hS hp02 hp3) hp13
            · rw [normGamma_def]
              exact ScaledInterval.mem_div? hS hGa (ScaledInterval.mem_mul hS hp03 hp4) hp14

private lemma mem_evalFPtIv {ivC ivAl ivBe d : ScaledInterval} {L δ : ℝ}
    (hC : ivC.mem sCone (normC L)) (hAl : ivAl.mem sCone (normAlpha L))
    (hBe : ivBe.mem sCone (normBeta L)) (hd : d.mem sCone δ) :
    (evalFPtIv ivC ivAl ivBe d).mem sCone (quarticF δ L) := by
  have hS : 0 < sCone := by decide
  rw [evalFPtIv, forceIv_eq, forceIv_eq, forceIv_eq, quarticF_def]
  have hd2 : (d.sq sCone).mem sCone (δ ^ 2) := ScaledInterval.mem_sq hS hd
  have hd3 : ((d.sq sCone).mul sCone d).mem sCone (δ ^ 3) := by
    simpa [pow_succ] using ScaledInterval.mem_mul hS hd2 hd
  have homd : ((ScaledInterval.ofInt sCone 1).sub d).mem sCone (1 - δ) :=
    ScaledInterval.mem_sub (by simpa using ScaledInterval.mem_ofInt hS 1) hd
  have h1 : (mulNat ((d.sq sCone).mul sCone
      (((ScaledInterval.ofInt sCone 1).sub d).sq sCone)) 6).mem sCone
        (6 * δ ^ 2 * (1 - δ) ^ 2) := by
    rw [mul_assoc]
    exact mem_mulNat_left 6 (ScaledInterval.mem_mul hS hd2 (ScaledInterval.mem_sq hS homd))
  have h2 : (mulNat (ivC.mul sCone ((d.sq sCone).mul sCone d)) 2).mem sCone
      (2 * normC L * δ ^ 3) := by
    rw [mul_assoc]; exact mem_mulNat_left 2 (ScaledInterval.mem_mul hS hC hd3)
  exact ScaledInterval.mem_sub (ScaledInterval.mem_add (ScaledInterval.mem_sub h1 h2)
    (ScaledInterval.mem_mul hS hBe hd)) (ScaledInterval.mem_sq hS hAl)

private lemma mem_evalFCenteredIv {ivC ivAl ivBe Id ivF : ScaledInterval} {L δ : ℝ}
    (hC : ivC.mem sCone (normC L)) (hAl : ivAl.mem sCone (normAlpha L))
    (hBe : ivBe.mem sCone (normBeta L)) (hd : Id.mem sCone δ)
    (heval : evalFCenteredIv ivC ivAl ivBe Id = some ivF) :
    ivF.mem sCone (quarticF δ L) := by
  have hS : 0 < sCone := by decide
  have hS' : (0 : ℝ) < sCone := Nat.cast_pos.mpr hS
  rw [evalFCenteredIv] at heval
  split_ifs at heval with hlo0
  simp only [forceIv_eq, Option.some.injEq] at heval
  subst heval
  have hle : Id.lo ≤ Id.hi :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hS').mp (le_trans hd.1 hd.2))
  set m : ℤ := (Id.lo + Id.hi) / 2
  set mR : ℝ := (m : ℝ) / sCone
  have hm_lo : Id.lo ≤ m := by omega
  have hm_hi : m ≤ Id.hi := by omega
  have hm_mem : Id.mem sCone mR :=
    ⟨(div_le_div_iff_of_pos_right hS').mpr (by exact_mod_cast hm_lo),
      (div_le_div_iff_of_pos_right hS').mpr (by exact_mod_cast hm_hi)⟩
  have hdm : (ScaledInterval.mk m m).mem sCone mR := ⟨le_rfl, le_rfl⟩
  have hdiff : (ScaledInterval.mk (Id.lo - m) (Id.hi - m)).mem sCone (δ - mR) := by
    rw [ScaledInterval.mem_mk]; push_cast
    rw [sub_div, sub_div]; exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  have hfm := mem_evalFPtIv hC hAl hBe hdm
  have hd2_dd : (Id.sq sCone).mem sCone (δ ^ 2) := ScaledInterval.mem_sq hS hd
  have hd2_dm : (Id.sq sCone).mem sCone (δ * mR) := mem_sq_mul hS hlo0 hd hm_mem
  have hd2_mm : (Id.sq sCone).mem sCone (mR ^ 2) := ScaledInterval.mem_sq hS hm_mem
  have hs1 : (mulNat Id 2).mem sCone (δ + mR) := mem_mulNat_sum2 hd hm_mem
  have hs2 : (mulNat (Id.sq sCone) 3).mem sCone (δ ^ 2 + δ * mR + mR ^ 2) :=
    mem_mulNat_sum3 hd2_dd hd2_dm hd2_mm
  have hd3_1 : ((Id.sq sCone).mul sCone Id).mem sCone (δ ^ 3) := by
    simpa [pow_succ] using ScaledInterval.mem_mul hS hd2_dd hd
  have hd3_2 : ((Id.sq sCone).mul sCone Id).mem sCone (δ ^ 2 * mR) :=
    ScaledInterval.mem_mul hS hd2_dd hm_mem
  have hd3_3 : ((Id.sq sCone).mul sCone Id).mem sCone (δ * mR ^ 2) := by
    rw [show δ * mR ^ 2 = (δ * mR) * mR by ring]
    exact ScaledInterval.mem_mul hS hd2_dm hm_mem
  have hd3_4 : ((Id.sq sCone).mul sCone Id).mem sCone (mR ^ 3) := by
    simpa [pow_succ] using ScaledInterval.mem_mul hS hd2_mm hm_mem
  have hs3 : (mulNat ((Id.sq sCone).mul sCone Id) 4).mem sCone
      (δ ^ 3 + δ ^ 2 * mR + δ * mR ^ 2 + mR ^ 3) :=
    mem_mulNat_sum4 hd3_1 hd3_2 hd3_3 hd3_4
  have hc2 : ((ScaledInterval.ofInt sCone 12).add (mulNat ivC 2)).mem sCone
      (12 + 2 * normC L) :=
    ScaledInterval.mem_add (by simpa using ScaledInterval.mem_ofInt hS 12) (mem_mulNat_left 2 hC)
  have hslope := ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_sub
    (mem_mulNat_left 6 hs3) (ScaledInterval.mem_mul hS hc2 hs2)) (mem_mulNat_left 6 hs1)) hBe
  have halg : quarticF δ L = quarticF mR L +
      (6 * (δ ^ 3 + δ ^ 2 * mR + δ * mR ^ 2 + mR ^ 3) -
        (12 + 2 * normC L) * (δ ^ 2 + δ * mR + mR ^ 2) + 6 * (δ + mR) + normBeta L) *
        (δ - mR) := by
    rw [quarticF_def, quarticF_def]; ring
  rw [halg]
  exact ScaledInterval.mem_add hfm (ScaledInterval.mem_mul hS hslope hdiff)

private lemma coneGammaC_expand {C α δ : ℝ} (hδ : δ ≠ 0) :
    coneGammaC C δ (α / δ) =
      ((4 * C + 54) * δ ^ 3 - 18 * δ ^ 4 - (4 * C + 18 * α + 54) * δ ^ 2 +
        (8 * (C * α) + 36 * α + 18) * δ - (α ^ 2 + 18 * α)) + (α ^ 2 / δ + α ^ 3 / δ ^ 2) := by
  rw [coneGammaC_def]; field_simp [hδ]; ring

private lemma mem_evalGPtIv {ivC ivAl d ivG : ScaledInterval} {C α δ : ℝ}
    (hC : ivC.mem sCone C) (hAl : ivAl.mem sCone α) (hd : d.mem sCone δ) (hδ : δ ≠ 0)
    (heval : evalGPtIv ivC ivAl d = some ivG) :
    ivG.mem sCone (coneGammaC C δ (α / δ)) := by
  have hS : 0 < sCone := by decide
  rw [evalGPtIv] at heval; simp only [forceIv_eq] at heval
  have hal2 : (ivAl.sq sCone).mem sCone (α ^ 2) := ScaledInterval.mem_sq hS hAl
  have hal3 : ((ivAl.sq sCone).mul sCone ivAl).mem sCone (α ^ 3) := by
    simpa [pow_succ] using ScaledInterval.mem_mul hS hal2 hAl
  have hd2 : (d.sq sCone).mem sCone (δ ^ 2) := ScaledInterval.mem_sq hS hd
  have hd3 : ((d.sq sCone).mul sCone d).mem sCone (δ ^ 3) := by
    simpa [pow_succ] using ScaledInterval.mem_mul hS hd2 hd
  have hd4 : ((d.sq sCone).sq sCone).mem sCone (δ ^ 4) := by
    rw [show δ ^ 4 = (δ ^ 2) ^ 2 by ring]; exact ScaledInterval.mem_sq hS hd2
  cases hr1 : (ivAl.sq sCone).div? sCone d with
  | none => rw [hr1] at heval; simp at heval
  | some r1 =>
    cases hr2 : ((ivAl.sq sCone).mul sCone ivAl).div? sCone (d.sq sCone) with
    | none => rw [hr1, hr2] at heval; simp at heval
    | some r2 =>
      rw [hr1, hr2] at heval
      simp only [Option.some.injEq] at heval
      subst heval
      have hc3 := ScaledInterval.mem_add (mem_mulNat_left 4 hC)
        (by simpa using ScaledInterval.mem_ofInt hS 54)
      have hc2 := ScaledInterval.mem_add
        (ScaledInterval.mem_add (mem_mulNat_left 4 hC) (mem_mulNat_left 18 hAl))
        (by simpa using ScaledInterval.mem_ofInt hS 54)
      have hc1 := ScaledInterval.mem_add
        (ScaledInterval.mem_add (mem_mulNat_left 8 (ScaledInterval.mem_mul hS hC hAl))
          (mem_mulNat_left 36 hAl)) (by simpa using ScaledInterval.mem_ofInt hS 18)
      have hc0 := ScaledInterval.mem_add hal2 (mem_mulNat_left 18 hAl)
      have hpoly := ScaledInterval.mem_sub (ScaledInterval.mem_add (ScaledInterval.mem_sub
        (ScaledInterval.mem_sub (ScaledInterval.mem_mul hS hc3 hd3) (mem_mulNat_left 18 hd4))
        (ScaledInterval.mem_mul hS hc2 hd2)) (ScaledInterval.mem_mul hS hc1 hd)) hc0
      have hrat := ScaledInterval.mem_add (ScaledInterval.mem_div? hS hr1 hal2 hd)
        (ScaledInterval.mem_div? hS hr2 hal3 hd2)
      rw [coneGammaC_expand hδ]
      exact ScaledInterval.mem_add hpoly hrat

private lemma mem_evalMarginCenteredIv {ivC ivAl ivGa Id ivM : ScaledInterval} {C α γ δ : ℝ}
    (hC : ivC.mem sCone C) (hAl : ivAl.mem sCone α) (hGa : ivGa.mem sCone γ)
    (hd : Id.mem sCone δ) (heval : evalMarginCenteredIv ivC ivAl ivGa Id = some ivM) :
    0 < δ ∧ ivM.mem sCone (coneGammaC C δ (α / δ) - γ) := by
  have hS : 0 < sCone := by decide
  have hS' : (0 : ℝ) < sCone := Nat.cast_pos.mpr hS
  rw [evalMarginCenteredIv] at heval
  split_ifs at heval with hlo0
  have hδ_pos : 0 < δ := lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hlo0) hS') hd.1
  have hle : Id.lo ≤ Id.hi :=
    Int.cast_le.mp ((div_le_div_iff_of_pos_right hS').mp (le_trans hd.1 hd.2))
  set m : ℤ := (Id.lo + Id.hi) / 2
  set mR : ℝ := (m : ℝ) / sCone
  have hm_lo : Id.lo ≤ m := by omega
  have hm_hi : m ≤ Id.hi := by omega
  have hm_pos : 0 < mR := div_pos (Int.cast_pos.mpr (by omega)) hS'
  have hm_mem : Id.mem sCone mR :=
    ⟨(div_le_div_iff_of_pos_right hS').mpr (by exact_mod_cast hm_lo),
      (div_le_div_iff_of_pos_right hS').mpr (by exact_mod_cast hm_hi)⟩
  have hdm : (ScaledInterval.mk m m).mem sCone mR := ⟨le_rfl, le_rfl⟩
  have hdiff : (ScaledInterval.mk (Id.lo - m) (Id.hi - m)).mem sCone (δ - mR) := by
    rw [ScaledInterval.mem_mk]; push_cast
    rw [sub_div, sub_div]; exact ⟨by linarith [hd.1], by linarith [hd.2]⟩
  dsimp only at heval
  cases hgm : evalGPtIv ivC ivAl ⟨m, m⟩ with
  | none => rw [hgm] at heval; simp at heval
  | some gm =>
    rw [hgm] at heval; simp only [forceIv_eq] at heval
    have hgm_mem := mem_evalGPtIv hC hAl hdm hm_pos.ne' hgm
    have hal2 : (ivAl.sq sCone).mem sCone (α ^ 2) := ScaledInterval.mem_sq hS hAl
    have hal3 : ((ivAl.sq sCone).mul sCone ivAl).mem sCone (α ^ 3) := by
      simpa [pow_succ] using ScaledInterval.mem_mul hS hal2 hAl
    have hd2_dd : (Id.sq sCone).mem sCone (δ ^ 2) := ScaledInterval.mem_sq hS hd
    have hd2_dm : (Id.sq sCone).mem sCone (δ * mR) := mem_sq_mul hS hlo0.le hd hm_mem
    have hd2_mm : (Id.sq sCone).mem sCone (mR ^ 2) := ScaledInterval.mem_sq hS hm_mem
    have hd3_1 : ((Id.sq sCone).mul sCone Id).mem sCone (δ ^ 3) := by
      simpa [pow_succ] using ScaledInterval.mem_mul hS hd2_dd hd
    have hd3_2 : ((Id.sq sCone).mul sCone Id).mem sCone (δ ^ 2 * mR) :=
      ScaledInterval.mem_mul hS hd2_dd hm_mem
    have hd3_3 : ((Id.sq sCone).mul sCone Id).mem sCone (δ * mR ^ 2) := by
      rw [show δ * mR ^ 2 = (δ * mR) * mR by ring]
      exact ScaledInterval.mem_mul hS hd2_dm hm_mem
    have hd3_4 : ((Id.sq sCone).mul sCone Id).mem sCone (mR ^ 3) := by
      simpa [pow_succ] using ScaledInterval.mem_mul hS hd2_mm hm_mem
    cases hq1 : (ivAl.sq sCone).div? sCone (Id.sq sCone) with
    | none => rw [hq1] at heval; simp at heval
    | some q1 =>
      cases hq2 : ((ivAl.sq sCone).mul sCone ivAl).div? sCone
          ((Id.sq sCone).mul sCone Id) with
      | none => rw [hq1, hq2] at heval; simp at heval
      | some q2 =>
        rw [hq1, hq2] at heval
        simp only [Option.some.injEq] at heval
        subst heval
        refine ⟨hδ_pos, ?_⟩
        have hs1 := mem_mulNat_sum2 hd hm_mem
        have hs2 := mem_mulNat_sum3 hd2_dd hd2_dm hd2_mm
        have hs3 := mem_mulNat_sum4 hd3_1 hd3_2 hd3_3 hd3_4
        have hq1_mem : q1.mem sCone (α ^ 2 / (δ * mR)) :=
          ScaledInterval.mem_div? hS hq1 hal2 hd2_dm
        have hq2_a : q2.mem sCone (α ^ 3 / (δ ^ 2 * mR)) :=
          ScaledInterval.mem_div? hS hq2 hal3 hd3_2
        have hq2_b : q2.mem sCone (α ^ 3 / (δ * mR ^ 2)) :=
          ScaledInterval.mem_div? hS hq2 hal3 hd3_3
        have hq2_sum : (mulNat q2 2).mem sCone
            (α ^ 3 / (δ ^ 2 * mR) + α ^ 3 / (δ * mR ^ 2)) :=
          mem_mulNat_sum2 hq2_a hq2_b
        have hc3 := ScaledInterval.mem_add (mem_mulNat_left 4 hC)
          (by simpa using ScaledInterval.mem_ofInt hS 54)
        have hc2 := ScaledInterval.mem_add
          (ScaledInterval.mem_add (mem_mulNat_left 4 hC) (mem_mulNat_left 18 hAl))
          (by simpa using ScaledInterval.mem_ofInt hS 54)
        have hc1 := ScaledInterval.mem_add
          (ScaledInterval.mem_add (mem_mulNat_left 8 (ScaledInterval.mem_mul hS hC hAl))
            (mem_mulNat_left 36 hAl)) (by simpa using ScaledInterval.mem_ofInt hS 18)
        have hslope := ScaledInterval.mem_sub (ScaledInterval.mem_sub (ScaledInterval.mem_add
          (ScaledInterval.mem_sub (ScaledInterval.mem_sub (ScaledInterval.mem_mul hS hc3 hs2)
            (mem_mulNat_left 18 hs3)) (ScaledInterval.mem_mul hS hc2 hs1)) hc1) hq1_mem) hq2_sum
        have halg : coneGammaC C δ (α / δ) = coneGammaC C mR (α / mR) +
            ((4 * C + 54) * (δ ^ 2 + δ * mR + mR ^ 2) -
              18 * (δ ^ 3 + δ ^ 2 * mR + δ * mR ^ 2 + mR ^ 3) -
              (4 * C + 18 * α + 54) * (δ + mR) + (8 * (C * α) + 36 * α + 18) -
              α ^ 2 / (δ * mR) - (α ^ 3 / (δ ^ 2 * mR) + α ^ 3 / (δ * mR ^ 2))) * (δ - mR) := by
          rw [coneGammaC_expand hδ_pos.ne', coneGammaC_expand hm_pos.ne']
          field_simp [hδ_pos.ne', hm_pos.ne']; ring
        rw [halg]
        exact ScaledInterval.mem_sub
          (ScaledInterval.mem_add hgm_mem (ScaledInterval.mem_mul hS hslope hdiff)) hGa

/-- **Certified all-contact cone margin**: on $5.68 \le \pi e^L \le 7.00$ and $0 \le \delta \le 1$,
every solution of the contact equation $\mathcal{F}(\delta; L) = 0$ satisfies $\delta > 0$ and
$$\Gamma_{C(L)}(\delta, \alpha(L) / \delta) - \gamma(L) > 0.18957.$$ -/
theorem cone_contact_margin_cert {L δ : ℝ}
    (hy1 : (568 / 100 : ℝ) ≤ Real.pi * Real.exp L)
    (hy2 : Real.pi * Real.exp L ≤ 7)
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hF : quarticF δ L = 0) :
    0 < δ ∧ (18957 / 100000 : ℝ) < coneGammaC (normC L) δ (normAlpha L / δ) - normGamma L := by
  have hS : 0 < sCone := by decide
  have hS' : (0 : ℝ) < sCone := Nat.cast_pos.mpr hS
  refine bisect2D_sound (Sx := sCone) (Sy := sCone)
    (P := fun y δ' ↦ Real.pi * Real.exp L = y → quarticF δ' L = 0 →
      0 < δ' ∧ (18957 / 100000 : ℝ) < coneGammaC (normC L) δ' (normAlpha L / δ') - normGamma L)
    (fun Iy Id hchk y δ' hyM hdM hyEq hF' ↦ ?_) cone_bisect_ok
    (by dsimp [sCone]; norm_num; linarith) (by dsimp [sCone]; norm_num; linarith)
    (by dsimp [sCone]; norm_num; linarith) (by dsimp [sCone]; norm_num; linarith) rfl hF
  subst hyEq
  rw [checkConeBox] at hchk
  cases hinv : evalInvariantsIv Iy with
  | none => rw [hinv] at hchk; simp at hchk
  | some inv =>
    rcases inv with ⟨ivC, ivAl, ivBe, ivGa⟩
    rw [hinv] at hchk
    dsimp only at hchk
    obtain ⟨hC, hAl, hBe, hGa⟩ := mem_evalInvariantsIv hy1 hyM hinv
    cases hFc : evalFCenteredIv ivC ivAl ivBe Id with
    | none => rw [hFc] at hchk; simp at hchk
    | some ivF =>
      rw [hFc] at hchk
      dsimp only at hchk
      have hF_mem := mem_evalFCenteredIv hC hAl hBe hdM hFc
      by_cases hzero : ivF.hi < 0 ∨ 0 < ivF.lo
      · rcases hzero with hlt | hgt
        · have hneg : quarticF δ' L < 0 :=
            lt_of_le_of_lt hF_mem.2 (div_neg_of_neg_of_pos (Int.cast_lt_zero.mpr hlt) hS')
          linarith
        · have hpos : 0 < quarticF δ' L :=
            lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hgt) hS') hF_mem.1
          linarith
      · have hcond : (decide (ivF.hi < 0) || decide (0 < ivF.lo)) = false := by
          rw [Bool.or_eq_false_iff, decide_eq_false_iff_not, decide_eq_false_iff_not]
          exact not_or.mp hzero
        simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hchk
        cases hMc : evalMarginCenteredIv ivC ivAl ivGa Id with
        | none => rw [hMc] at hchk; simp at hchk
        | some ivM =>
          rw [hMc] at hchk
          dsimp only at hchk
          rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hchk
          obtain ⟨hδ_pos, hM_mem⟩ := mem_evalMarginCenteredIv hC hAl hGa hdM hMc
          refine ⟨hδ_pos, lt_of_lt_of_le ?_ hM_mem.1⟩
          rw [show (18957 / 100000 : ℝ) = (18957 : ℝ) / sCone by norm_num [sCone]]
          exact (div_lt_div_iff_of_pos_right hS').mpr (by exact_mod_cast hchk.2)

/-! ### 3. First-Contact Barrier Argument on $[0.5932, 0.80]$ -/

private lemma compact_interval_props {x : ℝ} (hx0 : (5932 / 10000 : ℝ) ≤ x) (hx1 : x ≤ 8 / 10) :
    0 < x ∧ (568 / 100 : ℝ) ≤ Real.pi * Real.exp x ∧ Real.pi * Real.exp x ≤ 7 ∧
      0 < firstLevelH x ∧ clockDefectDelta x ∈ Set.Ioo 0 1 := by
  have hx_pos : 0 < x := by linarith
  have hy1 : (568 / 100 : ℝ) ≤ Real.pi * Real.exp x :=
    le_trans pi_mul_exp_handoff_ge
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx0) Real.pi_pos.le)
  have hy2 : Real.pi * Real.exp x ≤ 7 :=
    le_trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx1) Real.pi_pos.le)
      (by linarith [pi_mul_exp_080_lt])
  have hB0 : 0 < firstLevelB0 (x / 4) := firstLevelB0_pos_of_ge_handoff (by linarith)
  rw [firstLevelB0_eq_four_mul_L_mul_H hx_pos] at hB0
  have hH : 0 < firstLevelH x := by nlinarith
  exact ⟨hx_pos, hy1, hy2, hH, clockDefectDelta_mem_Ioo hx_pos hH⟩

/-- **First-contact cone barrier**: along the physical Jacobi orbit,
$\mathcal{F}(\delta(L); L) < 0$ for all $L \in [0.5932, 0.80]$. -/
theorem quarticF_neg_on_compact_interval {L : ℝ}
    (hL0 : (5932 / 10000 : ℝ) ≤ L) (hL1 : L ≤ 8 / 10) :
    quarticF (clockDefectDelta L) L < 0 := by
  set L₀ : ℝ := 5932 / 10000
  set g : ℝ → ℝ := fun x ↦ quarticF (clockDefectDelta x) x
  have hg_cd : ContDiffOn ℝ ⊤ g (Set.Ioi 0) := by
    have hfun : g = fun x ↦ 6 * clockDefectDelta x ^ 2 * (1 - clockDefectDelta x) ^ 2 -
        2 * normC x * clockDefectDelta x ^ 3 + normBeta x * clockDefectDelta x -
        normAlpha x ^ 2 := funext fun x ↦ quarticF_def (clockDefectDelta x) x
    rw [hfun]
    exact (((((contDiffOn_const.mul (contDiffOn_clockDefectDelta.pow 2)).mul
      ((contDiffOn_const.sub contDiffOn_clockDefectDelta).pow 2)).sub
      ((contDiffOn_const.mul contDiffOn_normC).mul (contDiffOn_clockDefectDelta.pow 3))).add
      (contDiffOn_normBeta.mul contDiffOn_clockDefectDelta)).sub
      (contDiffOn_normAlpha.pow 2))
  have hg_L0 : g L₀ < 0 := by
    have hprops := compact_interval_props (x := L₀) le_rfl (by dsimp [L₀]; norm_num)
    have hloc := local_certificate_main (t := (L₀ / 4) ^ 2) (by dsimp [L₀]; positivity)
      (by dsimp [L₀]; norm_num)
    exact (deriv_deriv_log_laguerreF_neg_iff_quarticF_neg hprops.1 hprops.2.2.2.1).mp hloc
  by_contra hnot
  push Not at hnot
  set S : Set ℝ := Set.Icc L₀ (8 / 10) ∩ g ⁻¹' Set.Ici 0
  have hS_ne : S.Nonempty := ⟨L, ⟨hL0, hL1⟩, hnot⟩
  have hS_bdd : BddBelow S := ⟨L₀, fun _ hx ↦ hx.1.1⟩
  have hS_closed : IsClosed S := by
    have hcont : ContinuousOn g (Set.Icc L₀ (8 / 10)) :=
      hg_cd.continuousOn.mono fun x hx ↦ show (0 : ℝ) < x by dsimp [L₀] at hx; linarith [hx.1]
    exact hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  set Lstar : ℝ := sInf S
  have hLstar_mem : Lstar ∈ S := hS_closed.csInf_mem hS_ne hS_bdd
  have hLstar_lo : L₀ ≤ Lstar := hLstar_mem.1.1
  have hLstar_hi : Lstar ≤ 8 / 10 := hLstar_mem.1.2
  have hg_Lstar_nn : 0 ≤ g Lstar := hLstar_mem.2
  have hL0_lt : L₀ < Lstar := lt_of_le_of_ne hLstar_lo fun heq ↦ by linarith [heq ▸ hg_L0]
  have hg_lt : ∀ x, L₀ ≤ x → x < Lstar → g x < 0 := fun x hx0 hx1 ↦ by
    by_contra hgx
    push Not at hgx
    have hx_mem : x ∈ S := ⟨⟨hx0, le_trans hx1.le hLstar_hi⟩, hgx⟩
    linarith [csInf_le hS_bdd hx_mem]
  obtain ⟨hpos, hy1, hy2, hH, hδ_mem⟩ := compact_interval_props hLstar_lo hLstar_hi
  have hg_contAt : ContinuousAt g Lstar :=
    hg_cd.continuousOn.continuousAt (isOpen_Ioi.mem_nhds hpos)
  have hg_Lstar_eq : g Lstar = 0 := by
    refine le_antisymm ?_ hg_Lstar_nn
    by_contra hgt
    push Not at hgt
    have hev : ∀ᶠ x in 𝓝 Lstar, 0 < g x := hg_contAt.eventually (isOpen_Ioi.mem_nhds hgt)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
    set x := max L₀ (Lstar - ε / 2)
    have hx_ge : L₀ ≤ x := le_max_left _ _
    have hx_lt : x < Lstar := max_lt hL0_lt (by linarith)
    have hx_dist : dist x Lstar < ε := by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
      have h1 : Lstar - ε / 2 ≤ x := le_max_right _ _
      linarith
    linarith [hg_lt x hx_ge hx_lt, hball hx_dist]
  have hmargin := (cone_contact_margin_cert hy1 hy2 hδ_mem.1.le hδ_mem.2.le hg_Lstar_eq).2
  have hderiv_neg : deriv g Lstar < 0 := by
    have hnd := cone_contact_normal_deriv hpos hH hg_Lstar_eq
    have hω : 0 < normOmega Lstar := normOmega_pos hpos
    have hprod : deriv g Lstar / normOmega Lstar < 0 := by
      rw [hnd]
      exact mul_neg_of_pos_of_neg hδ_mem.1 (by linarith)
    exact (div_lt_iff₀ hω).mp hprod |> fun h ↦ by linarith
  have hda : HasDerivAt g (deriv g Lstar) Lstar :=
    ((hg_cd.differentiableOn (by simp)).differentiableAt (isOpen_Ioi.mem_nhds hpos)).hasDerivAt
  have hev : ∀ᶠ x in 𝓝[≠] Lstar, slope g Lstar x < 0 :=
    (hasDerivAt_iff_tendsto_slope.mp hda).eventually (isOpen_Iio.mem_nhds hderiv_neg)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
  obtain ⟨ε, hε, hball⟩ := hev
  set x := max L₀ (Lstar - ε / 2)
  have hx_ge : L₀ ≤ x := le_max_left _ _
  have hx_lt : x < Lstar := max_lt hL0_lt (by linarith)
  have hx_dist : dist x Lstar < ε := by
    rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx_lt)]
    have h1 : Lstar - ε / 2 ≤ x := le_max_right _ _
    linarith
  have hlt0 := hball hx_dist hx_lt.ne
  rw [slope_def_field, hg_Lstar_eq, sub_zero] at hlt0
  have hpos_div : 0 < g x / (x - Lstar) :=
    div_pos_of_neg_of_neg (hg_lt x hx_ge hx_lt) (sub_neg.mpr hx_lt)
  linarith

end Papers.arxiv_2608_19160
