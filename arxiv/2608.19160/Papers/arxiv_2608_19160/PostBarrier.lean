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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2608_19160.ConeAlgebra
public import Papers.arxiv_2608_19160.DirectTail

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Papers.arxiv_2608_19160.IntervalCert

/-!
# Section 5.7: Post-Barrier Monotonicity and Anchor

This module establishes the post-barrier monotonicity theorem and the $L = 0.80$ anchor for the
normalized quartic functional $\mathcal{F}(\delta; L)$ in Proof II:

- Exact closed forms for the first-summand logarithmic derivatives
  $\overline{P}_j(y) = (\log \phi_1(L/4))^{(j+1)}$ ($0 \le j \le 4$) in terms of $y = \pi e^L$
  and $u = (2y - 3)^{-1}$, together with the splitting
  $P_j(L) = \overline{P}_j(y) + \ell^{(j+1)}(L)$.
- **Finite post-barrier interval**: adaptive 1D scaled-interval verification on $6.99 \le y \le 20$
  that $\mathsf{A}, \mathsf{B}, \mathsf{D} > 0$ and $27 \mathsf{A} \mathsf{D}^2 - 4 \mathsf{B}^3 >
  28.39$, yielding $\partial_L \mathcal{F}(\delta; L) < 0$ for all $\delta \ge 0$.
- **Analytic large-$y$ monotonicity**: exact shifted-polynomial first-summand estimates and
  algebraic perturbation propagation for all $y \ge 20$, giving $\mathsf{A} \ge y/2$,
  $3/y < \mathsf{B} < 6/y$, $\mathsf{D} \ge 3/y$, and $\partial_L \mathcal{F}(\delta; L) < 0$.
- **Barrier anchor and global bound**: certified Horner-interval bound
  $\mathcal{F}(\delta; 0.80) < -0.04482$ on $0 \le \delta \le 1$, combined with strict
  monotonicity in $L$ to yield $\mathcal{F}(\delta; L) < 0$ for all $0 \le \delta \le 1$ and
  $L \ge 0.80$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology

/-! ### 1. Exact First-Summand $L$-Derivatives and Splitting Identities -/

/-- First-summand first logarithmic derivative $\overline{P}(y) = 9/4 - y + 3(2y - 3)^{-1}$. -/
noncomputable def firstPBar0 (y : ℝ) : ℝ :=
  9 / 4 - y + 3 * (2 * y - 3)⁻¹

/-- Definitional expansion of `firstPBar0`. -/
theorem firstPBar0_def (y : ℝ) : firstPBar0 y = 9 / 4 - y + 3 * (2 * y - 3)⁻¹ := by rfl

/-- First-summand second logarithmic derivative
$\overline{P}_1(y) = -y - 3 u - 9 u^2$ with $u = (2y - 3)^{-1}$. -/
noncomputable def firstPBar1 (y : ℝ) : ℝ :=
  -y - 3 * (2 * y - 3)⁻¹ - 9 * ((2 * y - 3)⁻¹) ^ 2

/-- Definitional expansion of `firstPBar1`. -/
theorem firstPBar1_def (y : ℝ) :
    firstPBar1 y = -y - 3 * (2 * y - 3)⁻¹ - 9 * ((2 * y - 3)⁻¹) ^ 2 := by rfl

/-- First-summand third logarithmic derivative
$\overline{P}_2(y) = -y + 3 u + 27 u^2 + 54 u^3$ with $u = (2y - 3)^{-1}$. -/
noncomputable def firstPBar2 (y : ℝ) : ℝ :=
  -y + 3 * (2 * y - 3)⁻¹ + 27 * ((2 * y - 3)⁻¹) ^ 2 + 54 * ((2 * y - 3)⁻¹) ^ 3

/-- Definitional expansion of `firstPBar2`. -/
theorem firstPBar2_def (y : ℝ) :
    firstPBar2 y =
      -y + 3 * (2 * y - 3)⁻¹ + 27 * ((2 * y - 3)⁻¹) ^ 2 + 54 * ((2 * y - 3)⁻¹) ^ 3 := by rfl

/-- First-summand fourth logarithmic derivative
$\overline{P}_3(y) = -y - 3 u - 63 u^2 - 324 u^3 - 486 u^4$ with $u = (2y - 3)^{-1}$. -/
noncomputable def firstPBar3 (y : ℝ) : ℝ :=
  -y - 3 * (2 * y - 3)⁻¹ - 63 * ((2 * y - 3)⁻¹) ^ 2 -
    324 * ((2 * y - 3)⁻¹) ^ 3 - 486 * ((2 * y - 3)⁻¹) ^ 4

/-- Definitional expansion of `firstPBar3`. -/
theorem firstPBar3_def (y : ℝ) :
    firstPBar3 y =
      -y - 3 * (2 * y - 3)⁻¹ - 63 * ((2 * y - 3)⁻¹) ^ 2 -
        324 * ((2 * y - 3)⁻¹) ^ 3 - 486 * ((2 * y - 3)⁻¹) ^ 4 := by rfl

/-- First-summand fifth logarithmic derivative
$\overline{P}_4(y) = -y + 3 u + 135 u^2 + 1350 u^3 + 4860 u^4 + 5832 u^5$
with $u = (2y - 3)^{-1}$. -/
noncomputable def firstPBar4 (y : ℝ) : ℝ :=
  -y + 3 * (2 * y - 3)⁻¹ + 135 * ((2 * y - 3)⁻¹) ^ 2 +
    1350 * ((2 * y - 3)⁻¹) ^ 3 + 4860 * ((2 * y - 3)⁻¹) ^ 4 +
    5832 * ((2 * y - 3)⁻¹) ^ 5

/-- Definitional expansion of `firstPBar4`. -/
theorem firstPBar4_def (y : ℝ) :
    firstPBar4 y =
      -y + 3 * (2 * y - 3)⁻¹ + 135 * ((2 * y - 3)⁻¹) ^ 2 +
        1350 * ((2 * y - 3)⁻¹) ^ 3 + 4860 * ((2 * y - 3)⁻¹) ^ 4 +
        5832 * ((2 * y - 3)⁻¹) ^ 5 := by rfl

private def postEpsDomain : Set ℝ := {L : ℝ | 3 / 2 < Real.pi * Real.exp L}

private lemma isOpen_postEpsDomain : IsOpen postEpsDomain :=
  isOpen_lt continuous_const (continuous_const.mul Real.continuous_exp)

private lemma contDiffOn_iteratedDeriv_post {f : ℝ → ℝ} (hf : ContDiffOn ℝ ⊤ f postEpsDomain)
    (k : ℕ) : ContDiffOn ℝ ⊤ (iteratedDeriv k f) postEpsDomain := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv_of_isOpen (m := ⊤) isOpen_postEpsDomain (by simp)

private lemma hasDerivAt_yL (L : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.pi * Real.exp t) (Real.pi * Real.exp L) L :=
  (Real.hasDerivAt_exp L).const_mul Real.pi

private lemma hasDerivAt_uL {L : ℝ} (hL : L ∈ postEpsDomain) :
    HasDerivAt (fun t : ℝ ↦ (2 * (Real.pi * Real.exp t) - 3)⁻¹)
      (-(2 * (Real.pi * Real.exp L) - 3)⁻¹ - 3 * ((2 * (Real.pi * Real.exp L) - 3)⁻¹) ^ 2) L := by
  have hd : 2 * (Real.pi * Real.exp L) - 3 ≠ 0 := by change 3 / 2 < _ at hL; linarith
  refine ((((hasDerivAt_yL L).const_mul 2).sub_const 3).inv hd).congr_deriv ?_
  generalize Real.pi * Real.exp L = y at hd ⊢
  field_simp [hd]; ring

private lemma iteratedDeriv_log_phi1_1 {L : ℝ} (hL : L ∈ postEpsDomain) :
    iteratedDeriv 1 (fun t ↦ Real.log (phi1 (t / 4))) L = firstPBar0 (Real.pi * Real.exp L) := by
  have hd : 2 * (Real.pi * Real.exp L) - 3 ≠ 0 := by change 3 / 2 < _ at hL; linarith
  have heq : (fun t ↦ Real.log (phi1 (t / 4))) =ᶠ[𝓝 L]
      fun t ↦ Real.log Real.pi + Real.log (2 * (Real.pi * Real.exp t) - 3) +
        (5 * (t / 4) - Real.pi * Real.exp t) := by
    filter_upwards [isOpen_postEpsDomain.mem_nhds hL] with t ht
    have hdt : 0 < 2 * (Real.pi * Real.exp t) - 3 := by change 3 / 2 < _ at ht; linarith
    rw [phi1_eq, show 4 * (t / 4) = t by ring,
      show 2 * Real.pi * Real.exp t - 3 = 2 * (Real.pi * Real.exp t) - 3 by ring,
      Real.log_mul (mul_pos Real.pi_pos hdt).ne' (Real.exp_pos _).ne',
      Real.log_mul Real.pi_pos.ne' hdt.ne', Real.log_exp]
  have hlogd := (((hasDerivAt_yL L).const_mul 2).sub_const 3).log hd
  have hlin1 : HasDerivAt (fun t : ℝ ↦ 5 * (t / 4)) (5 / 4) L :=
    (((hasDerivAt_id L).div_const 4).const_mul 5).congr_deriv (by ring)
  have htot := ((hasDerivAt_const L (Real.log Real.pi)).fun_add hlogd).fun_add
    (hlin1.fun_sub (hasDerivAt_yL L))
  rw [iteratedDeriv_one, heq.deriv_eq, htot.deriv, firstPBar0_def]
  generalize Real.pi * Real.exp L = y at hd ⊢
  field_simp [hd]; ring

private lemma iteratedDeriv_log_phi1_2 {L : ℝ} (hL : L ∈ postEpsDomain) :
    iteratedDeriv 2 (fun t ↦ Real.log (phi1 (t / 4))) L = firstPBar1 (Real.pi * Real.exp L) := by
  have heq : iteratedDeriv 1 (fun t ↦ Real.log (phi1 (t / 4))) =ᶠ[𝓝 L]
      fun t ↦ 9 / 4 - Real.pi * Real.exp t + 3 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ :=
    Filter.eventually_of_mem (isOpen_postEpsDomain.mem_nhds hL) fun _ hx ↦ by
      rw [iteratedDeriv_log_phi1_1 hx, firstPBar0_def]
  have hd := ((hasDerivAt_const L (9 / 4 : ℝ)).fun_sub (hasDerivAt_yL L)).fun_add
    ((hasDerivAt_uL hL).const_mul 3)
  rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv, firstPBar1_def]; ring

private lemma iteratedDeriv_log_phi1_3 {L : ℝ} (hL : L ∈ postEpsDomain) :
    iteratedDeriv 3 (fun t ↦ Real.log (phi1 (t / 4))) L = firstPBar2 (Real.pi * Real.exp L) := by
  have heq : iteratedDeriv 2 (fun t ↦ Real.log (phi1 (t / 4))) =ᶠ[𝓝 L]
      fun t ↦ -(Real.pi * Real.exp t) - 3 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ -
        9 * ((2 * (Real.pi * Real.exp t) - 3)⁻¹) ^ 2 :=
    Filter.eventually_of_mem (isOpen_postEpsDomain.mem_nhds hL) fun _ hx ↦ by
      rw [iteratedDeriv_log_phi1_2 hx, firstPBar1_def]
  have hu := hasDerivAt_uL hL
  have hd := ((hasDerivAt_yL L).fun_neg.fun_sub (hu.const_mul 3)).fun_sub
    ((hu.fun_pow 2).const_mul 9)
  rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv, firstPBar2_def]; ring

private lemma iteratedDeriv_log_phi1_4 {L : ℝ} (hL : L ∈ postEpsDomain) :
    iteratedDeriv 4 (fun t ↦ Real.log (phi1 (t / 4))) L = firstPBar3 (Real.pi * Real.exp L) := by
  have heq : iteratedDeriv 3 (fun t ↦ Real.log (phi1 (t / 4))) =ᶠ[𝓝 L]
      fun t ↦ -(Real.pi * Real.exp t) + 3 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ +
        27 * ((2 * (Real.pi * Real.exp t) - 3)⁻¹) ^ 2 +
        54 * ((2 * (Real.pi * Real.exp t) - 3)⁻¹) ^ 3 :=
    Filter.eventually_of_mem (isOpen_postEpsDomain.mem_nhds hL) fun _ hx ↦ by
      rw [iteratedDeriv_log_phi1_3 hx, firstPBar2_def]
  have hu := hasDerivAt_uL hL
  have hd := (((hasDerivAt_yL L).fun_neg.fun_add (hu.const_mul 3)).fun_add
    ((hu.fun_pow 2).const_mul 27)).fun_add ((hu.fun_pow 3).const_mul 54)
  rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv, firstPBar3_def]; ring

private lemma iteratedDeriv_log_phi1_5 {L : ℝ} (hL : L ∈ postEpsDomain) :
    iteratedDeriv 5 (fun t ↦ Real.log (phi1 (t / 4))) L = firstPBar4 (Real.pi * Real.exp L) := by
  have heq : iteratedDeriv 4 (fun t ↦ Real.log (phi1 (t / 4))) =ᶠ[𝓝 L]
      fun t ↦ -(Real.pi * Real.exp t) - 3 * (2 * (Real.pi * Real.exp t) - 3)⁻¹ -
        63 * ((2 * (Real.pi * Real.exp t) - 3)⁻¹) ^ 2 -
        324 * ((2 * (Real.pi * Real.exp t) - 3)⁻¹) ^ 3 -
        486 * ((2 * (Real.pi * Real.exp t) - 3)⁻¹) ^ 4 :=
    Filter.eventually_of_mem (isOpen_postEpsDomain.mem_nhds hL) fun _ hx ↦ by
      rw [iteratedDeriv_log_phi1_4 hx, firstPBar3_def]
  have hu := hasDerivAt_uL hL
  have hd := ((((hasDerivAt_yL L).fun_neg.fun_sub (hu.const_mul 3)).fun_sub
    ((hu.fun_pow 2).const_mul 63)).fun_sub ((hu.fun_pow 3).const_mul 324)).fun_sub
    ((hu.fun_pow 4).const_mul 486)
  rw [iteratedDeriv_succ, heq.deriv_eq, hd.deriv, firstPBar4_def]; ring

private lemma iteratedDeriv_logKernelG_split (k : ℕ) {L : ℝ} (hL : L ∈ postEpsDomain) :
    iteratedDeriv k logKernelG L =
      iteratedDeriv k (fun t ↦ Real.log (phi1 (t / 4))) L + iteratedDeriv k tailLogL L := by
  have hcdPhi : ContDiffOn ℝ ⊤ (fun t ↦ Real.log (phi1 (t / 4))) postEpsDomain := by
    refine (contDiff_phi1.comp (contDiff_id.div_const 4)).contDiffOn.log fun t ht ↦ ?_
    dsimp only [Function.comp_apply, id]
    exact (phi1_pos_of_gt (by rw [show 4 * (t / 4) = t by ring]; exact ht)).ne'
  induction k generalizing L with
  | zero =>
    have hphi : 0 < phi1 (L / 4) := phi1_pos_of_gt (by rw [show 4 * (L / 4) = L by ring]; exact hL)
    have h1eps : 0 < 1 + tailEpsL L := by linarith [tailEpsL_pos_of_gt hL]
    simp only [iteratedDeriv_zero]
    rw [logKernelG_def, riemannThetaKernel_eq_of_gt hL, Real.log_mul hphi.ne' h1eps.ne',
      tailLogL_def]
  | succ k ih =>
    have heq : iteratedDeriv k logKernelG =ᶠ[𝓝 L]
        fun t ↦ iteratedDeriv k (fun s ↦ Real.log (phi1 (s / 4))) t + iteratedDeriv k tailLogL t :=
      Filter.eventually_of_mem (isOpen_postEpsDomain.mem_nhds hL) fun _ hx ↦ ih hx
    have hd1 := ((contDiffOn_iteratedDeriv_post hcdPhi k).differentiableOn
      (by simp)).differentiableAt (isOpen_postEpsDomain.mem_nhds hL)
    have hd2 := ((contDiffOn_iteratedDeriv_post contDiffOn_tailLogL_of_gt k).differentiableOn
      (by simp)).differentiableAt (isOpen_postEpsDomain.mem_nhds hL)
    rw [iteratedDeriv_succ, heq.deriv_eq, (hd1.hasDerivAt.fun_add hd2.hasDerivAt).deriv,
      ← iteratedDeriv_succ, ← iteratedDeriv_succ]

/-- Splitting of the logarithmic derivatives $P_0, \dots, P_4$ into first-summand closed forms
$\overline{P}_j(\pi e^L)$ plus logarithmic tail derivatives $\ell^{(j+1)}(L)$ whenever
$\pi e^L > 3/2$. -/
theorem phasePj_split {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    phaseP L = firstPBar0 (Real.pi * Real.exp L) + iteratedDeriv 1 tailLogL L ∧
      phasePj 1 L = firstPBar1 (Real.pi * Real.exp L) + iteratedDeriv 2 tailLogL L ∧
      phasePj 2 L = firstPBar2 (Real.pi * Real.exp L) + iteratedDeriv 3 tailLogL L ∧
      phasePj 3 L = firstPBar3 (Real.pi * Real.exp L) + iteratedDeriv 4 tailLogL L ∧
      phasePj 4 L = firstPBar4 (Real.pi * Real.exp L) + iteratedDeriv 5 tailLogL L := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← phasePj_zero, phasePj_def, iteratedDeriv_logKernelG_split 1 hy,
      iteratedDeriv_log_phi1_1 hy]
  · rw [phasePj_def, iteratedDeriv_logKernelG_split 2 hy, iteratedDeriv_log_phi1_2 hy]
  · rw [phasePj_def, iteratedDeriv_logKernelG_split 3 hy, iteratedDeriv_log_phi1_3 hy]
  · rw [phasePj_def, iteratedDeriv_logKernelG_split 4 hy, iteratedDeriv_log_phi1_4 hy]
  · rw [phasePj_def, iteratedDeriv_logKernelG_split 5 hy, iteratedDeriv_log_phi1_5 hy]

/-! ### 2. Certified Interval Evaluator and Lemma 5.6 (Finite Post-Barrier Interval) -/

private def postS : ℕ := 10 ^ 7

private def addSymErr (I : ScaledInterval) (p : ℤ) (q : ℕ) : ScaledInterval :=
  let e := ScaledInterval.ceilDiv (p * (postS : ℤ)) q
  ⟨I.lo - e, I.hi + e⟩

private lemma mem_addSymErr {I : ScaledInterval} {a b : ℝ} {p : ℤ} {q : ℕ}
    (hq : 0 < q) (ha : I.mem postS a) (hb : |b| ≤ (p : ℝ) / q) :
    (addSymErr I p q).mem postS (a + b) := by
  have hS : (0 : ℝ) < postS := by dsimp [postS]; positivity
  set e : ℤ := ScaledInterval.ceilDiv (p * (postS : ℤ)) q
  have he : (p : ℝ) / q ≤ (e : ℝ) / postS := by
    have h1 := ScaledInterval.div_le_ceilDiv (a := p * (postS : ℤ)) hq
    have h2 : (((p * (postS : ℤ) : ℤ) : ℝ) / (q : ℝ)) / postS = (p : ℝ) / q := by
      push_cast; field_simp [hS.ne']
    exact h2 ▸ div_le_div_of_nonneg_right h1 hS.le
  obtain ⟨hb1, hb2⟩ := abs_le.mp hb
  rw [addSymErr, ScaledInterval.mem_mk]; push_cast; rw [sub_div, add_div]
  exact ⟨by linarith [ha.1], by linarith [ha.2]⟩

private def evalFullInvariants (yIv : ScaledInterval) :
    Option (ScaledInterval × ScaledInterval × ScaledInterval × ScaledInterval) :=
  let dIv := (mulNat yIv 2).sub (ScaledInterval.ofInt postS 3)
  match dIv.inv? postS with
  | none => none
  | some uIv =>
    let u2 := uIv.sq postS
    let u3 := u2.mul postS uIv
    let u4 := u2.sq postS
    let u5 := u4.mul postS uIv
    let p0b := ((ofFrac postS 9 4).sub yIv).add (mulNat uIv 3)
    let p1b := ((yIv.neg).sub (mulNat uIv 3)).sub (mulNat u2 9)
    let p2b := (((yIv.neg).add (mulNat uIv 3)).add (mulNat u2 27)).add (mulNat u3 54)
    let p3b := ((((yIv.neg).sub (mulNat uIv 3)).sub (mulNat u2 63)).sub (mulNat u3 324)).sub
      (mulNat u4 486)
    let p4b := (((((yIv.neg).add (mulNat uIv 3)).add (mulNat u2 135)).add (mulNat u3 1350)).add
      (mulNat u4 4860)).add (mulNat u5 5832)
    let P0 := addSymErr p0b 151 (10 ^ 7)
    let P1 := addSymErr p1b 251 (10 ^ 6)
    let P2 := addSymErr p2b 4001 (10 ^ 6)
    let P3 := addSymErr p3b 5501 (10 ^ 5)
    let P4 := addSymErr p4b 701 (10 ^ 3)
    let P0_2 := P0.sq postS
    let P0_3 := P0_2.mul postS P0
    let P1_2 := P1.sq postS
    let P1_3 := P1_2.mul postS P1
    let P1_4 := P1_2.sq postS
    match (P0_2.neg).div? postS P1,
          (P0.mul postS P2).div? postS P1_2,
          (P0_2.mul postS P3).div? postS P1_3,
          (P0_3.mul postS P4).div? postS P1_4 with
    | some CIv, some alIv, some beIv, some gaIv => some (CIv, alIv, beIv, gaIv)
    | _, _, _, _ => none

private lemma evalFullInvariants_sound {L : ℝ} (hy568 : (568 / 100 : ℝ) ≤ Real.pi * Real.exp L)
    {yIv CIv alIv beIv gaIv : ScaledInterval}
    (hyMem : yIv.mem postS (Real.pi * Real.exp L))
    (heval : evalFullInvariants yIv = some (CIv, alIv, beIv, gaIv)) :
    CIv.mem postS (normC L) ∧ alIv.mem postS (normAlpha L) ∧
      beIv.mem postS (normBeta L) ∧ gaIv.mem postS (normGamma L) := by
  have hS : 0 < postS := by decide
  set y : ℝ := Real.pi * Real.exp L
  set u : ℝ := (2 * y - 3)⁻¹
  have hsplit := phasePj_split (by linarith : (3 / 2 : ℝ) < y)
  have htail := tailLogL_deriv_bounds_568 hy568
  unfold evalFullInvariants at heval; dsimp only at heval
  split at heval <;> try contradiction
  rename_i uIv huIv
  split at heval <;> try contradiction
  rename_i CIv' alIv' beIv' gaIv' hC hal hbe hga
  simp only [Option.some.injEq, Prod.mk.injEq] at heval
  obtain ⟨rfl, rfl, rfl, rfl⟩ := heval
  have hmul : ∀ (c : ℕ) {I : ScaledInterval} {x : ℝ},
      I.mem postS x → (mulNat I c).mem postS ((c : ℝ) * x) := fun c _ x h ↦
    mul_comm x (c : ℝ) ▸ mem_mulNat c h
  have hdMem : ((mulNat yIv 2).sub (ScaledInterval.ofInt postS 3)).mem postS (2 * y - 3) := by
    simpa using ScaledInterval.mem_sub (hmul 2 hyMem) (ScaledInterval.mem_ofInt hS 3)
  have hu1 := ScaledInterval.mem_inv? hS huIv hdMem
  have hu2 := ScaledInterval.mem_sq hS hu1
  have hu3 := ScaledInterval.mem_mul hS hu2 hu1; rw [← pow_succ] at hu3
  have hu4 := ScaledInterval.mem_sq hS hu2; rw [show (u ^ 2) ^ 2 = u ^ 4 by ring] at hu4
  have hu5 := ScaledInterval.mem_mul hS hu4 hu1; rw [← pow_succ] at hu5
  have h94 : (ofFrac postS 9 4).mem postS (9 / 4 : ℝ) := by
    simpa using mem_ofFrac hS 9 4 (by decide)
  have hp0b := ScaledInterval.mem_add (ScaledInterval.mem_sub h94 hyMem) (hmul 3 hu1)
  have hp1b := ScaledInterval.mem_sub
    (ScaledInterval.mem_sub (ScaledInterval.mem_neg hyMem) (hmul 3 hu1)) (hmul 9 hu2)
  have hp2b := ScaledInterval.mem_add (ScaledInterval.mem_add
    (ScaledInterval.mem_add (ScaledInterval.mem_neg hyMem) (hmul 3 hu1)) (hmul 27 hu2))
    (hmul 54 hu3)
  have hp3b := ScaledInterval.mem_sub (ScaledInterval.mem_sub (ScaledInterval.mem_sub
    (ScaledInterval.mem_sub (ScaledInterval.mem_neg hyMem) (hmul 3 hu1)) (hmul 63 hu2))
    (hmul 324 hu3)) (hmul 486 hu4)
  have hp4b := ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_add
    (ScaledInterval.mem_add (ScaledInterval.mem_add (ScaledInterval.mem_neg hyMem) (hmul 3 hu1))
      (hmul 135 hu2)) (hmul 1350 hu3)) (hmul 4860 hu4)) (hmul 5832 hu5)
  push_cast at hp0b hp1b hp2b hp3b hp4b
  rw [← firstPBar0_def] at hp0b; rw [← firstPBar1_def] at hp1b
  rw [← firstPBar2_def] at hp2b; rw [← firstPBar3_def] at hp3b; rw [← firstPBar4_def] at hp4b
  have hP0 := mem_addSymErr (p := 151) (q := 10 ^ 7) (by decide) hp0b
    (b := iteratedDeriv 1 tailLogL L) (by have h := htail.1.le; norm_num at h ⊢; exact h)
  have hP1 := mem_addSymErr (p := 251) (q := 10 ^ 6) (by decide) hp1b
    (b := iteratedDeriv 2 tailLogL L) (by have h := htail.2.1.le; norm_num at h ⊢; exact h)
  have hP2 := mem_addSymErr (p := 4001) (q := 10 ^ 6) (by decide) hp2b
    (b := iteratedDeriv 3 tailLogL L) (by have h := htail.2.2.1.le; norm_num at h ⊢; exact h)
  have hP3 := mem_addSymErr (p := 5501) (q := 10 ^ 5) (by decide) hp3b
    (b := iteratedDeriv 4 tailLogL L) (by have h := htail.2.2.2.1.le; norm_num at h ⊢; exact h)
  have hP4 := mem_addSymErr (p := 701) (q := 10 ^ 3) (by decide) hp4b
    (b := iteratedDeriv 5 tailLogL L) (by have h := htail.2.2.2.2.le; norm_num at h ⊢; exact h)
  rw [← hsplit.1] at hP0; rw [← hsplit.2.1] at hP1; rw [← hsplit.2.2.1] at hP2
  rw [← hsplit.2.2.2.1] at hP3; rw [← hsplit.2.2.2.2] at hP4
  have hP0_2 := ScaledInterval.mem_sq hS hP0
  have hP0_3 := ScaledInterval.mem_mul hS hP0_2 hP0; rw [← pow_succ] at hP0_3
  have hP1_2 := ScaledInterval.mem_sq hS hP1
  have hP1_3 := ScaledInterval.mem_mul hS hP1_2 hP1; rw [← pow_succ] at hP1_3
  have hP1_4 := ScaledInterval.mem_sq hS hP1_2
  rw [show (phasePj 1 L ^ 2) ^ 2 = phasePj 1 L ^ 4 by ring] at hP1_4
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normC_def]; exact ScaledInterval.mem_div? hS hC (ScaledInterval.mem_neg hP0_2) hP1
  · rw [normAlpha_def]
    exact ScaledInterval.mem_div? hS hal (ScaledInterval.mem_mul hS hP0 hP2) hP1_2
  · rw [normBeta_def]
    exact ScaledInterval.mem_div? hS hbe (ScaledInterval.mem_mul hS hP0_2 hP3) hP1_3
  · rw [normGamma_def]
    exact ScaledInterval.mem_div? hS hga (ScaledInterval.mem_mul hS hP0_3 hP4) hP1_4

private def checkFinitePost (yIv : ScaledInterval) : Bool :=
  match evalFullInvariants yIv with
  | none => false
  | some (CIv, alIv, beIv, gaIv) =>
    let AIv := (mulNat CIv 2).mul postS ((ScaledInterval.ofInt postS 2).sub alIv)
    let BIv := (gaIv.add (mulNat beIv 2)).sub ((mulNat alIv 3).mul postS beIv)
    let DIv := (mulNat alIv 2).mul postS ((alIv.add beIv).sub (mulNat (alIv.sq postS) 2))
    let Psi := ((mulNat AIv 27).mul postS (DIv.sq postS)).sub
      (mulNat ((BIv.sq postS).mul postS BIv) 4)
    decide (0 < AIv.lo) && decide (0 < BIv.lo) && decide (0 < DIv.lo) &&
      decide (2839 * (postS : ℤ) < Psi.lo * 100)

private lemma checkFinitePost_sound {yIv : ScaledInterval} (hchk : checkFinitePost yIv = true)
    {L : ℝ} (hy568 : (568 / 100 : ℝ) ≤ Real.pi * Real.exp L)
    (hyMem : yIv.mem postS (Real.pi * Real.exp L)) :
    0 < postBarrierA L ∧ 0 < postBarrierB L ∧ 0 < postBarrierD L ∧
      (2839 / 100 : ℝ) <
        27 * postBarrierA L * postBarrierD L ^ 2 - 4 * postBarrierB L ^ 3 := by
  have hS : 0 < postS := by decide
  have hS' : (0 : ℝ) < postS := Nat.cast_pos.mpr hS
  unfold checkFinitePost at hchk
  split at hchk <;> try contradiction
  rename_i CIv alIv beIv gaIv heval
  obtain ⟨hC, hal, hbe, hga⟩ := evalFullInvariants_sound hy568 hyMem heval
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨hA_lo, hB_lo⟩, hD_lo⟩, hPsi_lo⟩ := hchk
  have hmul : ∀ (c : ℕ) {I : ScaledInterval} {x : ℝ},
      I.mem postS x → (mulNat I c).mem postS ((c : ℝ) * x) := fun c _ x h ↦
    mul_comm x (c : ℝ) ▸ mem_mulNat c h
  have hA := ScaledInterval.mem_mul hS (hmul 2 hC)
    (ScaledInterval.mem_sub (ScaledInterval.mem_ofInt hS 2) hal)
  have hB := ScaledInterval.mem_sub (ScaledInterval.mem_add hga (hmul 2 hbe))
    (ScaledInterval.mem_mul hS (hmul 3 hal) hbe)
  have hD := ScaledInterval.mem_mul hS (hmul 2 hal)
    (ScaledInterval.mem_sub (ScaledInterval.mem_add hal hbe)
      (hmul 2 (ScaledInterval.mem_sq hS hal)))
  push_cast at hA hB hD
  rw [← postBarrierA_def] at hA; rw [← postBarrierB_def] at hB; rw [← postBarrierD_def] at hD
  have hB3 := ScaledInterval.mem_mul hS (ScaledInterval.mem_sq hS hB) hB; rw [← pow_succ] at hB3
  have hPsi := ScaledInterval.mem_sub
    (ScaledInterval.mem_mul hS (hmul 27 hA) (ScaledInterval.mem_sq hS hD)) (hmul 4 hB3)
  push_cast at hPsi
  refine ⟨lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hA_lo) hS') hA.1,
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hB_lo) hS') hB.1,
    lt_of_lt_of_le (div_pos (Int.cast_pos.mpr hD_lo) hS') hD.1, ?_⟩
  simpa using lt_of_mem_lt hS (p := 2839) (q := 100) (by decide) hPsi_lo hPsi

private theorem cert_finite_post :
    bisect1D 12 checkFinitePost 69900000 200000000 = true := by
  decide +kernel

private lemma L_pos_of_pi_mul_exp_ge_four {L : ℝ} (hy : 4 ≤ Real.pi * Real.exp L) : 0 < L := by
  by_contra h
  push Not at h
  have hexp : Real.exp L ≤ 1 := Real.exp_le_one_iff.mpr h
  nlinarith [Real.pi_lt_four, Real.pi_pos]

/-- **Finite post-barrier interval**: for $6.99 \le \pi e^L \le 20$, the cubic coefficients
satisfy $\mathsf{A}(L), \mathsf{B}(L), \mathsf{D}(L) > 0$ and
$27 \mathsf{A}(L) \mathsf{D}(L)^2 - 4 \mathsf{B}(L)^3 > 28.39$. -/
theorem finite_post_barrier_interval {L : ℝ}
    (hy1 : (699 / 100 : ℝ) ≤ Real.pi * Real.exp L)
    (hy2 : Real.pi * Real.exp L ≤ 20) :
    0 < postBarrierA L ∧ 0 < postBarrierB L ∧ 0 < postBarrierD L ∧
      (2839 / 100 : ℝ) <
        27 * postBarrierA L * postBarrierD L ^ 2 - 4 * postBarrierB L ^ 3 :=
  bisect1D_sound (S := postS)
    (P := fun x ↦ x = Real.pi * Real.exp L →
      0 < postBarrierA L ∧ 0 < postBarrierB L ∧ 0 < postBarrierD L ∧
        (2839 / 100 : ℝ) <
          27 * postBarrierA L * postBarrierD L ^ 2 - 4 * postBarrierB L ^ 3)
    (fun _ hchk _ hx hEq ↦ checkFinitePost_sound hchk (by linarith) (hEq ▸ hx))
    cert_finite_post (x := Real.pi * Real.exp L)
    (by dsimp [postS]; norm_num; linarith) (by dsimp [postS]; norm_num; linarith) rfl

/-- Fixed-$\delta$ monotonicity on the finite post-barrier interval $6.99 \le \pi e^L \le 20$:
$\partial_L \mathcal{F}(\delta; L) < 0$ for every $\delta \ge 0$. -/
theorem partialL_quarticF_neg_finite_post {L δ : ℝ}
    (hy1 : (699 / 100 : ℝ) ≤ Real.pi * Real.exp L)
    (hy2 : Real.pi * Real.exp L ≤ 20) (hδ : 0 ≤ δ) :
    deriv (fun x ↦ quarticF δ x) L < 0 := by
  obtain ⟨hA, hB, hD, hPsi⟩ := finite_post_barrier_interval hy1 hy2
  exact partialL_quarticF_neg_of_disc_pos (L_pos_of_pi_mul_exp_ge_four (by linarith))
    hA hB hD (by linarith) hδ

/-! ### 3. Lemma 5.7: Analytic Large-$y$ Monotonicity ($y \ge 20$) -/

private noncomputable def firstC (y : ℝ) : ℝ := -(firstPBar0 y) ^ 2 / firstPBar1 y
private noncomputable def firstAlpha (y : ℝ) : ℝ :=
  firstPBar0 y * firstPBar2 y / (firstPBar1 y) ^ 2
private noncomputable def firstBeta (y : ℝ) : ℝ :=
  (firstPBar0 y) ^ 2 * firstPBar3 y / (firstPBar1 y) ^ 3
private noncomputable def firstGamma (y : ℝ) : ℝ :=
  (firstPBar0 y) ^ 3 * firstPBar4 y / (firstPBar1 y) ^ 4
private noncomputable def firstA (y : ℝ) : ℝ := 2 * firstC y * (2 - firstAlpha y)
private noncomputable def firstB (y : ℝ) : ℝ :=
  firstGamma y + 2 * firstBeta y - 3 * firstAlpha y * firstBeta y
private noncomputable def firstD (y : ℝ) : ℝ :=
  2 * firstAlpha y * (firstAlpha y + firstBeta y - 2 * firstAlpha y ^ 2)

private lemma firstPBar_bounds_20 {y : ℝ} (hy : 20 ≤ y) :
    (y / 2 < -firstPBar0 y ∧ -firstPBar0 y < 2 * y) ∧
      (y / 2 < -firstPBar1 y ∧ -firstPBar1 y < 2 * y) ∧
      (y / 2 < -firstPBar2 y ∧ -firstPBar2 y < 2 * y) ∧
      (y / 2 < -firstPBar3 y ∧ -firstPBar3 y < 2 * y) ∧
      (y / 2 < -firstPBar4 y ∧ -firstPBar4 y < 2 * y) := by
  set u : ℝ := (2 * y - 3)⁻¹
  have hu_pos : 0 < u := inv_pos.mpr (by linarith)
  have hu1 : u ≤ 1 / 37 := by rw [one_div]; exact inv_anti₀ (by norm_num) (by linarith)
  have hu2 : u ^ 2 ≤ (1 / 37 : ℝ) ^ 2 := by nlinarith
  have hu3 : u ^ 3 ≤ (1 / 37 : ℝ) ^ 3 := by nlinarith [sq_nonneg u]
  have hu4 : u ^ 4 ≤ (1 / 37 : ℝ) ^ 4 := by nlinarith [pow_nonneg hu_pos.le 3]
  have hu5 : u ^ 5 ≤ (1 / 37 : ℝ) ^ 5 := by nlinarith [pow_nonneg hu_pos.le 4]
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [firstPBar0_def]; linarith
  · rw [firstPBar0_def]; linarith
  · rw [firstPBar1_def]; nlinarith
  · rw [firstPBar1_def]; nlinarith
  · rw [firstPBar2_def]; nlinarith
  · rw [firstPBar2_def]; nlinarith
  · rw [firstPBar3_def]; nlinarith
  · rw [firstPBar3_def]; nlinarith
  · rw [firstPBar4_def]; nlinarith
  · rw [firstPBar4_def]; nlinarith

private lemma first_invariants_bounds_20 {y : ℝ} (hy : 20 ≤ y) :
    (0 < firstC y ∧ firstC y < y) ∧
      (0 < firstAlpha y ∧ firstAlpha y < 1) ∧
      (0 < firstBeta y ∧ firstBeta y < 1) ∧
      y ≤ firstA y ∧ 19 / (5 * y) < firstB y ∧ firstB y < 5 / y ∧ 4 / y ≤ firstD y := by
  set v : ℝ := y - 20
  have hv : 0 ≤ v := by dsimp [v]; linarith
  have hy_eq : y = 20 + v := by dsimp [v]; ring
  set d : ℝ := 2 * y - 3
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have hu : (2 * y - 3)⁻¹ = 1 / d := (one_div d).symm
  set R0 : ℝ := (4 * y - 9) * d - 12
  set Q1 : ℝ := y * d ^ 2 + 3 * d + 9
  set Q2 : ℝ := y * d ^ 3 - 3 * d ^ 2 - 27 * d - 54
  set Q3 : ℝ := y * d ^ 4 + 3 * d ^ 3 + 63 * d ^ 2 + 324 * d + 486
  set Q4 : ℝ := y * d ^ 5 - 3 * d ^ 4 - 135 * d ^ 3 - 1350 * d ^ 2 - 4860 * d - 5832
  have hP0 : firstPBar0 y = -R0 / (4 * d) := by
    rw [firstPBar0_def, hu]; dsimp [R0]; field_simp [hd_pos.ne']; ring
  have hP1 : firstPBar1 y = -Q1 / d ^ 2 := by
    rw [firstPBar1_def, hu]; dsimp [Q1]; field_simp [hd_pos.ne']; ring
  have hP2 : firstPBar2 y = -Q2 / d ^ 3 := by
    rw [firstPBar2_def, hu]; dsimp [Q2]; field_simp [hd_pos.ne']; ring
  have hP3 : firstPBar3 y = -Q3 / d ^ 4 := by
    rw [firstPBar3_def, hu]; dsimp [Q3]; field_simp [hd_pos.ne']; ring
  have hP4 : firstPBar4 y = -Q4 / d ^ 5 := by
    rw [firstPBar4_def, hu]; dsimp [Q4]; field_simp [hd_pos.ne']; ring
  have hR0_pos : 0 < R0 := by
    rw [show R0 = 2615 + 290 * v + 8 * v ^ 2 by dsimp [R0, d]; rw [hy_eq]; ring]; positivity
  have hQ1_pos : 0 < Q1 := by
    rw [show Q1 = 27500 + 4335 * v + 228 * v ^ 2 + 4 * v ^ 3 by
      dsimp [Q1, d]; rw [hy_eq]; ring]; positivity
  have hQ2_pos : 0 < Q2 := by
    rw [show Q2 = 1007900 + 214435 * v + 17082 * v ^ 2 + 604 * v ^ 3 + 8 * v ^ 4 by
      dsimp [Q2, d]; rw [hy_eq]; ring]; positivity
  have hQ3_pos : 0 < Q3 := by
    rw [show Q3 = 37733900 + 10013255 * v + 1063928 * v ^ 2 + 56560 * v ^ 3 +
      1504 * v ^ 4 + 16 * v ^ 5 by dsimp [Q3, d]; rw [hy_eq]; ring]; positivity
  have hC_eq : firstC y = R0 ^ 2 / (16 * Q1) := by
    rw [firstC, hP0, hP1]; field_simp [hd_pos.ne', hQ1_pos.ne']; ring
  have hal_eq : firstAlpha y = R0 * Q2 / (4 * Q1 ^ 2) := by
    rw [firstAlpha, hP0, hP1, hP2]; field_simp [hd_pos.ne', hQ1_pos.ne']
  have hbe_eq : firstBeta y = R0 ^ 2 * Q3 / (16 * Q1 ^ 3) := by
    rw [firstBeta, hP0, hP1, hP3]; field_simp [hd_pos.ne', hQ1_pos.ne']; ring
  have hga_eq : firstGamma y = R0 ^ 3 * Q4 / (64 * Q1 ^ 4) := by
    rw [firstGamma, hP0, hP1, hP4]; field_simp [hd_pos.ne', hQ1_pos.ne']; ring
  have hA_eq : firstA y = R0 ^ 2 * (8 * Q1 ^ 2 - R0 * Q2) / (32 * Q1 ^ 3) := by
    rw [firstA, hC_eq, hal_eq]; field_simp [hQ1_pos.ne']; ring
  have hB_eq : firstB y =
      R0 ^ 2 * (R0 * Q1 * Q4 + 8 * Q1 ^ 2 * Q3 - 3 * R0 * Q2 * Q3) / (64 * Q1 ^ 5) := by
    rw [firstB, hga_eq, hbe_eq, hal_eq]; field_simp [hQ1_pos.ne']; ring
  have hD_eq : firstD y =
      R0 ^ 2 * Q2 * (4 * Q1 ^ 2 * Q2 + R0 * Q1 * Q3 - 2 * R0 * Q2 ^ 2) / (32 * Q1 ^ 6) := by
    rw [firstD, hal_eq, hbe_eq]; field_simp [hQ1_pos.ne']; ring
  have hC_lt : firstC y < y := by
    rw [hC_eq, div_lt_iff₀ (by positivity)]
    have hpos : 0 < y * (16 * Q1) - R0 ^ 2 := by
      rw [show y * (16 * Q1) - R0 ^ 2 =
        1961775 + 310500 * v + 16380 * v ^ 2 + 288 * v ^ 3 by
          dsimp [R0, Q1, d]; rw [hy_eq]; ring]; positivity
    linarith
  have hal_lt : firstAlpha y < 1 := by
    rw [hal_eq, div_lt_one (by positivity)]
    have hpos : 0 < 4 * Q1 ^ 2 - R0 * Q2 := by
      rw [show 4 * Q1 ^ 2 - R0 * Q2 =
        389341500 + 100661475 * v + 10410120 * v ^ 2 + 538320 * v ^ 3 +
          13920 * v ^ 4 + 144 * v ^ 5 by dsimp [R0, Q1, Q2, d]; rw [hy_eq]; ring]; positivity
    linarith
  have hbe_lt : firstBeta y < 1 := by
    rw [hbe_eq, div_lt_one (by positivity)]
    have hpos : 0 < 16 * Q1 ^ 3 - R0 ^ 2 * Q3 := by
      rw [show 16 * Q1 ^ 3 - R0 ^ 2 * Q3 =
        74717101672500 + 31656603197625 * v + 5867446727700 * v ^ 2 +
          621367691700 * v ^ 3 + 41121782880 * v ^ 4 + 1741448880 * v ^ 5 +
          46084800 * v ^ 6 + 696768 * v ^ 7 + 4608 * v ^ 8 by
            dsimp [R0, Q1, Q3, d]; rw [hy_eq]; ring]; positivity
    linarith
  have hA_ge : y ≤ firstA y := by
    rw [hA_eq, le_div_iff₀ (by positivity)]
    have hpos : 0 ≤ R0 ^ 2 * (8 * Q1 ^ 2 - R0 * Q2) - y * (32 * Q1 ^ 3) := by
      rw [show R0 ^ 2 * (8 * Q1 ^ 2 - R0 * Q2) - y * (32 * Q1 ^ 3) =
        10038035403837500 + 5428572750431875 * v + 1319359697682000 * v ^ 2 +
          189790759201500 * v ^ 3 + 17896953140400 * v ^ 4 + 1156084141200 * v ^ 5 +
          51812745600 * v ^ 6 + 1590958656 * v ^ 7 + 32034048 * v ^ 8 +
          381952 * v ^ 9 + 2048 * v ^ 10 by dsimp [R0, Q1, Q2, d]; rw [hy_eq]; ring]; positivity
    linarith
  have hB_gt : 19 / (5 * y) < firstB y := by
    rw [hB_eq, div_lt_div_iff₀ (by linarith) (by positivity)]
    have hpos : 0 < R0 ^ 2 * (R0 * Q1 * Q4 + 8 * Q1 ^ 2 * Q3 - 3 * R0 * Q2 * Q3) * (5 * y) -
        19 * (64 * Q1 ^ 5) := by
      rw [show R0 ^ 2 * (R0 * Q1 * Q4 + 8 * Q1 ^ 2 * Q3 - 3 * R0 * Q2 * Q3) * (5 * y) -
          19 * (64 * Q1 ^ 5) =
        446663430873024250000000 + 554683961363960437500000 * v +
          276812069089236181875000 * v ^ 2 + 79189893749196821031250 * v ^ 3 +
          14963025399712336950000 * v ^ 4 + 2008283363794690785000 * v ^ 5 +
          199537487678701780000 * v ^ 6 + 15027729202609704000 * v ^ 7 +
          868173301490544000 * v ^ 8 + 38574478953017600 * v ^ 9 +
          1309917699174912 * v ^ 10 + 33434306081280 * v ^ 11 +
          621585397760 * v ^ 12 + 7953254400 * v ^ 13 +
          62668800 * v ^ 14 + 229376 * v ^ 15 by
            dsimp [R0, Q1, Q2, Q3, Q4, d]; rw [hy_eq]; ring]; positivity
    linarith
  have hB_lt : firstB y < 5 / y := by
    rw [hB_eq, div_lt_div_iff₀ (by positivity) (by linarith)]
    have hpos : 0 < 5 * (64 * Q1 ^ 5) -
        R0 ^ 2 * (R0 * Q1 * Q4 + 8 * Q1 ^ 2 * Q3 - 3 * R0 * Q2 * Q3) * y := by
      rw [show 5 * (64 * Q1 ^ 5) -
          R0 ^ 2 * (R0 * Q1 * Q4 + 8 * Q1 ^ 2 * Q3 - 3 * R0 * Q2 * Q3) * y =
        1118549813825395150000000 + 841094232727207912500000 * v +
          294859223882152763625000 * v ^ 2 + 63927754723960635793750 * v ^ 3 +
          9586366863536132610000 * v ^ 4 + 1053234084765167523000 * v ^ 5 +
          87588192315296764000 * v ^ 6 + 5614487476809451200 * v ^ 7 +
          279710842355740800 * v ^ 8 + 10831323852542720 * v ^ 9 +
          323380702901760 * v ^ 10 + 7311294789120 * v ^ 11 +
          121189689344 * v ^ 12 + 1390614528 * v ^ 13 +
          9879552 * v ^ 14 + 32768 * v ^ 15 by
            dsimp [R0, Q1, Q2, Q3, Q4, d]; rw [hy_eq]; ring]; positivity
    linarith
  have hD_ge : 4 / y ≤ firstD y := by
    rw [hD_eq, div_le_div_iff₀ (by linarith) (by positivity)]
    have hpos : 0 ≤ R0 ^ 2 * Q2 * (4 * Q1 ^ 2 * Q2 + R0 * Q1 * Q3 - 2 * R0 * Q2 ^ 2) * y -
        4 * (32 * Q1 ^ 6) := by
      rw [show R0 ^ 2 * Q2 * (4 * Q1 ^ 2 * Q2 + R0 * Q1 * Q3 - 2 * R0 * Q2 ^ 2) * y -
          4 * (32 * Q1 ^ 6) =
        6596735535450202247500000000 + 6435095651252536645500000000 * v +
          2951791711596688365712500000 * v ^ 2 + 846259768821619731903750000 * v ^ 3 +
          169974850357839411750046875 * v ^ 4 + 25405305828158899026825000 * v ^ 5 +
          2928964396768320014220000 * v ^ 6 + 266366441498219223108000 * v ^ 7 +
          19373362167097816350000 * v ^ 8 + 1135456594415271491200 * v ^ 9 +
          53757741000343353600 * v ^ 10 + 2051217635567508480 * v ^ 11 +
          62613001933924608 * v ^ 12 + 1508273299789824 * v ^ 13 +
          28041582379008 * v ^ 14 + 388255948800 * v ^ 15 +
          3769798656 * v ^ 16 + 22904832 * v ^ 17 + 65536 * v ^ 18 by
            dsimp [R0, Q1, Q2, Q3, d]; rw [hy_eq]; ring]; positivity
    linarith
  exact ⟨⟨by rw [hC_eq]; positivity, hC_lt⟩, ⟨by rw [hal_eq]; positivity, hal_lt⟩,
    ⟨by rw [hbe_eq]; positivity, hbe_lt⟩, hA_ge, hB_gt, hB_lt, hD_ge⟩

private lemma abs_mul_sub_mul {a a0 b b0 M N da db : ℝ}
    (ha0 : |a0| ≤ M) (hb : |b| ≤ N) (hda : |a - a0| ≤ da) (hdb : |b - b0| ≤ db) :
    |a * b - a0 * b0| ≤ da * N + M * db := by
  have h1 := abs_add_le ((a - a0) * b) (a0 * (b - b0))
  rw [show (a - a0) * b + a0 * (b - b0) = a * b - a0 * b0 by ring] at h1
  simp only [abs_mul] at h1
  have h2 := mul_le_mul hda hb (abs_nonneg b) (le_trans (abs_nonneg _) hda)
  have h3 := mul_le_mul ha0 hdb (abs_nonneg _) (le_trans (abs_nonneg _) ha0)
  linarith only [h1, h2, h3]

private lemma ratio_pert_bound {y p p0 q q0 : ℝ} (hy : 20 ≤ y)
    (hp0 : |p0| ≤ 2 * y) (hq0 : y / 2 ≤ |q0|)
    (hdp : |p - p0| < 2 * y ^ (-(5 : ℤ))) (hdq : |q - q0| < 2 * y ^ (-(5 : ℤ))) :
    |p0 / q0| ≤ 4 ∧ |p / q| ≤ 9 ∧ |p / q - p0 / q0| < 30 * y ^ (-(6 : ℤ)) := by
  have hy_pos : 0 < y := by linarith only [hy]
  have hy5 : y ^ (-(5 : ℤ)) ≤ (20 : ℝ) ^ (-(5 : ℤ)) := by
    rw [zpow_neg, zpow_neg]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hy 5)
  have heps : 2 * y ^ (-(5 : ℤ)) ≤ y / 6 :=
    calc 2 * y ^ (-(5 : ℤ)) ≤ 2 * (20 : ℝ) ^ (-(5 : ℤ)) := by linarith only [hy5]
      _ ≤ 20 / 6 := by norm_num
      _ ≤ y / 6 := by linarith only [hy]
  have hq0_pos : 0 < |q0| := by linarith only [hq0, hy_pos]
  have hq_ge : y / 3 ≤ |q| := by
    have htri := abs_sub_abs_le_abs_sub q0 q; rw [abs_sub_comm] at htri
    linarith only [htri, hq0, hdq, heps]
  have hq_pos : 0 < |q| := by linarith only [hq_ge, hy_pos]
  have hp_le : |p| ≤ 3 * y := by
    linarith only [abs_sub_abs_le_abs_sub p p0, hp0, hdp, heps, hy_pos]
  have hr0 : |p0 / q0| ≤ 4 := by rw [abs_div, div_le_iff₀ hq0_pos]; linarith only [hp0, hq0]
  have hr : |p / q| ≤ 9 := by rw [abs_div, div_le_iff₀ hq_pos]; linarith only [hp_le, hq_ge]
  refine ⟨hr0, hr, ?_⟩
  have heq : p / q - p0 / q0 = ((p - p0) - (p0 / q0) * (q - q0)) / q := by
    field_simp [(abs_pos.mp hq_pos), (abs_pos.mp hq0_pos)]; ring
  rw [heq, abs_div]
  have hnum : |(p - p0) - (p0 / q0) * (q - q0)| < 10 * y ^ (-(5 : ℤ)) := by
    have h1 : |(p - p0) - (p0 / q0) * (q - q0)| ≤ |p - p0| + |p0 / q0| * |q - q0| := by
      simpa [abs_mul] using abs_sub (p - p0) ((p0 / q0) * (q - q0))
    have h2 := mul_le_mul hr0 hdq.le (abs_nonneg _) (by norm_num)
    linarith only [h1, h2, hdp]
  have hdiv : |(p - p0) - (p0 / q0) * (q - q0)| / |q| < (10 * y ^ (-(5 : ℤ))) / (y / 3) :=
    lt_of_lt_of_le (div_lt_div_of_pos_right hnum hq_pos)
      (div_le_div_of_nonneg_left (by positivity) (by linarith only [hy_pos]) hq_ge)
  have hrhs : (10 * y ^ (-(5 : ℤ))) / (y / 3) = 30 * y ^ (-(6 : ℤ)) := by
    rw [show (-(6 : ℤ)) = -(5 : ℤ) + -(1 : ℤ) by norm_num, zpow_add₀ hy_pos.ne', zpow_neg_one]
    field_simp [hy_pos.ne']; ring
  rwa [hrhs] at hdiv

private lemma large_y_ABD_pert {L : ℝ} (hy : 20 ≤ Real.pi * Real.exp L) :
    let y := Real.pi * Real.exp L
    |postBarrierA L - firstA y| < 3000 * y ^ (-(5 : ℤ)) ∧
      |postBarrierB L - firstB y| < 260000 * y ^ (-(6 : ℤ)) ∧
      |postBarrierD L - firstD y| < 125000 * y ^ (-(6 : ℤ)) := by
  set y : ℝ := Real.pi * Real.exp L
  set e5 : ℝ := y ^ (-(5 : ℤ))
  set e6 : ℝ := y ^ (-(6 : ℤ))
  have hy_pos : 0 < y := by linarith only [hy]
  have he5_pos : 0 < e5 := by positivity
  have he6_pos : 0 < e6 := by positivity
  have hy_e6 : y * e6 = e5 := by
    dsimp [e5, e6]
    rw [show (-(6 : ℤ)) = -(5 : ℤ) + -(1 : ℤ) by norm_num, zpow_add₀ hy_pos.ne', zpow_neg_one]
    field_simp [hy_pos.ne']
  have hPbar := firstPBar_bounds_20 hy
  have hinv := first_invariants_bounds_20 hy
  have hsp := phasePj_split (by linarith only [hy] : (3 / 2 : ℝ) < y)
  have hdP0 : |phaseP L - firstPBar0 y| < 2 * e5 := by
    rw [hsp.1, add_sub_cancel_left]; exact tailLogL_deriv_bounds_20 hy (by omega) (by omega)
  have hdP1 : |phasePj 1 L - firstPBar1 y| < 2 * e5 := by
    rw [hsp.2.1, add_sub_cancel_left]; exact tailLogL_deriv_bounds_20 hy (by omega) (by omega)
  have hdP2 : |phasePj 2 L - firstPBar2 y| < 2 * e5 := by
    rw [hsp.2.2.1, add_sub_cancel_left]; exact tailLogL_deriv_bounds_20 hy (by omega) (by omega)
  have hdP3 : |phasePj 3 L - firstPBar3 y| < 2 * e5 := by
    rw [hsp.2.2.2.1, add_sub_cancel_left]; exact tailLogL_deriv_bounds_20 hy (by omega) (by omega)
  have hdP4 : |phasePj 4 L - firstPBar4 y| < 2 * e5 := by
    rw [hsp.2.2.2.2, add_sub_cancel_left]; exact tailLogL_deriv_bounds_20 hy (by omega) (by omega)
  have habs : ∀ x : ℝ, y / 2 < -x → -x < 2 * y → |x| ≤ 2 * y ∧ y / 2 ≤ |x| := fun x h1 h2 ↦ by
    rw [abs_of_neg (by linarith only [h1, hy_pos])]
    exact ⟨by linarith only [h2], by linarith only [h1]⟩
  have hb0 := habs _ hPbar.1.1 hPbar.1.2
  have hb1 := habs _ hPbar.2.1.1 hPbar.2.1.2
  obtain ⟨hr0b, hr0, hdr0⟩ := ratio_pert_bound hy hb0.1 hb1.2 hdP0 hdP1
  obtain ⟨_, hr2, hdr2⟩ :=
    ratio_pert_bound hy (habs _ hPbar.2.2.1.1 hPbar.2.2.1.2).1 hb1.2 hdP2 hdP1
  obtain ⟨_, hr3, hdr3⟩ :=
    ratio_pert_bound hy (habs _ hPbar.2.2.2.1.1 hPbar.2.2.2.1.2).1 hb1.2 hdP3 hdP1
  obtain ⟨_, hr4, hdr4⟩ :=
    ratio_pert_bound hy (habs _ hPbar.2.2.2.2.1 hPbar.2.2.2.2.2).1 hb1.2 hdP4 hdP1
  set r0 := phaseP L / phasePj 1 L
  set r0b := firstPBar0 y / firstPBar1 y
  have hr0b2 : |r0b ^ 2| ≤ 16 := by rw [abs_pow]; nlinarith only [hr0b, abs_nonneg r0b]
  have hr0b3 : |r0b ^ 3| ≤ 64 := by
    rw [abs_pow]; have : |r0b| ^ 2 ≤ 16 := by nlinarith only [hr0b, abs_nonneg r0b]
    nlinarith only [hr0b, this, abs_nonneg r0b]
  have hdr0_2 : |r0 ^ 2 - r0b ^ 2| ≤ 390 * e6 := by
    have h := abs_mul_sub_mul hr0b hr0 hdr0.le hdr0.le
    rw [show r0 * r0 - r0b * r0b = r0 ^ 2 - r0b ^ 2 by ring] at h; linarith only [h]
  have hdr0_3 : |r0 ^ 3 - r0b ^ 3| ≤ 3990 * e6 := by
    have h := abs_mul_sub_mul hr0b2 hr0 hdr0_2 hdr0.le
    rw [show r0 ^ 2 * r0 - r0b ^ 2 * r0b = r0 ^ 3 - r0b ^ 3 by ring] at h; linarith only [h]
  have hdC : |normC L - firstC y| ≤ 78 * e5 := by
    have hneg0 : |-firstPBar0 y| ≤ 2 * y := by rw [abs_neg]; exact hb0.1
    have hnegd : |-phaseP L - -firstPBar0 y| ≤ 2 * e5 := by
      rw [show -phaseP L - -firstPBar0 y = -(phaseP L - firstPBar0 y) by ring, abs_neg]
      exact hdP0.le
    have h := abs_mul_sub_mul hneg0 hr0 hnegd hdr0.le
    rw [show -phaseP L * r0 - -firstPBar0 y * r0b = normC L - firstC y by
      rw [normC_def, firstC]; dsimp [r0, r0b]; ring] at h
    have hmul : 2 * y * (30 * e6) = 60 * e5 := by
      calc 2 * y * (30 * e6) = 60 * (y * e6) := by ring
        _ = 60 * e5 := by rw [hy_e6]
    linarith only [h, hmul]
  have hdal : |normAlpha L - firstAlpha y| ≤ 390 * e6 := by
    have h := abs_mul_sub_mul hr0b hr2 hdr0.le hdr2.le
    rw [show r0 * (phasePj 2 L / phasePj 1 L) - r0b * (firstPBar2 y / firstPBar1 y) =
      normAlpha L - firstAlpha y by rw [normAlpha_def, firstAlpha]; dsimp [r0, r0b]; ring] at h
    linarith only [h]
  have hdbe : |normBeta L - firstBeta y| ≤ 3990 * e6 := by
    have h := abs_mul_sub_mul hr0b2 hr3 hdr0_2 hdr3.le
    rw [show r0 ^ 2 * (phasePj 3 L / phasePj 1 L) - r0b ^ 2 * (firstPBar3 y / firstPBar1 y) =
      normBeta L - firstBeta y by rw [normBeta_def, firstBeta]; dsimp [r0, r0b]; ring] at h
    linarith only [h]
  have hdga : |normGamma L - firstGamma y| ≤ 37830 * e6 := by
    have h := abs_mul_sub_mul hr0b3 hr4 hdr0_3 hdr4.le
    rw [show r0 ^ 3 * (phasePj 4 L / phasePj 1 L) - r0b ^ 3 * (firstPBar4 y / firstPBar1 y) =
      normGamma L - firstGamma y by rw [normGamma_def, firstGamma]; dsimp [r0, r0b]; ring] at h
    linarith only [h]
  have he5_le : e5 ≤ (20 : ℝ) ^ (-(5 : ℤ)) := by
    dsimp [e5]; rw [zpow_neg, zpow_neg]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hy 5)
  have he6_le : e6 ≤ (20 : ℝ) ^ (-(6 : ℤ)) := by
    dsimp [e6]; rw [zpow_neg, zpow_neg]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hy 6)
  have hC_le : |normC L| ≤ 101 / 100 * y := by
    have h1 := abs_add_le (firstC y) (normC L - firstC y)
    rw [add_sub_cancel, abs_of_pos hinv.1.1] at h1
    have h2 : 78 * e5 ≤ 1 / 100 * y :=
      calc 78 * e5 ≤ 78 * (20 : ℝ) ^ (-(5 : ℤ)) := by linarith only [he5_le]
        _ ≤ 1 / 100 * 20 := by norm_num
        _ ≤ 1 / 100 * y := by linarith only [hy]
    linarith only [h1, hinv.1.2, hdC, h2]
  have hal_le : |normAlpha L| ≤ 101 / 100 := by
    have h1 := abs_add_le (firstAlpha y) (normAlpha L - firstAlpha y)
    rw [add_sub_cancel, abs_of_pos hinv.2.1.1] at h1
    have h2 : 390 * e6 ≤ 1 / 100 :=
      calc 390 * e6 ≤ 390 * (20 : ℝ) ^ (-(6 : ℤ)) := by linarith only [he6_le]
        _ ≤ 1 / 100 := by norm_num
    linarith only [h1, hinv.2.1.2, hdal, h2]
  have halb_le : |firstAlpha y| ≤ 1 := by rw [abs_of_pos hinv.2.1.1]; exact hinv.2.1.2.le
  have hbeb_le : |firstBeta y| ≤ 1 := by rw [abs_of_pos hinv.2.2.1.1]; exact hinv.2.2.1.2.le
  have h2al_le : |2 - firstAlpha y| ≤ 2 := by
    rw [abs_of_pos (by linarith only [hinv.2.1.2])]; linarith only [hinv.2.1.1]
  have hdalbe := abs_mul_sub_mul hbeb_le hal_le hdbe hdal
  have hdal2 : |normAlpha L ^ 2 - firstAlpha y ^ 2| ≤ 1000 * e6 := by
    have h := abs_mul_sub_mul halb_le hal_le hdal hdal
    rw [show normAlpha L * normAlpha L - firstAlpha y * firstAlpha y =
      normAlpha L ^ 2 - firstAlpha y ^ 2 by ring] at h
    linarith only [h, he6_pos]
  have hdal3 : |normAlpha L ^ 3 - firstAlpha y ^ 3| ≤ 1500 * e6 := by
    have hsq : |firstAlpha y ^ 2| ≤ 1 := by
      rw [abs_pow]; nlinarith only [halb_le, abs_nonneg (firstAlpha y)]
    have h := abs_mul_sub_mul hsq hal_le hdal2 hdal
    rw [show normAlpha L ^ 2 * normAlpha L - firstAlpha y ^ 2 * firstAlpha y =
      normAlpha L ^ 3 - firstAlpha y ^ 3 by ring] at h
    linarith only [h, he6_pos]
  refine ⟨?_, ?_, ?_⟩
  · have hd2al : |(2 - normAlpha L) - (2 - firstAlpha y)| ≤ 390 * e6 := by
      rw [show (2 - normAlpha L) - (2 - firstAlpha y) = -(normAlpha L - firstAlpha y) by ring,
        abs_neg]
      exact hdal
    have h := abs_mul_sub_mul h2al_le hC_le hd2al hdC
    rw [show postBarrierA L - firstA y =
        2 * ((2 - normAlpha L) * normC L - (2 - firstAlpha y) * firstC y) by
      rw [postBarrierA_def, firstA]; ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hmul : 390 * e6 * (101 / 100 * y) = 3939 / 10 * e5 := by
      calc 390 * e6 * (101 / 100 * y) = 3939 / 10 * (y * e6) := by ring
        _ = 3939 / 10 * e5 := by rw [hy_e6]
    linarith only [h, hmul, he5_pos]
  · have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      linarith [abs_sub (a + b) c, abs_add_le a b]
    rw [show postBarrierB L - firstB y = (normGamma L - firstGamma y) +
        2 * (normBeta L - firstBeta y) -
        3 * (normBeta L * normAlpha L - firstBeta y * firstAlpha y) by
      rw [postBarrierB_def, firstB]; ring]
    have h0 := htri (normGamma L - firstGamma y) (2 * (normBeta L - firstBeta y))
      (3 * (normBeta L * normAlpha L - firstBeta y * firstAlpha y))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 3)] at h0
    linarith only [h0, hdga, hdbe, hdalbe, he6_pos]
  · have htri : ∀ a b c : ℝ, |a + b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      linarith [abs_sub (a + b) c, abs_add_le a b]
    rw [show postBarrierD L - firstD y = 2 * (normAlpha L ^ 2 - firstAlpha y ^ 2) +
        2 * (normBeta L * normAlpha L - firstBeta y * firstAlpha y) -
        4 * (normAlpha L ^ 3 - firstAlpha y ^ 3) by
      rw [postBarrierD_def, firstD]; ring]
    have h0 := htri (2 * (normAlpha L ^ 2 - firstAlpha y ^ 2))
      (2 * (normBeta L * normAlpha L - firstBeta y * firstAlpha y))
      (4 * (normAlpha L ^ 3 - firstAlpha y ^ 3))
    simp only [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 4)] at h0
    linarith only [h0, hdal2, hdalbe, hdal3, he6_pos]

/-- **Analytic large-$y$ bounds**: for $y = \pi e^L \ge 20$, the post-barrier cubic coefficients
satisfy $\mathsf{A}(L) \ge y/2$, $3/y < \mathsf{B}(L) < 6/y$, and $\mathsf{D}(L) \ge 3/y$. -/
theorem analytic_large_y_bounds {L : ℝ} (hy : 20 ≤ Real.pi * Real.exp L) :
    (Real.pi * Real.exp L) / 2 ≤ postBarrierA L ∧
      3 / (Real.pi * Real.exp L) < postBarrierB L ∧
      postBarrierB L < 6 / (Real.pi * Real.exp L) ∧
      3 / (Real.pi * Real.exp L) ≤ postBarrierD L := by
  set y : ℝ := Real.pi * Real.exp L
  have hy_pos : 0 < y := by linarith only [hy]
  have hinv := first_invariants_bounds_20 hy
  obtain ⟨hA_p, hB_p, hD_p⟩ := large_y_ABD_pert hy
  have hy5_le : y ^ (-(5 : ℤ)) ≤ (20 : ℝ) ^ (-(5 : ℤ)) := by
    rw [zpow_neg, zpow_neg]
    exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by norm_num) hy 5)
  have hy6_eq : y ^ (-(6 : ℤ)) = y ^ (-(5 : ℤ)) / y := by
    rw [show (-(6 : ℤ)) = -(5 : ℤ) + -(1 : ℤ) by norm_num, zpow_add₀ hy_pos.ne', zpow_neg_one,
      div_eq_mul_inv]
  have hA_err : 3000 * y ^ (-(5 : ℤ)) ≤ y / 2 :=
    calc 3000 * y ^ (-(5 : ℤ)) ≤ 3000 * (20 : ℝ) ^ (-(5 : ℤ)) := by linarith only [hy5_le]
      _ ≤ 20 / 2 := by norm_num
      _ ≤ y / 2 := by linarith only [hy]
  have hB_err : 260000 * y ^ (-(6 : ℤ)) ≤ 4 / (5 * y) := by
    rw [hy6_eq, ← mul_div_assoc, show 4 / (5 * y) = (4 / 5) / y by ring]
    exact div_le_div_of_nonneg_right
      (calc 260000 * y ^ (-(5 : ℤ)) ≤ 260000 * (20 : ℝ) ^ (-(5 : ℤ)) := by linarith only [hy5_le]
        _ ≤ 4 / 5 := by norm_num) hy_pos.le
  have hD_err : 125000 * y ^ (-(6 : ℤ)) ≤ 1 / y := by
    rw [hy6_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (calc 125000 * y ^ (-(5 : ℤ)) ≤ 125000 * (20 : ℝ) ^ (-(5 : ℤ)) := by linarith only [hy5_le]
        _ ≤ 1 := by norm_num) hy_pos.le
  have hB_gap1 : 19 / (5 * y) - 4 / (5 * y) = 3 / y := by field_simp [hy_pos.ne']; ring
  have hB_gap2 : 5 / y + 4 / (5 * y) ≤ 6 / y := by
    rw [show 5 / y + 4 / (5 * y) = (29 / 5) / y by field_simp [hy_pos.ne']; ring]
    exact div_le_div_of_nonneg_right (by norm_num) hy_pos.le
  have hD_gap : 4 / y - 1 / y = 3 / y := by field_simp [hy_pos.ne']; ring
  exact ⟨by linarith only [(abs_lt.mp hA_p).1, hinv.2.2.2.1, hA_err],
    by linarith only [(abs_lt.mp hB_p).1, hinv.2.2.2.2.1, hB_err, hB_gap1],
    by linarith only [(abs_lt.mp hB_p).2, hinv.2.2.2.2.2.1, hB_err, hB_gap2],
    by linarith only [(abs_lt.mp hD_p).1, hinv.2.2.2.2.2.2, hD_err, hD_gap]⟩

/-- **Analytic large-$y$ monotonicity**: for all $L$ with $\pi e^L \ge 20$ and all $\delta \ge 0$,
$\partial_L \mathcal{F}(\delta; L) < 0$. -/
theorem analytic_large_y_monotonicity {L δ : ℝ}
    (hy : 20 ≤ Real.pi * Real.exp L) (hδ : 0 ≤ δ) :
    deriv (fun x ↦ quarticF δ x) L < 0 := by
  set y : ℝ := Real.pi * Real.exp L
  have hy_pos : 0 < y := by linarith only [hy]
  obtain ⟨hA, hBlo, hBhi, hD⟩ := analytic_large_y_bounds hy
  change y / 2 ≤ postBarrierA L at hA; change 3 / y < postBarrierB L at hBlo
  change postBarrierB L < 6 / y at hBhi; change 3 / y ≤ postBarrierD L at hD
  have hA_pos : 0 < postBarrierA L := by linarith only [hA, hy_pos]
  have hB_pos : 0 < postBarrierB L := lt_trans (div_pos (by norm_num) hy_pos) hBlo
  have hD_pos : 0 < postBarrierD L := lt_of_lt_of_le (div_pos (by norm_num) hy_pos) hD
  have hAD2 : 27 * (y / 2) * (3 / y) ^ 2 ≤ 27 * postBarrierA L * postBarrierD L ^ 2 :=
    mul_le_mul (by linarith only [hA]) (pow_le_pow_left₀ (by positivity) hD 2)
      (by positivity) (by positivity)
  have hB3 : postBarrierB L ^ 3 < (6 / y) ^ 3 := pow_lt_pow_left₀ hBhi hB_pos.le (by decide)
  have hgap : 4 * (6 / y) ^ 3 < 27 * (y / 2) * (3 / y) ^ 2 := by
    rw [show 27 * (y / 2) * (3 / y) ^ 2 = 243 / (2 * y) by field_simp [hy_pos.ne']; ring,
      show 4 * (6 / y) ^ 3 = 864 / y ^ 3 by field_simp [hy_pos.ne']; ring,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hmul := mul_lt_mul_of_pos_right (by nlinarith only [hy] : 864 * 2 < 243 * y ^ 2) hy_pos
    linarith only [hmul]
  exact partialL_quarticF_neg_of_disc_pos (L_pos_of_pi_mul_exp_ge_four (by linarith only [hy]))
    hA_pos hB_pos hD_pos (by linarith only [hAD2, hB3, hgap]) hδ

/-! ### 4. Anchor at $L = 0.80$ and Global Post-Barrier Bound -/

private def anchor080Inv :
    Option (ScaledInterval × ScaledInterval × ScaledInterval × ScaledInterval) :=
  evalFullInvariants ⟨69917000, 69918000⟩

private def checkAnchor080 (C0 al0Sq be0 dIv : ScaledInterval) : Bool :=
  let c3 := ((ScaledInterval.ofInt postS 12).add (mulNat C0 2)).neg
  let h1 := c3.add (mulNat dIv 6)
  let h2 := (ScaledInterval.ofInt postS 6).add (dIv.mul postS h1)
  let h3 := be0.add (dIv.mul postS h2)
  let FIv := (dIv.mul postS h3).sub al0Sq
  decide (FIv.hi * 100000 < -4482 * (postS : ℤ))

private def runAnchor080 : Bool :=
  match anchor080Inv with
  | some (C0, al0, be0, _) =>
    bisect1D 12 (checkAnchor080 C0 (al0.sq postS) be0) 0 (postS : ℤ)
  | none => false

private theorem cert_anchor_080 : runAnchor080 = true := by
  decide +kernel

private lemma checkAnchor080_sound {C0 al0Sq be0 dIv : ScaledInterval}
    (hchk : checkAnchor080 C0 al0Sq be0 dIv = true)
    {L δ : ℝ} (hC : C0.mem postS (normC L)) (hal2 : al0Sq.mem postS (normAlpha L ^ 2))
    (hbe : be0.mem postS (normBeta L)) (hδ : dIv.mem postS δ) :
    quarticF δ L < -(4482 / 100000 : ℝ) := by
  have hS : 0 < postS := by decide
  unfold checkAnchor080 at hchk
  simp only [decide_eq_true_eq] at hchk
  have hc3 := ScaledInterval.mem_neg
    (ScaledInterval.mem_add (ScaledInterval.mem_ofInt hS 12) (mem_mulNat 2 hC))
  have hh1 := ScaledInterval.mem_add hc3 (mem_mulNat 6 hδ)
  have hh2 := ScaledInterval.mem_add (ScaledInterval.mem_ofInt hS 6)
    (ScaledInterval.mem_mul hS hδ hh1)
  have hh3 := ScaledInterval.mem_add hbe (ScaledInterval.mem_mul hS hδ hh2)
  have hF := ScaledInterval.mem_sub (ScaledInterval.mem_mul hS hδ hh3) hal2
  push_cast at hF
  rw [show δ * (normBeta L + δ * (6 + δ * (-(12 + normC L * 2) + δ * 6))) - normAlpha L ^ 2 =
      quarticF δ L by rw [quarticF_def]; ring] at hF
  have hlt := mem_lt_of_lt hS (p := -4482) (q := 100000) (by decide) hchk hF
  push_cast at hlt; linarith only [hlt]

/-- **Anchor at $L = 0.80$**: $\mathcal{F}(\delta; 0.80) < -0.04482$ for all
$0 \le \delta \le 1$. -/
theorem quarticF_anchor_080 {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    quarticF δ (8 / 10) < -(4482 / 100000 : ℝ) := by
  have hS : 0 < postS := by decide
  have hy_gt := pi_mul_exp_080_gt
  have hy_lt := pi_mul_exp_080_lt
  have hyMem : (ScaledInterval.mk 69917000 69918000).mem postS (Real.pi * Real.exp (8 / 10)) := by
    rw [ScaledInterval.mem_mk]; dsimp [postS]; constructor <;> linarith
  have hrun := cert_anchor_080
  unfold runAnchor080 at hrun
  split at hrun <;> try contradiction
  rename_i C0 al0 be0 ga0 hinv
  obtain ⟨hC, hal, hbe, _⟩ := evalFullInvariants_sound (by linarith) hyMem hinv
  exact bisect1D_sound (S := postS)
    (fun _ hchk _ hδMem ↦ checkAnchor080_sound hchk hC (ScaledInterval.mem_sq hS hal) hbe hδMem)
    hrun (x := δ) (by dsimp [postS]; norm_num; linarith) (by dsimp [postS]; norm_num; linarith)

/-- **Global post-barrier bound**: $\mathcal{F}(\delta; L) < 0$ for all $0 \le \delta \le 1$ and
all $L \ge 0.80$. -/
theorem quarticF_neg_post_barrier {δ L : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (hL : (8 / 10 : ℝ) ≤ L) :
    quarticF δ L < 0 := by
  have hcd : ContDiffOn ℝ ⊤ (fun x ↦ quarticF δ x) (Set.Ioi 0) := by
    rw [show (fun x ↦ quarticF δ x) = fun x ↦ 6 * δ ^ 2 * (1 - δ) ^ 2 - 2 * normC x * δ ^ 3 +
        normBeta x * δ - normAlpha x ^ 2 from funext fun x ↦ quarticF_def δ x]
    exact (((contDiffOn_const.sub
        ((contDiffOn_const.mul contDiffOn_normC).mul contDiffOn_const)).add
      (contDiffOn_normBeta.mul contDiffOn_const)).sub (contDiffOn_normAlpha.pow 2))
  have hsub : Set.Ici (8 / 10 : ℝ) ⊆ Set.Ioi 0 := fun x hx ↦
    Set.mem_Ioi.mpr (lt_of_lt_of_le (by norm_num) (Set.mem_Ici.mp hx))
  have hanti : AntitoneOn (fun x ↦ quarticF δ x) (Set.Ici (8 / 10 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici _) (hcd.continuousOn.mono hsub)
      ((hcd.differentiableOn (by simp)).mono (interior_subset.trans hsub)) fun x hx ↦ ?_
    have hx8 : (8 / 10 : ℝ) ≤ x := interior_subset hx
    have hy : (699 / 100 : ℝ) ≤ Real.pi * Real.exp x := by
      have h1 : Real.pi * Real.exp (8 / 10) ≤ Real.pi * Real.exp x :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx8) Real.pi_pos.le
      linarith [pi_mul_exp_080_gt]
    rcases le_total (Real.pi * Real.exp x) 20 with h20 | h20
    · exact (partialL_quarticF_neg_finite_post hy h20 hδ0).le
    · exact (analytic_large_y_monotonicity h20 hδ0).le
  have hle : quarticF δ L ≤ quarticF δ (8 / 10) :=
    hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hL) hL
  linarith [quarticF_anchor_080 hδ0 hδ1]

end Papers.arxiv_2608_19160
