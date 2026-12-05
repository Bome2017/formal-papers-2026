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
public import Papers.arxiv_2608_19160.Defs
public import Papers.arxiv_2608_19160.DirectFirstTerm
public import Papers.arxiv_2608_19160.DirectTailBounds
public import Papers.arxiv_2608_19160.DirectTailPoly

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Papers.arxiv_2608_19160.IntervalCert

/-!
# Section 4.3: Perturbation Propagation and Proof I Continuation

This module completes Section 4 (Proof I) by publicly re-exporting the relative tail series,
shifted-polynomial derivative identities, and shared $L$-derivative envelopes from
`DirectTailPoly` and `DirectTailBounds`, and proving:

- Exact perturbation variables $\zeta(r) = \ell'(r) - r \ell''(r)$, $\eta(r) = \zeta(r) / B_1(r)$,
  and $\Lambda(r) = \log(1 + \eta(r))$, together with the exact splitting identities
  $B_0(r) = B_1(r) + \zeta(r)$ and
  $\mathcal{G}(r) - \mathcal{G}_1(r) = 2 r \zeta(r) - r^2 \Lambda''(r) + r \Lambda'(r)$.
- Certified perturbation propagation on $0.5932 \le 4r \le 1$, $1 \le 4r \le 4$, and $4r \ge 4$.
- Proof I continuation theorems: $B_0(r) > 0$, $\mathcal{G}(r) > 0$, $f(t) > 0$, and
  $(\log f)''(t) < 0$ for all $r \ge 0.5932 / 4$ ($t \ge (0.5932 / 4)^2$).

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology

private lemma contDiffOn_iteratedDeriv_of_isOpen {f : ℝ → ℝ} {s : Set ℝ}
    (hf : ContDiffOn ℝ ⊤ f s) (hs : IsOpen s) (k : ℕ) :
    ContDiffOn ℝ ⊤ (iteratedDeriv k f) s := by
  induction k with
  | zero => simpa [iteratedDeriv_zero] using hf
  | succ k ih =>
    have hEq : iteratedDeriv (k + 1) f = deriv (iteratedDeriv k f) := by
      ext x; simp [iteratedDeriv_succ]
    rw [hEq]
    exact ih.deriv_of_isOpen (m := ⊤) hs (by simp)

private lemma iteratedDeriv_two_eq (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 f x = deriv (deriv f) x := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]

private def epsDomain : Set ℝ := {L : ℝ | 3 / 2 < Real.pi * Real.exp L}

private lemma isOpen_epsDomain : IsOpen epsDomain :=
  isOpen_lt continuous_const (continuous_const.mul Real.continuous_exp)

private lemma mem_epsDomain_of_nonneg {L : ℝ} (hL : 0 ≤ L) : L ∈ epsDomain := by
  change 3 / 2 < Real.pi * Real.exp L
  have h1 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hL
  nlinarith [Real.pi_gt_three]

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {r : ℝ}
    (hf : ContDiffAt ℝ ⊤ f r) : DifferentiableAt ℝ (deriv f) r := by
  obtain ⟨s, hs, hcd⟩ := hf.contDiffOn (m := ⊤) (by simp) (by simp)
  obtain ⟨u, hu_sub, hu_open, hru⟩ := mem_nhds_iff.mp hs
  exact (((hcd.mono hu_sub).deriv_of_isOpen (m := ⊤) hu_open (by simp)).differentiableOn
    (by simp)).differentiableAt (hu_open.mem_nhds hru)

/-! ### 1. Perturbation Definitions and Exact Splitting Identities -/

/-- First-level perturbation $\zeta(r) = \ell'(r) - r \ell''(r)$ (with $r$-derivatives of
$\ell(r) = \mathrm{tailLogL}(4r)$). -/
noncomputable def pertZeta (r : ℝ) : ℝ :=
  deriv (fun x ↦ tailLogL (4 * x)) r - r * deriv (deriv (fun x ↦ tailLogL (4 * x))) r

/-- Definitional expansion of `pertZeta`. -/
theorem pertZeta_def (r : ℝ) :
    pertZeta r =
      deriv (fun x ↦ tailLogL (4 * x)) r - r * deriv (deriv (fun x ↦ tailLogL (4 * x))) r := by
  rfl

/-- Relative first-level perturbation $\eta(r) = \zeta(r) / B_1(r)$. -/
noncomputable def pertEta (r : ℝ) : ℝ := pertZeta r / firstLevelB1 r

/-- Definitional expansion of `pertEta`. -/
theorem pertEta_def (r : ℝ) : pertEta r = pertZeta r / firstLevelB1 r := by rfl

/-- Logarithmic perturbation $\Lambda(r) = \log(1 + \eta(r))$. -/
noncomputable def pertLambda (r : ℝ) : ℝ := Real.log (1 + pertEta r)

/-- Definitional expansion of `pertLambda`. -/
theorem pertLambda_def (r : ℝ) : pertLambda r = Real.log (1 + pertEta r) := by rfl

private lemma iteratedDeriv_comp_four (k : ℕ) {r : ℝ} (hr : 4 * r ∈ epsDomain) :
    iteratedDeriv k (fun x ↦ tailLogL (4 * x)) r = 4 ^ k * iteratedDeriv k tailLogL (4 * r) := by
  induction k generalizing r with
  | zero => simp [iteratedDeriv_zero]
  | succ k ih =>
    have hopen : IsOpen {x : ℝ | 4 * x ∈ epsDomain} :=
      isOpen_epsDomain.preimage (continuous_const.mul continuous_id)
    have heq : iteratedDeriv k (fun x ↦ tailLogL (4 * x)) =ᶠ[𝓝 r]
        fun x ↦ 4 ^ k * iteratedDeriv k tailLogL (4 * x) :=
      Filter.eventually_of_mem (hopen.mem_nhds hr) fun _ hx ↦ ih hx
    have hcd := contDiffOn_iteratedDeriv_of_isOpen contDiffOn_tailLogL_of_gt isOpen_epsDomain k
    have hd : HasDerivAt (iteratedDeriv k tailLogL) (iteratedDeriv (k + 1) tailLogL (4 * r))
        (4 * r) := by
      rw [iteratedDeriv_succ]
      exact ((hcd.differentiableOn (by simp)).differentiableAt
        (isOpen_epsDomain.mem_nhds hr)).hasDerivAt
    have hcomp : HasDerivAt (fun x ↦ 4 ^ k * iteratedDeriv k tailLogL (4 * x))
        (4 ^ k * (iteratedDeriv (k + 1) tailLogL (4 * r) * 4)) r :=
      (hd.comp r (by simpa using (hasDerivAt_id' r).const_mul (4 : ℝ))).const_mul ((4 : ℝ) ^ k)
    rw [iteratedDeriv_succ, heq.deriv_eq, hcomp.deriv, pow_succ]; ring

private lemma logNegDerivA0_eq_of_mem {r : ℝ} (hr : 4 * r ∈ epsDomain) :
    logNegDerivA0 r = logNegDerivA1 r - deriv (fun x ↦ tailLogL (4 * x)) r := by
  have hopen : IsOpen {x : ℝ | 4 * x ∈ epsDomain} :=
    isOpen_epsDomain.preimage (continuous_const.mul continuous_id)
  have heq : (fun x ↦ Real.log (riemannThetaKernel x)) =ᶠ[𝓝 r]
      fun x ↦ Real.log (phi1 x) + tailLogL (4 * x) := by
    filter_upwards [hopen.mem_nhds hr] with x hx
    have hsplit := riemannThetaKernel_eq_of_gt hx
    rw [show 4 * x / 4 = x by ring] at hsplit
    rw [hsplit, Real.log_mul (phi1_pos_of_gt hx).ne' (by linarith [tailEpsL_pos_of_gt hx]),
      tailLogL_def]
  have hd1 : DifferentiableAt ℝ (fun x ↦ Real.log (phi1 x)) r :=
    ((contDiff_phi1.differentiable (by simp)) r).log (phi1_pos_of_gt hr).ne'
  have hd2 : DifferentiableAt ℝ (fun x ↦ tailLogL (4 * x)) r :=
    ((contDiffOn_tailLogL_of_gt.differentiableOn (by simp)).differentiableAt
      (isOpen_epsDomain.mem_nhds hr)).comp r (differentiableAt_id.const_mul 4)
  rw [logNegDerivA0_def, logNegDerivA1_def, heq.deriv_eq,
    (hd1.hasDerivAt.fun_add hd2.hasDerivAt).deriv]; ring

/-- Exact first-level splitting $B_0(r) = B_1(r) + \zeta(r)$ for $r \ge 0$. -/
theorem firstLevelB0_eq_firstLevelB1_add_pertZeta {r : ℝ} (hr : 0 ≤ r) :
    firstLevelB0 r = firstLevelB1 r + pertZeta r := by
  have hmem : 4 * r ∈ epsDomain := mem_epsDomain_of_nonneg (by linarith)
  have hopen : IsOpen {x : ℝ | 4 * x ∈ epsDomain} :=
    isOpen_epsDomain.preimage (continuous_const.mul continuous_id)
  have heq : logNegDerivA0 =ᶠ[𝓝 r]
      fun x ↦ logNegDerivA1 x - deriv (fun z ↦ tailLogL (4 * z)) x :=
    Filter.eventually_of_mem (hopen.mem_nhds hmem) fun _ hx ↦ logNegDerivA0_eq_of_mem hx
  have hd_ell : DifferentiableAt ℝ (deriv (fun z ↦ tailLogL (4 * z))) r := by
    have hcd : ContDiffOn ℝ ⊤ (fun z ↦ tailLogL (4 * z)) {x : ℝ | 4 * x ∈ epsDomain} :=
      contDiffOn_tailLogL_of_gt.comp (contDiff_const.mul contDiff_id).contDiffOn fun _ hx ↦ hx
    exact ((hcd.deriv_of_isOpen (m := ⊤) hopen (by simp)).differentiableOn
      (by simp)).differentiableAt (hopen.mem_nhds hmem)
  have hd_A1 : DifferentiableAt ℝ logNegDerivA1 r := by
    have hcd : ContDiffOn ℝ ⊤ (fun z ↦ Real.log (phi1 z)) {x : ℝ | 4 * x ∈ epsDomain} :=
      contDiff_phi1.contDiffOn.log fun _ hx ↦ (phi1_pos_of_gt hx).ne'
    have hcdA1 : ContDiffOn ℝ ⊤ logNegDerivA1 {x : ℝ | 4 * x ∈ epsDomain} := by
      rw [show logNegDerivA1 = fun z ↦ -deriv (fun x ↦ Real.log (phi1 x)) z from
        funext logNegDerivA1_def]
      exact (hcd.deriv_of_isOpen (m := ⊤) hopen (by simp)).neg
    exact (hcdA1.differentiableOn (by simp)).differentiableAt (hopen.mem_nhds hmem)
  rw [firstLevelB0_def, firstLevelB1_def, pertZeta_def, logNegDerivA0_eq_of_mem hmem, heq.deriv_eq,
    (hd_A1.hasDerivAt.fun_sub hd_ell.hasDerivAt).deriv]; ring

/-- Exact curvature perturbation identity
$\mathcal{G}(r) - \mathcal{G}_1(r) = 2 r \zeta(r) - r^2 \Lambda''(r) + r \Lambda'(r)$. -/
theorem proofIG_sub_proofIG1_eq {r : ℝ} (hr : 0 < r) (hB1 : 0 < firstLevelB1 r)
    (hB0 : 0 < firstLevelB0 r) :
    proofIG r - proofIG1 r =
      2 * r * pertZeta r - r ^ 2 * deriv (deriv pertLambda) r + r * deriv pertLambda r := by
  have hB1_at : ContDiffAt ℝ ⊤ firstLevelB1 r :=
    contDiffOn_firstLevelB1.contDiffAt (Ici_mem_nhds hr)
  have hB0_at : ContDiffAt ℝ ⊤ firstLevelB0 r := contDiff_firstLevelB0.contDiffAt
  have hnhds : ∀ᶠ x in 𝓝 r, 0 < x ∧ 0 < firstLevelB1 x ∧ 0 < firstLevelB0 x :=
    (isOpen_Ioi.eventually_mem hr).and
      ((hB1_at.continuousAt.eventually (isOpen_Ioi.mem_nhds hB1)).and
        (hB0_at.continuousAt.eventually (isOpen_Ioi.mem_nhds hB0)))
  have hlog_eq : (fun x ↦ Real.log (firstLevelB0 x)) =ᶠ[𝓝 r]
      fun x ↦ Real.log (firstLevelB1 x) + pertLambda x := by
    filter_upwards [hnhds] with x ⟨hx, h1, h0⟩
    have hsplit : firstLevelB0 x = firstLevelB1 x * (1 + pertEta x) := by
      rw [firstLevelB0_eq_firstLevelB1_add_pertZeta hx.le, pertEta_def]
      field_simp [h1.ne']
    have h1eta : 0 < 1 + pertEta x := by
      have : firstLevelB1 x * (1 + pertEta x) = firstLevelB0 x := hsplit.symm
      nlinarith
    rw [hsplit, Real.log_mul h1.ne' h1eta.ne', pertLambda_def]
  have hcd_B1 : ContDiffAt ℝ ⊤ (fun x ↦ Real.log (firstLevelB1 x)) r :=
    (Real.contDiffAt_log.mpr hB1.ne').comp r hB1_at
  have hcd_B0 : ContDiffAt ℝ ⊤ (fun x ↦ Real.log (firstLevelB0 x)) r :=
    (Real.contDiffAt_log.mpr hB0.ne').comp r hB0_at
  have hcd_lam : ContDiffAt ℝ ⊤ pertLambda r := by
    have heq : pertLambda =ᶠ[𝓝 r]
        fun x ↦ Real.log (firstLevelB0 x) - Real.log (firstLevelB1 x) := by
      filter_upwards [hlog_eq] with x hx; linarith
    exact (hcd_B0.sub hcd_B1).congr_of_eventuallyEq heq
  have hd1_eq : deriv (fun x ↦ Real.log (firstLevelB0 x)) =ᶠ[𝓝 r]
      fun x ↦ deriv (fun z ↦ Real.log (firstLevelB1 z)) x + deriv pertLambda x := by
    filter_upwards [hlog_eq.eventuallyEq_nhds, hcd_B1.eventually (by simp),
      hcd_lam.eventually (by simp)] with x hxe h1e hle
    rw [hxe.deriv_eq,
      ((h1e.differentiableAt (by simp)).hasDerivAt.fun_add
        (hle.differentiableAt (by simp)).hasDerivAt).deriv]
  have hd2_eq : deriv (deriv (fun x ↦ Real.log (firstLevelB0 x))) r =
      deriv (deriv (fun x ↦ Real.log (firstLevelB1 x))) r + deriv (deriv pertLambda) r := by
    rw [hd1_eq.deriv_eq,
      ((differentiableAt_deriv_of_contDiffAt hcd_B1).hasDerivAt.fun_add
        (differentiableAt_deriv_of_contDiffAt hcd_lam).hasDerivAt).deriv]
  rw [proofIG_def, proofIG1_def, firstLevelB0_eq_firstLevelB1_add_pertZeta hr.le,
    hd1_eq.eq_of_nhds, hd2_eq]; ring

/-! ### 2. Perturbation Propagation and Region Bounds -/

private lemma proofIG_diff_bound {r B1Min q1Max q2Max d1 d2 d3 d4 : ℝ}
    (hr : 0 < r) (hB1Min : 0 < B1Min) (hB1 : B1Min < firstLevelB1 r)
    (hB1p : 0 < deriv firstLevelB1 r) (hq1 : deriv firstLevelB1 r / firstLevelB1 r < q1Max)
    (hB1pp : 0 < deriv (deriv firstLevelB1) r)
    (hq2 : deriv (deriv firstLevelB1) r / firstLevelB1 r < q2Max)
    (hd1 : |iteratedDeriv 1 tailLogL (4 * r)| ≤ d1)
    (hd2 : |iteratedDeriv 2 tailLogL (4 * r)| ≤ d2)
    (hd3 : |iteratedDeriv 3 tailLogL (4 * r)| ≤ d3)
    (hd4 : |iteratedDeriv 4 tailLogL (4 * r)| ≤ d4)
    (he0_lt : (4 * d1 + r * (16 * d2)) / B1Min < 1) :
    let z0 := 4 * d1 + r * (16 * d2)
    let z1 := r * (64 * d3)
    let z2 := 64 * d3 + r * (256 * d4)
    let e0 := z0 / B1Min
    let e1 := z1 / B1Min + e0 * q1Max
    let e2 := z2 / B1Min + 2 * e1 * q1Max + e0 * q2Max
    let lam1 := e1 / (1 - e0)
    let lam2 := e2 / (1 - e0) + lam1 ^ 2
    0 < firstLevelB0 r ∧ |proofIG r - proofIG1 r| ≤ 2 * r * z0 + r ^ 2 * lam2 + r * lam1 := by
  have hB1_pos : 0 < firstLevelB1 r := lt_trans hB1Min hB1
  have hq1_pos : 0 < q1Max := lt_trans (div_pos hB1p hB1_pos) hq1
  have hq2_pos : 0 < q2Max := lt_trans (div_pos hB1pp hB1_pos) hq2
  have hmem : 4 * r ∈ epsDomain := mem_epsDomain_of_nonneg (by linarith)
  have hopen : IsOpen {x : ℝ | 4 * x ∈ epsDomain} :=
    isOpen_epsDomain.preimage (continuous_const.mul continuous_id)
  have hcd_ell : ContDiffOn ℝ ⊤ (fun x ↦ tailLogL (4 * x)) {x : ℝ | 4 * x ∈ epsDomain} :=
    contDiffOn_tailLogL_of_gt.comp (contDiff_const.mul contDiff_id).contDiffOn fun _ hx ↦ hx
  have hl1 : |iteratedDeriv 1 (fun x ↦ tailLogL (4 * x)) r| ≤ 4 * d1 := by
    rw [iteratedDeriv_comp_four 1 hmem, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 ^ 1)]
    linarith
  have hl2 : |iteratedDeriv 2 (fun x ↦ tailLogL (4 * x)) r| ≤ 16 * d2 := by
    rw [iteratedDeriv_comp_four 2 hmem, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 ^ 2)]
    linarith
  have hl3 : |iteratedDeriv 3 (fun x ↦ tailLogL (4 * x)) r| ≤ 64 * d3 := by
    rw [iteratedDeriv_comp_four 3 hmem, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 ^ 3)]
    linarith
  have hl4 : |iteratedDeriv 4 (fun x ↦ tailLogL (4 * x)) r| ≤ 256 * d4 := by
    rw [iteratedDeriv_comp_four 4 hmem, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4 ^ 4)]
    linarith
  have hdz : ∀ x, 4 * x ∈ epsDomain →
      deriv pertZeta x = -x * iteratedDeriv 3 (fun z ↦ tailLogL (4 * z)) x := fun x hx ↦ by
    have hd1_at : DifferentiableAt ℝ (iteratedDeriv 1 (fun z ↦ tailLogL (4 * z))) x :=
      ((contDiffOn_iteratedDeriv_of_isOpen hcd_ell hopen 1).differentiableOn
        (by simp)).differentiableAt (hopen.mem_nhds hx)
    have hd2_at : DifferentiableAt ℝ (iteratedDeriv 2 (fun z ↦ tailLogL (4 * z))) x :=
      ((contDiffOn_iteratedDeriv_of_isOpen hcd_ell hopen 2).differentiableOn
        (by simp)).differentiableAt (hopen.mem_nhds hx)
    have hpe : pertZeta = fun z ↦ iteratedDeriv 1 (fun w ↦ tailLogL (4 * w)) z -
        z * iteratedDeriv 2 (fun w ↦ tailLogL (4 * w)) z := funext fun z ↦ by
      rw [pertZeta_def, iteratedDeriv_one, iteratedDeriv_two_eq]
    rw [hpe, (hd1_at.hasDerivAt.fun_sub ((hasDerivAt_id' x).fun_mul hd2_at.hasDerivAt)).deriv]
    rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]; ring
  have hdz2 : deriv (deriv pertZeta) r =
      -iteratedDeriv 3 (fun z ↦ tailLogL (4 * z)) r -
        r * iteratedDeriv 4 (fun z ↦ tailLogL (4 * z)) r := by
    have heq : deriv pertZeta =ᶠ[𝓝 r]
        fun x ↦ -x * iteratedDeriv 3 (fun z ↦ tailLogL (4 * z)) x :=
      Filter.eventually_of_mem (hopen.mem_nhds hmem) hdz
    have hd3_at : DifferentiableAt ℝ (iteratedDeriv 3 (fun z ↦ tailLogL (4 * z))) r :=
      ((contDiffOn_iteratedDeriv_of_isOpen hcd_ell hopen 3).differentiableOn
        (by simp)).differentiableAt (hopen.mem_nhds hmem)
    rw [heq.deriv_eq, (((hasDerivAt_id' r).fun_neg).fun_mul hd3_at.hasDerivAt).deriv,
      ← iteratedDeriv_succ]; ring
  have hz0 : |pertZeta r| ≤ 4 * d1 + r * (16 * d2) := by
    rw [pertZeta_def, ← iteratedDeriv_two_eq, ← iteratedDeriv_one]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hr]; gcongr
  have hz1 : |deriv pertZeta r| ≤ r * (64 * d3) := by
    rw [hdz r hmem, abs_mul, abs_neg, abs_of_pos hr]; gcongr
  have hz2 : |deriv (deriv pertZeta) r| ≤ 64 * d3 + r * (256 * d4) := by
    rw [hdz2]
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_of_pos hr]; gcongr
  set z0 := 4 * d1 + r * (16 * d2)
  set z1 := r * (64 * d3)
  set z2 := 64 * d3 + r * (256 * d4)
  set e0 := z0 / B1Min
  have hz0_nn : 0 ≤ z0 := le_trans (abs_nonneg _) hz0
  have hz1_nn : 0 ≤ z1 := le_trans (abs_nonneg _) hz1
  have hz2_nn : 0 ≤ z2 := le_trans (abs_nonneg _) hz2
  have heta0 : |pertEta r| ≤ e0 := by
    rw [pertEta_def, abs_div, abs_of_pos hB1_pos]
    exact le_trans (div_le_div_of_nonneg_right hz0 hB1_pos.le)
      (div_le_div_of_nonneg_left hz0_nn hB1Min hB1.le)
  have h1eta_lo : 1 - e0 ≤ 1 + pertEta r := by linarith [(abs_le.mp heta0).1]
  have h1eta_pos : 0 < 1 + pertEta r := by linarith
  have hB0_pos : 0 < firstLevelB0 r := by
    rw [firstLevelB0_eq_firstLevelB1_add_pertZeta hr.le]
    have : firstLevelB1 r * (1 + pertEta r) = firstLevelB1 r + pertZeta r := by
      rw [pertEta_def]; field_simp [hB1_pos.ne']
    rw [← this]; exact mul_pos hB1_pos h1eta_pos
  have hcd_z : ContDiffAt ℝ ⊤ pertZeta r := by
    have heq : pertZeta = fun z ↦ deriv (fun w ↦ tailLogL (4 * w)) z -
        z * deriv (deriv (fun w ↦ tailLogL (4 * w))) z := funext pertZeta_def
    rw [heq]
    have h1 := hcd_ell.deriv_of_isOpen (m := ⊤) hopen (by simp)
    have h2 := h1.deriv_of_isOpen (m := ⊤) hopen (by simp)
    exact (h1.contDiffAt (hopen.mem_nhds hmem)).sub
      (contDiffAt_id.mul (h2.contDiffAt (hopen.mem_nhds hmem)))
  have hcd_B1 : ContDiffAt ℝ ⊤ firstLevelB1 r :=
    contDiffOn_firstLevelB1.contDiffAt (Ici_mem_nhds hr)
  have hcd_eta : ContDiffAt ℝ ⊤ pertEta r := by
    rw [show pertEta = fun z ↦ pertZeta z / firstLevelB1 z from funext pertEta_def]
    exact hcd_z.div hcd_B1 hB1_pos.ne'
  have hprod_eq : pertZeta =ᶠ[𝓝 r] fun x ↦ pertEta x * firstLevelB1 x := by
    filter_upwards [hcd_B1.continuousAt.eventually (isOpen_Ioi.mem_nhds hB1_pos)] with x hx
    rw [pertEta_def, div_mul_cancel₀ _ hx.ne']
  have hd_prod1 : deriv pertZeta =ᶠ[𝓝 r]
      fun x ↦ deriv pertEta x * firstLevelB1 x + pertEta x * deriv firstLevelB1 x := by
    filter_upwards [hprod_eq.eventuallyEq_nhds, hcd_eta.eventually (by simp),
      hcd_B1.eventually (by simp)] with x hxe he1 hb1
    rw [hxe.deriv_eq,
      ((he1.differentiableAt (by simp)).hasDerivAt.fun_mul
        (hb1.differentiableAt (by simp)).hasDerivAt).deriv]
  have hd_prod2 : deriv (deriv pertZeta) r =
      deriv (deriv pertEta) r * firstLevelB1 r + 2 * deriv pertEta r * deriv firstLevelB1 r +
        pertEta r * deriv (deriv firstLevelB1) r := by
    rw [hd_prod1.deriv_eq,
      (((differentiableAt_deriv_of_contDiffAt hcd_eta).hasDerivAt.fun_mul
          (hcd_B1.differentiableAt (by simp)).hasDerivAt).fun_add
        ((hcd_eta.differentiableAt (by simp)).hasDerivAt.fun_mul
          (differentiableAt_deriv_of_contDiffAt hcd_B1).hasDerivAt)).deriv]
    ring
  have heta1_eq : deriv pertEta r =
      deriv pertZeta r / firstLevelB1 r - pertEta r * (deriv firstLevelB1 r / firstLevelB1 r) := by
    have h1 := hd_prod1.eq_of_nhds
    apply mul_right_cancel₀ hB1_pos.ne'
    simp only [sub_mul, div_mul_cancel₀ _ hB1_pos.ne', mul_assoc]; linarith
  have heta2_eq : deriv (deriv pertEta) r =
      deriv (deriv pertZeta) r / firstLevelB1 r -
        2 * deriv pertEta r * (deriv firstLevelB1 r / firstLevelB1 r) -
        pertEta r * (deriv (deriv firstLevelB1) r / firstLevelB1 r) := by
    apply mul_right_cancel₀ hB1_pos.ne'
    simp only [sub_mul, div_mul_cancel₀ _ hB1_pos.ne', mul_assoc]; linarith
  set e1 := z1 / B1Min + e0 * q1Max
  have heta1 : |deriv pertEta r| ≤ e1 := by
    rw [heta1_eq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos hB1_pos]
      exact le_trans (div_le_div_of_nonneg_right hz1 hB1_pos.le)
        (div_le_div_of_nonneg_left hz1_nn hB1Min hB1.le)
    · rw [abs_mul, abs_of_pos (div_pos hB1p hB1_pos)]
      exact mul_le_mul heta0 hq1.le (div_pos hB1p hB1_pos).le (by positivity)
  set e2 := z2 / B1Min + 2 * e1 * q1Max + e0 * q2Max
  have heta2 : |deriv (deriv pertEta) r| ≤ e2 := by
    rw [heta2_eq]
    have htri : ∀ a b c : ℝ, |a - b - c| ≤ |a| + |b| + |c| := fun a b c ↦ by
      linarith [abs_sub (a - b) c, abs_sub a b]
    refine (htri _ _ _).trans (add_le_add (add_le_add ?_ ?_) ?_)
    · rw [abs_div, abs_of_pos hB1_pos]
      exact le_trans (div_le_div_of_nonneg_right hz2 hB1_pos.le)
        (div_le_div_of_nonneg_left hz2_nn hB1Min hB1.le)
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2),
        abs_of_pos (div_pos hB1p hB1_pos)]
      have he1_nn : 0 ≤ e1 := le_trans (abs_nonneg _) heta1
      have hq1_nn : 0 ≤ deriv firstLevelB1 r / firstLevelB1 r := (div_pos hB1p hB1_pos).le
      gcongr
    · rw [abs_mul, abs_of_pos (div_pos hB1pp hB1_pos)]
      exact mul_le_mul heta0 hq2.le (div_pos hB1pp hB1_pos).le (by positivity)
  have hlam1_eq : deriv pertLambda =ᶠ[𝓝 r] fun x ↦ deriv pertEta x / (1 + pertEta x) := by
    filter_upwards [hcd_eta.eventually (by simp),
      hcd_eta.continuousAt.eventually (isOpen_Ioi.mem_nhds (by linarith : (-1 : ℝ) < pertEta r))]
      with x hxe h1e
    have h1e' : 1 + pertEta x ≠ 0 := by change -1 < pertEta x at h1e; linarith
    have h := ((hasDerivAt_const x (1 : ℝ)).fun_add (hxe.differentiableAt (by simp)).hasDerivAt).log
      h1e'
    rw [show pertLambda = fun z ↦ Real.log (1 + pertEta z) from funext pertLambda_def]
    simpa using h.deriv
  have hlam2_eq : deriv (deriv pertLambda) r =
      deriv (deriv pertEta) r / (1 + pertEta r) - (deriv pertEta r / (1 + pertEta r)) ^ 2 := by
    rw [hlam1_eq.deriv_eq]
    have hden := (hasDerivAt_const r (1 : ℝ)).fun_add
      (hcd_eta.differentiableAt (by simp)).hasDerivAt
    rw [((differentiableAt_deriv_of_contDiffAt hcd_eta).hasDerivAt.fun_div hden
      h1eta_pos.ne').deriv]
    field_simp [h1eta_pos.ne']; ring
  set lam1 := e1 / (1 - e0)
  have hlam1 : |deriv pertLambda r| ≤ lam1 := by
    rw [hlam1_eq.eq_of_nhds, abs_div, abs_of_pos h1eta_pos]
    exact le_trans (div_le_div_of_nonneg_right heta1 h1eta_pos.le)
      (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) heta1) (by linarith) h1eta_lo)
  set lam2 := e2 / (1 - e0) + lam1 ^ 2
  have hlam2 : |deriv (deriv pertLambda) r| ≤ lam2 := by
    rw [hlam2_eq]
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_div, abs_of_pos h1eta_pos]
      exact le_trans (div_le_div_of_nonneg_right heta2 h1eta_pos.le)
        (div_le_div_of_nonneg_left (le_trans (abs_nonneg _) heta2) (by linarith) h1eta_lo)
    · rw [abs_pow, ← hlam1_eq.eq_of_nhds]
      exact pow_le_pow_left₀ (abs_nonneg _) hlam1 2
  refine ⟨hB0_pos, ?_⟩
  rw [proofIG_sub_proofIG1_eq hr hB1_pos hB0_pos]
  have htri : ∀ a b c : ℝ, |a - b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_add_le (a - b) c, abs_sub a b]
  refine (htri _ _ _).trans ?_
  simp only [abs_mul, abs_pow, abs_of_pos hr, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  gcongr

/-- Perturbation bound on $0.5932 \le 4r \le 1$: $|\mathcal{G} - \mathcal{G}_1| < 0.22$,
$B_0(r) > 0$, and $\mathcal{G}(r) > 0.26$. -/
theorem proofIG_diff_low {r : ℝ} (hlo : 5932 / 10000 ≤ 4 * r) (hhi : 4 * r ≤ 1) :
    |proofIG r - proofIG1 r| < 22 / 100 ∧ 0 < firstLevelB0 r ∧ 26 / 100 < proofIG r := by
  have hy : 568 / 100 ≤ Real.pi * Real.exp (4 * r) :=
    le_trans pi_mul_exp_handoff_ge
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlo) Real.pi_pos.le)
  obtain ⟨hG1, hB1, hB1p, hq1, hB1pp, hq2⟩ := first_term_bounds_low hlo hhi
  obtain ⟨hl1, hl2, hl3, hl4, _⟩ := tailLogL_deriv_bounds_568 hy
  have hprop := proofIG_diff_bound (by linarith) (by norm_num) hB1 hB1p hq1 hB1pp hq2
    hl1.le hl2.le hl3.le hl4.le (by nlinarith)
  have hdiff : |proofIG r - proofIG1 r| < 22 / 100 := by
    have hr0 : 0 ≤ r := by linarith only [hlo]
    have hr_le : r ≤ 1 / 4 := by linarith only [hhi]
    set z0 : ℝ := 4 * (151 / 10 ^ 7) + r * (16 * (251 / 10 ^ 6))
    set e0 : ℝ := z0 / (23 / 10)
    set e1 : ℝ := r * (64 * (4001 / 10 ^ 6)) / (23 / 10) + e0 * 20
    set e2 : ℝ :=
      (64 * (4001 / 10 ^ 6) + r * (256 * (5501 / 10 ^ 5))) / (23 / 10) + 2 * e1 * 20 + e0 * 260
    set L1 : ℝ := e1 / (1 - e0)
    set L2 : ℝ := e2 / (1 - e0)
    have hz0_le : z0 ≤ 11 / 10000 := by dsimp [z0]; linarith only [hr_le]
    have hden_ge : (999 / 1000 : ℝ) ≤ 1 - e0 := by dsimp [e0]; linarith only [hz0_le]
    have hden_pos : 0 < 1 - e0 := by linarith only [hden_ge]
    have he0_le : e0 ≤ 5 / 10000 := by dsimp [e0]; linarith only [hz0_le]
    have he1_le : e1 ≤ 38 / 1000 := by dsimp [e1]; linarith only [hr_le, he0_le]
    have he2_le : e2 ≤ 33 / 10 := by dsimp [e2]; linarith only [hr_le, he0_le, he1_le]
    have he1_nn : 0 ≤ e1 := by dsimp [e1, e0, z0]; positivity
    have he2_nn : 0 ≤ e2 := by dsimp [e2, e1, e0, z0]; positivity
    have hL1_le : L1 ≤ (38 / 1000 : ℝ) / (999 / 1000) :=
      le_trans (div_le_div_of_nonneg_right he1_le hden_pos.le)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge)
    have hL2_le : L2 ≤ (33 / 10 : ℝ) / (999 / 1000) :=
      le_trans (div_le_div_of_nonneg_right he2_le hden_pos.le)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge)
    have hL1_nn : 0 ≤ L1 := div_nonneg he1_nn hden_pos.le
    have hL2_nn : 0 ≤ L2 := div_nonneg he2_nn hden_pos.le
    have hL1_sq : L1 ^ 2 ≤ ((38 / 1000 : ℝ) / (999 / 1000)) ^ 2 := by
      nlinarith only [hL1_le, hL1_nn]
    have hr2_le : r ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by nlinarith only [hr0, hr_le]
    have hterm1 : 2 * r * z0 ≤ 2 * (1 / 4) * (11 / 10000) := by
      nlinarith only [hr0, hr_le, hz0_le]
    have hterm2 : r ^ 2 * (L2 + L1 ^ 2) ≤
        (1 / 4 : ℝ) ^ 2 * ((33 / 10 : ℝ) / (999 / 1000) + ((38 / 1000 : ℝ) / (999 / 1000)) ^ 2) :=
      mul_le_mul hr2_le (by linarith only [hL2_le, hL1_sq]) (by positivity) (by norm_num)
    have hterm3 : r * L1 ≤ (1 / 4) * ((38 / 1000 : ℝ) / (999 / 1000)) :=
      mul_le_mul hr_le hL1_le hL1_nn (by norm_num)
    have h1 : |proofIG r - proofIG1 r| ≤ 2 * r * z0 + r ^ 2 * (L2 + L1 ^ 2) + r * L1 := hprop.2
    linarith only [h1, hterm1, hterm2, hterm3]
  exact ⟨hdiff, hprop.1, by linarith only [hG1, (abs_lt.mp hdiff).1]⟩

/-- Perturbation bound on $1 \le 4r \le 4$: $|\mathcal{G} - \mathcal{G}_1| < 0.02$,
$B_0(r) > 0$, and $\mathcal{G}(r) > 0.98$. -/
theorem proofIG_diff_mid {r : ℝ} (hlo : 1 ≤ 4 * r) (hhi : 4 * r ≤ 4) :
    |proofIG r - proofIG1 r| < 2 / 100 ∧ 0 < firstLevelB0 r ∧ 98 / 100 < proofIG r := by
  have hy : 8 ≤ Real.pi * Real.exp (4 * r) :=
    le_trans pi_mul_exp_one_ge
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hlo) Real.pi_pos.le)
  obtain ⟨hG1, hB1, hB1p, hq1, hB1pp, hq2⟩ := first_term_bounds_mid hlo hhi
  obtain ⟨_, _, he1, he2, he3, he4⟩ := tailEpsL_deriv_bounds_8 hy
  have hlb := tailLogL_abs_bounds_of_eps (by linarith only [hy])
    he1.le he2.le he3.le he4.le (le_rfl : |iteratedDeriv 5 tailEpsL (4 * r)| ≤ _)
  have hl1 : |iteratedDeriv 1 tailLogL (4 * r)| ≤ 11 / 10 ^ 8 := le_trans hlb.1 (by norm_num)
  have hl2 : |iteratedDeriv 2 tailLogL (4 * r)| ≤ 11 / 10 ^ 7 := le_trans hlb.2.1 (by norm_num)
  have hl3 : |iteratedDeriv 3 tailLogL (4 * r)| ≤ 11 / 10 ^ 6 := le_trans hlb.2.2.1 (by norm_num)
  have hl4 : |iteratedDeriv 4 tailLogL (4 * r)| ≤ 31 / 10 ^ 5 := le_trans hlb.2.2.2.1 (by norm_num)
  have hprop := proofIG_diff_bound (by linarith only [hlo]) (by norm_num) hB1 hB1p hq1 hB1pp hq2
    hl1 hl2 hl3 hl4 (by linarith only [hhi])
  have hdiff : |proofIG r - proofIG1 r| < 2 / 100 := by
    have hr0 : 0 ≤ r := by linarith only [hlo]
    have hr_le : r ≤ 1 := by linarith only [hhi]
    set z0 : ℝ := 4 * (11 / 10 ^ 8) + r * (16 * (11 / 10 ^ 7))
    set e0 : ℝ := z0 / 9
    set e1 : ℝ := r * (64 * (11 / 10 ^ 6)) / 9 + e0 * 13
    set e2 : ℝ :=
      (64 * (11 / 10 ^ 6) + r * (256 * (31 / 10 ^ 5))) / 9 + 2 * e1 * 13 + e0 * 110
    set L1 : ℝ := e1 / (1 - e0)
    set L2 : ℝ := e2 / (1 - e0)
    have hz0_le : z0 ≤ 2 / 10 ^ 5 := by dsimp [z0]; linarith only [hr_le]
    have he0_le : e0 ≤ 3 / 10 ^ 6 := by dsimp [e0]; linarith only [hz0_le]
    have hden_ge : (999 / 1000 : ℝ) ≤ 1 - e0 := by linarith only [he0_le]
    have hden_pos : 0 < 1 - e0 := by linarith only [hden_ge]
    have he1_le : e1 ≤ 2 / 10 ^ 4 := by dsimp [e1]; linarith only [hr_le, he0_le]
    have he2_le : e2 ≤ 15 / 10 ^ 3 := by dsimp [e2]; linarith only [hr_le, he0_le, he1_le]
    have he1_nn : 0 ≤ e1 := by dsimp [e1, e0, z0]; positivity
    have he2_nn : 0 ≤ e2 := by dsimp [e2, e1, e0, z0]; positivity
    have hL1_le : L1 ≤ (2 / 10 ^ 4 : ℝ) / (999 / 1000) :=
      le_trans (div_le_div_of_nonneg_right he1_le hden_pos.le)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge)
    have hL2_le : L2 ≤ (15 / 10 ^ 3 : ℝ) / (999 / 1000) :=
      le_trans (div_le_div_of_nonneg_right he2_le hden_pos.le)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge)
    have hL1_nn : 0 ≤ L1 := div_nonneg he1_nn hden_pos.le
    have hL2_nn : 0 ≤ L2 := div_nonneg he2_nn hden_pos.le
    have hL1_sq : L1 ^ 2 ≤ ((2 / 10 ^ 4 : ℝ) / (999 / 1000)) ^ 2 := by
      nlinarith only [hL1_le, hL1_nn]
    have hr2_le : r ^ 2 ≤ 1 := by nlinarith only [hr0, hr_le]
    have hterm1 : 2 * r * z0 ≤ 2 * 1 * (2 / 10 ^ 5) := by nlinarith only [hr0, hr_le, hz0_le]
    have hterm2 : r ^ 2 * (L2 + L1 ^ 2) ≤
        1 * ((15 / 10 ^ 3 : ℝ) / (999 / 1000) + ((2 / 10 ^ 4 : ℝ) / (999 / 1000)) ^ 2) :=
      mul_le_mul hr2_le (by linarith only [hL2_le, hL1_sq]) (by positivity) (by norm_num)
    have hterm3 : r * L1 ≤ 1 * ((2 / 10 ^ 4 : ℝ) / (999 / 1000)) :=
      mul_le_mul hr_le hL1_le hL1_nn (by norm_num)
    have h1 : |proofIG r - proofIG1 r| ≤ 2 * r * z0 + r ^ 2 * (L2 + L1 ^ 2) + r * L1 := hprop.2
    linarith only [h1, hterm1, hterm2, hterm3]
  exact ⟨hdiff, hprop.1, by linarith only [hG1, (abs_lt.mp hdiff).1]⟩

private lemma exp_neg_510_le : Real.exp (-3 * (170 : ℝ)) ≤ ((10 : ℝ) ^ 153)⁻¹ := by
  have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h10 : (10 : ℝ) ^ 3 ≤ (2 : ℝ) ^ 10 := by norm_num
  have h153 : (10 : ℝ) ^ 153 ≤ Real.exp 510 := by
    calc (10 : ℝ) ^ 153 = ((10 : ℝ) ^ 3) ^ 51 := by rw [← pow_mul]
      _ ≤ ((2 : ℝ) ^ 10) ^ 51 := pow_le_pow_left₀ (by positivity) h10 51
      _ = (2 : ℝ) ^ 510 := by rw [← pow_mul]
      _ ≤ (Real.exp 1) ^ 510 := pow_le_pow_left₀ (by norm_num) he2 510
      _ = Real.exp 510 := by rw [← Real.exp_nat_mul]; norm_num
  rw [show (-3 : ℝ) * 170 = -(510 : ℝ) by ring, Real.exp_neg]
  exact (inv_le_inv₀ (Real.exp_pos _) (by positivity)).mpr h153

/-- Perturbation bound for $4r \ge 4$: $|\mathcal{G} - \mathcal{G}_1| < 10^{-80}$,
$B_0(r) > 0$, and $\mathcal{G}(r) > 1 - 10^{-80}$. -/
theorem proofIG_diff_large {r : ℝ} (hL : 4 ≤ 4 * r) :
    |proofIG r - proofIG1 r| < (10 : ℝ) ^ (-(80 : ℤ)) ∧
      0 < firstLevelB0 r ∧ 1 - (10 : ℝ) ^ (-(80 : ℤ)) < proofIG r := by
  have hy : 170 ≤ Real.pi * Real.exp (4 * r) :=
    le_trans pi_mul_exp_four_ge
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hL) Real.pi_pos.le)
  set y : ℝ := Real.pi * Real.exp (4 * r)
  have hr_lt_y : r ≤ y := by
    have h1 := Real.add_one_le_exp (4 * r)
    nlinarith [Real.pi_gt_three]
  obtain ⟨hG1, hB1, hB1p, hq1, hB1pp, hq2⟩ := first_term_bounds_large hL
  set H : ℝ := 31 * (3 * y) ^ 4 * Real.exp (-3 * y)
  have hH_pos : 0 < H := by positivity
  have hH_le : ∀ k ≤ 4, |iteratedDeriv k tailEpsL (4 * r)| ≤ H := fun k hk ↦ by
    refine le_trans (tailEpsL_deriv_bounds_large hL (by omega)) ?_
    have hpow : (3 * y) ^ k ≤ (3 * y) ^ 4 := pow_le_pow_right₀ (by linarith) hk
    dsimp [H]; gcongr
  have hH_small : H ≤ 1 / 100 := by
    have h4 := antitoneOn_pow_mul_exp_neg_three 4 (by norm_num) (by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    have hc13 : (31 : ℝ) * 81 * 170 ^ 4 ≤ 10 ^ 13 := by norm_num
    have h15 : (10 : ℝ) ^ 13 * 100 ≤ (10 : ℝ) ^ 153 := by
      rw [show (100 : ℝ) = 10 ^ 2 by norm_num, ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) (by omega)
    calc H = 31 * 81 * (y ^ 4 * Real.exp (-3 * y)) := by dsimp [H]; ring
      _ ≤ 31 * 81 * (170 ^ 4 * Real.exp (-3 * 170)) :=
          mul_le_mul_of_nonneg_left h4 (by norm_num)
      _ ≤ 31 * 81 * (170 ^ 4 * ((10 : ℝ) ^ 153)⁻¹) := by gcongr; exact exp_neg_510_le
      _ = (31 * 81 * 170 ^ 4) * ((10 : ℝ) ^ 153)⁻¹ := by ring
      _ ≤ (10 : ℝ) ^ 13 * ((10 : ℝ) ^ 153)⁻¹ := by gcongr
      _ ≤ 1 / 100 := by
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hlb := tailLogL_abs_bounds_of_eps (by linarith)
    (hH_le 1 (by omega)) (hH_le 2 (by omega)) (hH_le 3 (by omega)) (hH_le 4 (by omega))
    (le_rfl : |iteratedDeriv 5 tailEpsL (4 * r)| ≤ _)
  have hl_le : ∀ k ∈ ({1, 2, 3, 4} : Set ℕ), |iteratedDeriv k tailLogL (4 * r)| ≤ 2 * H := by
    intro k hk; rcases hk with rfl | rfl | rfl | rfl
    · linarith [hlb.1]
    · nlinarith [hlb.2.1]
    · nlinarith [hlb.2.2.1, sq_nonneg H]
    · nlinarith [hlb.2.2.2.1, sq_nonneg H, pow_nonneg hH_pos.le 3]
  have hy7_small : 10 ^ 9 * y ^ 7 * Real.exp (-3 * y) < (10 : ℝ) ^ (-(80 : ℤ)) := by
    have h7 := antitoneOn_pow_mul_exp_neg_three 7 (by norm_num) (by norm_num)
      (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hy) hy
    have hc25 : (10 : ℝ) ^ 9 * 170 ^ 7 < (10 : ℝ) ^ 25 := by norm_num
    have h105 : (10 : ℝ) ^ 25 * (10 : ℝ) ^ 80 < (10 : ℝ) ^ 153 := by
      rw [← pow_add]; exact pow_lt_pow_right₀ (by norm_num) (by omega)
    calc 10 ^ 9 * y ^ 7 * Real.exp (-3 * y)
        = 10 ^ 9 * (y ^ 7 * Real.exp (-3 * y)) := by ring
      _ ≤ 10 ^ 9 * (170 ^ 7 * Real.exp (-3 * 170)) :=
          mul_le_mul_of_nonneg_left h7 (by positivity)
      _ ≤ 10 ^ 9 * (170 ^ 7 * ((10 : ℝ) ^ 153)⁻¹) := by gcongr; exact exp_neg_510_le
      _ = (10 ^ 9 * 170 ^ 7) * ((10 : ℝ) ^ 153)⁻¹ := by ring
      _ < (10 : ℝ) ^ 25 * ((10 : ℝ) ^ 153)⁻¹ :=
          mul_lt_mul_of_pos_right hc25 (by positivity)
      _ < (10 : ℝ) ^ (-(80 : ℤ)) := by
          rw [zpow_neg, ← div_eq_mul_inv, ← one_div,
            div_lt_div_iff₀ (by positivity) (by positivity)]
          linarith
  have hy3H : 10 ^ 5 * y ^ 3 * H < (10 : ℝ) ^ (-(80 : ℤ)) := by
    have h1 : 10 ^ 5 * y ^ 3 * H ≤ 10 ^ 9 * y ^ 7 * Real.exp (-3 * y) := by
      dsimp [H]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ y) 7, Real.exp_pos (-3 * y)]
    exact lt_of_le_of_lt h1 hy7_small
  have h80_lt : (10 : ℝ) ^ (-(80 : ℤ)) < 1 := by
    rw [zpow_neg]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by norm_num))
  have hyH_le : y * H ≤ 1 / 10 ^ 5 := by
    have hy2_ge : (1 : ℝ) ≤ y ^ 2 := by nlinarith
    have hyH_nn : 0 ≤ y * H := mul_nonneg (by linarith) hH_pos.le
    have hstep : 10 ^ 5 * y * H ≤ 10 ^ 5 * y ^ 3 * H := by nlinarith
    have hlt : 10 ^ 5 * y ^ 3 * H < 1 := lt_trans hy3H h80_lt
    linarith
  have hprop := proofIG_diff_bound (by linarith) (by norm_num)
    (by linarith : (1 : ℝ) < firstLevelB1 r) hB1p hq1 hB1pp hq2
    (hl_le 1 (by simp)) (hl_le 2 (by simp)) (hl_le 3 (by simp)) (hl_le 4 (by simp))
    (by
      have : 4 * (2 * H) + r * (16 * (2 * H)) ≤ 40 * (y * H) := by nlinarith
      linarith)
  have hdiff : |proofIG r - proofIG1 r| < (10 : ℝ) ^ (-(80 : ℤ)) := by
    have hr0 : 0 ≤ r := by linarith only [hL]
    have hy0 : 0 ≤ y := by linarith only [hy]
    set z0 : ℝ := 4 * (2 * H) + r * (16 * (2 * H))
    set e0 : ℝ := z0 / 1
    set e1 : ℝ := r * (64 * (2 * H)) / 1 + e0 * 10
    set e2 : ℝ := (64 * (2 * H) + r * (256 * (2 * H))) / 1 + 2 * e1 * 10 + e0 * 40
    have hz0_le : z0 ≤ 40 * y * H := by dsimp [z0]; nlinarith only [hr_lt_y, hH_pos, hy]
    have he0_le : e0 ≤ 40 * y * H := by dsimp [e0]; linarith only [hz0_le]
    have he0_half : e0 ≤ 1 / 2 := by linarith only [he0_le, hyH_le]
    have hden_ge : (1 / 2 : ℝ) ≤ 1 - e0 := by linarith only [he0_half]
    have hden_pos : 0 < 1 - e0 := by linarith only [hden_ge]
    have he1_le : e1 ≤ 528 * y * H := by dsimp [e1]; nlinarith only [hr_lt_y, he0_le, hH_pos]
    have he2_le : e2 ≤ 12800 * y * H := by
      dsimp [e2]; nlinarith only [hr_lt_y, he0_le, he1_le, hH_pos, hy]
    have he1_nn : 0 ≤ e1 := by dsimp [e1, e0, z0]; positivity
    have he2_nn : 0 ≤ e2 := by dsimp [e2, e1, e0, z0]; positivity
    have hlam1_le : e1 / (1 - e0) ≤ 1056 * y * H := by
      have hdiv : e1 / (1 - e0) ≤ e1 / (1 / 2) :=
        div_le_div_of_nonneg_left he1_nn (by norm_num) hden_ge
      linarith only [hdiv, he1_le]
    have hlam2_le : e2 / (1 - e0) ≤ 25600 * y * H := by
      have hdiv : e2 / (1 - e0) ≤ e2 / (1 / 2) :=
        div_le_div_of_nonneg_left he2_nn (by norm_num) hden_ge
      linarith only [hdiv, he2_le]
    have hlam1_nn : 0 ≤ e1 / (1 - e0) := div_nonneg he1_nn hden_pos.le
    have hlam1_sq : (e1 / (1 - e0)) ^ 2 ≤ 12000 * y * H := by
      have hsmall : 1056 * y * H ≤ 11 := by linarith only [hyH_le]
      nlinarith only [hlam1_le, hlam1_nn, hsmall]
    have htot : 2 * r * z0 + r ^ 2 * (e2 / (1 - e0) + (e1 / (1 - e0)) ^ 2) + r * (e1 / (1 - e0)) ≤
        10 ^ 5 * y ^ 3 * H := by
      have hr2_le : r ^ 2 ≤ y ^ 2 := by nlinarith only [hr0, hr_lt_y]
      have h2rz : 2 * r * z0 ≤ 80 * y ^ 2 * H := by
        calc 2 * r * z0 ≤ 2 * y * (40 * y * H) :=
              mul_le_mul (by linarith only [hr_lt_y]) hz0_le (by dsimp [z0]; positivity)
                (by linarith only [hy0])
          _ = 80 * y ^ 2 * H := by ring
      have hrl1 : r * (e1 / (1 - e0)) ≤ 1056 * y ^ 2 * H := by
        calc r * (e1 / (1 - e0)) ≤ y * (1056 * y * H) :=
              mul_le_mul hr_lt_y hlam1_le hlam1_nn hy0
          _ = 1056 * y ^ 2 * H := by ring
      have hr2l2 : r ^ 2 * (e2 / (1 - e0) + (e1 / (1 - e0)) ^ 2) ≤ 37600 * y ^ 3 * H := by
        calc r ^ 2 * (e2 / (1 - e0) + (e1 / (1 - e0)) ^ 2)
            ≤ y ^ 2 * (37600 * y * H) :=
              mul_le_mul hr2_le (by linarith only [hlam2_le, hlam1_sq])
                (by positivity) (by positivity)
          _ = 37600 * y ^ 3 * H := by ring
      have hy2_le_y3 : y ^ 2 * H ≤ y ^ 3 * H := by
        have hpow : y ^ 2 ≤ y ^ 3 := by nlinarith only [hy]
        exact mul_le_mul_of_nonneg_right hpow hH_pos.le
      have hy3_nn : 0 ≤ y ^ 3 * H := by positivity
      linarith only [h2rz, hrl1, hr2l2, hy2_le_y3, hy3_nn]
    have h1 := hprop.2
    exact lt_of_le_of_lt (le_trans h1 htot) hy3H
  exact ⟨hdiff, hprop.1, by linarith only [hG1, (abs_lt.mp hdiff).1]⟩

/-! ### 3. Headline Proof I Continuation Theorems -/

/-- Proof I continuation: $B_0(r) > 0$ for all $r \ge 0.5932 / 4$. -/
theorem firstLevelB0_pos_of_ge_handoff {r : ℝ} (hr : 5932 / 40000 ≤ r) : 0 < firstLevelB0 r := by
  rcases le_total (4 * r) 1 with h1 | h1
  · exact (proofIG_diff_low (by linarith) h1).2.1
  · rcases le_total (4 * r) 4 with h4 | h4
    · exact (proofIG_diff_mid h1 h4).2.1
    · exact (proofIG_diff_large h4).2.1

/-- Proof I continuation: $\mathcal{G}(r) > 0$ for all $r \ge 0.5932 / 4$. -/
theorem proofIG_pos_of_ge_handoff {r : ℝ} (hr : 5932 / 40000 ≤ r) : 0 < proofIG r := by
  rcases le_total (4 * r) 1 with h1 | h1
  · linarith [(proofIG_diff_low (by linarith) h1).2.2]
  · rcases le_total (4 * r) 4 with h4 | h4
    · linarith [(proofIG_diff_mid h1 h4).2.2]
    · have h := (proofIG_diff_large h4).2.2
      have h80 : (10 : ℝ) ^ (-(80 : ℤ)) < 1 := by
        rw [zpow_neg]
        exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ (by norm_num) (by norm_num))
      linarith

/-- Proof I continuation: the first Laguerre expression satisfies $f(t) > 0$ for all
$t \ge (0.5932 / 4)^2$. -/
theorem laguerreF_pos_of_ge_handoff {t : ℝ} (ht : (5932 / 40000 : ℝ) ^ 2 ≤ t) :
    0 < laguerreF t := by
  have ht0 : 0 ≤ t := le_trans (sq_nonneg _) ht
  have hr : 5932 / 40000 ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5932 / 40000)]
    exact Real.sqrt_le_sqrt ht
  rw [← Real.sq_sqrt ht0]
  exact (laguerreF_pos_iff_firstLevelB0_pos (by linarith)).mpr (firstLevelB0_pos_of_ge_handoff hr)

/-- Proof I continuation: $(\log f)''(t) < 0$ for all $t \ge (0.5932 / 4)^2$. -/
theorem deriv_deriv_log_laguerreF_neg_of_ge_handoff {t : ℝ} (ht : (5932 / 40000 : ℝ) ^ 2 ≤ t) :
    deriv (deriv (fun x ↦ Real.log (laguerreF x))) t < 0 := by
  have ht0 : 0 ≤ t := le_trans (sq_nonneg _) ht
  have hr : 5932 / 40000 ≤ Real.sqrt t := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5932 / 40000)]
    exact Real.sqrt_le_sqrt ht
  have hr_pos : 0 < Real.sqrt t := by linarith
  rw [← Real.sq_sqrt ht0,
    deriv_deriv_log_laguerreF_eq_proofIG hr_pos (firstLevelB0_pos_of_ge_handoff hr)]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (proofIG_pos_of_ge_handoff hr)) (by positivity)

end Papers.arxiv_2608_19160
