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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Papers.arxiv_2608_19160.Defs
public import Papers.arxiv_2608_19160.DirectFirstTerm

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Section 4.2 (Part 1): Relative Tail Series and Shifted Derivative Polynomials

This module defines the relative theta tail summands $\rho_{m+2}(L)$, total relative tail
$\varepsilon(L/4) = \sum_{m \ge 0} \rho_{m+2}(L)$, and logarithmic tail
$\ell(L/4) = \log(1 + \varepsilon(L/4))$ as functions of $L = 4r$, proves their smoothness and
splitting identity $\Phi(L/4) = \phi_1(L/4)(1 + \varepsilon(L/4))$, constructs the exact
alternating-sign bivariate derivative polynomials $N_k(M, y)$ ($0 \le k \le 6$), and establishes
termwise differentiation, sign alternation, and strict antitonicity of $|\varepsilon_L^{(k)}|$
for $0 \le k \le 5$ on $\{L \mid \pi e^L > 11/2\}$.

All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2608_19160

open Filter Set Topology

/-! ### 1. Relative Tail Definitions and Smoothness -/

/-- The $(m + 2)$-th relative theta tail summand $\rho_{m+2}(L)$ as a function of $L = 4r$, with
$y = \pi e^L$ and $M = (m + 2)^2$:
$$\rho_{m+2}(L) = M \frac{2 M y - 3}{2 y - 3} e^{-(M - 1) y}.$$ -/
noncomputable def tailRatioL (m : ℕ) (L : ℝ) : ℝ :=
  let y := Real.pi * Real.exp L
  let M : ℝ := ((m + 2 : ℕ) : ℝ) ^ 2
  M * ((2 * M * y - 3) / (2 * y - 3)) * Real.exp (-(M - 1) * y)

/-- Definitional expansion of `tailRatioL`. -/
theorem tailRatioL_def (m : ℕ) (L : ℝ) :
    tailRatioL m L =
      ((m + 2 : ℕ) : ℝ) ^ 2 *
        ((2 * ((m + 2 : ℕ) : ℝ) ^ 2 * (Real.pi * Real.exp L) - 3) /
          (2 * (Real.pi * Real.exp L) - 3)) *
        Real.exp (-(((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (Real.pi * Real.exp L)) := by rfl

/-- Total relative tail $\varepsilon(L/4) = \sum_{m \ge 0} \rho_{m+2}(L)$. -/
noncomputable def tailEpsL (L : ℝ) : ℝ := ∑' m : ℕ, tailRatioL m L

/-- Definitional series expansion of `tailEpsL`. -/
theorem tailEpsL_def (L : ℝ) : tailEpsL L = ∑' m : ℕ, tailRatioL m L := by rfl

/-- Logarithmic relative tail $\ell(L/4) = \log(1 + \varepsilon(L/4))$. -/
noncomputable def tailLogL (L : ℝ) : ℝ := Real.log (1 + tailEpsL L)

/-- Definitional expansion of `tailLogL`. -/
theorem tailLogL_def (L : ℝ) : tailLogL L = Real.log (1 + tailEpsL L) := by rfl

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

private def epsDomain : Set ℝ := {L : ℝ | 3 / 2 < Real.pi * Real.exp L}
private def tailRay : Set ℝ := {L : ℝ | 11 / 2 < Real.pi * Real.exp L}

private lemma isOpen_epsDomain : IsOpen epsDomain :=
  isOpen_lt continuous_const (continuous_const.mul Real.continuous_exp)

private lemma isOpen_tailRay : IsOpen tailRay :=
  isOpen_lt continuous_const (continuous_const.mul Real.continuous_exp)

private lemma tailRay_eq_Ioi : tailRay = Set.Ioi (Real.log (11 / (2 * Real.pi))) := by
  ext L
  change 11 / 2 < Real.pi * Real.exp L ↔ Real.log (11 / (2 * Real.pi)) < L
  rw [Real.log_lt_iff_lt_exp (by positivity), div_lt_iff₀ (by positivity),
    div_lt_iff₀ (by positivity),
    show Real.exp L * (2 * Real.pi) = Real.pi * Real.exp L * 2 by ring]

private lemma isPreconnected_tailRay : IsPreconnected tailRay := by
  rw [tailRay_eq_Ioi]; exact isPreconnected_Ioi

private lemma mem_epsDomain_of_nonneg {L : ℝ} (hL : 0 ≤ L) : L ∈ epsDomain := by
  change 3 / 2 < Real.pi * Real.exp L
  have h1 : (1 : ℝ) ≤ Real.exp L := Real.one_le_exp hL
  nlinarith [Real.pi_gt_three]

private lemma phi1_pos_of_mem_epsDomain {L : ℝ} (hL : L ∈ epsDomain) : 0 < phi1 (L / 4) := by
  have h4 : Real.pi * Real.exp (4 * (L / 4)) = Real.pi * Real.exp L := by congr 2; ring
  exact phi1_pos_of_gt (by rw [h4]; exact hL)

private lemma riemannThetaKernelTerm_succ_eq_phi1_mul_tailRatioL (m : ℕ) {L : ℝ}
    (hL : L ∈ epsDomain) :
    riemannThetaKernelTerm (m + 1) (L / 4) = phi1 (L / 4) * tailRatioL m L := by
  have h4 : 4 * (L / 4) = L := by ring
  set y : ℝ := Real.pi * Real.exp L
  have hd : 2 * y - 3 ≠ 0 := by change 3 / 2 < y at hL; linarith
  set M : ℝ := ((m + 2 : ℕ) : ℝ) ^ 2
  rw [riemannThetaKernelTerm_def, phi1_eq, tailRatioL_def, h4]
  have h1 : 2 * Real.pi * M * Real.exp L - 3 = 2 * M * y - 3 := by dsimp [y]; ring
  have h2 : 2 * Real.pi * Real.exp L - 3 = 2 * y - 3 := by dsimp [y]; ring
  have hexp : Real.exp (5 * (L / 4) - Real.pi * M * Real.exp L) =
      Real.exp (5 * (L / 4) - y) * Real.exp (-(M - 1) * y) := by
    rw [← Real.exp_add]; congr 1; dsimp [y]; ring
  change Real.pi * M * (2 * Real.pi * M * Real.exp L - 3) *
      Real.exp (5 * (L / 4) - Real.pi * M * Real.exp L) =
    Real.pi * (2 * Real.pi * Real.exp L - 3) * Real.exp (5 * (L / 4) - y) *
      (M * ((2 * M * y - 3) / (2 * y - 3)) * Real.exp (-(M - 1) * y))
  rw [h1, h2, hexp]
  have hc : (2 * y - 3) * ((2 * M * y - 3) / (2 * y - 3)) = 2 * M * y - 3 :=
    mul_div_cancel₀ _ hd
  calc Real.pi * M * (2 * M * y - 3) * (Real.exp (5 * (L / 4) - y) * Real.exp (-(M - 1) * y))
      = Real.pi * M * ((2 * y - 3) * ((2 * M * y - 3) / (2 * y - 3))) *
          (Real.exp (5 * (L / 4) - y) * Real.exp (-(M - 1) * y)) := by rw [hc]
    _ = _ := by ring

private lemma summable_tailRatioL_of_mem {L : ℝ} (hL : L ∈ epsDomain) :
    Summable fun m : ℕ ↦ tailRatioL m L := by
  have hphi : phi1 (L / 4) ≠ 0 := (phi1_pos_of_mem_epsDomain hL).ne'
  have hs := ((summable_riemannThetaKernelTerm (L / 4)).comp_injective Nat.succ_injective).mul_left
    (phi1 (L / 4))⁻¹
  refine hs.congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  rw [riemannThetaKernelTerm_succ_eq_phi1_mul_tailRatioL m hL, inv_mul_cancel_left₀ hphi]

/-- Splitting identity $\Phi(L / 4) = \phi_1(L / 4) (1 + \varepsilon(L / 4))$ whenever
$\pi e^L > 3 / 2$. -/
theorem riemannThetaKernel_eq_of_gt {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    riemannThetaKernel (L / 4) = phi1 (L / 4) * (1 + tailEpsL L) := by
  rw [riemannThetaKernel_def, (summable_riemannThetaKernelTerm (L / 4)).tsum_eq_zero_add,
    ← phi1_def, tailEpsL_def]
  have htsum : ∑' m : ℕ, riemannThetaKernelTerm (m + 1) (L / 4) =
      phi1 (L / 4) * ∑' m : ℕ, tailRatioL m L := by
    rw [← tsum_mul_left]
    exact tsum_congr fun m ↦ riemannThetaKernelTerm_succ_eq_phi1_mul_tailRatioL m hy
  rw [htsum]; ring

/-- Splitting identity $\Phi(L / 4) = \phi_1(L / 4) (1 + \varepsilon(L / 4))$ for $L \ge 0$. -/
theorem riemannThetaKernel_eq_phi1_mul_one_add_tailEpsL {L : ℝ} (hL : 0 ≤ L) :
    riemannThetaKernel (L / 4) = phi1 (L / 4) * (1 + tailEpsL L) :=
  riemannThetaKernel_eq_of_gt (mem_epsDomain_of_nonneg hL)

private lemma tailRatioL_pos_of_mem (m : ℕ) {L : ℝ} (hL : L ∈ epsDomain) :
    0 < tailRatioL m L := by
  rw [tailRatioL_def]
  have hy : 3 / 2 < Real.pi * Real.exp L := hL
  have hM : (4 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
    have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
    nlinarith
  have hnum : 0 < 2 * ((m + 2 : ℕ) : ℝ) ^ 2 * (Real.pi * Real.exp L) - 3 := by nlinarith
  have hden : 0 < 2 * (Real.pi * Real.exp L) - 3 := by linarith
  positivity

/-- Strict positivity $\varepsilon(L / 4) > 0$ whenever $\pi e^L > 3 / 2$. -/
theorem tailEpsL_pos_of_gt {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) : 0 < tailEpsL L := by
  rw [tailEpsL_def, (summable_tailRatioL_of_mem hy).tsum_eq_zero_add]
  have h0 : 0 < tailRatioL 0 L := tailRatioL_pos_of_mem 0 hy
  have hrest : 0 ≤ ∑' m : ℕ, tailRatioL (m + 1) L :=
    tsum_nonneg fun m ↦ (tailRatioL_pos_of_mem (m + 1) hy).le
  linarith

/-- Strict positivity $\varepsilon(L / 4) > 0$ for every $L \ge 0$. -/
theorem tailEpsL_pos {L : ℝ} (hL : 0 ≤ L) : 0 < tailEpsL L :=
  tailEpsL_pos_of_gt (mem_epsDomain_of_nonneg hL)

/-- `tailEpsL` is smooth on $\{L \mid 3 / 2 < \pi e^L\}$. -/
theorem contDiffOn_tailEpsL_of_gt :
    ContDiffOn ℝ ⊤ tailEpsL {L : ℝ | 3 / 2 < Real.pi * Real.exp L} := by
  have hPhi : ContDiffOn ℝ ⊤ (fun L : ℝ ↦ riemannThetaKernel (L / 4)) epsDomain :=
    (contDiff_riemannThetaKernel.comp (contDiff_id.div_const 4)).contDiffOn
  have hphi : ContDiffOn ℝ ⊤ (fun L : ℝ ↦ phi1 (L / 4)) epsDomain :=
    (contDiff_phi1.comp (contDiff_id.div_const 4)).contDiffOn
  have hrhs : ContDiffOn ℝ ⊤ (fun L : ℝ ↦ riemannThetaKernel (L / 4) / phi1 (L / 4) - 1)
      epsDomain :=
    (hPhi.div hphi fun _ hL ↦ (phi1_pos_of_mem_epsDomain hL).ne').sub contDiffOn_const
  refine hrhs.congr fun L hL ↦ ?_
  have hne : phi1 (L / 4) ≠ 0 := (phi1_pos_of_mem_epsDomain hL).ne'
  rw [riemannThetaKernel_eq_of_gt hL, mul_div_cancel_left₀ _ hne]; ring

/-- `tailLogL` is smooth on $\{L \mid 3 / 2 < \pi e^L\}$. -/
theorem contDiffOn_tailLogL_of_gt :
    ContDiffOn ℝ ⊤ tailLogL {L : ℝ | 3 / 2 < Real.pi * Real.exp L} := by
  rw [show tailLogL = fun L ↦ Real.log (1 + tailEpsL L) from funext tailLogL_def]
  exact (contDiffOn_const.add contDiffOn_tailEpsL_of_gt).log fun L hL ↦
    (by linarith [tailEpsL_pos_of_gt hL] : 1 + tailEpsL L ≠ 0)

/-- `tailEpsL` is smooth on $[0, \infty)$. -/
theorem contDiffOn_tailEpsL : ContDiffOn ℝ ⊤ tailEpsL (Set.Ici 0) :=
  contDiffOn_tailEpsL_of_gt.mono fun _ hL ↦ mem_epsDomain_of_nonneg hL

/-- `tailLogL` is smooth on $[0, \infty)$. -/
theorem contDiffOn_tailLogL : ContDiffOn ℝ ⊤ tailLogL (Set.Ici 0) :=
  contDiffOn_tailLogL_of_gt.mono fun _ hL ↦ mem_epsDomain_of_nonneg hL

/-! ### 2. Exact Alternating-Sign Shifted Bivariate Derivative Polynomials -/

private def poly1Eval : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, v => (c : ℝ) + v * poly1Eval cs v

private def poly1EvalFracZ : List ℤ → ℤ → ℤ → ℤ × ℤ
  | [], _, _ => (0, 1)
  | c :: cs, a, b =>
    let r := poly1EvalFracZ cs a b
    (c * (b * r.2) + a * r.1, b * r.2)

private lemma poly1EvalFracZ_spec (p : List ℤ) (a b : ℤ) (hb : 0 < b) :
    0 < (poly1EvalFracZ p a b).2 ∧
      poly1Eval p ((a : ℝ) / (b : ℝ)) =
        ((poly1EvalFracZ p a b).1 : ℝ) / ((poly1EvalFracZ p a b).2 : ℝ) := by
  induction p with
  | nil => simp [poly1EvalFracZ, poly1Eval]
  | cons c cs ih =>
    rcases ih with ⟨hd, heq⟩
    simp only [poly1EvalFracZ, poly1Eval, heq]
    refine ⟨mul_pos hb hd, ?_⟩
    have hbR : (b : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hb.ne'
    have hdR : ((poly1EvalFracZ cs a b).2 : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hd.ne'
    push_cast; field_simp [hbR, hdR]

private def poly1Add : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: ps, b :: qs => (a + b) :: poly1Add ps qs

private def poly1Sub : List ℤ → List ℤ → List ℤ
  | [], q => q.map (-·)
  | p, [] => p
  | a :: ps, b :: qs => (a - b) :: poly1Sub ps qs

private def poly1Mul : List ℤ → List ℤ → List ℤ
  | [], _ => []
  | c :: cs, q => poly1Add (q.map (c * ·)) (0 :: poly1Mul cs q)

private def poly1Diff : List ℤ → List ℤ
  | [] => []
  | _ :: cs => poly1Add cs (0 :: poly1Diff cs)

private lemma poly1Eval_map_mul (c : ℤ) (p : List ℤ) (v : ℝ) :
    poly1Eval (p.map (c * ·)) v = (c : ℝ) * poly1Eval p v := by
  induction p with
  | nil => simp [poly1Eval]
  | cons a ps ih => simp only [List.map_cons, poly1Eval, ih, Int.cast_mul]; ring

private lemma poly1Eval_map_neg (p : List ℤ) (v : ℝ) :
    poly1Eval (p.map (-·)) v = -poly1Eval p v := by
  induction p with
  | nil => simp [poly1Eval]
  | cons a ps ih => simp only [List.map_cons, poly1Eval, ih, Int.cast_neg]; ring

private lemma poly1Eval_add (p q : List ℤ) (v : ℝ) :
    poly1Eval (poly1Add p q) v = poly1Eval p v + poly1Eval q v := by
  induction p generalizing q with
  | nil => simp [poly1Add, poly1Eval]
  | cons a ps ih =>
    cases q with
    | nil => simp [poly1Add, poly1Eval]
    | cons b qs => simp only [poly1Add, poly1Eval, ih, Int.cast_add]; ring

private lemma poly1Eval_sub (p q : List ℤ) (v : ℝ) :
    poly1Eval (poly1Sub p q) v = poly1Eval p v - poly1Eval q v := by
  induction p generalizing q with
  | nil => simp [poly1Sub, poly1Eval, poly1Eval_map_neg]
  | cons a ps ih =>
    cases q with
    | nil => simp [poly1Sub, poly1Eval]
    | cons b qs => simp only [poly1Sub, poly1Eval, ih, Int.cast_sub]; ring

private lemma poly1Eval_mul (p q : List ℤ) (v : ℝ) :
    poly1Eval (poly1Mul p q) v = poly1Eval p v * poly1Eval q v := by
  induction p with
  | nil => simp [poly1Mul, poly1Eval]
  | cons c cs ih =>
    simp only [poly1Mul, poly1Eval_add, poly1Eval_map_mul, poly1Eval, ih, Int.cast_zero, zero_add]
    ring

private lemma hasDerivAt_poly1Eval (p : List ℤ) (v : ℝ) :
    HasDerivAt (fun x ↦ poly1Eval p x) (poly1Eval (poly1Diff p) v) v := by
  induction p with
  | nil => simpa [poly1Eval, poly1Diff] using hasDerivAt_const v (0 : ℝ)
  | cons c cs ih =>
    simp only [poly1Eval, poly1Diff, poly1Eval_add, Int.cast_zero, zero_add]
    exact ((hasDerivAt_const v (c : ℝ)).fun_add ((hasDerivAt_id' v).fun_mul ih)).congr_deriv
      (by ring)

private lemma poly1Eval_nonneg {p : List ℤ} (hp : p.all (fun c ↦ decide (0 ≤ c)) = true)
    {v : ℝ} (hv : 0 ≤ v) : 0 ≤ poly1Eval p v := by
  induction p with
  | nil => simp [poly1Eval]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    simp only [poly1Eval]
    have hc : (0 : ℝ) ≤ c := by exact_mod_cast hp.1
    have hcs := ih hp.2
    positivity

private lemma poly1Add_nonneg {p q : List ℤ}
    (hp : p.all (fun c ↦ decide (0 ≤ c)) = true) (hq : q.all (fun c ↦ decide (0 ≤ c)) = true) :
    (poly1Add p q).all (fun c ↦ decide (0 ≤ c)) = true := by
  induction p generalizing q with
  | nil => simpa [poly1Add] using hq
  | cons a ps ih =>
    cases q with
    | nil => simpa [poly1Add] using hp
    | cons b qs =>
      simp only [poly1Add, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp hq ⊢
      exact ⟨by omega, ih hp.2 hq.2⟩

private lemma poly1Diff_nonneg {p : List ℤ} (hp : p.all (fun c ↦ decide (0 ≤ c)) = true) :
    (poly1Diff p).all (fun c ↦ decide (0 ≤ c)) = true := by
  induction p with
  | nil => simp [poly1Diff]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
    refine poly1Add_nonneg hp.2 ?_
    simpa [List.all_cons] using ih hp.2

private abbrev BiPoly := List (List ℤ)

private def biPolyEval : BiPoly → ℝ → ℝ → ℝ
  | [], _, _ => 0
  | row :: rows, u, v => poly1Eval row v + u * biPolyEval rows u v

private def biPolyAdd : BiPoly → BiPoly → BiPoly
  | [], q => q
  | p, [] => p
  | r1 :: p, r2 :: q => poly1Add r1 r2 :: biPolyAdd p q

private def biPolySub : BiPoly → BiPoly → BiPoly
  | [], q => q.map (fun r ↦ r.map (-·))
  | p, [] => p
  | r1 :: p, r2 :: q => poly1Sub r1 r2 :: biPolySub p q

private def biPolyScale (c : ℤ) (p : BiPoly) : BiPoly := p.map (fun r ↦ r.map (c * ·))

private def biPolyMul : BiPoly → BiPoly → BiPoly
  | [], _ => []
  | r :: p, q => biPolyAdd (q.map (poly1Mul r ·)) ([] :: biPolyMul p q)

private def biPolyDiffV (p : BiPoly) : BiPoly := p.map poly1Diff

private lemma biPolyEval_add (p q : BiPoly) (u v : ℝ) :
    biPolyEval (biPolyAdd p q) u v = biPolyEval p u v + biPolyEval q u v := by
  induction p generalizing q with
  | nil => simp [biPolyAdd, biPolyEval]
  | cons r1 ps ih =>
    cases q with
    | nil => simp [biPolyAdd, biPolyEval]
    | cons r2 qs => simp only [biPolyAdd, biPolyEval, poly1Eval_add, ih]; ring

private lemma biPolyEval_sub (p q : BiPoly) (u v : ℝ) :
    biPolyEval (biPolySub p q) u v = biPolyEval p u v - biPolyEval q u v := by
  induction p generalizing q with
  | nil =>
    induction q with
    | nil => simp [biPolySub, biPolyEval]
    | cons r qs ihq =>
      simp only [biPolySub, List.map_cons, biPolyEval, poly1Eval_map_neg] at ihq ⊢
      rw [ihq]; ring
  | cons r1 ps ih =>
    cases q with
    | nil => simp [biPolySub, biPolyEval]
    | cons r2 qs => simp only [biPolySub, biPolyEval, poly1Eval_sub, ih]; ring

private lemma biPolyEval_scale (c : ℤ) (p : BiPoly) (u v : ℝ) :
    biPolyEval (biPolyScale c p) u v = (c : ℝ) * biPolyEval p u v := by
  induction p with
  | nil => simp [biPolyScale, biPolyEval]
  | cons r ps ih =>
    simp only [biPolyScale, List.map_cons, biPolyEval, poly1Eval_map_mul] at ih ⊢
    rw [ih]; ring

private lemma biPolyEval_map_mul (r : List ℤ) (q : BiPoly) (u v : ℝ) :
    biPolyEval (q.map (poly1Mul r ·)) u v = poly1Eval r v * biPolyEval q u v := by
  induction q with
  | nil => simp [biPolyEval]
  | cons s qs ih =>
    simp only [List.map_cons, biPolyEval, poly1Eval_mul, ih]; ring

private lemma biPolyEval_mul (p q : BiPoly) (u v : ℝ) :
    biPolyEval (biPolyMul p q) u v = biPolyEval p u v * biPolyEval q u v := by
  induction p with
  | nil => simp [biPolyMul, biPolyEval]
  | cons r ps ih =>
    simp only [biPolyMul, biPolyEval_add, biPolyEval_map_mul, biPolyEval, poly1Eval, zero_add, ih]
    ring

private lemma hasDerivAt_biPolyEval_v (p : BiPoly) (u v : ℝ) :
    HasDerivAt (fun x ↦ biPolyEval p u x) (biPolyEval (biPolyDiffV p) u v) v := by
  induction p with
  | nil => simpa [biPolyEval, biPolyDiffV] using hasDerivAt_const v (0 : ℝ)
  | cons r ps ih =>
    simp only [biPolyEval, biPolyDiffV, List.map_cons]
    exact (hasDerivAt_poly1Eval r v).fun_add (ih.const_mul u)

private def biPolyAllNonneg (p : BiPoly) : Bool :=
  p.all (fun row ↦ row.all (fun c ↦ decide (0 ≤ c)))

private def biPolyConstPos : BiPoly → Bool
  | (c :: _) :: _ => decide (0 < c)
  | _ => false

private lemma biPolyEval_nonneg {p : BiPoly} (hp : biPolyAllNonneg p = true)
    {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ biPolyEval p u v := by
  induction p with
  | nil => simp [biPolyEval]
  | cons r ps ih =>
    simp only [biPolyAllNonneg, List.all_cons, Bool.and_eq_true] at hp
    simp only [biPolyEval]
    have hr := poly1Eval_nonneg hp.1 hv
    have hps := ih hp.2
    positivity

private lemma biPolyEval_pos {p : BiPoly} (hp : biPolyAllNonneg p = true)
    (hpos : biPolyConstPos p = true) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 < biPolyEval p u v := by
  cases p with
  | nil => simp [biPolyConstPos] at hpos
  | cons r ps =>
    cases r with
    | nil => simp [biPolyConstPos] at hpos
    | cons c cs =>
      simp only [biPolyConstPos, decide_eq_true_eq] at hpos
      simp only [biPolyAllNonneg, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [biPolyEval, poly1Eval]
      have hc : (0 : ℝ) < c := Int.cast_pos.mpr hpos
      have hcs := poly1Eval_nonneg hp.1.2 hv
      have hps := biPolyEval_nonneg hp.2 hu hv
      nlinarith

private lemma biPolyDiffV_allNonneg {p : BiPoly} (hp : biPolyAllNonneg p = true) :
    biPolyAllNonneg (biPolyDiffV p) = true := by
  induction p with
  | nil => simp [biPolyDiffV, biPolyAllNonneg]
  | cons r ps ih =>
    simp only [biPolyAllNonneg, biPolyDiffV, List.map_cons, List.all_cons, Bool.and_eq_true] at hp ⊢
    exact ⟨poly1Diff_nonneg hp.1, ih hp.2⟩

/-- Exact shifted integer bivariate polynomial $N_k(4 + u, 11/2 + v)$ for the $k$-th
$L$-derivative of $\rho_m(L)$. -/
private def tailNumPolyBi : ℕ → BiPoly
  | 0 => [[41, 8], [11, 2]]
  | k + 1 =>
    let p11_2v : BiPoly := [[11, 2]]
    let p_yd : BiPoly := [[44, 19, 2]]
    let p_yd_M1 : BiPoly := biPolyMul p_yd [[3], [1]]
    let prev := tailNumPolyBi k
    biPolySub (biPolyMul (biPolyAdd p_yd_M1 (biPolyScale (k + 1 : ℤ) p11_2v)) prev)
      (biPolyMul p_yd (biPolyDiffV prev))

/-- The $k$-th alternating-sign bivariate derivative polynomial $N_k(M, y)$ appearing in
$$\rho_m^{(k)}(L) = (-1)^k \frac{M e^{-(M - 1) y}}{(2 y - 3)^{k + 1}} N_k(M, y).$$ -/
noncomputable def tailNumPoly (k : ℕ) (M y : ℝ) : ℝ :=
  biPolyEval (tailNumPolyBi k) (M - 4) (y - 11 / 2)

/-- Definitional expansion of `tailNumPoly` at $k = 0$: $N_0(M, y) = 2 M y - 3$. -/
theorem tailNumPoly_zero (M y : ℝ) : tailNumPoly 0 M y = 2 * M * y - 3 := by
  simp only [tailNumPoly, tailNumPolyBi, biPolyEval, poly1Eval]; push_cast; ring

private lemma tailNumPoly_succ (k : ℕ) (M y : ℝ) :
    tailNumPoly (k + 1) M y =
      (y * (M - 1) * (2 * y - 3) + 2 * ((k + 1 : ℕ) : ℝ) * y) * tailNumPoly k M y -
        y * (2 * y - 3) * biPolyEval (biPolyDiffV (tailNumPolyBi k)) (M - 4) (y - 11 / 2) := by
  simp only [tailNumPoly, tailNumPolyBi, biPolyEval_sub, biPolyEval_mul, biPolyEval_add,
    biPolyEval_scale, biPolyEval, poly1Eval]
  push_cast; ring

private lemma tailNumPolyBi_nonneg_le_six :
    (List.range 7).all (fun k ↦ biPolyAllNonneg (tailNumPolyBi k) &&
      biPolyConstPos (tailNumPolyBi k)) = true := by
  decide

/-- For $0 \le k \le 6$, $M \ge 4$, and $y \ge 11/2$, the derivative numerator satisfies
$N_k(M, y) > 0$. -/
theorem tailNumPoly_pos {k : ℕ} (hk : k ≤ 6) {M y : ℝ} (hM : 4 ≤ M) (hy : 11 / 2 ≤ y) :
    0 < tailNumPoly k M y := by
  have hall := List.all_eq_true.mp tailNumPolyBi_nonneg_le_six k (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at hall
  exact biPolyEval_pos hall.1 hall.2 (by linarith) (by linarith)

private lemma tailNumPoly_diffV_nonneg {k : ℕ} (hk : k ≤ 6) {M y : ℝ}
    (hM : 4 ≤ M) (hy : 11 / 2 ≤ y) :
    0 ≤ biPolyEval (biPolyDiffV (tailNumPolyBi k)) (M - 4) (y - 11 / 2) := by
  have hall := List.all_eq_true.mp tailNumPolyBi_nonneg_le_six k (List.mem_range.mpr (by omega))
  rw [Bool.and_eq_true] at hall
  exact biPolyEval_nonneg (biPolyDiffV_allNonneg hall.1) (by linarith) (by linarith)

private lemma tailNumPoly_four_fracZ (k : ℕ) (a b : ℤ) (hb : 0 < b) :
    0 < (poly1EvalFracZ ((tailNumPolyBi k).headD []) a b).2 ∧
      tailNumPoly k 4 (11 / 2 + (a : ℝ) / (b : ℝ)) =
        ((poly1EvalFracZ ((tailNumPolyBi k).headD []) a b).1 : ℝ) /
          ((poly1EvalFracZ ((tailNumPolyBi k).headD []) a b).2 : ℝ) := by
  have hs := poly1EvalFracZ_spec ((tailNumPolyBi k).headD []) a b hb
  refine ⟨hs.1, ?_⟩
  rw [tailNumPoly, sub_self,
    show (11 / 2 : ℝ) + (a : ℝ) / (b : ℝ) - 11 / 2 = (a : ℝ) / (b : ℝ) by ring]
  cases hp : tailNumPolyBi k with
  | nil => simp only [hp, List.headD, biPolyEval, poly1Eval] at hs ⊢; exact hs.2
  | cons r rs => simp only [hp, List.headD, biPolyEval, zero_mul, add_zero] at hs ⊢; exact hs.2

private def checkRowLt (k : ℕ) (a b B : ℤ) : Bool :=
  let r := poly1EvalFracZ ((tailNumPolyBi k).headD []) a b
  decide (r.1 < B * r.2)

private def checkRowEq (k : ℕ) (a b B : ℤ) : Bool :=
  let r := poly1EvalFracZ ((tailNumPolyBi k).headD []) a b
  decide (r.1 = B * r.2)

private lemma tailNumPoly_four_lt_of_check {k : ℕ} {a b B : ℤ} (hb : 0 < b)
    (hc : checkRowLt k a b B = true) :
    tailNumPoly k 4 (11 / 2 + (a : ℝ) / (b : ℝ)) < (B : ℝ) := by
  rcases tailNumPoly_four_fracZ k a b hb with ⟨hd, heq⟩
  rw [heq, div_lt_iff₀ (Int.cast_pos.mpr hd)]
  simp only [checkRowLt, decide_eq_true_eq] at hc
  exact_mod_cast hc

private lemma tailNumPoly_four_eq_of_check {k : ℕ} {a b B : ℤ} (hb : 0 < b)
    (hc : checkRowEq k a b B = true) :
    tailNumPoly k 4 (11 / 2 + (a : ℝ) / (b : ℝ)) = (B : ℝ) := by
  rcases tailNumPoly_four_fracZ k a b hb with ⟨hd, heq⟩
  rw [heq, div_eq_iff (Int.cast_ne_zero.mpr hd.ne')]
  simp only [checkRowEq, decide_eq_true_eq] at hc
  exact_mod_cast hc

private theorem cert_tailNumPoly_568 :
    checkRowLt 0 9 50 43 = true ∧
    checkRowLt 1 9 50 6150 = true ∧
    checkRowLt 2 9 50 842000 = true ∧
    checkRowLt 3 9 50 108100000 = true ∧
    checkRowLt 4 9 50 12910000000 = true ∧
    checkRowLt 5 9 50 1418000000000 = true := by
  decide

private theorem cert_tailNumPoly_8 :
    checkRowEq 0 5 2 61 = true ∧
    checkRowEq 1 5 2 19176 = true ∧
    checkRowEq 2 5 2 5783160 = true ∧
    checkRowEq 3 5 2 1667213160 = true ∧
    checkRowEq 4 5 2 457456260792 = true := by
  decide

/-- Certified upper bounds for $N_k(4, 5.68)$ ($0 \le k \le 5$). -/
theorem tailNumPoly_four_568_lt :
    tailNumPoly 0 4 (568 / 100) < 43 ∧
    tailNumPoly 1 4 (568 / 100) < 6150 ∧
    tailNumPoly 2 4 (568 / 100) < 842000 ∧
    tailNumPoly 3 4 (568 / 100) < 108100000 ∧
    tailNumPoly 4 4 (568 / 100) < 12910000000 ∧
    tailNumPoly 5 4 (568 / 100) < 1418000000000 := by
  have hy : (568 / 100 : ℝ) = 11 / 2 + ((9 : ℤ) : ℝ) / ((50 : ℤ) : ℝ) := by norm_num
  have hc := cert_tailNumPoly_568
  rw [hy]
  refine ⟨by simpa using tailNumPoly_four_lt_of_check (by omega) hc.1,
    by simpa using tailNumPoly_four_lt_of_check (by omega) hc.2.1,
    by simpa using tailNumPoly_four_lt_of_check (by omega) hc.2.2.1,
    by simpa using tailNumPoly_four_lt_of_check (by omega) hc.2.2.2.1,
    by simpa using tailNumPoly_four_lt_of_check (by omega) hc.2.2.2.2.1,
    by simpa using tailNumPoly_four_lt_of_check (by omega) hc.2.2.2.2.2⟩

/-- Exact integer values of $N_k(4, 8)$ for $0 \le k \le 4$. -/
theorem tailNumPoly_four_8_eq :
    tailNumPoly 0 4 8 = 61 ∧
    tailNumPoly 1 4 8 = 19176 ∧
    tailNumPoly 2 4 8 = 5783160 ∧
    tailNumPoly 3 4 8 = 1667213160 ∧
    tailNumPoly 4 4 8 = 457456260792 := by
  have hy : (8 : ℝ) = 11 / 2 + ((5 : ℤ) : ℝ) / ((2 : ℤ) : ℝ) := by norm_num
  have hc := cert_tailNumPoly_8
  rw [hy]
  refine ⟨by simpa using tailNumPoly_four_eq_of_check (by omega) hc.1,
    by simpa using tailNumPoly_four_eq_of_check (by omega) hc.2.1,
    by simpa using tailNumPoly_four_eq_of_check (by omega) hc.2.2.1,
    by simpa using tailNumPoly_four_eq_of_check (by omega) hc.2.2.2.1,
    by simpa using tailNumPoly_four_eq_of_check (by omega) hc.2.2.2.2⟩

/-- Exact $k$-th $L$-derivative formula for each relative tail summand $\rho_{m+2}(L)$ on
$2 \pi e^L > 3$:
$$\rho_{m+2}^{(k)}(L) = (-1)^k \frac{M e^{-(M - 1) y}}{(2 y - 3)^{k + 1}} N_k(M, y)$$
with $M = (m + 2)^2$ and $y = \pi e^L$. -/
theorem iteratedDeriv_tailRatioL (k m : ℕ) {L : ℝ} (hy : 3 / 2 < Real.pi * Real.exp L) :
    iteratedDeriv k (tailRatioL m) L =
      (-1 : ℝ) ^ k * ((m + 2 : ℕ) : ℝ) ^ 2 *
        Real.exp (-(((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (Real.pi * Real.exp L)) /
          (2 * (Real.pi * Real.exp L) - 3) ^ (k + 1) *
        tailNumPoly k (((m + 2 : ℕ) : ℝ) ^ 2) (Real.pi * Real.exp L) := by
  induction k generalizing L with
  | zero =>
    rw [iteratedDeriv_zero, tailRatioL_def, tailNumPoly_zero]; ring
  | succ k ih =>
    rw [iteratedDeriv_succ]
    set M : ℝ := ((m + 2 : ℕ) : ℝ) ^ 2
    have heq : iteratedDeriv k (tailRatioL m) =ᶠ[𝓝 L] fun x ↦
        (-1 : ℝ) ^ k * M * Real.exp (-(M - 1) * (Real.pi * Real.exp x)) /
          (2 * (Real.pi * Real.exp x) - 3) ^ (k + 1) *
          tailNumPoly k M (Real.pi * Real.exp x) :=
      Filter.eventually_of_mem (isOpen_epsDomain.mem_nhds hy) fun _ hx ↦ ih hx
    rw [heq.deriv_eq]
    set y : ℝ := Real.pi * Real.exp L
    have hd : 2 * y - 3 ≠ 0 := by linarith
    have hyD : HasDerivAt (fun x ↦ Real.pi * Real.exp x) y L := by
      simpa [y] using (Real.hasDerivAt_exp L).const_mul Real.pi
    have hexpD : HasDerivAt (fun x ↦ Real.exp (-(M - 1) * (Real.pi * Real.exp x)))
        (Real.exp (-(M - 1) * y) * (-(M - 1) * y)) L :=
      (hyD.const_mul (-(M - 1))).exp
    have hdenD : HasDerivAt (fun x ↦ (2 * (Real.pi * Real.exp x) - 3) ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * (2 * y - 3) ^ k * (2 * y)) L := by
      simpa using (((hyD.const_mul 2).sub_const 3).fun_pow (k + 1))
    have hpolyD : HasDerivAt (fun x ↦ tailNumPoly k M (Real.pi * Real.exp x))
        (biPolyEval (biPolyDiffV (tailNumPolyBi k)) (M - 4) (y - 11 / 2) * y) L := by
      have h1 := hasDerivAt_biPolyEval_v (tailNumPolyBi k) (M - 4) (y - 11 / 2)
      exact h1.comp L (hyD.sub_const (11 / 2))
    have hfracD := (hexpD.const_mul ((-1 : ℝ) ^ k * M)).fun_div hdenD (pow_ne_zero (k + 1) hd)
    rw [(hfracD.fun_mul hpolyD).deriv, tailNumPoly_succ]
    set d : ℝ := 2 * y - 3
    have hdk : d ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hd
    have hdk2 : d ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hd
    have hdk22 : d ^ (2 * k + 2) ≠ 0 := pow_ne_zero (2 * k + 2) hd
    apply mul_right_cancel₀ hdk22
    have h1 : ∀ a b : ℝ, a / (d ^ (k + 1)) ^ 2 * b * d ^ (2 * k + 2) = a * b := fun a b ↦ by
      rw [show (d ^ (k + 1)) ^ 2 = d ^ (2 * k + 2) by rw [← pow_mul]; congr 1; omega,
        mul_right_comm, div_mul_cancel₀ _ hdk22]
    have h2 : ∀ a b : ℝ, a / d ^ (k + 1) * b * d ^ (2 * k + 2) = a * b * d ^ (k + 1) :=
      fun a b ↦ by
        rw [show d ^ (2 * k + 2) = d ^ (k + 1) * d ^ (k + 1) by rw [← pow_add]; congr 1; omega,
          ← mul_assoc, mul_right_comm _ b, div_mul_cancel₀ _ hdk]
    have h3 : ∀ a b : ℝ, a / d ^ (k + 2) * b * d ^ (2 * k + 2) = a * b * d ^ k := fun a b ↦ by
      rw [show d ^ (2 * k + 2) = d ^ (k + 2) * d ^ k by rw [← pow_add]; congr 1; omega,
        ← mul_assoc, mul_right_comm _ b, div_mul_cancel₀ _ hdk2]
    have hp4 : d ^ (k + 1) = d ^ k * d := pow_succ d k
    have hpow_neg : (-1 : ℝ) ^ (k + 1) = -(-1 : ℝ) ^ k := by rw [pow_succ]; ring
    rw [add_mul, h1, h2, h3, hp4, hpow_neg]
    ring

/-- Inductive upper bound for the normalized derivative polynomials $N_k(M, y) / (2 y - 3)^{k+1}$
on $M \ge 4$, $y \ge 11/2$, $0 \le k \le 5$. -/
theorem tailNumPoly_step_le {k : ℕ} (hk : k ≤ 5) {M y : ℝ} (hM : 4 ≤ M) (hy : 11 / 2 ≤ y) :
    tailNumPoly (k + 1) M y / (2 * y - 3) ^ (k + 2) ≤
      ((M - 1) * y + 2 * ((k + 1 : ℕ) : ℝ) * y / (2 * y - 3)) *
        (tailNumPoly k M y / (2 * y - 3) ^ (k + 1)) := by
  have hd : 0 < 2 * y - 3 := by linarith
  have hdiff : 0 ≤ y * (2 * y - 3) *
      biPolyEval (biPolyDiffV (tailNumPolyBi k)) (M - 4) (y - 11 / 2) :=
    mul_nonneg (by positivity) (tailNumPoly_diffV_nonneg (by omega) hM hy)
  rw [tailNumPoly_succ]
  have hnum : (y * (M - 1) * (2 * y - 3) + 2 * ((k + 1 : ℕ) : ℝ) * y) * tailNumPoly k M y -
      y * (2 * y - 3) * biPolyEval (biPolyDiffV (tailNumPolyBi k)) (M - 4) (y - 11 / 2) ≤
      (y * (M - 1) * (2 * y - 3) + 2 * ((k + 1 : ℕ) : ℝ) * y) * tailNumPoly k M y := by linarith
  refine le_trans (div_le_div_of_nonneg_right hnum (pow_pos hd (k + 2)).le) ?_
  have heq : (y * (M - 1) * (2 * y - 3) + 2 * ((k + 1 : ℕ) : ℝ) * y) * tailNumPoly k M y /
      (2 * y - 3) ^ (k + 2) =
      ((M - 1) * y + 2 * ((k + 1 : ℕ) : ℝ) * y / (2 * y - 3)) *
        (tailNumPoly k M y / (2 * y - 3) ^ (k + 1)) := by
    have hdk : (2 * y - 3) ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hd.ne'
    have hdk2 : (2 * y - 3) ^ (k + 2) ≠ 0 := pow_ne_zero (k + 2) hd.ne'
    apply mul_right_cancel₀ hdk2
    rw [div_mul_cancel₀ _ hdk2, pow_succ (2 * y - 3) (k + 1),
      show ((M - 1) * y + 2 * ((k + 1 : ℕ) : ℝ) * y / (2 * y - 3)) *
          (tailNumPoly k M y / (2 * y - 3) ^ (k + 1)) * ((2 * y - 3) ^ (k + 1) * (2 * y - 3)) =
        (((M - 1) * y + 2 * ((k + 1 : ℕ) : ℝ) * y / (2 * y - 3)) * (2 * y - 3)) *
          (tailNumPoly k M y / (2 * y - 3) ^ (k + 1) * (2 * y - 3) ^ (k + 1)) by ring,
      div_mul_cancel₀ _ hdk, add_mul ((M - 1) * y), div_mul_cancel₀ _ hd.ne']
    ring
  exact heq.le

private lemma tailNumPoly_div_le {k : ℕ} (hk : k ≤ 6) {M y : ℝ}
    (hM : 4 ≤ M) (hy : 11 / 2 ≤ y) :
    tailNumPoly k M y / (2 * y - 3) ^ (k + 1) ≤ 2 * M * ((M + 1) * y) ^ k := by
  induction k with
  | zero =>
    rw [tailNumPoly_zero, pow_one, pow_zero, mul_one, div_le_iff₀ (by linarith : 0 < 2 * y - 3)]
    nlinarith
  | succ k ih =>
    have hd : 0 < 2 * y - 3 := by linarith
    have hk5 : k ≤ 5 := by omega
    have hstep := tailNumPoly_step_le hk5 hM hy
    have hfac : (M - 1) * y + 2 * ((k + 1 : ℕ) : ℝ) * y / (2 * y - 3) ≤ (M + 1) * y := by
      have hk_le : ((k + 1 : ℕ) : ℝ) ≤ 6 := by exact_mod_cast (by omega : k + 1 ≤ 6)
      have hdiv : 2 * ((k + 1 : ℕ) : ℝ) * y / (2 * y - 3) ≤ 2 * y := by
        rw [div_le_iff₀ hd]; nlinarith
      linarith
    have hNk_nn : 0 ≤ tailNumPoly k M y / (2 * y - 3) ^ (k + 1) :=
      div_nonneg (tailNumPoly_pos (by omega) hM hy).le (pow_pos hd (k + 1)).le
    calc tailNumPoly (k + 1) M y / (2 * y - 3) ^ (k + 2)
        ≤ ((M - 1) * y + 2 * ((k + 1 : ℕ) : ℝ) * y / (2 * y - 3)) *
            (tailNumPoly k M y / (2 * y - 3) ^ (k + 1)) := hstep
      _ ≤ ((M + 1) * y) * (2 * M * ((M + 1) * y) ^ k) :=
          mul_le_mul hfac (ih (by omega)) hNk_nn (by positivity)
      _ = 2 * M * ((M + 1) * y) ^ (k + 1) := by rw [pow_succ]; ring

private lemma four_le_sq_add_two (m : ℕ) : (4 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) ^ 2 := by
  have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
  nlinarith

/-- Pointwise bound on the $k$-th $L$-derivative of each relative tail summand $\rho_{m+2}(L)$ for
$0 \le k \le 6$ and $\pi e^L \ge 11/2$. -/
theorem abs_iteratedDeriv_tailRatioL_le {k : ℕ} (hk : k ≤ 6) (m : ℕ) {L : ℝ}
    (hy : 11 / 2 ≤ Real.pi * Real.exp L) :
    ‖iteratedDeriv k (tailRatioL m) L‖ ≤
      2 * (((m + 2 : ℕ) : ℝ) ^ 2) ^ 2 *
        ((((m + 2 : ℕ) : ℝ) ^ 2 + 1) * (Real.pi * Real.exp L)) ^ k *
        Real.exp (-(((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (Real.pi * Real.exp L)) := by
  set M : ℝ := ((m + 2 : ℕ) : ℝ) ^ 2
  set y : ℝ := Real.pi * Real.exp L
  have hM : 4 ≤ M := four_le_sq_add_two m
  have hd : 0 < 2 * y - 3 := by linarith
  have hN : 0 < tailNumPoly k M y := tailNumPoly_pos hk hM hy
  rw [iteratedDeriv_tailRatioL k m (by linarith), Real.norm_eq_abs]
  have heq : (-1 : ℝ) ^ k * M * Real.exp (-(M - 1) * y) / (2 * y - 3) ^ (k + 1) *
      tailNumPoly k M y =
      (-1 : ℝ) ^ k * (M * Real.exp (-(M - 1) * y) * (tailNumPoly k M y / (2 * y - 3) ^ (k + 1))) :=
    by ring
  rw [heq, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos (by positivity)]
  have hbound := tailNumPoly_div_le hk hM hy
  calc M * Real.exp (-(M - 1) * y) * (tailNumPoly k M y / (2 * y - 3) ^ (k + 1))
      ≤ M * Real.exp (-(M - 1) * y) * (2 * M * ((M + 1) * y) ^ k) :=
        mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = 2 * M ^ 2 * ((M + 1) * y) ^ k * Real.exp (-(M - 1) * y) := by ring

private lemma uniform_bound_tailRatioL {k : ℕ} (hk : k ≤ 6) (m : ℕ) {L : ℝ}
    (hy : 11 / 2 ≤ Real.pi * Real.exp L) :
    ‖iteratedDeriv k (tailRatioL m) L‖ ≤
      (2 * (k.factorial : ℝ) * 2 ^ k * (((m + 2 : ℕ) : ℝ) ^ 2) ^ 2 *
        (((m + 2 : ℕ) : ℝ) ^ 2 + 1) ^ k) *
        Real.exp (-(((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (11 / 4)) := by
  set M : ℝ := ((m + 2 : ℕ) : ℝ) ^ 2
  set y : ℝ := Real.pi * Real.exp L
  have hM : 4 ≤ M := four_le_sq_add_two m
  have hstep1 := abs_iteratedDeriv_tailRatioL_le hk m hy
  have hexp_split : Real.exp (-(M - 1) * y) =
      Real.exp (-(M - 1) * y / 2) * Real.exp (-(M - 1) * y / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hpow_le : y ^ k * Real.exp (-(M - 1) * y / 2) ≤ (k.factorial : ℝ) * 2 ^ k := by
    have h1 := Real.pow_div_factorial_le_exp ((M - 1) * y / 2) (by nlinarith) k
    have h2 : (y / 2) ^ k ≤ ((M - 1) * y / 2) ^ k :=
      pow_le_pow_left₀ (by linarith) (by nlinarith) k
    have h3 : (y / 2) ^ k ≤ (k.factorial : ℝ) * Real.exp ((M - 1) * y / 2) := by
      have hf : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
      rw [div_le_iff₀ hf] at h1; linarith
    have h4 : y ^ k ≤ (k.factorial : ℝ) * 2 ^ k * Real.exp ((M - 1) * y / 2) := by
      rw [div_pow] at h3
      have h2k : (0 : ℝ) < 2 ^ k := by positivity
      rw [div_le_iff₀ h2k] at h3; linarith
    rw [show -(M - 1) * y / 2 = -((M - 1) * y / 2) by ring, Real.exp_neg, ← div_eq_mul_inv]
    exact (div_le_iff₀ (Real.exp_pos _)).mpr h4
  have htail : Real.exp (-(M - 1) * y / 2) ≤ Real.exp (-(M - 1) * (11 / 4)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  calc ‖iteratedDeriv k (tailRatioL m) L‖
      ≤ 2 * M ^ 2 * ((M + 1) * y) ^ k * Real.exp (-(M - 1) * y) := hstep1
    _ = 2 * M ^ 2 * (M + 1) ^ k * (y ^ k * Real.exp (-(M - 1) * y / 2)) *
          Real.exp (-(M - 1) * y / 2) := by rw [mul_pow, hexp_split]; ring
    _ ≤ 2 * M ^ 2 * (M + 1) ^ k * ((k.factorial : ℝ) * 2 ^ k) *
          Real.exp (-(M - 1) * (11 / 4)) := by gcongr
    _ = _ := by ring

private lemma summable_uniform_tailRatioL (k : ℕ) :
    Summable fun m : ℕ ↦
      (2 * (k.factorial : ℝ) * 2 ^ k * (((m + 2 : ℕ) : ℝ) ^ 2) ^ 2 *
        (((m + 2 : ℕ) : ℝ) ^ 2 + 1) ^ k) *
        Real.exp (-(((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (11 / 4)) := by
  have hgeom : Summable fun m : ℕ ↦
      (2 * (k.factorial : ℝ) * 2 ^ k * 2 ^ k * ((k + 2).factorial : ℝ)) * (Real.exp (-1)) ^ m :=
    (summable_geometric_of_lt_one (Real.exp_pos _).le
      (by rw [Real.exp_lt_one_iff]; norm_num)).mul_left _
  refine Summable.of_nonneg_of_le (fun m ↦ by positivity) (fun m ↦ ?_) hgeom
  set M : ℝ := ((m + 2 : ℕ) : ℝ) ^ 2
  have hM : 4 ≤ M := by
    have hm : (2 : ℝ) ≤ ((m + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_left 2 m
    dsimp [M]; nlinarith
  have hm_le : (m : ℝ) ≤ M - 1 := by
    have hm : (m : ℝ) + 2 = ((m + 2 : ℕ) : ℝ) := by push_cast; ring
    dsimp [M]; rw [← hm]; nlinarith
  have hMp1 : M + 1 ≤ 2 * M := by linarith
  have hpowM : M ^ (k + 2) ≤ ((k + 2).factorial : ℝ) * Real.exp M := by
    have h1 := Real.pow_div_factorial_le_exp M (by linarith) (k + 2)
    have hf : (0 : ℝ) < (k + 2).factorial := Nat.cast_pos.mpr (Nat.factorial_pos _)
    rwa [div_le_iff₀ hf, mul_comm] at h1
  have hexp_le : Real.exp M * Real.exp (-(M - 1) * (11 / 4)) ≤ (Real.exp (-1)) ^ m := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]
    exact Real.exp_le_exp.mpr (by nlinarith)
  calc (2 * (k.factorial : ℝ) * 2 ^ k * M ^ 2 * (M + 1) ^ k) * Real.exp (-(M - 1) * (11 / 4))
      ≤ (2 * (k.factorial : ℝ) * 2 ^ k * M ^ 2 * (2 * M) ^ k) *
          Real.exp (-(M - 1) * (11 / 4)) := by gcongr
    _ = (2 * (k.factorial : ℝ) * 2 ^ k * 2 ^ k) * (M ^ (k + 2) * Real.exp (-(M - 1) * (11 / 4))) :=
        by rw [mul_pow, pow_add]; ring
    _ ≤ (2 * (k.factorial : ℝ) * 2 ^ k * 2 ^ k) *
          (((k + 2).factorial : ℝ) * Real.exp M * Real.exp (-(M - 1) * (11 / 4))) := by gcongr
    _ = (2 * (k.factorial : ℝ) * 2 ^ k * 2 ^ k * ((k + 2).factorial : ℝ)) *
          (Real.exp M * Real.exp (-(M - 1) * (11 / 4))) := by ring
    _ ≤ _ := by gcongr

/-- Summability of the $k$-th $L$-derivative series of `tailRatioL` for $0 \le k \le 6$ and
$\pi e^L \ge 11/2$. -/
theorem summable_iteratedDeriv_tailRatioL {k : ℕ} (hk : k ≤ 6) {L : ℝ}
    (hy : 11 / 2 ≤ Real.pi * Real.exp L) :
    Summable fun m : ℕ ↦ iteratedDeriv k (tailRatioL m) L :=
  Summable.of_norm_bounded (summable_uniform_tailRatioL k) fun m ↦
    uniform_bound_tailRatioL hk m hy

/-- Termwise differentiation of `tailEpsL` up to order 6 on $\{L \mid \pi e^L > 11/2\}$. -/
theorem iteratedDeriv_tailEpsL {k : ℕ} (hk : k ≤ 6) {L : ℝ} (hy : 11 / 2 < Real.pi * Real.exp L) :
    iteratedDeriv k tailEpsL L = ∑' m : ℕ, iteratedDeriv k (tailRatioL m) L := by
  induction k generalizing L with
  | zero => simp [iteratedDeriv_zero, tailEpsL_def]
  | succ k ih =>
    have heq : iteratedDeriv k tailEpsL =ᶠ[𝓝 L]
        fun x ↦ ∑' m : ℕ, iteratedDeriv k (tailRatioL m) x :=
      Filter.eventually_of_mem (isOpen_tailRay.mem_nhds hy) fun _ hx ↦ ih (by omega) hx
    rw [iteratedDeriv_succ, heq.deriv_eq]
    have htsum := hasDerivAt_tsum_of_isPreconnected
      (g := fun m ↦ iteratedDeriv k (tailRatioL m))
      (g' := fun m ↦ iteratedDeriv (k + 1) (tailRatioL m))
      (summable_uniform_tailRatioL (k + 1))
      isOpen_tailRay isPreconnected_tailRay
      (fun m x hx ↦ by
        have hcd : ContDiffOn ℝ ⊤ (tailRatioL m) epsDomain := by
          have hyc : ContDiffOn ℝ ⊤ (fun z : ℝ ↦ Real.pi * Real.exp z) epsDomain :=
            (contDiff_const.mul Real.contDiff_exp).contDiffOn
          rw [show tailRatioL m = fun z ↦
              ((m + 2 : ℕ) : ℝ) ^ 2 *
                ((2 * ((m + 2 : ℕ) : ℝ) ^ 2 * (Real.pi * Real.exp z) - 3) /
                  (2 * (Real.pi * Real.exp z) - 3)) *
                Real.exp (-(((m + 2 : ℕ) : ℝ) ^ 2 - 1) * (Real.pi * Real.exp z)) from
            funext (tailRatioL_def m)]
          exact (contDiffOn_const.mul
            (((contDiffOn_const.mul hyc).sub contDiffOn_const).div
              ((contDiffOn_const.mul hyc).sub contDiffOn_const)
              fun _ hz ↦ by change 3 / 2 < _ at hz; linarith)).mul
            (Real.contDiff_exp.comp_contDiffOn (contDiffOn_const.mul hyc))
        have hx_eps : x ∈ epsDomain := by change 11 / 2 < _ at hx; change 3 / 2 < _; linarith
        have hd_at : DifferentiableAt ℝ (iteratedDeriv k (tailRatioL m)) x :=
          ((contDiffOn_iteratedDeriv_of_isOpen hcd isOpen_epsDomain k).differentiableOn
            (by simp)).differentiableAt (isOpen_epsDomain.mem_nhds hx_eps)
        rw [iteratedDeriv_succ]; exact hd_at.hasDerivAt)
      (fun m x hx ↦ uniform_bound_tailRatioL hk m (le_of_lt hx))
      (y₀ := L) hy
      (summable_iteratedDeriv_tailRatioL (by omega) hy.le)
      hy
    exact htsum.deriv

/-- Alternating sign property $(-1)^k \varepsilon_L^{(k)}(L) > 0$ for $0 \le k \le 6$ and
$\pi e^L > 11/2$. -/
theorem alternating_sign_iteratedDeriv_tailEpsL {k : ℕ} (hk : k ≤ 6) {L : ℝ}
    (hy : 11 / 2 < Real.pi * Real.exp L) :
    0 < (-1 : ℝ) ^ k * iteratedDeriv k tailEpsL L := by
  rw [iteratedDeriv_tailEpsL hk hy, ← tsum_mul_left]
  have hs : Summable fun m : ℕ ↦ (-1 : ℝ) ^ k * iteratedDeriv k (tailRatioL m) L :=
    (summable_iteratedDeriv_tailRatioL hk hy.le).mul_left _
  have hterm_pos : ∀ m : ℕ, 0 < (-1 : ℝ) ^ k * iteratedDeriv k (tailRatioL m) L := fun m ↦ by
    rw [iteratedDeriv_tailRatioL k m (by linarith)]
    set M : ℝ := ((m + 2 : ℕ) : ℝ) ^ 2
    set y : ℝ := Real.pi * Real.exp L
    have hM : 4 ≤ M := four_le_sq_add_two m
    have hN : 0 < tailNumPoly k M y := tailNumPoly_pos hk hM hy.le
    have hsq : (-1 : ℝ) ^ k * (-1 : ℝ) ^ k = 1 := by rw [← mul_pow]; norm_num
    have hd : 0 < 2 * y - 3 := by linarith
    set T : ℝ := M * Real.exp (-(M - 1) * y) / (2 * y - 3) ^ (k + 1) * tailNumPoly k M y
    have heq : (-1 : ℝ) ^ k * ((-1 : ℝ) ^ k * M * Real.exp (-(M - 1) * y) / (2 * y - 3) ^ (k + 1) *
        tailNumPoly k M y) = T := by
      calc _ = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * T := by dsimp [T]; ring
        _ = T := by rw [hsq, one_mul]
    rw [heq]; dsimp [T]; positivity
  rw [hs.tsum_eq_zero_add]
  have hrest : 0 ≤ ∑' m : ℕ, (-1 : ℝ) ^ k * iteratedDeriv k (tailRatioL (m + 1)) L :=
    tsum_nonneg fun m ↦ (hterm_pos (m + 1)).le
  linarith [hterm_pos 0]

/-- For $0 \le k \le 5$, $|\varepsilon_L^{(k)}(L)|$ is antitone on $\{L \mid \pi e^L > 11/2\}$. -/
theorem antitoneOn_abs_iteratedDeriv_tailEpsL {k : ℕ} (hk : k ≤ 5) :
    AntitoneOn (fun L ↦ |iteratedDeriv k tailEpsL L|) {L : ℝ | 11 / 2 < Real.pi * Real.exp L} := by
  have heq : EqOn (fun L ↦ |iteratedDeriv k tailEpsL L|)
      (fun L ↦ (-1 : ℝ) ^ k * iteratedDeriv k tailEpsL L) tailRay := fun L hL ↦ by
    have hpos := alternating_sign_iteratedDeriv_tailEpsL (k := k) (by omega) hL
    have habs : |(-1 : ℝ) ^ k * iteratedDeriv k tailEpsL L| = |iteratedDeriv k tailEpsL L| := by
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    dsimp only; rw [← habs, abs_of_pos hpos]
  have hsub : tailRay ⊆ epsDomain := fun _ hL ↦ by
    change 11 / 2 < _ at hL; change 3 / 2 < _; linarith
  have hcd_k := contDiffOn_iteratedDeriv_of_isOpen contDiffOn_tailEpsL_of_gt isOpen_epsDomain k
  have hcd : ContDiffOn ℝ ⊤ (fun L ↦ (-1 : ℝ) ^ k * iteratedDeriv k tailEpsL L) tailRay :=
    contDiffOn_const.mul (hcd_k.mono hsub)
  have hconv : Convex ℝ tailRay := by rw [tailRay_eq_Ioi]; exact convex_Ioi _
  have hanti : AntitoneOn (fun L ↦ (-1 : ℝ) ^ k * iteratedDeriv k tailEpsL L) tailRay := by
    refine antitoneOn_of_deriv_nonpos hconv hcd.continuousOn
      ((hcd.differentiableOn (by simp)).mono interior_subset) fun L hL ↦ ?_
    have hL' : L ∈ tailRay := interior_subset hL
    have hd_at : DifferentiableAt ℝ (iteratedDeriv k tailEpsL) L :=
      ((hcd_k.mono hsub).differentiableOn (by simp)).differentiableAt (isOpen_tailRay.mem_nhds hL')
    rw [(hd_at.hasDerivAt.const_mul ((-1 : ℝ) ^ k)).deriv, ← iteratedDeriv_succ]
    have hnext := alternating_sign_iteratedDeriv_tailEpsL (k := k + 1) (by omega) hL'
    rw [pow_succ] at hnext; linarith
  intro L1 h1 L2 h2 h12
  rw [heq h1, heq h2]
  exact hanti h1 h2 h12

end Papers.arxiv_2608_19160
