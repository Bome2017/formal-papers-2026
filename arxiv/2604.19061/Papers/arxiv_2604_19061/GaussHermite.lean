module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Three-Module SC-VAMP for LDPC-Coded Nonlinear Channels", arXiv:2604.19061 (v1),
   https://arxiv.org/abs/2604.19061v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.OrthogonalPolynomials.DiscreteOrthogonality

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Gauss--Hermite Quadrature Rule, Exactness, and $Q \to \infty$ Convergence

This module defines the $Q$-point physicists' Gauss--Hermite quadrature rule (`ghNode`, `ghWeight`)
for the Gaussian weight $\exp(-t^2)$ and establishes strict weight positivity (`ghWeight_pos`),
polynomial exactness up to degree $2Q - 1$ (`ghQuadrature_exact`), total weight normalization
(`sum_ghWeight_eq_sqrt_pi`), and convergence as $Q \to \infty$ for all continuous functions with
polynomial growth (`tendsto_ghQuadrature`), under standard Lean axioms.

## Main declarations

- `ghNode`, `ghNode_def`: roots of the physicists' Hermite polynomial $H_Q$.
- `ghWeight`, `ghWeight_def`: Christoffel quadrature weights for
  $\int_{\mathbb{R}} (\cdot) e^{-t^2}\,dt$.
- `ghWeight_pos`: strict positivity `0 < ghWeight Q q`.
- `ghQuadrature_exact`: exactness for all real polynomials of degree `< 2 * Q`.
- `sum_ghWeight_eq_sqrt_pi`: total weight identity $\sum_q w_{Q,q} = \sqrt{\pi}$ for `0 < Q`.
- `tendsto_ghQuadrature`: convergence
  $\sum_q w_{Q,q} g(t_{Q,q}) \to \int_{\mathbb{R}} g(t) e^{-t^2}\,dt$ as $Q \to \infty$ for any
  continuous $g : \mathbb{R} \to \mathbb{R}$ with polynomial growth.

## Source correspondence

From `main.tex` (`arXiv:2604.19061v1`):
- Section III-B2 and Section IV-B (`\label{sec:exp_tanh}`, line 429):
  Gauss--Hermite quadrature evaluation of the 1D nonlinear likelihood integrals in Module A.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Polynomial
open scoped BigOperators Real Topology

namespace Papers.arxiv_2604_19061

/-- The `q`-th node of the `Q`-point physicists' Gauss--Hermite quadrature rule (zeros of $H_Q$). -/
noncomputable def ghNode (Q : ℕ) (q : Fin Q) : ℝ :=
  Polynomial.hermiteZero Q q

/-- Unfolding equation for `ghNode`. -/
@[grind =]
theorem ghNode_def (Q : ℕ) (q : Fin Q) :
    ghNode Q q = Polynomial.hermiteZero Q q :=
  rfl

/-- The `q`-th Christoffel weight of the `Q`-point physicists' Gauss--Hermite quadrature rule for
the weight $\exp(-t^2)$. -/
noncomputable def ghWeight (Q : ℕ) (q : Fin Q) : ℝ :=
  Polynomial.christoffelNumber
    Polynomial.hermiteIntegralLinearMap (Polynomial.hermiteZero Q) q

/-- Unfolding equation for `ghWeight`. -/
@[grind =]
theorem ghWeight_def (Q : ℕ) (q : Fin Q) :
    ghWeight Q q =
      Polynomial.christoffelNumber
        Polynomial.hermiteIntegralLinearMap (Polynomial.hermiteZero Q) q :=
  rfl

private lemma exists_sum_C_mul_physicistsHermiteR_of_degree_lt {N : ℕ} :
    ∀ {p : ℝ[X]}, p.degree < N →
      ∃ α : ℕ → ℝ, p = ∑ k ∈ Finset.range N,
        Polynomial.C (α k) * Polynomial.physicistsHermiteR k := by
  induction N with
  | zero =>
    intro p hp
    refine ⟨fun _ ↦ 0, ?_⟩
    by_contra hne
    rw [Finset.sum_range_zero] at hne
    rw [Polynomial.degree_eq_natDegree hne] at hp
    exact Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp hp)
  | succ m ih =>
    intro p hp
    have hPm : (Polynomial.physicistsHermiteR m).degree = m :=
      Polynomial.degree_physicistsHermiteR m
    have hPm_ne : Polynomial.physicistsHermiteR m ≠ 0 :=
      Polynomial.physicistsHermiteR_ne_zero m
    let c : ℝ := p.coeff m / (Polynomial.physicistsHermiteR m).leadingCoeff
    let g : ℝ[X] := p - Polynomial.C c * Polynomial.physicistsHermiteR m
    have hg_deg : g.degree < m := by
      by_contra hge
      push Not at hge
      have hg0 : g ≠ 0 :=
        Polynomial.degree_ne_bot.mp (ne_of_gt ((WithBot.bot_lt_coe m).trans_le hge))
      have hk : m ≤ g.natDegree := by
        rw [Polynomial.degree_eq_natDegree hg0] at hge
        exact_mod_cast hge
      refine Polynomial.leadingCoeff_ne_zero.mpr hg0 ?_
      rw [Polynomial.leadingCoeff]
      rcases eq_or_lt_of_le hk with heq | hgt
      · dsimp only [g, c]
        rw [← heq, Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          show (Polynomial.physicistsHermiteR m).coeff m =
              (Polynomial.physicistsHermiteR m).leadingCoeff by
            rw [Polynomial.leadingCoeff, Polynomial.natDegree_eq_of_degree_eq_some hPm],
          div_mul_cancel₀ _ (Polynomial.leadingCoeff_ne_zero.mpr hPm_ne), sub_self]
      · dsimp only [g]
        rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul,
          Polynomial.coeff_eq_zero_of_degree_lt (hp.trans_le (by exact_mod_cast hgt)),
          Polynomial.coeff_eq_zero_of_degree_lt (by rw [hPm]; exact_mod_cast hgt),
          mul_zero, sub_zero]
    obtain ⟨α, hα⟩ := ih hg_deg
    refine ⟨fun k ↦ if k < m then α k else c, ?_⟩
    rw [Finset.sum_range_succ]
    dsimp only
    rw [ite_eq_right (lt_irrefl m),
      show ∑ k ∈ Finset.range m, Polynomial.C (if k < m then α k else c) *
          Polynomial.physicistsHermiteR k = g by
        rw [hα]
        exact Finset.sum_congr rfl fun k hk ↦ by rw [ite_eq_left (Finset.mem_range.mp hk)]]
    exact (sub_add_cancel p (Polynomial.C c * Polynomial.physicistsHermiteR m)).symm

private lemma physicistsHermiteR_eq_C_mul_nodal (Q : ℕ) :
    Polynomial.physicistsHermiteR Q =
      Polynomial.C ((2 : ℝ) ^ Q) * Lagrange.nodal Finset.univ (Polynomial.hermiteZero Q) := by
  have hsplits := (Polynomial.splits_physicistsHermiteR Q).eq_prod_roots
  have hnodup := Polynomial.nodup_roots_physicistsHermiteR Q
  have hinj := (Polynomial.strictMono_hermiteZero Q).injective
  have hset : (Polynomial.physicistsHermiteR Q).roots.toFinset =
      Finset.univ.image (Polynomial.hermiteZero Q) := by
    ext x
    simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and,
      Polynomial.mem_roots_physicistsHermiteR_iff_exists_hermiteZero, eq_comm]
  rw [Polynomial.leadingCoeff_physicistsHermiteR] at hsplits
  have hprod_eq : (Multiset.map (fun x ↦ Polynomial.X - Polynomial.C x)
      (Polynomial.physicistsHermiteR Q).roots).prod =
      Lagrange.nodal Finset.univ (Polynomial.hermiteZero Q) := by
    rw [← Multiset.dedup_eq_self.mpr hnodup]
    change ((Polynomial.physicistsHermiteR Q).roots.toFinset.val.map
      (fun x ↦ Polynomial.X - Polynomial.C x)).prod = _
    rw [← Finset.prod_eq_multiset_prod, hset,
      Finset.prod_image (fun i _ j _ hij ↦ hinj hij)]
    rfl
  rw [hsplits, hprod_eq]

private lemma hermiteIntegralLinearMap_mul_eq_zero {Q : ℕ} {P : ℝ[X]} (hP : P.degree < Q) :
    Polynomial.hermiteIntegralLinearMap (Polynomial.physicistsHermiteR Q * P) = 0 := by
  obtain ⟨α, rfl⟩ := exists_sum_C_mul_physicistsHermiteR_of_degree_lt hP
  rw [Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun k hk ↦ ?_
  have hkQ : Q ≠ k := (Finset.mem_range.mp hk).ne'
  rw [show Polynomial.physicistsHermiteR Q *
        (Polynomial.C (α k) * Polynomial.physicistsHermiteR k) =
      α k • (Polynomial.physicistsHermiteR Q * Polynomial.physicistsHermiteR k) by
    rw [Polynomial.smul_eq_C_mul]; ring, map_smul, smul_eq_mul,
    Polynomial.hermiteIntegralLinearMap_apply]
  simp_rw [Polynomial.eval_mul]
  rw [Polynomial.integral_physicistsHermiteR_mul_exp_neg_sq Q k, ite_eq_right hkQ, mul_zero]

private lemma hermiteIntegralLinearMap_sq_pos {q : ℝ[X]} (hq : q ≠ 0) :
    0 < Polynomial.hermiteIntegralLinearMap (q ^ 2) := by
  rw [Polynomial.hermiteIntegralLinearMap_apply]
  have hint : Integrable (fun x : ℝ ↦ (q ^ 2).eval x * Real.exp (-x ^ 2)) :=
    Polynomial.integrable_eval_mul_exp_neg_sq (q ^ 2)
  have hnn : ∀ x : ℝ, 0 ≤ (q ^ 2).eval x * Real.exp (-x ^ 2) := fun x ↦ by
    rw [Polynomial.eval_pow]
    exact mul_nonneg (sq_nonneg _) (Real.exp_pos _).le
  rw [integral_pos_iff_support_of_nonneg hnn hint]
  have hx0 : ∃ x₀ : ℝ, q.eval x₀ ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hq (Polynomial.funext fun x ↦ by simpa using hall x)
  obtain ⟨x₀, hx₀⟩ := hx0
  have hopen : IsOpen {x : ℝ | 0 < (q ^ 2).eval x * Real.exp (-x ^ 2)} :=
    isOpen_lt continuous_const ((q ^ 2).continuous.mul (Real.continuous_exp.comp
      (continuous_pow 2).neg))
  have hmem : x₀ ∈ {x : ℝ | 0 < (q ^ 2).eval x * Real.exp (-x ^ 2)} := by
    rw [Set.mem_ofPred_eq, Polynomial.eval_pow]
    exact mul_pos (sq_pos_of_ne_zero hx₀) (Real.exp_pos _)
  have hsub : {x : ℝ | 0 < (q ^ 2).eval x * Real.exp (-x ^ 2)} ⊆
      Function.support (fun x : ℝ ↦ (q ^ 2).eval x * Real.exp (-x ^ 2)) :=
    fun x hx ↦ hx.ne'
  exact lt_of_lt_of_le (hopen.measure_pos volume ⟨x₀, hmem⟩) (measure_mono hsub)

/-- **Strict positivity of Gauss--Hermite quadrature weights**: `0 < ghWeight Q q` for all `Q` and
`q : Fin Q`. -/
theorem ghWeight_pos (Q : ℕ) (q : Fin Q) : 0 < ghWeight Q q := by
  rw [ghWeight_def]
  exact Polynomial.christoffelNumber_pos (pow_ne_zero Q two_ne_zero)
    (Polynomial.strictMono_hermiteZero Q).injective (physicistsHermiteR_eq_C_mul_nodal Q)
    (fun _ hP ↦ hermiteIntegralLinearMap_mul_eq_zero hP)
    (fun _ hq ↦ hermiteIntegralLinearMap_sq_pos hq) q

/-- **Gauss--Hermite polynomial exactness**: for every polynomial `p : ℝ[X]` of degree `< 2 * Q`,
`∑ q : Fin Q, ghWeight Q q * p.eval (ghNode Q q) = ∫ t : ℝ, p.eval t * Real.exp (-t ^ 2)`. -/
theorem ghQuadrature_exact {Q : ℕ} {p : ℝ[X]} (hp : p.degree < 2 * Q) :
    ∑ q : Fin Q, ghWeight Q q * p.eval (ghNode Q q) =
      ∫ t : ℝ, p.eval t * Real.exp (-t ^ 2) := by
  have hex := Polynomial.quadrature_exact_of_degree_lt_two_mul
    (I := Polynomial.hermiteIntegralLinearMap) (pow_ne_zero Q two_ne_zero)
    (Polynomial.strictMono_hermiteZero Q).injective (physicistsHermiteR_eq_C_mul_nodal Q)
    (fun _ hP ↦ hermiteIntegralLinearMap_mul_eq_zero hP) hp
  rw [Polynomial.hermiteIntegralLinearMap_apply] at hex
  exact hex.symm

/-- For `0 < Q`, the Gauss--Hermite quadrature weights sum to $\sqrt{\pi}$. -/
theorem sum_ghWeight_eq_sqrt_pi {Q : ℕ} (hQ : 0 < Q) :
    ∑ q : Fin Q, ghWeight Q q = Real.sqrt Real.pi := by
  have hp : (1 : ℝ[X]).degree < 2 * Q := by
    rw [Polynomial.degree_one]
    exact_mod_cast Nat.mul_pos two_pos hQ
  have hex := ghQuadrature_exact hp
  simp only [Polynomial.eval_one, mul_one, one_mul] at hex
  rw [hex]
  simpa using integral_gaussian (1 : ℝ)

private lemma integrable_of_continuous_poly_growth {g : ℝ → ℝ} (hg : Continuous g)
    (C : ℝ) (k : ℕ) (hbdd : ∀ t : ℝ, |g t| ≤ C * (1 + t ^ (2 * k))) :
    Integrable (fun t : ℝ ↦ g t * Real.exp (-t ^ 2)) := by
  have hpoly : Integrable (fun t : ℝ ↦
      ((Polynomial.C C * (1 + Polynomial.X ^ (2 * k))) : ℝ[X]).eval t * Real.exp (-t ^ 2)) :=
    Polynomial.integrable_eval_mul_exp_neg_sq _
  refine hpoly.mono' (hg.measurable.mul
    (Real.continuous_exp.comp (continuous_pow 2).neg).measurable).aestronglyMeasurable
    (ae_of_all volume fun t ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_pow,
    Polynomial.eval_X]
  exact mul_le_mul_of_nonneg_right (hbdd t) (Real.exp_pos _).le

private lemma ghQuadrature_diff_le_of_poly_bound {Q : ℕ} {f₁ f₂ : ℝ → ℝ} {P : ℝ[X]}
    (hf₁ : Integrable (fun t : ℝ ↦ f₁ t * Real.exp (-t ^ 2)))
    (hf₂ : Integrable (fun t : ℝ ↦ f₂ t * Real.exp (-t ^ 2)))
    (hPdeg : P.degree < 2 * Q) (hbound : ∀ t : ℝ, |f₁ t - f₂ t| ≤ P.eval t) :
    |(∑ q : Fin Q, ghWeight Q q * f₁ (ghNode Q q) - ∫ t : ℝ, f₁ t * Real.exp (-t ^ 2)) -
      (∑ q : Fin Q, ghWeight Q q * f₂ (ghNode Q q) - ∫ t : ℝ, f₂ t * Real.exp (-t ^ 2))| ≤
      2 * ∫ t : ℝ, P.eval t * Real.exp (-t ^ 2) := by
  have hsum_eq : (∑ q : Fin Q, ghWeight Q q * f₁ (ghNode Q q) -
        ∫ t : ℝ, f₁ t * Real.exp (-t ^ 2)) -
      (∑ q : Fin Q, ghWeight Q q * f₂ (ghNode Q q) - ∫ t : ℝ, f₂ t * Real.exp (-t ^ 2)) =
      (∑ q : Fin Q, ghWeight Q q * (f₁ (ghNode Q q) - f₂ (ghNode Q q))) -
        ∫ t : ℝ, (f₁ t - f₂ t) * Real.exp (-t ^ 2) := by
    have hs : (∑ q : Fin Q, ghWeight Q q * f₁ (ghNode Q q)) -
        (∑ q : Fin Q, ghWeight Q q * f₂ (ghNode Q q)) =
        ∑ q : Fin Q, ghWeight Q q * (f₁ (ghNode Q q) - f₂ (ghNode Q q)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      ring
    have hi : (∫ t : ℝ, f₁ t * Real.exp (-t ^ 2)) - (∫ t : ℝ, f₂ t * Real.exp (-t ^ 2)) =
        ∫ t : ℝ, (f₁ t - f₂ t) * Real.exp (-t ^ 2) := by
      rw [← integral_sub hf₁ hf₂]
      refine integral_congr_ae (ae_of_all volume fun t ↦ ?_)
      exact sub_mul (f₁ t) (f₂ t) (Real.exp (-t ^ 2)) |>.symm
    rw [← hs, ← hi]
    ring
  have hq_le : |∑ q : Fin Q, ghWeight Q q * (f₁ (ghNode Q q) - f₂ (ghNode Q q))| ≤
      ∫ t : ℝ, P.eval t * Real.exp (-t ^ 2) := by
    calc |∑ q : Fin Q, ghWeight Q q * (f₁ (ghNode Q q) - f₂ (ghNode Q q))|
        ≤ ∑ q : Fin Q, |ghWeight Q q * (f₁ (ghNode Q q) - f₂ (ghNode Q q))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ q : Fin Q, ghWeight Q q * |f₁ (ghNode Q q) - f₂ (ghNode Q q)| :=
          Finset.sum_congr rfl fun q _ ↦ by
            rw [abs_mul, abs_of_pos (ghWeight_pos Q q)]
      _ ≤ ∑ q : Fin Q, ghWeight Q q * P.eval (ghNode Q q) :=
          Finset.sum_le_sum fun q _ ↦
            mul_le_mul_of_nonneg_left (hbound (ghNode Q q)) (ghWeight_pos Q q).le
      _ = ∫ t : ℝ, P.eval t * Real.exp (-t ^ 2) := ghQuadrature_exact hPdeg
  have hi_le : |∫ t : ℝ, (f₁ t - f₂ t) * Real.exp (-t ^ 2)| ≤
      ∫ t : ℝ, P.eval t * Real.exp (-t ^ 2) := by
    have hsub_int : Integrable (fun t : ℝ ↦ (f₁ t - f₂ t) * Real.exp (-t ^ 2)) := by
      refine (hf₁.sub hf₂).congr (ae_of_all volume fun t ↦ ?_)
      exact sub_mul (f₁ t) (f₂ t) (Real.exp (-t ^ 2)) |>.symm
    calc |∫ t : ℝ, (f₁ t - f₂ t) * Real.exp (-t ^ 2)|
        ≤ ∫ t : ℝ, |(f₁ t - f₂ t) * Real.exp (-t ^ 2)| := abs_integral_le_integral_abs
      _ = ∫ t : ℝ, |f₁ t - f₂ t| * Real.exp (-t ^ 2) :=
          integral_congr_ae (ae_of_all volume fun t ↦ by
            dsimp only
            rw [abs_mul, abs_of_pos (Real.exp_pos _)])
      _ ≤ ∫ t : ℝ, P.eval t * Real.exp (-t ^ 2) :=
          integral_mono (hsub_int.abs.congr (ae_of_all volume fun t ↦ by
            dsimp only
            rw [abs_mul, abs_of_pos (Real.exp_pos _)]))
            (Polynomial.integrable_eval_mul_exp_neg_sq P)
            (fun t ↦ mul_le_mul_of_nonneg_right (hbound t) (Real.exp_pos _).le)
  rw [hsum_eq]
  exact (abs_sub _ _).trans (by linarith)

private lemma complex_exp_I_mul_taylor_bound_nonneg (n : ℕ) :
    ∀ {x : ℝ}, 0 ≤ x →
      ‖Complex.exp (Complex.I * x) -
        ∑ k ∈ Finset.range n, (Complex.I * x) ^ k / (k.factorial : ℂ)‖ ≤
          x ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero =>
    intro x _
    rw [Finset.sum_range_zero, sub_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_comm Complex.I]
    exact (Complex.norm_exp_ofReal_mul_I x).le
  | succ n ih =>
    intro x hx
    let R : ℕ → ℝ → ℂ := fun m y ↦
      Complex.exp (Complex.I * y) - ∑ k ∈ Finset.range m, (Complex.I * y) ^ k / (k.factorial : ℂ)
    have hderiv : ∀ y : ℝ, HasDerivAt (R (n + 1)) (Complex.I * R n y) y := by
      intro y
      have hexp : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * t))
          (Complex.exp (Complex.I * y) * Complex.I) y := by
        simpa [Function.comp_def, mul_one] using
          (Complex.hasDerivAt_exp (Complex.I * y)).comp y
            ((Complex.ofRealCLM.hasDerivAt).const_mul Complex.I)
      have hterm : ∀ k : ℕ, HasDerivAt
          (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ))
          (Complex.I * ((Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ))) y := by
        intro k
        have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (t : ℂ)) Complex.I y := by
          simpa [mul_one] using (Complex.ofRealCLM.hasDerivAt (x := y)).const_mul Complex.I
        have hbase : HasDerivAt (fun t : ℝ ↦ (Complex.I * (t : ℂ)) ^ (k + 1))
            (((k + 1 : ℕ) : ℂ) * (Complex.I * y) ^ k * Complex.I) y := by
          convert hlin.pow (k + 1) using 2
          simp
        refine (hbase.div_const ((k + 1).factorial : ℂ)).congr_deriv ?_
        rw [Nat.factorial_succ, Nat.cast_mul]
        have hk0 : ((k + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        field_simp [hk0]
      have hsum : HasDerivAt (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          (Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ))
          (Complex.I * ∑ k ∈ Finset.range n, (Complex.I * (y : ℂ)) ^ k / (k.factorial : ℂ)) y := by
        have hsum' : (fun t : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
            (Complex.I * (t : ℂ)) ^ k / (k.factorial : ℂ)) =
            fun t : ℝ ↦ (1 : ℂ) + ∑ k ∈ Finset.range n,
              (Complex.I * (t : ℂ)) ^ (k + 1) / ((k + 1).factorial : ℂ) := by
          ext t
          rw [Finset.sum_range_succ']
          simp [add_comm]
        rw [hsum', Finset.mul_sum]
        exact ((HasDerivAt.sum fun k _ ↦ hterm k).const_add (1 : ℂ)).congr_of_eventuallyEq
          (Eventually.of_forall fun t ↦ by simp)
      refine (hexp.sub hsum).congr_deriv ?_
      dsimp only [R]
      ring
    have hR0 : R (n + 1) 0 = 0 := by
      dsimp only [R]
      rw [Finset.sum_range_succ']
      simp
    have hcont : Continuous (fun y : ℝ ↦ Complex.I * R n y) := by
      dsimp only [R]
      fun_prop
    have hint_eq : ∫ y in (0 : ℝ)..x, Complex.I * R n y = R (n + 1) x := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hderiv y)
        (hcont.intervalIntegrable 0 x), hR0, sub_zero]
    have hle : ∫ y in (0 : ℝ)..x, ‖Complex.I * R n y‖ ≤
        ∫ y in (0 : ℝ)..x, y ^ n / (n.factorial : ℝ) := by
      refine intervalIntegral.integral_mono_on hx (hcont.norm.intervalIntegrable 0 x)
        (((continuous_pow n).div_const _).intervalIntegrable 0 x) fun y hy ↦ ?_
      rw [norm_mul, Complex.norm_I, one_mul]
      exact ih hy.1
    have hpow_int : ∫ y in (0 : ℝ)..x, y ^ n / (n.factorial : ℝ) =
        x ^ (n + 1) / ((n + 1).factorial : ℝ) := by
      rw [intervalIntegral.integral_div, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
        Nat.factorial_succ, Nat.cast_mul]
      have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hn0, hn1]
    change ‖R (n + 1) x‖ ≤ x ^ (n + 1) / ((n + 1).factorial : ℝ)
    rw [← hint_eq, ← hpow_int]
    exact (intervalIntegral.norm_integral_le_integral_norm hx).trans hle

private lemma complex_exp_I_mul_taylor_bound (n : ℕ) (x : ℝ) :
    ‖Complex.exp (Complex.I * x) -
      ∑ k ∈ Finset.range n, (Complex.I * x) ^ k / (k.factorial : ℂ)‖ ≤
        |x| ^ n / (n.factorial : ℝ) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    exact complex_exp_I_mul_taylor_bound_nonneg n hx
  · rw [abs_of_nonpos hx]
    have hbase : star (Complex.I * (x : ℂ)) = Complex.I * ((-x : ℝ) : ℂ) := by
      change starRingEnd ℂ (Complex.I * (x : ℂ)) = _
      rw [map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.ofReal_neg]
      ring
    have hstar : star (Complex.exp (Complex.I * x) -
        ∑ k ∈ Finset.range n, (Complex.I * x) ^ k / (k.factorial : ℂ)) =
        Complex.exp (Complex.I * (-x : ℝ)) -
          ∑ k ∈ Finset.range n, (Complex.I * (-x : ℝ)) ^ k / (k.factorial : ℂ) := by
      simp only [star_sub, star_sum, star_div₀, star_pow, star_natCast, hbase]
      congr 1
      change starRingEnd ℂ (Complex.exp (Complex.I * (x : ℂ))) = _
      rw [← Complex.exp_conj]
      exact congrArg Complex.exp hbase
    rw [← norm_star, hstar]
    exact complex_exp_I_mul_taylor_bound_nonneg n (neg_nonneg.mpr hx)

private lemma even_moment_integral_le (n : ℕ) :
    ∫ t : ℝ, t ^ (2 * n) * Real.exp (-t ^ 2) ≤
      ((2 * n).factorial : ℝ) / (n.factorial : ℝ) * Real.sqrt Real.pi := by
  induction n with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul, Nat.factorial_zero, Nat.cast_one, div_one]
    simpa using (integral_gaussian (1 : ℝ)).le
  | succ n ih =>
    have hderiv : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ u ^ (2 * n + 1) * Real.exp (-u ^ 2))
        ((2 * (n : ℝ) + 1) * t ^ (2 * n) * Real.exp (-t ^ 2) -
          2 * t ^ (2 * (n + 1)) * Real.exp (-t ^ 2)) t := by
      intro t
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ (2 * n + 1))
          (((2 * n + 1 : ℕ) : ℝ) * t ^ (2 * n)) t := by
        simpa using hasDerivAt_pow (2 * n + 1) t
      have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u ^ 2))
          (Real.exp (-t ^ 2) * -(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).neg.exp
      refine (h1.mul h2).congr_deriv ?_
      push_cast
      have hp : t ^ (2 * n + 1) * t = t ^ (2 * (n + 1)) := by ring
      linear_combination -2 * Real.exp (-t ^ 2) * hp
    have ht1 : Integrable (fun t : ℝ ↦
        (2 * (n : ℝ) + 1) * t ^ (2 * n) * Real.exp (-t ^ 2)) := by
      simpa [mul_assoc] using
        (Polynomial.integrable_eval_mul_exp_neg_sq (Polynomial.X ^ (2 * n))).const_mul
          (2 * (n : ℝ) + 1)
    have ht2 : Integrable (fun t : ℝ ↦ 2 * t ^ (2 * (n + 1)) * Real.exp (-t ^ 2)) := by
      simpa [mul_assoc] using
        (Polynomial.integrable_eval_mul_exp_neg_sq (Polynomial.X ^ (2 * (n + 1)))).const_mul 2
    have hf : Integrable (fun t : ℝ ↦ t ^ (2 * n + 1) * Real.exp (-t ^ 2)) := by
      simpa using Polynomial.integrable_eval_mul_exp_neg_sq (Polynomial.X ^ (2 * n + 1))
    have hzero := integral_eq_zero_of_hasDerivAt_of_integrable hderiv (ht1.sub ht2) hf
    rw [integral_sub ht1 ht2] at hzero
    have hrec : ∫ t : ℝ, t ^ (2 * (n + 1)) * Real.exp (-t ^ 2) =
        ((2 * (n : ℝ) + 1) / 2) * ∫ t : ℝ, t ^ (2 * n) * Real.exp (-t ^ 2) := by
      have h1 : ∫ t : ℝ, (2 * (n : ℝ) + 1) * t ^ (2 * n) * Real.exp (-t ^ 2) =
          (2 * (n : ℝ) + 1) * ∫ t : ℝ, t ^ (2 * n) * Real.exp (-t ^ 2) := by
        simp_rw [mul_assoc]
        exact integral_const_mul _ _
      have h2 : ∫ t : ℝ, 2 * t ^ (2 * (n + 1)) * Real.exp (-t ^ 2) =
          2 * ∫ t : ℝ, t ^ (2 * (n + 1)) * Real.exp (-t ^ 2) := by
        simp_rw [mul_assoc]
        exact integral_const_mul _ _
      rw [h1, h2] at hzero
      linarith
    rw [hrec]
    have hnn : 0 ≤ ∫ t : ℝ, t ^ (2 * n) * Real.exp (-t ^ 2) :=
      integral_nonneg fun t ↦ mul_nonneg (Even.pow_nonneg (even_two_mul n) t) (Real.exp_pos _).le
    have hstep1 : ((2 * (n : ℝ) + 1) / 2) * ∫ t : ℝ, t ^ (2 * n) * Real.exp (-t ^ 2) ≤
        ((2 * (n : ℝ) + 1) / 2) *
          (((2 * n).factorial : ℝ) / (n.factorial : ℝ) * Real.sqrt Real.pi) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    refine hstep1.trans ?_
    have hfac_eq : ((2 * (n + 1)).factorial : ℝ) / ((n + 1).factorial : ℝ) =
        2 * (2 * (n : ℝ) + 1) * (((2 * n).factorial : ℝ) / (n.factorial : ℝ)) := by
      rw [show 2 * (n + 1) = (2 * n + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ,
        Nat.factorial_succ]
      push_cast
      have hn0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp [hn0, hn1]
      ring
    rw [hfac_eq]
    have hcoef : (2 * (n : ℝ) + 1) / 2 ≤ 2 * (2 * (n : ℝ) + 1) := by linarith
    have htail_nn : 0 ≤ ((2 * n).factorial : ℝ) / (n.factorial : ℝ) * Real.sqrt Real.pi := by
      positivity
    nlinarith

private lemma nat_two_mul_add_two_mul_le (N : ℕ) :
    ((2 * N + 2 : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ) ≤ 4 ^ (N + 1) := by
  have h1 : N + 1 ≤ 2 ^ N := Nat.lt_two_pow_self
  have h2 : (2 * N + 2 : ℕ) ≤ 2 ^ (N + 1) := by
    rw [pow_succ']
    omega
  have h3 : (2 * N + 1 : ℕ) ≤ 2 ^ (N + 1) := by omega
  have h4 : (2 * N + 2 : ℕ) * (2 * N + 1 : ℕ) ≤ 4 ^ (N + 1) := by
    calc (2 * N + 2 : ℕ) * (2 * N + 1 : ℕ)
        ≤ 2 ^ (N + 1) * 2 ^ (N + 1) := Nat.mul_le_mul h2 h3
      _ = 4 ^ (N + 1) := by rw [← Nat.mul_pow]
  exact_mod_cast h4

private lemma tendsto_ghQuadrature_trig_aux (ξ : ℝ) :
    Tendsto (fun Q : ℕ ↦ ∑ q : Fin Q, ghWeight Q q * Real.cos (ξ * ghNode Q q))
      atTop (nhds (∫ t : ℝ, Real.cos (ξ * t) * Real.exp (-t ^ 2))) ∧
    Tendsto (fun Q : ℕ ↦ ∑ q : Fin Q, ghWeight Q q * Real.sin (ξ * ghNode Q q))
      atTop (nhds (∫ t : ℝ, Real.sin (ξ * t) * Real.exp (-t ^ 2))) := by
  have hcos_int : Integrable (fun t : ℝ ↦ Real.cos (ξ * t) * Real.exp (-t ^ 2)) :=
    integrable_of_continuous_poly_growth
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
      1 0 fun t ↦ (Real.abs_cos_le_one (ξ * t)).trans (le_mul_of_one_le_right zero_le_one (by simp))
  have hsin_int : Integrable (fun t : ℝ ↦ Real.sin (ξ * t) * Real.exp (-t ^ 2)) :=
    integrable_of_continuous_poly_growth
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))
      1 0 fun t ↦ (Real.abs_sin_le_one (ξ * t)).trans (le_mul_of_one_le_right zero_le_one (by simp))
  let Pcos : ℕ → ℝ[X] := fun N ↦ ∑ k ∈ Finset.range (2 * N + 1),
    Polynomial.C (((Complex.I ^ k).re / (k.factorial : ℝ)) * ξ ^ k) * Polynomial.X ^ k
  let Psin : ℕ → ℝ[X] := fun N ↦ ∑ k ∈ Finset.range (2 * N + 1),
    Polynomial.C (((Complex.I ^ k).im / (k.factorial : ℝ)) * ξ ^ k) * Polynomial.X ^ k
  have hwb_lt : ∀ a b : ℕ, a < 2 * b → (a : WithBot ℕ) < 2 * (b : WithBot ℕ) := fun a b hab ↦ by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul]
    exact Nat.cast_lt.mpr hab
  have hPcos_deg : ∀ N, (Pcos N).degree < 2 * (N + 1) := fun N ↦ by
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * (N + 1)))).mpr fun k hk ↦ ?_)
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact hwb_lt k (N + 1) (by have := Finset.mem_range.mp hk; omega)
  have hPsin_deg : ∀ N, (Psin N).degree < 2 * (N + 1) := fun N ↦ by
    refine (Polynomial.degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe (2 * (N + 1)))).mpr fun k hk ↦ ?_)
    refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
    exact hwb_lt k (N + 1) (by have := Finset.mem_range.mp hk; omega)
  have hrem_bound : ∀ t : ℝ, ∀ n : ℕ,
      |Real.cos (ξ * t) - (Pcos n).eval t| ≤
        (ξ ^ (2 * n) / ((2 * n).factorial : ℝ)) * t ^ (2 * n) +
        (ξ ^ (2 * (n + 1)) / ((2 * n).factorial : ℝ)) * t ^ (2 * (n + 1)) ∧
      |Real.sin (ξ * t) - (Psin n).eval t| ≤
        (ξ ^ (2 * n) / ((2 * n).factorial : ℝ)) * t ^ (2 * n) +
        (ξ ^ (2 * (n + 1)) / ((2 * n).factorial : ℝ)) * t ^ (2 * (n + 1)) := by
    intro t n
    have hterm_eq : ∀ k : ℕ, (Complex.I * ((ξ * t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ) =
        Complex.I ^ k * (((ξ ^ k * t ^ k / (k.factorial : ℝ) : ℝ) : ℂ)) := fun k ↦ by
      push_cast
      ring
    have hre_eval : (Pcos n).eval t =
        (∑ k ∈ Finset.range (2 * n + 1),
          (Complex.I * ((ξ * t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)).re := by
      rw [Polynomial.eval_finsetSum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hterm_eq k, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have him_eval : (Psin n).eval t =
        (∑ k ∈ Finset.range (2 * n + 1),
          (Complex.I * ((ξ * t : ℝ) : ℂ)) ^ k / (k.factorial : ℂ)).im := by
      rw [Polynomial.eval_finsetSum, Complex.im_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [hterm_eq k, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
      ring
    have hexp_re : Real.cos (ξ * t) = (Complex.exp (Complex.I * ((ξ * t : ℝ) : ℂ))).re := by
      rw [mul_comm Complex.I]
      exact (Complex.exp_ofReal_mul_I_re (ξ * t)).symm
    have hexp_im : Real.sin (ξ * t) = (Complex.exp (Complex.I * ((ξ * t : ℝ) : ℂ))).im := by
      rw [mul_comm Complex.I]
      exact (Complex.exp_ofReal_mul_I_im (ξ * t)).symm
    have hnorm := complex_exp_I_mul_taylor_bound (2 * n + 1) (ξ * t)
    have hpow_le : |ξ * t| ^ (2 * n + 1) ≤ (ξ * t) ^ (2 * n) + (ξ * t) ^ (2 * (n + 1)) := by
      rcases le_total |ξ * t| 1 with h1 | h1
      · calc |ξ * t| ^ (2 * n + 1) = |ξ * t| ^ (2 * n) * |ξ * t| := pow_succ _ _
          _ ≤ |ξ * t| ^ (2 * n) * 1 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg _) _)
          _ = (ξ * t) ^ (2 * n) := by rw [mul_one, pow_mul, sq_abs, ← pow_mul]
          _ ≤ (ξ * t) ^ (2 * n) + (ξ * t) ^ (2 * (n + 1)) :=
              le_add_of_nonneg_right (Even.pow_nonneg (even_two_mul _) _)
      · calc |ξ * t| ^ (2 * n + 1) = |ξ * t| ^ (2 * n + 1) * 1 := (mul_one _).symm
          _ ≤ |ξ * t| ^ (2 * n + 1) * |ξ * t| :=
              mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg _) _)
          _ = (ξ * t) ^ (2 * (n + 1)) := by
              rw [← pow_succ, show (2 * n + 1) + 1 = 2 * (n + 1) by ring, pow_mul, sq_abs,
                ← pow_mul]
          _ ≤ (ξ * t) ^ (2 * n) + (ξ * t) ^ (2 * (n + 1)) :=
              le_add_of_nonneg_left (Even.pow_nonneg (even_two_mul _) _)
    have hmaj : |ξ * t| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) ≤
        (ξ ^ (2 * n) / ((2 * n).factorial : ℝ)) * t ^ (2 * n) +
        (ξ ^ (2 * (n + 1)) / ((2 * n).factorial : ℝ)) * t ^ (2 * (n + 1)) := by
      have hfac_le : ((2 * n).factorial : ℝ) ≤ ((2 * n + 1).factorial : ℝ) := by
        exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * n))
      calc |ξ * t| ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)
          ≤ ((ξ * t) ^ (2 * n) + (ξ * t) ^ (2 * (n + 1))) / ((2 * n + 1).factorial : ℝ) :=
            div_le_div_of_nonneg_right hpow_le (Nat.cast_nonneg _)
        _ ≤ ((ξ * t) ^ (2 * n) + (ξ * t) ^ (2 * (n + 1))) / ((2 * n).factorial : ℝ) :=
            div_le_div_of_nonneg_left (add_nonneg (Even.pow_nonneg (even_two_mul _) _)
              (Even.pow_nonneg (even_two_mul _) _)) (Nat.cast_pos.mpr (Nat.factorial_pos _))
              hfac_le
        _ = (ξ ^ (2 * n) / ((2 * n).factorial : ℝ)) * t ^ (2 * n) +
            (ξ ^ (2 * (n + 1)) / ((2 * n).factorial : ℝ)) * t ^ (2 * (n + 1)) := by
            rw [mul_pow, mul_pow]
            ring
    refine ⟨?_, ?_⟩
    · rw [hexp_re, hre_eval, ← Complex.sub_re]
      exact (Complex.abs_re_le_norm _).trans (hnorm.trans hmaj)
    · rw [hexp_im, him_eval, ← Complex.sub_im]
      exact (Complex.abs_im_le_norm _).trans (hnorm.trans hmaj)
  let B : ℕ → ℝ := fun N ↦ 2 * Real.sqrt Real.pi *
    (ξ ^ (2 * N) / (N.factorial : ℝ) + (4 * ξ ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ))
  have hB_tendsto : Tendsto B atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ ↦ (ξ ^ 2) ^ N / (N.factorial : ℝ)) atTop (nhds 0) :=
      (Real.summable_pow_div_factorial (ξ ^ 2)).tendsto_atTop_zero
    have h2 : Tendsto (fun N : ℕ ↦ (4 * ξ ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ))
        atTop (nhds 0) :=
      (Real.summable_pow_div_factorial (4 * ξ ^ 2)).tendsto_atTop_zero.comp
        (tendsto_add_atTop_nat 1)
    rw [show (0 : ℝ) = 2 * Real.sqrt Real.pi * (0 + 0) by simp]
    change Tendsto (fun N : ℕ ↦ 2 * Real.sqrt Real.pi *
      (ξ ^ (2 * N) / (N.factorial : ℝ) + (4 * ξ ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ)))
      atTop (nhds (2 * Real.sqrt Real.pi * (0 + 0)))
    simp_rw [pow_mul]
    exact (h1.add h2).const_mul (2 * Real.sqrt Real.pi)
  have herr_le : ∀ N Q : ℕ, N + 2 ≤ Q →
      |∑ q : Fin Q, ghWeight Q q * Real.cos (ξ * ghNode Q q) -
        ∫ t : ℝ, Real.cos (ξ * t) * Real.exp (-t ^ 2)| ≤ B N ∧
      |∑ q : Fin Q, ghWeight Q q * Real.sin (ξ * ghNode Q q) -
        ∫ t : ℝ, Real.sin (ξ * t) * Real.exp (-t ^ 2)| ≤ B N := by
    intro N Q hNQ
    let E : ℝ[X] := Polynomial.C (ξ ^ (2 * N) / ((2 * N).factorial : ℝ)) * Polynomial.X ^ (2 * N) +
      Polynomial.C (ξ ^ (2 * (N + 1)) / ((2 * N).factorial : ℝ)) * Polynomial.X ^ (2 * (N + 1))
    have hEdeg : E.degree < 2 * Q := by
      refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
      · refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
        exact hwb_lt (2 * N) Q (by omega)
      · refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
        exact hwb_lt (2 * (N + 1)) Q (by omega)
    have hwb_le : ∀ a b : ℕ, a ≤ b → 2 * (a : WithBot ℕ) ≤ 2 * (b : WithBot ℕ) :=
      fun a b hab ↦ by
        have h2 : (2 : WithBot ℕ) = ((2 : ℕ) : WithBot ℕ) := rfl
        rw [h2, ← Nat.cast_mul, ← Nat.cast_mul]
        exact Nat.cast_le.mpr (Nat.mul_le_mul_left 2 hab)
    have hPcosQ : (Pcos N).degree < 2 * Q :=
      (hPcos_deg N).trans_le (hwb_le (N + 1) Q (by omega))
    have hPsinQ : (Psin N).degree < 2 * Q :=
      (hPsin_deg N).trans_le (hwb_le (N + 1) Q (by omega))
    have hE_int_le : 2 * ∫ t : ℝ, E.eval t * Real.exp (-t ^ 2) ≤ B N := by
      have hi1 := Polynomial.integrable_eval_mul_exp_neg_sq (Polynomial.X ^ (2 * N))
      have hi2 := Polynomial.integrable_eval_mul_exp_neg_sq (Polynomial.X ^ (2 * (N + 1)))
      simp_rw [Polynomial.eval_pow, Polynomial.eval_X] at hi1 hi2
      rw [show (fun t : ℝ ↦ E.eval t * Real.exp (-t ^ 2)) =
          fun t : ℝ ↦ (ξ ^ (2 * N) / ((2 * N).factorial : ℝ)) * (t ^ (2 * N) * Real.exp (-t ^ 2)) +
            (ξ ^ (2 * (N + 1)) / ((2 * N).factorial : ℝ)) *
              (t ^ (2 * (N + 1)) * Real.exp (-t ^ 2)) from by
          ext t
          dsimp only [E]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          ring,
        integral_add (hi1.const_mul _) (hi2.const_mul _), integral_const_mul, integral_const_mul]
      have hm1 : (ξ ^ (2 * N) / ((2 * N).factorial : ℝ)) *
          ∫ t : ℝ, t ^ (2 * N) * Real.exp (-t ^ 2) ≤
          Real.sqrt Real.pi * (ξ ^ (2 * N) / (N.factorial : ℝ)) := by
        have hc_nn : 0 ≤ ξ ^ (2 * N) / ((2 * N).factorial : ℝ) :=
          div_nonneg (Even.pow_nonneg (even_two_mul N) ξ) (Nat.cast_nonneg _)
        calc (ξ ^ (2 * N) / ((2 * N).factorial : ℝ)) * ∫ t : ℝ, t ^ (2 * N) * Real.exp (-t ^ 2)
            ≤ (ξ ^ (2 * N) / ((2 * N).factorial : ℝ)) *
                (((2 * N).factorial : ℝ) / (N.factorial : ℝ) * Real.sqrt Real.pi) :=
              mul_le_mul_of_nonneg_left (even_moment_integral_le N) hc_nn
          _ = Real.sqrt Real.pi * (ξ ^ (2 * N) / (N.factorial : ℝ)) := by
              have hfac0 : ((2 * N).factorial : ℝ) ≠ 0 :=
                Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
              field_simp [hfac0]
      have hm2 : (ξ ^ (2 * (N + 1)) / ((2 * N).factorial : ℝ)) *
          ∫ t : ℝ, t ^ (2 * (N + 1)) * Real.exp (-t ^ 2) ≤
          Real.sqrt Real.pi * ((4 * ξ ^ 2) ^ (N + 1) / ((N + 1).factorial : ℝ)) := by
        have hc_nn : 0 ≤ ξ ^ (2 * (N + 1)) / ((2 * N).factorial : ℝ) :=
          div_nonneg (Even.pow_nonneg (even_two_mul _) ξ) (Nat.cast_nonneg _)
        have hstep := mul_le_mul_of_nonneg_left (even_moment_integral_le (N + 1)) hc_nn
        have hfac_eq : ((2 * (N + 1)).factorial : ℝ) =
            ((2 * N + 2 : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ) * ((2 * N).factorial : ℝ) := by
          rw [show 2 * (N + 1) = (2 * N + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
          push_cast
          ring
        have hfac0 : ((2 * N).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hrew : (ξ ^ (2 * (N + 1)) / ((2 * N).factorial : ℝ)) *
            (((2 * (N + 1)).factorial : ℝ) / ((N + 1).factorial : ℝ) * Real.sqrt Real.pi) =
            Real.sqrt Real.pi *
              ((((2 * N + 2 : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ) * (ξ ^ 2) ^ (N + 1)) /
                ((N + 1).factorial : ℝ)) := by
          rw [hfac_eq, pow_mul]
          field_simp [hfac0]
        rw [hrew] at hstep
        refine hstep.trans ?_
        have h4 : ((2 * N + 2 : ℕ) : ℝ) * ((2 * N + 1 : ℕ) : ℝ) * (ξ ^ 2) ^ (N + 1) ≤
            (4 * ξ ^ 2) ^ (N + 1) := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right (nat_two_mul_add_two_mul_le N)
            (pow_nonneg (sq_nonneg ξ) _)
        gcongr
      dsimp only [B]
      linarith
    refine ⟨?_, ?_⟩
    · have hdiff := ghQuadrature_diff_le_of_poly_bound hcos_int
        (Polynomial.integrable_eval_mul_exp_neg_sq (Pcos N)) hEdeg fun t ↦ by
          dsimp only [E]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          exact (hrem_bound t N).1
      rw [ghQuadrature_exact hPcosQ, sub_self, sub_zero] at hdiff
      exact hdiff.trans hE_int_le
    · have hdiff := ghQuadrature_diff_le_of_poly_bound hsin_int
        (Polynomial.integrable_eval_mul_exp_neg_sq (Psin N)) hEdeg fun t ↦ by
          dsimp only [E]
          simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
            Polynomial.eval_pow, Polynomial.eval_X]
          exact (hrem_bound t N).2
      rw [ghQuadrature_exact hPsinQ, sub_self, sub_zero] at hdiff
      exact hdiff.trans hE_int_le
  have hB_nn : ∀ N : ℕ, 0 ≤ B N := fun N ↦
    mul_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _))
      (add_nonneg (div_nonneg (Even.pow_nonneg (even_two_mul N) ξ) (Nat.cast_nonneg _))
        (div_nonneg (pow_nonneg (by positivity) _) (Nat.cast_nonneg _)))
  refine ⟨Metric.tendsto_atTop.mpr fun ε hε ↦ ?_, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB_tendsto ε hε
    refine ⟨N + 2, fun Q hQ ↦ ?_⟩
    rw [Real.dist_eq]
    have hBN := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hB_nn N)] at hBN
    exact (herr_le N Q hQ).1.trans_lt hBN
  · obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hB_tendsto ε hε
    refine ⟨N + 2, fun Q hQ ↦ ?_⟩
    rw [Real.dist_eq]
    have hBN := hN N le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hB_nn N)] at hBN
    exact (herr_le N Q hQ).2.trans_lt hBN

private noncomputable def trigSpanSubalgebra (ξ : ℝ) : Subalgebra ℝ (ℝ → ℝ) where
  carrier := (Submodule.span ℝ (Set.range (fun m : ℕ ↦ fun t ↦ Real.cos (m * ξ * t)) ∪
    Set.range (fun m : ℕ ↦ fun t ↦ Real.sin (m * ξ * t))) : Set (ℝ → ℝ))
  mul_mem' := by
    intro f g hf hg
    change f ∈ Submodule.span ℝ _ at hf
    change g ∈ Submodule.span ℝ _ at hg
    induction hf using Submodule.span_induction with
    | mem u hu =>
      induction hg using Submodule.span_induction with
      | mem v hv =>
        have hcos_mem : ∀ k : ℕ, (fun t ↦ Real.cos (k * ξ * t)) ∈
            Submodule.span ℝ (Set.range (fun m : ℕ ↦ fun t ↦ Real.cos (m * ξ * t)) ∪
              Set.range (fun m : ℕ ↦ fun t ↦ Real.sin (m * ξ * t))) := fun k ↦
          Submodule.subset_span (Or.inl ⟨k, rfl⟩)
        have hsin_mem : ∀ k : ℕ, (fun t ↦ Real.sin (k * ξ * t)) ∈
            Submodule.span ℝ (Set.range (fun m : ℕ ↦ fun t ↦ Real.cos (m * ξ * t)) ∪
              Set.range (fun m : ℕ ↦ fun t ↦ Real.sin (m * ξ * t))) := fun k ↦
          Submodule.subset_span (Or.inr ⟨k, rfl⟩)
        have hcos_sub_mem : ∀ m n : ℕ, (fun t ↦ Real.cos ((m : ℝ) * ξ * t - (n : ℝ) * ξ * t)) ∈
            Submodule.span ℝ (Set.range (fun k : ℕ ↦ fun t ↦ Real.cos (k * ξ * t)) ∪
              Set.range (fun k : ℕ ↦ fun t ↦ Real.sin (k * ξ * t))) := by
          intro m n
          rcases le_total n m with hnm | hmn
          · convert hcos_mem (m - n) using 2 with t
            rw [Nat.cast_sub hnm]
            ring_nf
          · convert hcos_mem (n - m) using 2 with t
            rw [← Real.cos_neg, Nat.cast_sub hmn]
            ring_nf
        have hsin_sub_mem : ∀ m n : ℕ, (fun t ↦ Real.sin ((m : ℝ) * ξ * t - (n : ℝ) * ξ * t)) ∈
            Submodule.span ℝ (Set.range (fun k : ℕ ↦ fun t ↦ Real.cos (k * ξ * t)) ∪
              Set.range (fun k : ℕ ↦ fun t ↦ Real.sin (k * ξ * t))) := by
          intro m n
          rcases le_total n m with hnm | hmn
          · convert hsin_mem (m - n) using 2 with t
            rw [Nat.cast_sub hnm]
            ring_nf
          · convert (Submodule.neg_mem _ (hsin_mem (n - m))) using 2 with t
            rw [Pi.neg_apply, ← Real.sin_neg, Nat.cast_sub hmn]
            ring_nf
        rcases hu with ⟨m, rfl⟩ | ⟨m, rfl⟩ <;> rcases hv with ⟨n, rfl⟩ | ⟨n, rfl⟩
        · have heq : (fun t ↦ Real.cos (m * ξ * t)) * (fun t ↦ Real.cos (n * ξ * t)) =
              (1 / 2 : ℝ) • (fun t ↦ Real.cos ((m + n : ℕ) * ξ * t)) +
              (1 / 2 : ℝ) • (fun t ↦ Real.cos ((m : ℝ) * ξ * t - (n : ℝ) * ξ * t)) := by
            ext t
            simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
            rw [show ((m : ℝ) + n) * ξ * t = (m : ℝ) * ξ * t + (n : ℝ) * ξ * t by ring,
              Real.cos_add, Real.cos_sub]
            ring
          rw [heq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hcos_mem (m + n)))
            (Submodule.smul_mem _ _ (hcos_sub_mem m n))
        · have heq : (fun t ↦ Real.cos (m * ξ * t)) * (fun t ↦ Real.sin (n * ξ * t)) =
              (1 / 2 : ℝ) • (fun t ↦ Real.sin ((n + m : ℕ) * ξ * t)) +
              (1 / 2 : ℝ) • (fun t ↦ Real.sin ((n : ℝ) * ξ * t - (m : ℝ) * ξ * t)) := by
            ext t
            simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
            rw [show ((n : ℝ) + m) * ξ * t = (n : ℝ) * ξ * t + (m : ℝ) * ξ * t by ring,
              Real.sin_add, Real.sin_sub]
            ring
          rw [heq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hsin_mem (n + m)))
            (Submodule.smul_mem _ _ (hsin_sub_mem n m))
        · have heq : (fun t ↦ Real.sin (m * ξ * t)) * (fun t ↦ Real.cos (n * ξ * t)) =
              (1 / 2 : ℝ) • (fun t ↦ Real.sin ((m + n : ℕ) * ξ * t)) +
              (1 / 2 : ℝ) • (fun t ↦ Real.sin ((m : ℝ) * ξ * t - (n : ℝ) * ξ * t)) := by
            ext t
            simp only [Pi.mul_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
            rw [show ((m : ℝ) + n) * ξ * t = (m : ℝ) * ξ * t + (n : ℝ) * ξ * t by ring,
              Real.sin_add, Real.sin_sub]
            ring
          rw [heq]
          exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hsin_mem (m + n)))
            (Submodule.smul_mem _ _ (hsin_sub_mem m n))
        · have heq : (fun t ↦ Real.sin (m * ξ * t)) * (fun t ↦ Real.sin (n * ξ * t)) =
              (1 / 2 : ℝ) • (fun t ↦ Real.cos ((m : ℝ) * ξ * t - (n : ℝ) * ξ * t)) -
              (1 / 2 : ℝ) • (fun t ↦ Real.cos ((m + n : ℕ) * ξ * t)) := by
            ext t
            simp only [Pi.mul_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add]
            rw [show ((m : ℝ) + n) * ξ * t = (m : ℝ) * ξ * t + (n : ℝ) * ξ * t by ring,
              Real.cos_sub, Real.cos_add]
            ring
          rw [heq]
          exact Submodule.sub_mem _ (Submodule.smul_mem _ _ (hcos_sub_mem m n))
            (Submodule.smul_mem _ _ (hcos_mem (m + n)))
      | zero => simp
      | add x y _ _ hx hy => rw [mul_add]; exact Submodule.add_mem _ hx hy
      | smul a x _ hx => rw [mul_smul_comm]; exact Submodule.smul_mem _ a hx
    | zero => simp
    | add x y _ _ hx hy => rw [add_mul]; exact Submodule.add_mem _ hx hy
    | smul a x _ hx => rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hx
  one_mem' := Submodule.subset_span (Or.inl ⟨0, by ext t; simp⟩)
  add_mem' := Submodule.add_mem _
  zero_mem' := Submodule.zero_mem _
  algebraMap_mem' r := by
    have hr : algebraMap ℝ (ℝ → ℝ) r = r • (1 : ℝ → ℝ) := by ext; simp
    rw [hr]
    exact Submodule.smul_mem _ r (Submodule.subset_span (Or.inl ⟨0, by ext t; simp⟩))

private lemma integrable_of_mem_trigSpan (ξ : ℝ) {T : ℝ → ℝ}
    (hT : T ∈ trigSpanSubalgebra ξ) :
    Integrable (fun t : ℝ ↦ T t * Real.exp (-t ^ 2)) := by
  change T ∈ Submodule.span ℝ _ at hT
  have hcont_bdd : Continuous T ∧ ∃ C : ℝ, ∀ t : ℝ, |T t| ≤ C := by
    induction hT using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨m, rfl⟩ | ⟨m, rfl⟩
      · exact ⟨by fun_prop, 1, fun t ↦ Real.abs_cos_le_one _⟩
      · exact ⟨by fun_prop, 1, fun t ↦ Real.abs_sin_le_one _⟩
    | zero => exact ⟨continuous_zero, 0, fun _ ↦ by simp⟩
    | add f g _ _ ihf ihg =>
      rcases ihf with ⟨hcf, Cf, hbf⟩
      rcases ihg with ⟨hcg, Cg, hbg⟩
      exact ⟨hcf.add hcg, Cf + Cg, fun t ↦ (abs_add_le _ _).trans (add_le_add (hbf t) (hbg t))⟩
    | smul a f _ ihf =>
      rcases ihf with ⟨hcf, Cf, hbf⟩
      exact ⟨hcf.const_smul a, |a| * Cf, fun t ↦ by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul]
        exact mul_le_mul_of_nonneg_left (hbf t) (abs_nonneg a)⟩
  rcases hcont_bdd with ⟨hcont, C, hbdd⟩
  exact integrable_of_continuous_poly_growth hcont (max C 0) 0 fun t ↦
    (hbdd t).trans (le_trans (le_max_left C 0)
      (le_mul_of_one_le_right (le_max_right C 0) (by simp)))

private lemma tendsto_ghQuadrature_of_mem_trigSpan (ξ : ℝ) {T : ℝ → ℝ}
    (hT : T ∈ trigSpanSubalgebra ξ) :
    Tendsto (fun Q : ℕ ↦ ∑ q : Fin Q, ghWeight Q q * T (ghNode Q q))
      atTop (nhds (∫ t : ℝ, T t * Real.exp (-t ^ 2))) := by
  have hT' : T ∈ Submodule.span ℝ _ := hT
  induction hT' using Submodule.span_induction with
  | mem u hu =>
    rcases hu with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · simpa [mul_assoc] using (tendsto_ghQuadrature_trig_aux (m * ξ)).1
    · simpa [mul_assoc] using (tendsto_ghQuadrature_trig_aux (m * ξ)).2
  | zero => simp
  | add f g hf hg ihf ihg =>
    have hf_int := integrable_of_mem_trigSpan ξ hf
    have hg_int := integrable_of_mem_trigSpan ξ hg
    rw [show (fun t : ℝ ↦ (f + g) t * Real.exp (-t ^ 2)) =
        fun t : ℝ ↦ f t * Real.exp (-t ^ 2) + g t * Real.exp (-t ^ 2) from
          funext fun t ↦ add_mul (f t) (g t) (Real.exp (-t ^ 2)),
      integral_add hf_int hg_int,
      show (fun Q : ℕ ↦ ∑ q : Fin Q, ghWeight Q q * (f + g) (ghNode Q q)) =
        fun Q : ℕ ↦ (∑ q : Fin Q, ghWeight Q q * f (ghNode Q q)) +
          (∑ q : Fin Q, ghWeight Q q * g (ghNode Q q)) from by
          ext Q
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          exact mul_add (ghWeight Q q) (f (ghNode Q q)) (g (ghNode Q q))]
    exact (ihf hf).add (ihg hg)
  | smul a f hf ihf =>
    rw [show (fun t : ℝ ↦ (a • f) t * Real.exp (-t ^ 2)) =
        fun t : ℝ ↦ a * (f t * Real.exp (-t ^ 2)) from funext fun t ↦ by
          simp only [Pi.smul_apply, smul_eq_mul]; ring,
      integral_const_mul,
      show (fun Q : ℕ ↦ ∑ q : Fin Q, ghWeight Q q * (a • f) (ghNode Q q)) =
        fun Q : ℕ ↦ a * ∑ q : Fin Q, ghWeight Q q * f (ghNode Q q) from by
          ext Q
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun q _ ↦ ?_
          simp only [Pi.smul_apply, smul_eq_mul]; ring]
    exact (ihf hf).const_mul a

private lemma exists_trigPoly_approx_of_compact_support {φ : ℝ → ℝ} (hφ : Continuous φ)
    {R : ℝ} (hR : 0 < R) (hsupp : ∀ t : ℝ, R ≤ |t| → φ t = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T ∈ trigSpanSubalgebra (Real.pi / (2 * R)),
      (∀ t ∈ Set.Icc (-(2 * R)) (2 * R), |φ t - T t| < δ) ∧
      (∀ t : ℝ, ∃ s ∈ Set.Icc (-(2 * R)) (2 * R), T t = T s) := by
  set L : ℝ := 2 * R
  have hL : 0 < L := by positivity
  set ξ : ℝ := Real.pi / L
  let Ffun : Circle → ℝ := fun z ↦
    if 0 ≤ (z : ℂ).re then φ ((L / Real.pi) * Real.arcsin (z : ℂ).im) else 0
  let S₁ : Set Circle := {z : Circle | 0 ≤ (z : ℂ).re}
  let S₂ : Set Circle := {z : Circle | (z : ℂ).re ≤ 0}
  have hS₁ : IsClosed S₁ := isClosed_le continuous_const
    (Complex.continuous_re.comp continuous_subtype_val)
  have hS₂ : IsClosed S₂ := isClosed_le
    (Complex.continuous_re.comp continuous_subtype_val) continuous_const
  have hS_univ : S₁ ∪ S₂ = Set.univ := by
    ext z
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S₁, S₂]
    exact le_total 0 (z : ℂ).re
  have hF_on_S₁ : ContinuousOn Ffun S₁ := by
    have hcont1 : Continuous (fun z : Circle ↦
        φ ((L / Real.pi) * Real.arcsin (z : ℂ).im)) :=
      hφ.comp (continuous_const.mul (Real.continuous_arcsin.comp
        (Complex.continuous_im.comp continuous_subtype_val)))
    exact hcont1.continuousOn.congr fun z hz ↦ ite_eq_left (Set.mem_ofPred_eq.mp hz)
  have hF_on_S₂ : ContinuousOn Ffun S₂ := by
    refine (continuousOn_const (c := (0 : ℝ))).congr fun z hz ↦ ?_
    have hz_le : (z : ℂ).re ≤ 0 := Set.mem_ofPred_eq.mp hz
    dsimp only [Ffun]
    by_cases hlt : (z : ℂ).re < 0
    · exact ite_eq_right hlt.not_ge
    · have hre0 : (z : ℂ).re = 0 := le_antisymm hz_le (not_lt.mp hlt)
      have hnsq : Complex.normSq (z : ℂ) = 1 := Circle.normSq_coe z
      rw [Complex.normSq_apply, hre0, mul_zero, zero_add, ← sq, sq_eq_one_iff] at hnsq
      rw [ite_eq_left (le_of_eq hre0.symm)]
      rcases hnsq with him1 | him1
      · rw [him1, Real.arcsin_one, show (L / Real.pi) * (Real.pi / 2) = R by
          dsimp only [L]; field_simp [Real.pi_ne_zero]]
        exact hsupp R (by rw [abs_of_pos hR])
      · rw [him1, Real.arcsin_neg_one, show (L / Real.pi) * (-(Real.pi / 2)) = -R by
          dsimp only [L]; field_simp [Real.pi_ne_zero]]
        exact hsupp (-R) (by rw [abs_neg, abs_of_pos hR])
  have hF_cont : Continuous Ffun := by
    rw [← continuousOn_univ, ← hS_univ]
    exact hF_on_S₁.union_of_isClosed hF_on_S₂ hS₁ hS₂
  let F : C(Circle, ℝ) := ⟨Ffun, hF_cont⟩
  let reMap : C(Circle, ℝ) := ⟨fun z ↦ (z : ℂ).re,
    Complex.continuous_re.comp continuous_subtype_val⟩
  let imMap : C(Circle, ℝ) := ⟨fun z ↦ (z : ℂ).im,
    Complex.continuous_im.comp continuous_subtype_val⟩
  let A : Subalgebra ℝ C(Circle, ℝ) := Algebra.adjoin ℝ {reMap, imMap}
  have hsep : A.SeparatesPoints := by
    intro z₁ z₂ hne
    have hne' : (z₁ : ℂ) ≠ (z₂ : ℂ) := Subtype.coe_ne_coe.mpr hne
    by_cases hre : (z₁ : ℂ).re = (z₂ : ℂ).re
    · have him : (z₁ : ℂ).im ≠ (z₂ : ℂ).im := fun him ↦ hne' (Complex.ext hre him)
      exact ⟨imMap, ⟨imMap, Algebra.subset_adjoin
        (Set.mem_insert_of_mem _ (Set.mem_singleton _)), rfl⟩, him⟩
    · exact ⟨reMap, ⟨reMap, Algebra.subset_adjoin (Set.mem_insert _ _), rfl⟩, hre⟩
  have hmem : F ∈ A.topologicalClosure := by
    rw [ContinuousMap.subalgebra_topologicalClosure_eq_top_of_separatesPoints A hsep]
    trivial
  obtain ⟨G, hG_mem, hG_dist⟩ := Metric.mem_closure_iff.mp hmem δ hδ
  rw [dist_comm] at hG_dist
  let γ : ℝ → Circle := fun t ↦ Circle.exp (ξ * t)
  have hre_γ : ∀ t : ℝ, ((γ t : Circle) : ℂ).re = Real.cos (ξ * t) := fun t ↦ by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_re]
  have him_γ : ∀ t : ℝ, ((γ t : Circle) : ℂ).im = Real.sin (ξ * t) := fun t ↦ by
    rw [Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
  let Φ : C(Circle, ℝ) →ₐ[ℝ] (ℝ → ℝ) :=
    { toFun := fun H t ↦ H (γ t)
      map_one' := rfl
      map_mul' := fun _ _ ↦ rfl
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl
      commutes' := fun _ ↦ rfl }
  have hΦ_le : A ≤ (trigSpanSubalgebra ξ).comap Φ := by
    refine Algebra.adjoin_le ?_
    intro H hH
    change Φ H ∈ trigSpanSubalgebra ξ
    rcases Set.mem_insert_iff.mp hH with rfl | hH
    · have hcos1 : Φ reMap = fun t ↦ Real.cos (((1 : ℕ) : ℝ) * ξ * t) := by
        ext t
        simp only [Φ, reMap, Nat.cast_one, one_mul]
        exact hre_γ t
      rw [hcos1]
      exact Submodule.subset_span (Or.inl ⟨1, rfl⟩)
    · rw [Set.mem_singleton_iff] at hH
      subst hH
      have hsin1 : Φ imMap = fun t ↦ Real.sin (((1 : ℕ) : ℝ) * ξ * t) := by
        ext t
        simp only [Φ, imMap, Nat.cast_one, one_mul]
        exact him_γ t
      rw [hsin1]
      exact Submodule.subset_span (Or.inr ⟨1, rfl⟩)
  refine ⟨Φ G, hΦ_le hG_mem, fun t ht ↦ ?_, fun t ↦ ?_⟩
  · have hFG : F (γ t) = φ t := by
      dsimp only [F, ContinuousMap.coe_mk, Ffun]
      rw [hre_γ t, him_γ t]
      rcases le_total |t| R with htR | htR
      · have ht_Icc : ξ * t ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) := by
          obtain ⟨ht1, ht2⟩ := abs_le.mp htR
          have hξ_nn : 0 ≤ ξ := by positivity
          refine ⟨?_, ?_⟩
          · calc -(Real.pi / 2) = ξ * (-R) := by
                  dsimp only [ξ, L]; field_simp [Real.pi_ne_zero]
              _ ≤ ξ * t := mul_le_mul_of_nonneg_left ht1 hξ_nn
          · calc ξ * t ≤ ξ * R := mul_le_mul_of_nonneg_left ht2 hξ_nn
              _ = Real.pi / 2 := by dsimp only [ξ, L]; field_simp [Real.pi_ne_zero]
        rw [ite_eq_left (Real.cos_nonneg_of_mem_Icc ht_Icc),
          Real.arcsin_sin ht_Icc.1 ht_Icc.2,
          show (L / Real.pi) * (ξ * t) = t by dsimp only [ξ]; field_simp [Real.pi_ne_zero, hL.ne']]
      · rw [hsupp t htR]
        by_cases hcos : 0 ≤ Real.cos (ξ * t)
        · rw [ite_eq_left hcos]
          have hcos0 : Real.cos (ξ * t) = 0 := by
            refine le_antisymm ?_ hcos
            have habs_Icc : ξ * |t| ∈ Set.Icc (Real.pi / 2) Real.pi := by
              have hξ_nn : 0 ≤ ξ := by positivity
              refine ⟨?_, ?_⟩
              · calc Real.pi / 2 = ξ * R := by dsimp only [ξ, L]; field_simp [Real.pi_ne_zero]
                  _ ≤ ξ * |t| := mul_le_mul_of_nonneg_left htR hξ_nn
              · calc ξ * |t| ≤ ξ * L := mul_le_mul_of_nonneg_left (abs_le.mpr ht) hξ_nn
                  _ = Real.pi := by dsimp only [ξ]; field_simp [hL.ne']
            rw [← Real.cos_abs, abs_mul, abs_of_pos (by positivity : 0 < ξ)]
            exact Real.cos_nonpos_of_pi_div_two_le_of_le habs_Icc.1
              (habs_Icc.2.trans (by linarith [Real.pi_pos]))
          have hsin_sq : Real.sin (ξ * t) ^ 2 = 1 := by
            linarith [Real.sin_sq_add_cos_sq (ξ * t), sq_eq_zero_iff.mpr hcos0]
          rcases sq_eq_one_iff.mp hsin_sq with hs1 | hs1
          · rw [hs1, Real.arcsin_one, show (L / Real.pi) * (Real.pi / 2) = R by
              dsimp only [L]; field_simp [Real.pi_ne_zero]]
            exact hsupp R (by rw [abs_of_pos hR])
          · rw [hs1, Real.arcsin_neg_one, show (L / Real.pi) * (-(Real.pi / 2)) = -R by
              dsimp only [L]; field_simp [Real.pi_ne_zero]]
            exact hsupp (-R) (by rw [abs_neg, abs_of_pos hR])
        · exact ite_eq_right hcos
    rw [← hFG, ← Real.norm_eq_abs]
    exact (ContinuousMap.norm_coe_le_norm (F - G) (γ t)).trans_lt
      (dist_eq_norm F G ▸ dist_comm G F ▸ hG_dist)
  · let n : ℤ := ⌊(t + L) / (2 * L)⌋
    let s : ℝ := t - (n : ℝ) * (2 * L)
    refine ⟨s, ⟨?_, ?_⟩, ?_⟩
    · have hn_le : (n : ℝ) ≤ (t + L) / (2 * L) := Int.floor_le _
      have hmul : (n : ℝ) * (2 * L) ≤ t + L := (le_div_iff₀ (by positivity)).mp hn_le
      linarith
    · have hlt_n : (t + L) / (2 * L) < (n : ℝ) + 1 := Int.lt_floor_add_one _
      have hmul : t + L < ((n : ℝ) + 1) * (2 * L) := (div_lt_iff₀ (by positivity)).mp hlt_n
      linarith
    · dsimp only [Φ]
      refine congrArg G (Circle.ext ?_)
      dsimp only [γ, s]
      rw [Circle.coe_exp, Circle.coe_exp]
      have hξL : (ξ : ℂ) * (2 * L) = 2 * Real.pi := by
        exact_mod_cast (show ξ * (2 * L) = 2 * Real.pi by dsimp only [ξ]; field_simp [hL.ne'])
      have hexp_eq : ((ξ * (t - (n : ℝ) * (2 * L)) : ℝ) : ℂ) * Complex.I =
          ((ξ * t : ℝ) : ℂ) * Complex.I + (-n : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast
        linear_combination -((n : ℂ) * Complex.I) * hξL
      rw [hexp_eq, Complex.exp_add, Complex.exp_int_mul, Complex.exp_two_pi_mul_I,
        one_zpow, mul_one]

private lemma exists_div_sq_mul_lt {a M ε : ℝ} (ha : 0 < a) (hM : 0 ≤ M) (hε : 0 < ε) :
    ∃ R : ℝ, 1 ≤ R ∧ 2 * (a / R ^ 2) * M < ε := by
  set R : ℝ := max 1 (Real.sqrt (2 * a * (M + 1) / ε) + 1)
  refine ⟨R, le_max_left _ _, ?_⟩
  have hR_gt : Real.sqrt (2 * a * (M + 1) / ε) < R :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hR2 : 2 * a * (M + 1) / ε < R ^ 2 := by
    calc 2 * a * (M + 1) / ε = (Real.sqrt (2 * a * (M + 1) / ε)) ^ 2 :=
          (Real.sq_sqrt (by positivity)).symm
      _ < R ^ 2 := sq_lt_sq' (by linarith [Real.sqrt_nonneg (2 * a * (M + 1) / ε)]) hR_gt
  calc 2 * (a / R ^ 2) * M = 2 * a * M / R ^ 2 := by ring
    _ < 2 * a * (M + 1) / R ^ 2 :=
        div_lt_div_of_pos_right (by linarith) (by positivity)
    _ < 2 * a * (M + 1) / (2 * a * (M + 1) / ε) :=
        div_lt_div_of_pos_left (by positivity) (by positivity) hR2
    _ = ε := by field_simp [ha.ne', hε.ne', (show M + 1 ≠ 0 by linarith)]

/-- **Gauss--Hermite Quadrature Convergence**: for any continuous function `g : ℝ → ℝ` with
polynomial growth `∃ C k, ∀ t, |g t| ≤ C * (1 + t ^ (2 * k))`, the `Q`-point Gauss--Hermite
quadrature sums converge to `∫ t : ℝ, g t * Real.exp (-t ^ 2)` as `Q → ∞`. -/
theorem tendsto_ghQuadrature {g : ℝ → ℝ} (hg : Continuous g)
    (hbdd : ∃ (C : ℝ) (k : ℕ), ∀ t, |g t| ≤ C * (1 + t ^ (2 * k))) :
    Filter.Tendsto (fun Q : ℕ ↦ ∑ q : Fin Q, ghWeight Q q * g (ghNode Q q))
      Filter.atTop (nhds (∫ t : ℝ, g t * Real.exp (-t ^ 2))) := by
  rcases hbdd with ⟨C₀, k, hbdd₀⟩
  set C : ℝ := max C₀ 1
  have hC_pos : 0 < C := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hbdd : ∀ t : ℝ, |g t| ≤ C * (1 + t ^ (2 * k)) := fun t ↦
    (hbdd₀ t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg zero_le_one (Even.pow_nonneg (even_two_mul k) t)))
  have hg_int : Integrable (fun t : ℝ ↦ g t * Real.exp (-t ^ 2)) :=
    integrable_of_continuous_poly_growth hg C k hbdd
  rw [Metric.tendsto_atTop]
  intro ε hε
  set M_tail : ℝ := ∫ t : ℝ, (t ^ 2 + t ^ (2 * (k + 1))) * Real.exp (-t ^ 2)
  have hM_nn : 0 ≤ M_tail := integral_nonneg fun t ↦
    mul_nonneg (add_nonneg (sq_nonneg t) (Even.pow_nonneg (even_two_mul _) t)) (Real.exp_pos _).le
  set M_2 : ℝ := ∫ t : ℝ, t ^ 2 * Real.exp (-t ^ 2)
  have hM2_nn : 0 ≤ M_2 :=
    integral_nonneg fun t ↦ mul_nonneg (sq_nonneg t) (Real.exp_pos _).le
  obtain ⟨R, hR1, hR_err⟩ := exists_div_sq_mul_lt hC_pos hM_nn (by positivity : 0 < ε / 5)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
  let χ : ℝ → ℝ := fun t ↦ max 0 (min 1 (2 - |t| / R))
  have hχ_cont : Continuous χ := by fun_prop
  have hχ_01 : ∀ t : ℝ, χ t ∈ Set.Icc 0 1 := fun t ↦
    ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hχ_one : ∀ t : ℝ, |t| ≤ R → χ t = 1 := fun t ht ↦ by
    have hle : 1 ≤ 2 - |t| / R := by
      have : |t| / R ≤ 1 := (div_le_one hR_pos).mpr ht
      linarith
    simp [χ, min_eq_left hle]
  have hχ_zero : ∀ t : ℝ, 2 * R ≤ |t| → χ t = 0 := fun t ht ↦ by
    have hle : 2 - |t| / R ≤ 0 := by
      have : 2 ≤ |t| / R := (le_div_iff₀ hR_pos).mpr ht
      linarith
    have hle1 : 2 - |t| / R ≤ 1 := hle.trans zero_le_one
    dsimp only [χ]
    rw [min_eq_right hle1, max_eq_left hle]
  let φ : ℝ → ℝ := fun t ↦ χ t * g t
  have hφ_cont : Continuous φ := hχ_cont.mul hg
  have hφ_supp : ∀ t : ℝ, 2 * R ≤ |t| → φ t = 0 := fun t ht ↦ by
    simp [φ, hχ_zero t ht]
  have hφ_bdd : ∀ t : ℝ, |φ t| ≤ C * (1 + (2 * R) ^ (2 * k)) := fun t ↦ by
    rcases le_total |t| (2 * R) with ht | ht
    · rw [abs_mul]
      have h1 : |χ t| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ_01 t).1], (hχ_01 t).2⟩
      have h2 : |g t| ≤ C * (1 + (2 * R) ^ (2 * k)) := by
        refine (hbdd t).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl ?_) hC_pos.le)
        rw [show t ^ (2 * k) = |t| ^ (2 * k) by rw [pow_mul, ← sq_abs, ← pow_mul]]
        exact pow_le_pow_left₀ (abs_nonneg t) ht (2 * k)
      calc |χ t| * |g t| ≤ 1 * (C * (1 + (2 * R) ^ (2 * k))) :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = C * (1 + (2 * R) ^ (2 * k)) := one_mul _
    · rw [hφ_supp t ht, abs_zero]
      exact mul_nonneg hC_pos.le (add_nonneg zero_le_one (pow_nonneg (by positivity) _))
  have hφ_int : Integrable (fun t : ℝ ↦ φ t * Real.exp (-t ^ 2)) :=
    integrable_of_continuous_poly_growth hφ_cont (C * (1 + (2 * R) ^ (2 * k))) 0 fun t ↦
      (hφ_bdd t).trans (le_mul_of_one_le_right (by positivity) (by simp))
  have hgφ_le : ∀ t : ℝ, |g t - φ t| ≤ (C / R ^ 2) * (t ^ 2 + t ^ (2 * (k + 1))) := fun t ↦ by
    rw [show g t - φ t = (1 - χ t) * g t by dsimp only [φ]; ring, abs_mul,
      abs_of_nonneg (sub_nonneg.mpr (hχ_01 t).2)]
    rcases le_total |t| R with ht | ht
    · rw [hχ_one t ht, sub_self, zero_mul]
      exact mul_nonneg (by positivity)
        (add_nonneg (sq_nonneg t) (Even.pow_nonneg (even_two_mul _) t))
    · have h1 : 1 - χ t ≤ 1 := by linarith [(hχ_01 t).1]
      have h2 : 1 ≤ t ^ 2 / R ^ 2 := by
        rw [one_le_div (by positivity)]
        exact sq_le_sq.mpr (by rw [abs_of_pos hR_pos]; exact ht)
      have h3 : 1 + t ^ (2 * k) ≤ (t ^ 2 + t ^ (2 * (k + 1))) / R ^ 2 := by
        have ht_nn : 0 ≤ t ^ (2 * k) := Even.pow_nonneg (even_two_mul k) t
        calc 1 + t ^ (2 * k) = 1 + t ^ (2 * k) * 1 := by ring
          _ ≤ t ^ 2 / R ^ 2 + t ^ (2 * k) * (t ^ 2 / R ^ 2) :=
              add_le_add h2 (mul_le_mul_of_nonneg_left h2 ht_nn)
          _ = (t ^ 2 + t ^ (2 * (k + 1))) / R ^ 2 := by
              rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]
              ring
      calc (1 - χ t) * |g t| ≤ 1 * (C * (1 + t ^ (2 * k))) :=
            mul_le_mul h1 (hbdd t) (abs_nonneg _) zero_le_one
        _ ≤ C * ((t ^ 2 + t ^ (2 * (k + 1))) / R ^ 2) := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_left h3 hC_pos.le
        _ = (C / R ^ 2) * (t ^ 2 + t ^ (2 * (k + 1))) := by ring
  set B' : ℝ := C * (1 + (2 * R) ^ (2 * k)) + 1
  have hB'_pos : 0 < B' := by positivity
  obtain ⟨L₀, hL₀1, hL₀_err⟩ := exists_div_sq_mul_lt hB'_pos hM2_nn (by positivity : 0 < ε / 5)
  set R' : ℝ := max (2 * R) L₀
  have hR'_pos : 0 < R' := by positivity
  have hL₀_le : L₀ ≤ R' := le_max_right _ _
  have h2R_le : 2 * R ≤ R' := le_max_left _ _
  have hR'_err : 2 * (B' / (2 * R') ^ 2) * M_2 < ε / 5 := by
    have hL2 : L₀ ^ 2 ≤ (2 * R') ^ 2 := by
      have : L₀ ≤ 2 * R' := by linarith
      exact sq_le_sq' (by linarith) this
    calc 2 * (B' / (2 * R') ^ 2) * M_2 ≤ 2 * (B' / L₀ ^ 2) * M_2 := by
          gcongr
      _ < ε / 5 := hL₀_err
  set δ : ℝ := min 1 (ε / (10 * (Real.sqrt Real.pi + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (by positivity)
  obtain ⟨T, hT_mem, hT_approx, hT_per⟩ := exists_trigPoly_approx_of_compact_support hφ_cont
    hR'_pos (fun t ht ↦ hφ_supp t (h2R_le.trans ht)) hδ_pos
  have hφT_le : ∀ t : ℝ, |φ t - T t| ≤ δ + (B' / (2 * R') ^ 2) * t ^ 2 := fun t ↦ by
    rcases le_total |t| (2 * R') with ht | ht
    · exact (hT_approx t (abs_le.mp ht)).le.trans
        (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg t)))
    · have hφ0 : φ t = 0 := hφ_supp t (by linarith)
      obtain ⟨s, hs, hTs⟩ := hT_per t
      have hTs_le : |T s| ≤ B' := by
        have h1 := hT_approx s hs
        have h2 := hφ_bdd s
        have h3 : δ ≤ 1 := min_le_left _ _
        linarith [abs_sub_abs_le_abs_sub (T s) (φ s), abs_sub_comm (φ s) (T s)]
      have h1 : 1 ≤ t ^ 2 / (2 * R') ^ 2 := by
        rw [one_le_div (by positivity)]
        exact sq_le_sq.mpr (by rw [abs_of_pos (by positivity : 0 < 2 * R')]; exact ht)
      rw [hφ0, zero_sub, abs_neg, hTs]
      calc |T s| ≤ B' * 1 := by rw [mul_one]; exact hTs_le
        _ ≤ B' * (t ^ 2 / (2 * R') ^ 2) := mul_le_mul_of_nonneg_left h1 hB'_pos.le
        _ = (B' / (2 * R') ^ 2) * t ^ 2 := by ring
        _ ≤ δ + (B' / (2 * R') ^ 2) * t ^ 2 := le_add_of_nonneg_left hδ_pos.le
  obtain ⟨Q_T, hQ_T⟩ := Metric.tendsto_atTop.mp (tendsto_ghQuadrature_of_mem_trigSpan _ hT_mem)
    (ε / 5) (by positivity)
  refine ⟨max (k + 2) (max 2 Q_T), fun Q hQ ↦ ?_⟩
  have hkQ : k + 2 ≤ Q := le_trans (le_max_left _ _) hQ
  have h2Q : 2 ≤ Q := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hQ
  have hQTQ : Q_T ≤ Q := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hQ
  have hwb_lt : ∀ a : ℕ, a < 2 * Q → (a : WithBot ℕ) < 2 * (Q : WithBot ℕ) := fun a ha ↦ by
    rw [← Nat.cast_ofNat (n := 2), ← Nat.cast_mul]
    exact Nat.cast_lt.mpr ha
  let P_tail : ℝ[X] := Polynomial.C (C / R ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (C / R ^ 2) * Polynomial.X ^ (2 * (k + 1))
  have hPtail_deg : P_tail.degree < 2 * Q := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
      exact hwb_lt 2 (by omega)
    · refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
      exact hwb_lt (2 * (k + 1)) (by omega)
  have herr1 : |(∑ q : Fin Q, ghWeight Q q * g (ghNode Q q) - ∫ t : ℝ, g t * Real.exp (-t ^ 2)) -
      (∑ q : Fin Q, ghWeight Q q * φ (ghNode Q q) - ∫ t : ℝ, φ t * Real.exp (-t ^ 2))| < ε / 5 := by
    have hle := ghQuadrature_diff_le_of_poly_bound hg_int hφ_int hPtail_deg fun t ↦ by
      dsimp only [P_tail]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_pow, Polynomial.eval_X]
      rw [← mul_add]
      exact hgφ_le t
    have hint_eq : 2 * ∫ t : ℝ, P_tail.eval t * Real.exp (-t ^ 2) =
        2 * (C / R ^ 2) * M_tail := by
      have hi := Polynomial.integrable_eval_mul_exp_neg_sq
        (Polynomial.X ^ 2 + Polynomial.X ^ (2 * (k + 1)))
      rw [show (fun t : ℝ ↦ P_tail.eval t * Real.exp (-t ^ 2)) =
          fun t : ℝ ↦ (C / R ^ 2) * ((t ^ 2 + t ^ (2 * (k + 1))) * Real.exp (-t ^ 2)) from by
            ext t
            dsimp only [P_tail]
            simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
              Polynomial.eval_pow, Polynomial.eval_X]
            ring,
        integral_const_mul]
      dsimp only [M_tail]
      ring
    exact hle.trans_lt (hint_eq ▸ hR_err)
  let P_per : ℝ[X] := Polynomial.C δ + Polynomial.C (B' / (2 * R') ^ 2) * Polynomial.X ^ 2
  have hPper_deg : P_per.degree < 2 * Q := by
    refine (Polynomial.degree_add_le _ _).trans_lt (max_lt ?_ ?_)
    · exact (Polynomial.degree_C_le).trans_lt (hwb_lt 0 (by omega))
    · refine (Polynomial.degree_C_mul_X_pow_le _ _).trans_lt ?_
      exact hwb_lt 2 (by omega)
  have herr2 : |(∑ q : Fin Q, ghWeight Q q * φ (ghNode Q q) - ∫ t : ℝ, φ t * Real.exp (-t ^ 2)) -
      (∑ q : Fin Q, ghWeight Q q * T (ghNode Q q) - ∫ t : ℝ, T t * Real.exp (-t ^ 2))| <
      2 * (ε / 5) := by
    have hle := ghQuadrature_diff_le_of_poly_bound hφ_int (integrable_of_mem_trigSpan _ hT_mem)
      hPper_deg fun t ↦ by
        dsimp only [P_per]
        simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_pow,
          Polynomial.eval_X]
        exact hφT_le t
    have hint_eq : 2 * ∫ t : ℝ, P_per.eval t * Real.exp (-t ^ 2) =
        2 * δ * Real.sqrt Real.pi + 2 * (B' / (2 * R') ^ 2) * M_2 := by
      have hi1 := Polynomial.integrable_eval_mul_exp_neg_sq (Polynomial.C δ)
      have hi2 := Polynomial.integrable_eval_mul_exp_neg_sq
        (Polynomial.C (B' / (2 * R') ^ 2) * Polynomial.X ^ 2)
      rw [show (fun t : ℝ ↦ P_per.eval t * Real.exp (-t ^ 2)) =
          fun t : ℝ ↦ δ * Real.exp (-t ^ 2) +
            (B' / (2 * R') ^ 2) * (t ^ 2 * Real.exp (-t ^ 2)) from by
            ext t
            dsimp only [P_per]
            simp only [Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_X]
            ring,
        integral_add (by simpa using hi1) (by simpa [mul_assoc] using hi2),
        integral_const_mul, integral_const_mul, show ∫ t : ℝ, Real.exp (-t ^ 2) =
          Real.sqrt Real.pi by simpa using integral_gaussian (1 : ℝ)]
      dsimp only [M_2]
      ring
    have hδ_err : 2 * δ * Real.sqrt Real.pi < ε / 5 := by
      have hδ_le : δ ≤ ε / (10 * (Real.sqrt Real.pi + 1)) := min_le_right _ _
      calc 2 * δ * Real.sqrt Real.pi
          ≤ 2 * (ε / (10 * (Real.sqrt Real.pi + 1))) * Real.sqrt Real.pi := by gcongr
        _ < 2 * (ε / (10 * (Real.sqrt Real.pi + 1))) * (Real.sqrt Real.pi + 1) := by
            gcongr
            linarith
        _ = ε / 5 := by
            have hpi : Real.sqrt Real.pi + 1 ≠ 0 := by positivity
            field_simp [hpi]
            ring
    rw [hint_eq] at hle
    linarith
  have herr3 : |∑ q : Fin Q, ghWeight Q q * T (ghNode Q q) -
      ∫ t : ℝ, T t * Real.exp (-t ^ 2)| < ε / 5 := by
    simpa [Real.dist_eq] using hQ_T Q hQTQ
  rw [Real.dist_eq]
  have htri : |∑ q : Fin Q, ghWeight Q q * g (ghNode Q q) - ∫ t : ℝ, g t * Real.exp (-t ^ 2)| ≤
      |(∑ q : Fin Q, ghWeight Q q * g (ghNode Q q) - ∫ t : ℝ, g t * Real.exp (-t ^ 2)) -
        (∑ q : Fin Q, ghWeight Q q * φ (ghNode Q q) - ∫ t : ℝ, φ t * Real.exp (-t ^ 2))| +
      |(∑ q : Fin Q, ghWeight Q q * φ (ghNode Q q) - ∫ t : ℝ, φ t * Real.exp (-t ^ 2)) -
        (∑ q : Fin Q, ghWeight Q q * T (ghNode Q q) - ∫ t : ℝ, T t * Real.exp (-t ^ 2))| +
      |∑ q : Fin Q, ghWeight Q q * T (ghNode Q q) - ∫ t : ℝ, T t * Real.exp (-t ^ 2)| := by
    set a := ∑ q : Fin Q, ghWeight Q q * g (ghNode Q q) - ∫ t : ℝ, g t * Real.exp (-t ^ 2)
    set b := ∑ q : Fin Q, ghWeight Q q * φ (ghNode Q q) - ∫ t : ℝ, φ t * Real.exp (-t ^ 2)
    set c := ∑ q : Fin Q, ghWeight Q q * T (ghNode Q q) - ∫ t : ℝ, T t * Real.exp (-t ^ 2)
    have hsplit : a = (a - b) + ((b - c) + c) := by ring
    calc |a| = |(a - b) + ((b - c) + c)| := by rw [← hsplit]
      _ ≤ |a - b| + |(b - c) + c| := abs_add_le _ _
      _ ≤ |a - b| + (|b - c| + |c|) := add_le_add le_rfl (abs_add_le (b - c) c)
      _ = |a - b| + |b - c| + |c| := by ring
  linarith

end Papers.arxiv_2604_19061
