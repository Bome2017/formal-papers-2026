module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stuart Hadfield, "No Free Compression in
   Quantum Relaxations for Optimization", arXiv:2608.25151, https://arxiv.org/abs/2608.25151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25151.ExactMajoranaMargin
import CslibFrontier.Foundations.Analysis.Normed.CoveringNumber
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Frobenius Envelope and Typical Sign-Pattern Concentration

This module formalizes the Frobenius envelope (Main text Eq. (9), Supplemental Material §SIII
Eq. (S19)–(S20)), the deterministic spectral lower bound $\|T_x\|_{\mathrm{op}} \ge \sqrt{d - 1}$,
and a self-contained finite-sample sub-Gaussian concentration proof (Vershynin Theorem 4.4.5,
Eq. (S21)) showing that a uniformly random sign pattern $x \in \{\pm 1\}^{\binom{2n}{2}}$ obeys
$\|T_x\|_{\mathrm{op}} = \Theta(\sqrt{n})$ and $\delta_x = \Theta(n^{-1/2})$ with probability
at least $1 - e^{-2n}$ (Stuart Hadfield, *"No Free Compression in Quantum Relaxations for
Optimization"*, `arXiv:2608.25151`).

## Main results

* `sum_sq_quadOp_eq_half_frob`, `sum_sq_quadOp_le`: Frobenius envelope
  $\sum_{a < b} \langle A_{ab} \rangle^2 = \frac{1}{2}\|\Gamma\|_F^2 \le n$ (Eq. (9), Eq. (S19)).
* `majoranaTargetMargin_le_inv_sqrt`: universal per-target upper bound
  $\delta_x \le \sqrt{n / m} = 1 / \sqrt{2n - 1}$ (Eq. (S20)).
* `sqrt_sub_one_le_tournamentMatrix_opNorm`: deterministic lower bound
  $\|T_x\|_{\mathrm{op}} \ge \sqrt{d - 1}$.
* `random_tournament_opNorm_concentration`: with probability at least $1 - e^{-d}$ over uniform
  $x$, $\sqrt{d - 1} \le \|T_x\|_{\mathrm{op}} \le 8\sqrt{d}$.
* `typical_majorana_margin_concentration`: with probability at least $1 - e^{-2n}$ over uniform
  $x$, $\frac{1}{8\sqrt{2n}} \le \delta_x \le \frac{1}{\sqrt{2n - 1}}$ (Eq. (S21)).
-/

public section

namespace Papers.arxiv_2608_25151

open Matrix Finset Cslib.Quantum
open scoped Matrix.Norms.L2Operator

/-! ### Cardinality of `UpperPair` and Frobenius envelope (Eq. (9), Eq. (S19)–(S20)) -/

/-- Twice the number of ordered pairs $a < b$ in $\mathrm{Fin}\, d$, plus $d$, equals $d^2$. -/
theorem two_mul_card_upperPair_add (d : ℕ) :
    2 * Fintype.card (UpperPair d) + d = d * d := by
  have hcard : Fintype.card (UpperPair d) =
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2).card := by
    rw [Fintype.card_subtype]
  have hgt : (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1).card =
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
  have heq : (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2).card = d := by
    have hbij : (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2).card =
        (Finset.univ : Finset (Fin d)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (by rw [← hp₁, ← hp₂, h])
      · intro a _
        exact ⟨(a, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hdisj1 : Disjoint (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2)
      (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1) := by
    rw [Finset.disjoint_filter]
    intro p _ h1 h2; exact lt_asymm h1 h2
  have hdisj2 : Disjoint
      ((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ∪
       (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1))
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with h | h <;> rw [hp2] at h <;> exact lt_irrefl _ h
  have hunion :
      ((Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2) ∪
       (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1)) ∪
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2) = Finset.univ := by
    ext p
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot :
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2).card +
      (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1).card +
      (Finset.univ.filter fun p : Fin d × Fin d => p.1 = p.2).card = d * d := by
    rw [← Finset.card_union_of_disjoint hdisj1, ← Finset.card_union_of_disjoint hdisj2, hunion,
      Finset.card_univ, Fintype.card_prod, Fintype.card_fin]
  omega

/-- Number of quadratic Majorana pairs $m = \binom{2n}{2} = n(2n - 1)$. -/
theorem card_upperPair_two_mul (n : ℕ) :
    Fintype.card (UpperPair (2 * n)) = n * (2 * n - 1) := by
  have h := two_mul_card_upperPair_add (2 * n)
  cases n with
  | zero =>
    simp only [Nat.mul_zero, add_zero, mul_eq_zero, OfNat.ofNat_ne_zero, false_or] at h
    simp
  | succ k =>
    have hmul : 2 * (k + 1) * (2 * (k + 1)) = 2 * ((k + 1) * (2 * (k + 1) - 1)) + 2 * (k + 1) := by
      have hsub : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
      rw [hsub]; ring
    omega

/-- For any real skew-symmetric matrix $M$, $\sum_{a,b} M_{ab}^2 = 2 \sum_{a < b} M_{ab}^2$. -/
theorem sum_sq_skew_eq_two_mul_upperPair {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} (hM : Mᵀ = -M) :
    ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 = 2 * ∑ p : UpperPair d, (M p.1.1 p.1.2) ^ 2 := by
  have hskew : ∀ a b, M b a = -M a b := fun a b => by
    have h := congrFun (congrFun hM a) b; simpa [transpose_apply, Matrix.neg_apply] using h
  have hdiag : ∀ a, M a a = 0 := fun a => by linarith [hskew a a]
  rw [← Fintype.sum_prod_type']
  have hsplit :
      ∑ p : Fin d × Fin d, (M p.1 p.2) ^ 2 =
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), (M p.1 p.2) ^ 2) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1), (M p.1 p.2) ^ 2) := by
    have hdisj : Disjoint (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2)
        (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1) := by
      rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
    have heq : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
    rw [heq, hdiag, zero_pow (by norm_num)]
  have hswap :
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1), (M p.1 p.2) ^ 2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), (M p.1 p.2) ^ 2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
    · intro p _; rw [hskew p.2 p.1, neg_sq]
  have hsub :
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2), (M p.1 p.2) ^ 2 =
        ∑ p : UpperPair d, (M p.1.1 p.1.2) ^ 2 := by
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_equiv (Equiv.subtypeEquivRight fun p => by simp) (fun _ => by simp) ?_
    intro _ _; rfl
  rw [hsplit, hswap, hsub]; ring

/-- **Frobenius envelope identity** (Main text Eq. (9), Supplemental Material Eq. (S19)):
$\sum_{a < b} \mathrm{Tr}(\rho A_{ab})^2 = \frac{1}{2} \|\Gamma(\rho)\|_F^2$. -/
theorem sum_sq_quadOp_eq_half_frob {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) (ρ : Matrix ι ι ℂ) :
    ∑ p : UpperPair (2 * n), ((ρ * γ.quadOp p.1.1 p.1.2).trace.re) ^ 2 =
      (1 / 2 : ℝ) * ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (covarianceMatrix γ ρ a b) ^ 2 := by
  rw [sum_sq_skew_eq_two_mul_upperPair (covarianceMatrix_transpose γ ρ)]
  have hmatch : ∑ p : UpperPair (2 * n), (covarianceMatrix γ ρ p.1.1 p.1.2) ^ 2 =
      ∑ p : UpperPair (2 * n), ((ρ * γ.quadOp p.1.1 p.1.2).trace.re) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hne : p.1.1 ≠ p.1.2 := ne_of_lt p.2
    rw [covarianceMatrix_apply_of_ne γ ρ hne]
  rw [hmatch]; ring

/-- **Frobenius envelope bound** (Main text Eq. (9), Supplemental Material Eq. (S19)):
for every quantum state $\rho$, $\sum_{a < b} \mathrm{Tr}(\rho A_{ab})^2 \le n$. -/
theorem sum_sq_quadOp_le {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (γ : MajoranaSystem n ι) {ρ : Matrix ι ι ℂ} (hρ : IsDensityMatrix ρ) :
    ∑ p : UpperPair (2 * n), ((ρ * γ.quadOp p.1.1 p.1.2).trace.re) ^ 2 ≤ (n : ℝ) := by
  rw [sum_sq_quadOp_eq_half_frob]
  have hcov : covarianceMatrix γ ρ ∈ covarianceBody n := covarianceMatrix_mem_covarianceBody γ hρ
  have hfrob : ∑ a : Fin (2 * n), ∑ b : Fin (2 * n), (covarianceMatrix γ ρ a b) ^ 2 ≤ 2 * (n : ℝ) :=
    sum_sq_le_two_mul_of_mem_covarianceBody hcov
  linarith

/-- **Per-target Frobenius margin bound** (Supplemental Material Eq. (S20)):
for every target sign pattern $x$, $\delta_x \le \sqrt{n / m} = 1 / \sqrt{2n - 1}$. -/
theorem majoranaTargetMargin_le_inv_sqrt {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem n ι) (x : UpperPair (2 * n) → Bool) :
    majoranaTargetMargin hn γ x ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1) ∧
      1 / Real.sqrt (2 * (n : ℝ) - 1) =
        Real.sqrt ((n : ℝ) / (Fintype.card (UpperPair (2 * n)) : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have h2n1_pos : (0 : ℝ) < 2 * (n : ℝ) - 1 := by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hm_cast : (Fintype.card (UpperPair (2 * n)) : ℝ) = (n : ℝ) * (2 * (n : ℝ) - 1) := by
    rw [card_upperPair_two_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast; rfl
  have heq : 1 / Real.sqrt (2 * (n : ℝ) - 1) =
      Real.sqrt ((n : ℝ) / (Fintype.card (UpperPair (2 * n)) : ℝ)) := by
    rw [hm_cast, div_mul_eq_div_div, div_self hn_pos.ne', Real.sqrt_div (by norm_num),
      Real.sqrt_one]
  refine ⟨?_, heq⟩
  have hne : { r : ℝ | ∃ ρ : Matrix ι ι ℂ, IsDensityMatrix ρ ∧
      r = majoranaStateMargin hn γ x ρ }.Nonempty := by
    refine ⟨majoranaStateMargin hn γ x (canonicalGaussianState γ 0),
      canonicalGaussianState γ 0,
      isDensityMatrix_canonicalGaussianState γ (fun _ => by simp), rfl⟩
  refine csSup_le hne ?_
  rintro r ⟨ρ, hρ, rfl⟩
  by_cases hneg : majoranaStateMargin hn γ x ρ ≤ 0
  · exact le_trans hneg (by positivity)
  · push Not at hneg
    have hsq : (Fintype.card (UpperPair (2 * n)) : ℝ) * (majoranaStateMargin hn γ x ρ) ^ 2 ≤
        (n : ℝ) := by
      calc
        (Fintype.card (UpperPair (2 * n)) : ℝ) * (majoranaStateMargin hn γ x ρ) ^ 2
          = ∑ _p : UpperPair (2 * n), (majoranaStateMargin hn γ x ρ) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ p : UpperPair (2 * n),
              (signVal (x p) * (ρ * γ.quadOp p.1.1 p.1.2).trace.re) ^ 2 := by
              refine Finset.sum_le_sum fun p _ => ?_
              have hp : majoranaStateMargin hn γ x ρ ≤
                  signVal (x p) * (ρ * γ.quadOp p.1.1 p.1.2).trace.re :=
                Finset.inf'_le _ (Finset.mem_univ p)
              nlinarith
        _ = ∑ p : UpperPair (2 * n), ((ρ * γ.quadOp p.1.1 p.1.2).trace.re) ^ 2 := by
              refine Finset.sum_congr rfl fun p _ => by rw [mul_pow, signVal_sq, one_mul]
        _ ≤ (n : ℝ) := sum_sq_quadOp_le γ hρ
    rw [hm_cast] at hsq
    have hsq' : (majoranaStateMargin hn γ x ρ) ^ 2 ≤ (1 / Real.sqrt (2 * (n : ℝ) - 1)) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt h2n1_pos.le, le_div_iff₀ h2n1_pos]
      nlinarith
    have hpos_rhs : 0 ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1) := by positivity
    nlinarith

/-! ### Deterministic Frobenius lower bound on tournament operator norm (§SIII) -/

/-- For every tournament matrix $T_x$ of order $d$, $\|T_x\|_F^2 = d(d - 1)$. -/
theorem sum_sq_tournamentMatrix {d : ℕ} (x : UpperPair d → Bool) :
    ∑ a : Fin d, ∑ b : Fin d, (tournamentMatrix x a b) ^ 2 = (d : ℝ) * ((d : ℝ) - 1) := by
  rw [sum_sq_skew_eq_two_mul_upperPair (tournamentMatrix_transpose x)]
  have h1 : ∑ p : UpperPair d, (tournamentMatrix x p.1.1 p.1.2) ^ 2 =
      (Fintype.card (UpperPair d) : ℝ) := by
    have hterm : ∀ p : UpperPair d, (tournamentMatrix x p.1.1 p.1.2) ^ 2 = 1 := fun p => by
      rw [tournamentMatrix_apply_of_lt x p.2, signVal_sq]
    simp [hterm]
  rw [h1]
  have hcard := two_mul_card_upperPair_add d
  have hcast : 2 * (Fintype.card (UpperPair d) : ℝ) + (d : ℝ) = (d : ℝ) * (d : ℝ) := by
    exact_mod_cast hcard
  linarith

/-- **Deterministic spectral lower bound** (Supplemental Material §SIII):
every tournament matrix $T_x$ of order $d \ge 1$ satisfies
$\|T_x\|_{\mathrm{op}} \ge \|T_x\|_F / \sqrt{d} = \sqrt{d - 1}$. -/
theorem sqrt_sub_one_le_tournamentMatrix_opNorm {d : ℕ} (hd : 1 ≤ d) (x : UpperPair d → Bool) :
    Real.sqrt ((d : ℝ) - 1) ≤ ‖tournamentMatrix x‖ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hfrob := Matrix.sum_sum_norm_sq_le_card_mul_l2_opNorm_sq (tournamentMatrix x)
  simp only [Real.norm_eq_abs, sq_abs, Fintype.card_fin] at hfrob
  rw [sum_sq_tournamentMatrix x] at hfrob
  have hsq : (d : ℝ) - 1 ≤ ‖tournamentMatrix x‖ ^ 2 := by nlinarith
  have hd1_nn : 0 ≤ (d : ℝ) - 1 := by
    have : (1 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  calc
    Real.sqrt ((d : ℝ) - 1) ≤ Real.sqrt (‖tournamentMatrix x‖ ^ 2) := Real.sqrt_le_sqrt hsq
    _ = ‖tournamentMatrix x‖ := Real.sqrt_sq (norm_nonneg _)

/-! ### Sub-Gaussian concentration for random tournament matrices (Vershynin Thm 4.4.5,
  Eq. (S21)) -/

/-- Elementary sub-Gaussian inequality $\cosh(r) \le \exp(r^2 / 2)$ for all $r \in \mathbb{R}$. -/
private theorem cosh_le_exp_half_sq (r : ℝ) : Real.cosh r ≤ Real.exp (r ^ 2 / 2) := by
  suffices hnn : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) by
    rcases le_total 0 r with hr | hr
    · exact hnn r hr
    · have h1 := hnn (-r) (by linarith)
      simpa [Real.cosh_neg, neg_sq] using h1
  intro t ht
  have hsinh_le : ∀ x : ℝ, 0 ≤ x → Real.sinh x ≤ x * Real.cosh x := by
    intro x hx
    let g : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
    have hg_mono : MonotoneOn g (Set.Ici 0) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
      · exact (continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh |>.continuousOn
      · exact ((differentiable_id.mul Real.differentiable_cosh).sub
          Real.differentiable_sinh).differentiableOn
      · intro u hu
        have hu_nn : 0 ≤ u := by
          rw [interior_Ici] at hu; exact hu.le
        have hd : HasDerivAt g (u * Real.sinh u) u := by
          have h1 : HasDerivAt (fun y => y * Real.cosh y) (1 * Real.cosh u + u * Real.sinh u) u :=
            (hasDerivAt_id u).mul (Real.hasDerivAt_cosh u)
          have h2 : HasDerivAt Real.sinh (Real.cosh u) u := Real.hasDerivAt_sinh u
          convert h1.sub h2 using 1; ring
        rw [hd.deriv]
        exact mul_nonneg hu_nn (Real.sinh_nonneg_iff.mpr hu_nn)
    have h0 : g 0 ≤ g x := hg_mono Set.self_mem_Ici hx hx
    simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
    linarith
  let f : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hf_anti : AntitoneOn f (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact ((Real.continuous_exp.comp
        ((continuous_pow 2).div_const 2 |>.neg)).mul Real.continuous_cosh).continuousOn
    · exact ((Real.differentiable_exp.comp
        (((differentiable_pow 2).div_const 2).neg)).mul
        Real.differentiable_cosh).differentiableOn
    · intro u hu
      have hu_nn : 0 ≤ u := by
        rw [interior_Ici] at hu; exact hu.le
      have hd1 : HasDerivAt (fun y => -(y ^ 2 / 2)) (-u) u := by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * u) u := by
          simpa using (hasDerivAt_pow 2 u)
        convert (hsq.div_const 2).neg using 1; ring
      have hd2 : HasDerivAt (fun y => Real.exp (-(y ^ 2 / 2)))
          (Real.exp (-(u ^ 2 / 2)) * (-u)) u := hd1.exp
      have hd : HasDerivAt f
          (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
        convert hd2.mul (Real.hasDerivAt_cosh u) using 1; ring
      rw [hd.deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hsinh_le u hu_nn])
  have hle : f t ≤ f 0 := hf_anti Set.self_mem_Ici ht ht
  simp only [f, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, neg_zero,
    Real.exp_zero, Real.cosh_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (t ^ 2 / 2)).le
  rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul, mul_one] at hmul
  exact hmul

/-- Bilinear expansion $\langle y, T_x z \rangle = \sum_{a < b} x_{ab}(y_a z_b - y_b z_a)$. -/
private theorem tournamentMatrix_inner_eq_sum {d : ℕ} (x : UpperPair d → Bool)
    (y z : EuclideanSpace ℝ (Fin d)) :
    inner ℝ y ((tournamentMatrix x).toEuclideanLin z) =
      ∑ p : UpperPair d, signVal (x p) * (y.ofLp p.1.1 * z.ofLp p.1.2 -
        y.ofLp p.1.2 * z.ofLp p.1.1) := by
  have hinner : inner ℝ y ((tournamentMatrix x).toEuclideanLin z) =
      ∑ a : Fin d, ∑ b : Fin d, tournamentMatrix x a b * (y.ofLp a * z.ofLp b) := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [RCLike.inner_apply]
    change (tournamentMatrix x *ᵥ z.ofLp) a * y.ofLp a = _
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => by ring
  rw [hinner, ← Fintype.sum_prod_type']
  have hdisj : Disjoint (Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2)
      (Finset.univ.filter fun p : Fin d × Fin d => p.2 < p.1) := by
    rw [Finset.disjoint_filter]; intro p _ h1 h2; exact lt_asymm h1 h2
  have hsplit :
      ∑ p : Fin d × Fin d, tournamentMatrix x p.1 p.2 * (y.ofLp p.1 * z.ofLp p.2) =
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
          tournamentMatrix x p.1 p.2 * (y.ofLp p.1 * z.ofLp p.2)) +
        (∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1),
          tournamentMatrix x p.1 p.2 * (y.ofLp p.1 * z.ofLp p.2)) := by
    rw [← Finset.sum_union hdisj]
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp
    have heq : p.1 = p.2 := le_antisymm (not_lt.mp hp.2) (not_lt.mp hp.1)
    rw [heq, tournamentMatrix_diag, zero_mul]
  have hswap :
      ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.2 < p.1),
          tournamentMatrix x p.1 p.2 * (y.ofLp p.1 * z.ofLp p.2) =
        ∑ p ∈ Finset.univ.filter (fun p : Fin d × Fin d => p.1 < p.2),
          -(tournamentMatrix x p.1 p.2 * (y.ofLp p.2 * z.ofLp p.1)) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
    · intro p₁ _ p₂ _ h; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      exact ⟨(q.2, q.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq⟩, rfl⟩
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [tournamentMatrix_apply_of_gt x hp, tournamentMatrix_apply_of_lt x hp]
      ring
  let S : Finset (Fin d × Fin d) := Finset.univ.filter fun p => p.1 < p.2
  let e : UpperPair d ≃ S := Equiv.subtypeEquivRight fun p => by simp [S]
  rw [hsplit, hswap, ← Finset.sum_add_distrib, ← Finset.sum_coe_sort S]
  symm
  refine Fintype.sum_equiv e _ _ fun p => ?_
  change signVal (x p) * (y.ofLp p.1.1 * z.ofLp p.1.2 - y.ofLp p.1.2 * z.ofLp p.1.1) =
    tournamentMatrix x p.1.1 p.1.2 * (y.ofLp p.1.1 * z.ofLp p.1.2) +
    -(tournamentMatrix x p.1.1 p.1.2 * (y.ofLp p.1.2 * z.ofLp p.1.1))
  rw [tournamentMatrix_apply_of_lt x p.2]
  ring

/-- Lagrange's identity gives $\sum_{a < b} (y_a z_b - y_b z_a)^2 \le \|y\|^2 \|z\|^2$. -/
private theorem sum_upperPair_sq_skew_le {d : ℕ} (y z : EuclideanSpace ℝ (Fin d)) :
    ∑ p : UpperPair d, (y.ofLp p.1.1 * z.ofLp p.1.2 - y.ofLp p.1.2 * z.ofLp p.1.1) ^ 2 ≤
      ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
  let M : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun a b => y.ofLp a * z.ofLp b - y.ofLp b * z.ofLp a
  have hM : Mᵀ = -M := by ext a b; simp [M]
  have h1 := sum_sq_skew_eq_two_mul_upperPair hM
  have h2 : ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 =
      2 * (‖y‖ ^ 2 * ‖z‖ ^ 2 - (∑ a : Fin d, y.ofLp a * z.ofLp a) ^ 2) := by
    have hy : ‖y‖ ^ 2 = ∑ a : Fin d, (y.ofLp a) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hz : ‖z‖ ^ 2 = ∑ b : Fin d, (z.ofLp b) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Real.norm_eq_abs]
    have hexp : ∑ a : Fin d, ∑ b : Fin d, (M a b) ^ 2 =
        (∑ a : Fin d, ∑ b : Fin d, (y.ofLp a) ^ 2 * (z.ofLp b) ^ 2) +
        (∑ a : Fin d, ∑ b : Fin d, (y.ofLp b) ^ 2 * (z.ofLp a) ^ 2) -
        2 * (∑ a : Fin d, ∑ b : Fin d, (y.ofLp a * z.ofLp a) * (y.ofLp b * z.ofLp b)) := by
      simp only [M, of_apply, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    have ht1 : ∑ a : Fin d, ∑ b : Fin d, (y.ofLp a) ^ 2 * (z.ofLp b) ^ 2 = ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [hy, hz, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    have ht2 : ∑ a : Fin d, ∑ b : Fin d, (y.ofLp b) ^ 2 * (z.ofLp a) ^ 2 = ‖y‖ ^ 2 * ‖z‖ ^ 2 := by
      rw [Finset.sum_comm]; exact ht1
    have ht3 : ∑ a : Fin d, ∑ b : Fin d, (y.ofLp a * z.ofLp a) * (y.ofLp b * z.ofLp b) =
        (∑ a : Fin d, y.ofLp a * z.ofLp a) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum ..).symm
    rw [hexp, ht1, ht2, ht3]; ring
  have hM_eq : ∑ p : UpperPair d, (M p.1.1 p.1.2) ^ 2 =
      ∑ p : UpperPair d, (y.ofLp p.1.1 * z.ofLp p.1.2 - y.ofLp p.1.2 * z.ofLp p.1.1) ^ 2 := rfl
  nlinarith [sq_nonneg (∑ a : Fin d, y.ofLp a * z.ofLp a)]

/-- Finite Rademacher moment-generating function:
$2^{-|\alpha|} \sum_{x : \alpha \to \mathrm{Bool}} \exp(\sum_p x_p c_p) = \prod_p \cosh(c_p)$. -/
private theorem rademacher_mgf_eq_prod_cosh {α : Type*} [Fintype α] [DecidableEq α] (c : α → ℝ) :
    (∑ x : α → Bool, Real.exp (∑ p : α, signVal (x p) * c p)) /
        (Fintype.card (α → Bool) : ℝ) = ∏ p : α, Real.cosh (c p) := by
  have hprod : ∏ p : α, ∑ b : Bool, Real.exp (signVal b * c p) =
      ∑ x : α → Bool, ∏ p : α, Real.exp (signVal (x p) * c p) :=
    Fintype.prod_sum (fun p b => Real.exp (signVal b * c p))
  have hrhs : ∑ x : α → Bool, ∏ p : α, Real.exp (signVal (x p) * c p) =
      ∑ x : α → Bool, Real.exp (∑ p : α, signVal (x p) * c p) := by
    refine Finset.sum_congr rfl fun x _ => (Real.exp_sum ..).symm
  have hlhs : ∏ p : α, ∑ b : Bool, Real.exp (signVal b * c p) =
      (2 : ℝ) ^ Fintype.card α * ∏ p : α, Real.cosh (c p) := by
    have hterm : ∀ p : α, ∑ b : Bool, Real.exp (signVal b * c p) = 2 * Real.cosh (c p) := by
      intro p
      rw [Fintype.sum_bool, signVal_true, signVal_false, one_mul, neg_one_mul, Real.cosh_eq]
      ring
    simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hcard : (Fintype.card (α → Bool) : ℝ) = (2 : ℝ) ^ Fintype.card α := by
    rw [Fintype.card_fun, Fintype.card_bool]; push_cast; rfl
  rw [← hrhs, ← hprod, hlhs, hcard]
  have hpos : (2 : ℝ) ^ Fintype.card α ≠ 0 := by positivity
  exact mul_div_cancel_left₀ _ hpos

/-- Net discretization of the real $\ell^2$ operator norm on a $1/4$-net of $B_2^d$:
if $\langle y, A z \rangle \le M$ for all $y, z \in \mathcal{N}$,
  then $\|A\|_{\mathrm{op}} \le 2 M$. -/
private theorem l2_opNorm_le_two_mul_of_quarter_net {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    {𝒩 : Finset (EuclideanSpace ℝ (Fin d))}
    (h𝒩_norm : ∀ y ∈ 𝒩, ‖y‖ ≤ 1)
    (h𝒩_cov : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1, ∃ y ∈ 𝒩, ‖x - y‖ ≤ 1 / 4)
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ y ∈ 𝒩, ∀ z ∈ 𝒩, inner ℝ y (A.toEuclideanLin z) ≤ M) :
    ‖A‖ ≤ 2 * M := by
  have hstep : ‖A‖ ≤ M + (1 / 2 : ℝ) * ‖A‖ := by
    have hnn : 0 ≤ M + (1 / 2 : ℝ) * ‖A‖ := by linarith [norm_nonneg A]
    rw [Matrix.l2_opNorm_def] at hnn ⊢
    refine ContinuousLinearMap.opNorm_le_bound _ hnn fun v => ?_
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
      let v1 : EuclideanSpace ℝ (Fin d) := ‖v‖⁻¹ • v
      have hv1_norm : ‖v1‖ = 1 := by
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
      let w := A.toEuclideanLin v1
      have hw_le : ‖w‖ ≤ M + (1 / 2 : ℝ) * ‖A‖ := by
        by_cases hw : w = 0
        · rw [hw, norm_zero]; linarith [norm_nonneg A]
        · have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
          let u : EuclideanSpace ℝ (Fin d) := ‖w‖⁻¹ • w
          have hu_norm : ‖u‖ = 1 := by
            rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hw_pos.ne']
          have hu_inner : inner ℝ u w = ‖w‖ := by
            rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq, sq, ← mul_assoc,
              inv_mul_cancel₀ hw_pos.ne', one_mul]
          obtain ⟨y, hy𝒩, huy⟩ := h𝒩_cov u (by simp [Metric.mem_closedBall, hu_norm])
          obtain ⟨z, hz𝒩, hvz⟩ := h𝒩_cov v1 (by simp [Metric.mem_closedBall, hv1_norm])
          have hdecomp : inner ℝ u (A.toEuclideanLin v1) =
              inner ℝ y (A.toEuclideanLin z) +
              inner ℝ (u - y) (A.toEuclideanLin v1) +
              inner ℝ y (A.toEuclideanLin (v1 - z)) := by
            rw [map_sub, inner_sub_right, inner_sub_left]
            ring
          have hlin_le : ∀ x : EuclideanSpace ℝ (Fin d), ‖A.toEuclideanLin x‖ ≤ ‖A‖ * ‖x‖ := by
            intro x
            rw [Matrix.l2_opNorm_def]
            exact ContinuousLinearMap.le_opNorm
              ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) x
          have h1 : inner ℝ y (A.toEuclideanLin z) ≤ M := hM y hy𝒩 z hz𝒩
          have h2 : inner ℝ (u - y) (A.toEuclideanLin v1) ≤ (1 / 4 : ℝ) * ‖A‖ := by
            calc
              inner ℝ (u - y) (A.toEuclideanLin v1)
                ≤ ‖u - y‖ * ‖A.toEuclideanLin v1‖ := real_inner_le_norm _ _
              _ ≤ (1 / 4 : ℝ) * (‖A‖ * ‖v1‖) :=
                    mul_le_mul huy (hlin_le v1) (norm_nonneg _) (by norm_num)
              _ = (1 / 4 : ℝ) * ‖A‖ := by rw [hv1_norm, mul_one]
          have h3 : inner ℝ y (A.toEuclideanLin (v1 - z)) ≤ (1 / 4 : ℝ) * ‖A‖ := by
            calc
              inner ℝ y (A.toEuclideanLin (v1 - z))
                ≤ ‖y‖ * ‖A.toEuclideanLin (v1 - z)‖ := real_inner_le_norm _ _
              _ ≤ 1 * (‖A‖ * ‖v1 - z‖) :=
                    mul_le_mul (h𝒩_norm y hy𝒩) (hlin_le (v1 - z)) (norm_nonneg _) (by norm_num)
              _ ≤ 1 * (‖A‖ * (1 / 4 : ℝ)) :=
                    mul_le_mul_of_nonneg_left
                      (mul_le_mul_of_nonneg_left hvz (norm_nonneg A)) (by norm_num)
              _ = (1 / 4 : ℝ) * ‖A‖ := by ring
          have hw_eq : ‖w‖ = inner ℝ u (A.toEuclideanLin v1) := hu_inner.symm
          linarith
      have hscale : ‖((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) A) v‖ =
          ‖w‖ * ‖v‖ := by
        have hv_eq : v = ‖v‖ • v1 := by
          simp only [v1, smul_smul, mul_inv_cancel₀ hv_pos.ne', one_smul]
        conv_lhs => rw [hv_eq]
        rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos hv_pos, mul_comm]
        rfl
      rw [hscale]
      exact mul_le_mul_of_nonneg_right hw_le hv_pos.le
  linarith

/-- **Random tournament spectral concentration** (Vershynin Theorem 4.4.5, Supplemental Material
§SIII): over uniformly random sign patterns $x \in \{\pm 1\}^{\binom{d}{2}}$ ($d \ge 1$), the
event $\sqrt{d - 1} \le \|T_x\|_{\mathrm{op}} \le 8 \sqrt{d}$ holds with probability at least
$1 - e^{-d}$. -/
theorem random_tournament_opNorm_concentration {d : ℕ} (hd : 1 ≤ d) :
    ((Finset.univ.filter fun x : UpperPair d → Bool =>
        Real.sqrt ((d : ℝ) - 1) ≤ ‖tournamentMatrix x‖ ∧
        ‖tournamentMatrix x‖ ≤ 8 * Real.sqrt (d : ℝ)).card : ℝ) /
      (Fintype.card (UpperPair d → Bool) : ℝ) ≥ 1 - Real.exp (-(d : ℝ)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hcard_pos : (0 : ℝ) < Fintype.card (UpperPair d → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]; positivity
  have hcov_lt :
      Cslib.Metric.internalCoveringNumber
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (1 / 4) < ⊤ :=
    Cslib.Metric.internalCoveringNumber_lt_top_of_totallyBounded
      (isCompact_closedBall _ _).totallyBounded (by norm_num)
  obtain ⟨𝒩, h𝒩_card_eq, h𝒩_sub, h𝒩_cov_dist⟩ :=
    Cslib.Metric.exists_internalCover_of_lt_top hcov_lt
  have h𝒩_norm : ∀ y ∈ 𝒩, ‖y‖ ≤ 1 := fun y hy => by
    simpa [Metric.mem_closedBall, dist_zero_right] using h𝒩_sub y hy
  have h𝒩_cov : ∀ x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1,
      ∃ y ∈ 𝒩, ‖x - y‖ ≤ 1 / 4 := fun x hx => by
    obtain ⟨y, hy, hxy⟩ := h𝒩_cov_dist x hx
    exact ⟨y, hy, by rwa [← dist_eq_norm]⟩
  have h𝒩_card9 : (𝒩.card : ℝ) ≤ (9 : ℝ) ^ d := by
    have hle := Cslib.Metric.internalCoveringNumber_closedBall_toNat_le
      (0 : EuclideanSpace ℝ (Fin d)) (R := 1) (ε := 1 / 4) (by norm_num) (by norm_num)
    have htoNat :
        (Cslib.Metric.internalCoveringNumber
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) 1) (1 / 4)).toNat = 𝒩.card := by
      rw [← h𝒩_card_eq, ENat.toNat_natCast]
    rw [htoNat, finrank_euclideanSpace_fin] at hle
    have h9 : (1 : ℝ) + 2 * 1 / (1 / 4) = 9 := by norm_num
    rwa [h9] at hle
  let s : ℝ := 4 * Real.sqrt (d : ℝ)
  have hs_nn : 0 ≤ s := by positivity
  -- Tail bound for each fixed net pair `(y, z) ∈ 𝒩 × 𝒩`.
  have hpair_tail : ∀ y ∈ 𝒩, ∀ z ∈ 𝒩,
      ((Finset.univ.filter fun x : UpperPair d → Bool =>
          s < inner ℝ y ((tournamentMatrix x).toEuclideanLin z)).card : ℝ) /
        (Fintype.card (UpperPair d → Bool) : ℝ) ≤ Real.exp (-(8 * (d : ℝ))) := by
    intro y hy z hz
    let c : UpperPair d → ℝ := fun p =>
      y.ofLp p.1.1 * z.ofLp p.1.2 - y.ofLp p.1.2 * z.ofLp p.1.1
    have hc_sq : ∑ p : UpperPair d, (c p) ^ 2 ≤ 1 := by
      have h1 := sum_upperPair_sq_skew_le y z
      have hy1 : ‖y‖ ^ 2 ≤ 1 := by nlinarith [h𝒩_norm y hy, norm_nonneg y]
      have hz1 : ‖z‖ ^ 2 ≤ 1 := by nlinarith [h𝒩_norm z hz, norm_nonneg z]
      nlinarith [sq_nonneg ‖y‖, sq_nonneg ‖z‖]
    -- Exponential Markov bound at `t = s`.
    have hmarkov :
        Real.exp (s ^ 2) *
          ((Finset.univ.filter fun x : UpperPair d → Bool =>
            s < inner ℝ y ((tournamentMatrix x).toEuclideanLin z)).card : ℝ) ≤
          ∑ x : UpperPair d →
            Bool, Real.exp (s * inner ℝ y ((tournamentMatrix x).toEuclideanLin z)) := by
      have hsum_filt :
          Real.exp (s ^ 2) *
            ((Finset.univ.filter fun x : UpperPair d → Bool =>
              s < inner ℝ y ((tournamentMatrix x).toEuclideanLin z)).card : ℝ) =
            ∑ _x ∈ Finset.univ.filter (fun x : UpperPair d → Bool =>
              s < inner ℝ y ((tournamentMatrix x).toEuclideanLin z)), Real.exp (s ^ 2) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      rw [hsum_filt]
      calc
        ∑ _x ∈ Finset.univ.filter (fun x : UpperPair d → Bool =>
              s < inner ℝ y ((tournamentMatrix x).toEuclideanLin z)), Real.exp (s ^ 2)
          ≤ ∑ x ∈ Finset.univ.filter (fun x : UpperPair d → Bool =>
              s < inner ℝ y ((tournamentMatrix x).toEuclideanLin z)),
              Real.exp (s * inner ℝ y ((tournamentMatrix x).toEuclideanLin z)) := by
              refine Finset.sum_le_sum fun x hx => ?_
              have hlt : s < inner ℝ y ((tournamentMatrix x).toEuclideanLin z) :=
                (Finset.mem_filter.mp hx).2
              exact Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ ∑ x : UpperPair d → Bool,
              Real.exp (s * inner ℝ y ((tournamentMatrix x).toEuclideanLin z)) := by
              refine Finset.sum_le_univ_sum_of_nonneg fun x => (Real.exp_pos _).le
    have hmgf :
        (∑ x : UpperPair d → Bool,
          Real.exp (s * inner ℝ y ((tournamentMatrix x).toEuclideanLin z))) /
          (Fintype.card (UpperPair d → Bool) : ℝ) ≤ Real.exp (s ^ 2 / 2) := by
      have hrewrite : ∀ x : UpperPair d → Bool,
          s * inner ℝ y ((tournamentMatrix x).toEuclideanLin z) =
            ∑ p : UpperPair d, signVal (x p) * (s * c p) := by
        intro x
        rw [tournamentMatrix_inner_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by dsimp only [c]; ring
      simp_rw [hrewrite]
      rw [rademacher_mgf_eq_prod_cosh (fun p => s * c p)]
      calc
        ∏ p : UpperPair d, Real.cosh (s * c p)
          ≤ ∏ p : UpperPair d, Real.exp ((s * c p) ^ 2 / 2) := by
              refine Finset.prod_le_prod₀ (fun p _ => (Real.cosh_pos _).le) fun p _ =>
                cosh_le_exp_half_sq _
        _ = Real.exp (∑ p : UpperPair d, (s * c p) ^ 2 / 2) := (Real.exp_sum ..).symm
        _ ≤ Real.exp (s ^ 2 / 2) := by
              apply Real.exp_le_exp.mpr
              have hfactor : ∑ p : UpperPair d, (s * c p) ^ 2 / 2 =
                  (s ^ 2 / 2) * ∑ p : UpperPair d, (c p) ^ 2 := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun p _ => by ring
              rw [hfactor]
              nlinarith [sq_nonneg s]
    have hs2 : s ^ 2 = 16 * (d : ℝ) := by
      dsimp only [s]; rw [mul_pow, Real.sq_sqrt hd_pos.le]; ring
    have hdiv :
        Real.exp (s ^ 2) *
          (((Finset.univ.filter fun x : UpperPair d → Bool =>
            s < inner ℝ y ((tournamentMatrix x).toEuclideanLin z)).card : ℝ) /
          (Fintype.card (UpperPair d → Bool) : ℝ)) ≤ Real.exp (s ^ 2 / 2) := by
      rw [← mul_div_assoc]
      exact le_trans (div_le_div_of_nonneg_right hmarkov hcard_pos.le) hmgf
    have hmul := mul_le_mul_of_nonneg_left hdiv (Real.exp_pos (-(s ^ 2))).le
    rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul,
      ← Real.exp_add] at hmul
    have hexp_eq : -(s ^ 2) + s ^ 2 / 2 = -(8 * (d : ℝ)) := by rw [hs2]; ring
    rwa [hexp_eq] at hmul
  -- Union bound over `𝒩 × 𝒩` for the complement (bad) event.
  let bad : Finset (UpperPair d → Bool) :=
    Finset.univ.filter fun x => ¬ (Real.sqrt ((d : ℝ) - 1) ≤ ‖tournamentMatrix x‖ ∧
      ‖tournamentMatrix x‖ ≤ 8 * Real.sqrt (d : ℝ))
  have hbad_sub : bad ⊆
      (𝒩 ×ˢ 𝒩).biUnion fun p =>
        Finset.univ.filter fun x : UpperPair d → Bool =>
          s < inner ℝ p.1 ((tournamentMatrix x).toEuclideanLin p.2) := by
    intro x hx
    simp only [bad, Finset.mem_filter, Finset.mem_univ, true_and] at hx
    have hlow := sqrt_sub_one_le_tournamentMatrix_opNorm hd x
    have hhi : ¬ (‖tournamentMatrix x‖ ≤ 8 * Real.sqrt (d : ℝ)) := fun h => hx ⟨hlow, h⟩
    by_contra hnot
    apply hhi
    have hall : ∀ y ∈ 𝒩, ∀ z ∈ 𝒩, inner ℝ y ((tournamentMatrix x).toEuclideanLin z) ≤ s := by
      intro y hy z hz
      by_contra hgt
      push Not at hgt
      apply hnot
      rw [Finset.mem_biUnion]
      exact ⟨(y, z), Finset.mem_product.mpr ⟨hy, hz⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩⟩
    have hle := l2_opNorm_le_two_mul_of_quarter_net (tournamentMatrix x) h𝒩_norm h𝒩_cov hs_nn hall
    have h2s : 2 * s = 8 * Real.sqrt (d : ℝ) := by dsimp only [s]; ring
    linarith
  have hbad_card :
      (bad.card : ℝ) / (Fintype.card (UpperPair d → Bool) : ℝ) ≤
        ((𝒩.card : ℝ) ^ 2) * Real.exp (-(8 * (d : ℝ))) := by
    have h1 : (bad.card : ℝ) ≤
        ∑ p ∈ 𝒩 ×ˢ 𝒩,
          ((Finset.univ.filter fun x : UpperPair d → Bool =>
            s < inner ℝ p.1 ((tournamentMatrix x).toEuclideanLin p.2)).card : ℝ) := by
      have hnat : bad.card ≤
          ∑ p ∈ 𝒩 ×ˢ 𝒩,
            (Finset.univ.filter fun x : UpperPair d → Bool =>
              s < inner ℝ p.1 ((tournamentMatrix x).toEuclideanLin p.2)).card :=
        le_trans (Finset.card_le_card hbad_sub) Finset.card_biUnion_le
      exact_mod_cast hnat
    calc
      (bad.card : ℝ) / (Fintype.card (UpperPair d → Bool) : ℝ)
        ≤ (∑ p ∈ 𝒩 ×ˢ 𝒩,
            ((Finset.univ.filter fun x : UpperPair d → Bool =>
              s < inner ℝ p.1 ((tournamentMatrix x).toEuclideanLin p.2)).card : ℝ)) /
            (Fintype.card (UpperPair d → Bool) : ℝ) :=
            div_le_div_of_nonneg_right h1 hcard_pos.le
      _ = ∑ p ∈ 𝒩 ×ˢ 𝒩,
            ((Finset.univ.filter fun x : UpperPair d → Bool =>
              s < inner ℝ p.1 ((tournamentMatrix x).toEuclideanLin p.2)).card : ℝ) /
            (Fintype.card (UpperPair d → Bool) : ℝ) := Finset.sum_div ..
      _ ≤ ∑ _p ∈ 𝒩 ×ˢ 𝒩, Real.exp (-(8 * (d : ℝ))) := by
            refine Finset.sum_le_sum fun p hp => ?_
            rcases Finset.mem_product.mp hp with ⟨hy, hz⟩
            exact hpair_tail p.1 hy p.2 hz
      _ = ((𝒩.card : ℝ) ^ 2) * Real.exp (-(8 * (d : ℝ))) := by
            rw [Finset.sum_const, Finset.card_product, nsmul_eq_mul, Nat.cast_mul, sq]
  -- Bound `81^d * exp(-8d) ≤ exp(-d)` since `81 < e^7`.
  have h81_le : (81 : ℝ) * Real.exp (-7) ≤ 1 := by
    have he : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have he7 : (2.7 : ℝ) ^ 7 < Real.exp 7 := by
      have h7 : Real.exp 7 = (Real.exp 1) ^ 7 := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h7]
      exact pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    have h81_lt : (81 : ℝ) < Real.exp 7 := lt_trans (by norm_num) he7
    have hmul := mul_le_mul_of_nonneg_right h81_lt.le (Real.exp_pos (-7)).le
    rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul
  have hbad_le_exp :
      (bad.card : ℝ) / (Fintype.card (UpperPair d → Bool) : ℝ) ≤ Real.exp (-(d : ℝ)) := by
    have h9sq : (𝒩.card : ℝ) ^ 2 ≤ (81 : ℝ) ^ d := by
      calc
        (𝒩.card : ℝ) ^ 2 ≤ ((9 : ℝ) ^ d) ^ 2 := by
            nlinarith [h𝒩_card9, Nat.cast_nonneg (α := ℝ) 𝒩.card]
        _ = (9 ^ 2 : ℝ) ^ d := by rw [← pow_mul, mul_comm, pow_mul]
        _ = (81 : ℝ) ^ d := by norm_num
    have hexp_split : Real.exp (-(8 * (d : ℝ))) = (Real.exp (-7)) ^ d * Real.exp (-(d : ℝ)) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    calc
      (bad.card : ℝ) / (Fintype.card (UpperPair d → Bool) : ℝ)
        ≤ (81 : ℝ) ^ d * Real.exp (-(8 * (d : ℝ))) :=
            le_trans hbad_card (mul_le_mul_of_nonneg_right h9sq (Real.exp_pos _).le)
      _ = ((81 : ℝ) * Real.exp (-7)) ^ d * Real.exp (-(d : ℝ)) := by
            rw [hexp_split, mul_pow, mul_assoc]
      _ ≤ 1 ^ d * Real.exp (-(d : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
            exact pow_le_pow_left₀ (by positivity) h81_le d
      _ = Real.exp (-(d : ℝ)) := by rw [one_pow, one_mul]
  -- Complement identity: `good.card + bad.card = card`.
  have hcomp :
      ((Finset.univ.filter fun x : UpperPair d → Bool =>
          Real.sqrt ((d : ℝ) - 1) ≤ ‖tournamentMatrix x‖ ∧
          ‖tournamentMatrix x‖ ≤ 8 * Real.sqrt (d : ℝ)).card : ℝ) + (bad.card : ℝ) =
        (Fintype.card (UpperPair d → Bool) : ℝ) := by
    have hnat := Finset.card_filter_add_card_filter_not (s :=
      (Finset.univ : Finset (UpperPair d → Bool)))
      (p := fun x => Real.sqrt ((d : ℝ) - 1) ≤ ‖tournamentMatrix x‖ ∧
        ‖tournamentMatrix x‖ ≤ 8 * Real.sqrt (d : ℝ))
    rw [Finset.card_univ] at hnat
    rw [← Nat.cast_add]
    exact congrArg (Nat.cast (R := ℝ)) hnat
  have hgood_eq :
      ((Finset.univ.filter fun x : UpperPair d → Bool =>
          Real.sqrt ((d : ℝ) - 1) ≤ ‖tournamentMatrix x‖ ∧
          ‖tournamentMatrix x‖ ≤ 8 * Real.sqrt (d : ℝ)).card : ℝ) /
        (Fintype.card (UpperPair d → Bool) : ℝ) =
        1 - (bad.card : ℝ) / (Fintype.card (UpperPair d → Bool) : ℝ) := by
    field_simp [hcard_pos.ne']
    linarith
  linarith

/-- **Typical Majorana sign-pattern margin concentration** (Main text §"Exact worst-case margin",
Supplemental Material Eq. (S21)): for $n \ge 1$ and any nonempty Majorana realization $\gamma$,
over uniformly random sign patterns $x \in \{\pm 1\}^{\binom{2n}{2}}$, the event
$$\frac{1}{8\sqrt{2n}} \le \delta_x \le \frac{1}{\sqrt{2n - 1}}$$
holds with probability at least $1 - e^{-2n}$ (establishing $\delta_x = \Theta(n^{-1/2})$
with high probability, in contrast to the universal worst-case bottleneck
$\Delta_{\mathrm{Maj}}(n) = \tan(\pi / (4n)) = \Theta(n^{-1})$). -/
theorem typical_majorana_margin_concentration {n : ℕ} (hn : 1 ≤ n)
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (γ : MajoranaSystem n ι) :
    ((Finset.univ.filter fun x : UpperPair (2 * n) → Bool =>
        1 / (8 * Real.sqrt (2 * (n : ℝ))) ≤ majoranaTargetMargin hn γ x ∧
        majoranaTargetMargin hn γ x ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1)).card : ℝ) /
      (Fintype.card (UpperPair (2 * n) → Bool) : ℝ) ≥ 1 - Real.exp (-(2 * (n : ℝ))) := by
  have hd : 1 ≤ 2 * n := by omega
  have hconc := random_tournament_opNorm_concentration hd
  have hcard_pos : (0 : ℝ) < Fintype.card (UpperPair (2 * n) → Bool) := by
    rw [Fintype.card_fun, Fintype.card_bool]; positivity
  have hsub :
      (Finset.univ.filter fun x : UpperPair (2 * n) → Bool =>
        Real.sqrt (((2 * n : ℕ) : ℝ) - 1) ≤ ‖tournamentMatrix x‖ ∧
        ‖tournamentMatrix x‖ ≤ 8 * Real.sqrt ((2 * n : ℕ) : ℝ)) ⊆
      (Finset.univ.filter fun x : UpperPair (2 * n) → Bool =>
        1 / (8 * Real.sqrt (2 * (n : ℝ))) ≤ majoranaTargetMargin hn γ x ∧
        majoranaTargetMargin hn γ x ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1)) := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    refine ⟨?_, (majoranaTargetMargin_le_inv_sqrt hn γ x).1⟩
    have hTpos : 0 < ‖tournamentMatrix x‖ := by
      have hne := tournamentMatrix_ne_zero (by omega : 2 ≤ 2 * n) x
      exact norm_pos_iff.mpr hne
    have hhi : ‖tournamentMatrix x‖ ≤ 8 * Real.sqrt (2 * (n : ℝ)) := by
      simpa [Nat.cast_mul, Nat.cast_ofNat] using hx.2
    have hinv : 1 / (8 * Real.sqrt (2 * (n : ℝ))) ≤ ‖tournamentMatrix x‖⁻¹ := by
      rw [one_div]
      exact inv_anti₀ hTpos hhi
    exact le_trans hinv (inv_opNorm_le_majoranaTargetMargin hn γ x)
  have hcard_le :
      ((Finset.univ.filter fun x : UpperPair (2 * n) → Bool =>
        Real.sqrt (((2 * n : ℕ) : ℝ) - 1) ≤ ‖tournamentMatrix x‖ ∧
        ‖tournamentMatrix x‖ ≤ 8 * Real.sqrt ((2 * n : ℕ) : ℝ)).card : ℝ) ≤
      ((Finset.univ.filter fun x : UpperPair (2 * n) → Bool =>
        1 / (8 * Real.sqrt (2 * (n : ℝ))) ≤ majoranaTargetMargin hn γ x ∧
        majoranaTargetMargin hn γ x ≤ 1 / Real.sqrt (2 * (n : ℝ) - 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hdiv_le := div_le_div_of_nonneg_right hcard_le hcard_pos.le
  have hcast : ((2 * n : ℕ) : ℝ) = 2 * (n : ℝ) := by push_cast; rfl
  rw [hcast] at hconc hdiv_le
  linarith

end Papers.arxiv_2608_25151
