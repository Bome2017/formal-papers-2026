module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manon Blanc, Prateek Dwivedi, Magnus Rahbek
   Dalgaard Hansen, Nutan Limaye, Meena Mahajan, "Tight Lower Bounds for Algebraic Communication
   and Applications", arXiv:2609.17082, https://arxiv.org/abs/2609.17082. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_17082.Defs
public import TauCeti.Analysis.Analytic.Submanifold.Basic

import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.SchwartzZippel
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Analytic.Inverse
import TauCeti.Geometry.RealAlgebraic.CAD.Basic
import TauCeti.Geometry.RealAlgebraic.Semialgebraic.Dimension.Projection
import TauCeti.RingTheory.KrullDimension.FiniteType
import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Algebraic-Geometric and Analytic Preliminaries (§2, Fact 5.3)

This module proves the foundational geometric, algebraic, and probabilistic lemmas of
`arXiv:2609.17082` under standard Lean axioms:

* **Euclidean boundary vs. topological frontier (Definition 2.2, `main.tex:376-382`)**:
  `euclideanBoundary_eq_frontier` and `euclideanBoundaryXY_eq_frontier`.
* **Proposition 2.3 (`prop:real_hypersurface`, `main.tex:388-402`)**:
  * Complex hypersurface dimension: `complexAlgDim_zeroSet_of_irreducible` and
    `complexAlgDimXY_zeroSetXY_of_irreducible`.
  * Real hypersurface dimension & local non-singular chart: `semialgebraicDim_zeroSet_le`,
    `exists_isAnalyticChart_zeroSet_of_grad_ne_zero`, `semialgebraicDim_zeroSet_inter_isOpen_eq`,
    `semialgebraicDim_zeroSet_of_exists_grad_ne_zero`.
  * Smooth / real-analytic hypersurface structure when $\nabla p(x) \neq 0$ on $V(p)$:
    `isAnalyticSubmanifold_zeroSet_of_forall_grad_ne_zero`.
* **Proposition 2.4 (`prop:no-dimension-reducing-injection`, `main.tex:407-411`)**:
  `not_injOn_mvPolynomial_real` and `not_injOn_mvPolynomial_complex`.
* **Lemma 2.5 (`lem:pit`, `main.tex:415-424`)**:
  `polynomial_identity_testing_bound` (Schwartz–Zippel grid zero-probability bound).
* **Fact 5.3 (`fact:dim-red`, `main.tex:1393-1398`)**:
  `semialgebraicDimXY_zeroSetXY_inter_le` (over $\mathbb{R}$) and
  `complexAlgDimXY_zeroSetXY_inter_le` (over $\mathbb{C}$).
-/

public section

namespace Papers.arxiv_2609_17082

open scoped BigOperators Topology
open Set Filter MvPolynomial

/-! ### Euclidean boundary equals topological frontier (Definition 2.2) -/

/-- Any open Euclidean ball $B_r(x)$ is contained in the open $L^\infty$ ball `Metric.ball x r`. -/
private theorem euclBall_subset_ball {N : ℕ} (x : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    euclBall x r ⊆ Metric.ball x r := by
  intro y hy
  rw [mem_euclBall] at hy
  rw [Metric.mem_ball, dist_pi_lt_iff hr]
  intro i
  have hle : (y i - x i) ^ 2 ≤ ∑ j : Fin N, (y j - x j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j - x j)) (Finset.mem_univ i)
  have habs : |y i - x i| ≤ Real.sqrt (∑ j : Fin N, (y j - x j) ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  simpa [Real.dist_eq] using habs.trans_lt hy

/-- Every open Euclidean ball $B_r(x)$ ($r > 0$) contains an open $L^\infty$ ball of positive
radius. -/
private theorem exists_ball_subset_euclBall {N : ℕ} (x : Fin N → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.ball x δ ⊆ euclBall x r := by
  refine ⟨r / (Real.sqrt (N + 1) + 1), div_pos hr (by positivity), fun y hy ↦ ?_⟩
  have hpos : 0 < r / (Real.sqrt (N + 1) + 1) := div_pos hr (by positivity)
  rw [Metric.mem_ball, dist_pi_lt_iff hpos] at hy
  rw [mem_euclBall]
  set δ := r / (Real.sqrt (N + 1) + 1)
  have hsum : ∑ i : Fin N, (y i - x i) ^ 2 ≤ (N : ℝ) * δ ^ 2 := by
    calc ∑ i : Fin N, (y i - x i) ^ 2
        ≤ ∑ _i : Fin N, δ ^ 2 := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hi : |y i - x i| < δ := by simpa [Real.dist_eq] using hy i
          nlinarith [abs_nonneg (y i - x i), sq_abs (y i - x i)]
      _ = (N : ℝ) * δ ^ 2 := by simp
  have hlt : (N : ℝ) * δ ^ 2 < r ^ 2 := by
    have h1 : Real.sqrt N < Real.sqrt (N + 1) + 1 := by
      have : Real.sqrt N ≤ Real.sqrt (N + 1) := Real.sqrt_le_sqrt (by linarith)
      linarith
    have hδ_lt : Real.sqrt N * δ < r := by
      dsimp [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [hr, Real.sqrt_nonneg N]
    have hsq : (Real.sqrt N * δ) ^ 2 < r ^ 2 := by
      nlinarith [mul_nonneg (Real.sqrt_nonneg N) hpos.le]
    rwa [mul_pow, Real.sq_sqrt (Nat.cast_nonneg N)] at hsq
  exact (Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
    (hsum.trans_lt hlt)).trans_eq (Real.sqrt_sq hr.le)

/-- `euclideanBoundary S` coincides with the topological `frontier S` on $\mathbb{R}^N$. -/
theorem euclideanBoundary_eq_frontier {N : ℕ} (S : Set (Fin N → ℝ)) :
    euclideanBoundary S = frontier S := by
  ext x
  rw [frontier, Set.mem_sdiff, Metric.mem_closure_iff, mem_interior_iff_mem_nhds,
    Metric.mem_nhds_iff]
  simp only [mem_euclideanBoundary_iff, not_exists, not_and]
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε hsub ↦ ?_⟩, fun ⟨hcl, hint⟩ r hr ↦ ?_⟩
  · obtain ⟨y, hyB, hyS⟩ := (h ε hε).1
    exact ⟨y, hyS, Metric.mem_ball'.mp (euclBall_subset_ball x hε hyB)⟩
  · obtain ⟨y, hyB, hySc⟩ := (h ε hε).2
    exact hySc (hsub (euclBall_subset_ball x hε hyB))
  · obtain ⟨δ, hδ, hsub⟩ := exists_ball_subset_euclBall x hr
    obtain ⟨y, hyS, hyB⟩ := hcl δ hδ
    have hy_in : y ∈ euclBall x r := hsub (Metric.mem_ball'.mpr hyB)
    have hnot : ¬ Metric.ball x δ ⊆ S := hint δ hδ
    rw [not_subset] at hnot
    obtain ⟨z, hzB, hzSc⟩ := hnot
    exact ⟨⟨y, hy_in, hyS⟩, ⟨z, hsub hzB, hzSc⟩⟩

/-- `euclideanBoundaryXY S` coincides with the topological `frontier S` on
$\mathbb{R}^n \times \mathbb{R}^n$. -/
theorem euclideanBoundaryXY_eq_frontier {n : ℕ} (S : Set ((Fin n → ℝ) × (Fin n → ℝ))) :
    euclideanBoundaryXY S = frontier S := by
  ext u
  rw [frontier, Set.mem_sdiff, Metric.mem_closure_iff, mem_interior_iff_mem_nhds,
    Metric.mem_nhds_iff]
  simp only [mem_euclideanBoundaryXY_iff, not_exists, not_and]
  have hball_sub (r : ℝ) (hr : 0 < r) : euclBallXY u r ⊆ Metric.ball u r := by
    intro v hv
    rw [mem_euclBallXY] at hv
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
    have hsum1_nn : 0 ≤ ∑ i : Fin n, (v.1 i - u.1 i) ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have hsum2_nn : 0 ≤ ∑ j : Fin n, (v.2 j - u.2 j) ^ 2 :=
      Finset.sum_nonneg fun j _ ↦ sq_nonneg _
    refine ⟨dist_pi_lt_iff hr |>.mpr fun i ↦ ?_, dist_pi_lt_iff hr |>.mpr fun j ↦ ?_⟩
    · have hle : (v.1 i - u.1 i) ^ 2 ≤
          (∑ k : Fin n, (v.1 k - u.1 k) ^ 2) + ∑ l : Fin n, (v.2 l - u.2 l) ^ 2 :=
        le_add_of_le_of_nonneg
          (Finset.single_le_sum (f := fun k : Fin n ↦ (v.1 k - u.1 k) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)) hsum2_nn
      have habs : |v.1 i - u.1 i| ≤
          Real.sqrt ((∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
      simpa [Real.dist_eq] using habs.trans_lt hv
    · have hle : (v.2 j - u.2 j) ^ 2 ≤
          (∑ k : Fin n, (v.1 k - u.1 k) ^ 2) + ∑ l : Fin n, (v.2 l - u.2 l) ^ 2 :=
        le_add_of_nonneg_of_le hsum1_nn
          (Finset.single_le_sum (f := fun l : Fin n ↦ (v.2 l - u.2 l) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j))
      have habs : |v.2 j - u.2 j| ≤
          Real.sqrt ((∑ k, (v.1 k - u.1 k) ^ 2) + ∑ l, (v.2 l - u.2 l) ^ 2) := by
        rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hle
      simpa [Real.dist_eq] using habs.trans_lt hv
  have hex_sub (r : ℝ) (hr : 0 < r) : ∃ δ : ℝ, 0 < δ ∧ Metric.ball u δ ⊆ euclBallXY u r := by
    let δ := r / (Real.sqrt (2 * n + 1) + 1)
    have hδ : 0 < δ := div_pos hr (by positivity)
    refine ⟨δ, hδ, fun v hv ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hv
    have hv1 := (dist_pi_lt_iff hδ).mp hv.1
    have hv2 := (dist_pi_lt_iff hδ).mp hv.2
    rw [mem_euclBallXY]
    have hs1 : ∑ i : Fin n, (v.1 i - u.1 i) ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
      calc ∑ i : Fin n, (v.1 i - u.1 i) ^ 2
          ≤ ∑ _i : Fin n, δ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : |v.1 i - u.1 i| < δ := by simpa [Real.dist_eq] using hv1 i
            nlinarith [abs_nonneg (v.1 i - u.1 i), sq_abs (v.1 i - u.1 i)]
        _ = (n : ℝ) * δ ^ 2 := by simp
    have hs2 : ∑ j : Fin n, (v.2 j - u.2 j) ^ 2 ≤ (n : ℝ) * δ ^ 2 := by
      calc ∑ j : Fin n, (v.2 j - u.2 j) ^ 2
          ≤ ∑ _j : Fin n, δ ^ 2 := Finset.sum_le_sum fun j _ ↦ by
            have hj : |v.2 j - u.2 j| < δ := by simpa [Real.dist_eq] using hv2 j
            nlinarith [abs_nonneg (v.2 j - u.2 j), sq_abs (v.2 j - u.2 j)]
        _ = (n : ℝ) * δ ^ 2 := by simp
    have hlt : (2 * (n : ℝ)) * δ ^ 2 < r ^ 2 := by
      have h1 : Real.sqrt (2 * n) < Real.sqrt (2 * n + 1) + 1 := by
        have : Real.sqrt (2 * n) ≤ Real.sqrt (2 * n + 1) := Real.sqrt_le_sqrt (by linarith)
        linarith
      have hδ_lt : Real.sqrt (2 * n) * δ < r := by
        dsimp [δ]
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [hr, Real.sqrt_nonneg (2 * n)]
      have hsq : (Real.sqrt (2 * n) * δ) ^ 2 < r ^ 2 := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg (2 * n)) hδ.le]
      rwa [mul_pow, Real.sq_sqrt (by positivity)] at hsq
    have htot : (∑ i : Fin n, (v.1 i - u.1 i) ^ 2) + ∑ j : Fin n, (v.2 j - u.2 j) ^ 2 < r ^ 2 :=
      by linarith
    exact (Real.sqrt_lt_sqrt (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) htot).trans_eq (Real.sqrt_sq hr.le)
  refine ⟨fun h ↦ ⟨fun ε hε ↦ ?_, fun ε hε hsub ↦ ?_⟩, fun ⟨hcl, hint⟩ r hr ↦ ?_⟩
  · obtain ⟨v, hvB, hvS⟩ := (h ε hε).1
    exact ⟨v, hvS, Metric.mem_ball'.mp (hball_sub ε hε hvB)⟩
  · obtain ⟨v, hvB, hvSc⟩ := (h ε hε).2
    exact hvSc (hsub (hball_sub ε hε hvB))
  · obtain ⟨δ, hδ, hsub⟩ := hex_sub r hr
    obtain ⟨v, hvS, hvB⟩ := hcl δ hδ
    have hnot := hint δ hδ
    rw [not_subset] at hnot
    obtain ⟨w, hwB, hwSc⟩ := hnot
    exact ⟨⟨v, hsub (Metric.mem_ball'.mpr hvB), hvS⟩, ⟨w, hsub hwB, hwSc⟩⟩

/-! ### Proposition 2.3: Complex and Real Hypersurface Dimension and Smoothness (§2) -/

private theorem zeroSet_eq_zeroLocus_field {F : Type*} [Field F] {N : ℕ}
    (p : MvPolynomial (Fin N) F) :
    zeroSet p = MvPolynomial.zeroLocus F (Ideal.span {p}) := by
  ext x
  simp only [mem_zeroSet, MvPolynomial.mem_zeroLocus_iff, MvPolynomial.aeval_eq_eval]
  refine ⟨fun h q hq ↦ ?_, fun h ↦ h p (Ideal.mem_span_singleton_self p)⟩
  rcases Ideal.mem_span_singleton.mp hq with ⟨r, rfl⟩
  rw [map_mul, h, zero_mul]

/-- **Proposition 2.3 (complex case, `prop:real_hypersurface`, `main.tex:390-394`)**: for any
non-constant irreducible polynomial $p \in \mathbb{C}[x_1, \dots, x_N]$,
$\dim V(p) = N - 1$. -/
theorem complexAlgDim_zeroSet_of_irreducible {N : ℕ} {p : MvPolynomial (Fin N) ℂ}
    (hp : Irreducible p) :
    complexAlgDim (zeroSet p) = ((N - 1 : ℕ) : WithBot ℕ∞) := by
  have hN_pos : 1 ≤ N := by
    by_contra h0
    have hN0 : N = 0 := by omega
    subst hN0
    let e := MvPolynomial.isEmptyRingEquiv ℂ (Fin 0)
    have hp_u : IsUnit (e p) := IsUnit.mk0 (e p)
      (fun h0 ↦ hp.ne_zero (e.injective (h0.trans (map_zero e).symm)))
    exact hp.not_isUnit (by simpa using hp_u.map e.symm.toRingHom)
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have : (Ideal.span ({p} : Set (MvPolynomial (Fin N) ℂ))).IsPrime :=
    (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  have hvan : MvPolynomial.vanishingIdeal ℂ (zeroSet p) = Ideal.span {p} := by
    rw [zeroSet_eq_zeroLocus_field, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  have hht : (Ideal.span ({p} : Set (MvPolynomial (Fin N) ℂ))).height = 1 :=
    Ideal.height_span_singleton_eq_one_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero hp_prime.ne_zero) hp.not_isUnit
  have hdim_sum := Ideal.height_add_ringKrullDim_quotient_of_finiteType ℂ
    (Ideal.span ({p} : Set (MvPolynomial (Fin N) ℂ)))
  rw [hht, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] at hdim_sum
  rw [complexAlgDim_eq_of_vanishingIdeal_eq hvan]
  induction hq : ringKrullDim (MvPolynomial (Fin N) ℂ ⧸ Ideal.span {p}) using WithBot.recBotCoe with
  | bot => simp [hq] at hdim_sum
  | coe d =>
    cases d with
    | top =>
      rw [hq] at hdim_sum
      change (((1 : ℕ∞) + ⊤ : ℕ∞) : WithBot ℕ∞) = (((N : ℕ) : ℕ∞) : WithBot ℕ∞) at hdim_sum
      exact absurd (WithBot.coe_inj.mp hdim_sum) (by simp)
    | coe m =>
      rw [hq] at hdim_sum
      change ((1 + m : ℕ) : WithBot ℕ∞) = ((N : ℕ) : WithBot ℕ∞) at hdim_sum
      rw [Nat.cast_inj] at hdim_sum
      have hm_eq : m = N - 1 := by omega
      rw [hm_eq]
      rfl

/-- Bipartite complex hypersurface dimension: if $F \in \mathbb{C}[X, Y]$ is irreducible, then
$\dim V(F) = 2n - 1$. -/
theorem complexAlgDimXY_zeroSetXY_of_irreducible {n : ℕ}
    {F : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hF : Irreducible F) :
    complexAlgDimXY (zeroSetXY F) = ((2 * n - 1 : ℕ) : WithBot ℕ∞) := by
  let e := sumFinEquivFin2n n
  let p : MvPolynomial (Fin (2 * n)) ℂ := MvPolynomial.renameEquiv ℂ e F
  have hp : Irreducible p :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv ℂ e).toMulEquiv).mpr hF
  have hdim_p := complexAlgDim_zeroSet_of_irreducible hp
  have hvan_F : MvPolynomial.vanishingIdeal ℂ (xyEquivSum ℂ n '' zeroSetXY F) = Ideal.span {F} := by
    have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
    have : (Ideal.span ({F} : Set (MvPolynomial (Fin n ⊕ Fin n) ℂ))).IsPrime :=
      (Ideal.span_singleton_prime hF_prime.ne_zero).mpr hF_prime
    rw [image_xyEquivSum_zeroSetXY_eq_zeroLocus F, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  have hp_prime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  have : (Ideal.span ({p} : Set (MvPolynomial (Fin (2 * n)) ℂ))).IsPrime :=
    (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  have hvan_p : MvPolynomial.vanishingIdeal ℂ (zeroSet p) = Ideal.span {p} := by
    rw [zeroSet_eq_zeroLocus_field, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
  rw [complexAlgDimXY_eq_of_vanishingIdeal_eq hvan_F]
  rw [complexAlgDim_eq_of_vanishingIdeal_eq hvan_p] at hdim_p
  let φ := (MvPolynomial.renameEquiv ℂ e).toRingEquiv
  let fwd : (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ Ideal.span {F}) →+*
      (MvPolynomial (Fin (2 * n)) ℂ ⧸ Ideal.span {p}) :=
    Ideal.Quotient.lift (Ideal.span {F}) ((Ideal.Quotient.mk (Ideal.span {p})).comp φ.toRingHom)
      (fun q hq ↦ by
        rcases Ideal.mem_span_singleton.mp hq with ⟨r, rfl⟩
        rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton.mpr ⟨φ r, rfl⟩)
  let bwd : (MvPolynomial (Fin (2 * n)) ℂ ⧸ Ideal.span {p}) →+*
      (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ Ideal.span {F}) :=
    Ideal.Quotient.lift (Ideal.span {p})
      ((Ideal.Quotient.mk (Ideal.span {F})).comp φ.symm.toRingHom)
      (fun q hq ↦ by
        rcases Ideal.mem_span_singleton.mp hq with ⟨r, rfl⟩
        rw [RingHom.comp_apply, map_mul, Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_span_singleton.mpr ⟨φ.symm r, by simp [φ, p]⟩)
  let hquot_equiv :
      (MvPolynomial (Fin n ⊕ Fin n) ℂ ⧸ Ideal.span {F}) ≃+*
        (MvPolynomial (Fin (2 * n)) ℂ ⧸ Ideal.span {p}) :=
    { fwd with
      invFun := bwd
      left_inv := fun x ↦ by
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        simp [fwd, bwd, φ]
      right_inv := fun y ↦ by
        rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
        simp [fwd, bwd, φ] }
  rw [ringKrullDim_eq_of_ringEquiv hquot_equiv, hdim_p]

/-- Upper bound for the real semialgebraic dimension of the zero locus of any nonzero polynomial:
$\dim V(p) \le N - 1$ for $0 \neq p \in \mathbb{R}[x_1, \dots, x_N]$ ($N \ge 1$). -/
theorem semialgebraicDim_zeroSet_le {N : ℕ} (hN : 1 ≤ N) {p : MvPolynomial (Fin N) ℝ}
    (hp0 : p ≠ 0) :
    TauCeti.semialgebraicDim (zeroSet p) ≤ ((N - 1 : ℕ) : WithBot ℕ∞) := by
  have hsemi : TauCeti.IsSemialgebraic (zeroSet p) := isSemialgebraic_zeroSet p
  have hleN := TauCeti.semialgebraicDim_le (zeroSet p)
  by_contra hnot
  push Not at hnot
  have hgeN : ((N : ℕ) : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim (zeroSet p) := by
    induction hd : TauCeti.semialgebraicDim (zeroSet p) using WithBot.recBotCoe with
    | bot => rw [hd] at hnot; exact absurd hnot (by simp)
    | coe m =>
      rw [hd] at hnot hleN
      cases m with
      | top =>
        change ((⊤ : ℕ∞) : WithBot ℕ∞) ≤ (((N : ℕ) : ℕ∞) : WithBot ℕ∞) at hleN
        exact absurd (WithBot.coe_le_coe.mp hleN) (by simp)
      | coe k =>
        change ((N - 1 : ℕ) : WithBot ℕ∞) < ((k : ℕ) : WithBot ℕ∞) at hnot
        change ((k : ℕ) : WithBot ℕ∞) ≤ ((N : ℕ) : WithBot ℕ∞) at hleN
        rw [Nat.cast_lt] at hnot
        rw [Nat.cast_le] at hleN
        have hk_eq : k = N := by omega
        change ((N : ℕ) : WithBot ℕ∞) ≤ ((k : ℕ) : WithBot ℕ∞)
        rw [Nat.cast_le]
        omega
  obtain ⟨ι, hι, hint⟩ := (hsemi.natCast_le_semialgebraicDim_iff (d := N)).mp hgeN
  let σ : Equiv.Perm (Fin N) := Equiv.ofBijective ι (Finite.injective_iff_bijective.mp hι)
  let hhomeo : (Fin N → ℝ) ≃ₜ (Fin N → ℝ) :=
    { toFun := fun x ↦ x ∘ σ
      invFun := fun y ↦ y ∘ σ.symm
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun y ↦ by ext i; simp
      continuous_toFun := continuous_pi fun i ↦ continuous_apply (A := fun _ ↦ ℝ) (σ i)
      continuous_invFun := continuous_pi fun i ↦ continuous_apply (A := fun _ ↦ ℝ) (σ.symm i) }
  have hhomeo_eq (x : Fin N → ℝ) : hhomeo x = x ∘ ι := by
    ext i
    change x (σ i) = x (ι i)
    simp [σ]
  have himg : (fun x : Fin N → ℝ ↦ x ∘ ι) '' zeroSet p = hhomeo '' zeroSet p := by
    ext y
    simp only [mem_image, hhomeo_eq]
  rw [himg, ← hhomeo.image_interior] at hint
  obtain ⟨y₀, x₀, hx₀, rfl⟩ := hint
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx₀)
  -- The infinite product box `(x₀ i - r, x₀ i + r)^N` lies in `zeroSet p`, so Zariski closure is
  -- `univ` and `p = 0`.
  let box : Set (Fin N → ℝ) := Set.pi Set.univ fun i ↦ Set.Ioo (x₀ i - r) (x₀ i + r)
  have hbox_sub : box ⊆ zeroSet p := by
    intro y hy
    apply hball
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro i
    have hyi := hy i (mem_univ i)
    rw [Set.mem_Ioo] at hyi
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  have hinf (i : Fin N) : (Set.Ioo (x₀ i - r) (x₀ i + r)).Infinite :=
    Set.Ioo_infinite (by linarith)
  have hzar : MvPolynomial.zariskiClosure ℝ box = Set.univ :=
    MvPolynomial.zariskiClosure_pi_eq_univ hinf
  have huniv_le : (Set.univ : Set (Fin N → ℝ)) ⊆ MvPolynomial.zariskiClosure ℝ (zeroSet p) := by
    rw [← hzar]
    exact (MvPolynomial.zariskiClosure ℝ).monotone hbox_sub
  have hclosed : MvPolynomial.zariskiClosure ℝ (zeroSet p) ⊆ zeroSet p := by
    intro x hx
    rw [MvPolynomial.zariskiClosure_apply, MvPolynomial.mem_zeroLocus_iff] at hx
    have hp_mem : p ∈ MvPolynomial.vanishingIdeal ℝ (zeroSet p) := by
      rw [MvPolynomial.mem_vanishingIdeal_iff]
      intro y hy; simpa [MvPolynomial.aeval_eq_eval] using hy
    simpa [MvPolynomial.aeval_eq_eval] using hx p hp_mem
  have huniv_zero : (Set.univ : Set (Fin N → ℝ)) ⊆ zeroSet p := huniv_le.trans hclosed
  apply hp0
  rw [MvPolynomial.funext_iff]
  intro x
  simpa using huniv_zero (mem_univ x)

/-- Analyticity of multivariate polynomial evaluation on $\mathbb{R}^N$. -/
private theorem analyticAt_mvPolynomial_eval {N : ℕ} (q : MvPolynomial (Fin N) ℝ)
    (x₀ : Fin N → ℝ) :
    AnalyticAt ℝ (fun x : Fin N → ℝ ↦ MvPolynomial.eval x q) x₀ := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using analyticAt_const (v := c)
  | add r s hr hs =>
    exact (hr.add hs).congr (Filter.Eventually.of_forall fun x ↦ by simp)
  | mul_X r i hr =>
    exact (hr.mul ((ContinuousLinearMap.proj (R := ℝ) i).analyticAt x₀)).congr
      (Filter.Eventually.of_forall fun x ↦ by simp)

/-- Fréchet derivative of multivariate polynomial evaluation on $\mathbb{R}^N$. -/
private theorem hasFDerivAt_mvPolynomial_eval {N : ℕ} (q : MvPolynomial (Fin N) ℝ)
    (x₀ : Fin N → ℝ) :
    HasFDerivAt (fun x : Fin N → ℝ ↦ MvPolynomial.eval x q)
      (∑ m : Fin N, MvPolynomial.eval x₀ (MvPolynomial.pderiv m q) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m) x₀ := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    simpa using hasFDerivAt_const c x₀
  | add r s hr hs =>
    have hfderiv_eq :
        (∑ m : Fin N, MvPolynomial.eval x₀ (MvPolynomial.pderiv m r) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m) +
          (∑ m : Fin N, MvPolynomial.eval x₀ (MvPolynomial.pderiv m s) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m) =
        ∑ m : Fin N, MvPolynomial.eval x₀ (MvPolynomial.pderiv m (r + s)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m := by
      simp [map_add, add_smul, Finset.sum_add_distrib]
    have hadd := hr.add hs
    rw [hfderiv_eq] at hadd
    exact hadd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp)
  | mul_X r i hr =>
    have hmul := hr.mul
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i).hasFDerivAt (x := x₀))
    have hfderiv_eq :
        MvPolynomial.eval x₀ r •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i +
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) i x₀) •
            ∑ m : Fin N, MvPolynomial.eval x₀ (MvPolynomial.pderiv m r) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m =
        ∑ m : Fin N, MvPolynomial.eval x₀ (MvPolynomial.pderiv m (r * MvPolynomial.X i)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) m := by
      ext v
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Derivation.leibniz, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.pderiv_X,
        Pi.single_apply]
      simp_rw [add_mul, Finset.sum_add_distrib]
      have h1 :
          (∑ m : Fin N,
            MvPolynomial.eval x₀ r *
              MvPolynomial.eval x₀ (if i = m then (1 : MvPolynomial (Fin N) ℝ) else 0) * v m) =
          MvPolynomial.eval x₀ r * v i := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro m _ hmi; simp [Ne.symm hmi]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      rw [h1]
      congr 1
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    rw [hfderiv_eq] at hmul
    exact hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x ↦ by simp)

/-- Around any non-singular zero $x_0 \in V(p) \cap U$ ($U$ open, $\nabla p(x_0) \neq 0$), there is
a real-analytic flattening chart `Θ` of $V(p)$ in dimension $N - 1$ inside $U$, and
$\dim(V(p) \cap U) \ge N - 1$. -/
theorem exists_isAnalyticChart_zeroSet_of_grad_ne_zero {N : ℕ}
    {p : MvPolynomial (Fin N) ℝ} {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {x₀ : Fin N → ℝ} (hx₀p : x₀ ∈ zeroSet p) (hx₀U : x₀ ∈ U)
    {i₀ : Fin N} (hgrad : MvPolynomial.eval x₀ (gradPoly p i₀) ≠ 0) :
    (∃ Θ : OpenPartialHomeomorph (Fin N → ℝ) (Fin N → ℝ),
      x₀ ∈ Θ.source ∧ Θ.source ⊆ U ∧ TauCeti.IsAnalyticChart (N - 1) (zeroSet p) Θ) ∧
    ((N - 1 : ℕ) : WithBot ℕ∞) ≤ TauCeti.semialgebraicDim (zeroSet p ∩ U) := by
  have hN_pos : 1 ≤ N := by have := i₀.isLt; omega
  obtain ⟨d, rfl⟩ : ∃ d : ℕ, N = d + 1 := Nat.exists_eq_add_of_le' hN_pos
  simp only [Nat.add_sub_cancel]
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.swap i₀ (Fin.last d)
  let Φ : (Fin (d + 1) → ℝ) → (Fin (d + 1) → ℝ) :=
    fun z ↦ Fin.snoc (fun j : Fin d ↦ z (σ j.castSucc)) (MvPolynomial.eval z p)
  -- Express `Φ` coordinatewise via polynomials so `Φ` is analytic and has explicit `fderiv`.
  let qCoord : Fin (d + 1) → MvPolynomial (Fin (d + 1)) ℝ :=
    Fin.snoc (fun j : Fin d ↦ MvPolynomial.X (σ j.castSucc)) p
  have hΦ_eq : Φ = fun z k ↦ MvPolynomial.eval z (qCoord k) := by
    funext z k
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl <;>
      simp [Φ, qCoord]
  have hΦ_anal : AnalyticAt ℝ Φ x₀ := by
    rw [hΦ_eq, analyticAt_pi_iff]
    intro k
    exact analyticAt_mvPolynomial_eval (qCoord k) x₀
  let Lmap : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ) :=
    ContinuousLinearMap.pi fun k ↦
      ∑ m : Fin (d + 1), MvPolynomial.eval x₀ (MvPolynomial.pderiv m (qCoord k)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (d + 1) ↦ ℝ) m
  have hΦ_fderiv : HasFDerivAt Φ Lmap x₀ := by
    rw [hΦ_eq]
    exact hasFDerivAt_pi.mpr fun k ↦ hasFDerivAt_mvPolynomial_eval (qCoord k) x₀
  -- Show `Lmap` is injective, hence a `ContinuousLinearEquiv` on finite-dimensional `ℝ^(d + 1)`.
  have hL_inj : Function.Injective Lmap := by
    suffices ∀ v : Fin (d + 1) → ℝ, Lmap v = 0 → v = 0 by
      intro a b hab
      exact sub_eq_zero.mp (this (a - b) (by rw [map_sub, hab, sub_self]))
    intro v hv
    have hj_zero (j : Fin d) : v (σ j.castSucc) = 0 := by
      have hk := congrFun hv j.castSucc
      simp only [Lmap, ContinuousLinearMap.pi_apply, qCoord, Fin.snoc_castSucc,
        MvPolynomial.pderiv_X, Pi.single_apply, sum_apply, smul_apply,
        ContinuousLinearMap.proj_apply, smul_eq_mul, Pi.zero_apply] at hk
      rw [Finset.sum_eq_single (σ j.castSucc)] at hk
      · simpa using hk
      · intro m _ hm; simp [Ne.symm hm]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have hother_zero (m : Fin (d + 1)) (hm : m ≠ i₀) : v m = 0 := by
      have hne_last : σ.symm m ≠ Fin.last d := by
        intro hlast
        apply hm
        have := congrArg σ hlast
        simpa [σ] using this
      rcases Fin.eq_castSucc_or_eq_last (σ.symm m) with ⟨j, hj⟩ | hlast
      · have := hj_zero j
        rwa [← hj, σ.apply_symm_apply] at this
      · exact absurd hlast hne_last
    have hlast := congrFun hv (Fin.last d)
    simp only [Lmap, ContinuousLinearMap.pi_apply, qCoord, Fin.snoc_last,
      sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      Pi.zero_apply] at hlast
    rw [Finset.sum_eq_single i₀] at hlast
    · have hp_ne : MvPolynomial.eval x₀ (MvPolynomial.pderiv i₀ p) ≠ 0 := hgrad
      have hv_i0 : v i₀ = 0 := (mul_eq_zero.mp hlast).resolve_left hp_ne
      ext m
      by_cases hmi : m = i₀
      · subst hmi; exact hv_i0
      · exact hother_zero m hmi
    · intro m _ hmi
      rw [hother_zero m hmi, mul_zero]
    · intro hi₀; exact absurd (Finset.mem_univ i₀) hi₀
  let Lequiv : (Fin (d + 1) → ℝ) ≃L[ℝ] (Fin (d + 1) → ℝ) :=
    (LinearEquiv.ofBijective Lmap.toLinearMap
      ⟨hL_inj, LinearMap.injective_iff_surjective.mp hL_inj⟩).toContinuousLinearEquiv
  have hfderiv_eq : fderiv ℝ Φ x₀ = (Lequiv : (Fin (d + 1) → ℝ) →L[ℝ] (Fin (d + 1) → ℝ)) := by
    rw [hΦ_fderiv.fderiv]
    ext v k
    rfl
  obtain ⟨Θ, hΘ_coe, hx₀_src, hsrc_sub, hΘ_anal, hΘ_symm_anal⟩ :=
    hΦ_anal.exists_openPartialHomeomorph hfderiv_eq (hU.mem_nhds hx₀U)
  have hchart : TauCeti.IsAnalyticChart d (zeroSet p) Θ := by
    refine ⟨by rwa [hΘ_coe], hΘ_symm_anal, fun z _ ↦ ?_⟩
    rw [mem_zeroSet, hΘ_coe]
    simp only [Φ]
    refine ⟨fun hzero ↦ ?_, fun hpz i hi ↦ ?_⟩
    · have := hzero (Fin.last d) (by simp)
      simpa using this
    · have hi_eq : i = Fin.last d := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
      subst hi_eq
      simpa using hpz
  refine ⟨⟨Θ, hx₀_src, hsrc_sub, hchart⟩, ?_⟩
  -- Build open slice `W ⊆ Fin d → ℝ` embedding into `zeroSet p ∩ U` to bound dimension from below.
  let sliceIn : (Fin d → ℝ) → (Fin (d + 1) → ℝ) := fun y ↦ Fin.snoc y 0
  have hslice_cont : Continuous sliceIn := by
    refine continuous_pi fun k ↦ ?_
    rcases Fin.eq_castSucc_or_eq_last k with ⟨j, rfl⟩ | rfl
    · simpa [sliceIn] using continuous_apply j
    · simpa [sliceIn] using continuous_const
  let W : Set (Fin d → ℝ) := sliceIn ⁻¹' Θ.target
  have hW_open : IsOpen W := Θ.open_target.preimage hslice_cont
  let y₀ : Fin d → ℝ := fun j ↦ x₀ (σ j.castSucc)
  have hy₀W : y₀ ∈ W := by
    change Fin.snoc y₀ 0 ∈ Θ.target
    have hΘx₀ : Θ x₀ = Fin.snoc y₀ 0 := by
      rw [hΘ_coe]
      simp [Φ, y₀, show MvPolynomial.eval x₀ p = 0 from hx₀p]
    rw [← hΘx₀]
    exact Θ.map_source hx₀_src
  have : Nonempty W := ⟨⟨y₀, hy₀W⟩⟩
  let g : W → (Fin (d + 1) → ℝ) := fun y ↦ Θ.symm (sliceIn y.1)
  have hg_cont : Continuous g :=
    Θ.continuousOn_symm.comp_continuous (hslice_cont.comp continuous_subtype_val) (fun y ↦ y.2)
  let projBack : (Fin (d + 1) → ℝ) → (Fin d → ℝ) := fun z ↦ Fin.init (Φ z)
  have hproj_cont : Continuous projBack := by
    refine continuous_pi fun j ↦ ?_
    dsimp [projBack, Fin.init, Φ]
    simp only [Fin.snoc_castSucc]
    exact continuous_apply (σ j.castSucc)
  have hleft_inv : projBack ∘ g = Subtype.val := by
    funext y
    have h1 : Θ (g y) = sliceIn y.1 := Θ.right_inv y.2
    rw [hΘ_coe] at h1
    simp [Function.comp_apply, projBack, h1, sliceIn, Fin.init_snoc]
  have hg_emb : Topology.IsEmbedding g :=
    Topology.IsEmbedding.of_comp hg_cont hproj_cont (hleft_inv ▸ Topology.IsEmbedding.subtypeVal)
  have hg_range : Set.range g ⊆ zeroSet p ∩ U := by
    rintro _ ⟨y, rfl⟩
    have hsrc_y : g y ∈ Θ.source := Θ.map_target y.2
    refine ⟨?_, hsrc_sub hsrc_y⟩
    rw [hchart.mem_iff hsrc_y]
    intro i hi
    have hi_eq : i = Fin.last d := Fin.ext (by simp only [Fin.val_last]; have := i.isLt; omega)
    subst hi_eq
    have h1 : Θ (g y) = sliceIn y.1 := Θ.right_inv y.2
    rw [h1]
    simp [sliceIn]
  exact TauCeti.le_semialgebraicDim hg_emb hg_range hW_open.isOpenEmbedding_subtypeVal

/-- Local real hypersurface dimension equality on any open neighborhood $U$ of a non-singular point
$x_0 \in V(p) \cap U$ (`main.tex:1457`). -/
theorem semialgebraicDim_zeroSet_inter_isOpen_eq {N : ℕ}
    {p : MvPolynomial (Fin N) ℝ} (hp0 : p ≠ 0) {U : Set (Fin N → ℝ)} (hU : IsOpen U)
    {x₀ : Fin N → ℝ} (hx₀p : x₀ ∈ zeroSet p) (hx₀U : x₀ ∈ U)
    {i₀ : Fin N} (hgrad : MvPolynomial.eval x₀ (gradPoly p i₀) ≠ 0) :
    TauCeti.semialgebraicDim (zeroSet p ∩ U) = ((N - 1 : ℕ) : WithBot ℕ∞) := by
  have hN : 1 ≤ N := by have := i₀.isLt; omega
  refine le_antisymm ?_
    (exists_isAnalyticChart_zeroSet_of_grad_ne_zero hU hx₀p hx₀U hgrad).2
  exact (TauCeti.semialgebraicDim_mono inter_subset_left).trans
    (semialgebraicDim_zeroSet_le hN hp0)

/-- **Proposition 2.3 (real dimension, `prop:real_hypersurface`, `main.tex:395-399`)**: for any
nonzero (in particular non-constant irreducible) polynomial $p \in \mathbb{R}[x_1, \dots, x_N]$, if
there exists $x_0 \in V(p)$ with $\nabla p(x_0) \neq 0$, then $\dim V(p) = N - 1$. -/
theorem semialgebraicDim_zeroSet_of_exists_grad_ne_zero {N : ℕ}
    {p : MvPolynomial (Fin N) ℝ} (hp0 : p ≠ 0)
    {x₀ : Fin N → ℝ} (hx₀ : x₀ ∈ zeroSet p)
    {i₀ : Fin N} (hgrad : MvPolynomial.eval x₀ (gradPoly p i₀) ≠ 0) :
    TauCeti.semialgebraicDim (zeroSet p) = ((N - 1 : ℕ) : WithBot ℕ∞) := by
  simpa using semialgebraicDim_zeroSet_inter_isOpen_eq hp0 isOpen_univ hx₀ (mem_univ x₀) hgrad

/-- **Proposition 2.3 (nonempty smooth real hypersurface, `prop:real_hypersurface`,
`main.tex:400-402`)**: if $V(p)$ is nonempty ($N \ge 1$) and $\nabla p(x) \neq 0$ for every
$x \in V(p)$, then $V(p)$ is an $(N - 1)$-dimensional real-analytic (hence smooth) submanifold of
$\mathbb{R}^N$. -/
theorem isAnalyticSubmanifold_zeroSet_of_nonempty {N : ℕ} (hN : 1 ≤ N)
    (p : MvPolynomial (Fin N) ℝ) (hne : (zeroSet p).Nonempty)
    (hreg : ∀ x ∈ zeroSet p, ∃ i : Fin N, MvPolynomial.eval x (gradPoly p i) ≠ 0) :
    TauCeti.IsAnalyticSubmanifold (N - 1) (zeroSet p) := by
  refine ⟨hne, by omega, fun x hx ↦ ?_⟩
  obtain ⟨i₀, hi₀⟩ := hreg x hx
  obtain ⟨⟨Θ, hx_src, _, hchart⟩, _⟩ :=
    exists_isAnalyticChart_zeroSet_of_grad_ne_zero isOpen_univ hx (mem_univ x) hi₀
  exact ⟨Θ, hx_src, hchart⟩

/-- **Proposition 2.3 (smooth real hypersurface, `prop:real_hypersurface`, `main.tex:400-402`)**: if
$\nabla p(x) \neq 0$ for every $x \in V(p)$ ($N \ge 1$), then either $V(p) = \emptyset$ or $V(p)$ is
an $(N - 1)$-dimensional real-analytic submanifold of $\mathbb{R}^N$. -/
theorem isAnalyticSubmanifold_zeroSet_of_forall_grad_ne_zero {N : ℕ} (hN : 1 ≤ N)
    (p : MvPolynomial (Fin N) ℝ)
    (hreg : ∀ x ∈ zeroSet p, ∃ i : Fin N, MvPolynomial.eval x (gradPoly p i) ≠ 0) :
    zeroSet p = ∅ ∨ TauCeti.IsAnalyticSubmanifold (N - 1) (zeroSet p) := by
  rcases Set.eq_empty_or_nonempty (zeroSet p) with h | hne
  · exact Or.inl h
  · exact Or.inr (isAnalyticSubmanifold_zeroSet_of_nonempty hN p hne hreg)

/-! ### Proposition 2.4: No Dimension-Reducing Polynomial Injection (§2) -/

private theorem continuous_mvPolynomial_eval {𝕜 : Type*} [CommRing 𝕜] [TopologicalSpace 𝕜]
    [IsTopologicalRing 𝕜] {n : ℕ} (q : MvPolynomial (Fin n) 𝕜) :
    Continuous (fun x : Fin n → 𝕜 ↦ MvPolynomial.eval x q) := by
  induction q using MvPolynomial.induction_on with
  | C c =>
    have hfn : (fun x : Fin n → 𝕜 ↦ MvPolynomial.eval x (MvPolynomial.C c)) = fun _ ↦ c := by
      funext x; simp
    rw [hfn]; exact continuous_const
  | add r s hr hs =>
    have hfn : (fun x : Fin n → 𝕜 ↦ MvPolynomial.eval x (r + s)) =
        fun x ↦ MvPolynomial.eval x r + MvPolynomial.eval x s := by
      funext x; simp
    rw [hfn]; exact hr.add hs
  | mul_X r i hr =>
    have hfn : (fun x : Fin n → 𝕜 ↦ MvPolynomial.eval x (r * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x r * x i := by
      funext x; simp
    rw [hfn]; exact hr.mul (continuous_apply (A := fun _ ↦ 𝕜) i)

private theorem not_injOn_continuous_real {N R : ℕ} (hRN : R < N)
    {U : Set (Fin N → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    {f : (Fin N → ℝ) → (Fin R → ℝ)} (hf_cont : Continuous f) :
    ¬ Set.InjOn f U := by
  intro hinj
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨ε, hε, hcb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hU.mem_nhds hx₀)
  let K : Set (Fin N → ℝ) := Metric.closedBall x₀ ε
  have : CompactSpace K := isCompact_iff_compactSpace.mp (isCompact_closedBall x₀ ε)
  let fK : K → (Fin R → ℝ) := fun x ↦ f x.1
  have hfK_emb : Topology.IsEmbedding fK :=
    (hf_cont.comp continuous_subtype_val).isClosedEmbedding
      (fun a b hab ↦ Subtype.ext (hinj (hcb a.2) (hcb b.2) hab)) |>.isEmbedding
  let B : Set (Fin N → ℝ) := Metric.ball x₀ ε
  have : Nonempty B := ⟨⟨x₀, Metric.mem_ball_self hε⟩⟩
  have hBK : B ⊆ K := Metric.ball_subset_closedBall
  have hfB_emb : Topology.IsEmbedding (fun x : B ↦ f x.1) :=
    hfK_emb.comp (Topology.IsEmbedding.inclusion hBK)
  have hdim_ge : ((N : ℕ) : WithBot ℕ∞) ≤
      TauCeti.semialgebraicDim (Set.univ : Set (Fin R → ℝ)) :=
    TauCeti.le_semialgebraicDim hfB_emb (subset_univ _)
      Metric.isOpen_ball.isOpenEmbedding_subtypeVal
  have hdim_le : TauCeti.semialgebraicDim (Set.univ : Set (Fin R → ℝ)) ≤
      ((R : ℕ) : WithBot ℕ∞) :=
    TauCeti.semialgebraicDim_le _
  have hNR : ((N : ℕ) : WithBot ℕ∞) ≤ ((R : ℕ) : WithBot ℕ∞) := hdim_ge.trans hdim_le
  rw [Nat.cast_le] at hNR
  omega

/-- **Proposition 2.4 (real case, `prop:no-dimension-reducing-injection`, `main.tex:407-411`)**: let
$U \subseteq \mathbb{R}^n$ be a nonempty Euclidean open set and $0 \le r < n$. No polynomial map
$\Phi : U \to \mathbb{R}^r$ is injective. -/
theorem not_injOn_mvPolynomial_real {n r : ℕ} (hrn : r < n)
    {U : Set (Fin n → ℝ)} (hU : IsOpen U) (hne : U.Nonempty)
    (Φ : Fin r → MvPolynomial (Fin n) ℝ) :
    ¬ Set.InjOn (fun (x : Fin n → ℝ) (j : Fin r) ↦ MvPolynomial.eval x (Φ j)) U :=
  not_injOn_continuous_real hrn hU hne
    (continuous_pi fun j ↦ continuous_mvPolynomial_eval (Φ j))

/-- **Proposition 2.4 (complex case, `prop:no-dimension-reducing-injection`, `main.tex:407-411`)**:
let $U \subseteq \mathbb{C}^n$ be a nonempty Euclidean open set and $0 \le r < n$. No polynomial map
$\Phi : U \to \mathbb{C}^r$ is injective. -/
theorem not_injOn_mvPolynomial_complex {n r : ℕ} (hrn : r < n)
    {U : Set (Fin n → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (Φ : Fin r → MvPolynomial (Fin n) ℂ) :
    ¬ Set.InjOn (fun (x : Fin n → ℂ) (j : Fin r) ↦ MvPolynomial.eval x (Φ j)) U := by
  intro hinj
  let vecHomeo (k : ℕ) : (Fin k → ℂ) ≃ₜ (Fin (2 * k) → ℝ) :=
    { toFun := fun z idx ↦
        match (sumFinEquivFin2n k).symm idx with
        | Sum.inl i => (z i).re
        | Sum.inr i => (z i).im
      invFun := fun y i ↦
        (y (sumFinEquivFin2n k (Sum.inl i)) : ℂ) +
          (y (sumFinEquivFin2n k (Sum.inr i)) : ℂ) * Complex.I
      left_inv := fun z ↦ by
        ext i
        simp only [Equiv.symm_apply_apply]
        exact Complex.re_add_im (z i)
      right_inv := fun y ↦ by
        ext idx
        obtain ⟨w, rfl⟩ := (sumFinEquivFin2n k).surjective idx
        rcases w with i | i <;> simp
      continuous_toFun := continuous_pi fun idx ↦ by
        rcases h : (sumFinEquivFin2n k).symm idx with i | i
        · exact Complex.continuous_re.comp (continuous_apply (A := fun _ ↦ ℂ) i)
        · exact Complex.continuous_im.comp (continuous_apply (A := fun _ ↦ ℂ) i)
      continuous_invFun := continuous_pi fun i ↦
        (Complex.continuous_ofReal.comp
          (continuous_apply (A := fun _ ↦ ℝ) (sumFinEquivFin2n k (Sum.inl i)))).add
        ((Complex.continuous_ofReal.comp
          (continuous_apply (A := fun _ ↦ ℝ) (sumFinEquivFin2n k (Sum.inr i)))).mul
          continuous_const) }
  let f : (Fin n → ℂ) → (Fin r → ℂ) := fun x j ↦ MvPolynomial.eval x (Φ j)
  have hf_cont : Continuous f := continuous_pi fun j ↦ continuous_mvPolynomial_eval (Φ j)
  let V : Set (Fin (2 * n) → ℝ) := (vecHomeo n).symm ⁻¹' U
  have hV_open : IsOpen V := hU.preimage (vecHomeo n).continuous_symm
  obtain ⟨z₀, hz₀⟩ := hne
  have hV_ne : V.Nonempty := ⟨vecHomeo n z₀, by simpa [V] using hz₀⟩
  let g : (Fin (2 * n) → ℝ) → (Fin (2 * r) → ℝ) := fun y ↦ vecHomeo r (f ((vecHomeo n).symm y))
  have hg_cont : Continuous g :=
    (vecHomeo r).continuous.comp (hf_cont.comp (vecHomeo n).continuous_symm)
  have hg_inj : Set.InjOn g V := fun a ha b hb hab ↦
    (vecHomeo n).symm.injective (hinj ha hb ((vecHomeo r).injective hab))
  exact not_injOn_continuous_real (by omega : 2 * r < 2 * n) hV_open hV_ne hg_cont hg_inj

/-! ### Lemma 2.5: Polynomial Identity Testing Lemma (§2) -/

/-- **Lemma 2.5 (`lem:pit`, `main.tex:415-424`)**: if $0 \neq f \in F[z_1, \dots, z_m]$ over an
integral domain $F$ has total degree at most $d$, and $A \subseteq F$ is a nonempty finite set, then
the fraction of grid points $\alpha \in A^m$ satisfying $f(\alpha) = 0$ is at most $d / |A|$. -/
theorem polynomial_identity_testing_bound {F : Type*} [CommRing F] [IsDomain F]
    {m d : ℕ} {f : MvPolynomial (Fin m) F} (hf0 : f ≠ 0) (hdeg : f.totalDegree ≤ d)
    (A : Finset F) (hA : A.Nonempty) :
    (((@Finset.filter _ (fun α : Fin m → F ↦ MvPolynomial.eval α f = 0)
        (Classical.decPred _) (Fintype.piFinset fun _ : Fin m ↦ A)).card : ℝ)) /
      ((A.card : ℝ) ^ m) ≤ (d : ℝ) / (A.card : ℝ) := by
  classical
  have hfilt :
      @Finset.filter _ (fun α : Fin m → F ↦ MvPolynomial.eval α f = 0)
        (Classical.decPred _) (Fintype.piFinset fun _ : Fin m ↦ A) =
      (Fintype.piFinset fun _ : Fin m ↦ A).filter
        (fun α : Fin m → F ↦ MvPolynomial.eval α f = 0) := by
    congr
  rw [hfilt]
  have hsz := MvPolynomial.schwartz_zippel_totalDegree hf0 A
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  have hsz_R :
      (((Fintype.piFinset fun _ : Fin m ↦ A).filter
        (fun α : Fin m → F ↦ MvPolynomial.eval α f = 0)).card : ℝ) / ((A.card : ℝ) ^ m) ≤
      (f.totalDegree : ℝ) / (A.card : ℝ) := by
    have hcast := (NNRat.cast_le (K := ℝ)).mpr hsz
    push_cast at hcast
    exact hcast
  exact hsz_R.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hdeg) hA_pos.le)

/-! ### Fact 5.3: Codimension Drop Over $\mathbb{C}$ and Over $\mathbb{R}$ (§5) -/

/-- **Fact 5.3 over $\mathbb{C}$ (`fact:dim-red`)**: if $F \in \mathbb{C}[X, Y]$ ($n \ge 1$) is
irreducible and $F \nmid G$, then $\dim(V(F) \cap V(G)) \le 2n - 2$. -/
theorem complexAlgDimXY_zeroSetXY_inter_le {n : ℕ} (hn : 1 ≤ n)
    {F G : MvPolynomial (Fin n ⊕ Fin n) ℂ} (hF : Irreducible F) (hndvd : ¬ (F ∣ G)) :
    complexAlgDimXY (zeroSetXY F ∩ zeroSetXY G) ≤ ((2 * n - 2 : ℕ) : WithBot ℕ∞) := by
  let R := MvPolynomial (Fin n ⊕ Fin n) ℂ
  have hF_prime : Prime F := UniqueFactorizationMonoid.irreducible_iff_prime.mp hF
  let P : Ideal R := Ideal.span {F}
  have : P.IsPrime := (Ideal.span_singleton_prime hF_prime.ne_zero).mpr hF_prime
  -- By Proposition 2.3, `ringKrullDim (R ⧸ P) = 2 * n - 1`.
  have hdim_F : ringKrullDim (R ⧸ P) = ((2 * n - 1 : ℕ) : WithBot ℕ∞) := by
    have hvan : MvPolynomial.vanishingIdeal ℂ (xyEquivSum ℂ n '' zeroSetXY F) = P := by
      rw [image_xyEquivSum_zeroSetXY_eq_zeroLocus F, MvPolynomial.IsPrime.vanishingIdeal_zeroLocus]
    have h := complexAlgDimXY_zeroSetXY_of_irreducible hF
    rwa [complexAlgDimXY_eq_of_vanishingIdeal_eq hvan] at h
  let gBar : R ⧸ P := Ideal.Quotient.mk P G
  have hgBar_ne : gBar ≠ 0 :=
    fun h0 ↦ hndvd (Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0))
  have hdrop := ringKrullDim_quotient_succ_le_of_nonZeroDivisor
    (mem_nonZeroDivisors_of_ne_zero hgBar_ne)
  rw [hdim_F] at hdrop
  -- Quotient `(R ⧸ P) ⧸ span {gBar}` surjects onto `R ⧸ vanishingIdeal ℂ W`.
  let W := xyEquivSum ℂ n '' (zeroSetXY F ∩ zeroSetXY G)
  have hFG_le : P ⊔ Ideal.span {G} ≤ MvPolynomial.vanishingIdeal ℂ W := by
    rw [sup_le_iff, Ideal.span_singleton_le_iff_mem, Ideal.span_singleton_le_iff_mem]
    refine ⟨?_, ?_⟩
    · rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro z ⟨u, ⟨huF, _⟩, rfl⟩
      rw [mem_zeroSetXY] at huF
      simpa using huF
    · rw [MvPolynomial.mem_vanishingIdeal_iff]
      rintro z ⟨u, ⟨_, huG⟩, rfl⟩
      rw [mem_zeroSetXY] at huG
      simpa using huG
  have hequiv : ((R ⧸ P) ⧸ Ideal.span {gBar}) ≃+* (R ⧸ (P ⊔ Ideal.span {G})) := by
    have hmap : Ideal.span {gBar} = Ideal.map (Ideal.Quotient.mk P) (Ideal.span {G}) := by
      simp [Ideal.map_span, gBar]
    rw [hmap]
    exact DoubleQuot.quotQuotEquivQuotSup P (Ideal.span {G})
  have hle_quot : ringKrullDim (R ⧸ MvPolynomial.vanishingIdeal ℂ W) ≤
      ringKrullDim ((R ⧸ P) ⧸ Ideal.span {gBar}) := by
    rw [ringKrullDim_eq_of_ringEquiv hequiv]
    exact ringKrullDim_le_of_surjective (Ideal.Quotient.factor hFG_le)
      (Ideal.Quotient.factor_surjective hFG_le)
  change ringKrullDim (R ⧸ MvPolynomial.vanishingIdeal ℂ W) ≤ _
  refine hle_quot.trans ?_
  induction hq : ringKrullDim ((R ⧸ P) ⧸ Ideal.span {gBar}) using WithBot.recBotCoe with
  | bot => exact bot_le
  | coe d =>
    rw [hq] at hdrop
    cases d with
    | top =>
      change (((⊤ : ℕ∞) + 1 : ℕ∞) : WithBot ℕ∞) ≤ (((2 * n - 1 : ℕ) : ℕ∞) : WithBot ℕ∞) at hdrop
      exact (ENat.natCast_ne_top (2 * n - 1) (top_le_iff.mp (WithBot.coe_le_coe.mp hdrop))).elim
    | coe k =>
      change ((k + 1 : ℕ) : WithBot ℕ∞) ≤ ((2 * n - 1 : ℕ) : WithBot ℕ∞) at hdrop
      rw [Nat.cast_le] at hdrop
      change ((k : ℕ) : WithBot ℕ∞) ≤ ((2 * n - 2 : ℕ) : WithBot ℕ∞)
      rw [Nat.cast_le]
      omega

/-- Helper for Fact 5.3 over $\mathbb{R}$: degree and leading coefficient of a polynomial after
applying the linear shear `X 0 ↦ X 0`, `X i.succ ↦ X i.succ + C (c i) * X 0`. -/
private theorem finSuccEquiv_shear_natDegree_and_coeff {M : ℕ}
    (c : Fin M → ℝ) (f : MvPolynomial (Fin (M + 1)) ℝ) :
    let shear : MvPolynomial (Fin (M + 1)) ℝ →ₐ[ℝ] MvPolynomial (Fin (M + 1)) ℝ :=
      MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
        (fun i ↦ MvPolynomial.X i.succ + MvPolynomial.C (c i) * MvPolynomial.X 0))
    let P := MvPolynomial.finSuccEquiv ℝ M (shear f)
    ∀ d : ℕ, f.totalDegree ≤ d →
      P.natDegree ≤ d ∧
        P.coeff d = MvPolynomial.C
          (∑ s ∈ f.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = d),
            f.coeff s * ∏ k : Fin (M + 1), (Fin.cons (1 : ℝ) c : Fin (M + 1) → ℝ) k ^ (s k)) := by
  intro shear P d hd
  let Ψ : MvPolynomial (Fin (M + 1)) ℝ →ₐ[ℝ] Polynomial (MvPolynomial (Fin M) ℝ) :=
    (MvPolynomial.finSuccEquiv ℝ M).toAlgHom.comp shear
  change (Ψ f).natDegree ≤ d ∧ (Ψ f).coeff d = _
  -- Behavior of `Ψ` on variables `k : Fin (M + 1)`.
  have hΨ_var (k : Fin (M + 1)) :
      (Ψ (MvPolynomial.X k)).natDegree ≤ 1 ∧
        (Ψ (MvPolynomial.X k)).coeff 1 =
          MvPolynomial.C ((Fin.cons (1 : ℝ) c : Fin (M + 1) → ℝ) k) := by
    rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
    · simp [Ψ, shear, MvPolynomial.finSuccEquiv_X_zero]
    · have hval : Ψ (MvPolynomial.X i.succ) =
          Polynomial.C (MvPolynomial.X i) +
            Polynomial.C (MvPolynomial.C (c i)) * Polynomial.X := by
        simp [Ψ, shear, MvPolynomial.finSuccEquiv_apply]
      rw [hval]
      refine ⟨?_, ?_⟩
      · refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
        · simp
        · exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
      · simp
  -- Induction on linear factors: a product of `w` degree-`≤ 1` polynomials with `coeff 1 = C a_l`
  -- has `natDegree ≤ w` and `coeff w = C (∏ a_l)`.
  have hlin_pow : ∀ (k : Fin (M + 1)) (e : ℕ),
      (Ψ (MvPolynomial.X k) ^ e).natDegree ≤ e ∧
        (Ψ (MvPolynomial.X k) ^ e).coeff e =
          MvPolynomial.C (((Fin.cons (1 : ℝ) c : Fin (M + 1) → ℝ) k) ^ e) := by
    intro k e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, pow_succ]
      have hdeg_le : (Ψ (MvPolynomial.X k) ^ e * Ψ (MvPolynomial.X k)).natDegree ≤ e + 1 :=
        Polynomial.natDegree_mul_le.trans (add_le_add ih.1 (hΨ_var k).1)
      refine ⟨hdeg_le, ?_⟩
      rw [Polynomial.coeff_mul]
      have hsingle : ∑ p ∈ Finset.antidiagonal (e + 1),
          (Ψ (MvPolynomial.X k) ^ e).coeff p.1 * (Ψ (MvPolynomial.X k)).coeff p.2 =
          (Ψ (MvPolynomial.X k) ^ e).coeff e * (Ψ (MvPolynomial.X k)).coeff 1 := by
        refine Finset.sum_eq_single (e, 1) (fun pq hpq hne ↦ ?_) (fun h ↦ ?_)
        · rw [Finset.mem_antidiagonal] at hpq
          by_cases h1 : e < pq.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt h1), zero_mul]
          · have h2 : 1 < pq.2 := by
              have : pq.1 ≠ e := fun heq ↦ hne (Prod.ext heq (by omega))
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hΨ_var k).1.trans_lt h2), mul_zero]
        · have hmem : (e, 1) ∈ Finset.antidiagonal (e + 1) := Finset.mem_antidiagonal.mpr rfl
          exact absurd hmem h
      rw [hsingle, ih.2, (hΨ_var k).2, ← map_mul]
  -- Product over any subset `T ⊆ Finset.univ` for a multi-index `s`.
  have hmon (s : Fin (M + 1) →₀ ℕ) :
      (∏ k : Fin (M + 1), Ψ (MvPolynomial.X k) ^ (s k)).natDegree ≤ (s.sum fun _ e ↦ e) ∧
        (∏ k : Fin (M + 1), Ψ (MvPolynomial.X k) ^ (s k)).coeff (s.sum fun _ e ↦ e) =
          MvPolynomial.C (∏ k : Fin (M + 1), (Fin.cons (1 : ℝ) c : Fin (M + 1) → ℝ) k ^ (s k)) := by
    have hsupp : (s.sum fun _ e ↦ e) = ∑ k : Fin (M + 1), s k := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
    rw [hsupp]
    suffices ∀ T : Finset (Fin (M + 1)),
        (∏ k ∈ T, Ψ (MvPolynomial.X k) ^ (s k)).natDegree ≤ (∑ k ∈ T, s k) ∧
          (∏ k ∈ T, Ψ (MvPolynomial.X k) ^ (s k)).coeff (∑ k ∈ T, s k) =
            MvPolynomial.C
              (∏ k ∈ T, (Fin.cons (1 : ℝ) c : Fin (M + 1) → ℝ) k ^ (s k)) from this Finset.univ
    intro T
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha]
      have hdeg_le :
          (Ψ (MvPolynomial.X a) ^ s a * ∏ k ∈ T, Ψ (MvPolynomial.X k) ^ s k).natDegree ≤
            s a + ∑ k ∈ T, s k :=
        Polynomial.natDegree_mul_le.trans (add_le_add (hlin_pow a (s a)).1 ih.1)
      refine ⟨hdeg_le, ?_⟩
      rw [Polynomial.coeff_mul]
      have hsingle :
          ∑ pq ∈ Finset.antidiagonal (s a + ∑ k ∈ T, s k),
            (Ψ (MvPolynomial.X a) ^ s a).coeff pq.1 *
              (∏ k ∈ T, Ψ (MvPolynomial.X k) ^ s k).coeff pq.2 =
          (Ψ (MvPolynomial.X a) ^ s a).coeff (s a) *
            (∏ k ∈ T, Ψ (MvPolynomial.X k) ^ s k).coeff (∑ k ∈ T, s k) := by
        refine Finset.sum_eq_single (s a, ∑ k ∈ T, s k) (fun pq hpq hne ↦ ?_) (fun h ↦ ?_)
        · rw [Finset.mem_antidiagonal] at hpq
          by_cases h1 : s a < pq.1
          · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hlin_pow a (s a)).1.trans_lt h1),
              zero_mul]
          · have h2 : (∑ k ∈ T, s k) < pq.2 := by
              have : pq.1 ≠ s a := fun heq ↦ hne (Prod.ext heq (by omega))
              omega
            rw [Polynomial.coeff_eq_zero_of_natDegree_lt (ih.1.trans_lt h2), mul_zero]
        · have hmem : (s a, ∑ k ∈ T, s k) ∈ Finset.antidiagonal (s a + ∑ k ∈ T, s k) :=
            Finset.mem_antidiagonal.mpr rfl
          exact absurd hmem h
      rw [hsingle, (hlin_pow a (s a)).2, ih.2, ← map_mul]
  -- Sum over `s ∈ f.support` via `f.as_sum`.
  have hΨ_mon (s : Fin (M + 1) →₀ ℕ) :
      Ψ (MvPolynomial.monomial s (f.coeff s)) =
        Polynomial.C (MvPolynomial.C (f.coeff s)) *
          ∏ k : Fin (M + 1), Ψ (MvPolynomial.X k) ^ (s k) := by
    rw [MvPolynomial.monomial_eq, map_mul, Finsupp.prod_fintype _ _ (fun _ ↦ by simp), map_prod]
    simp only [map_pow]
    congr 1
    simp [Ψ, shear]
  have hdeg_all : (Ψ f).natDegree ≤ d := by
    rw [f.as_sum, map_sum]
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun s hs ↦ ?_
    rw [hΨ_mon s]
    have hs_le : (s.sum fun _ e ↦ e) ≤ d :=
      (Finset.le_sup (f := fun t : Fin (M + 1) →₀ ℕ ↦ t.sum fun _ e ↦ e) hs).trans hd
    exact (Polynomial.natDegree_C_mul_le _ _).trans ((hmon s).1.trans hs_le)
  refine ⟨hdeg_all, ?_⟩
  conv_lhs => rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff]
  rw [map_sum]
  rw [← Finset.sum_subset
    (Finset.filter_subset (fun s : Fin (M + 1) →₀ ℕ ↦ (s.sum fun _ e ↦ e) = d) f.support)]
  · refine Finset.sum_congr rfl fun s hs ↦ ?_
    rw [Finset.mem_filter] at hs
    rw [hΨ_mon s, Polynomial.coeff_C_mul, ← hs.2, (hmon s).2, ← map_mul]
  · intro s hs hnot
    rw [Finset.mem_filter] at hnot
    have hlt : (s.sum fun _ e ↦ e) < d := by
      have hs_le : (s.sum fun _ e ↦ e) ≤ d :=
        (Finset.le_sup (f := fun t : Fin (M + 1) →₀ ℕ ↦ t.sum fun _ e ↦ e) hs).trans hd
      have hne : (s.sum fun _ e ↦ e) ≠ d := fun heq ↦ hnot ⟨hs, heq⟩
      omega
    rw [hΨ_mon s, Polynomial.coeff_C_mul,
      Polynomial.coeff_eq_zero_of_natDegree_lt ((hmon s).1.trans_lt hlt), mul_zero]

/-- **Fact 5.3 over $\mathbb{R}$ (`fact:dim-red`, `main.tex:1393-1398`)**: if
$F \in \mathbb{R}[X, Y]$ ($n \ge 1$) is irreducible and $F \nmid G$, then
$\dim(V(F) \cap V(G)) \le 2n - 2$. -/
theorem semialgebraicDimXY_zeroSetXY_inter_le {n : ℕ} (hn : 1 ≤ n)
    {F G : MvPolynomial (Fin n ⊕ Fin n) ℝ} (hF : Irreducible F) (hndvd : ¬ (F ∣ G)) :
    semialgebraicDimXY (zeroSetXY F ∩ zeroSetXY G) ≤ ((2 * n - 2 : ℕ) : WithBot ℕ∞) := by
  -- Identify `Fin n ⊕ Fin n` with `Fin (M + 1)` where `M = 2 * n - 1 ≥ 1`.
  have h2n : 2 ≤ 2 * n := by omega
  obtain ⟨M, hM_eq⟩ : ∃ M : ℕ, 2 * n = M + 1 := ⟨2 * n - 1, by omega⟩
  have hM_pos : 1 ≤ M := by omega
  let eIdx : (Fin n ⊕ Fin n) ≃ Fin (M + 1) :=
    (sumFinEquivFin2n n).trans (finCongr hM_eq)
  let f : MvPolynomial (Fin (M + 1)) ℝ := MvPolynomial.renameEquiv ℝ eIdx F
  let g : MvPolynomial (Fin (M + 1)) ℝ := MvPolynomial.renameEquiv ℝ eIdx G
  have hf_irr : Irreducible f :=
    (MulEquiv.irreducible_iff (MvPolynomial.renameEquiv ℝ eIdx).toMulEquiv).mpr hF
  have hfg_ndvd : ¬ (f ∣ g) := fun ⟨q, hq⟩ ↦ hndvd
    ⟨(MvPolynomial.renameEquiv ℝ eIdx).symm q, by
      apply (MvPolynomial.renameEquiv ℝ eIdx).injective
      simp [f, g, hq, map_mul]⟩
  -- `semialgebraicDimXY (zeroSetXY F ∩ zeroSetXY G) = semialgebraicDim (zeroSet f ∩ zeroSet g)`.
  have hdim_transfer :
      semialgebraicDimXY (zeroSetXY F ∩ zeroSetXY G) =
        TauCeti.semialgebraicDim (zeroSet f ∩ zeroSet g) := by
    have himg1 :
        xyEquivFin2n ℝ n '' (zeroSetXY F ∩ zeroSetXY G) =
          zeroSet (MvPolynomial.renameEquiv ℝ (sumFinEquivFin2n n) F) ∩
            zeroSet (MvPolynomial.renameEquiv ℝ (sumFinEquivFin2n n) G) := by
      rw [Set.image_inter (xyEquivFin2n ℝ n).injective,
        image_xyEquivFin2n_zeroSetXY, image_xyEquivFin2n_zeroSetXY]
    rw [semialgebraicDimXY_eq_of_image_eq himg1]
    have hsurj : Function.Surjective (finCongr hM_eq).symm := (finCongr hM_eq).symm.surjective
    rw [← TauCeti.semialgebraicDim_image_comp_of_surjective hsurj]
    congr 1
    ext z
    simp only [mem_image, mem_inter_iff, mem_zeroSet, f, g, eIdx,
      MvPolynomial.renameEquiv_apply, MvPolynomial.eval_rename]
    refine ⟨?_, ?_⟩
    · rintro ⟨y, ⟨hyF, hyG⟩, rfl⟩
      convert And.intro hyF hyG using 2 <;> congr 1
    · rintro ⟨hzf, hzg⟩
      refine ⟨z ∘ finCongr hM_eq, ?_, by ext i; simp⟩
      simpa [Function.comp_assoc] using And.intro hzf hzg
  rw [hdim_transfer, show 2 * n - 2 = M - 1 by omega]
  -- Choose `c : Fin M → ℝ` so the top homogeneous part of `f` does not vanish at `Fin.cons 1 c`.
  let d := f.totalDegree
  have hd_pos : 1 ≤ d := by
    by_contra hd0
    have hd_eq0 : d = 0 := by omega
    have hC := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp hd_eq0
    by_cases hc0 : f.coeff 0 = 0
    · exact hf_irr.ne_zero (by rw [hC, hc0, map_zero])
    · exact hf_irr.not_isUnit (by rw [hC]; exact (IsUnit.mk0 _ hc0).map MvPolynomial.C)
  let fTop : MvPolynomial (Fin (M + 1)) ℝ :=
    ∑ s ∈ f.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = d),
      MvPolynomial.monomial s (f.coeff s)
  have hfTop_ne : fTop ≠ 0 := by
    have hsupp_ne : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf_irr.ne_zero
    obtain ⟨s₀, hs₀, hmax⟩ := Finset.exists_mem_eq_sup f.support hsupp_ne
      (fun s : Fin (M + 1) →₀ ℕ ↦ s.sum fun _ e ↦ e)
    have hd_s0 : (s₀.sum fun _ e ↦ e) = d := hmax.symm
    intro h0
    have hc := congrArg (fun P : MvPolynomial (Fin (M + 1)) ℝ ↦ P.coeff s₀) h0
    simp only [fTop, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
      AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply] at hc
    rw [Finset.sum_eq_single s₀] at hc
    · simp only [↓reduceIte] at hc
      exact (MvPolynomial.mem_support_iff.mp hs₀) hc
    · intro s _ hne; simp [hne]
    · intro hnot; exact absurd (Finset.mem_filter.mpr ⟨hs₀, hd_s0⟩) hnot
  obtain ⟨w, hw⟩ : ∃ w : Fin (M + 1) → ℝ, MvPolynomial.eval w fTop ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hfTop_ne (MvPolynomial.funext fun w ↦ by simpa using hall w)
  obtain ⟨w', hw'0, hw'⟩ : ∃ w' : Fin (M + 1) → ℝ, w' 0 ≠ 0 ∧ MvPolynomial.eval w' fTop ≠ 0 := by
    by_cases hw0 : w 0 ≠ 0
    · exact ⟨w, hw0, hw⟩
    · push Not at hw0
      have hcont : Continuous (fun t : ℝ ↦ MvPolynomial.eval (Function.update w 0 t) fTop) :=
        (continuous_mvPolynomial_eval fTop).comp
          (continuous_pi fun k ↦ by
            by_cases hk0 : k = 0
            · subst hk0
              have hfn : (fun t : ℝ ↦ Function.update w 0 t 0) = id := by funext t; simp
              rw [hfn]; exact continuous_id
            · have hfn : (fun t : ℝ ↦ Function.update w 0 t k) = fun _ ↦ w k := by
                funext t; simp [hk0]
              rw [hfn]; exact continuous_const)
      have h0_ne : MvPolynomial.eval (Function.update w 0 0) fTop ≠ 0 := by
        have hup : Function.update w 0 0 = w := by
          ext k; by_cases hk : k = 0 <;> simp [hk, hw0]
        rwa [hup]
      have hev := hcont.continuousAt.eventually_ne h0_ne
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hev
      refine ⟨Function.update w 0 (δ / 2), ?_, hball ?_⟩
      · simp; linarith
      · rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]
        linarith
  let c : Fin M → ℝ := fun i ↦ (w' 0)⁻¹ * w' i.succ
  have ha0_ne :
      (∑ s ∈ f.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = d),
        f.coeff s * ∏ k : Fin (M + 1), (Fin.cons (1 : ℝ) c : Fin (M + 1) → ℝ) k ^ (s k)) ≠ 0 := by
    have hcons : (Fin.cons (1 : ℝ) c : Fin (M + 1) → ℝ) = (w' 0)⁻¹ • w' := by
      ext k
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · simp [inv_mul_cancel₀ hw'0]
      · simp [c]
    have heval :
        (∑ s ∈ f.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = d),
          f.coeff s * ∏ k : Fin (M + 1), (Fin.cons (1 : ℝ) c : Fin (M + 1) → ℝ) k ^ (s k)) =
        ((w' 0)⁻¹) ^ d * MvPolynomial.eval w' fTop := by
      rw [hcons]
      simp only [fTop, map_sum, MvPolynomial.eval_monomial, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs ↦ ?_
      rw [Finset.mem_filter] at hs
      have hprod :
          (∏ k : Fin (M + 1), ((w' 0)⁻¹ * w' k) ^ s k) =
            ((w' 0)⁻¹) ^ d * ∏ k : Fin (M + 1), w' k ^ s k := by
        have h1 : (∏ k : Fin (M + 1), ((w' 0)⁻¹ * w' k) ^ s k) =
            ∏ k : Fin (M + 1), ((w' 0)⁻¹ ^ s k * w' k ^ s k) :=
          Finset.prod_congr rfl fun k _ ↦ mul_pow _ _ _
        rw [h1, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
        have hsum_eq : ∑ x : Fin (M + 1), s x = d := by
          rw [← hs.2, Finsupp.sum_fintype _ _ (fun _ ↦ rfl)]
        rw [hsum_eq]
      rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), hprod]
      ring
    rw [heval]
    exact mul_ne_zero (pow_ne_zero d (inv_ne_zero hw'0)) hw'
  -- Apply the invertible shear `Φ_c` to `f` and `g`.
  let shearEquiv : MvPolynomial (Fin (M + 1)) ℝ ≃ₐ[ℝ] MvPolynomial (Fin (M + 1)) ℝ :=
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
        (fun i ↦ MvPolynomial.X i.succ + MvPolynomial.C (c i) * MvPolynomial.X 0)))
      (MvPolynomial.aeval (Fin.cases (MvPolynomial.X 0)
        (fun i ↦ MvPolynomial.X i.succ - MvPolynomial.C (c i) * MvPolynomial.X 0)))
      (by
        ext k
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp)
      (by
        ext k
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp)
  let f' := shearEquiv f
  let g' := shearEquiv g
  have hf'_irr : Irreducible f' :=
    (MulEquiv.irreducible_iff shearEquiv.toMulEquiv).mpr hf_irr
  have hfg'_ndvd : ¬ (f' ∣ g') := fun ⟨q, hq⟩ ↦ hfg_ndvd
    ⟨shearEquiv.symm q, by
      apply shearEquiv.injective
      simp [f', g', hq, map_mul]⟩
  -- Homeomorphism on `ℝ^(M + 1)` corresponding to `shearEquiv`.
  let shearPt : (Fin (M + 1) → ℝ) ≃ₜ (Fin (M + 1) → ℝ) :=
    { toFun := fun z ↦ Fin.cons (z 0) (fun i ↦ z i.succ - c i * z 0)
      invFun := fun z ↦ Fin.cons (z 0) (fun i ↦ z i.succ + c i * z 0)
      left_inv := fun z ↦ by
        ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp
      right_inv := fun z ↦ by
        ext k; rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;> simp
      continuous_toFun := continuous_pi fun k ↦ by
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
        · exact continuous_apply (A := fun _ ↦ ℝ) 0
        · exact (continuous_apply (A := fun _ ↦ ℝ) i.succ).sub
            (continuous_const.mul (continuous_apply (A := fun _ ↦ ℝ) 0))
      continuous_invFun := continuous_pi fun k ↦ by
        rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
        · exact continuous_apply (A := fun _ ↦ ℝ) 0
        · exact (continuous_apply (A := fun _ ↦ ℝ) i.succ).add
            (continuous_const.mul (continuous_apply (A := fun _ ↦ ℝ) 0)) }
  have heval_shear (P_in : MvPolynomial (Fin (M + 1)) ℝ) (z : Fin (M + 1) → ℝ) :
      MvPolynomial.eval z (shearEquiv P_in) = MvPolynomial.eval (shearPt.symm z) P_in := by
    induction P_in using MvPolynomial.induction_on with
    | C r => simp [shearEquiv]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩
      · rw [map_mul, map_mul, hp, map_mul]; simp [shearEquiv, shearPt]
      · rw [map_mul, map_mul, hp, map_mul]; simp [shearEquiv, shearPt]
  have himg_S : shearPt '' (zeroSet f ∩ zeroSet g) = zeroSet f' ∩ zeroSet g' := by
    ext z
    simp only [mem_image, mem_inter_iff, mem_zeroSet, f', g', heval_shear]
    exact ⟨fun ⟨x, hx, hxz⟩ ↦ by rw [← hxz, shearPt.symm_apply_apply]; exact hx,
      fun hz ↦ ⟨shearPt.symm z, hz, shearPt.apply_symm_apply z⟩⟩
  rw [← TauCeti.semialgebraicDim_image_of_isEmbedding shearPt.isEmbedding, himg_S]
  -- Pass to `Polynomial (MvPolynomial (Fin M) ℝ)` via `finSuccEquiv ℝ M`.
  let Aring := MvPolynomial (Fin M) ℝ
  let Pf : Polynomial Aring := MvPolynomial.finSuccEquiv ℝ M f'
  let Pg : Polynomial Aring := MvPolynomial.finSuccEquiv ℝ M g'
  obtain ⟨hPf_deg_le, hPf_coeff⟩ := finSuccEquiv_shear_natDegree_and_coeff c f d le_rfl
  change Pf.natDegree ≤ d at hPf_deg_le
  change Pf.coeff d = MvPolynomial.C _ at hPf_coeff
  set a₀ : ℝ := ∑ s ∈ f.support.filter (fun s ↦ (s.sum fun _ e ↦ e) = d),
    f.coeff s * ∏ k : Fin (M + 1), (Fin.cons (1 : ℝ) c : Fin (M + 1) → ℝ) k ^ (s k)
  have hPf_deg : Pf.natDegree = d :=
    le_antisymm hPf_deg_le (Polynomial.le_natDegree_of_ne_zero
      (by rw [hPf_coeff]; exact fun h0 ↦ ha0_ne (MvPolynomial.C_injective _ _
        (h0.trans (map_zero _).symm))))
  -- Step A: Every vertical fiber of `S' := zeroSet f' ∩ zeroSet g'` is finite, so projection
  -- `Fin.tail` does not drop dimension (`semialgebraicDim S' ≤ semialgebraicDim (Fin.tail '' S')`).
  let S' := zeroSet f' ∩ zeroSet g'
  have hS'_semi : TauCeti.IsSemialgebraic S' :=
    (isSemialgebraic_zeroSet f').inter (isSemialgebraic_zeroSet g')
  have heval_cons (Q : MvPolynomial (Fin (M + 1)) ℝ) (t : ℝ) (y : Fin M → ℝ) :
      MvPolynomial.eval (Fin.cons t y) Q =
        ((MvPolynomial.finSuccEquiv ℝ M Q).map (MvPolynomial.eval y)).eval t := by
    induction Q using MvPolynomial.induction_on with
    | C r => simp [MvPolynomial.finSuccEquiv_apply]
    | add p q hp hq => simp [map_add, hp, hq]
    | mul_X p k hp =>
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨i, rfl⟩ <;>
        simp [map_mul, hp, MvPolynomial.finSuccEquiv_X_zero, MvPolynomial.finSuccEquiv_X_succ]
  have hfiber_fin (y : Fin M → ℝ) : {t : ℝ | Fin.cons t y ∈ S'}.Finite := by
    let qy : Polynomial ℝ := Pf.map (MvPolynomial.eval y)
    have hqy_ne : qy ≠ 0 := by
      intro h0
      have hc := congrArg (fun P : Polynomial ℝ ↦ P.coeff d) h0
      simp only [qy, Polynomial.coeff_map, hPf_coeff, MvPolynomial.eval_C,
        Polynomial.coeff_zero] at hc
      exact ha0_ne hc
    refine qy.roots.toFinset.finite_toSet.subset fun t ht ↦ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hqy_ne, Polynomial.IsRoot]
    have htf : Fin.cons t y ∈ zeroSet f' := ht.1
    rw [mem_zeroSet, heval_cons] at htf
    exact htf
  have hdim_le_tail : TauCeti.semialgebraicDim S' ≤ TauCeti.semialgebraicDim (Fin.tail '' S') := by
    obtain ⟨𝒞, h𝒞, hsub⟩ := hS'_semi.exists_isCAD_subset_or_disjoint
    rw [h𝒞.semialgebraicDim_eq_iSup hsub]
    refine iSup₂_le fun E hE ↦ ?_
    have hE_fin (y : Fin M → ℝ) : {t : ℝ | Fin.cons t y ∈ E}.Finite :=
      (hfiber_fin y).subset fun t ht ↦ hE.2 ht
    have hinj := h𝒞.injOn_tail_of_finite hE.1 hE_fin
    have hemb := h𝒞.isEmbedding_tail_of_injOn hE.1 hinj
    have hrange : Set.range (fun x : E ↦ Fin.tail x.1) ⊆ Fin.tail '' S' := by
      rintro _ ⟨x, rfl⟩
      exact mem_image_of_mem Fin.tail (hE.2 x.2)
    exact TauCeti.semialgebraicDim_le_of_isEmbedding hemb hrange
  -- Step B: Gauss's Lemma + Bézout over `FractionRing Aring` produces `0 ≠ R_elim : Aring`
  -- vanishing on `Fin.tail '' S'`.
  let Pmon : Polynomial Aring := Polynomial.C (MvPolynomial.C a₀⁻¹) * Pf
  have hPmon_monic : Pmon.Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff]
    have hdeg_mon : Pmon.natDegree = d := by
      have hunit_c : IsUnit (MvPolynomial.C a₀⁻¹ : Aring) :=
        (IsUnit.mk0 a₀⁻¹ (inv_ne_zero ha0_ne)).map MvPolynomial.C
      rw [Polynomial.natDegree_C_mul_of_isUnit hunit_c, hPf_deg]
    rw [hdeg_mon, Polynomial.coeff_C_mul, hPf_coeff, ← map_mul, inv_mul_cancel₀ ha0_ne, map_one]
  have hPf_irr : Irreducible Pf :=
    (MulEquiv.irreducible_iff (MvPolynomial.finSuccEquiv ℝ M).toRingEquiv.toMulEquiv).mpr hf'_irr
  have hPmon_irr : Irreducible Pmon := by
    have hunit_c : IsUnit (Polynomial.C (MvPolynomial.C a₀⁻¹ : Aring)) :=
      ((IsUnit.mk0 a₀⁻¹ (inv_ne_zero ha0_ne)).map MvPolynomial.C).map Polynomial.C
    have hassoc : Associated Pf Pmon :=
      ⟨hunit_c.unit, by dsimp [Pmon]; exact mul_comm _ _⟩
    exact hassoc.irreducible hPf_irr
  let KM := FractionRing Aring
  have hPmon_K_irr : Irreducible (Pmon.map (algebraMap Aring KM)) :=
    (hPmon_monic.irreducible_iff_irreducible_map_fraction_map (K := KM)).mp hPmon_irr
  have hnot_dvd_K : ¬ (Pmon.map (algebraMap Aring KM) ∣ Pg.map (algebraMap Aring KM)) := by
    intro hdvdK
    have hmod_map :
        (Pg %ₘ Pmon).map (algebraMap Aring KM) =
          Pg.map (algebraMap Aring KM) %ₘ Pmon.map (algebraMap Aring KM) :=
      Polynomial.map_modByMonic (algebraMap Aring KM) hPmon_monic
    have hmodK0 : Pg.map (algebraMap Aring KM) %ₘ Pmon.map (algebraMap Aring KM) = 0 :=
      (Polynomial.modByMonic_eq_zero_iff_dvd (hPmon_monic.map (algebraMap Aring KM))).mpr hdvdK
    rw [hmodK0] at hmod_map
    have hmod0 : Pg %ₘ Pmon = 0 :=
      Polynomial.map_injective _ (IsFractionRing.injective Aring KM)
        (hmod_map.trans (Polynomial.map_zero _).symm)
    have hdvd_A : Pmon ∣ Pg := (Polynomial.modByMonic_eq_zero_iff_dvd hPmon_monic).mp hmod0
    obtain ⟨Q_A, hQ_A⟩ := hdvd_A
    have hPf_dvd_Pg : Pf ∣ Pg :=
      ⟨Polynomial.C (MvPolynomial.C a₀⁻¹) * Q_A, by rw [hQ_A]; dsimp [Pmon]; ring⟩
    obtain ⟨Q_P, hQ_P⟩ := hPf_dvd_Pg
    exact hfg'_ndvd ⟨(MvPolynomial.finSuccEquiv ℝ M).symm Q_P, by
      apply (MvPolynomial.finSuccEquiv ℝ M).injective
      simpa [Pf, Pg, map_mul] using hQ_P⟩
  have hcoprime : IsCoprime (Pmon.map (algebraMap Aring KM)) (Pg.map (algebraMap Aring KM)) :=
    hPmon_K_irr.coprime_iff_not_dvd.mpr hnot_dvd_K
  obtain ⟨UK, VK, hbez⟩ := hcoprime
  -- Clear denominators of all coefficients of `UK` and `VK` in `KM = FractionRing Aring`.
  let degB := max UK.natDegree VK.natDegree + 1
  have hsurj_u (i : Fin degB) := IsLocalization.surj (nonZeroDivisors Aring) (UK.coeff i.1)
  have hsurj_v (i : Fin degB) := IsLocalization.surj (nonZeroDivisors Aring) (VK.coeff i.1)
  let denU : Fin degB → nonZeroDivisors Aring := fun i ↦ (hsurj_u i).choose.2
  let denV : Fin degB → nonZeroDivisors Aring := fun i ↦ (hsurj_v i).choose.2
  let R_elim : Aring := ∏ i : Fin degB, ((denU i).1 * (denV i).1)
  have hR_elim_ne : R_elim ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦
      mul_ne_zero (nonZeroDivisors.ne_zero (denU i).2) (nonZeroDivisors.ne_zero (denV i).2)
  -- Show `UK` and `VK` multiplied by `C (algebraMap Aring KM R_elim)` lift to `Polynomial Aring`.
  have hlift_poly (Q : Polynomial KM) (hdeg : Q.natDegree < degB)
      (denQ : Fin degB → nonZeroDivisors Aring)
      (hden_dvd : ∀ i : Fin degB, (denQ i).1 ∣ R_elim)
      (numQ : Fin degB → Aring)
      (hspec : ∀ i : Fin degB,
        Q.coeff i.1 * algebraMap Aring KM (denQ i).1 = algebraMap Aring KM (numQ i)) :
      ∃ Q_A : Polynomial Aring,
        Q_A.map (algebraMap Aring KM) = Polynomial.C (algebraMap Aring KM R_elim) * Q := by
    choose quotQ hquotQ using hden_dvd
    refine ⟨∑ i : Fin degB, Polynomial.monomial i.1 (numQ i * quotQ i), ?_⟩
    ext m
    rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    by_cases hm : m < degB
    · rw [Finset.sum_eq_single ⟨m, hm⟩]
      · rw [Polynomial.coeff_monomial_same, map_mul]
        have h1 := hspec ⟨m, hm⟩
        have h2 := congrArg (algebraMap Aring KM) (hquotQ ⟨m, hm⟩)
        rw [map_mul] at h2
        rw [← h1, h2]
        ring
      · intro j _ hjm
        have : j.1 ≠ m := fun heq ↦ hjm (Fin.ext heq)
        simp [Polynomial.coeff_monomial, this]
      · intro hnot; exact absurd (Finset.mem_univ _) hnot
    · have hzero_sum : (∑ i : Fin degB,
          (Polynomial.monomial i.1 (numQ i * quotQ i)).coeff m) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by
          have : i.1 ≠ m := by omega
          simp [Polynomial.coeff_monomial, this]
      rw [hzero_sum, map_zero,
        Polynomial.coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (not_lt.mp hm)), mul_zero]
  obtain ⟨UA, hUA⟩ := hlift_poly UK (by omega) denU
    (fun i ↦ dvd_trans ⟨(denV i).1, rfl⟩
      (Finset.dvd_prod_of_mem (fun j ↦ (denU j).1 * (denV j).1) (Finset.mem_univ i)))
    (fun i ↦ (hsurj_u i).choose.1) (fun i ↦ (hsurj_u i).choose_spec)
  obtain ⟨VA, hVA⟩ := hlift_poly VK (by omega) denV
    (fun i ↦ dvd_trans ⟨(denU i).1, mul_comm _ _⟩
      (Finset.dvd_prod_of_mem (fun j ↦ (denU j).1 * (denV j).1) (Finset.mem_univ i)))
    (fun i ↦ (hsurj_v i).choose.1) (fun i ↦ (hsurj_v i).choose_spec)
  have hbez_A : UA * Pmon + VA * Pg = Polynomial.C R_elim := by
    apply Polynomial.map_injective _ (IsFractionRing.injective Aring KM)
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, hUA, hVA]
    calc Polynomial.C ((algebraMap Aring KM) R_elim) * UK * Pmon.map (algebraMap Aring KM) +
            Polynomial.C ((algebraMap Aring KM) R_elim) * VK * Pg.map (algebraMap Aring KM)
        = Polynomial.C ((algebraMap Aring KM) R_elim) *
            (UK * Pmon.map (algebraMap Aring KM) + VK * Pg.map (algebraMap Aring KM)) := by ring
      _ = Polynomial.C ((algebraMap Aring KM) R_elim) := by rw [hbez, mul_one]
  have htail_sub : Fin.tail '' S' ⊆ zeroSet R_elim := by
    rintro _ ⟨x, ⟨hxf, hxg⟩, rfl⟩
    have hx_cons : Fin.cons (x 0) (Fin.tail x) = x := Fin.cons_self_tail x
    rw [mem_zeroSet, ← hx_cons, heval_cons] at hxf hxg
    have hPmon_eval : (Pmon.map (MvPolynomial.eval (Fin.tail x))).eval (x 0) = 0 := by
      simp only [Pmon, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_mul,
        Polynomial.eval_C]
      change MvPolynomial.eval (Fin.tail x) (MvPolynomial.C a₀⁻¹) *
        (Pf.map (MvPolynomial.eval (Fin.tail x))).eval (x 0) = 0
      rw [hxf, mul_zero]
    have hbez_eval := congrArg
      (fun P : Polynomial Aring ↦ (P.map (MvPolynomial.eval (Fin.tail x))).eval (x 0)) hbez_A
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_mul, Polynomial.eval_C] at hbez_eval
    change _ * (Pmon.map (MvPolynomial.eval (Fin.tail x))).eval (x 0) +
      _ * (Pg.map (MvPolynomial.eval (Fin.tail x))).eval (x 0) =
      MvPolynomial.eval (Fin.tail x) R_elim at hbez_eval
    rw [hPmon_eval, hxg, mul_zero, mul_zero, add_zero] at hbez_eval
    exact hbez_eval.symm
  exact hdim_le_tail.trans
    ((TauCeti.semialgebraicDim_mono htail_sub).trans
      (semialgebraicDim_zeroSet_le hM_pos hR_elim_ne))

end Papers.arxiv_2609_17082
