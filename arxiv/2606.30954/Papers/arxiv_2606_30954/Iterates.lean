module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mujahid Abbas, Alemayehu G. Negash, Meaza
   F. Bogale, "Perimetric Contractions and Their Iterates in Complete $b$-Metric Spaces",
   arXiv:2606.30954, https://arxiv.org/abs/2606.30954. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Dynamics.PeriodicPts.Defs
public import Papers.arxiv_2606_30954.ContinuityAndPeriods

import PaperLib.Topology.FixedPoint.Edelstein
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Tactic

/-!
# Higher Iterates, Fixed Points, and Even Iterates for MCPTs

Main iterate and fixed-point theorems for mappings contracting perimeters of triangles (MCPTs)
on $b$-metric spaces from Abbas–Negash–Bogale (`arXiv:2606.30954`):

1. **Threshold graphic contraction for non-periodic MCPTs (repaired)**:
   `exists_threshold_graphicContraction_iterate_of_isMCPT` proves that when $f$ has no periodic
   points of prime period $2$, there exists $n_0 \ge 1$ such that for every $n \ge n_0$,
   $s q^n < 1$ and $f^n$ is a continuous graphic contraction with constant $\mu_n$ satisfying
   $s \mu_n < 1$.
2. **Fixed-point existence and orbital convergence**: `exists_isFixedPt_and_convergesTo_of_isMCPT`,
   `exists_isFixedPt_of_isMCPT`, `exists_threshold_weaklyPicard_iterate_of_isMCPT`, and
   `exists_periodicPt_minimalPeriod_le_two_of_isMCPT`.
3. **Even iterates in the presence of a 2-cycle**:
   `exists_threshold_graphicContraction_even_iterate_of_isMCPT` proves that when $f$ admits a
   periodic point of prime period $2$, there exists $n_0 \ge 1$ such that for all $n \ge n_0$,
   $s q^{2n} < 1$ and $f^{2n}$ is a continuous graphic contraction with exact coefficient
   $\lambda_n = \frac{s q^{2n}}{1 - s q^{2n}}$.

## Main declarations

- `Papers.arxiv_2606_30954.exists_threshold_graphicContraction_iterate_of_isMCPT`.
- `Papers.arxiv_2606_30954.exists_isFixedPt_and_convergesTo_of_isMCPT`,
  `Papers.arxiv_2606_30954.exists_isFixedPt_of_isMCPT`,
  `Papers.arxiv_2606_30954.exists_threshold_weaklyPicard_iterate_of_isMCPT`,
  `Papers.arxiv_2606_30954.exists_periodicPt_minimalPeriod_le_two_of_isMCPT`.
- `Papers.arxiv_2606_30954.exists_threshold_graphicContraction_even_iterate_of_isMCPT`.

## Source correspondence

- `\label{thm:main_nonperiodic}` (repaired):
  `exists_threshold_graphicContraction_iterate_of_isMCPT`.
- `\label{cor:fixedpoint}`: `exists_isFixedPt_and_convergesTo_of_isMCPT`,
  `exists_isFixedPt_of_isMCPT`, `exists_threshold_weaklyPicard_iterate_of_isMCPT`.
- `\label{cor:periodic_atmost2}`: `exists_periodicPt_minimalPeriod_le_two_of_isMCPT`.
- `\label{thm:even_iterates}`: `exists_threshold_graphicContraction_even_iterate_of_isMCPT`.

## Formalization Notes

Theorem `\label{thm:main_nonperiodic}` in `arXiv:2606.30954` claims that the exact coefficient
$\lambda_n = \frac{s q^n}{1 - s q^n}$ holds for every $n$ with $s q^n < 1$ whenever $|X| \ge 3$ and
no 2-cycle exists. Both the exact formula $\lambda_n$ (for all $n \ge 2$) and the threshold
condition $s q^n < 1$ fail when a Picard orbit enters a fixed point at an intermediate index
$n < T < 2n$ (`ErrataCounterexamples.lean`). `exists_threshold_graphicContraction_iterate_of_isMCPT`
formalizes the sharp repaired threshold $2 s (s + 1)^3 q^{n_0} < 1$ (without requiring unused
completeness or $|X| \ge 3$ assumptions), while
`exists_threshold_graphicContraction_even_iterate_of_isMCPT` proves the exact coefficient
$\lambda_n = \frac{s q^{2n}}{1 - s q^{2n}}$ for even iterates in the 2-cycle case (without
requiring unused completeness or $s q^2 < 1$ assumptions).
-/

@[expose] public section

namespace Papers.arxiv_2606_30954

open BMetric Filter Function Set

section HelperLemmas

variable {X : Type*}

private lemma bTrianglePerimeter_iterate_le_of_pairwise_ne {d : X → X → ℝ} {q : ℝ} {f : X → X}
    (hq : IsMCPTWith d q f) {u v w : X} {m : ℕ}
    (hne : ∀ k < m, f^[k] u ≠ f^[k] v ∧ f^[k] v ≠ f^[k] w ∧ f^[k] u ≠ f^[k] w) :
    bTrianglePerimeter d (f^[m] u) (f^[m] v) (f^[m] w) ≤
      q ^ m * bTrianglePerimeter d u v w := by
  induction m with
  | zero => simp
  | succ m ih =>
      have hm := hne m (Nat.lt_succ_self m)
      have ih' := ih fun k hk ↦ hne k (Nat.lt_succ_of_lt hk)
      have hstep :
          bTrianglePerimeter d (f^[m + 1] u) (f^[m + 1] v) (f^[m + 1] w) ≤
            q * bTrianglePerimeter d (f^[m] u) (f^[m] v) (f^[m] w) := by
        simpa only [iterate_succ_apply'] using hq.bound hm.1 hm.2.1 hm.2.2
      calc
        bTrianglePerimeter d (f^[m + 1] u) (f^[m + 1] v) (f^[m + 1] w)
          ≤ q * bTrianglePerimeter d (f^[m] u) (f^[m] v) (f^[m] w) := hstep
        _ ≤ q * (q ^ m * bTrianglePerimeter d u v w) :=
            mul_le_mul_of_nonneg_left ih' hq.q_nonneg
        _ = q ^ (m + 1) * bTrianglePerimeter d u v w := by ring

private lemma isFixedPt_iterate_of_iterate_eq {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {f : X → X} (hf : IsMCPT d f) (hno2 : ∀ z : X, minimalPeriod f z ≠ 2) {x : X} {a b : ℕ}
    (hab : a < b) (heq : f^[a] x = f^[b] x) : IsFixedPt f (f^[a] x) := by
  have hper_eq : f^[b - a] (f^[a] x) = f^[a] x := by
    rw [← iterate_add_apply, Nat.sub_add_cancel hab.le, heq]
  have hmem : f^[a] x ∈ periodicPts f := mk_mem_periodicPts (by omega) hper_eq
  rcases minimalPeriod_eq_one_or_two_of_mem_periodicPts hd hf hmem with h1 | h2
  · exact minimalPeriod_eq_one_iff_isFixedPt.mp h1
  · exact absurd h2 (hno2 (f^[a] x))

private lemma iterate_ge_eq_of_isFixedPt {f : X → X} {x₀ : X} {T k : ℕ}
    (hT : IsFixedPt f (f^[T] x₀)) (hTk : T ≤ k) : f^[k] x₀ = f^[T] x₀ := by
  have hk : k = (k - T) + T := (Nat.sub_add_cancel hTk).symm
  rw [hk, iterate_add_apply, hT.iterate]

end HelperLemmas

section NonperiodicIterates

variable {X : Type*}

private lemma dist_iterate_two_mul_le_of_no_fixedPt_below {s q : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hq : IsMCPTWith d q f)
    (hno2 : ∀ z : X, minimalPeriod f z ≠ 2) {x₀ : X} {n : ℕ} (hn : 0 < n)
    (hnofix : ∀ t < 2 * n, ¬ IsFixedPt f (f^[t] x₀)) :
    d (f^[n] x₀) (f^[2 * n] x₀) ≤
      s * q ^ n * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀)) := by
  have hne : ∀ k < n,
      f^[k] x₀ ≠ f^[k] (f^[n] x₀) ∧ f^[k] (f^[n] x₀) ≠ f^[k] (f^[2 * n] x₀) ∧
        f^[k] x₀ ≠ f^[k] (f^[2 * n] x₀) := by
    intro k hk
    rw [← iterate_add_apply, ← iterate_add_apply]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      exact hnofix k (by omega) (isFixedPt_iterate_of_iterate_eq hd hq.isMCPT hno2 (by omega) heq)
    · intro heq
      exact hnofix (k + n) (by omega)
        (isFixedPt_iterate_of_iterate_eq hd hq.isMCPT hno2 (by omega) heq)
    · intro heq
      exact hnofix k (by omega) (isFixedPt_iterate_of_iterate_eq hd hq.isMCPT hno2 (by omega) heq)
  have hper := bTrianglePerimeter_iterate_le_of_pairwise_ne hq hne
  have hn1 : f^[n] (f^[n] x₀) = f^[2 * n] x₀ := by
    rw [← iterate_add_apply, two_mul]
  have hn2 : f^[n] (f^[2 * n] x₀) = f^[3 * n] x₀ := by
    rw [← iterate_add_apply]
    congr 1
    ring
  rw [hn1, hn2] at hper
  have hlb : (s + 1) / s * d (f^[n] x₀) (f^[2 * n] x₀) ≤
      bTrianglePerimeter d (f^[n] x₀) (f^[2 * n] x₀) (f^[3 * n] x₀) :=
    mul_dist_le_bTrianglePerimeter hd (f^[n] x₀) (f^[2 * n] x₀) (f^[3 * n] x₀)
  have hub : bTrianglePerimeter d x₀ (f^[n] x₀) (f^[2 * n] x₀) ≤
      (s + 1) * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀)) :=
    bTrianglePerimeter_le_mul_add hd x₀ (f^[n] x₀) (f^[2 * n] x₀)
  have hchain : (s + 1) / s * d (f^[n] x₀) (f^[2 * n] x₀) ≤
      q ^ n * ((s + 1) * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀))) :=
    hlb.trans (hper.trans (mul_le_mul_of_nonneg_left hub (pow_nonneg hq.q_nonneg n)))
  have hmul := mul_le_mul_of_nonneg_right hchain hd.s_nonneg
  have hdiv : (s + 1) / s * d (f^[n] x₀) (f^[2 * n] x₀) * s =
      (s + 1) * d (f^[n] x₀) (f^[2 * n] x₀) := by
    field_simp [hd.pos.ne']
  rw [hdiv] at hmul
  have hmul' : (s + 1) * d (f^[n] x₀) (f^[2 * n] x₀) ≤
      (s + 1) * (s * q ^ n * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀))) := by
    linarith
  exact le_of_mul_le_mul_left hmul' (by linarith [hd.one_le])

private lemma dist_iterate_two_mul_le_of_fixedPt_between {s q : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hq : IsMCPTWith d q f)
    (hno2 : ∀ z : X, minimalPeriod f z ≠ 2) {x₀ : X} {n : ℕ}
    (hne : f^[n] x₀ ≠ f^[2 * n] x₀) (hfix : ∃ t < 2 * n, IsFixedPt f (f^[t] x₀)) :
    2 * d (f^[n] x₀) (f^[2 * n] x₀) ≤
      q ^ n * (s + 1) ^ 3 * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀)) := by
  classical
  let T := Nat.find hfix
  have hT_lt : T < 2 * n := (Nat.find_spec hfix).1
  have hT_fix : IsFixedPt f (f^[T] x₀) := (Nat.find_spec hfix).2
  have hT_min : ∀ t < T, ¬ IsFixedPt f (f^[t] x₀) := fun t ht h ↦
    Nat.find_min hfix ht (⟨ht.trans hT_lt, h⟩)
  have hnT : n < T := by
    by_contra hle
    push Not at hle
    have h1 := iterate_ge_eq_of_isFixedPt hT_fix hle
    have h2 := iterate_ge_eq_of_isFixedPt hT_fix (le_trans hle (by omega : n ≤ 2 * n))
    exact hne (h1.trans h2.symm)
  let r := T - n
  have hr_pos : 0 < r := by omega
  have hr_lt : r < n := by omega
  have hnr : n + r = T := Nat.add_sub_cancel' hnT.le
  have h2n_eq : f^[2 * n] x₀ = f^[T] x₀ := iterate_ge_eq_of_isFixedPt hT_fix hT_lt.le
  have hne1 : ∀ k < n,
      f^[k] x₀ ≠ f^[k] (f^[r] x₀) ∧ f^[k] (f^[r] x₀) ≠ f^[k] (f^[n] x₀) ∧
        f^[k] x₀ ≠ f^[k] (f^[n] x₀) := by
    intro k hk
    rw [← iterate_add_apply, ← iterate_add_apply]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      exact hT_min k (by omega)
        (isFixedPt_iterate_of_iterate_eq hd hq.isMCPT hno2 (by omega) heq)
    · intro heq
      exact hT_min (k + r) (by omega)
        (isFixedPt_iterate_of_iterate_eq hd hq.isMCPT hno2 (by omega) heq)
    · intro heq
      exact hT_min k (by omega)
        (isFixedPt_iterate_of_iterate_eq hd hq.isMCPT hno2 (by omega) heq)
  have hper1 := bTrianglePerimeter_iterate_le_of_pairwise_ne hq hne1
  rw [← iterate_add_apply, ← iterate_add_apply, hnr, ← two_mul, h2n_eq,
    bTrianglePerimeter_self_right hd] at hper1
  have hne2 : ∀ k < r,
      f^[k] x₀ ≠ f^[k] (f^[n] x₀) ∧ f^[k] (f^[n] x₀) ≠ f^[k] (f^[T] x₀) ∧
        f^[k] x₀ ≠ f^[k] (f^[T] x₀) := by
    intro k hk
    rw [← iterate_add_apply, hT_fix.iterate k]
    refine ⟨?_, ?_, ?_⟩
    · intro heq
      exact hT_min k (by omega)
        (isFixedPt_iterate_of_iterate_eq hd hq.isMCPT hno2 (by omega) heq)
    · intro heq
      exact hT_min (k + n) (by omega)
        (isFixedPt_iterate_of_iterate_eq hd hq.isMCPT hno2 (by omega) heq)
    · intro heq
      exact hT_min k (by omega)
        (isFixedPt_iterate_of_iterate_eq hd hq.isMCPT hno2 (by omega) heq)
  have hper2 := bTrianglePerimeter_iterate_le_of_pairwise_ne hq hne2
  rw [← iterate_add_apply, add_comm r n, hnr, hT_fix.iterate r,
    bTrianglePerimeter_self_right hd] at hper2
  have hqr_le : q ^ r ≤ 1 := pow_le_one₀ hq.q_nonneg hq.q_lt_one.le
  have hub2 : bTrianglePerimeter d x₀ (f^[n] x₀) (f^[T] x₀) ≤
      (s + 1) * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[T] x₀)) :=
    bTrianglePerimeter_le_mul_add hd x₀ (f^[n] x₀) (f^[T] x₀)
  have hrp_le : 2 * d (f^[r] x₀) (f^[T] x₀) ≤
      (s + 1) * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[T] x₀)) := by
    have hP2_nn : 0 ≤ bTrianglePerimeter d x₀ (f^[n] x₀) (f^[T] x₀) :=
      bTrianglePerimeter_nonneg hd x₀ (f^[n] x₀) (f^[T] x₀)
    exact hper2.trans ((mul_le_of_le_one_left hP2_nn hqr_le).trans hub2)
  have htri_nr : d (f^[n] x₀) (f^[r] x₀) ≤
      s * (d (f^[n] x₀) (f^[T] x₀) + d (f^[T] x₀) (f^[r] x₀)) :=
    hd.triangle (f^[n] x₀) (f^[r] x₀) (f^[T] x₀)
  rw [hd.symm (f^[T] x₀) (f^[r] x₀)] at htri_nr
  let D : ℝ := d x₀ (f^[n] x₀)
  let B : ℝ := d (f^[n] x₀) (f^[T] x₀)
  have hD_nn : 0 ≤ D := hd.nonneg _ _
  have hB_nn : 0 ≤ B := hd.nonneg _ _
  have hs1 : 1 ≤ s := hd.one_le
  have hnr_bound : 2 * d (f^[n] x₀) (f^[r] x₀) ≤ (2 * s + s * (s + 1)) * (D + B) := by
    calc
      2 * d (f^[n] x₀) (f^[r] x₀)
        ≤ 2 * s * B + s * (2 * d (f^[r] x₀) (f^[T] x₀)) := by nlinarith
      _ ≤ 2 * s * B + s * ((s + 1) * (D + B)) := by
          gcongr
      _ ≤ 2 * s * (D + B) + s * ((s + 1) * (D + B)) := by
          gcongr
          linarith
      _ = (2 * s + s * (s + 1)) * (D + B) := by ring
  have hDB_bound : D + d (f^[n] x₀) (f^[r] x₀) ≤ (s + 1) ^ 2 * (D + B) := by
    have h2 : 2 * (D + d (f^[n] x₀) (f^[r] x₀)) ≤ 2 * (s + 1) ^ 2 * (D + B) := by
      have hpoly : 2 + 2 * s + s * (s + 1) ≤ 2 * (s + 1) ^ 2 := by nlinarith
      calc
        2 * (D + d (f^[n] x₀) (f^[r] x₀))
          = 2 * D + 2 * d (f^[n] x₀) (f^[r] x₀) := by ring
        _ ≤ 2 * D + (2 * s + s * (s + 1)) * (D + B) := by linarith
        _ ≤ 2 * (D + B) + (2 * s + s * (s + 1)) * (D + B) := by
            gcongr
            linarith
        _ = (2 + 2 * s + s * (s + 1)) * (D + B) := by ring
        _ ≤ 2 * (s + 1) ^ 2 * (D + B) := by gcongr
    linarith
  have hub1 : bTrianglePerimeter d x₀ (f^[r] x₀) (f^[n] x₀) ≤
      (s + 1) ^ 3 * (D + B) := by
    rw [bTrianglePerimeter_comm_right hd]
    calc
      bTrianglePerimeter d x₀ (f^[n] x₀) (f^[r] x₀)
        ≤ (s + 1) * (D + d (f^[n] x₀) (f^[r] x₀)) :=
          bTrianglePerimeter_le_mul_add hd x₀ (f^[n] x₀) (f^[r] x₀)
      _ ≤ (s + 1) * ((s + 1) ^ 2 * (D + B)) :=
          mul_le_mul_of_nonneg_left hDB_bound (by linarith)
      _ = (s + 1) ^ 3 * (D + B) := by ring
  rw [h2n_eq]
  calc
    2 * d (f^[n] x₀) (f^[T] x₀) ≤ q ^ n * bTrianglePerimeter d x₀ (f^[r] x₀) (f^[n] x₀) := hper1
    _ ≤ q ^ n * ((s + 1) ^ 3 * (D + B)) :=
        mul_le_mul_of_nonneg_left hub1 (pow_nonneg hq.q_nonneg n)
    _ = q ^ n * (s + 1) ^ 3 * (D + B) := by ring

/-- **Repaired non-periodic iterate theorem** (replacing `\label{thm:main_nonperiodic}`): if
$(X, d)$ is a $b$-metric space with constant $s \ge 1$ and $f : X \to X$ is an MCPT with
contraction constant $q \in [0, 1)$ admitting no periodic points of prime period $2$, then there
exists $n_0 \ge 1$ such that for all $n \ge n_0$, we have $s q^n < 1$ and $f^n$ is a continuous
graphic contraction with constant $\mu_n$ satisfying $s \mu_n < 1$. -/
theorem exists_threshold_graphicContraction_iterate_of_isMCPT {s q : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hq : IsMCPTWith d q f)
    (hno2 : ∀ x : X, minimalPeriod f x ≠ 2) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
      s * q ^ n < 1 ∧
        (∃ μ : ℝ, s * μ < 1 ∧ IsGraphicContractionWith d μ (f^[n])) ∧
        @Continuous X X (inducedTopology d) (inducedTopology d) (f^[n]) := by
  have hs1 : 1 ≤ s := hd.one_le
  let C : ℝ := 2 * s * (s + 1) ^ 3
  have hC_pos : 0 < C := by positivity
  obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos zero_lt_one hC_pos) hq.q_lt_one
  refine ⟨max N 1, by omega, fun n hn ↦ ?_⟩
  have hn_pos : 0 < n := by omega
  have hqn_le : q ^ n ≤ q ^ N := pow_le_pow_of_le_one hq.q_nonneg hq.q_lt_one.le (by omega)
  have hCqn : C * q ^ n < 1 := by
    calc
      C * q ^ n ≤ C * q ^ N := mul_le_mul_of_nonneg_left hqn_le hC_pos.le
      _ < C * (1 / C) := mul_lt_mul_of_pos_left hN hC_pos
      _ = 1 := mul_div_cancel₀ 1 hC_pos.ne'
  have hs_le_C : s ≤ C := by
    have hpow3 : 1 ≤ (s + 1) ^ 3 := one_le_pow₀ (by linarith)
    dsimp [C]
    nlinarith
  have hsqn : s * q ^ n < 1 := by
    calc
      s * q ^ n ≤ C * q ^ n := mul_le_mul_of_nonneg_right hs_le_C (pow_nonneg hq.q_nonneg n)
      _ < 1 := hCqn
  let A : ℝ := (s + 1) ^ 3 * q ^ n
  have hA_nn : 0 ≤ A := mul_nonneg (pow_nonneg (by linarith) 3) (pow_nonneg hq.q_nonneg n)
  have h2sA : 2 * s * A < 1 := by
    dsimp [A, C] at hCqn ⊢
    linarith
  have hsA : s * A < 1 / 2 := by linarith
  have hA_lt_one : A < 1 := by nlinarith
  have h2A_gt : 1 < 2 - A := by linarith
  let μ : ℝ := A / (2 - A)
  have hμ_nn : 0 ≤ μ := div_nonneg hA_nn (by linarith)
  have hμ_lt_one : μ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hsμ : s * μ < 1 := by
    rw [mul_div_assoc', div_lt_one (by linarith)]
    linarith
  refine ⟨hsqn, ⟨μ, hsμ, hμ_nn, hμ_lt_one, fun x₀ ↦ ?_⟩, ?_⟩
  · rw [hd.symm (f^[n] (f^[n] x₀)) (f^[n] x₀), hd.symm (f^[n] x₀) x₀, ← iterate_add_apply,
      ← two_mul]
    by_cases heq : f^[n] x₀ = f^[2 * n] x₀
    · rw [heq, hd.self]
      exact mul_nonneg hμ_nn (hd.nonneg _ _)
    · have hB : 2 * d (f^[n] x₀) (f^[2 * n] x₀) ≤
          A * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀)) := by
        by_cases hfix : ∃ t < 2 * n, IsFixedPt f (f^[t] x₀)
        · have hb := dist_iterate_two_mul_le_of_fixedPt_between hd hq hno2 heq hfix
          dsimp [A]
          linarith
        · push Not at hfix
          have hb := dist_iterate_two_mul_le_of_no_fixedPt_below hd hq hno2 hn_pos hfix
          have h2s_le : 2 * s ≤ (s + 1) ^ 3 := by nlinarith [sq_nonneg s]
          have hsum_nn : 0 ≤ d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀) :=
            add_nonneg (hd.nonneg _ _) (hd.nonneg _ _)
          have hqn_nn : 0 ≤ q ^ n := pow_nonneg hq.q_nonneg n
          dsimp [A]
          calc
            2 * d (f^[n] x₀) (f^[2 * n] x₀)
              ≤ 2 * (s * q ^ n * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀))) := by linarith
            _ = 2 * s * q ^ n * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀)) := by ring
            _ ≤ (s + 1) ^ 3 * q ^ n * (d x₀ (f^[n] x₀) + d (f^[n] x₀) (f^[2 * n] x₀)) := by
                gcongr
      have hrearr : (2 - A) * d (f^[n] x₀) (f^[2 * n] x₀) ≤ A * d x₀ (f^[n] x₀) := by linarith
      calc
        d (f^[n] x₀) (f^[2 * n] x₀)
          ≤ (A * d x₀ (f^[n] x₀)) / (2 - A) := (le_div_iff₀ (by linarith)).mpr (by linarith)
        _ = μ * d x₀ (f^[n] x₀) := by
            dsimp [μ]
            ring
  · let _ : TopologicalSpace X := inducedTopology d
    exact (continuous_of_isMCPT hd hq.isMCPT).iterate n

/-- Fixed-point existence and orbital convergence for sufficiently large iterates
(`cor:fixedpoint`): if $(X, d)$ is a nonempty complete $b$-metric space and $f$ is an MCPT without
periodic points of prime period $2$, then $\mathrm{Fix}(f)$ is nonempty, and for all sufficiently
large $n \ge n_0$, every orbit of $f^n$ converges to a fixed point of $f$. -/
theorem exists_isFixedPt_and_convergesTo_of_isMCPT [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) (hc : IsComplete d) {f : X → X} (hf : IsMCPT d f)
    (hno2 : ∀ x : X, minimalPeriod f x ≠ 2) :
    (fixedPoints f).Nonempty ∧
      ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
        ∀ x₀ : X, ∃ l ∈ fixedPoints f, ConvergesTo d (fun k ↦ (f^[n])^[k] x₀) l := by
  obtain ⟨q, hq⟩ := hf
  obtain ⟨n₀, hn₀, hthresh⟩ := exists_threshold_graphicContraction_iterate_of_isMCPT hd hq hno2
  have horb : ∀ n ≥ n₀,
      ∀ x₀ : X, ∃ l ∈ fixedPoints f, ConvergesTo d (fun k ↦ (f^[n])^[k] x₀) l := by
    intro n hn x₀
    obtain ⟨_, ⟨μ, hsμ, hgraph_contr⟩, hcont⟩ := hthresh n hn
    have hclosed : HasClosedGraph d (f^[n]) := hasClosedGraph_of_continuous hd hcont
    obtain ⟨l, hl_fixn, hl_conv⟩ :=
      (graphicContraction_fixedPt_and_convergesTo hd hc hgraph_contr hsμ hclosed).2 x₀
    have hl_fix : IsFixedPt f l := by
      have hfix_eq : fixedPoints (f^[n]) = fixedPoints f :=
        fixedPoints_iterate_eq_of_isMCPT hd hq.isMCPT hno2 (by omega)
      have hl_mem : l ∈ fixedPoints (f^[n]) := hl_fixn
      rwa [hfix_eq] at hl_mem
    exact ⟨l, hl_fix, hl_conv⟩
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨l, hl, _⟩ := horb n₀ le_rfl x₀
  exact ⟨⟨l, hl⟩, n₀, hn₀, horb⟩

/-- Every MCPT without periodic points of prime period $2$ on a nonempty complete $b$-metric space
possesses a fixed point (`cor:fixedpoint`). -/
theorem exists_isFixedPt_of_isMCPT [Nonempty X] {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    (hc : IsComplete d) {f : X → X} (hf : IsMCPT d f) (hno2 : ∀ x : X, minimalPeriod f x ≠ 2) :
    ∃ x : X, IsFixedPt f x :=
  (exists_isFixedPt_and_convergesTo_of_isMCPT hd hc hf hno2).1

/-- For every MCPT without periodic points of prime period $2$ on a nonempty complete $b$-metric
space, all sufficiently large iterates $f^n$ ($n \ge n_0 \ge 1$) are weakly Picard operators. -/
theorem exists_threshold_weaklyPicard_iterate_of_isMCPT {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) (hc : IsComplete d) {f : X → X} (hf : IsMCPT d f)
    (hno2 : ∀ x : X, minimalPeriod f x ≠ 2) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀, IsWeaklyPicard d (f^[n]) := by
  rcases isEmpty_or_nonempty X with hempty | hne
  · refine ⟨1, zero_lt_one, fun n _ x ↦ (hempty.false x).elim⟩
  · obtain ⟨_, n₀, hn₀, horb⟩ := exists_isFixedPt_and_convergesTo_of_isMCPT hd hc hf hno2
    refine ⟨n₀, hn₀, fun n hn x₀ ↦ ?_⟩
    obtain ⟨l, hl_fix, hl_conv⟩ := horb n hn x₀
    exact ⟨l, hl_conv, hl_fix.iterate n⟩

/-- Unified existence and cardinality bound $1 \le |\mathrm{Fix}(f)| \le 2$ for an MCPT without
periodic points of prime period $2$ on a nonempty complete $b$-metric space. -/
theorem one_le_ncard_fixedPoints_and_le_two_of_isMCPT [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) (hc : IsComplete d) {f : X → X} (hf : IsMCPT d f)
    (hno2 : ∀ x : X, minimalPeriod f x ≠ 2) :
    1 ≤ (fixedPoints f).ncard ∧ (fixedPoints f).ncard ≤ 2 := by
  obtain ⟨x, hx⟩ := exists_isFixedPt_of_isMCPT hd hc hf hno2
  have hfin : (fixedPoints f).Finite := finite_fixedPoints_of_isMCPT hd hf
  have hne : (fixedPoints f).Nonempty := ⟨x, hx⟩
  exact ⟨(Set.ncard_pos hfin).mpr hne, ncard_fixedPoints_le_two_of_isMCPT hd hf⟩

/-- Every MCPT on a nonempty complete $b$-metric space admits a periodic point whose prime period
is at most $2$ (`cor:periodic_atmost2`). -/
theorem exists_periodicPt_minimalPeriod_le_two_of_isMCPT [Nonempty X] {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) (hc : IsComplete d) {f : X → X} (hf : IsMCPT d f) :
    ∃ x : X, x ∈ periodicPts f ∧ minimalPeriod f x ≤ 2 := by
  by_cases h2 : ∃ y : X, minimalPeriod f y = 2
  · obtain ⟨y, hy⟩ := h2
    exact ⟨y, minimalPeriod_pos_iff_mem_periodicPts.mp (by omega), by omega⟩
  · push Not at h2
    obtain ⟨x, hx⟩ := exists_isFixedPt_of_isMCPT hd hc hf h2
    exact ⟨x, ⟨1, zero_lt_one, hx⟩,
      (minimalPeriod_eq_one_iff_isFixedPt.mpr hx).le.trans (by decide)⟩

end NonperiodicIterates

section EvenIterates

variable {X : Type*}

private lemma iterate_mem_periodicPts {f : X → X} {z : X}
    (hz : z ∈ periodicPts f) (k : ℕ) : f^[k] z ∈ periodicPts f := by
  obtain ⟨p, hp0, hp⟩ := hz
  refine ⟨p, hp0, ?_⟩
  dsimp only [IsPeriodicPt, IsFixedPt] at hp ⊢
  rw [← iterate_add_apply, add_comm p k, iterate_add_apply, hp]

private lemma isPeriodicPt_two_of_mem_periodicPts {s : ℝ} {d : X → X → ℝ} (hd : IsBMetric s d)
    {f : X → X} (hf : IsMCPT d f) {a : X} (ha : minimalPeriod f a = 2) {z : X}
    (hz : z ∈ periodicPts f) : f^[2] z = z := by
  obtain ⟨_, _, hall2⟩ := periodicPts_eq_pair_of_minimalPeriod_eq_two hd hf ha
  exact (Function.minimalPeriod_eq_two_iff.mp (hall2 z hz)).1

private lemma iterate_two_mul_eq_self_of_mem_periodicPts {s : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hf : IsMCPT d f) {a : X} (ha : minimalPeriod f a = 2)
    {z : X} (hz : z ∈ periodicPts f) (n : ℕ) : f^[2 * n] z = z := by
  have h2 : IsPeriodicPt f 2 z := isPeriodicPt_two_of_mem_periodicPts hd hf ha hz
  exact h2.mul_const n

/-- **Even-iterate graphic contraction theorem**: if $(X, d)$ is a
$b$-metric space with constant $s \ge 1$ and $f : X \to X$ is an MCPT with contraction constant
$q \in [0, 1)$ possessing a periodic point of prime period $2$, then there exists $n_0 \ge 1$ such
that for every $n \ge n_0$, $s q^{2n} < 1$ and $f^{2n}$ is a continuous graphic contraction with
exact coefficient $\lambda_n = \frac{s q^{2n}}{1 - s q^{2n}} < 1$. -/
theorem exists_threshold_graphicContraction_even_iterate_of_isMCPT {s q : ℝ} {d : X → X → ℝ}
    (hd : IsBMetric s d) {f : X → X} (hq : IsMCPTWith d q f)
    (h2 : ∃ x : X, minimalPeriod f x = 2) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ ∀ n ≥ n₀,
      s * q ^ (2 * n) < 1 ∧
        IsGraphicContractionWith d (s * q ^ (2 * n) / (1 - s * q ^ (2 * n))) (f^[2 * n]) ∧
        @Continuous X X (inducedTopology d) (inducedTopology d) (f^[2 * n]) := by
  obtain ⟨a, ha⟩ := h2
  have hs_pos : 0 < s := hd.pos
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (div_pos zero_lt_one (by positivity : 0 < 2 * s)) hq.q_lt_one
  refine ⟨max N 1, by omega, fun n hn ↦ ?_⟩
  let m := 2 * n
  have hm_ge_N : N ≤ m := by omega
  have hqm_le : q ^ m ≤ q ^ N := pow_le_pow_of_le_one hq.q_nonneg hq.q_lt_one.le hm_ge_N
  have h2sqm : 2 * s * q ^ m < 1 := by
    calc
      2 * s * q ^ m ≤ 2 * s * q ^ N := mul_le_mul_of_nonneg_left hqm_le (by positivity)
      _ < 2 * s * (1 / (2 * s)) := mul_lt_mul_of_pos_left hN (by positivity)
      _ = 1 := mul_div_cancel₀ 1 (by positivity)
  have hsqm : s * q ^ m < 1 := by linarith [mul_nonneg hs_pos.le (pow_nonneg hq.q_nonneg m)]
  have hs1qm : (s + 1) * q ^ m < 1 := by
    have hs_le : s + 1 ≤ 2 * s := by linarith [hd.one_le]
    calc
      (s + 1) * q ^ m ≤ 2 * s * q ^ m := mul_le_mul_of_nonneg_right hs_le (pow_nonneg hq.q_nonneg m)
      _ < 1 := h2sqm
  let lam : ℝ := s * q ^ m / (1 - s * q ^ m)
  have hlam_nn : 0 ≤ lam :=
    div_nonneg (mul_nonneg hs_pos.le (pow_nonneg hq.q_nonneg m)) (by linarith)
  have hlam_lt : lam < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  refine ⟨hsqm, ⟨hlam_nn, hlam_lt, fun x₀ ↦ ?_⟩, ?_⟩
  swap
  · let _ : TopologicalSpace X := inducedTopology d
    exact (continuous_of_isMCPT hd hq.isMCPT).iterate m
  rw [hd.symm (f^[m] (f^[m] x₀)) (f^[m] x₀), hd.symm (f^[m] x₀) x₀, ← iterate_add_apply,
    ← two_mul]
  by_cases heq : f^[m] x₀ = f^[2 * m] x₀
  · rw [heq, hd.self]
    exact mul_nonneg hlam_nn (hd.nonneg _ _)
  · by_cases hper2m : f^[2 * m] x₀ ∈ periodicPts f
    · let c := f^[2 * m] x₀
      let d' := f c
      have hc_min : minimalPeriod f c = 2 :=
        (periodicPts_eq_pair_of_minimalPeriod_eq_two hd hq.isMCPT ha).2.2 c hper2m
      have hcd'_ne : c ≠ d' := (Function.minimalPeriod_eq_two_iff.mp hc_min).2.symm
      have hd'_per : d' ∈ periodicPts f := by
        simpa only [d', iterate_one] using iterate_mem_periodicPts hper2m 1
      have hfm_d' : f^[m] d' = d' :=
        iterate_two_mul_eq_self_of_mem_periodicPts hd hq.isMCPT ha hd'_per n
      have hnot_per : ∀ k : ℕ, k < m → f^[k] x₀ ∉ periodicPts f := by
        intro k hk hmem
        have hk_m : f^[m] x₀ ∈ periodicPts f := by
          have heqm : m = (m - k) + k := (Nat.sub_add_cancel hk.le).symm
          rw [heqm, iterate_add_apply]
          exact iterate_mem_periodicPts hmem (m - k)
        have hxm_fix := iterate_two_mul_eq_self_of_mem_periodicPts hd hq.isMCPT ha hk_m n
        rw [← iterate_add_apply, ← two_mul] at hxm_fix
        exact heq hxm_fix.symm
      have hne : ∀ k < m,
          f^[k] x₀ ≠ f^[k] (f^[m] x₀) ∧ f^[k] (f^[m] x₀) ≠ f^[k] d' ∧
            f^[k] x₀ ≠ f^[k] d' := by
        intro k hk
        refine ⟨?_, ?_, ?_⟩
        · intro hkm
          have hper : IsPeriodicPt f m (f^[k] x₀) := by
            dsimp only [IsPeriodicPt, IsFixedPt]
            rw [← iterate_add_apply, add_comm m k, iterate_add_apply, hkm]
          exact hnot_per k hk (mk_mem_periodicPts (by omega : 0 < m) hper)
        · intro hkd
          have hap := congrArg (f^[m - k]) hkd
          rw [← iterate_add_apply, ← iterate_add_apply, ← iterate_add_apply] at hap
          have hidx1 : m - k + k + m = 2 * m := by omega
          have hidx2 : m - k + k = m := by omega
          rw [hidx1, hidx2, hfm_d'] at hap
          exact hcd'_ne hap
        · intro hkd
          exact hnot_per k hk (hkd ▸ iterate_mem_periodicPts hd'_per k)
      have hper := bTrianglePerimeter_iterate_le_of_pairwise_ne hq hne
      rw [← iterate_add_apply, ← two_mul, hfm_d'] at hper
      have hub : bTrianglePerimeter d x₀ (f^[m] x₀) d' ≤
          (s + 1) * (d x₀ (f^[m] x₀) + d (f^[m] x₀) d') :=
        bTrianglePerimeter_le_mul_add hd x₀ (f^[m] x₀) d'
      have hP_le : bTrianglePerimeter d (f^[m] x₀) c d' ≤
          q ^ m * ((s + 1) * (d x₀ (f^[m] x₀) + d (f^[m] x₀) d')) :=
        hper.trans (mul_le_mul_of_nonneg_left hub (pow_nonneg hq.q_nonneg m))
      let A : ℝ := d (f^[m] x₀) c
      let B : ℝ := d c d'
      let C : ℝ := d (f^[m] x₀) d'
      let D : ℝ := d x₀ (f^[m] x₀)
      have hA_nn : 0 ≤ A := hd.nonneg _ _
      have hB_nn : 0 ≤ B := hd.nonneg _ _
      have hC_nn : 0 ≤ C := hd.nonneg _ _
      have hD_nn : 0 ≤ D := hd.nonneg _ _
      have htri : A ≤ s * (C + B) := by
        have ht := hd.triangle (f^[m] x₀) c d'
        simpa only [A, B, C, hd.symm d' c] using ht
      have hsum_le : A + B + C ≤ q ^ m * (s + 1) * (D + C) := by
        have hPeq : bTrianglePerimeter d (f^[m] x₀) c d' = A + B + C := by
          simp only [bTrianglePerimeter_apply, A, B, C, hd.symm d' (f^[m] x₀)]
        linarith
      have h1qm_nn : 0 ≤ 1 - q ^ m * (s + 1) := by linarith
      have hqm_s1_nn : 0 ≤ q ^ m * (s + 1) :=
        mul_nonneg (pow_nonneg hq.q_nonneg m) (by linarith)
      have hBC : (1 - q ^ m * (s + 1)) * (A / s) ≤ (1 - q ^ m * (s + 1)) * C + B := by
        by_cases hCA : C ≤ A / s
        · have hB_ge : A / s - C ≤ B := by
            rw [sub_le_iff_le_add]
            exact (div_le_iff₀ hs_pos).mpr (by linarith)
          have hqCA : q ^ m * (s + 1) * C ≤ q ^ m * (s + 1) * (A / s) :=
            mul_le_mul_of_nonneg_left hCA hqm_s1_nn
          linarith
        · have hAC : A / s ≤ C := le_of_not_ge hCA
          have h1 : (1 - q ^ m * (s + 1)) * (A / s) ≤ (1 - q ^ m * (s + 1)) * C :=
            mul_le_mul_of_nonneg_left hAC h1qm_nn
          linarith
      have hcoef : (s + 1) / s * (1 - q ^ m) * A ≤ (s + 1) * q ^ m * D := by
        have hid : (s + 1) / s * (1 - q ^ m) * A = A + (1 - q ^ m * (s + 1)) * (A / s) := by
          field_simp [hs_pos.ne']
          ring
        linarith
      have hmul_s := mul_le_mul_of_nonneg_right hcoef hs_pos.le
      have hdiv_s : (s + 1) / s * (1 - q ^ m) * A * s = (s + 1) * ((1 - q ^ m) * A) := by
        field_simp [hs_pos.ne']
      rw [hdiv_s] at hmul_s
      have hmul_s' : (s + 1) * ((1 - q ^ m) * A) ≤ (s + 1) * (s * q ^ m * D) := by
        linarith
      have h1qmA : (1 - q ^ m) * A ≤ s * q ^ m * D :=
        le_of_mul_le_mul_left hmul_s' (by linarith [hd.one_le])
      have hqm_lt : q ^ m < 1 := by
        have : 1 * q ^ m ≤ s * q ^ m :=
          mul_le_mul_of_nonneg_right hd.one_le (pow_nonneg hq.q_nonneg m)
        linarith
      have h1sqmA : (1 - s * q ^ m) * A ≤ (1 - q ^ m) * A := by
        have h1 : q ^ m ≤ s * q ^ m := by nlinarith [hd.one_le, pow_nonneg hq.q_nonneg m]
        nlinarith
      have hfinal : A ≤ lam * D := by
        rw [show lam * D = (s * q ^ m * D) / (1 - s * q ^ m) by dsimp [lam]; ring,
          le_div_iff₀ (by linarith)]
        linarith
      exact hfinal
    · have hnot_per : ∀ k ≤ 2 * m, f^[k] x₀ ∉ periodicPts f := by
        intro k hk hmem
        have heq2m : 2 * m = (2 * m - k) + k := (Nat.sub_add_cancel hk).symm
        have h2m_per : f^[2 * m] x₀ ∈ periodicPts f := by
          rw [heq2m, iterate_add_apply]
          exact iterate_mem_periodicPts hmem (2 * m - k)
        exact hper2m h2m_per
      have hne : ∀ k < m,
          f^[k] x₀ ≠ f^[k] (f^[m] x₀) ∧ f^[k] (f^[m] x₀) ≠ f^[k] (f^[2 * m] x₀) ∧
            f^[k] x₀ ≠ f^[k] (f^[2 * m] x₀) := by
        intro k hk
        rw [← iterate_add_apply, ← iterate_add_apply]
        refine ⟨?_, ?_, ?_⟩
        · intro heqk
          have hper : IsPeriodicPt f m (f^[k] x₀) := by
            dsimp only [IsPeriodicPt, IsFixedPt]
            rw [← iterate_add_apply, add_comm m k, heqk]
          exact hnot_per k (by omega) (mk_mem_periodicPts (by omega : 0 < m) hper)
        · intro heqk
          have hper : IsPeriodicPt f m (f^[k + m] x₀) := by
            dsimp only [IsPeriodicPt, IsFixedPt]
            rw [← iterate_add_apply, show m + (k + m) = k + 2 * m by ring, heqk]
          exact hnot_per (k + m) (by omega) (mk_mem_periodicPts (by omega : 0 < m) hper)
        · intro heqk
          have hper : IsPeriodicPt f (2 * m) (f^[k] x₀) := by
            dsimp only [IsPeriodicPt, IsFixedPt]
            rw [← iterate_add_apply, add_comm (2 * m) k, heqk]
          exact hnot_per k (by omega) (mk_mem_periodicPts (by omega : 0 < 2 * m) hper)
      have hper := bTrianglePerimeter_iterate_le_of_pairwise_ne hq hne
      have hm1 : f^[m] (f^[m] x₀) = f^[2 * m] x₀ := by
        rw [← iterate_add_apply, two_mul]
      have hm2 : f^[m] (f^[2 * m] x₀) = f^[3 * m] x₀ := by
        rw [← iterate_add_apply]
        congr 1
        ring
      rw [hm1, hm2] at hper
      have hlb : (s + 1) / s * d (f^[m] x₀) (f^[2 * m] x₀) ≤
          bTrianglePerimeter d (f^[m] x₀) (f^[2 * m] x₀) (f^[3 * m] x₀) :=
        mul_dist_le_bTrianglePerimeter hd (f^[m] x₀) (f^[2 * m] x₀) (f^[3 * m] x₀)
      have hub : bTrianglePerimeter d x₀ (f^[m] x₀) (f^[2 * m] x₀) ≤
          (s + 1) * (d x₀ (f^[m] x₀) + d (f^[m] x₀) (f^[2 * m] x₀)) :=
        bTrianglePerimeter_le_mul_add hd x₀ (f^[m] x₀) (f^[2 * m] x₀)
      have hchain : (s + 1) / s * d (f^[m] x₀) (f^[2 * m] x₀) ≤
          q ^ m * ((s + 1) * (d x₀ (f^[m] x₀) + d (f^[m] x₀) (f^[2 * m] x₀))) :=
        hlb.trans (hper.trans (mul_le_mul_of_nonneg_left hub (pow_nonneg hq.q_nonneg m)))
      have hmul := mul_le_mul_of_nonneg_right hchain hs_pos.le
      have hdiv : (s + 1) / s * d (f^[m] x₀) (f^[2 * m] x₀) * s =
          (s + 1) * d (f^[m] x₀) (f^[2 * m] x₀) := by
        field_simp [hs_pos.ne']
      rw [hdiv] at hmul
      have hmul' : (s + 1) * d (f^[m] x₀) (f^[2 * m] x₀) ≤
          (s + 1) * (s * q ^ m * (d x₀ (f^[m] x₀) + d (f^[m] x₀) (f^[2 * m] x₀))) := by
        linarith
      have hstep : d (f^[m] x₀) (f^[2 * m] x₀) ≤
          s * q ^ m * (d x₀ (f^[m] x₀) + d (f^[m] x₀) (f^[2 * m] x₀)) :=
        le_of_mul_le_mul_left hmul' (by linarith [hd.one_le])
      rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
      linarith

end EvenIterates

end Papers.arxiv_2606_30954
