module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_07910.DriftVectors
public import PaperLib.Probability.MarkovChain.FundamentalMatrix

/-!
# Finite-Unichain Vector Poisson Equation, Averaging, and Foster Norm Drift

This module formalizes the coordinatewise vector Poisson equation for finite unichain Markov
matrices, the uniform $N$-step expectation averaging bound across the four multiplier assignments,
and the smooth Euclidean norm Foster--Lyapunov drift estimate for Samuel Korsky's proof of positive
lower density for Hofstadter's $ab - 1$ problem (`arXiv:2608.07910`).

## Main declarations

* `Papers.«arxiv-2608.07910».exists_poisson_solution_of_isUnichain`: coordinatewise solution of the
  vector Markov-chain Poisson equation $g - P g = \xi - d$ for a finite unichain stochastic
  matrix $P$ and stationary mean $d$.
* `Papers.«arxiv-2608.07910».sum_pow_smul_sub_nsmul_eq`,
  `Papers.«arxiv-2608.07910».norm_sum_pow_smul_sub_nsmul_le`,
  `Papers.«arxiv-2608.07910».exists_uniform_averaging_bound`: exact $N$-step telescoping identity
  and uniform expectation averaging bound across a four-assignment family of finite unichain
  matrices $P_\alpha$.
* `Papers.«arxiv-2608.07910».norm_add_sub_norm_le_inner_add_sq_div`,
  `Papers.«arxiv-2608.07910».expected_norm_drift_chooseAssignment_le`,
  `Papers.«arxiv-2608.07910».exists_blockSteps_and_radius`: smooth Euclidean norm increment
  inequality, expected $N$-step norm drift bound under the deterministic feedback rule
  `chooseAssignment`, and selection of block length $N \ge 1$ and radius $R > 0$ yielding drift at
  most $-1$ outside radius $R$.

## Source correspondence

* Section 3, proof of `\label{lem:recurrence}` and `\label{eq:averaging}`:
  * Poisson equation and $N$-step averaging (`\label{eq:averaging}`):
    `exists_poisson_solution_of_isUnichain`, `sum_pow_smul_sub_nsmul_eq`,
    `norm_sum_pow_smul_sub_nsmul_le`, `exists_uniform_averaging_bound`.
  * Smooth Euclidean norm Taylor increment and Foster--Lyapunov block drift estimate:
    `norm_add_sub_norm_le_inner_add_sq_div`, `expected_norm_drift_chooseAssignment_le`,
    `exists_blockSteps_and_radius`.
-/

@[expose] public section

open ProbabilityTheory
open scoped BigOperators Matrix RealInnerProductSpace

namespace Papers.arxiv_2608_07910

/-! ### 1. Vector Poisson equation and $N$-step averaging bound -/

section PoissonAveraging

private lemma pow_row_sum {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (t : ℕ) (x : S) :
    ∑ j : S, (P ^ t) x j = 1 := by
  induction t generalizing x with
  | zero =>
    simp [Matrix.one_apply]
  | succ t ih =>
    simp_rw [pow_succ, Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hP.row_sum, mul_one]
    exact ih x

private lemma pow_nonneg {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P) (t : ℕ) (x y : S) :
    0 ≤ (P ^ t) x y := by
  induction t generalizing x y with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    split_ifs <;> positivity
  | succ t ih =>
    rw [pow_succ, Matrix.mul_apply]
    exact Finset.sum_nonneg fun z _ ↦ mul_nonneg (ih x z) (hP.nonneg z y)

/-- Coordinatewise solution of the vector-valued Markov-chain Poisson equation
$g - P g = \xi - d$ for a finite unichain stochastic matrix $P$ and stationary mean $d$. -/
theorem exists_poisson_solution_of_isUnichain {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : P.IsUnichain) (ξ : S → EuclideanSpace ℝ (Fin 3))
    {d : EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ c : Fin 3, d c = ∑ i : S, hP.stationary i * ξ i c) :
    ∃ g : S → EuclideanSpace ℝ (Fin 3),
      ∀ i : S, g i - ∑ j : S, P i j • g j = ξ i - d := by
  let E : Matrix S S ℝ := Matrix.of fun _ _ : S ↦ (1 : ℝ)
  let gc : Fin 3 → S → ℝ := fun c ↦ (1 - P + E)⁻¹ *ᵥ (fun j ↦ ξ j c)
  refine ⟨fun i ↦ WithLp.toLp 2 (fun c ↦ gc c i), fun i ↦ ?_⟩
  ext c
  have hpoiss := congrFun (hP.one_sub_mulVec_one_sub_add_ones_inv_mulVec (fun j ↦ ξ j c)) i
  have hstat : (hP.stationary ⬝ᵥ fun j ↦ ξ j c) = d c := by
    rw [hd c, dotProduct]
  simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one, hstat] at hpoiss
  simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, gc] using hpoiss

/-- Exact $N$-step telescoping identity for a solution $g$ of $g - P g = \xi - d$ under a
row-stochastic matrix $P$. -/
theorem sum_pow_smul_sub_nsmul_eq {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {ξ g : S → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3)}
    (hg : ∀ i : S, g i - ∑ j : S, P i j • g j = ξ i - d) (i : S) (N : ℕ) :
    (∑ t ∈ Finset.range N, ∑ j : S, (P ^ t) i j • ξ j) - (N : ℝ) • d =
      g i - ∑ j : S, (P ^ N) i j • g j := by
  induction N with
  | zero =>
    simp [Matrix.one_apply]
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one, add_smul, one_smul]
    have hstep : (∑ j : S, (P ^ N) i j • ξ j) - d =
        (∑ j : S, (P ^ N) i j • g j) - ∑ k : S, (P ^ (N + 1)) i k • g k := by
      have hd_sum : d = ∑ j : S, (P ^ N) i j • d := by
        rw [← Finset.sum_smul, pow_row_sum hP N i, one_smul]
      calc (∑ j : S, (P ^ N) i j • ξ j) - d
          = (∑ j : S, (P ^ N) i j • ξ j) - ∑ j : S, (P ^ N) i j • d := by
              nth_rw 1 [hd_sum]
        _ = ∑ j : S, (P ^ N) i j • (ξ j - d) := by
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun j _ ↦ (smul_sub _ _ _).symm
        _ = ∑ j : S, (P ^ N) i j • (g j - ∑ k : S, P j k • g k) := by
              simp_rw [← hg]
        _ = (∑ j : S, (P ^ N) i j • g j) -
              ∑ j : S, (P ^ N) i j • ∑ k : S, P j k • g k := by
              simp_rw [smul_sub, Finset.sum_sub_distrib]
        _ = (∑ j : S, (P ^ N) i j • g j) - ∑ k : S, (P ^ (N + 1)) i k • g k := by
              congr 1
              simp_rw [Finset.smul_sum, smul_smul, pow_succ, Matrix.mul_apply, Finset.sum_smul]
              exact Finset.sum_comm
    calc (∑ t ∈ Finset.range N, ∑ j : S, (P ^ t) i j • ξ j +
            ∑ j : S, (P ^ N) i j • ξ j) - ((N : ℝ) • d + d)
        = ((∑ t ∈ Finset.range N, ∑ j : S, (P ^ t) i j • ξ j) - (N : ℝ) • d) +
            ((∑ j : S, (P ^ N) i j • ξ j) - d) := by abel
      _ = (g i - ∑ j : S, (P ^ N) i j • g j) +
            ((∑ j : S, (P ^ N) i j • g j) - ∑ k : S, (P ^ (N + 1)) i k • g k) := by
              rw [ih, hstep]
      _ = g i - ∑ k : S, (P ^ (N + 1)) i k • g k := by abel

/-- Uniform $2 B$ norm bound on the $N$-step expectation deviation from $N d$ given a Poisson
solution bounded in Euclidean norm by $B$. -/
theorem norm_sum_pow_smul_sub_nsmul_le {S : Type*} [Fintype S] [DecidableEq S]
    {P : Matrix S S ℝ} (hP : IsStochasticMatrix P)
    {ξ g : S → EuclideanSpace ℝ (Fin 3)} {d : EuclideanSpace ℝ (Fin 3)} {B : ℝ}
    (hg : ∀ i : S, g i - ∑ j : S, P i j • g j = ξ i - d)
    (hB : ∀ i : S, ‖g i‖ ≤ B) (i : S) (N : ℕ) :
    ‖(∑ t ∈ Finset.range N, ∑ j : S, (P ^ t) i j • ξ j) - (N : ℝ) • d‖ ≤ 2 * B := by
  rw [sum_pow_smul_sub_nsmul_eq hP hg i N]
  have hsum_norm : ‖∑ j : S, (P ^ N) i j • g j‖ ≤ B := by
    calc ‖∑ j : S, (P ^ N) i j • g j‖
        ≤ ∑ j : S, ‖(P ^ N) i j • g j‖ := norm_sum_le _ _
      _ = ∑ j : S, (P ^ N) i j * ‖g j‖ := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hP N i j)]
      _ ≤ ∑ j : S, (P ^ N) i j * B :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hB j) (pow_nonneg hP N i j)
      _ = (∑ j : S, (P ^ N) i j) * B := (Finset.sum_mul _ _ _).symm
      _ = B := by rw [pow_row_sum hP N i, one_mul]
  calc ‖g i - ∑ j : S, (P ^ N) i j • g j‖
      ≤ ‖g i‖ + ‖∑ j : S, (P ^ N) i j • g j‖ := norm_sub_le _ _
    _ ≤ B + B := add_le_add (hB i) hsum_norm
    _ = 2 * B := by ring

/-- Uniform averaging constant $C_0 \ge 0$ across a four-assignment family of finite unichain
matrices $P_\alpha$, bounding $\bigl\| \mathbb{E}_i \sum_{t=0}^{N-1} \xi_\alpha(I_t) - N d_\alpha
\bigr\| \le C_0$ uniformly in $\alpha$, initial state $i$, and block length $N$. -/
theorem exists_uniform_averaging_bound {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    {P : Fin 4 → Matrix S S ℝ} (hU : ∀ α : Fin 4, (P α).IsUnichain)
    (ξ : Fin 4 → S → EuclideanSpace ℝ (Fin 3))
    {d : Fin 4 → EuclideanSpace ℝ (Fin 3)}
    (hd : ∀ (α : Fin 4) (c : Fin 3), d α c = ∑ i : S, (hU α).stationary i * ξ α i c) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (α : Fin 4) (i : S) (N : ℕ),
      ‖(∑ t ∈ Finset.range N, ∑ j : S, (P α ^ t) i j • ξ α j) - (N : ℝ) • d α‖ ≤ C₀ := by
  choose g hg using fun α : Fin 4 ↦ exists_poisson_solution_of_isUnichain (hU α) (ξ α) (hd α)
  let B : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun p : Fin 4 × S ↦ ‖g p.1 p.2‖)
  have hB0 : 0 ≤ B := by
    obtain ⟨i₀⟩ := ‹Nonempty S›
    exact (norm_nonneg (g 0 i₀)).trans
      (Finset.le_sup' (fun p : Fin 4 × S ↦ ‖g p.1 p.2‖) (Finset.mem_univ (0, i₀)))
  refine ⟨2 * B, by linarith, fun α i N ↦ ?_⟩
  exact norm_sum_pow_smul_sub_nsmul_le (hU α).isStochasticMatrix (hg α)
    (fun j ↦ Finset.le_sup' (fun p : Fin 4 × S ↦ ‖g p.1 p.2‖) (Finset.mem_univ (α, j)))
    i N

end PoissonAveraging

/-! ### 2. Smooth Euclidean norm increment inequality and Foster drift step -/

/-- Smooth Euclidean norm increment bound: for any $h, z \in \mathbb{R}^3$ with $h \ne 0$,
$\|h + z\| - \|h\| \le \langle h / \|h\|, z \rangle + \|z\|^2 / (2 \|h\|)$. -/
theorem norm_add_sub_norm_le_inner_add_sq_div {h z : EuclideanSpace ℝ (Fin 3)} (hh : h ≠ 0) :
    ‖h + z‖ - ‖h‖ ≤ ⟪‖h‖⁻¹ • h, z⟫ + ‖z‖ ^ 2 / (2 * ‖h‖) := by
  have hpos : 0 < ‖h‖ := norm_pos_iff.mpr hh
  have hsum_nonneg : 0 ≤ ‖h‖ + ⟪‖h‖⁻¹ • h, z⟫ + ‖z‖ ^ 2 / (2 * ‖h‖) := by
    have hcs : |⟪‖h‖⁻¹ • h, z⟫| ≤ ‖z‖ := by
      calc |⟪‖h‖⁻¹ • h, z⟫| ≤ ‖‖h‖⁻¹ • h‖ * ‖z‖ := abs_real_inner_le_norm _ _
        _ = 1 * ‖z‖ := by rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm,
            inv_mul_cancel₀ hpos.ne']
        _ = ‖z‖ := one_mul _
    have hneg : -‖z‖ ≤ ⟪‖h‖⁻¹ • h, z⟫ := neg_le_of_abs_le hcs
    have hsq : 0 ≤ (‖z‖ - ‖h‖) ^ 2 / (2 * ‖h‖) := by positivity
    have hid : ‖h‖ - ‖z‖ + ‖z‖ ^ 2 / (2 * ‖h‖) =
        (‖z‖ - ‖h‖) ^ 2 / (2 * ‖h‖) + ‖h‖ / 2 := by
      field_simp [hpos.ne']
      ring
    linarith
  have hsq_le : ‖h + z‖ ^ 2 ≤ (‖h‖ + ⟪‖h‖⁻¹ • h, z⟫ + ‖z‖ ^ 2 / (2 * ‖h‖)) ^ 2 := by
    rw [norm_add_sq_real, real_inner_smul_left]
    have h2 : 2 * ‖h‖ * (‖h‖⁻¹ * ⟪h, z⟫) = 2 * ⟪h, z⟫ := by
      field_simp [hpos.ne']
    have hrem : 0 ≤ (⟪‖h‖⁻¹ • h, z⟫ + ‖z‖ ^ 2 / (2 * ‖h‖)) ^ 2 := sq_nonneg _
    rw [real_inner_smul_left] at hrem
    have hexp : (‖h‖ + ‖h‖⁻¹ * ⟪h, z⟫ + ‖z‖ ^ 2 / (2 * ‖h‖)) ^ 2 =
        ‖h‖ ^ 2 + 2 * ‖h‖ * (‖h‖⁻¹ * ⟪h, z⟫) + ‖z‖ ^ 2 +
          (‖h‖⁻¹ * ⟪h, z⟫ + ‖z‖ ^ 2 / (2 * ‖h‖)) ^ 2 := by
      field_simp [hpos.ne']
      ring
    linarith
  have hle := le_of_pow_le_pow_left₀ two_ne_zero hsum_nonneg hsq_le
  linarith

/-- Expected $N$-step Euclidean norm drift bound under `chooseAssignment h` for a finite
probability distribution $w$ of $N$-step increments $Z(\omega)$ bounded pointwise by $M_0 N$ and
having mean within $C_0$ of $N d_{\alpha(h)}$. -/
theorem expected_norm_drift_chooseAssignment_le {Ω : Type*} [Fintype Ω]
    {w : Ω → ℝ} (hw_nonneg : ∀ ω : Ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    {Z : Ω → EuclideanSpace ℝ (Fin 3)} {M₀ C₀ : ℝ} {N : ℕ}
    {h : Fin 3 → ℤ} (hh : h ≠ 0)
    (hZ_norm : ∀ ω : Ω, ‖Z ω‖ ≤ M₀ * (N : ℝ))
    (hZ_mean : ‖(∑ ω : Ω, w ω • Z ω) - (N : ℝ) • driftVec (chooseAssignment h)‖ ≤ C₀) :
    ∑ ω : Ω, w ω * (‖intToEuclidean3 h + Z ω‖ - ‖intToEuclidean3 h‖) ≤
      -(N : ℝ) * driftDelta + C₀ + M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖intToEuclidean3 h‖) := by
  set hE := intToEuclidean3 h
  have hhE : hE ≠ 0 := intToEuclidean3_eq_zero_iff.not.mpr hh
  have hnorm_pos : 0 < ‖hE‖ := norm_pos_iff.mpr hhE
  set u := ‖hE‖⁻¹ • hE
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hnorm_pos.ne']
  have hterm : ∀ ω : Ω, w ω * (‖hE + Z ω‖ - ‖hE‖) ≤
      w ω * ⟪u, Z ω⟫ + w ω * (M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖hE‖)) := fun ω ↦ by
    have h1 := norm_add_sub_norm_le_inner_add_sq_div (z := Z ω) hhE
    have hsq : ‖Z ω‖ ^ 2 ≤ M₀ ^ 2 * (N : ℝ) ^ 2 := by
      have hmn : (M₀ * (N : ℝ)) ^ 2 = M₀ ^ 2 * (N : ℝ) ^ 2 := by ring
      rw [← hmn]
      exact pow_le_pow_left₀ (norm_nonneg _) (hZ_norm ω) 2
    have hdiv : ‖Z ω‖ ^ 2 / (2 * ‖hE‖) ≤ M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖hE‖) :=
      div_le_div_of_nonneg_right hsq (by positivity)
    have h2 : ‖hE + Z ω‖ - ‖hE‖ ≤ ⟪u, Z ω⟫ + M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖hE‖) :=
      h1.trans (add_le_add_right hdiv _)
    simpa [mul_add] using mul_le_mul_of_nonneg_left h2 (hw_nonneg ω)
  have hsum1 : ∑ ω : Ω, w ω * ⟪u, Z ω⟫ = ⟪u, ∑ ω : Ω, w ω • Z ω⟫ := by
    rw [inner_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [real_inner_smul_right]
  have hinner_diff : ⟪u, (∑ ω : Ω, w ω • Z ω) - (N : ℝ) • driftVec (chooseAssignment h)⟫ ≤ C₀ := by
    calc ⟪u, (∑ ω : Ω, w ω • Z ω) - (N : ℝ) • driftVec (chooseAssignment h)⟫
        ≤ |⟪u, (∑ ω : Ω, w ω • Z ω) - (N : ℝ) • driftVec (chooseAssignment h)⟫| := le_abs_self _
      _ ≤ ‖u‖ * ‖(∑ ω : Ω, w ω • Z ω) - (N : ℝ) • driftVec (chooseAssignment h)‖ :=
          abs_real_inner_le_norm _ _
      _ = ‖(∑ ω : Ω, w ω • Z ω) - (N : ℝ) • driftVec (chooseAssignment h)‖ := by
          rw [hu_norm, one_mul]
      _ ≤ C₀ := hZ_mean
  have hinner_drift : ⟪u, (N : ℝ) • driftVec (chooseAssignment h)⟫ ≤ -(N : ℝ) * driftDelta := by
    rw [real_inner_smul_right]
    have hd := inner_unit_chooseAssignment_le_neg_driftDelta hh
    have hmul := mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg N)
    linarith
  have hinner_total : ⟪u, ∑ ω : Ω, w ω • Z ω⟫ ≤ -(N : ℝ) * driftDelta + C₀ := by
    have hsplit : ⟪u, ∑ ω : Ω, w ω • Z ω⟫ =
        ⟪u, (∑ ω : Ω, w ω • Z ω) - (N : ℝ) • driftVec (chooseAssignment h)⟫ +
          ⟪u, (N : ℝ) • driftVec (chooseAssignment h)⟫ := by
      rw [← inner_add_right, sub_add_cancel]
    linarith
  calc ∑ ω : Ω, w ω * (‖hE + Z ω‖ - ‖hE‖)
      ≤ ∑ ω : Ω, (w ω * ⟪u, Z ω⟫ + w ω * (M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖hE‖))) :=
        Finset.sum_le_sum fun ω _ ↦ hterm ω
    _ = (∑ ω : Ω, w ω * ⟪u, Z ω⟫) +
          (∑ ω : Ω, w ω) * (M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖hE‖)) := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]
    _ = ⟪u, ∑ ω : Ω, w ω • Z ω⟫ + M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖hE‖) := by
        rw [hsum1, hw_sum, one_mul]
    _ ≤ -(N : ℝ) * driftDelta + C₀ + M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖hE‖) := by
        linarith

/-- Parameter selection for the Foster--Lyapunov drift step: for any $C_0 \ge 0$ and
$M_0 \in \mathbb{R}$, there exist a block step count $N \ge 1$ and radius $R > 0$ such that
$N \delta > C_0 + 2$ and whenever $\|h\| > R$, we have $h \ne 0$ and
$-N \delta + C_0 + M_0^2 N^2 / (2 \|h\|) \le -1$. -/
theorem exists_blockSteps_and_radius {C₀ M₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ (N : ℕ) (R : ℝ), 1 ≤ N ∧ 0 < R ∧ C₀ + 2 < (N : ℝ) * driftDelta ∧
      ∀ h : Fin 3 → ℤ, R < ‖intToEuclidean3 h‖ →
        h ≠ 0 ∧
          -(N : ℝ) * driftDelta + C₀ + M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖intToEuclidean3 h‖) ≤ -1 := by
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((C₀ + 2) / driftDelta)
  have hδ : 0 < driftDelta := driftDelta_pos
  have hNδ : C₀ + 2 < (N : ℝ) * driftDelta := (div_lt_iff₀ hδ).mp hN_gt
  have hN_pos_real : 0 < (N : ℝ) := by
    by_contra! hle
    have : (N : ℝ) * driftDelta ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hle hδ.le
    linarith
  have hN1 : 1 ≤ N := by
    have : (0 : ℕ) < N := Nat.cast_pos.mp hN_pos_real
    omega
  let R : ℝ := 1 + M₀ ^ 2 * (N : ℝ) ^ 2 / 2
  have hR_pos : 0 < R := by
    positivity
  refine ⟨N, R, hN1, hR_pos, hNδ, fun h hhR ↦ ?_⟩
  have hnorm_pos : 0 < ‖intToEuclidean3 h‖ := hR_pos.trans hhR
  have hh_ne : h ≠ 0 := norm_intToEuclidean3_pos_iff.mp hnorm_pos
  refine ⟨hh_ne, ?_⟩
  have hdiv_le : M₀ ^ 2 * (N : ℝ) ^ 2 / (2 * ‖intToEuclidean3 h‖) ≤ 1 := by
    rw [div_le_one (by positivity)]
    have hR_lt : 1 + M₀ ^ 2 * (N : ℝ) ^ 2 / 2 < ‖intToEuclidean3 h‖ := hhR
    linarith
  linarith

end Papers.arxiv_2608_07910
