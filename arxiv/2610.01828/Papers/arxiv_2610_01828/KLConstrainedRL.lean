module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haricharan Balasundaram, V. Arvind
   Rameshwar, "The Asymptotics of Language Model Alignment with Memory", arXiv:2610.01828 (v1),
   https://arxiv.org/abs/2610.01828v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_01828.ProblemSetup
public import PaperLib.LinearAlgebra.Matrix.PerronSensitivity

/-!
# KL-Constrained RL Solution and Stationary Flow Formulation

Formalization of Section 3 (`KL-Constrained RL Solution` and `Long-term behavior` setup) and
Appendices A–B of Haricharan Balasundaram and V. Arvind Rameshwar,
*"The Asymptotics of Language Model Alignment with Memory"* (`arXiv:2610.01828v1`), under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Theorem 2.1 (`thm:optimization_problem_q_solution` / `thm:q_expression`, Eq.
   `eqn:beta_value_choice`, `eqn:Q_general`)**: `expTiltedDist_isKLRLOptimal`,
   `tiltedSeqDist_isKLRLOptimal`, and `tiltedSeqDist_isKLRLOptimal_of_eq_delta`.
2. **Theorems 2.2 and 3.1 (`thm:q_simplified_expression_informal`, `thm:q_simplified_expression`,
   Eq. `eqn:h_t_definition`)**: `backwardPotential` (`h^{(t)} = G_β^{m - t} 1`),
   `backwardPotential_pos`, `tiltedInitDist` (`ν`), `isProbDist_tiltedInitDist`,
   `tiltedStepMatrix` (`p^{(t)}`), `isStochasticMatrix_tiltedStepMatrix`,
   `tiltedSeqDist_eq_nonstationaryMarkov`, and `exists_nonstationaryMarkov_tiltedSeqDist`.
3. **Theorem 3.2 (`thm:p_expression`, `(KL-RL with Flow)`, Eq. `eqn:flow_constraint`,
   `eqn:optimization_problem_with_flow`)**: `flowExpectedReward`, `markovEdgeKL`,
   `stationaryTiltedMatrix` (`p`), `isStochasticMatrix_stationaryTiltedMatrix`,
   `isPrimitive_stationaryTiltedMatrix`, `stationaryTiltedDist` (`μ`),
   `isProbDist_stationaryTiltedDist`, `isStationaryMeasure_stationaryTiltedDist`,
   `existsUnique_stationaryTiltedDist`, `markovEdgeKL_stationaryTilted_eq`,
   `stationaryTilted_isOptimal_flow`, and `stationaryTilted_isOptimal_flow_of_eq_delta`.

## Source correspondence

* `main_content.tex` (Section 2.3 lines 97–124; Section 3
  lines 232–315) and `appendices_content.tex` (lines 1–56).
-/

public section

open Filter Finset Matrix ProbabilityTheory InformationTheory Set
open TauCeti.Probability
open scoped Matrix

namespace Papers.arxiv_2610_01828

/-! ### 1. Gibbs variational optimality of the tilted sequence distribution (Theorem 2.1) -/

section TiltedOptimality

variable {α : Type*} [Fintype α]

private theorem discreteKLDiv_expTiltedDist_right {q Q : α → ℝ}
    (hq : IsProbDist q) (hQ : IsProbDist Q) (hsupp : ∀ y, Q y = 0 → q y = 0)
    (R : α → ℝ) (β : ℝ) :
    discreteKLDiv q (expTiltedDist Q R β) =
      (discreteKLDiv q Q - discreteKLDiv (expTiltedDist Q R β) Q) +
        β * (expectedReward (expTiltedDist Q R β) R - expectedReward q R) := by
  have hZ : 0 < tiltedPartition Q R β := tiltedPartition_pos hQ R β
  have hrel : discreteKLDiv q (expTiltedDist Q R β) =
      discreteKLDiv q Q - β * expectedReward q R + Real.log (tiltedPartition Q R β) := by
    rw [discreteKLDiv_eq_sum, discreteKLDiv_eq_sum, expectedReward_def, Finset.mul_sum]
    have hterm : ∀ y : α, q y * Real.log (q y / expTiltedDist Q R β y) =
        q y * Real.log (q y / Q y) - q y * (β * R y) + q y * Real.log (tiltedPartition Q R β) := by
      intro y
      by_cases hQy : Q y = 0
      · simp [hQy, hsupp y hQy]
      · by_cases hqy : q y = 0
        · simp [hqy]
        · have hratio : q y / expTiltedDist Q R β y =
              (q y / Q y) * tiltedPartition Q R β / Real.exp (β * R y) := by
            rw [expTiltedDist_def]; field_simp [hQy, hZ.ne', (Real.exp_pos _).ne']
          rw [hratio, Real.log_div
              (mul_ne_zero (div_ne_zero hqy hQy) hZ.ne') (Real.exp_pos _).ne',
            Real.log_mul (div_ne_zero hqy hQy) hZ.ne', Real.log_exp]; ring
    simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hq.sum_eq_one, one_mul]
    congr 1; congr 1; exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hrel, discreteKLDiv_expTiltedDist_eq hQ R β]; ring

/-- General Gibbs variational optimality of `expTiltedDist Q R β` for `β ≥ 0`. -/
theorem expTiltedDist_isKLRLOptimal {Q : α → ℝ} (hQ : IsProbDist Q) (R : α → ℝ)
    {β : ℝ} (hβ : 0 ≤ β) :
    IsKLRLOptimal Q R (discreteKLDiv (expTiltedDist Q R β) Q) (expTiltedDist Q R β) := by
  have hqStar := isProbDist_expTiltedDist hQ R β
  refine ⟨⟨hqStar, fun y hy ↦ (expTiltedDist_eq_zero_iff hQ R β y).mpr hy, le_rfl⟩, ?_⟩
  rintro q ⟨hq, hsupp, hkl⟩
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hq0 : expTiltedDist Q R 0 = Q := by
      ext y; have hZ0 : tiltedPartition Q R 0 = 1 := by simp [tiltedPartition_def, hQ.sum_eq_one]
      simp [expTiltedDist_def, hZ0]
    rw [hq0, discreteKLDiv_self] at hkl
    rw [hq0, (PaperLib.InformationTheory.discreteKLDiv_eq_zero_iff hq hQ hsupp).mp
      (le_antisymm hkl (discreteKLDiv_nonneg hq.nonneg hQ.nonneg hq.sum_eq_one hQ.sum_eq_one
        hsupp))]
  · have hnonneg := discreteKLDiv_nonneg hq.nonneg hqStar.nonneg hq.sum_eq_one hqStar.sum_eq_one
      fun y hy ↦ hsupp y ((expTiltedDist_eq_zero_iff hQ R β y).mp hy)
    rw [discreteKLDiv_expTiltedDist_right hq hQ hsupp R β] at hnonneg
    have hprod : 0 ≤ β * (expectedReward (expTiltedDist Q R β) R - expectedReward q R) := by
      linarith
    have hdiff := nonneg_of_mul_nonneg_right hprod hβ_pos; linarith

/-- **Theorem 2.1 (`thm:optimization_problem_q_solution` / `thm:q_expression`)**: for `β ≥ 0`,
`tiltedSeqDist π P r β m` maximizes `expectedReward q (decomposedReward r m)` over all
distributions `q` with `discreteKLDiv q (markovSeqDist π P m)` bounded by
`discreteKLDiv (tiltedSeqDist π P r β m) (markovSeqDist π P m)`. -/
theorem tiltedSeqDist_isKLRLOptimal {Y : Type*} [Fintype Y] {π : Y → ℝ} {P : Matrix Y Y ℝ}
    (hπ : IsProbDist π) (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ)
    {β : ℝ} (hβ : 0 ≤ β) (m : ℕ) :
    IsKLRLOptimal (markovSeqDist π P m) (decomposedReward r m)
      (discreteKLDiv (tiltedSeqDist π P r β m) (markovSeqDist π P m))
      (tiltedSeqDist π P r β m) :=
  expTiltedDist_isKLRLOptimal (isProbDist_markovSeqDist hπ hP m) (decomposedReward r m) hβ

/-- **Theorem 2.1 at target divergence `m * δ` (Eq. `eqn:beta_value_choice`)**: when
`discreteKLDiv (tiltedSeqDist π P r β m) (markovSeqDist π P m) = m * δ`, `tiltedSeqDist π P r β m`
is optimal for `(KL-RL)` with KL budget `m * δ`. -/
theorem tiltedSeqDist_isKLRLOptimal_of_eq_delta {Y : Type*} [Fintype Y] {π : Y → ℝ}
    {P : Matrix Y Y ℝ} (hπ : IsProbDist π) (hP : IsStochasticMatrix P) (r : Matrix Y Y ℝ)
    {β δ : ℝ} (hβ : 0 ≤ β) (m : ℕ)
    (hδ : discreteKLDiv (tiltedSeqDist π P r β m) (markovSeqDist π P m) = (m : ℝ) * δ) :
    IsKLRLOptimal (markovSeqDist π P m) (decomposedReward r m) ((m : ℝ) * δ)
      (tiltedSeqDist π P r β m) :=
  hδ ▸ tiltedSeqDist_isKLRLOptimal hπ hP r hβ m

end TiltedOptimality

/-! ### 2. Non-stationary Markov representation of `q_β` (Theorems 2.2 and 3.1) -/

section NonstationaryMarkov

variable {Y : Type*} [Fintype Y] [DecidableEq Y]

omit [DecidableEq Y] in
private theorem exists_pos_of_sum_pos {f : Y → ℝ} (hsum : 0 < ∑ j : Y, f j) :
    ∃ j : Y, 0 < f j := by
  by_contra! hall; exact not_lt_of_ge (Finset.sum_nonpos fun j _ ↦ hall j) hsum

private theorem pow_mulVec_one_pos_of_isIrreducible [Nonempty Y]
    {G : Matrix Y Y ℝ} (hG : G.IsIrreducible) :
    ∀ (k : ℕ) (i : Y), 0 < ((G ^ k) *ᵥ (1 : Y → ℝ)) i
  | 0, i => by simp
  | k + 1, i => by
    rw [pow_succ', ← Matrix.mulVec_mulVec, Matrix.mulVec]
    obtain ⟨m, hm_pos, hm_entry⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hG.1).mp hG i i
    obtain ⟨m', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm_pos.ne'
    rw [pow_succ', Matrix.mul_apply] at hm_entry
    obtain ⟨j₀, hj₀⟩ := exists_pos_of_sum_pos hm_entry
    have hGij₀ : 0 < G i j₀ := pos_of_mul_pos_left hj₀ (pow_apply_nonneg hG.1 m' j₀ i)
    exact Finset.sum_pos'
      (fun j _ ↦ mul_nonneg (hG.1 i j) (pow_mulVec_one_pos_of_isIrreducible hG k j).le)
      ⟨j₀, Finset.mem_univ j₀, mul_pos hGij₀ (pow_mulVec_one_pos_of_isIrreducible hG k j₀)⟩

/-- Backward potential vector `h^{(t)} = G_β^{m - t} 1` for `0 ≤ t ≤ m`
(Eq. `eqn:h_t_definition`). -/
@[expose] noncomputable def backwardPotential (P r : Matrix Y Y ℝ) (β : ℝ) (m t : ℕ) : Y → ℝ :=
  (tiltedTransitionMatrix P r β ^ (m - t)) *ᵥ (1 : Y → ℝ)
theorem backwardPotential_def (P r : Matrix Y Y ℝ) (β : ℝ) (m t : ℕ) :
    backwardPotential P r β m t = (tiltedTransitionMatrix P r β ^ (m - t)) *ᵥ (1 : Y → ℝ) := rfl
@[simp] theorem backwardPotential_apply (P r : Matrix Y Y ℝ) (β : ℝ) (m t : ℕ) (i : Y) :
    backwardPotential P r β m t i =
      ((tiltedTransitionMatrix P r β ^ (m - t)) *ᵥ (1 : Y → ℝ)) i := rfl

/-- Terminal boundary condition `h^{(m)} = 1` (Eq. `eqn:h_t_definition`). -/
@[simp] theorem backwardPotential_self (P r : Matrix Y Y ℝ) (β : ℝ) (m : ℕ) :
    backwardPotential P r β m m = (1 : Y → ℝ) := by simp [backwardPotential_def]
/-- Backward recursion `h^{(t)} = G_β h^{(t + 1)}` for `t < m` (Eq. `eqn:h_t_definition`). -/
theorem backwardPotential_succ_left (P r : Matrix Y Y ℝ) (β : ℝ) {m t : ℕ} (ht : t < m) :
    backwardPotential P r β m t =
      tiltedTransitionMatrix P r β *ᵥ backwardPotential P r β m (t + 1) := by
  have hsub : m - t = (m - (t + 1)) + 1 := by omega
  rw [backwardPotential_def, hsub, pow_succ', ← Matrix.mulVec_mulVec, ← backwardPotential_def]
/-- Strict positivity of `backwardPotential P r β m t` when `P` is irreducible. -/
theorem backwardPotential_pos [Nonempty Y] {P : Matrix Y Y ℝ} (hP : P.IsIrreducible)
    (r : Matrix Y Y ℝ) (β : ℝ) (m t : ℕ) (i : Y) : 0 < backwardPotential P r β m t i :=
  pow_mulVec_one_pos_of_isIrreducible (isIrreducible_tiltedTransitionMatrix hP r β) (m - t) i

/-- Partition sum of `markovSeqDist π G m` expressed as `π ⬝ᵥ (G ^ m *ᵥ 1)`
(Eq. `eqn:numerator_expression`). -/
theorem sum_markovSeqDist_eq_dotProduct_pow_mulVec_one (π : Y → ℝ) (G : Matrix Y Y ℝ) :
    ∀ m : ℕ, ∑ y : Fin (m + 1) → Y, markovSeqDist π G m y = π ⬝ᵥ ((G ^ m) *ᵥ (1 : Y → ℝ))
  | 0 => by
    have heq := Fintype.sum_equiv (Equiv.funUnique (Fin 1) Y)
      (fun y : Fin 1 → Y ↦ markovSeqDist π G 0 y) π (fun y ↦ by simp [markovSeqDist_def])
    rw [heq, pow_zero, Matrix.one_mulVec, dotProduct]; simp
  | m + 1 => by
    have hcons : ∀ (a : Y) (v : Fin (m + 1) → Y),
        markovSeqDist π G (m + 1) (Fin.cons a v) =
          π a * (G a (v 0) * ∏ i : Fin m, G (v i.castSucc) (v i.succ)) := fun a v ↦ by
      rw [markovSeqDist_def, Fin.cons_zero, Fin.prod_univ_succ]; simp [Fin.castSucc_succ]
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (m + 2) ↦ Y))
      (fun p : Y × (Fin (m + 1) → Y) ↦
        π p.1 * (G p.1 (p.2 0) * ∏ i : Fin m, G (p.2 i.castSucc) (p.2 i.succ)))
      (fun y : Fin (m + 2) → Y ↦ markovSeqDist π G (m + 1) y)
      (fun ⟨a, v⟩ ↦ (hcons a v).symm), Fintype.sum_prod_type]
    have hinner : ∀ a : Y,
        (∑ v : Fin (m + 1) → Y, G a (v 0) * ∏ i : Fin m, G (v i.castSucc) (v i.succ)) =
          (G *ᵥ ((G ^ m) *ᵥ (1 : Y → ℝ))) a := fun a ↦ by
      have ih := sum_markovSeqDist_eq_dotProduct_pow_mulVec_one (fun b ↦ G a b) G m
      simpa [markovSeqDist_def, dotProduct, Matrix.mulVec] using ih
    simp_rw [← Finset.mul_sum, hinner, pow_succ', ← Matrix.mulVec_mulVec, dotProduct]

/-- Partition function `tiltedPartition (markovSeqDist π P m) (decomposedReward r m) β` equals
`π ⬝ᵥ backwardPotential P r β m 0` (`π^T G_β^m 1`). -/
theorem tiltedPartition_markovSeqDist_eq_dotProduct (π : Y → ℝ) (P r : Matrix Y Y ℝ)
    (β : ℝ) (m : ℕ) :
    tiltedPartition (markovSeqDist π P m) (decomposedReward r m) β =
      π ⬝ᵥ backwardPotential P r β m 0 := by
  rw [tiltedPartition_def]; simp_rw [markovSeqDist_mul_exp_decomposedReward]
  rw [sum_markovSeqDist_eq_dotProduct_pow_mulVec_one, backwardPotential_def, Nat.sub_zero]

/-- Initial distribution `ν_i = π_i h^{(0)}_i / (π ⬝ᵥ h^{(0)})` of the non-stationary Markov
representation of `q_β` (Theorem `thm:q_simplified_expression`). -/
@[expose] noncomputable def tiltedInitDist
    (π : Y → ℝ) (P r : Matrix Y Y ℝ) (β : ℝ) (m : ℕ) (i : Y) : ℝ :=
  π i * backwardPotential P r β m 0 i / (π ⬝ᵥ backwardPotential P r β m 0)
theorem tiltedInitDist_def (π : Y → ℝ) (P r : Matrix Y Y ℝ) (β : ℝ) (m : ℕ) (i : Y) :
    tiltedInitDist π P r β m i =
      π i * backwardPotential P r β m 0 i / (π ⬝ᵥ backwardPotential P r β m 0) := rfl
@[simp] theorem tiltedInitDist_apply (π : Y → ℝ) (P r : Matrix Y Y ℝ) (β : ℝ) (m : ℕ) (i : Y) :
    tiltedInitDist π P r β m i =
      π i * backwardPotential P r β m 0 i / (π ⬝ᵥ backwardPotential P r β m 0) := rfl

private theorem dotProduct_backwardPotential_zero_pos [Nonempty Y]
    {π : Y → ℝ} (hπ : IsProbDist π) {P : Matrix Y Y ℝ} (hP : P.IsIrreducible)
    (r : Matrix Y Y ℝ) (β : ℝ) (m : ℕ) :
    0 < π ⬝ᵥ backwardPotential P r β m 0 := by
  obtain ⟨i₀, hi₀⟩ := hπ.exists_pos; rw [dotProduct]
  exact Finset.sum_pos' (fun i _ ↦ mul_nonneg (hπ.nonneg i) (backwardPotential_pos hP r β m 0 i).le)
    ⟨i₀, Finset.mem_univ i₀, mul_pos hi₀ (backwardPotential_pos hP r β m 0 i₀)⟩

/-- `tiltedInitDist π P r β m` is a valid probability distribution on `Y` (Theorem 3.1). -/
theorem isProbDist_tiltedInitDist [Nonempty Y] {π : Y → ℝ} (hπ : IsProbDist π)
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) (m : ℕ) :
    IsProbDist (tiltedInitDist π P r β m) := by
  have hden := dotProduct_backwardPotential_zero_pos hπ hP r β m
  refine ⟨fun i ↦ div_nonneg
    (mul_nonneg (hπ.nonneg i) (backwardPotential_pos hP r β m 0 i).le) hden.le, ?_⟩
  simp_rw [tiltedInitDist_def, ← Finset.sum_div]; exact div_self hden.ne'

/-- Time-inhomogeneous transition matrix `p^{(t)}_{ab} = (G_β)_{ab} h^{(t)}_b / h^{(t-1)}_a` for
`1 ≤ t ≤ m` (Theorem `thm:q_simplified_expression`). -/
@[expose] noncomputable def tiltedStepMatrix
    (P r : Matrix Y Y ℝ) (β : ℝ) (m t : ℕ) : Matrix Y Y ℝ :=
  Matrix.of fun a b ↦
    tiltedTransitionMatrix P r β a b * backwardPotential P r β m t b /
      backwardPotential P r β m (t - 1) a
theorem tiltedStepMatrix_def (P r : Matrix Y Y ℝ) (β : ℝ) (m t : ℕ) :
    tiltedStepMatrix P r β m t =
      Matrix.of fun a b ↦
        tiltedTransitionMatrix P r β a b * backwardPotential P r β m t b /
          backwardPotential P r β m (t - 1) a := rfl
@[simp] theorem tiltedStepMatrix_apply (P r : Matrix Y Y ℝ) (β : ℝ) (m t : ℕ) (a b : Y) :
    tiltedStepMatrix P r β m t a b =
      tiltedTransitionMatrix P r β a b * backwardPotential P r β m t b /
        backwardPotential P r β m (t - 1) a := rfl

/-- `tiltedStepMatrix P r β m t` is a valid stochastic matrix for every `1 ≤ t ≤ m`
(Theorem 3.1). -/
theorem isStochasticMatrix_tiltedStepMatrix [Nonempty Y] {P : Matrix Y Y ℝ} (hP : P.IsIrreducible)
    (r : Matrix Y Y ℝ) (β : ℝ) {m t : ℕ} (ht1 : 1 ≤ t) (htm : t ≤ m) :
    IsStochasticMatrix (tiltedStepMatrix P r β m t) := by
  refine ⟨fun a b ↦ div_nonneg
    (mul_nonneg (tiltedTransitionMatrix_nonneg hP.1 r β a b)
      (backwardPotential_pos hP r β m t b).le)
    (backwardPotential_pos hP r β m (t - 1) a).le, fun a ↦ ?_⟩
  simp_rw [tiltedStepMatrix_apply, ← Finset.sum_div]
  have hlt : t - 1 < m := by omega
  have heq : (t - 1) + 1 = t := by omega
  have hrec := congr_fun (backwardPotential_succ_left P r β hlt) a
  rw [heq, Matrix.mulVec, dotProduct] at hrec
  rw [← hrec]; exact div_self (backwardPotential_pos hP r β m (t - 1) a).ne'

omit [Fintype Y] [DecidableEq Y] in
private theorem prod_univ_div_succ : ∀ (m : ℕ) (f : Fin (m + 1) → ℝ),
    (∀ k : Fin (m + 1), f k ≠ 0) →
    (∏ t : Fin m, f t.succ / f t.castSucc) = f (Fin.last m) / f 0
  | 0, f, hf => by simp [div_self (hf 0)]
  | m + 1, f, hf => by
    rw [Fin.prod_univ_castSucc]
    have ih := prod_univ_div_succ m (fun k ↦ f k.castSucc) (fun k ↦ hf k.castSucc)
    simp only [Fin.castSucc_succ, Fin.castSucc_zero] at ih
    rw [ih, Fin.succ_last]; field_simp [hf 0, hf (Fin.last m).castSucc]

/-- **Theorem 3.1 (`thm:q_simplified_expression`)**: explicit non-stationary Markov factorization
`q_β(y^{m+1}) = ν_{y_0} ∏_{t=1}^m p^{(t)}_{y_{t-1} y_t}` of `tiltedSeqDist π P r β m`. -/
theorem tiltedSeqDist_eq_nonstationaryMarkov [Nonempty Y] (π : Y → ℝ)
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ)
    (β : ℝ) (m : ℕ) (y : Fin (m + 1) → Y) :
    tiltedSeqDist π P r β m y =
      tiltedInitDist π P r β m (y 0) *
        ∏ t : Fin m, tiltedStepMatrix P r β m (t.1 + 1) (y t.castSucc) (y t.succ) := by
  rw [tiltedSeqDist_def, expTiltedDist_def, markovSeqDist_mul_exp_decomposedReward,
    tiltedPartition_markovSeqDist_eq_dotProduct, markovSeqDist_def, tiltedInitDist_def]
  have htele : (∏ t : Fin m,
        backwardPotential P r β m (t.1 + 1) (y t.succ) /
          backwardPotential P r β m t.1 (y t.castSucc)) =
      backwardPotential P r β m m (y (Fin.last m)) / backwardPotential P r β m 0 (y 0) :=
    prod_univ_div_succ m (fun k ↦ backwardPotential P r β m k.1 (y k))
      (fun k ↦ (backwardPotential_pos hP r β m k.1 (y k)).ne')
  have hprod : (∏ t : Fin m,
        tiltedStepMatrix P r β m (t.1 + 1) (y t.castSucc) (y t.succ)) =
      (∏ t : Fin m, tiltedTransitionMatrix P r β (y t.castSucc) (y t.succ)) *
        (1 / backwardPotential P r β m 0 (y 0)) := by
    simp only [tiltedStepMatrix_apply, Nat.add_sub_cancel, mul_div_assoc]
    rw [Finset.prod_mul_distrib, htele, backwardPotential_self]; simp
  have hh0 := (backwardPotential_pos hP r β m 0 (y 0)).ne'
  rw [hprod]; field_simp [hh0]

omit [DecidableEq Y] in
/-- **Theorem 2.2 (`thm:q_simplified_expression_informal`)**: existence of an initial probability
distribution `ν` and `m` stochastic transition matrices `p^{(1)}, …, p^{(m)}` realizing
`tiltedSeqDist π P r β m` as a non-stationary Markov process. -/
theorem exists_nonstationaryMarkov_tiltedSeqDist [Nonempty Y] {π : Y → ℝ} (hπ : IsProbDist π)
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) (m : ℕ) :
    ∃ (ν : Y → ℝ) (p : Fin m → Matrix Y Y ℝ),
      IsProbDist ν ∧ (∀ t : Fin m, IsStochasticMatrix (p t)) ∧
        ∀ y : Fin (m + 1) → Y,
          tiltedSeqDist π P r β m y = ν (y 0) * ∏ t : Fin m, p t (y t.castSucc) (y t.succ) := by
  classical
  exact ⟨tiltedInitDist π P r β m, fun t ↦ tiltedStepMatrix P r β m (t.1 + 1),
    isProbDist_tiltedInitDist hπ hP r β m,
    fun t ↦ isStochasticMatrix_tiltedStepMatrix hP r β (by omega) (by omega),
    tiltedSeqDist_eq_nonstationaryMarkov π hP r β m⟩

end NonstationaryMarkov

/-! ### 3. Flow-constrained stationary `(KL-RL with Flow)` problem (Theorem 3.2) -/

section StationaryFlowRL

variable {Y : Type*} [Fintype Y]

/-- Per-step expected reward `∑_{a,b} μ_a p_{ab} r_{ab}` under stationary state-transition flow
`(μ, p)` (Eq. `eqn:optimization_problem_with_flow`). -/
@[expose] def flowExpectedReward (r : Matrix Y Y ℝ) (μ : Y → ℝ) (p : Matrix Y Y ℝ) : ℝ :=
  ∑ a : Y, ∑ b : Y, μ a * p a b * r a b
theorem flowExpectedReward_def (r : Matrix Y Y ℝ) (μ : Y → ℝ) (p : Matrix Y Y ℝ) :
    flowExpectedReward r μ p = ∑ a : Y, ∑ b : Y, μ a * p a b * r a b := rfl

/-- Edge-wise Markov KL divergence rate `d_KL(p, P) = ∑_{i,j} μ_i p_{ij} log (p_{ij} / P_{ij})`
(Section 3.1). -/
@[expose] noncomputable def markovEdgeKL (p P : Matrix Y Y ℝ) (μ : Y → ℝ) : ℝ :=
  ∑ a : Y, ∑ b : Y, μ a * p a b * Real.log (p a b / P a b)
theorem markovEdgeKL_def (p P : Matrix Y Y ℝ) (μ : Y → ℝ) :
    markovEdgeKL p P μ = ∑ a : Y, ∑ b : Y, μ a * p a b * Real.log (p a b / P a b) := rfl

/-- Optimal stationary tilted transition matrix
`p_{ab} = (G_β)_{ab} h_b / (λ_β h_a)` (Theorem `thm:p_expression`). -/
@[expose] noncomputable def stationaryTiltedMatrix
    (P r : Matrix Y Y ℝ) (β : ℝ) : Matrix Y Y ℝ :=
  Matrix.of fun a b ↦
    (tiltedTransitionMatrix P r β a b * perronVec (tiltedTransitionMatrix P r β) b) /
      (perronRoot (tiltedTransitionMatrix P r β) * perronVec (tiltedTransitionMatrix P r β) a)
theorem stationaryTiltedMatrix_def (P r : Matrix Y Y ℝ) (β : ℝ) :
    stationaryTiltedMatrix P r β =
      Matrix.of fun a b ↦
        (tiltedTransitionMatrix P r β a b * perronVec (tiltedTransitionMatrix P r β) b) /
          (perronRoot (tiltedTransitionMatrix P r β) *
            perronVec (tiltedTransitionMatrix P r β) a) := rfl
@[simp] theorem stationaryTiltedMatrix_apply (P r : Matrix Y Y ℝ) (β : ℝ) (a b : Y) :
    stationaryTiltedMatrix P r β a b =
      (tiltedTransitionMatrix P r β a b * perronVec (tiltedTransitionMatrix P r β) b) /
        (perronRoot (tiltedTransitionMatrix P r β) *
          perronVec (tiltedTransitionMatrix P r β) a) := rfl

/-- Identification of `stationaryTiltedMatrix P r β` with the Doob stochastic transform of
`tiltedTransitionMatrix P r β` by its right Perron eigenvector. -/
theorem stationaryTiltedMatrix_eq_doobStochastic (P r : Matrix Y Y ℝ) (β : ℝ) :
    stationaryTiltedMatrix P r β =
      doobStochastic (tiltedTransitionMatrix P r β)
        (perronVec (tiltedTransitionMatrix P r β))
        (perronRoot (tiltedTransitionMatrix P r β)) := by
  ext a b; rw [stationaryTiltedMatrix_apply, doobStochastic_apply]; ring

/-- `stationaryTiltedMatrix P r β` is a valid stochastic matrix whenever `P` is irreducible
(Theorem 3.2). -/
theorem isStochasticMatrix_stationaryTiltedMatrix [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    IsStochasticMatrix (stationaryTiltedMatrix P r β) := by
  have hG := isIrreducible_tiltedTransitionMatrix hP r β
  rw [stationaryTiltedMatrix_eq_doobStochastic]
  exact isStochasticMatrix_doobStochastic hG.1 (perronVec_pos hG)
    (perronRoot_pos_of_isIrreducible hG) (mulVec_perronVec hG)

/-- `stationaryTiltedMatrix P r β` is irreducible whenever `P` is irreducible. -/
theorem isIrreducible_stationaryTiltedMatrix [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    (stationaryTiltedMatrix P r β).IsIrreducible := by
  have hG := isIrreducible_tiltedTransitionMatrix hP r β
  rw [stationaryTiltedMatrix_eq_doobStochastic]
  exact isIrreducible_doobStochastic hG (perronVec_pos hG) (perronRoot_pos_of_isIrreducible hG)

/-- `stationaryTiltedMatrix P r β` is primitive whenever `P` is primitive (Theorem 3.2). -/
theorem isPrimitive_stationaryTiltedMatrix [Nonempty Y] [DecidableEq Y]
    {P : Matrix Y Y ℝ} (hP : P.IsPrimitive) (r : Matrix Y Y ℝ) (β : ℝ) :
    (stationaryTiltedMatrix P r β).IsPrimitive := by
  have hG_prim := isPrimitive_tiltedTransitionMatrix hP r β
  have hG := hG_prim.isIrreducible
  rw [stationaryTiltedMatrix_eq_doobStochastic]
  exact isPrimitive_doobStochastic hG_prim (perronVec_pos hG)
    (perronRoot_pos_of_isIrreducible hG)

/-- Stationary distribution `μ_a = g_a h_a / (g ⬝ᵥ h)` of `stationaryTiltedMatrix P r β`
(Theorem `thm:p_expression`). -/
@[expose] noncomputable def stationaryTiltedDist
    (P r : Matrix Y Y ℝ) (β : ℝ) (a : Y) : ℝ :=
  (perronVec (tiltedTransitionMatrix P r β)ᵀ a * perronVec (tiltedTransitionMatrix P r β) a) /
    (perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ perronVec (tiltedTransitionMatrix P r β))
theorem stationaryTiltedDist_def (P r : Matrix Y Y ℝ) (β : ℝ) (a : Y) :
    stationaryTiltedDist P r β a =
      (perronVec (tiltedTransitionMatrix P r β)ᵀ a * perronVec (tiltedTransitionMatrix P r β) a) /
        (perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ perronVec (tiltedTransitionMatrix P r β)) :=
  rfl
@[simp] theorem stationaryTiltedDist_apply (P r : Matrix Y Y ℝ) (β : ℝ) (a : Y) :
    stationaryTiltedDist P r β a =
      (perronVec (tiltedTransitionMatrix P r β)ᵀ a * perronVec (tiltedTransitionMatrix P r β) a) /
        (perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ perronVec (tiltedTransitionMatrix P r β)) :=
  rfl

/-- `stationaryTiltedDist P r β` is a valid probability distribution on `Y` (Theorem 3.2). -/
theorem isProbDist_stationaryTiltedDist [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    IsProbDist (stationaryTiltedDist P r β) := by
  have hG := isIrreducible_tiltedTransitionMatrix hP r β
  have hZ := dotProduct_perronVec_transpose_pos hG
  refine ⟨fun a ↦ div_nonneg
    (mul_nonneg (perronVec_pos hG.transpose a).le (perronVec_pos hG a).le) hZ.le, ?_⟩
  simp_rw [stationaryTiltedDist_def, ← Finset.sum_div]; exact div_self hZ.ne'

/-- Flow invariance `μ^T p = μ^T` of `stationaryTiltedDist P r β` with respect to
`stationaryTiltedMatrix P r β` (Theorem 3.2). -/
theorem isStationaryMeasure_stationaryTiltedDist [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    IsStationaryMeasure (stationaryTiltedMatrix P r β) (stationaryTiltedDist P r β) := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  have hG := isIrreducible_tiltedTransitionMatrix hP r β
  have hlam := (perronRoot_pos_of_isIrreducible hG).ne'
  have hZ := (dotProduct_perronVec_transpose_pos hG).ne'
  ext b; rw [Matrix.vecMul, dotProduct]
  have hterm : ∀ a : Y,
      stationaryTiltedDist P r β a * stationaryTiltedMatrix P r β a b =
        (perronVec (tiltedTransitionMatrix P r β) b /
          (perronRoot (tiltedTransitionMatrix P r β) *
            (perronVec (tiltedTransitionMatrix P r β)ᵀ ⬝ᵥ
              perronVec (tiltedTransitionMatrix P r β)))) *
          (perronVec (tiltedTransitionMatrix P r β)ᵀ a *
            tiltedTransitionMatrix P r β a b) := fun a ↦ by
    have hha := (perronVec_pos hG a).ne'
    rw [stationaryTiltedDist_apply, stationaryTiltedMatrix_apply]; field_simp [hha, hlam, hZ]
  simp_rw [hterm, ← Finset.mul_sum]
  have hleft : (∑ a : Y, perronVec (tiltedTransitionMatrix P r β)ᵀ a *
      tiltedTransitionMatrix P r β a b) =
      perronRoot (tiltedTransitionMatrix P r β) * perronVec (tiltedTransitionMatrix P r β)ᵀ b := by
    have hvec := congr_fun (vecMul_perronVec_transpose hG) b
    simpa [Matrix.vecMul, dotProduct, Pi.smul_apply, smul_eq_mul] using hvec
  rw [hleft, stationaryTiltedDist_apply]; field_simp [hlam, hZ]

/-- Uniqueness of the stationary probability distribution of `stationaryTiltedMatrix P r β`
(Theorem 3.2). -/
theorem existsUnique_stationaryTiltedDist [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    ∃! μ' : Y → ℝ, IsProbDist μ' ∧ IsStationaryMeasure (stationaryTiltedMatrix P r β) μ' := by
  classical
  have hp_stoch := isStochasticMatrix_stationaryTiltedMatrix hP r β
  have hp_irr := isIrreducible_stationaryTiltedMatrix hP r β
  exact (Matrix.isUnichain_iff_existsUnique_stationary hp_stoch).mp (hp_irr.isUnichain hp_stoch)

private theorem isProbDist_edgeFlow {μ : Y → ℝ} {p : Matrix Y Y ℝ}
    (hμ : IsProbDist μ) (hp : IsStochasticMatrix p) :
    IsProbDist (fun ab : Y × Y ↦ μ ab.1 * p ab.1 ab.2) :=
  ⟨fun ab ↦ mul_nonneg (hμ.nonneg ab.1) (hp.nonneg ab.1 ab.2), by
    rw [Fintype.sum_prod_type]; simp_rw [← Finset.mul_sum, hp.row_sum, mul_one, hμ.sum_eq_one]⟩

private theorem stationaryTiltedMatrix_eq_zero_iff [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP_irr : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) (a b : Y) :
    stationaryTiltedMatrix P r β a b = 0 ↔ P a b = 0 := by
  have hG := isIrreducible_tiltedTransitionMatrix hP_irr r β
  rw [stationaryTiltedMatrix_apply, tiltedTransitionMatrix_apply, div_eq_zero_iff,
    mul_eq_zero, mul_eq_zero]
  simp [(Real.exp_pos _).ne', (perronVec_pos hG a).ne', (perronVec_pos hG b).ne',
    (perronRoot_pos_of_isIrreducible hG).ne']

private theorem sum_flow_const {μ : Y → ℝ} {p : Matrix Y Y ℝ}
    (hμ : IsProbDist μ) (hp : IsStochasticMatrix p) (c : ℝ) :
    (∑ a : Y, ∑ b : Y, μ a * p a b * c) = c := by
  simp_rw [← Finset.sum_mul, ← Finset.mul_sum, hp.row_sum, mul_one, hμ.sum_eq_one, one_mul]

private theorem sum_flow_left {μ : Y → ℝ} {p : Matrix Y Y ℝ}
    (hp : IsStochasticMatrix p) (f : Y → ℝ) :
    (∑ a : Y, ∑ b : Y, μ a * p a b * f a) = ∑ a : Y, μ a * f a := by
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  have hinner : (∑ b : Y, μ a * p a b * f a) = (μ a * ∑ b : Y, p a b) * f a := by
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hinner, hp.row_sum a, mul_one]

private theorem sum_flow_right {μ : Y → ℝ} {p : Matrix Y Y ℝ}
    (hstat : IsStationaryMeasure p μ) (f : Y → ℝ) :
    (∑ a : Y, ∑ b : Y, μ a * p a b * f b) = ∑ b : Y, μ b * f b := by
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ ↦ ?_; rw [← Finset.sum_mul]
  have hvec := congr_fun ((ProbabilityTheory.isStationaryMeasure_iff p μ).mp hstat) b
  have hrow : (∑ a : Y, μ a * p a b) = μ b := by simpa [Matrix.vecMul, dotProduct] using hvec
  rw [hrow]

private theorem sum_flow_scale (μ : Y → ℝ) (p r : Matrix Y Y ℝ) (β : ℝ) :
    (∑ a : Y, ∑ b : Y, μ a * p a b * (β * r a b)) = β * flowExpectedReward r μ p := by
  rw [flowExpectedReward_def, Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun b _ ↦ by ring

private theorem sum_double_sub (f₁ f₂ : Y → Y → ℝ) :
    (∑ a : Y, ∑ b : Y, (f₁ a b - f₂ a b)) =
      (∑ a : Y, ∑ b : Y, f₁ a b) - (∑ a : Y, ∑ b : Y, f₂ a b) := by
  simp [Finset.sum_sub_distrib]

private theorem sum_flow_log_stationaryTilted [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP_irr : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ)
    {μ : Y → ℝ} {p : Matrix Y Y ℝ}
    (hμ : IsProbDist μ) (hp : IsStochasticMatrix p) (hstat : IsStationaryMeasure p μ)
    (hsupp : ∀ a b : Y, P a b = 0 → μ a * p a b = 0) :
    (∑ a : Y, ∑ b : Y, μ a * p a b * Real.log (stationaryTiltedMatrix P r β a b / P a b)) =
      β * flowExpectedReward r μ p - Real.log (perronRoot (tiltedTransitionMatrix P r β)) := by
  have hG := isIrreducible_tiltedTransitionMatrix hP_irr r β
  have hlam := (perronRoot_pos_of_isIrreducible hG).ne'
  have hterm : ∀ a b : Y, μ a * p a b * Real.log (stationaryTiltedMatrix P r β a b / P a b) =
      ((μ a * p a b * (β * r a b) +
        μ a * p a b * Real.log (perronVec (tiltedTransitionMatrix P r β) b)) -
        μ a * p a b * Real.log (perronRoot (tiltedTransitionMatrix P r β))) -
        μ a * p a b * Real.log (perronVec (tiltedTransitionMatrix P r β) a) := by
    intro a b; by_cases hnum : μ a * p a b = 0
    · simp only [hnum, zero_mul, zero_add, sub_zero]
    · have hPab : P a b ≠ 0 := fun hP0 ↦ hnum (hsupp a b hP0)
      have hha := (perronVec_pos hG a).ne'; have hhb := (perronVec_pos hG b).ne'
      have hratio : stationaryTiltedMatrix P r β a b / P a b =
          Real.exp (β * r a b) * perronVec (tiltedTransitionMatrix P r β) b /
            (perronRoot (tiltedTransitionMatrix P r β) *
              perronVec (tiltedTransitionMatrix P r β) a) := by
        rw [stationaryTiltedMatrix_apply, tiltedTransitionMatrix_apply]
        field_simp [hPab, hlam, hha]
      rw [hratio, Real.log_div (mul_ne_zero (Real.exp_pos _).ne' hhb) (mul_ne_zero hlam hha),
        Real.log_mul (Real.exp_pos _).ne' hhb, Real.log_mul hlam hha, Real.log_exp]; ring
  simp only [hterm, sum_double_sub]
  have hadd : (∑ a : Y, ∑ b : Y, (μ a * p a b * (β * r a b) +
        μ a * p a b * Real.log (perronVec (tiltedTransitionMatrix P r β) b))) =
      (∑ a : Y, ∑ b : Y, μ a * p a b * (β * r a b)) +
        ∑ a : Y, ∑ b : Y, μ a * p a b * Real.log (perronVec (tiltedTransitionMatrix P r β) b) := by
    simp [Finset.sum_add_distrib]
  rw [hadd, sum_flow_scale, sum_flow_right hstat, sum_flow_const hμ hp, sum_flow_left hp]; ring

/-- Closed-form edge KL divergence of `(stationaryTiltedDist P r β, stationaryTiltedMatrix P r β)`:
`d_KL(p, P) = β * E_{μ, p}[r] - log λ_β` (Theorem 3.2). -/
theorem markovEdgeKL_stationaryTilted_eq [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP_irr : P.IsIrreducible) (r : Matrix Y Y ℝ) (β : ℝ) :
    markovEdgeKL (stationaryTiltedMatrix P r β) P (stationaryTiltedDist P r β) =
      β * flowExpectedReward r (stationaryTiltedDist P r β) (stationaryTiltedMatrix P r β) -
        Real.log (perronRoot (tiltedTransitionMatrix P r β)) := by
  rw [markovEdgeKL_def]
  exact sum_flow_log_stationaryTilted hP_irr r β (isProbDist_stationaryTiltedDist hP_irr r β)
    (isStochasticMatrix_stationaryTiltedMatrix hP_irr r β)
    (isStationaryMeasure_stationaryTiltedDist hP_irr r β)
    fun a b hP0 ↦ by rw [(stationaryTiltedMatrix_eq_zero_iff hP_irr r β a b).mpr hP0, mul_zero]

/-- **Theorem 3.2 (`thm:p_expression`, `(KL-RL with Flow)`)**: for `β ≥ 0`, the tilted stationary
pair `(stationaryTiltedDist P r β, stationaryTiltedMatrix P r β)` maximizes `flowExpectedReward`
over all flow-invariant pairs `(μ', p')` satisfying `markovEdgeKL p' P μ' ≤ markovEdgeKL p P μ`. -/
theorem stationaryTilted_isOptimal_flow [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP_irr : P.IsIrreducible) (r : Matrix Y Y ℝ) {β : ℝ} (hβ : 0 ≤ β)
    {μ' : Y → ℝ} {p' : Matrix Y Y ℝ}
    (hμ' : IsProbDist μ') (hp' : IsStochasticMatrix p') (hstat' : IsStationaryMeasure p' μ')
    (hsupp' : ∀ a b : Y, P a b = 0 → μ' a * p' a b = 0)
    (hkl : markovEdgeKL p' P μ' ≤
      markovEdgeKL (stationaryTiltedMatrix P r β) P (stationaryTiltedDist P r β)) :
    flowExpectedReward r μ' p' ≤
      flowExpectedReward r (stationaryTiltedDist P r β) (stationaryTiltedMatrix P r β) := by
  have hp_stoch := isStochasticMatrix_stationaryTiltedMatrix hP_irr r β
  let ν' : Y × Y → ℝ := fun ab ↦ μ' ab.1 * p' ab.1 ab.2
  let ν : Y × Y → ℝ := fun ab ↦ μ' ab.1 * stationaryTiltedMatrix P r β ab.1 ab.2
  have hν_supp : ∀ ab : Y × Y, ν ab = 0 → ν' ab = 0 := by
    rintro ⟨a, b⟩ hab; rcases mul_eq_zero.mp hab with hμa | hpab
    · simp [ν', hμa]
    · exact hsupp' a b ((stationaryTiltedMatrix_eq_zero_iff hP_irr r β a b).mp hpab)
  have hterm : ∀ a b : Y, μ' a * p' a b * Real.log (p' a b / stationaryTiltedMatrix P r β a b) =
      μ' a * p' a b * Real.log (p' a b / P a b) -
        μ' a * p' a b * Real.log (stationaryTiltedMatrix P r β a b / P a b) := by
    intro a b; by_cases hnum : μ' a * p' a b = 0
    · simp only [hnum, zero_mul, sub_zero]
    · have hPab : P a b ≠ 0 := fun hP0 ↦ hnum (hsupp' a b hP0)
      have hp'ab : p' a b ≠ 0 := right_ne_zero_of_mul hnum
      have hpab := mt (stationaryTiltedMatrix_eq_zero_iff hP_irr r β a b).mp hPab
      have hratio : p' a b / stationaryTiltedMatrix P r β a b =
          (p' a b / P a b) / (stationaryTiltedMatrix P r β a b / P a b) := by
        field_simp [hPab, hpab]
      rw [hratio, Real.log_div (div_ne_zero hp'ab hPab) (div_ne_zero hpab hPab)]; ring
  have hkl_div : discreteKLDiv ν' ν = markovEdgeKL p' P μ' +
      Real.log (perronRoot (tiltedTransitionMatrix P r β)) - β * flowExpectedReward r μ' p' := by
    rw [discreteKLDiv_eq_sum, Fintype.sum_prod_type]
    have heq_sum : (∑ a : Y, ∑ b : Y, ν' (a, b) * Real.log (ν' (a, b) / ν (a, b))) =
        ∑ a : Y, ∑ b : Y, μ' a * p' a b * Real.log (p' a b / stationaryTiltedMatrix P r β a b) := by
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      by_cases hμa : μ' a = 0
      · simp only [ν', ν, hμa, zero_mul]
      · simp only [ν', ν, mul_div_mul_left _ _ hμa]
    rw [heq_sum]; simp only [hterm, sum_double_sub, ← markovEdgeKL_def]
    rw [sum_flow_log_stationaryTilted hP_irr r β hμ' hp' hstat' hsupp']; ring
  have hν' := isProbDist_edgeFlow hμ' hp'
  have hν := isProbDist_edgeFlow hμ' hp_stoch
  have hkl_nn := discreteKLDiv_nonneg hν'.nonneg hν.nonneg hν'.sum_eq_one hν.sum_eq_one hν_supp
  have hkl_eq := markovEdgeKL_stationaryTilted_eq hP_irr r β
  rcases eq_or_lt_of_le hβ with rfl | hβ_pos
  · have hkl0 : discreteKLDiv ν' ν = 0 := le_antisymm (by linarith) hkl_nn
    have hν_eq : ν' = ν :=
      (PaperLib.InformationTheory.discreteKLDiv_eq_zero_iff hν' hν hν_supp).mp hkl0
    have hstat_p : IsStationaryMeasure (stationaryTiltedMatrix P r 0) μ' := by
      rw [ProbabilityTheory.isStationaryMeasure_iff]; ext b
      have hb' := congr_fun ((ProbabilityTheory.isStationaryMeasure_iff p' μ').mp hstat') b
      simp only [Matrix.vecMul, dotProduct] at hb' ⊢
      rw [Finset.sum_congr rfl fun a _ ↦ (congr_fun hν_eq (a, b)).symm]; exact hb'
    obtain ⟨_, _, huniq⟩ := existsUnique_stationaryTiltedDist hP_irr r 0
    have hμ'_eq : μ' = stationaryTiltedDist P r 0 := (huniq μ' ⟨hμ', hstat_p⟩).trans
      (huniq (stationaryTiltedDist P r 0) ⟨isProbDist_stationaryTiltedDist hP_irr r 0,
        isStationaryMeasure_stationaryTiltedDist hP_irr r 0⟩).symm
    rw [flowExpectedReward_def, flowExpectedReward_def]
    refine le_of_eq (Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_)
    congr 1; exact (congr_fun hν_eq (a, b)).trans (by simp [ν, hμ'_eq])
  · have hprod : 0 ≤ β * (flowExpectedReward r (stationaryTiltedDist P r β)
        (stationaryTiltedMatrix P r β) - flowExpectedReward r μ' p') := by linarith
    have hdiff := nonneg_of_mul_nonneg_right hprod hβ_pos; linarith

/-- **Theorem 3.2 at target edge KL `δ` (Eq. `eqn:optimization_problem_with_flow`)**: when
`markovEdgeKL (stationaryTiltedMatrix P r β) P (stationaryTiltedDist P r β) = δ`, the pair
`(stationaryTiltedDist P r β, stationaryTiltedMatrix P r β)` maximizes `flowExpectedReward`
over all flow-invariant pairs `(μ', p')` with `markovEdgeKL p' P μ' ≤ δ`. -/
theorem stationaryTilted_isOptimal_flow_of_eq_delta [Nonempty Y]
    {P : Matrix Y Y ℝ} (hP_irr : P.IsIrreducible) (r : Matrix Y Y ℝ) {β δ : ℝ} (hβ : 0 ≤ β)
    (hδ : markovEdgeKL (stationaryTiltedMatrix P r β) P (stationaryTiltedDist P r β) = δ)
    {μ' : Y → ℝ} {p' : Matrix Y Y ℝ}
    (hμ' : IsProbDist μ') (hp' : IsStochasticMatrix p') (hstat' : IsStationaryMeasure p' μ')
    (hsupp' : ∀ a b : Y, P a b = 0 → μ' a * p' a b = 0)
    (hkl : markovEdgeKL p' P μ' ≤ δ) :
    flowExpectedReward r μ' p' ≤
      flowExpectedReward r (stationaryTiltedDist P r β) (stationaryTiltedMatrix P r β) :=
  stationaryTilted_isOptimal_flow hP_irr r hβ hμ' hp' hstat' hsupp' (hδ ▸ hkl)

end StationaryFlowRL

end Papers.arxiv_2610_01828
