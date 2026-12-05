module

/- Source paper attribution (adapted work):
   Adapted from: Hibiki Kato, Tamotsu Onozaki, Yoshitaka Saiki, and Yasumasa Sugita,
   "Finite Invariant Sets with Bridging Points in Logistic IFS", arXiv:2604.13124 (v2),
   https://arxiv.org/abs/2604.13124. Copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: AI-generated Lean 4 formalization adapted from the source preprint;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_13124.Defs
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Finite Markov Transition Matrices, Stationary Distributions, and Expected Lyapunov Exponents

This module develops the finite-state Markov chain and expected Lyapunov exponent framework for
two-map iterated function systems on finite invariant sets:

1. **Two-map transition matrix (`Papers.arxiv_2604_13124.twoMapTransitionMatrix`)**: row
   stochasticity on injectively indexed invariant sets for $p \in [0, 1]$ and characterization of
   strict entry positivity in terms of `Papers.arxiv_2604_13124.TwoMapStep` for $p \in (0, 1)$.
2. **Irreducibility, aperiodicity, primitivity, and unique stationary measure**: equivalence of
   matrix irreducibility with `Papers.arxiv_2604_13124.IsTwoMapStronglyConnected`, aperiodicity
   and primitivity of irreducible matrices with a positive diagonal entry, and uniqueness of the
   stationary probability distribution via
   `Matrix.IsPrimitive.exists_forall_tvDistVec_vecMul_pow_le`.
3. **Expected Lyapunov exponent (`Papers.arxiv_2604_13124.twoMapLyapunov`)**: definition of
   $E[\lambda_p] = \sum_i \pi_i (p \ln |g'(x_i)| + (1 - p) \ln |h'(x_i)|)$ and equivalence with the
   transition-sum formula when $g(x_i) \ne h(x_i)$.

## Main declarations

- `Papers.arxiv_2604_13124.twoMapTransitionMatrix`,
  `Papers.arxiv_2604_13124.sum_row_twoMapTransitionMatrix`,
  `Papers.arxiv_2604_13124.twoMapTransitionMatrix_mem_rowStochastic`,
  `Papers.arxiv_2604_13124.isStochasticMatrix_twoMapTransitionMatrix`,
  `Papers.arxiv_2604_13124.twoMapTransitionMatrix_pos_iff`.
- `Papers.arxiv_2604_13124.isIrreducible_twoMapTransitionMatrix_iff`,
  `Papers.arxiv_2604_13124.isAperiodic_of_isIrreducible_of_diag_pos`,
  `Papers.arxiv_2604_13124.isPrimitive_of_isIrreducible_of_diag_pos`,
  `Papers.arxiv_2604_13124.eq_of_isStationaryMeasure_of_isPrimitive`.
- `Papers.arxiv_2604_13124.twoMapLyapunov`,
  `Papers.arxiv_2604_13124.twoMapLyapunov_eq_sum_transition`.

## Source correspondence

- Preprint version: `arXiv:2604.13124v2`.
- `main.tex`, Section I (`eq: IFS`), Section III (`sec:stability`), and `SI.tex`, Section I:
  `twoMapTransitionMatrix`, `sum_row_twoMapTransitionMatrix`,
  `twoMapTransitionMatrix_mem_rowStochastic`, `isStochasticMatrix_twoMapTransitionMatrix`,
  `isIrreducible_twoMapTransitionMatrix_iff`, `isAperiodic_of_isIrreducible_of_diag_pos`,
  `isPrimitive_of_isIrreducible_of_diag_pos`, `eq_of_isStationaryMeasure_of_isPrimitive`,
  `twoMapLyapunov`, `twoMapLyapunov_eq_sum_transition`.
-/

@[expose] public section

namespace Papers.arxiv_2604_13124

open Set Function ProbabilityTheory
open scoped BigOperators Matrix

section TransitionMatrixAndLyapunov

/-- The $n \times n$ Markov transition matrix induced by a two-map IFS $\{g, h\}$ with selection
probability $p \in \mathbb{R}$ on an indexed family of points `pts : Fin n → X`: entry $(i, j)$
adds $p$ if $g(\mathrm{pts}_i) = \mathrm{pts}_j$ and $1 - p$ if
$h(\mathrm{pts}_i) = \mathrm{pts}_j$. -/
def twoMapTransitionMatrix {X : Type*} [DecidableEq X] {n : ℕ}
    (g h : X → X) (pts : Fin n → X) (p : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  fun i j ↦ (if g (pts i) = pts j then p else 0) + (if h (pts i) = pts j then 1 - p else 0)

/-- Definitional equality for `twoMapTransitionMatrix`. -/
theorem twoMapTransitionMatrix_def {X : Type*} [DecidableEq X] {n : ℕ}
    (g h : X → X) (pts : Fin n → X) (p : ℝ) :
    twoMapTransitionMatrix g h pts p =
      fun i j ↦ (if g (pts i) = pts j then p else 0) +
        (if h (pts i) = pts j then 1 - p else 0) := rfl

@[simp, grind =]
theorem twoMapTransitionMatrix_apply {X : Type*} [DecidableEq X] {n : ℕ}
    (g h : X → X) (pts : Fin n → X) (p : ℝ) (i j : Fin n) :
    twoMapTransitionMatrix g h pts p i j =
      (if g (pts i) = pts j then p else 0) + (if h (pts i) = pts j then 1 - p else 0) := rfl

section IndexedInvariantSet

variable {X : Type*} [DecidableEq X] {n : ℕ} {g h : X → X} {pts : Fin n → X}

private lemma sum_ite_pts_eq (hpts : Injective pts) {y : X} (hy : y ∈ range pts) (c : ℝ) :
    (∑ j : Fin n, if y = pts j then c else 0) = c := by
  obtain ⟨j₀, hj₀⟩ := hy
  rw [Finset.sum_eq_single j₀]
  · simp [hj₀]
  · intro j _ hne
    have hneq : y ≠ pts j := fun heq ↦ hne (hpts (hj₀.trans heq).symm)
    simp [hneq]
  · intro hj₀_mem
    exact absurd (Finset.mem_univ j₀) hj₀_mem

/-- On an injectively indexed set `pts` closed under $g$ and $h$, every row of
`twoMapTransitionMatrix g h pts p` sums to $1$. -/
theorem sum_row_twoMapTransitionMatrix (hpts : Injective pts)
    (hg : ∀ i, g (pts i) ∈ range pts) (hh : ∀ i, h (pts i) ∈ range pts)
    (p : ℝ) (i : Fin n) :
    ∑ j : Fin n, twoMapTransitionMatrix g h pts p i j = 1 := by
  simp only [twoMapTransitionMatrix_apply, Finset.sum_add_distrib]
  rw [sum_ite_pts_eq hpts (hg i) p, sum_ite_pts_eq hpts (hh i) (1 - p)]
  ring

/-- When $p \in [0, 1]$, every entry of `twoMapTransitionMatrix g h pts p` is nonnegative. -/
theorem twoMapTransitionMatrix_nonneg {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) (i j : Fin n) :
    0 ≤ twoMapTransitionMatrix g h pts p i j := by
  rw [twoMapTransitionMatrix_apply]
  have hp0 : 0 ≤ p := hp.1
  have hp1 : 0 ≤ 1 - p := sub_nonneg.mpr hp.2
  refine add_nonneg ?_ ?_ <;> split_ifs <;> linarith

/-- When $p \in [0, 1]$ and `pts` injectively indexes a set closed under $g$ and $h$,
`twoMapTransitionMatrix g h pts p` belongs to `Matrix.rowStochastic ℝ (Fin n)`. -/
theorem twoMapTransitionMatrix_mem_rowStochastic (hpts : Injective pts)
    (hg : ∀ i, g (pts i) ∈ range pts) (hh : ∀ i, h (pts i) ∈ range pts)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    twoMapTransitionMatrix g h pts p ∈ Matrix.rowStochastic ℝ (Fin n) := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨twoMapTransitionMatrix_nonneg hp, sum_row_twoMapTransitionMatrix hpts hg hh p⟩

/-- When $p \in [0, 1]$ and `pts` injectively indexes a set closed under $g$ and $h$,
`twoMapTransitionMatrix g h pts p` satisfies `ProbabilityTheory.IsStochasticMatrix`. -/
theorem isStochasticMatrix_twoMapTransitionMatrix (hpts : Injective pts)
    (hg : ∀ i, g (pts i) ∈ range pts) (hh : ∀ i, h (pts i) ∈ range pts)
    {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    IsStochasticMatrix (twoMapTransitionMatrix g h pts p) :=
  ⟨twoMapTransitionMatrix_nonneg hp, sum_row_twoMapTransitionMatrix hpts hg hh p⟩

/-- For $p \in (0, 1)$, the $(i, j)$ entry of `twoMapTransitionMatrix g h pts p` is strictly
positive if and only if $\mathrm{pts}_j$ is a one-step image of $\mathrm{pts}_i$ under $g$ or $h$.
-/
theorem twoMapTransitionMatrix_pos_iff {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) (i j : Fin n) :
    0 < twoMapTransitionMatrix g h pts p i j ↔ TwoMapStep g h (pts i) (pts j) := by
  rw [twoMapTransitionMatrix_apply, twoMapStep_iff]
  have hp0 : 0 < p := hp.1
  have hp1 : 0 < 1 - p := sub_pos.mpr hp.2
  by_cases hgij : g (pts i) = pts j <;> by_cases hhij : h (pts i) = pts j
  · simp only [hgij, hhij, ↓reduceIte, eq_self, or_self, iff_true]
    linarith
  · rw [ite_eq_left hgij, ite_eq_right hhij, add_zero]
    exact ⟨fun _ ↦ Or.inl hgij.symm, fun _ ↦ hp0⟩
  · rw [ite_eq_right hgij, ite_eq_left hhij, zero_add]
    exact ⟨fun _ ↦ Or.inr hhij.symm, fun _ ↦ hp1⟩
  · rw [ite_eq_right hgij, ite_eq_right hhij, add_zero]
    exact ⟨fun h0 ↦ absurd h0 (lt_irrefl 0), fun hstep ↦
      hstep.elim (fun h1 ↦ absurd h1.symm hgij) (fun h2 ↦ absurd h2.symm hhij)⟩

end IndexedInvariantSet

private lemma pow_pos_of_transGen_step {X : Type*} {n : ℕ} {g h : X → X} {pts : Fin n → X}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hstep : ∀ i j, TwoMapStep g h (pts i) (pts j) → 0 < P i j)
    (hg : ∀ i, g (pts i) ∈ range pts) (hh : ∀ i, h (pts i) ∈ range pts)
    {x y : X} (ht : Relation.TransGen (TwoMapStep g h) x y) :
    ∀ i j : Fin n, pts i = x → pts j = y → ∃ k > 0, 0 < (P ^ k) i j := by
  induction ht with
  | @single z hs =>
    intro i j hi hj
    exact ⟨1, Nat.one_pos, by rw [pow_one]; exact hstep i j (by rwa [hi, hj])⟩
  | @tail b c _ hbc ih =>
    intro i j hi hj
    have hb_mem : b ∈ range pts := by
      clear ih hbc hj j; rename_i hxb
      induction hxb generalizing i with
      | @single w hxw =>
        rcases hxw with rfl | rfl <;> [exact hi ▸ hg i; exact hi ▸ hh i]
      | @tail u v _ huv ih2 =>
        obtain ⟨m, hm⟩ := ih2 i hi
        rcases huv with rfl | rfl <;> [exact hm ▸ hg m; exact hm ▸ hh m]
    obtain ⟨m, hm⟩ := hb_mem
    obtain ⟨k, _, hk⟩ := ih i m hi hm
    have h1 : 0 < (P ^ 1) m j := by simpa using hstep m j (by rwa [hm, hj])
    exact ⟨k + 1, Nat.succ_pos k, Matrix.pow_apply_add_pos_of_pos hP_nn hk h1⟩

private lemma transGen_of_pow_pos {X : Type*} {n : ℕ} {g h : X → X} {pts : Fin n → X}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP_nn : ∀ i j, 0 ≤ P i j)
    (hstep : ∀ i j, 0 < P i j → TwoMapStep g h (pts i) (pts j)) :
    ∀ {k : ℕ}, 0 < k → ∀ i j : Fin n, 0 < (P ^ k) i j →
      Relation.TransGen (TwoMapStep g h) (pts i) (pts j)
  | 0, hk, _, _, _ => absurd hk (lt_irrefl 0)
  | 1, _, i, j, hpos => Relation.TransGen.single (hstep i j (by simpa using hpos))
  | k + 2, _, i, j, hpos => by
    rw [pow_succ, Matrix.mul_apply] at hpos
    obtain ⟨m, _, hmul⟩ := (Finset.sum_pos_iff_of_nonneg fun l _ ↦
      mul_nonneg (Matrix.pow_apply_nonneg hP_nn (k + 1) i l) (hP_nn l j)).mp hpos
    have hm1 : 0 < (P ^ (k + 1)) i m := by
      by_contra! hle
      simp [le_antisymm hle (Matrix.pow_apply_nonneg hP_nn (k + 1) i m)] at hmul
    have hm2 : 0 < P m j := by
      by_contra! hle
      simp [le_antisymm hle (hP_nn m j)] at hmul
    exact Relation.TransGen.tail (transGen_of_pow_pos hP_nn hstep (Nat.succ_pos k) i m hm1)
      (hstep m j hm2)

/-- For $p \in (0, 1)$ and an indexed set `pts` closed under $g$ and $h$, the Markov transition
matrix `twoMapTransitionMatrix g h pts p` is irreducible if and only if `Set.range pts` is
strongly connected under the two-map IFS $\{g, h\}$. -/
theorem isIrreducible_twoMapTransitionMatrix_iff {X : Type*} [DecidableEq X] {n : ℕ}
    {g h : X → X} {pts : Fin n → X}
    (hg : ∀ i, g (pts i) ∈ range pts) (hh : ∀ i, h (pts i) ∈ range pts)
    {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1) :
    (twoMapTransitionMatrix g h pts p).IsIrreducible ↔
      IsTwoMapStronglyConnected g h (range pts) := by
  have hnn : ∀ i j, 0 ≤ twoMapTransitionMatrix g h pts p i j :=
    twoMapTransitionMatrix_nonneg ⟨hp.1.le, hp.2.le⟩
  rw [Matrix.isIrreducible_iff_exists_pow_pos hnn, isTwoMapStronglyConnected_iff]
  refine ⟨?_, fun hsc i j ↦ ?_⟩
  · rintro hirr _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    obtain ⟨k, hk_pos, hk⟩ := hirr i j
    exact transGen_of_pow_pos hnn (fun a b hpos ↦ (twoMapTransitionMatrix_pos_iff hp a b).mp hpos)
      hk_pos i j hk
  · exact pow_pos_of_transGen_step hnn
      (fun a b hs ↦ (twoMapTransitionMatrix_pos_iff hp a b).mpr hs) hg hh
      (hsc (pts i) ⟨i, rfl⟩ (pts j) ⟨j, rfl⟩) i j rfl rfl

/-- Any irreducible real matrix on `Fin n` having at least one strictly positive diagonal entry is
aperiodic (`Matrix.IsAperiodic`). -/
theorem isAperiodic_of_isIrreducible_of_diag_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hIrr : P.IsIrreducible) {i₀ : Fin n} (hdiag : 0 < P i₀ i₀) :
    P.IsAperiodic := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  rw [Matrix.isAperiodic_iff_matrixPeriod_eq_one hIrr, Matrix.matrixPeriod_eq_statePeriod hIrr i₀]
  exact Nat.dvd_one.mp (Matrix.statePeriod_dvd_of_pow_pos le_rfl (by simpa using hdiag))

/-- Any irreducible real matrix on `Fin n` having at least one strictly positive diagonal entry is
primitive (`Matrix.IsPrimitive`). -/
theorem isPrimitive_of_isIrreducible_of_diag_pos {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hIrr : P.IsIrreducible) {i₀ : Fin n} (hdiag : 0 < P i₀ i₀) :
    P.IsPrimitive :=
  (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr
    ⟨hIrr, isAperiodic_of_isIrreducible_of_diag_pos hIrr hdiag⟩

/-- **Uniqueness of the stationary probability distribution for a primitive row-stochastic matrix**:
if $P \in \mathbb{R}^{n \times n}$ is row-stochastic and primitive, then any two probability
distributions $\pi_1, \pi_2 : \mathrm{Fin}\,n \to \mathbb{R}$ stationary for $P$ are equal. -/
theorem eq_of_isStationaryMeasure_of_isPrimitive {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P ∈ Matrix.rowStochastic ℝ (Fin n))
    (hPrim : P.IsPrimitive) {π₁ π₂ : Fin n → ℝ}
    (hπ₁_prob : IsProbDist π₁) (hπ₂_prob : IsProbDist π₂)
    (hπ₁_stat : IsStationaryMeasure P π₁) (hπ₂_stat : IsStationaryMeasure P π₂) :
    π₁ = π₂ := by
  have hP_stoch : IsStochasticMatrix P := (isStochasticMatrix_iff_mem_rowStochastic P).mpr hP
  rw [← tvDistVec_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (tvDistVec_nonneg π₁ π₂)
  rw [zero_add]
  obtain ⟨t, ht⟩ := hPrim.exists_forall_tvDistVec_vecMul_pow_le hP_stoch hπ₂_stat hπ₂_prob hε
  have hstat_pow : π₁ ᵥ* P ^ t = π₁ := (isStationaryMeasure_iff _ _).mp (hπ₁_stat.pow t)
  simpa [hstat_pow] using ht π₁ hπ₁_prob

/-- The expected Lyapunov exponent $E[\lambda_p]$ of a two-map IFS $\{g, h\}$ on an indexed set of
points `pts : Fin n → ℝ` with stationary weights `π : Fin n → ℝ` and map-selection probability
$p \in \mathbb{R}$:
$$E[\lambda_p] = \sum_{i=0}^{n-1} \pi_i \bigl(p \ln |g'(x_i)| + (1 - p) \ln |h'(x_i)|\bigr).$$ -/
noncomputable def twoMapLyapunov {n : ℕ} (g h : ℝ → ℝ) (pts π : Fin n → ℝ) (p : ℝ) : ℝ :=
  ∑ i : Fin n, π i * (p * Real.log |deriv g (pts i)| + (1 - p) * Real.log |deriv h (pts i)|)

/-- Definitional equality for `twoMapLyapunov`. -/
theorem twoMapLyapunov_def {n : ℕ} (g h : ℝ → ℝ) (pts π : Fin n → ℝ) (p : ℝ) :
    twoMapLyapunov g h pts π p =
      ∑ i : Fin n,
        π i * (p * Real.log |deriv g (pts i)| + (1 - p) * Real.log |deriv h (pts i)|) := rfl

@[simp, grind =]
theorem twoMapLyapunov_apply {n : ℕ} (g h : ℝ → ℝ) (pts π : Fin n → ℝ) (p : ℝ) :
    twoMapLyapunov g h pts π p =
      ∑ i : Fin n,
        π i * (p * Real.log |deriv g (pts i)| + (1 - p) * Real.log |deriv h (pts i)|) := rfl

/-- When `pts` injectively indexes a set closed under $g$ and $h$ and $g(x_i) \ne h(x_i)$ at every
state $x_i$, `twoMapLyapunov` agrees with the transition-sum formula
$\sum_i \pi_i \sum_j P_{ij} \ln |f_j'(x_i)|$. -/
theorem twoMapLyapunov_eq_sum_transition {n : ℕ} {g h : ℝ → ℝ} {pts : Fin n → ℝ}
    (hpts : Injective pts) (hg : ∀ i, g (pts i) ∈ range pts) (hh : ∀ i, h (pts i) ∈ range pts)
    (hne : ∀ i, g (pts i) ≠ h (pts i)) (π : Fin n → ℝ) (p : ℝ) :
    twoMapLyapunov g h pts π p =
      ∑ i : Fin n, π i * ∑ j : Fin n,
        (if g (pts i) = pts j then p * Real.log |deriv g (pts i)|
         else if h (pts i) = pts j then (1 - p) * Real.log |deriv h (pts i)| else 0) := by
  rw [twoMapLyapunov_def]
  refine Finset.sum_congr rfl fun i _ ↦ congrArg (π i * ·) ?_
  have hsplit : ∀ j : Fin n,
      (if g (pts i) = pts j then p * Real.log |deriv g (pts i)|
       else if h (pts i) = pts j then (1 - p) * Real.log |deriv h (pts i)| else 0) =
      (if g (pts i) = pts j then p * Real.log |deriv g (pts i)| else 0) +
      (if h (pts i) = pts j then (1 - p) * Real.log |deriv h (pts i)| else 0) := fun j ↦ by
    by_cases hgj : g (pts i) = pts j
    · simp [hgj, show h (pts i) ≠ pts j from fun hh_eq ↦ hne i (hgj.trans hh_eq.symm)]
    · simp [hgj]
  simp_rw [hsplit, Finset.sum_add_distrib,
    sum_ite_pts_eq hpts (hg i) (p * Real.log |deriv g (pts i)|),
    sum_ite_pts_eq hpts (hh i) ((1 - p) * Real.log |deriv h (pts i)|)]

end TransitionMatrixAndLyapunov

end Papers.arxiv_2604_13124
