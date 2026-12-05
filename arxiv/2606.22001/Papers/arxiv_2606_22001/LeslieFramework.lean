module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Buescu, Saber N. Elaydi, and
   Henrique M. Oliveira, "Evolutionary Entropy Shapes Reproductive Lifespan in Age-Structured
   Populations", arXiv:2606.22001 (v1), https://arxiv.org/abs/2606.22001. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.Field
import Mathlib.Topology.Order.IntermediateValue

/-!
# Pure Leslie Framework, Net Reproductive Number, and Evolutionary Entropy

This module formalizes Sections 2.1 and 2.2 of Buescu, Elaydi, and Oliveira
(`arXiv:2606.22001v1`): the discrete age-structured pure Leslie matrix framework, cumulative
survivorship, the Euler--Lotka characteristic equation and its equivalence with right
eigenvectors of the Leslie matrix, Euler--Lotka survivorship weights, the demographic net
reproductive number $R_0^{\mathrm{dem}}$ and its replacement threshold correspondence, and
Demetrius's evolutionary entropy functional under constant fertility on a reproductive interval.

## Main declarations

* `Papers.arxiv_2606_22001.pureLeslieMatrix`: the pure $\omega \times \omega$ Leslie projection
  matrix with top-row fertilities $m_j$ and subdiagonal transition survivorships $s_j$.
* `Papers.arxiv_2606_22001.leslieStep`, `Papers.arxiv_2606_22001.leslieTrajectory`:
  discrete-time demographic evolution $N_{k+1} = L N_k$ and trajectory $N_k = L^k N_0$.
* `Papers.arxiv_2606_22001.cumSurvivorship`: cumulative survivorship
  $l_j = \prod_{k=1}^{j-1} s_k$.
* `Papers.arxiv_2606_22001.eulerLotkaFun`, `Papers.arxiv_2606_22001.elWeight`,
  `Papers.arxiv_2606_22001.eulerLotkaVec`: the Euler--Lotka function
  $F(\lambda) = \sum_{j=1}^\omega l_j m_j \lambda^{-j}$, Euler--Lotka survivorship weights
  $\ell_j = l_j \lambda^{-j}$, and right eigenvector characterization
  `exists_ne_zero_mulVec_pureLeslieMatrix_iff`.
* `Papers.arxiv_2606_22001.netReprodNumber`: the demographic net reproductive number
  $R_0^{\mathrm{dem}} = \sum_{j=1}^\omega l_j m_j$, together with `strictAntiOn_eulerLotkaFun`,
  `existsUnique_eulerLotka_pos`, and the threshold equivalences
  `one_lt_netReprodNumber_iff_one_lt_lam`, `netReprodNumber_eq_one_iff_lam_eq_one`, and
  `netReprodNumber_lt_one_iff_lam_lt_one`.
* `Papers.arxiv_2606_22001.reprodMass`, `Papers.arxiv_2606_22001.survMass`,
  `Papers.arxiv_2606_22001.firstMoment`, `Papers.arxiv_2606_22001.logDispersion`,
  `Papers.arxiv_2606_22001.genTime`, `Papers.arxiv_2606_22001.shannonEntropy`,
  `Papers.arxiv_2606_22001.evolEntropy`, `Papers.arxiv_2606_22001.intervalReprodDist`,
  `Papers.arxiv_2606_22001.intervalGenTime`, `Papers.arxiv_2606_22001.intervalShannonEntropy`,
  `Papers.arxiv_2606_22001.intervalEvolEntropy`: reproductive masses $p_j = \ell_j m_j$,
  survivorship mass $S$, first temporal moment $M$, logarithmic survivorship dispersion $C$,
  generation time $T = M / S$, Shannon entropy $\Psi$, and evolutionary entropy
  $H = \Psi / T = (S \log S + C) / M$ on $[A, D]$.

## Source correspondence

* Section 2.1: `pureLeslieMatrix`, `leslieStep`, `leslieTrajectory`,
  `cumSurvivorship`, `eulerLotkaFun`, `elWeight`, `eulerLotkaVec`,
  `sum_elWeight_mul_eq_eulerLotkaFun`, `mulVec_pureLeslieMatrix_eulerLotkaVec_iff`,
  `exists_ne_zero_mulVec_pureLeslieMatrix_iff`.
* Section 2.2: `netReprodNumber`, `strictAntiOn_eulerLotkaFun`,
  `existsUnique_eulerLotka_pos`, `one_lt_netReprodNumber_iff_one_lt_lam`,
  `netReprodNumber_eq_one_iff_lam_eq_one`, `netReprodNumber_lt_one_iff_lam_lt_one`, `reprodMass`,
  `survMass`, `survMass_eq_inv_of_const_fertility`, `intervalReprodDist`, `firstMoment`, `genTime`,
  `intervalGenTime`, `logDispersion`, `shannonEntropy`, `intervalShannonEntropy`, `evolEntropy`,
  `intervalEvolEntropy`, `intervalShannonEntropy_eq`,
  `intervalShannonEntropy_div_intervalGenTime_eq`, `evolEntropy_intervalReprodDist`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_22001

open Matrix
open scoped BigOperators

noncomputable section

/-! ### Section 2.1: Pure Leslie framework -/

/-- The pure $\omega \times \omega$ Leslie matrix associated with age-specific fertilities $m_j$
($j = 1, \dots, \omega$) in the top row and age-specific transition survivorships $s_j$
($j = 1, \dots, \omega - 1$) on the subdiagonal. -/
def pureLeslieMatrix (ω : ℕ) (m s : ℕ → ℝ) : Matrix (Fin ω) (Fin ω) ℝ :=
  Matrix.of fun i j ↦
    if i.val = 0 then m (j.val + 1) else if i.val = j.val + 1 then s (j.val + 1) else 0

theorem pureLeslieMatrix_def (ω : ℕ) (m s : ℕ → ℝ) :
    pureLeslieMatrix ω m s =
      Matrix.of fun i j ↦
        if i.val = 0 then m (j.val + 1) else if i.val = j.val + 1 then s (j.val + 1) else 0 := by
  rfl

@[simp, grind =]
theorem pureLeslieMatrix_apply (ω : ℕ) (m s : ℕ → ℝ) (i j : Fin ω) :
    pureLeslieMatrix ω m s i j =
      if i.val = 0 then m (j.val + 1) else if i.val = j.val + 1 then s (j.val + 1) else 0 := by rfl

/-- Top-row entries of `pureLeslieMatrix` record the age-class fertilities $m_{j+1}$. -/
theorem pureLeslieMatrix_top_row {ω : ℕ} (m s : ℕ → ℝ) {i j : Fin ω} (hi : i.val = 0) :
    pureLeslieMatrix ω m s i j = m (j.val + 1) := by simp [hi]

/-- Subdiagonal entries of `pureLeslieMatrix` record the transition survivorships $s_{j+1}$. -/
theorem pureLeslieMatrix_subdiag {ω : ℕ} (m s : ℕ → ℝ) {i j : Fin ω} (hi : i.val = j.val + 1) :
    pureLeslieMatrix ω m s i j = s (j.val + 1) := by simp [hi]

/-- Off-top-row and off-subdiagonal entries of `pureLeslieMatrix` vanish. -/
theorem pureLeslieMatrix_eq_zero_of_ne {ω : ℕ} (m s : ℕ → ℝ) {i j : Fin ω}
    (h0 : i.val ≠ 0) (hs : i.val ≠ j.val + 1) :
    pureLeslieMatrix ω m s i j = 0 := by simp [h0, hs]

/-- One discrete-time demographic evolution step $N \mapsto L N$ under a Leslie matrix $L$. -/
def leslieStep (ω : ℕ) (L : Matrix (Fin ω) (Fin ω) ℝ) (N : Fin ω → ℝ) : Fin ω → ℝ := L *ᵥ N

@[simp, grind =]
theorem leslieStep_def (ω : ℕ) (L : Matrix (Fin ω) (Fin ω) ℝ) (N : Fin ω → ℝ) :
    leslieStep ω L N = L *ᵥ N := by rfl

/-- The age-structured population vector $N_k = L^k N_0$ at discrete time step $k \in \mathbb{N}$
starting from initial population vector $N_0$. -/
def leslieTrajectory (ω : ℕ) (L : Matrix (Fin ω) (Fin ω) ℝ) (N₀ : Fin ω → ℝ) (k : ℕ) :
    Fin ω → ℝ := (L ^ k) *ᵥ N₀

theorem leslieTrajectory_def (ω : ℕ) (L : Matrix (Fin ω) (Fin ω) ℝ) (N₀ : Fin ω → ℝ) (k : ℕ) :
    leslieTrajectory ω L N₀ k = (L ^ k) *ᵥ N₀ := by rfl

@[simp, grind =]
theorem leslieTrajectory_zero (ω : ℕ) (L : Matrix (Fin ω) (Fin ω) ℝ) (N₀ : Fin ω → ℝ) :
    leslieTrajectory ω L N₀ 0 = N₀ := by simp [leslieTrajectory]

/-- The Leslie trajectory satisfies the demographic evolution recursion $N_{k+1} = L N_k$. -/
@[simp, grind =]
theorem leslieTrajectory_succ (ω : ℕ) (L : Matrix (Fin ω) (Fin ω) ℝ) (N₀ : Fin ω → ℝ) (k : ℕ) :
    leslieTrajectory ω L N₀ (k + 1) = L *ᵥ leslieTrajectory ω L N₀ k := by
  simp [leslieTrajectory, pow_succ', Matrix.mulVec_mulVec]

/-- Reformulation of the demographic evolution recursion in terms of `leslieStep`. -/
theorem leslieTrajectory_succ_eq_leslieStep (ω : ℕ) (L : Matrix (Fin ω) (Fin ω) ℝ)
    (N₀ : Fin ω → ℝ) (k : ℕ) :
    leslieTrajectory ω L N₀ (k + 1) = leslieStep ω L (leslieTrajectory ω L N₀ k) := by
  rw [leslieStep_def, leslieTrajectory_succ]

/-- Cumulative survivorship $l_j = \prod_{k=1}^{j-1} s_k$ from birth (age class $1$) to age class
$j$, with the convention $l_1 = 1$. -/
def cumSurvivorship (s : ℕ → ℝ) (j : ℕ) : ℝ := ∏ k ∈ Finset.Ico 1 j, s k

theorem cumSurvivorship_def (s : ℕ → ℝ) (j : ℕ) :
    cumSurvivorship s j = ∏ k ∈ Finset.Ico 1 j, s k := by rfl

@[simp, grind =]
theorem cumSurvivorship_one (s : ℕ → ℝ) : cumSurvivorship s 1 = 1 := by simp [cumSurvivorship]

/-- Multiplicative recursion $l_{j+1} = l_j s_j$ for cumulative survivorship at age class
$j \ge 1$. -/
theorem cumSurvivorship_succ (s : ℕ → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    cumSurvivorship s (j + 1) = cumSurvivorship s j * s j := by
  simp [cumSurvivorship, Finset.prod_Ico_succ_top hj]

/-- Cumulative survivorship is nonnegative whenever the transition survivorships $s_k$ are
nonnegative. -/
theorem cumSurvivorship_nonneg {s : ℕ → ℝ} {j : ℕ} (hs : ∀ k ∈ Finset.Ico 1 j, 0 ≤ s k) :
    0 ≤ cumSurvivorship s j :=
  Finset.prod_nonneg hs

/-- Cumulative survivorship is strictly positive whenever the transition survivorships $s_k$ are
strictly positive. -/
theorem cumSurvivorship_pos {s : ℕ → ℝ} {j : ℕ} (hs : ∀ k ∈ Finset.Ico 1 j, 0 < s k) :
    0 < cumSurvivorship s j :=
  Finset.prod_pos hs

/-- Cumulative survivorship satisfies $l_j \le 1$ whenever each transition survivorship lies in
$[0, 1]$. -/
theorem cumSurvivorship_le_one {s : ℕ → ℝ} {j : ℕ}
    (hs0 : ∀ k ∈ Finset.Ico 1 j, 0 ≤ s k) (hs1 : ∀ k ∈ Finset.Ico 1 j, s k ≤ 1) :
    cumSurvivorship s j ≤ 1 :=
  Finset.prod_le_one₀ hs0 hs1

/-- The Euler--Lotka function $F(\lambda) = \sum_{j=1}^\omega l_j m_j / \lambda^j$, whose unit-level
set $F(\lambda) = 1$ characterizes nonzero eigenvalues $\lambda$ of the pure Leslie matrix. -/
def eulerLotkaFun (ω : ℕ) (l m : ℕ → ℝ) (lam : ℝ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 ω, l j * m j / lam ^ j

theorem eulerLotkaFun_def (ω : ℕ) (l m : ℕ → ℝ) (lam : ℝ) :
    eulerLotkaFun ω l m lam = ∑ j ∈ Finset.Icc 1 ω, l j * m j / lam ^ j := by rfl

/-- The Euler--Lotka survivorship weight $\ell_j = l_j / \lambda^j$ at age class $j$
for growth factor $\lambda$. -/
def elWeight (l : ℕ → ℝ) (lam : ℝ) (j : ℕ) : ℝ := l j / lam ^ j

@[simp, grind =]
theorem elWeight_def (l : ℕ → ℝ) (lam : ℝ) (j : ℕ) : elWeight l lam j = l j / lam ^ j := by rfl

@[grind =]
theorem elWeight_one (l : ℕ → ℝ) (j : ℕ) : elWeight l 1 j = l j := by simp [elWeight]

/-- In terms of the Euler--Lotka survivorship weights $\ell_j = l_j / \lambda^j$, the
Euler--Lotka sum $\sum_{j=1}^\omega \ell_j m_j$ coincides with `eulerLotkaFun ω l m lam`. -/
theorem sum_elWeight_mul_eq_eulerLotkaFun (ω : ℕ) (l m : ℕ → ℝ) (lam : ℝ) :
    (∑ j ∈ Finset.Icc 1 ω, elWeight l lam j * m j) = eulerLotkaFun ω l m lam := by
  unfold elWeight eulerLotkaFun; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Candidate right eigenvector $v_i = \ell_{i+1} = l_{i+1} / \lambda^{i+1}$ of the pure
$\omega \times \omega$ Leslie matrix associated with transition survivorships $s$ and scalar
$\lambda$. -/
def eulerLotkaVec (ω : ℕ) (s : ℕ → ℝ) (lam : ℝ) (i : Fin ω) : ℝ :=
  elWeight (cumSurvivorship s) lam (i.val + 1)

theorem eulerLotkaVec_def (ω : ℕ) (s : ℕ → ℝ) (lam : ℝ) (i : Fin ω) :
    eulerLotkaVec ω s lam i = elWeight (cumSurvivorship s) lam (i.val + 1) := by rfl

private lemma mulVec_pureLeslieMatrix_zero {ω : ℕ} (m s : ℕ → ℝ) (v : Fin ω → ℝ)
    (hω : 1 ≤ ω) :
    (pureLeslieMatrix ω m s *ᵥ v) ⟨0, hω⟩ = ∑ j : Fin ω, m (j.val + 1) * v j := by
  simp [Matrix.mulVec, dotProduct, pureLeslieMatrix]

private lemma mulVec_pureLeslieMatrix_succ {ω : ℕ} (m s : ℕ → ℝ) (v : Fin ω → ℝ)
    {k : ℕ} (hk : k + 1 < ω) :
    (pureLeslieMatrix ω m s *ᵥ v) ⟨k + 1, hk⟩ = s (k + 1) * v ⟨k, by omega⟩ := by
  rw [Matrix.mulVec, dotProduct,
    Finset.sum_eq_single ⟨k, by omega⟩]
  · simp [pureLeslieMatrix]
  · intro j _ hj
    have hval : k ≠ j.val := fun h ↦ hj (Fin.ext h.symm)
    simp [pureLeslieMatrix, hval]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma sum_fin_eq_sum_Icc_succ (ω : ℕ) (f : ℕ → ℝ) :
    (∑ j : Fin ω, f (j.val + 1)) = ∑ k ∈ Finset.Icc 1 ω, f k := by
  refine Finset.sum_nbij (fun j : Fin ω ↦ j.val + 1) (fun j _ ↦ ?_)
    (fun j₁ _ j₂ _ h ↦ Fin.ext (by dsimp only at h; omega))
    (fun k hk ↦ ?_) (fun _ _ ↦ rfl)
  · rw [Finset.mem_Icc]; exact ⟨by omega, by omega⟩
  · rw [Finset.mem_coe, Finset.mem_Icc] at hk
    exact ⟨⟨k - 1, by omega⟩, Finset.mem_coe.mpr (Finset.mem_univ _), by dsimp only; omega⟩

/-- The Euler--Lotka survivorship vector `eulerLotkaVec ω s lam` is a right eigenvector of
`pureLeslieMatrix ω m s` with nonzero eigenvalue $\lambda$ if and only if $\lambda$ satisfies
the Euler--Lotka equation `eulerLotkaFun ω (cumSurvivorship s) m lam = 1`. -/
theorem mulVec_pureLeslieMatrix_eulerLotkaVec_iff {ω : ℕ} (hω : 1 ≤ ω) (m s : ℕ → ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    pureLeslieMatrix ω m s *ᵥ eulerLotkaVec ω s lam = lam • eulerLotkaVec ω s lam ↔
      eulerLotkaFun ω (cumSurvivorship s) m lam = 1 := by
  have hsub : ∀ {k : ℕ} (hk : k + 1 < ω),
      (pureLeslieMatrix ω m s *ᵥ eulerLotkaVec ω s lam) ⟨k + 1, hk⟩ =
        (lam • eulerLotkaVec ω s lam) ⟨k + 1, hk⟩ := by
    intro k hk
    rw [mulVec_pureLeslieMatrix_succ m s _ hk, Pi.smul_apply, smul_eq_mul,
      eulerLotkaVec_def, eulerLotkaVec_def, elWeight_def, elWeight_def]
    have hcs := cumSurvivorship_succ s (by omega : 1 ≤ k + 1)
    have hpow : lam ^ (k + 1 + 1) = lam ^ (k + 1) * lam := pow_succ lam (k + 1)
    have hlamk : lam ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hlam
    rw [hcs, hpow]; field_simp [hlam, hlamk]
  have htop_lhs : (pureLeslieMatrix ω m s *ᵥ eulerLotkaVec ω s lam) ⟨0, hω⟩ =
      eulerLotkaFun ω (cumSurvivorship s) m lam := by
    rw [mulVec_pureLeslieMatrix_zero m s _ hω, ← sum_elWeight_mul_eq_eulerLotkaFun,
      ← sum_fin_eq_sum_Icc_succ]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [eulerLotkaVec_def, mul_comm]
  have htop_rhs : (lam • eulerLotkaVec ω s lam) ⟨0, hω⟩ = 1 := by
    simp [eulerLotkaVec_def, elWeight_def, hlam]
  constructor
  · intro heig
    have h0 := congrFun heig ⟨0, hω⟩
    rwa [htop_lhs, htop_rhs] at h0
  · intro hEL
    ext ⟨i, hi⟩
    cases i with
    | zero => rw [htop_lhs, htop_rhs, hEL]
    | succ k => exact hsub hi

/-- For $\omega \ge 1$ and $\lambda \ne 0$, the pure Leslie matrix `pureLeslieMatrix ω m s` admits
a nonzero right eigenvector with eigenvalue $\lambda$ if and only if $\lambda$ satisfies the
Euler--Lotka characteristic equation `eulerLotkaFun ω (cumSurvivorship s) m lam = 1`. -/
theorem exists_ne_zero_mulVec_pureLeslieMatrix_iff {ω : ℕ} (hω : 1 ≤ ω) (m s : ℕ → ℝ)
    {lam : ℝ} (hlam : lam ≠ 0) :
    (∃ v : Fin ω → ℝ, v ≠ 0 ∧ pureLeslieMatrix ω m s *ᵥ v = lam • v) ↔
      eulerLotkaFun ω (cumSurvivorship s) m lam = 1 := by
  constructor
  · rintro ⟨v, hv_ne, hv_eig⟩
    have hprop : ∀ (n : ℕ) (hn : n < ω),
        v ⟨n, hn⟩ = (lam * v ⟨0, hω⟩) * eulerLotkaVec ω s lam ⟨n, hn⟩ := by
      intro n
      induction n with
      | zero =>
        intro hn
        simp only [eulerLotkaVec_def, elWeight_def, zero_add, cumSurvivorship_one, pow_one]
        field_simp [hlam]
      | succ k ih =>
        intro hk
        have hstep := congrFun hv_eig ⟨k + 1, hk⟩
        rw [mulVec_pureLeslieMatrix_succ m s v hk, Pi.smul_apply, smul_eq_mul,
          ih (by omega)] at hstep
        have hcs := cumSurvivorship_succ s (by omega : 1 ≤ k + 1)
        have hlamk : lam ^ (k + 1) ≠ 0 := pow_ne_zero (k + 1) hlam
        apply mul_left_cancel₀ hlam
        rw [← hstep, eulerLotkaVec_def, eulerLotkaVec_def, elWeight_def, elWeight_def,
          hcs, pow_succ lam (k + 1)]
        field_simp [hlam, hlamk]
    have hscale_ne : lam * v ⟨0, hω⟩ ≠ 0 := by
      intro h0
      apply hv_ne
      ext ⟨n, hn⟩
      simp [hprop n hn, h0]
    have hv_eq : v = (lam * v ⟨0, hω⟩) • eulerLotkaVec ω s lam := by
      ext ⟨n, hn⟩; exact hprop n hn
    rw [hv_eq, Matrix.mulVec_smul, smul_comm] at hv_eig
    have heig : pureLeslieMatrix ω m s *ᵥ eulerLotkaVec ω s lam = lam • eulerLotkaVec ω s lam :=
      smul_right_injective (Fin ω → ℝ) hscale_ne hv_eig
    exact (mulVec_pureLeslieMatrix_eulerLotkaVec_iff hω m s hlam).mp heig
  · intro hEL
    refine ⟨eulerLotkaVec ω s lam, ?_,
      (mulVec_pureLeslieMatrix_eulerLotkaVec_iff hω m s hlam).mpr hEL⟩
    intro hzero
    have h0 := congrFun hzero ⟨0, hω⟩
    simp [eulerLotkaVec_def, elWeight_def, hlam] at h0

/-! ### Section 2.2: Demographic net reproductive number and reproductive distributions -/

/-- The demographic net reproductive number $R_0^{\mathrm{dem}} = \sum_{j=1}^\omega l_j m_j$,
representing the expected lifetime replacement output of a newborn individual. -/
def netReprodNumber (ω : ℕ) (l m : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 ω, l j * m j

theorem netReprodNumber_def (ω : ℕ) (l m : ℕ → ℝ) :
    netReprodNumber ω l m = ∑ j ∈ Finset.Icc 1 ω, l j * m j := by rfl

/-- Evaluating the Euler--Lotka function at $\lambda = 1$ yields the demographic net reproductive
number $R_0^{\mathrm{dem}}$. -/
@[simp, grind =]
theorem eulerLotkaFun_one (ω : ℕ) (l m : ℕ → ℝ) :
    eulerLotkaFun ω l m 1 = netReprodNumber ω l m := by simp [eulerLotkaFun, netReprodNumber]

/-- Under nonnegative age-specific reproductive outputs $l_j m_j \ge 0$ with at least one positive
reproductive age class $l_{j_0} m_{j_0} > 0$, the Euler--Lotka function $F(\lambda)$ is strictly
decreasing on $(0, \infty)$. -/
theorem strictAntiOn_eulerLotkaFun {ω : ℕ} {l m : ℕ → ℝ}
    (h_nonneg : ∀ j ∈ Finset.Icc 1 ω, 0 ≤ l j * m j)
    (h_pos : ∃ j ∈ Finset.Icc 1 ω, 0 < l j * m j) :
    StrictAntiOn (eulerLotkaFun ω l m) (Set.Ioi 0) := by
  intro x hx y hy hxy
  have hx0 : 0 < x := hx
  unfold eulerLotkaFun
  refine Finset.sum_lt_sum (fun j hj ↦ ?_) ?_
  · exact div_le_div_of_nonneg_left (h_nonneg j hj) (pow_pos hx0 j)
      (pow_le_pow_left₀ (le_of_lt hx0) (le_of_lt hxy) j)
  · rcases h_pos with ⟨j₀, hj₀, hj₀_pos⟩
    have hj₀1 : j₀ ≠ 0 := by have := (Finset.mem_Icc.mp hj₀).1; omega
    exact ⟨j₀, hj₀, div_lt_div_of_pos_left hj₀_pos (pow_pos hx0 j₀)
      (pow_lt_pow_left₀ hxy (le_of_lt hx0) hj₀1)⟩

/-- Under nonnegative age-specific reproductive outputs $l_j m_j \ge 0$ with at least one positive
reproductive age class $l_{j_0} m_{j_0} > 0$, the Euler--Lotka equation $F(\lambda) = 1$ admits a
unique positive real root $\lambda > 0$. -/
theorem existsUnique_eulerLotka_pos {ω : ℕ} {l m : ℕ → ℝ}
    (h_nonneg : ∀ j ∈ Finset.Icc 1 ω, 0 ≤ l j * m j)
    (h_pos : ∃ j ∈ Finset.Icc 1 ω, 0 < l j * m j) :
    ∃! lam : ℝ, 0 < lam ∧ eulerLotkaFun ω l m lam = 1 := by
  rcases h_pos with ⟨j₀, hj₀, hj₀_pos⟩
  have hj₀1 : 1 ≤ j₀ := (Finset.mem_Icc.mp hj₀).1
  set a : ℝ := min (1 / 2) (l j₀ * m j₀ / 2)
  have ha_pos : 0 < a := lt_min (by norm_num) (half_pos hj₀_pos)
  have ha_le_one : a ≤ 1 := (min_le_left _ _).trans (by norm_num)
  have hFa : 1 ≤ eulerLotkaFun ω l m a := by
    have hpow : a ^ j₀ ≤ a := by
      have h1 := pow_le_pow_of_le_one ha_pos.le ha_le_one hj₀1
      simpa using h1
    have hterm : 2 ≤ l j₀ * m j₀ / a ^ j₀ := by
      rw [le_div_iff₀ (pow_pos ha_pos j₀)]
      have hmin : a ≤ l j₀ * m j₀ / 2 := min_le_right _ _
      linarith
    have hle : l j₀ * m j₀ / a ^ j₀ ≤ eulerLotkaFun ω l m a := by
      rw [eulerLotkaFun_def]
      exact Finset.single_le_sum (fun j hj ↦ div_nonneg (h_nonneg j hj) (pow_pos ha_pos j).le) hj₀
    linarith
  set b : ℝ := max 1 (netReprodNumber ω l m + 1)
  have hb_ge_one : 1 ≤ b := le_max_left _ _
  have hb_pos : 0 < b := lt_of_lt_of_le zero_lt_one hb_ge_one
  have hFb : eulerLotkaFun ω l m b ≤ 1 := by
    have hle : eulerLotkaFun ω l m b ≤ netReprodNumber ω l m / b := by
      rw [eulerLotkaFun_def, netReprodNumber_def, Finset.sum_div]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
      have hpow : b ≤ b ^ j := by
        simpa using pow_le_pow_right₀ hb_ge_one hj1
      exact div_le_div_of_nonneg_left (h_nonneg j hj) hb_pos hpow
    have hR0_nn : 0 ≤ netReprodNumber ω l m := Finset.sum_nonneg h_nonneg
    have hdiv_le : netReprodNumber ω l m / b ≤ 1 := by
      rw [div_le_one hb_pos]; linarith [le_max_right 1 (netReprodNumber ω l m + 1)]
    exact hle.trans hdiv_le
  have hab : a ≤ b := ha_le_one.trans hb_ge_one
  have hcont : ContinuousOn (eulerLotkaFun ω l m) (Set.Icc a b) := by
    rw [show eulerLotkaFun ω l m = fun x ↦ ∑ j ∈ Finset.Icc 1 ω, l j * m j / x ^ j from
      funext (eulerLotkaFun_def ω l m)]
    induction (Finset.Icc 1 ω) using Finset.cons_induction with
    | empty => simpa using continuousOn_const
    | cons j s hjs ih =>
      simp only [Finset.sum_cons]
      refine (continuousOn_const.div (continuousOn_pow j) ?_).add ih
      intro x hx; exact pow_ne_zero j (lt_of_lt_of_le ha_pos hx.1).ne'
  rcases intermediate_value_Icc' hab hcont ⟨hFb, hFa⟩ with ⟨lam, hlam_mem, hlam_eq⟩
  have hlam_pos : 0 < lam := lt_of_lt_of_le ha_pos hlam_mem.1
  refine ⟨lam, ⟨hlam_pos, hlam_eq⟩, ?_⟩
  rintro lam' ⟨hlam'_pos, hlam'_eq⟩
  exact (strictAntiOn_eulerLotkaFun h_nonneg ⟨j₀, hj₀, hj₀_pos⟩).injOn
    (Set.mem_Ioi.mpr hlam'_pos) (Set.mem_Ioi.mpr hlam_pos) (hlam'_eq.trans hlam_eq.symm)

/-- Demographic threshold correspondence above replacement: when $\lambda > 0$ satisfies the
Euler--Lotka equation $F(\lambda) = 1$, $R_0^{\mathrm{dem}} > 1$ holds if and only if
$\lambda > 1$. -/
theorem one_lt_netReprodNumber_iff_one_lt_lam {ω : ℕ} {l m : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hEL : eulerLotkaFun ω l m lam = 1)
    (h_nonneg : ∀ j ∈ Finset.Icc 1 ω, 0 ≤ l j * m j)
    (h_pos : ∃ j ∈ Finset.Icc 1 ω, 0 < l j * m j) :
    1 < netReprodNumber ω l m ↔ 1 < lam := by
  have hanti := strictAntiOn_eulerLotkaFun h_nonneg h_pos
  calc
    1 < netReprodNumber ω l m ↔ eulerLotkaFun ω l m lam < eulerLotkaFun ω l m 1 := by
      rw [hEL, eulerLotkaFun_one]
    _ ↔ 1 < lam := hanti.lt_iff_gt (Set.mem_Ioi.mpr hlam) (Set.mem_Ioi.mpr zero_lt_one)

/-- Demographic threshold correspondence at replacement: when $\lambda > 0$ satisfies the
Euler--Lotka equation $F(\lambda) = 1$, $R_0^{\mathrm{dem}} = 1$ holds if and only if
$\lambda = 1$. -/
theorem netReprodNumber_eq_one_iff_lam_eq_one {ω : ℕ} {l m : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hEL : eulerLotkaFun ω l m lam = 1)
    (h_nonneg : ∀ j ∈ Finset.Icc 1 ω, 0 ≤ l j * m j)
    (h_pos : ∃ j ∈ Finset.Icc 1 ω, 0 < l j * m j) :
    netReprodNumber ω l m = 1 ↔ lam = 1 := by
  have hanti := strictAntiOn_eulerLotkaFun h_nonneg h_pos
  calc
    netReprodNumber ω l m = 1 ↔ eulerLotkaFun ω l m 1 = eulerLotkaFun ω l m lam := by
      rw [hEL, eulerLotkaFun_one]
    _ ↔ 1 = lam := hanti.injOn.eq_iff (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hlam)
    _ ↔ lam = 1 := eq_comm

/-- Demographic threshold correspondence below replacement: when $\lambda > 0$ satisfies the
Euler--Lotka equation $F(\lambda) = 1$, $R_0^{\mathrm{dem}} < 1$ holds if and only if
$\lambda < 1$. -/
theorem netReprodNumber_lt_one_iff_lam_lt_one {ω : ℕ} {l m : ℕ → ℝ} {lam : ℝ}
    (hlam : 0 < lam) (hEL : eulerLotkaFun ω l m lam = 1)
    (h_nonneg : ∀ j ∈ Finset.Icc 1 ω, 0 ≤ l j * m j)
    (h_pos : ∃ j ∈ Finset.Icc 1 ω, 0 < l j * m j) :
    netReprodNumber ω l m < 1 ↔ lam < 1 := by
  have hanti := strictAntiOn_eulerLotkaFun h_nonneg h_pos
  calc
    netReprodNumber ω l m < 1 ↔ eulerLotkaFun ω l m 1 < eulerLotkaFun ω l m lam := by
      rw [hEL, eulerLotkaFun_one]
    _ ↔ lam < 1 := hanti.lt_iff_gt (Set.mem_Ioi.mpr zero_lt_one) (Set.mem_Ioi.mpr hlam)

/-- The reproductive mass $p_j = \ell_j m_j$ at age class $j$ associated with an Euler--Lotka
survivorship sequence $\ell$ and fertility schedule $m$. -/
def reprodMass (ell m : ℕ → ℝ) (j : ℕ) : ℝ := ell j * m j

@[simp, grind =]
theorem reprodMass_def (ell m : ℕ → ℝ) (j : ℕ) : reprodMass ell m j = ell j * m j := by rfl

/-- Growth-adjusted reproductive mass $p_j = l_j m_j / \lambda^j$ expressed via `elWeight`. -/
@[grind =]
theorem reprodMass_elWeight (l m : ℕ → ℝ) (lam : ℝ) (j : ℕ) :
    reprodMass (elWeight l lam) m j = l j * m j / lam ^ j := by
  simp [reprodMass, elWeight, div_mul_eq_mul_div]

/-- When fertility $m_j$ vanishes outside the reproductive interval $[A, D] \subseteq [1, \omega]$,
the total reproductive mass over $[1, \omega]$ equals the sum restricted to $[A, D]$. -/
theorem sum_reprodMass_eq_sum_Icc {ω A D : ℕ} {ell m : ℕ → ℝ}
    (hA : 1 ≤ A) (hD : D ≤ ω) (hm : ∀ j, (j < A ∨ D < j) → m j = 0) :
    (∑ j ∈ Finset.Icc 1 ω, reprodMass ell m j) = ∑ j ∈ Finset.Icc A D, reprodMass ell m j := by
  symm
  refine Finset.sum_subset (Finset.Icc_subset_Icc hA hD) fun j _ hjAD ↦ ?_
  rw [Finset.mem_Icc, not_and_or] at hjAD
  simp [reprodMass, hm j (hjAD.imp lt_of_not_ge lt_of_not_ge)]

/-- The total survivorship mass $S = \sum_{j=A}^D \ell_j$ across a reproductive interval
$[A, D]$. -/
def survMass (ell : ℕ → ℝ) (A D : ℕ) : ℝ := ∑ j ∈ Finset.Icc A D, ell j

theorem survMass_def (ell : ℕ → ℝ) (A D : ℕ) :
    survMass ell A D = ∑ j ∈ Finset.Icc A D, ell j := by rfl

/-- Under constant fertility $m_j = f \ne 0$ on $[A, D]$ and $m_j = 0$ outside $[A, D]$, the
Euler--Lotka normalization $\sum_{j=1}^\omega \ell_j m_j = 1$ implies $S = 1 / f$ and
$p_j = \ell_j / S$ for all $j \in [A, D]$. -/
theorem survMass_eq_inv_of_const_fertility {ω A D : ℕ} {ell m : ℕ → ℝ} {f : ℝ}
    (hf : f ≠ 0) (hA : 1 ≤ A) (hD : D ≤ ω)
    (hm_in : ∀ j ∈ Finset.Icc A D, m j = f) (hm_out : ∀ j, (j < A ∨ D < j) → m j = 0)
    (hEL : ∑ j ∈ Finset.Icc 1 ω, ell j * m j = 1) :
    survMass ell A D = 1 / f ∧
      ∀ j ∈ Finset.Icc A D, reprodMass ell m j = ell j / survMass ell A D := by
  have hsum : (∑ j ∈ Finset.Icc A D, ell j * m j) = 1 := by
    have hrep := sum_reprodMass_eq_sum_Icc (ell := ell) hA hD hm_out
    simp only [reprodMass_def] at hrep; rw [← hrep, hEL]
  have hSf : survMass ell A D * f = 1 := by
    rw [survMass, Finset.sum_mul, ← hsum]
    exact Finset.sum_congr rfl fun j hj ↦ by rw [hm_in j hj]
  have hS : survMass ell A D = 1 / f := eq_div_of_mul_eq hf hSf
  refine ⟨hS, fun j hj ↦ ?_⟩
  rw [reprodMass, hm_in j hj, hS, one_div, div_inv_eq_mul]

/-- The constant-fertility reproductive distribution $p_j = \ell_j / S$ supported on the
reproductive interval $[A, D]$. -/
def intervalReprodDist (ell : ℕ → ℝ) (A D j : ℕ) : ℝ :=
  if j ∈ Finset.Icc A D then ell j / survMass ell A D else 0

theorem intervalReprodDist_def (ell : ℕ → ℝ) (A D j : ℕ) :
    intervalReprodDist ell A D j = if j ∈ Finset.Icc A D then ell j / survMass ell A D else 0 := by
  rfl

@[simp, grind =]
theorem intervalReprodDist_of_mem (ell : ℕ → ℝ) {A D j : ℕ} (hj : j ∈ Finset.Icc A D) :
    intervalReprodDist ell A D j = ell j / survMass ell A D := by simp [intervalReprodDist, hj]

@[simp, grind =]
theorem intervalReprodDist_of_notMem (ell : ℕ → ℝ) {A D j : ℕ} (hj : j ∉ Finset.Icc A D) :
    intervalReprodDist ell A D j = 0 := by simp [intervalReprodDist, hj]

/-- The constant-fertility reproductive masses $p_j = \ell_j / S$ sum to $1$ on $[A, D]$ whenever
$S \ne 0$. -/
theorem sum_intervalReprodDist {ell : ℕ → ℝ} {A D : ℕ} (hS : survMass ell A D ≠ 0) :
    (∑ j ∈ Finset.Icc A D, intervalReprodDist ell A D j) = 1 := by
  have hcongr : (∑ j ∈ Finset.Icc A D, intervalReprodDist ell A D j) =
      (∑ j ∈ Finset.Icc A D, ell j) / survMass ell A D := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun j hj ↦ intervalReprodDist_of_mem ell hj
  rw [hcongr, ← survMass_def, div_self hS]

/-- The first temporal moment $M = \sum_{j=A}^D j \ell_j$ of the Euler--Lotka survivorship weights
on $[A, D]$. -/
def firstMoment (ell : ℕ → ℝ) (A D : ℕ) : ℝ := ∑ j ∈ Finset.Icc A D, (j : ℝ) * ell j

theorem firstMoment_def (ell : ℕ → ℝ) (A D : ℕ) :
    firstMoment ell A D = ∑ j ∈ Finset.Icc A D, (j : ℝ) * ell j := by rfl

/-- The generation time $T = \sum_{j=1}^\omega j p_j$ of a reproductive distribution $p$ across
age classes $1, \dots, \omega$. -/
def genTime (ω : ℕ) (p : ℕ → ℝ) : ℝ := ∑ j ∈ Finset.Icc 1 ω, (j : ℝ) * p j

theorem genTime_def (ω : ℕ) (p : ℕ → ℝ) :
    genTime ω p = ∑ j ∈ Finset.Icc 1 ω, (j : ℝ) * p j := by rfl

/-- The generation time $T = M / S$ under constant fertility on the reproductive interval
$[A, D]$. -/
def intervalGenTime (ell : ℕ → ℝ) (A D : ℕ) : ℝ := firstMoment ell A D / survMass ell A D

theorem intervalGenTime_def (ell : ℕ → ℝ) (A D : ℕ) :
    intervalGenTime ell A D = firstMoment ell A D / survMass ell A D := by rfl

/-- Under constant fertility on $[A, D]$, the weighted mean reproductive age
$\sum_{j=A}^D j (\ell_j / S)$ equals $T = M / S$. -/
theorem sum_mul_intervalReprodDist (ell : ℕ → ℝ) (A D : ℕ) :
    (∑ j ∈ Finset.Icc A D, (j : ℝ) * (ell j / survMass ell A D)) = intervalGenTime ell A D := by
  unfold intervalGenTime firstMoment; rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- The full generation time of `intervalReprodDist` over $[1, \omega]$ coincides with
`intervalGenTime` whenever $[A, D] \subseteq [1, \omega]$. -/
theorem genTime_intervalReprodDist {ω A D : ℕ} (ell : ℕ → ℝ) (hA : 1 ≤ A) (hD : D ≤ ω) :
    genTime ω (intervalReprodDist ell A D) = intervalGenTime ell A D := by
  rw [genTime, ← sum_mul_intervalReprodDist]
  have hsub : (∑ j ∈ Finset.Icc 1 ω, (j : ℝ) * intervalReprodDist ell A D j) =
      ∑ j ∈ Finset.Icc A D, (j : ℝ) * intervalReprodDist ell A D j := by
    symm
    exact Finset.sum_subset (Finset.Icc_subset_Icc hA hD) fun j _ hjAD ↦ by simp [hjAD]
  rw [hsub]; exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]

/-- The logarithmic survivorship dispersion $C = -\sum_{j=A}^D \ell_j \log \ell_j$ on $[A, D]$. -/
def logDispersion (ell : ℕ → ℝ) (A D : ℕ) : ℝ := -∑ j ∈ Finset.Icc A D, ell j * Real.log (ell j)

theorem logDispersion_def (ell : ℕ → ℝ) (A D : ℕ) :
    logDispersion ell A D = -∑ j ∈ Finset.Icc A D, ell j * Real.log (ell j) := by rfl

/-- The Shannon entropy $\Psi = -\sum_{j=1}^\omega p_j \log p_j$ of a reproductive distribution $p$
across age classes $1, \dots, \omega$. -/
def shannonEntropy (ω : ℕ) (p : ℕ → ℝ) : ℝ := -∑ j ∈ Finset.Icc 1 ω, p j * Real.log (p j)

theorem shannonEntropy_def (ω : ℕ) (p : ℕ → ℝ) :
    shannonEntropy ω p = -∑ j ∈ Finset.Icc 1 ω, p j * Real.log (p j) := by rfl

/-- The Shannon entropy $\Psi = -\sum_{j=A}^D (\ell_j / S) \log (\ell_j / S)$ of the
constant-fertility reproductive distribution on $[A, D]$. -/
def intervalShannonEntropy (ell : ℕ → ℝ) (A D : ℕ) : ℝ :=
  -∑ j ∈ Finset.Icc A D, (ell j / survMass ell A D) * Real.log (ell j / survMass ell A D)

theorem intervalShannonEntropy_def (ell : ℕ → ℝ) (A D : ℕ) :
    intervalShannonEntropy ell A D =
      -∑ j ∈ Finset.Icc A D, (ell j / survMass ell A D) * Real.log (ell j / survMass ell A D) := by
  rfl

/-- The full Shannon entropy of `intervalReprodDist` over $[1, \omega]$ coincides with
`intervalShannonEntropy` whenever $[A, D] \subseteq [1, \omega]$. -/
theorem shannonEntropy_intervalReprodDist {ω A D : ℕ} (ell : ℕ → ℝ) (hA : 1 ≤ A) (hD : D ≤ ω) :
    shannonEntropy ω (intervalReprodDist ell A D) = intervalShannonEntropy ell A D := by
  rw [shannonEntropy, intervalShannonEntropy, neg_inj]
  have hsub : (∑ j ∈ Finset.Icc 1 ω,
      intervalReprodDist ell A D j * Real.log (intervalReprodDist ell A D j)) =
      ∑ j ∈ Finset.Icc A D,
        intervalReprodDist ell A D j * Real.log (intervalReprodDist ell A D j) := by
    symm
    exact Finset.sum_subset (Finset.Icc_subset_Icc hA hD) fun j _ hjAD ↦ by simp [hjAD]
  rw [hsub]; exact Finset.sum_congr rfl fun j hj ↦ by simp [hj]

/-- Demetrius's evolutionary entropy $H = \Psi / T = (-\sum_{j=1}^\omega p_j \log p_j) / T$ of a
reproductive distribution $p$. -/
def evolEntropy (ω : ℕ) (p : ℕ → ℝ) : ℝ := shannonEntropy ω p / genTime ω p

theorem evolEntropy_def (ω : ℕ) (p : ℕ → ℝ) :
    evolEntropy ω p = shannonEntropy ω p / genTime ω p := by rfl

/-- The constant-fertility evolutionary entropy functional $H = (S \log S + C) / M$ on a
reproductive interval $[A, D]$. -/
def intervalEvolEntropy (ell : ℕ → ℝ) (A D : ℕ) : ℝ :=
  (survMass ell A D * Real.log (survMass ell A D) + logDispersion ell A D) / firstMoment ell A D

theorem intervalEvolEntropy_def (ell : ℕ → ℝ) (A D : ℕ) :
    intervalEvolEntropy ell A D =
      (survMass ell A D * Real.log (survMass ell A D) + logDispersion ell A D) /
        firstMoment ell A D := by rfl

/-- Decomposition of the constant-fertility Shannon entropy on $[A, D]$:
$\Psi = \log S + C / S$ whenever $S > 0$. -/
theorem intervalShannonEntropy_eq {ell : ℕ → ℝ} {A D : ℕ} (hS : 0 < survMass ell A D) :
    intervalShannonEntropy ell A D =
      Real.log (survMass ell A D) + logDispersion ell A D / survMass ell A D := by
  have hSne : survMass ell A D ≠ 0 := ne_of_gt hS
  have hterm : ∀ j ∈ Finset.Icc A D,
      (ell j / survMass ell A D) * Real.log (ell j / survMass ell A D) =
        (ell j * Real.log (ell j)) / survMass ell A D -
          (ell j / survMass ell A D) * Real.log (survMass ell A D) := by
    intro j _
    by_cases h0 : ell j = 0
    · simp [h0]
    · rw [Real.log_div h0 hSne]; ring
  rw [intervalShannonEntropy, Finset.sum_congr rfl hterm, Finset.sum_sub_distrib,
    ← Finset.sum_div, ← Finset.sum_mul, ← Finset.sum_div,
    show (∑ i ∈ Finset.Icc A D, ell i) = survMass ell A D from rfl, div_self hSne,
    one_mul, logDispersion]
  ring

/-- Equivalence between Demetrius's ratio $\Psi / T$ and the closed-form functional
$H = (S \log S + C) / M$ under constant fertility on $[A, D]$ whenever $S > 0$. -/
theorem intervalShannonEntropy_div_intervalGenTime_eq {ell : ℕ → ℝ} {A D : ℕ}
    (hS : 0 < survMass ell A D) :
    intervalShannonEntropy ell A D / intervalGenTime ell A D = intervalEvolEntropy ell A D := by
  have hSne : survMass ell A D ≠ 0 := ne_of_gt hS
  rw [intervalShannonEntropy_eq hS, intervalGenTime, intervalEvolEntropy]
  have hnum : Real.log (survMass ell A D) + logDispersion ell A D / survMass ell A D =
      (survMass ell A D * Real.log (survMass ell A D) + logDispersion ell A D) /
        survMass ell A D := by rw [add_div, mul_div_cancel_left₀ _ hSne]
  rw [hnum, div_div_div_cancel_right₀ hSne]

/-- Under constant fertility on $[A, D] \subseteq [1, \omega]$ with $S > 0$, Demetrius's
evolutionary entropy `evolEntropy ω (intervalReprodDist ell A D)` equals `intervalEvolEntropy`. -/
theorem evolEntropy_intervalReprodDist {ω A D : ℕ} {ell : ℕ → ℝ}
    (hA : 1 ≤ A) (hD : D ≤ ω) (hS : 0 < survMass ell A D) :
    evolEntropy ω (intervalReprodDist ell A D) = intervalEvolEntropy ell A D := by
  rw [evolEntropy_def, shannonEntropy_intervalReprodDist ell hA hD,
    genTime_intervalReprodDist ell hA hD, intervalShannonEntropy_div_intervalGenTime_eq hS]

/-- Dominant eigenvalue property: when $l_j m_j \ge 0$ with at least one positive reproductive age
class and $\lambda_0 > 0$ is the unique positive root of the Euler--Lotka equation $F(\lambda_0) =
1$,
every real eigenvalue $\mu$ of the pure Leslie matrix satisfies $|\mu| \le \lambda_0$. -/
theorem abs_le_of_mulVec_pureLeslieMatrix_eq {ω : ℕ} (hω : 1 ≤ ω) {m s : ℕ → ℝ} {lam₀ μ : ℝ}
    (hlam₀ : 0 < lam₀)
    (h_nonneg : ∀ j ∈ Finset.Icc 1 ω, 0 ≤ cumSurvivorship s j * m j)
    (h_pos : ∃ j ∈ Finset.Icc 1 ω, 0 < cumSurvivorship s j * m j)
    (hEL₀ : eulerLotkaFun ω (cumSurvivorship s) m lam₀ = 1)
    (heig : ∃ v : Fin ω → ℝ, v ≠ 0 ∧ pureLeslieMatrix ω m s *ᵥ v = μ • v) :
    |μ| ≤ lam₀ := by
  by_cases hμ0 : μ = 0
  · simp [hμ0, le_of_lt hlam₀]
  · have hELμ : eulerLotkaFun ω (cumSurvivorship s) m μ = 1 :=
      (exists_ne_zero_mulVec_pureLeslieMatrix_iff hω m s hμ0).mp heig
    have hle_abs : eulerLotkaFun ω (cumSurvivorship s) m lam₀ ≤
        eulerLotkaFun ω (cumSurvivorship s) m |μ| := by
      rw [hEL₀, ← hELμ, eulerLotkaFun_def, eulerLotkaFun_def]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hterm_le : cumSurvivorship s j * m j / μ ^ j ≤
          |cumSurvivorship s j * m j / μ ^ j| := le_abs_self _
      rwa [abs_div, abs_of_nonneg (h_nonneg j hj), abs_pow] at hterm_le
    have hanti := strictAntiOn_eulerLotkaFun h_nonneg h_pos
    exact not_lt.mp fun hgt ↦
      not_lt.mpr hle_abs (hanti (Set.mem_Ioi.mpr hlam₀) (Set.mem_Ioi.mpr (abs_pos.mpr hμ0)) hgt)

end

end Papers.arxiv_2606_22001
