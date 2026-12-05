module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yunus Alp Biyikoglu, R. Srikant,
   "Non-Ergodic Markovian Mirror Descent with Unbounded Noise", arXiv:2610.34433,
   https://arxiv.org/abs/2610.34433. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_34433.FinitePoisson
public import PaperLib.LinearAlgebra.Matrix.NonnegCyclic
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.CyclicDecomposition

import Papers.arxiv_2610_34433.Convergence

/-!
# Periodic Markov Chains, Cyclic Block Poisson Equations, and Deviation Bounds

Formalizes Section 5.2 (Definition, Lemma 5.2.1, cyclic blocks `P_r` and `Q_r`, one-step and
`d`-step Poisson equations, Lemma 5.2.2, Theorem 5.2.3), Appendix B (Lemma 5.2.2), Section 5.3
periodic deviation-matrix bound, and a concrete period-2
known-horizon MMD witness of `arXiv:2610.34433` under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2610_34433

open MeasureTheory ProbabilityTheory Filter TauCeti.Probability
open scoped BigOperators Matrix Matrix.Norms.Operator ENNReal NNReal Topology

/-- File-local `Fintype` instance on each cyclic class `(unichainKernel hP).cyclicClass x₀ r`. -/
noncomputable local instance instFintypeUnichainCyclicClass {S : Type*} [Fintype S]
    [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S] {P : Matrix S S ℝ}
    (hP : P.IsUnichain) (x₀ : S) (r : ℕ) :
    Fintype ((unichainKernel hP).cyclicClass x₀ r) :=
  Fintype.ofFinite _

/-! ### Section 5.2 Definition: Periodicity Bridge and Irreducibility -/

section PeriodicityDefs
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Bridge identifying `(unichainKernel hP).period x₀` with `P.matrixPeriod`. -/
theorem unichainKernel_period_eq_matrixPeriod [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x₀ : S) :
    (unichainKernel (hIrr.isUnichain hStoch)).period x₀ = P.matrixPeriod := by
  have hset : (unichainKernel (hIrr.isUnichain hStoch)).returnLengths x₀ =
      {k : ℕ | 1 ≤ k ∧ 0 < (P ^ k) x₀ x₀} := by
    ext k; simp [Kernel.mem_returnLengths, unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos,
      Nat.one_le_iff_ne_zero, Nat.pos_iff_ne_zero]
  rw [Matrix.matrixPeriod_eq_statePeriod hIrr x₀, Matrix.statePeriod_def, ← hset,
    ← Kernel.period_def]

theorem isIrreducible_unichainKernel [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) :
    Kernel.IsIrreducible Measure.count (unichainKernel (hIrr.isUnichain hStoch)) := by
  rw [Kernel.isIrreducible_count_iff_forall_reaches]; intro x y
  obtain ⟨k, _, hk⟩ := hIrr.hasAccess x y; rw [Kernel.reaches_def]
  exact ⟨k, by rw [unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos]; exact hk⟩
end PeriodicityDefs

/-! ### Lemma 5.2.1 (Norris Thm. 1.8.4) and Cyclic Partition -/

section CyclicClasses
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma exists_mem_cyclicClass_fin [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ y : S) : ∃ r : Fin d, y ∈ (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1 := by
  have _ := isIrreducible_unichainKernel hStoch hIrr
  obtain ⟨r, hr, hy⟩ :=
    Kernel.exists_mem_cyclicClass (κ := unichainKernel (hIrr.isUnichain hStoch)) x₀ y
  rw [unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀, hd] at hr
  exact ⟨⟨r, hr⟩, hy⟩

private lemma pow_eq_zero_of_notMem_cyclicClass [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x₀ : S) {i j : S} {r n : ℕ}
    (hi : i ∈ (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r)
    (hj : j ∉ (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ (r + n)) :
    (P ^ n) i j = 0 :=
  le_antisymm (not_lt.mp fun hp ↦ hj (Kernel.mem_cyclicClass_of_pos_pow hi (by
    rw [unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos]; exact hp)))
    ((hStoch.pow n).nonneg i j)

private lemma pow_eq_zero_of_notMem_cyclicClass_left [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) {i j : S} {r n : ℕ}
    (hi : i ∉ (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r)
    (hj : j ∈ (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ (r + n)) :
    (P ^ n) i j = 0 := by
  have _ := isIrreducible_unichainKernel hStoch hIrr
  refine le_antisymm (not_lt.mp fun hpos ↦ ?_) ((hStoch.pow n).nonneg i j)
  obtain ⟨s, his⟩ := exists_mem_cyclicClass_fin hStoch hIrr hd x₀ i
  have hper : (unichainKernel (hIrr.isUnichain hStoch)).period x₀ = d :=
    (unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀).trans hd
  by_cases hmod : (s.1 + n) % d = (r + n) % d
  · have hs_mod : s.1 % (unichainKernel (hIrr.isUnichain hStoch)).period x₀ =
        r % (unichainKernel (hIrr.isUnichain hStoch)).period x₀ := by
      rw [hper]; exact Nat.ModEq.add_right_cancel' n hmod
    exact hi ((Kernel.cyclicClass_eq_of_mod_eq _ x₀ hs_mod) ▸ his)
  · have hmod' : (s.1 + n) % (unichainKernel (hIrr.isUnichain hStoch)).period x₀ ≠
        (r + n) % (unichainKernel (hIrr.isUnichain hStoch)).period x₀ := by rwa [hper]
    exact Set.disjoint_left.mp (Kernel.disjoint_cyclicClass hmod')
      (Kernel.mem_cyclicClass_of_pos_pow his
        (by rw [unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos]; exact hpos)) hj

/-- **Lemma 5.2.1 (Theorem 1.8.4 of Norris, lines 393–397)**: An irreducible stochastic matrix
with period `d` admits a cyclic partition `C_0, ..., C_{d-1}` of `S`. -/
theorem exists_cyclicPartition_of_isIrreducible [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d) :
    ∃ C : Fin d → Set S, (⋃ r : Fin d, C r) = Set.univ ∧
      Pairwise (fun r s : Fin d ↦ Disjoint (C r) (C s)) ∧ (∀ r : Fin d, (C r).Nonempty) ∧
      (∀ {n : ℕ} {i j : S}, 0 < (P ^ n) i j →
        ∃ r : Fin d, i ∈ C r ∧
          j ∈ C (r + ⟨n % d, Nat.mod_lt n (hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr)⟩))
      ∧ (∀ (r : Fin d) {i j : S}, i ∈ C r → j ∈ C r → ∀ᶠ n in atTop, 0 < (P ^ (n * d)) i j) := by
  obtain ⟨x₀⟩ := ‹Nonempty S›
  have _ := isIrreducible_unichainKernel hStoch hIrr
  have hd_pos : 0 < d := hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr
  have hper : (unichainKernel (hIrr.isUnichain hStoch)).period x₀ = d :=
    (unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀).trans hd
  refine ⟨fun r ↦ (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1,
    by ext y; simpa using exists_mem_cyclicClass_fin hStoch hIrr hd x₀ y,
    fun r s hrs ↦ Kernel.disjoint_cyclicClass (by
      rwa [hper, Nat.mod_eq_of_lt r.isLt, Nat.mod_eq_of_lt s.isLt, Fin.val_ne_iff]),
    fun r ↦ Kernel.cyclicClass_nonempty (κ := unichainKernel (hIrr.isUnichain hStoch)) x₀ r.1,
    fun {n i j} hij ↦ ?_, fun r _ _ hi hj ↦ ?_⟩
  · obtain ⟨r, hir⟩ := exists_mem_cyclicClass_fin hStoch hIrr hd x₀ i
    refine ⟨r, hir, ?_⟩
    have hj := Kernel.mem_cyclicClass_of_pos_pow hir
      (by rw [unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos]; exact hij)
    rwa [Kernel.cyclicClass_eq_of_mod_eq (unichainKernel (hIrr.isUnichain hStoch)) x₀
      (i := r.1 + n) (j := (r + ⟨n % d, Nat.mod_lt n hd_pos⟩).1)
      (by rw [hper, Fin.val_add]; simp [Nat.add_mod])] at hj
  · have hev := Kernel.eventually_pos_pow_period_mul_apply_singleton_of_mem hi hj
    rw [hper] at hev
    filter_upwards [hev] with n hn
    rw [mul_comm n d]; rwa [unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos] at hn

private lemma sum_eq_sum_cyclicClass [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (f : S → ℝ) : ∑ y : S, f y =
      ∑ r : Fin d, ∑ i : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1, f i.1 := by
  classical
  have _ := isIrreducible_unichainKernel hStoch hIrr
  have hper : (unichainKernel (hIrr.isUnichain hStoch)).period x₀ = d :=
    (unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀).trans hd
  let C (r : Fin d) := (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1
  let s (r : Fin d) : Finset S := Finset.univ.filter (· ∈ C r)
  have hbi : Finset.univ.biUnion s = Finset.univ := by
    ext y; simpa [s, C] using exists_mem_cyclicClass_fin hStoch hIrr hd x₀ y
  have hdisj : Set.PairwiseDisjoint ↑(Finset.univ : Finset (Fin d)) s := fun a _ b _ hab ↦
    Finset.disjoint_filter.mpr fun y _ ha hb ↦ Set.disjoint_left.mp (Kernel.disjoint_cyclicClass
      (by rwa [hper, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt, Fin.val_ne_iff])) ha hb
  rw [← hbi, Finset.sum_biUnion hdisj]
  exact Finset.sum_congr rfl fun r _ ↦ (Finset.sum_subtype (s r) (fun _ ↦ by simp [s, C]) f).trans
    (Fintype.sum_equiv (Equiv.refl (C r)) _ _ fun _ ↦ rfl)

private lemma sum_eq_sum_cyclicClass_nat {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (m : ℕ)
    (g : S → ℝ) (hg : ∀ y : S, y ∉ (unichainKernel hP).cyclicClass x₀ m → g y = 0) :
    ∑ y : S, g y = ∑ i : (unichainKernel hP).cyclicClass x₀ m, g i.1 := by
  classical
  calc ∑ y : S, g y
      = ∑ y : S, if y ∈ (unichainKernel hP).cyclicClass x₀ m then g y else 0 :=
        Finset.sum_congr rfl fun y _ ↦ by split_ifs with hy; exacts [rfl, hg y hy]
    _ = ∑ y ∈ Finset.univ.filter (· ∈ (unichainKernel hP).cyclicClass x₀ m), g y :=
        (Finset.sum_filter _ _).symm
    _ = ∑ i : (unichainKernel hP).cyclicClass x₀ m, g i.1 :=
        (Finset.sum_subtype _ (fun _ ↦ by simp) g).trans
          (Fintype.sum_equiv (Equiv.refl _) _ _ fun _ ↦ rfl)
end CyclicClasses

/-! ### Cyclic Block Matrices `P_r`, `Q_r` and Block Poisson Equations -/

section CyclicBlocks
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

/-- One-step cyclic transition block `P_r : Matrix (C_r) (C_{r+1}) ℝ`. -/
def cyclicStepMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (d : ℕ) [NeZero d]
    (r : Fin d) :
    Matrix ((unichainKernel hP).cyclicClass x₀ r.1)
      ((unichainKernel hP).cyclicClass x₀ (r + 1).1) ℝ :=
  Matrix.of fun i j ↦ P i.1 j.1

theorem cyclicStepMatrix_def {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (d : ℕ) [NeZero d]
    (r : Fin d) :
    cyclicStepMatrix hP x₀ d r = Matrix.of fun i j ↦ P i.1 j.1 := by rfl

@[simp] theorem cyclicStepMatrix_apply {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (d : ℕ)
    [NeZero d] (r : Fin d) (i : (unichainKernel hP).cyclicClass x₀ r.1)
    (j : (unichainKernel hP).cyclicClass x₀ (r + 1).1) :
    cyclicStepMatrix hP x₀ d r i j = P i.1 j.1 := by rfl

/-- `d`-step diagonal block `Q_r : Matrix (C_r) (C_r) ℝ` (`Q_r i j = (P ^ d) i.1 j.1`). -/
def cyclicReturnMatrix {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (d : ℕ) (r : Fin d) :
    Matrix ((unichainKernel hP).cyclicClass x₀ r.1)
      ((unichainKernel hP).cyclicClass x₀ r.1) ℝ :=
  Matrix.of fun i j ↦ (P ^ d) i.1 j.1

theorem cyclicReturnMatrix_def {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (d : ℕ)
    (r : Fin d) :
    cyclicReturnMatrix hP x₀ d r = Matrix.of fun i j ↦ (P ^ d) i.1 j.1 := by rfl

@[simp] theorem cyclicReturnMatrix_apply {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (d : ℕ)
    (r : Fin d) (i j : (unichainKernel hP).cyclicClass x₀ r.1) :
    cyclicReturnMatrix hP x₀ d r i j = (P ^ d) i.1 j.1 := by rfl

/-- Rectangular `l`-step cyclic transition product `P_r P_{r+1} ⋯ P_{r+l-1}`. -/
noncomputable def cyclicStepProd {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (r : ℕ) :
    (l : ℕ) → Matrix ((unichainKernel hP).cyclicClass x₀ r)
      ((unichainKernel hP).cyclicClass x₀ (r + l)) ℝ
  | 0 => 1
  | l + 1 => cyclicStepProd hP x₀ r l * Matrix.of fun
      (i : (unichainKernel hP).cyclicClass x₀ (r + l))
      (j : (unichainKernel hP).cyclicClass x₀ (r + (l + 1))) ↦ P i.1 j.1

@[simp] theorem cyclicStepProd_zero {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (r : ℕ) :
    cyclicStepProd hP x₀ r 0 = 1 := by rfl

/-- Cyclic block decomposition of `P` (`\label{periodic P}`, eqs. 405–415). -/
theorem matrix_apply_eq_zero_of_notMem_succ [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x₀ : S) (r : ℕ) {i j : S}
    (hi : i ∈ (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r)
    (hj : j ∉ (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ (r + 1)) :
    P i j = 0 := by
  simpa only [pow_one] using pow_eq_zero_of_notMem_cyclicClass hStoch hIrr x₀ hi hj

private lemma cyclicClass_succ_eq [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    [NeZero d] (x₀ : S) (r : Fin d) :
    (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ (r + 1).1 =
      (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ (r.1 + 1) := by
  have hper : (unichainKernel (hIrr.isUnichain hStoch)).period x₀ = d :=
    (unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀).trans hd
  exact Kernel.cyclicClass_eq_of_mod_eq (unichainKernel (hIrr.isUnichain hStoch)) x₀
    (i := (r + 1).1) (j := r.1 + 1) (by rw [hper]; simp [Fin.val_add, Nat.add_mod])

theorem cyclicClass_add_period_eq [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : ℕ) :
    (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ (r + d) =
      (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r := by
  have hper : (unichainKernel (hIrr.isUnichain hStoch)).period x₀ = d :=
    (unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀).trans hd
  rw [← hper, Kernel.cyclicClass_add_period]

/-- Each one-step cyclic block `P_r` is row-stochastic (line 417). -/
theorem cyclicStepMatrix_isStochasticMatrix [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    [NeZero d] (x₀ : S) (r : Fin d) :
    IsStochasticMatrix (cyclicStepMatrix (hIrr.isUnichain hStoch) x₀ d r) := by
  refine ⟨fun i j ↦ hStoch.nonneg i.1 j.1, fun i ↦ ?_⟩; simp only [cyclicStepMatrix_apply]
  rw [← sum_eq_sum_cyclicClass_nat (hIrr.isUnichain hStoch) x₀ (r + 1).1 (fun y ↦ P i.1 y)
    fun y hy ↦ matrix_apply_eq_zero_of_notMem_succ hStoch hIrr x₀ r.1 i.2
      (cyclicClass_succ_eq hStoch hIrr hd x₀ r ▸ hy), hStoch.row_sum i.1]

theorem cyclicStepProd_apply [Nonempty S] {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) (x₀ : S) (r l : ℕ)
    (i : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r)
    (j : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ (r + l)) :
    cyclicStepProd (hIrr.isUnichain hStoch) x₀ r l i j = (P ^ l) i.1 j.1 := by
  induction l with
  | zero =>
    simp only [cyclicStepProd_zero, pow_zero, Matrix.one_apply, Nat.add_zero]
    split_ifs <;> simp_all [Subtype.ext_iff]
  | succ l ih =>
    rw [cyclicStepProd, Matrix.mul_apply]; simp_rw [ih, Matrix.of_apply]
    rw [← sum_eq_sum_cyclicClass_nat (hIrr.isUnichain hStoch) x₀ (r + l)
      (fun k ↦ (P ^ l) i.1 k * P k j.1) fun k hk ↦ by
        rw [pow_eq_zero_of_notMem_cyclicClass hStoch hIrr x₀ i.2 hk, zero_mul],
      pow_succ, Matrix.mul_apply]

theorem cyclicStepProd_isStochasticMatrix [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) (x₀ : S) (r l : ℕ) :
    IsStochasticMatrix (cyclicStepProd (hIrr.isUnichain hStoch) x₀ r l) := by
  refine ⟨fun i j ↦ (cyclicStepProd_apply hStoch hIrr x₀ r l i j).symm ▸
    (hStoch.pow l).nonneg i.1 j.1, fun i ↦ ?_⟩
  simp_rw [cyclicStepProd_apply hStoch hIrr]
  rw [← sum_eq_sum_cyclicClass_nat (hIrr.isUnichain hStoch) x₀ (r + l) (fun j ↦ (P ^ l) i.1 j)
    fun j hj ↦ pow_eq_zero_of_notMem_cyclicClass hStoch hIrr x₀ i.2 hj,
    (hStoch.pow l).row_sum i.1]

theorem cyclicReturnMatrix_eq_cyclicStepProd [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d)
    (i j : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1) :
    cyclicReturnMatrix (hIrr.isUnichain hStoch) x₀ d r i j =
      cyclicStepProd (hIrr.isUnichain hStoch) x₀ r.1 d i
        ⟨j.1, (cyclicClass_add_period_eq hStoch hIrr hd x₀ r.1).symm ▸ j.2⟩ := by
  rw [cyclicReturnMatrix_apply, cyclicStepProd_apply hStoch hIrr]

theorem cyclicReturnMatrix_pow_apply [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) (n : ℕ)
    (i j : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1) :
    ((cyclicReturnMatrix (hIrr.isUnichain hStoch) x₀ d r) ^ n) i j = (P ^ (n * d)) i.1 j.1 := by
  have hper : (unichainKernel (hIrr.isUnichain hStoch)).period x₀ = d :=
    (unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀).trans hd
  induction n generalizing j with
  | zero =>
    simp only [pow_zero, Nat.zero_mul, Matrix.one_apply]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (Subtype.ext_iff.mp h1) h2
    · exact absurd (Subtype.ext h2) h1
    · rfl
  | succ n ih =>
    rw [pow_succ, Matrix.mul_apply]; simp_rw [ih, cyclicReturnMatrix_apply]
    rw [← sum_eq_sum_cyclicClass_nat (hIrr.isUnichain hStoch) x₀ r.1
      (fun k ↦ (P ^ (n * d)) i.1 k * (P ^ d) k j.1) fun k hk ↦ by
        have heq := Kernel.cyclicClass_eq_of_mod_eq (unichainKernel (hIrr.isUnichain hStoch)) x₀
          (i := r.1 + n * d) (j := r.1) (by rw [hper, Nat.add_mul_mod_self_right])
        rw [pow_eq_zero_of_notMem_cyclicClass hStoch hIrr x₀ i.2 (heq ▸ hk), zero_mul],
      ← Matrix.mul_apply, ← pow_add, Nat.succ_mul]

theorem cyclicReturnMatrix_isStochasticMatrix [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) :
    IsStochasticMatrix (cyclicReturnMatrix (hIrr.isUnichain hStoch) x₀ d r) := by
  refine ⟨fun i j ↦ (hStoch.pow d).nonneg i.1 j.1, fun i ↦ ?_⟩
  simp only [cyclicReturnMatrix_apply]
  rw [← sum_eq_sum_cyclicClass_nat (hIrr.isUnichain hStoch) x₀ r.1 (fun j ↦ (P ^ d) i.1 j)
    fun j hj ↦ pow_eq_zero_of_notMem_cyclicClass hStoch hIrr x₀ i.2
      (cyclicClass_add_period_eq hStoch hIrr hd x₀ r.1 ▸ hj), (hStoch.pow d).row_sum i.1]

theorem cyclicReturnMatrix_isIrreducible [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) :
    (cyclicReturnMatrix (hIrr.isUnichain hStoch) x₀ d r).IsIrreducible := by
  have _ := isIrreducible_unichainKernel hStoch hIrr
  have hper : (unichainKernel (hIrr.isUnichain hStoch)).period x₀ = d :=
    (unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀).trans hd
  rw [Matrix.isIrreducible_iff_exists_pow_pos
    (cyclicReturnMatrix_isStochasticMatrix hStoch hIrr hd x₀ r).nonneg]
  intro i j; obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Kernel.eventually_pos_pow_period_mul_apply_singleton_of_mem i.2 j.2)
  refine ⟨max N 1, by omega, ?_⟩
  have hm := hN (max N 1) (le_max_left _ _)
  rw [hper, mul_comm d (max N 1), unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos] at hm
  rwa [cyclicReturnMatrix_pow_apply hStoch hIrr hd x₀ r (max N 1) i j]

theorem cyclicReturnMatrix_isAperiodic [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) :
    (cyclicReturnMatrix (hIrr.isUnichain hStoch) x₀ d r).IsAperiodic := by
  have _ := isIrreducible_unichainKernel hStoch hIrr
  have hper : (unichainKernel (hIrr.isUnichain hStoch)).period x₀ = d :=
    (unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀).trans hd
  rw [Matrix.isAperiodic_iff]; intro i
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (Kernel.eventually_pos_pow_period_mul_apply_singleton_of_mem i.2 i.2)
  refine ⟨N, fun k hk ↦ ?_⟩
  have hk' := hN k hk
  rw [hper, mul_comm d k, unichainKernel_pow_apply_singleton, ENNReal.ofReal_pos] at hk'
  rwa [cyclicReturnMatrix_pow_apply hStoch hIrr hd x₀ r k i i]

theorem cyclicReturnMatrix_isUnichain [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) :
    (cyclicReturnMatrix (hIrr.isUnichain hStoch) x₀ d r).IsUnichain :=
  have _ := isIrreducible_unichainKernel hStoch hIrr
  have _ : Nonempty ((unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1) :=
    (Kernel.cyclicClass_nonempty (κ := unichainKernel (hIrr.isUnichain hStoch)) x₀ r.1).to_subtype
  (cyclicReturnMatrix_isIrreducible hStoch hIrr hd x₀ r).isUnichain
    (cyclicReturnMatrix_isStochasticMatrix hStoch hIrr hd x₀ r)

/-- Unique stationary distribution `μ_r` of `Q_r`. -/
noncomputable def blockStationary [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1 → ℝ :=
  (cyclicReturnMatrix_isUnichain hStoch hIrr hd x₀ r).stationary

theorem blockStationary_def [Nonempty S] {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d) (x₀ : S) (r : Fin d) :
    blockStationary hStoch hIrr hd x₀ r =
      (cyclicReturnMatrix_isUnichain hStoch hIrr hd x₀ r).stationary := by rfl

/-- Deviation matrix `Y_r = (I - Q_r + 1 μ_r)⁻¹ - 1 μ_r` of `Q_r`. -/
noncomputable def blockDeviationMatrix [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) :
    Matrix ((unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1)
      ((unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1) ℝ :=
  (cyclicReturnMatrix_isUnichain hStoch hIrr hd x₀ r).deviationMatrix

theorem blockDeviationMatrix_def [Nonempty S] {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d) (x₀ : S) (r : Fin d) :
    blockDeviationMatrix hStoch hIrr hd x₀ r =
      (cyclicReturnMatrix_isUnichain hStoch hIrr hd x₀ r).deviationMatrix := by rfl

/-- Accumulated `d`-step right-hand side `S_r` on `C_r` (line 426). -/
noncomputable def cyclicBlockRHS {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (d : ℕ)
    (u : S → ℝ) (r : Fin d) : (unichainKernel hP).cyclicClass x₀ r.1 → ℝ :=
  fun i ↦ ∑ l ∈ Finset.range d,
    (cyclicStepProd hP x₀ r.1 l *ᵥ fun j : (unichainKernel hP).cyclicClass x₀ (r.1 + l) ↦ u j.1) i

theorem cyclicBlockRHS_def {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (d : ℕ) (u : S → ℝ)
    (r : Fin d) :
    cyclicBlockRHS hP x₀ d u r = fun i ↦ ∑ l ∈ Finset.range d,
      (cyclicStepProd hP x₀ r.1 l *ᵥ
        fun j : (unichainKernel hP).cyclicClass x₀ (r.1 + l) ↦ u j.1) i := by rfl

@[simp] theorem cyclicBlockRHS_apply {P : Matrix S S ℝ} (hP : P.IsUnichain) (x₀ : S) (d : ℕ)
    (u : S → ℝ) (r : Fin d) (i : (unichainKernel hP).cyclicClass x₀ r.1) :
    cyclicBlockRHS hP x₀ d u r i = ∑ l ∈ Finset.range d,
      (cyclicStepProd hP x₀ r.1 l *ᵥ
        fun j : (unichainKernel hP).cyclicClass x₀ (r.1 + l) ↦ u j.1) i := by rfl

/-- **One-step block Poisson equation (`\label{one step Poisson}`, eq. 424)**:
`w_r - P_r *ᵥ w_{r+1} = u_r`. -/
theorem oneStep_poisson_block [Nonempty S] {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d) [NeZero d] (x₀ : S)
    {w u : S → ℝ} (hw : (1 - P) *ᵥ w = u) (r : Fin d) :
    (fun i : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1 ↦ w i.1) -
      cyclicStepMatrix (hIrr.isUnichain hStoch) x₀ d r *ᵥ
        (fun j : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ (r + 1).1 ↦ w j.1) =
      fun i : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1 ↦ u i.1 := by
  ext i; have hwi := congrFun hw i.1; rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hwi
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, cyclicStepMatrix_apply] at hwi ⊢
  rw [← sum_eq_sum_cyclicClass_nat (hIrr.isUnichain hStoch) x₀ (r + 1).1 (fun j ↦ P i.1 j * w j)
    fun j hj ↦ by
      rw [matrix_apply_eq_zero_of_notMem_succ hStoch hIrr x₀ r.1 i.2
        (cyclicClass_succ_eq hStoch hIrr hd x₀ r ▸ hj), zero_mul]]
  exact hwi

/-- **d-step block Poisson equation (`\label{d step Poisson}`, eq. 429)**:
`(1 - Q_r) *ᵥ w_r = S_r`. -/
theorem dStep_poisson_block [Nonempty S] {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d) (x₀ : S)
    {w u : S → ℝ} (hw : (1 - P) *ᵥ w = u) (r : Fin d) :
    (1 - cyclicReturnMatrix (hIrr.isUnichain hStoch) x₀ d r) *ᵥ
        (fun i : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1 ↦ w i.1) =
      cyclicBlockRHS (hIrr.isUnichain hStoch) x₀ d u r := by
  ext i; have hmat : (∑ l ∈ Finset.range d, P ^ l) * (1 - P) = 1 - P ^ d := by
    simp_rw [Finset.sum_mul, Matrix.mul_sub, Matrix.mul_one, ← pow_succ]
    exact Finset.sum_range_sub' (fun l ↦ P ^ l) d
  have hi := congrFun (show (1 - P ^ d) *ᵥ w = ∑ l ∈ Finset.range d, (P ^ l) *ᵥ u by
    rw [← hmat, ← Matrix.mulVec_mulVec, hw, Matrix.sum_mulVec]) i.1
  rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hi ⊢
  simp only [Pi.sub_apply, Matrix.mulVec, dotProduct, Finset.sum_apply, cyclicBlockRHS_apply,
    cyclicReturnMatrix_apply] at hi ⊢
  rw [← sum_eq_sum_cyclicClass_nat (hIrr.isUnichain hStoch) x₀ r.1
    (fun j ↦ (P ^ d) i.1 j * w j) fun j hj ↦ by
      rw [pow_eq_zero_of_notMem_cyclicClass hStoch hIrr x₀ i.2
        (cyclicClass_add_period_eq hStoch hIrr hd x₀ r.1 ▸ hj), zero_mul], hi]
  refine Finset.sum_congr rfl fun l _ ↦ ?_; simp_rw [cyclicStepProd_apply hStoch hIrr]
  exact sum_eq_sum_cyclicClass_nat (hIrr.isUnichain hStoch) x₀ (r.1 + l)
    (fun j ↦ (P ^ l) i.1 j * u j) fun j hj ↦ by
      rw [pow_eq_zero_of_notMem_cyclicClass hStoch hIrr x₀ i.2 hj, zero_mul]
end CyclicBlocks

/-! ### Lemma 5.2.2 (Appendix B, lines 808–836) and Zero-Mean `S_r` -/

section Lemma5_2_2
variable {S : Type*} [Fintype S] [DecidableEq S] [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma sum_range_fin_step {d : ℕ} [NeZero d] (f g : Fin d → ℝ)
    (h : ∀ s : Fin d, f s - f (s + 1) = g s) (r l : Fin d) :
    f r - f l = ∑ j ∈ Finset.range (l - r).1, g (r + Fin.ofNat d j) := by
  have htel (k : ℕ) :
      f r - f (r + Fin.ofNat d k) = ∑ j ∈ Finset.range k, g (r + Fin.ofNat d j) := by
    induction k with
    | zero => rw [show Fin.ofNat d 0 = 0 from Fin.ext (Nat.zero_mod d)]; simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ← ih, show Fin.ofNat d (k + 1) = Fin.ofNat d k + 1 from
        Fin.ext (by rw [Fin.val_ofNat, Fin.val_add, Fin.val_ofNat, Fin.val_one', Nat.add_mod]),
        ← add_assoc]; linarith [h (r + Fin.ofNat d k)]
  simpa only [show Fin.ofNat d (l - r).1 = l - r from
    Fin.ext (by rw [Fin.val_ofNat, Nat.mod_eq_of_lt (l - r).isLt]), add_sub_cancel] using
    htel (l - r).1

/-- **Equation (815)**: `π_{r+1} = π_r P_r`. -/
theorem stationary_block_step [Nonempty S] {P : Matrix S S ℝ} (hStoch : IsStochasticMatrix P)
    (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d) [NeZero d] (x₀ : S) (r : Fin d) :
    let hP := hIrr.isUnichain hStoch
    (fun j : (unichainKernel hP).cyclicClass x₀ (r + 1).1 ↦ hP.stationary j.1) =
      (fun i : (unichainKernel hP).cyclicClass x₀ r.1 ↦ hP.stationary i.1) ᵥ*
        cyclicStepMatrix hP x₀ d r := by
  let hP := hIrr.isUnichain hStoch; ext j
  have hj := congrFun hP.isStationaryMeasure_stationary j.1
  simp only [Matrix.vecMul, dotProduct, cyclicStepMatrix_apply] at hj ⊢
  rw [← sum_eq_sum_cyclicClass_nat hP x₀ r.1 (fun i ↦ hP.stationary i * P i j.1) fun i hi ↦ by
    have h0 := pow_eq_zero_of_notMem_cyclicClass_left hStoch hIrr hd x₀ hi
      (by rw [← cyclicClass_succ_eq hStoch hIrr hd x₀ r]; exact j.2)
    rw [pow_one] at h0; rw [h0, mul_zero]]; exact hj.symm

/-- **Equation (821)**: `π_r Q_r = π_r`. -/
theorem isStationaryMeasure_cyclicReturnMatrix_stationary [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) :
    IsStationaryMeasure (cyclicReturnMatrix (hIrr.isUnichain hStoch) x₀ d r)
      (fun i : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1 ↦
        (hIrr.isUnichain hStoch).stationary i.1) := by
  let hP := hIrr.isUnichain hStoch; rw [isStationaryMeasure_iff]; ext j
  have hpow := congrFun (hP.isStationaryMeasure_stationary.pow d) j.1
  simp only [Matrix.vecMul, dotProduct, cyclicReturnMatrix_apply] at hpow ⊢
  rw [← sum_eq_sum_cyclicClass_nat hP x₀ r.1 (fun i ↦ hP.stationary i * (P ^ d) i j.1)
    fun i hi ↦ by
      rw [pow_eq_zero_of_notMem_cyclicClass_left hStoch hIrr hd x₀ hi
        ((cyclicClass_add_period_eq hStoch hIrr hd x₀ r.1).symm ▸ j.2), mul_zero]]; exact hpow

/-- **Equations (826–833)**: Every cyclic class has stationary mass `1 / d`. -/
theorem sum_stationary_cyclicClass [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) :
    ∑ i : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1,
      (hIrr.isUnichain hStoch).stationary i.1 = 1 / (d : ℝ) := by
  have hd_pos : 0 < d := hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr
  have _ : NeZero d := ⟨hd_pos.ne'⟩; let hP := hIrr.isUnichain hStoch
  have hstep (s : Fin d) :
      ∑ j : (unichainKernel hP).cyclicClass x₀ (s + 1).1, hP.stationary j.1 =
        ∑ i : (unichainKernel hP).cyclicClass x₀ s.1, hP.stationary i.1 := by
    simp_rw [fun j ↦ congrFun (stationary_block_step hStoch hIrr hd x₀ s) j,
      Matrix.vecMul, dotProduct]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [← Finset.mul_sum,
      (cyclicStepMatrix_isStochasticMatrix hStoch hIrr hd x₀ s).row_sum i, mul_one]
  have hconst (s : Fin d) :
      ∑ i : (unichainKernel hP).cyclicClass x₀ s.1, hP.stationary i.1 =
        ∑ i : (unichainKernel hP).cyclicClass x₀ r.1, hP.stationary i.1 := by
    have h := sum_range_fin_step
      (fun t ↦ ∑ i : (unichainKernel hP).cyclicClass x₀ t.1, hP.stationary i.1) 0
      (fun t ↦ by simp [hstep t]) r s
    exact (sub_eq_zero.mp (by simpa using h)).symm
  have hs : ∑ s : Fin d, ∑ i : (unichainKernel hP).cyclicClass x₀ s.1, hP.stationary i.1 = 1 :=
    (sum_eq_sum_cyclicClass hStoch hIrr hd x₀ hP.stationary).symm.trans
      hP.isProbDist_stationary.sum_eq_one
  exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr hd_pos.ne')
    (by simpa [hconst, mul_comm] using hs)

/-- **Lemma 5.2.2 (lines 434 & 808–836)**: `μ_r = d • π_r`. -/
theorem blockStationary_eq_nsmul_stationary [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d)
    (i : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1) :
    blockStationary hStoch hIrr hd x₀ r i =
      (d : ℝ) * (hIrr.isUnichain hStoch).stationary i.1 := by
  have hd_pos : 0 < d := hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr
  let hP := hIrr.isUnichain hStoch
  let ν : (unichainKernel hP).cyclicClass x₀ r.1 → ℝ := fun j ↦ (d : ℝ) * hP.stationary j.1
  have hν_prob : IsProbDist ν := isProbDist_iff.mpr ⟨fun j ↦ mul_nonneg (Nat.cast_nonneg d)
    (hP.isProbDist_stationary.nonneg j.1), by
    simp only [ν, ← Finset.mul_sum, sum_stationary_cyclicClass hStoch hIrr hd x₀ r]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hd_pos.ne')⟩
  have hν_stat : IsStationaryMeasure (cyclicReturnMatrix hP x₀ d r) ν := by
    rw [isStationaryMeasure_iff]; ext j
    simpa only [ν, Matrix.vecMul, dotProduct, mul_assoc, ← Finset.mul_sum] using
      congrArg ((d : ℝ) * ·) (congrFun ((isStationaryMeasure_iff _ _).mp
        (isStationaryMeasure_cyclicReturnMatrix_stationary hStoch hIrr hd x₀ r)) j)
  rw [blockStationary_def]
  exact (congrFun ((cyclicReturnMatrix_isUnichain hStoch hIrr hd x₀ r).eq_stationary
    hν_prob hν_stat) i).symm

/-- **Line 439**: When `π ⬝ᵥ u = 0`, `μ_r ⬝ᵥ S_r = 0`. -/
theorem blockStationary_dotProduct_cyclicBlockRHS_eq_zero [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) (r : Fin d) {u : S → ℝ} (hu : (hIrr.isUnichain hStoch).stationary ⬝ᵥ u = 0) :
    blockStationary hStoch hIrr hd x₀ r ⬝ᵥ cyclicBlockRHS (hIrr.isUnichain hStoch) x₀ d u r =
      0 := by
  have hd_pos : 0 < d := hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr
  let hP := hIrr.isUnichain hStoch
  have hper : (unichainKernel hP).period x₀ = d :=
    (unichainKernel_period_eq_matrixPeriod hStoch hIrr x₀).trans hd
  have hterm (l : ℕ) : ∑ i : (unichainKernel hP).cyclicClass x₀ r.1,
      blockStationary hStoch hIrr hd x₀ r i *
        (cyclicStepProd hP x₀ r.1 l *ᵥ
          fun j : (unichainKernel hP).cyclicClass x₀ (r.1 + l) ↦ u j.1) i =
      (d : ℝ) * ∑ j : (unichainKernel hP).cyclicClass x₀ (r.1 + l),
        hP.stationary j.1 * u j.1 := by
    simp_rw [blockStationary_eq_nsmul_stationary hStoch hIrr hd x₀ r, mul_assoc,
      ← Finset.mul_sum]
    congr 1; simp_rw [Matrix.mulVec, dotProduct, cyclicStepProd_apply hStoch hIrr, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [mul_left_comm (hP.stationary _), ← mul_assoc, ← Finset.sum_mul,
      mul_comm ((P ^ l) _ _)]; congr 1
    rw [← sum_eq_sum_cyclicClass_nat hP x₀ r.1 (fun i ↦ hP.stationary i * (P ^ l) i j.1)
      fun i hi ↦ by rw [pow_eq_zero_of_notMem_cyclicClass_left hStoch hIrr hd x₀ hi j.2,
        mul_zero]]
    exact congrFun ((isStationaryMeasure_iff _ _).mp
      (hP.isStationaryMeasure_stationary.pow l)) j.1
  have hcyc : ∑ l ∈ Finset.range d,
      ∑ j : (unichainKernel hP).cyclicClass x₀ (r.1 + l), hP.stationary j.1 * u j.1 =
      hP.stationary ⬝ᵥ u := by
    have _ : NeZero d := ⟨hd_pos.ne'⟩; rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.sum_equiv (Equiv.addLeft r) _
      (fun s : Fin d ↦
        ∑ j : (unichainKernel hP).cyclicClass x₀ s.1, hP.stationary j.1 * u j.1) fun l ↦
      Fintype.sum_equiv (Equiv.subtypeEquivRight fun y ↦ by
        rw [Kernel.cyclicClass_eq_of_mod_eq (unichainKernel hP) x₀ (i := r.1 + l.1)
          (j := (r + l).1) (by rw [hper, Fin.val_add, Nat.mod_mod])]; rfl) _ _ fun _ ↦ rfl).trans
      (sum_eq_sum_cyclicClass hStoch hIrr hd x₀ (fun x ↦ hP.stationary x * u x)).symm
  rw [show blockStationary hStoch hIrr hd x₀ r ⬝ᵥ cyclicBlockRHS hP x₀ d u r =
    ∑ l ∈ Finset.range d, ∑ i : (unichainKernel hP).cyclicClass x₀ r.1,
      blockStationary hStoch hIrr hd x₀ r i *
        (cyclicStepProd hP x₀ r.1 l *ᵥ
          fun j : (unichainKernel hP).cyclicClass x₀ (r.1 + l) ↦ u j.1) i by
    simp only [dotProduct, cyclicBlockRHS_apply, Finset.mul_sum]; exact Finset.sum_comm]
  simp_rw [hterm, ← Finset.mul_sum, hcyc, hu, mul_zero]
end Lemma5_2_2

/-! ### Theorem 5.2.3 (`\label{Yu}`–`\label{final wr bound}`, lines 443–514) and Section 5.3 -/

section Theorem5_2_3_And_5_3
variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma abs_apply_le_norm {T : Type*} [Fintype T] (v : T → ℝ) (x : T) : |v x| ≤ ‖v‖ := by
  simpa [Real.norm_eq_abs] using norm_le_pi_norm v x

private lemma norm_le_iff_abs_apply_le {T : Type*} [Fintype T] {v : T → ℝ} {c : ℝ}
    (hc : 0 ≤ c) : ‖v‖ ≤ c ↔ ∀ x : T, |v x| ≤ c := by
  rw [pi_norm_le_iff_of_nonneg hc]; simp_rw [Real.norm_eq_abs]

private lemma sum_abs_le_matrix_norm {T₁ T₂ : Type*} [Fintype T₁] [Fintype T₂]
    (A : Matrix T₁ T₂ ℝ) (x : T₁) : ∑ y : T₂, |A x y| ≤ ‖A‖ := by
  rw [Matrix.linfty_opNorm_def]
  simpa [NNReal.coe_sum, coe_nnNorm', Real.norm_eq_abs] using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun z : T₁ ↦ ∑ y : T₂, ‖A z y‖₊) (Finset.mem_univ x))

private lemma matrix_norm_le_iff {T₁ T₂ : Type*} [Fintype T₁] [Fintype T₂]
    {A : Matrix T₁ T₂ ℝ} {c : ℝ} (hc : 0 ≤ c) :
    ‖A‖ ≤ c ↔ ∀ x : T₁, ∑ y : T₂, |A x y| ≤ c := by
  refine ⟨fun h x ↦ (sum_abs_le_matrix_norm A x).trans h, fun h ↦ ?_⟩
  rw [Matrix.linfty_opNorm_def]
  change ((Finset.univ.sup fun x : T₁ ↦ ∑ y : T₂, ‖A x y‖₊ : ℝ≥0) : ℝ) ≤
    ((⟨c, hc⟩ : ℝ≥0) : ℝ)
  refine NNReal.coe_le_coe.mpr (Finset.sup_le fun x _ ↦ (NNReal.coe_le_coe
    (r₁ := ∑ y : T₂, ‖A x y‖₊) (r₂ := ⟨c, hc⟩)).mp ?_)
  rw [NNReal.coe_sum]; change ∑ y : T₂, (‖A x y‖₊ : ℝ) ≤ c
  simpa [coe_nnNorm', Real.norm_eq_abs] using h x

private lemma abs_dotProduct_le_of_isProbDist {T : Type*} [Fintype T] {p v : T → ℝ}
    (hp : IsProbDist p) {c : ℝ} (hv : ∀ x : T, |v x| ≤ c) : |p ⬝ᵥ v| ≤ c :=
  (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun x _ ↦
    show |p x * v x| ≤ p x * c by
      rw [abs_mul, abs_of_nonneg (hp.nonneg x)]
      exact mul_le_mul_of_nonneg_left (hv x) (hp.nonneg x)).trans_eq
    (by rw [← Finset.sum_mul, hp.sum_eq_one, one_mul]))

/-- **Equation (450)**: `‖A‖_∞ = sup_{‖h‖_∞ ≤ 1} ‖A h‖_∞`. -/
theorem norm_eq_sSup_norm_mulVec {T₁ T₂ : Type*} [Fintype T₁] [Fintype T₂]
    (A : Matrix T₁ T₂ ℝ) :
    ‖A‖ = sSup {r : ℝ | ∃ h : T₂ → ℝ, ‖h‖ ≤ 1 ∧ r = ‖A *ᵥ h‖} := by
  have hbd : ∀ r ∈ {r : ℝ | ∃ h : T₂ → ℝ, ‖h‖ ≤ 1 ∧ r = ‖A *ᵥ h‖}, r ≤ ‖A‖ := by
    rintro _ ⟨h, hh, rfl⟩; exact (Matrix.linfty_opNorm_mulVec A h).trans
      ((mul_le_mul_of_nonneg_left hh (norm_nonneg A)).trans_eq (mul_one _))
  refine le_antisymm ?_ (Real.sSup_le hbd (norm_nonneg A))
  refine (matrix_norm_le_iff (Real.sSup_nonneg fun _ hr ↦ by
    rcases hr with ⟨_, _, rfl⟩; exact norm_nonneg _)).mpr fun x ↦ ?_
  classical
  let h : T₂ → ℝ := fun y ↦ if 0 ≤ A x y then 1 else -1
  have hh : ‖h‖ ≤ 1 := (norm_le_iff_abs_apply_le zero_le_one).mpr fun y ↦ by
    dsimp only [h]; split_ifs <;> norm_num
  have hrow : ∑ y : T₂, |A x y| = (A *ᵥ h) x := Finset.sum_congr rfl fun y _ ↦ by
    dsimp only [h]; split_ifs with hy
    · rw [abs_of_nonneg hy, mul_one]
    · rw [abs_of_neg (not_le.mp hy), mul_neg_one]
  exact hrow ▸ (le_abs_self _).trans ((abs_apply_le_norm (A *ᵥ h) x).trans
    (le_csSup ⟨‖A‖, hbd⟩ ⟨h, hh, rfl⟩))

variable [MeasurableSpace S] [MeasurableSingletonClass S]

private lemma abs_blockStationary_dotProduct_le [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) {w u : S → ℝ} (hw : (1 - P) *ᵥ w = u)
    (hπw : (hIrr.isUnichain hStoch).stationary ⬝ᵥ w = 0) (r : Fin d) :
    |blockStationary hStoch hIrr hd x₀ r ⬝ᵥ
        (fun i : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1 ↦ w i.1)| ≤
      (d - 1 : ℝ) * ‖u‖ := by
  have hd_pos : 0 < d := hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr
  have _ : NeZero d := ⟨hd_pos.ne'⟩; let hP := hIrr.isUnichain hStoch
  let μ := blockStationary hStoch hIrr hd x₀
  let g : Fin d → ℝ := fun k ↦ μ k ⬝ᵥ fun i ↦ w i.1
  have hdiff (a b : Fin d) : |g a - g b| ≤ (d - 1 : ℝ) * ‖u‖ := by
    have hstep (s : Fin d) : g s - g (s + 1) = μ s ⬝ᵥ fun i ↦ u i.1 := by
      have hdot := congrArg (μ s ⬝ᵥ ·) (oneStep_poisson_block hStoch hIrr hd x₀ hw s)
      have hmul : μ s ᵥ* cyclicStepMatrix hP x₀ d s = μ (s + 1) := by
        ext j; have hst := congrFun (stationary_block_step hStoch hIrr hd x₀ s) j
        simp only [Matrix.vecMul, dotProduct] at hst ⊢
        simp_rw [μ, blockStationary_eq_nsmul_stationary hStoch hIrr hd x₀, mul_assoc,
          ← Finset.mul_sum]; exact congrArg ((d : ℝ) * ·) hst.symm
      rwa [dotProduct_sub, Matrix.dotProduct_mulVec, hmul] at hdot
    rw [sum_range_fin_step g (fun s ↦ μ s ⬝ᵥ fun i ↦ u i.1) hstep a b]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ ↦
      abs_dotProduct_le_of_isProbDist
        (cyclicReturnMatrix_isUnichain hStoch hIrr hd x₀ _).isProbDist_stationary
        fun i ↦ abs_apply_le_norm u i.1).trans ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg u)
    have hle : ((b - a).1 : ℝ) ≤ ((d - 1 : ℕ) : ℝ) :=
      Nat.cast_le.mpr (Nat.le_pred_of_lt (b - a).isLt)
    rwa [Nat.cast_sub hd_pos, Nat.cast_one] at hle
  have hsum : ∑ k : Fin d, g k = 0 := by
    simp_rw [g, μ, dotProduct, blockStationary_eq_nsmul_stationary hStoch hIrr hd x₀,
      mul_assoc, ← Finset.mul_sum]
    rw [← sum_eq_sum_cyclicClass hStoch hIrr hd x₀ (fun x ↦ hP.stationary x * w x)]
    change (d : ℝ) * (hP.stationary ⬝ᵥ w) = 0; rw [hπw, mul_zero]
  have hd_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ g hd_ne
  obtain ⟨n, -, hn⟩ := Finset.exists_min_image Finset.univ g hd_ne
  have hd_rpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
  have hm0 : 0 ≤ g m := by
    have h := Finset.sum_le_card_nsmul Finset.univ g (g m) fun k _ ↦ hm k (Finset.mem_univ k)
    simp only [hsum, Finset.card_fin, nsmul_eq_mul] at h; nlinarith
  have hn0 : g n ≤ 0 := by
    have h := Finset.card_nsmul_le_sum Finset.univ g (g n) fun k _ ↦ hn k (Finset.mem_univ k)
    simp only [hsum, Finset.card_fin, nsmul_eq_mul] at h; nlinarith
  have hmn := (le_abs_self _).trans (hdiff m n)
  exact abs_le.mpr ⟨by linarith [hn r (Finset.mem_univ r), hm0],
    by linarith [hm r (Finset.mem_univ r), hn0]⟩

/-- **Theorem 5.2.3 (lines 443–514)**: `‖Y‖_∞ ≤ 2 * ((d - 1) + d * max_r ‖Y_r‖_∞)`. -/
theorem norm_deviationMatrix_le_periodic [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) :
    let hP := hIrr.isUnichain hStoch
    let hd_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr⟩, Finset.mem_univ _⟩
    ‖hP.deviationMatrix‖ ≤ 2 * ((d - 1 : ℝ) + (d : ℝ) * Finset.univ.sup' hd_ne
      (fun r : Fin d ↦ ‖blockDeviationMatrix hStoch hIrr hd x₀ r‖)) := by
  dsimp only; let hP := hIrr.isUnichain hStoch
  have hd_pos : 0 < d := hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr
  let hd_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let M : ℝ := (d - 1 : ℝ) + (d : ℝ) * Finset.univ.sup' hd_ne
    (fun r : Fin d ↦ ‖blockDeviationMatrix hStoch hIrr hd x₀ r‖)
  have hM_nn : 0 ≤ M := add_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hd_pos))
    (mul_nonneg (Nat.cast_nonneg d) ((norm_nonneg _).trans (Finset.le_sup'
      (fun r ↦ ‖blockDeviationMatrix hStoch hIrr hd x₀ r‖) (Finset.mem_univ ⟨0, hd_pos⟩))))
  have hYu_le : ∀ u : S → ℝ, hP.stationary ⬝ᵥ u = 0 → ‖hP.deviationMatrix *ᵥ u‖ ≤ M * ‖u‖ := by
    intro u hu; set w : S → ℝ := hP.deviationMatrix *ᵥ u
    have hw_eq : (1 - P) *ᵥ w = u := by
      have h1 := hP.one_sub_mulVec_deviationMatrix_mulVec u; rwa [hu, zero_smul, sub_zero] at h1
    have hπw : hP.stationary ⬝ᵥ w = 0 := by
      rw [Matrix.dotProduct_mulVec, hP.stationary_vecMul_deviationMatrix, zero_dotProduct]
    refine (norm_le_iff_abs_apply_le (mul_nonneg hM_nn (norm_nonneg u))).mpr fun x ↦ ?_
    obtain ⟨r, hx⟩ := exists_mem_cyclicClass_fin hStoch hIrr hd x₀ x
    let hQ := cyclicReturnMatrix_isUnichain hStoch hIrr hd x₀ r
    have hwx : w x =
        (blockDeviationMatrix hStoch hIrr hd x₀ r *ᵥ cyclicBlockRHS hP x₀ d u r) ⟨x, hx⟩ +
          blockStationary hStoch hIrr hd x₀ r ⬝ᵥ fun i ↦ w i.1 := by
      have h0S : hQ.stationary ⬝ᵥ cyclicBlockRHS hP x₀ d u r = 0 := by
        simpa [blockStationary_def] using
          blockStationary_dotProduct_cyclicBlockRHS_eq_zero hStoch hIrr hd x₀ r hu
      simpa [blockDeviationMatrix_def, blockStationary_def] using congrFun
        (hQ.eq_deviationMatrix_mulVec_add_smul_one_of_one_sub_mulVec (by
          rw [dStep_poisson_block hStoch hIrr hd x₀ hw_eq r, h0S, zero_smul, sub_zero]))
        ⟨x, hx⟩
    have hS_norm : ‖cyclicBlockRHS hP x₀ d u r‖ ≤ (d : ℝ) * ‖u‖ :=
      (norm_le_iff_abs_apply_le (mul_nonneg (Nat.cast_nonneg d) (norm_nonneg u))).mpr fun i ↦
        (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun l _ ↦ by
          have hst := cyclicStepProd_isStochasticMatrix hStoch hIrr x₀ r.1 l
          have h1 : ‖cyclicStepProd hP x₀ r.1 l‖ ≤ 1 :=
            (matrix_norm_le_iff zero_le_one).mpr fun k ↦ (Finset.sum_congr rfl fun y _ ↦
              abs_of_nonneg (hst.nonneg k y)).trans_le (hst.row_sum k).le
          exact (abs_apply_le_norm _ i).trans ((Matrix.linfty_opNorm_mulVec _ _).trans
            ((mul_le_mul h1 ((norm_le_iff_abs_apply_le (norm_nonneg u)).mpr
              fun (j : (unichainKernel hP).cyclicClass x₀ (r.1 + l)) ↦ abs_apply_le_norm u j.1)
              (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))).trans_eq
          (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]))
    have hsup := Finset.le_sup' (fun k : Fin d ↦
      ‖blockDeviationMatrix hStoch hIrr hd x₀ k‖) (Finset.mem_univ r)
    have hYr := (abs_apply_le_norm
      (blockDeviationMatrix hStoch hIrr hd x₀ r *ᵥ cyclicBlockRHS hP x₀ d u r) ⟨x, hx⟩).trans
      ((Matrix.linfty_opNorm_mulVec _ _).trans (mul_le_mul_of_nonneg_left hS_norm (norm_nonneg _)))
    have hμw := abs_blockStationary_dotProduct_le hStoch hIrr hd x₀ hw_eq hπw r
    have hwx_abs := hwx ▸ abs_add_le _ _
    nlinarith [mul_nonneg (Nat.cast_nonneg d) (norm_nonneg u)]
  rw [norm_eq_sSup_norm_mulVec]
  refine Real.sSup_le ?_ (mul_nonneg (by norm_num) hM_nn)
  rintro _ ⟨h, hh, rfl⟩; let u : S → ℝ := h - (hP.stationary ⬝ᵥ h) • (1 : S → ℝ)
  have hπu : hP.stationary ⬝ᵥ u = 0 := by
    have h1 : hP.stationary ⬝ᵥ (1 : S → ℝ) = 1 := by
      simp [dotProduct, hP.isProbDist_stationary.sum_eq_one]
    simp [u, dotProduct_sub, dotProduct_smul, smul_eq_mul, h1]
  have hu_norm : ‖u‖ ≤ 2 := (norm_le_iff_abs_apply_le zero_le_two).mpr fun x ↦ by
    have hdot := abs_dotProduct_le_of_isProbDist hP.isProbDist_stationary
      fun y ↦ (abs_apply_le_norm h y).trans hh
    rw [show u x = h x - hP.stationary ⬝ᵥ h by simp [u]]
    exact (abs_sub _ _).trans (by linarith [(abs_apply_le_norm h x).trans hh, hdot])
  rw [show hP.deviationMatrix *ᵥ h = hP.deviationMatrix *ᵥ u by
    simp [u, Matrix.mulVec_sub, Matrix.mulVec_smul, hP.deviationMatrix_mulVec_one]]
  exact ((hYu_le u hπu).trans (mul_le_mul_of_nonneg_left hu_norm hM_nn)).trans_eq (mul_comm M 2)

/-- **Section 5.3 periodic bound (`\label{Y inf bound periodic}`, eqs. 540–545)**:
Under per-block geometric ergodicity `(C_r, ρ_r)` of `Q_r`,
`‖Y‖_∞ ≤ 2 * ((d - 1) + d * C_max / (1 - ρ_max))`. -/
theorem periodic_deviationMatrix_bound_of_geometricErgodicity [Nonempty S] {P : Matrix S S ℝ}
    (hStoch : IsStochasticMatrix P) (hIrr : P.IsIrreducible) {d : ℕ} (hd : P.matrixPeriod = d)
    (x₀ : S) {C_r ρ_r : Fin d → ℝ} (hC : ∀ r : Fin d, 0 < C_r r)
    (hρ0 : ∀ r : Fin d, 0 ≤ ρ_r r) (hρ1 : ∀ r : Fin d, ρ_r r < 1)
    (hGeo : ∀ (r : Fin d) (t : ℕ)
        (x : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1),
      ∑ x' : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass x₀ r.1,
        |(cyclicReturnMatrix (hIrr.isUnichain hStoch) x₀ d r ^ t) x x' -
          blockStationary hStoch hIrr hd x₀ r x'| ≤
        C_r r * (ρ_r r) ^ t) :
    let hP := hIrr.isUnichain hStoch
    let hd_ne : (Finset.univ : Finset (Fin d)).Nonempty :=
      ⟨⟨0, hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr⟩, Finset.mem_univ _⟩
    let C_max := Finset.univ.sup' hd_ne C_r; let ρ_max := Finset.univ.sup' hd_ne ρ_r
    ‖hP.deviationMatrix‖ ≤ 2 * ((d - 1 : ℝ) + (d : ℝ) * Finset.univ.sup' hd_ne
      (fun r : Fin d ↦ ‖blockDeviationMatrix hStoch hIrr hd x₀ r‖)) ∧
    ‖hP.deviationMatrix‖ ≤ 2 * ((d - 1 : ℝ) + (d : ℝ) * C_max / (1 - ρ_max)) := by
  dsimp only
  have hd_pos : 0 < d := hd ▸ Matrix.one_le_matrixPeriod_of_isIrreducible hIrr
  let hd_ne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨⟨0, hd_pos⟩, Finset.mem_univ _⟩
  let C_max := Finset.univ.sup' hd_ne C_r; let ρ_max := Finset.univ.sup' hd_ne ρ_r
  have hmain := norm_deviationMatrix_le_periodic hStoch hIrr hd x₀
  have h1ρ : 0 < 1 - ρ_max := sub_pos.mpr ((Finset.sup'_lt_iff hd_ne).mpr fun r _ ↦ hρ1 r)
  have hC_nn : 0 ≤ C_max :=
    (hC ⟨0, hd_pos⟩).le.trans (Finset.le_sup' C_r (Finset.mem_univ ⟨0, hd_pos⟩))
  have hsup_le : Finset.univ.sup' hd_ne (fun r : Fin d ↦
      ‖blockDeviationMatrix hStoch hIrr hd x₀ r‖) ≤ C_max / (1 - ρ_max) :=
    Finset.sup'_le hd_ne _ fun r _ ↦ (norm_deviationMatrix_le_of_geometricErgodicity
      (cyclicReturnMatrix_isUnichain hStoch hIrr hd x₀ r) (hC r) (hρ0 r) (hρ1 r)
      (by simpa [blockStationary_def] using hGeo r)).2.trans
      ((div_le_div_of_nonneg_right (Finset.le_sup' C_r (Finset.mem_univ r))
        (sub_pos.mpr (hρ1 r)).le).trans (div_le_div_of_nonneg_left hC_nn h1ρ
        (sub_le_sub_left (Finset.le_sup' ρ_r (Finset.mem_univ r)) 1)))
  refine ⟨hmain, hmain.trans ?_⟩; rw [← mul_div_assoc']
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left hsup_le (Nat.cast_nonneg d)) _) (by norm_num)

/-- The period-2 deterministic flip matrix `twoStateMatrix 1` has matrix period `2`. -/
theorem matrixPeriod_twoStateMatrix_one : (twoStateMatrix 1).matrixPeriod = 2 := by
  have hp1 : (1 : ℝ) ∈ Set.Ioc 0 1 := by norm_num
  exact (unichainKernel_period_eq_matrixPeriod (isStochasticMatrix_twoStateMatrix hp1)
    (isIrreducible_twoStateMatrix hp1) 0).symm.trans (twoStateMatrix_one_periodic_and_norm.2.2.1 0)

/-- Concrete non-social-network period-2 finite-state MMD witness on `twoStateMatrix 1` with
`θ₀ ≠ θStar`, combining `norm_deviationMatrix_le_periodic`,
`periodic_deviationMatrix_bound_of_geometricErgodicity`, and `mmd_knownHorizon_isBigO`. -/
theorem twoStateMatrix_one_period2_mmd_witness :
    let hp : (1 : ℝ) ∈ Set.Ioc 0 1 := by norm_num
    let P := twoStateMatrix 1
    let hStoch := isStochasticMatrix_twoStateMatrix hp
    let hIrr := isIrreducible_twoStateMatrix hp
    let hP := isUnichain_twoStateMatrix hp
    let hd : P.matrixPeriod = 2 := matrixPeriod_twoStateMatrix_one
    let hd_ne : (Finset.univ : Finset (Fin 2)).Nonempty := ⟨0, Finset.mem_univ 0⟩
    let κ := unichainKernel hP
    let π := unichainStationaryMeasure hP
    let Θ : Set (EuclideanSpace ℝ (Fin 1)) :=
      {θ : EuclideanSpace ℝ (Fin 1) | θ 0 ∈ Set.Icc (-1 : ℝ) 1}
    let p : Seminorm ℝ (EuclideanSpace ℝ (Fin 1)) := normSeminorm ℝ (EuclideanSpace ℝ (Fin 1))
    let f : EuclideanSpace ℝ (Fin 1) → Fin 2 → ℝ := fun θ x ↦ ((x : ℕ) + 1 : ℝ) * (θ 0) ^ 2
    let g : EuclideanSpace ℝ (Fin 1) → Fin 2 → EuclideanSpace ℝ (Fin 1) :=
      fun θ x ↦ (2 * ((x : ℕ) + 1 : ℝ) * θ 0) • EuclideanSpace.single 0 1
    let h : EuclideanSpace ℝ (Fin 1) → ℝ := fun θ ↦ (1 / 2 : ℝ) * ‖θ‖ ^ 2
    let A₁ : Fin 2 → ℝ := fun x ↦ 2 * ((x : ℕ) + 1 : ℝ)
    let θ₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single (0 : Fin 1) (1 / 2 : ℝ)
    P.matrixPeriod = 2 ∧
      ¬ P.IsAperiodic ∧
      ‖hP.deviationMatrix‖ ≤ 2 * ((2 - 1 : ℝ) + (2 : ℝ) * Finset.univ.sup' hd_ne
        (fun r : Fin 2 ↦ ‖blockDeviationMatrix hStoch hIrr hd 0 r‖)) ∧
      ‖hP.deviationMatrix‖ ≤ 2 * ((2 - 1 : ℝ) + (2 : ℝ) * (1 : ℝ) / (1 - 0)) ∧
      IsUniqueStationary κ π ∧
      IsMirrorDescentRegular Θ Θ p f g h π 1 2 2 2 θ₀ 0 ∧
      IsSubgradDecomposableBounded Θ p g A₁ A₁ ∧
      IsPoissonRegular κ π Θ p g (finitePoissonPotential hP g) (finitePoissonBound hP A₁)
        (finitePoissonBound hP A₁) ∧
      HasCrossMomentBounds κ A₁ (finitePoissonBound hP A₁) (finitePoissonBound hP A₁)
        (finiteCrossBoundC₁ hP A₁) (finiteCrossBoundC₂ A₁) (finiteCrossBoundC₃ hP A₁)
        (finiteCrossBoundC₄ hP A₁ A₁) ∧
      (∀ (x₀ : Fin 2) {α : ℝ}, 0 < α → ∀ T : ℕ,
        0 ≤ ∫ ω, stationaryObj π f
              (ergodicAvgIterate Θ g h (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω)
              ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f 0 ∧
          ∫ ω, stationaryObj π f
              (ergodicAvgIterate Θ g h (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω)
              ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f 0 ≤
            2 / (α * Real.sqrt ((T : ℝ) + 1)) +
              2 * finiteCrossBoundC₁ hP A₁ x₀ * 2 / ((T : ℝ) + 1) +
              α * (finiteCrossBoundC₂ A₁ x₀ / 2 + finiteCrossBoundC₃ hP A₁ x₀ +
                2 * finiteCrossBoundC₄ hP A₁ A₁ x₀) / (1 * Real.sqrt ((T : ℝ) + 1))) ∧
      (∀ (x₀ : Fin 2) {α : ℝ}, 0 < α →
        (fun T : ℕ ↦
          ∫ ω, stationaryObj π f
            (ergodicAvgIterate Θ g h (fun _ ↦ α / Real.sqrt (T + 1)) θ₀ T ω)
            ∂(markovChainLaw (Measure.dirac x₀) κ) - stationaryObj π f 0) =O[atTop]
          (fun T : ℕ ↦ (Real.sqrt T)⁻¹)) ∧
      θ₀ ∈ intrinsicInterior ℝ Θ ∧
      θ₀ ≠ 0 ∧
      0 < stationaryObj π f θ₀ - stationaryObj π f 0 := by
  dsimp only
  have hp : (1 : ℝ) ∈ Set.Ioc 0 1 := by norm_num
  have hStoch := isStochasticMatrix_twoStateMatrix hp
  have hIrr := isIrreducible_twoStateMatrix hp
  have hd : (twoStateMatrix 1).matrixPeriod = 2 := matrixPeriod_twoStateMatrix_one
  have hNap : ¬ (twoStateMatrix 1).IsAperiodic := twoStateMatrix_one_periodic_and_norm.2.1
  have hsq : twoStateMatrix 1 ^ 2 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [pow_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  have hpow_even (t : ℕ) : twoStateMatrix 1 ^ (t * 2) = 1 := by
    rw [mul_comm, pow_mul, hsq, one_pow]
  have hGeo : ∀ (r : Fin 2) (t : ℕ)
      (x : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass 0 r.1),
      ∑ x' : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass 0 r.1,
        |(cyclicReturnMatrix (hIrr.isUnichain hStoch) 0 2 r ^ t) x x' -
          blockStationary hStoch hIrr hd 0 r x'| ≤ (1 : ℝ) * (0 : ℝ) ^ t := by
    intro r t x
    have hpow_entry (m : ℕ) (a b : (unichainKernel (hIrr.isUnichain hStoch)).cyclicClass 0 r.1) :
        (cyclicReturnMatrix (hIrr.isUnichain hStoch) 0 2 r ^ m) a b =
          if a = b then (1 : ℝ) else 0 := by
      rw [cyclicReturnMatrix_pow_apply hStoch hIrr hd 0 r m a b, hpow_even m, Matrix.one_apply]
      split_ifs with h1 h2 h2
      · rfl
      · exact absurd (Subtype.ext h1) h2
      · exact absurd (congrArg Subtype.val h2) h1
      · rfl
    have hsub : Subsingleton ((unichainKernel (hIrr.isUnichain hStoch)).cyclicClass 0 r.1) := by
      refine ⟨fun a b ↦ ?_⟩
      obtain ⟨k, _, hk⟩ := (cyclicReturnMatrix_isIrreducible hStoch hIrr hd 0 r).hasAccess a b
      rw [hpow_entry k a b] at hk
      by_contra hne
      simp [hne] at hk
    have hμx : blockStationary hStoch hIrr hd 0 r x = 1 := by
      have hsum :=
        (cyclicReturnMatrix_isUnichain hStoch hIrr hd 0 r).isProbDist_stationary.sum_eq_one
      rw [Finset.sum_eq_single x (fun x' _ hne ↦ absurd (Subsingleton.elim x' x) hne)
        (fun h ↦ absurd (Finset.mem_univ x) h)] at hsum
      exact hsum
    rw [Finset.sum_eq_single x (fun x' _ hne ↦ absurd (Subsingleton.elim x' x) hne)
      (fun h ↦ absurd (Finset.mem_univ x) h), hpow_entry t x x,
      show (if x = x then (1 : ℝ) else 0) = 1 from by simp, hμx, sub_self, abs_zero]
    positivity
  have hdev := periodic_deviationMatrix_bound_of_geometricErgodicity hStoch hIrr hd 0
    (C_r := fun _ ↦ (1 : ℝ)) (ρ_r := fun _ ↦ (0 : ℝ)) (fun _ ↦ zero_lt_one) (fun _ ↦ le_rfl)
    (fun _ ↦ zero_lt_one) hGeo
  dsimp only at hdev
  have hdev1 : ‖(isUnichain_twoStateMatrix hp).deviationMatrix‖ ≤
      2 * ((2 - 1 : ℝ) + (2 : ℝ) * Finset.univ.sup' ⟨0, Finset.mem_univ 0⟩
        (fun r : Fin 2 ↦ ‖blockDeviationMatrix hStoch hIrr hd 0 r‖)) := by
    simpa only [Nat.cast_ofNat] using hdev.1
  have hdev2 : ‖(isUnichain_twoStateMatrix hp).deviationMatrix‖ ≤
      2 * ((2 - 1 : ℝ) + (2 : ℝ) * (1 : ℝ) / (1 - 0)) := by
    have h2 := hdev.2
    have hne : (Finset.univ : Finset (Fin 2)).Nonempty := Finset.univ_nonempty
    rw [Finset.sup'_const hne (1 : ℝ), Finset.sup'_const hne (0 : ℝ)] at h2
    simpa only [Nat.cast_ofNat] using h2
  obtain ⟨hus, hr, hs, hpoiss, hcm, hrelint, hne, hgap⟩ :=
    twoStateMatrix_mmd_regular_and_assumptions hp
  exact ⟨hd, hNap, hdev1, hdev2, hus, hr, hs, hpoiss, hcm,
    fun x₀ {_} hα T ↦ mmd_knownHorizon_bound hus hr hs hpoiss (hcm x₀) hα T,
    fun x₀ {_} hα ↦ mmd_knownHorizon_isBigO hus hr hs hpoiss (hcm x₀) hα, hrelint, hne, hgap⟩
end Theorem5_2_3_And_5_3
end Papers.arxiv_2610_34433
