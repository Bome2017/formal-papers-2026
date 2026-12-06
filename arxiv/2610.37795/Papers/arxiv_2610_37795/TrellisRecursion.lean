module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manan Mittal, Kanad Sarkar, Ryan M. Corey,
   John R. Buck, Andrew C. Singer, "Universal Short-Time Fourier Transform: Data-Adaptive
   Window-Length Selection for Time-Frequency Analysis", arXiv:2610.37795 (v1),
   https://arxiv.org/abs/2610.37795v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Probability.MarkovChain.ForwardFiltering
public import Papers.arxiv_2610_37795.UniversalRegret

import Mathlib.Algebra.BigOperators.Fin

/-!
# Causal Markovian Trellis Recursion and Exact State Aggregation

This module formalizes Section V-A of `arXiv:2610.37795v1` under standard Lean axioms, building
directly on `PaperLib.Probability.MarkovChain.ForwardFiltering`:

1. **Markovian Transition Kernel and Sparse Dyadic Lattice**: Krichevsky--Trofimov transition
   rates (`trellisMaintainProb`, `trellisGrowProb`, `trellisResetProb`), normalized kernel
   `trellisTransition` and stochastic matrix `trellisKernel` (`isStochasticMatrix_trellisKernel`),
   and sparse dyadic lattice `dyadicLattice`.
2. **Forward Trellis Filtering and Prior Propagation**: `uniformInitialPrior`
   (`isProbDist_uniformInitialPrior`), `frameLikelihood`, and direct bridges from
   `marginalFrameEvidence`, `filteredPosterior`, `propagatePrior`, `trellisPriorSeq`,
   `trellisPosteriorSeq`, and `markovSchedulePrior` to `ProbabilityTheory.forward*` and
   `ProbabilityTheory.markovPathWeight`.
3. **Exact State Aggregation (Theorem 3) and Section V-A Source Notes**: state aggregation
   (`prod_marginalFrameEvidence_eq_universalMixture`,
   `prod_marginalFrameEvidence_trellisTransition_eq_universalMixture`), Section V-A counterexamples
   (`sum_literalPaperPriorUpdate_ne_one`, `trellis_prod_ne_dirichlet_universalMixture`), and
   non-vacuity witness `trellisRecursion_nonvacuous`.

## Source correspondence

* `paper.tex`, Section V-A (lines 353–455):
  Eqs. (31)–(34) (`paper.tex:358-381`, `trellisMaintainProb`, `trellisGrowProb`,
  `trellisResetProb`, `trellisTransition`, `trellisKernel`, `isStochasticMatrix_trellisKernel`),
  Eq. (35) (`paper.tex:383`, `dyadicLattice`), Eqs. (36)–(40) (`paper.tex:399-436`,
  `uniformInitialPrior`, `frameLikelihood`, `marginalFrameEvidence`, `filteredPosterior`,
  `propagatePrior`, `trellisPriorSeq`, `trellisPosteriorSeq`), and Theorem 3
  (`paper.tex:438-450`, Eq. (41), `markovSchedulePrior`,
  `prod_marginalFrameEvidence_eq_universalMixture`,
  `prod_marginalFrameEvidence_trellisTransition_eq_universalMixture`).

## Formalization notes

1. **Section V-A, Eqs. (31)–(33) (`paper.tex:358-371`) and Eqs. (39)–(40) (`paper.tex:423-436`)**:
   At $s = 0$, both `maintain` ($s \to s$) and `reset` ($s \to 0$) map to $0$ (each with probability
   $1/3$ when $s_{\max} \ge 1$). Omitting the $0 \to 0$ maintain term loses mass
   $\mu_m(0) P_{\mathrm{maintain}}(0 \mid 0)$ (`sum_literalPaperPriorUpdate_ne_one`); summing all
   admissible action rates restores row-stochasticity (`isStochasticMatrix_trellisKernel`).
2. **Section V-A, Theorem 3 (`paper.tex:438-450`, Eq. (41))**:
   Conditioning on run depth $(r, g, u) = (0, s, 0)$ yields the Markovian kernel $P_T(s' \mid s)$,
   matching `markovSchedulePrior` rather than `dirichletSchedulePrior`
   (`trellis_prod_ne_dirichlet_universalMixture`).
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2610_37795

/-! ### Markovian Transition Kernel and Sparse Dyadic Lattice -/

/-- State-dependent Markovian probability of a `maintain` transition ($s \to s$). -/
noncomputable def trellisMaintainProb (s_max : ℕ) (s : Fin (s_max + 1)) : ℝ :=
  if s.1 < s_max then (1 / 3 : ℝ) / ((s.1 : ℝ) + 1)
  else ((s_max : ℝ) + 1 / 2) / ((s_max : ℝ) + 1)
/-- Definitional formula for `trellisMaintainProb`. -/
theorem trellisMaintainProb_def (s_max : ℕ) : trellisMaintainProb s_max = fun s ↦
    if s.1 < s_max then (1 / 3 : ℝ) / ((s.1 : ℝ) + 1)
    else ((s_max : ℝ) + 1 / 2) / ((s_max : ℝ) + 1) := by rfl
/-- Pointwise evaluation formula for `trellisMaintainProb`. -/
@[simp, grind =] theorem trellisMaintainProb_apply (s_max : ℕ) (s : Fin (s_max + 1)) :
    trellisMaintainProb s_max s = if s.1 < s_max then (1 / 3 : ℝ) / ((s.1 : ℝ) + 1)
      else ((s_max : ℝ) + 1 / 2) / ((s_max : ℝ) + 1) := by rfl
/-- Strict positivity of `trellisMaintainProb`. -/
theorem trellisMaintainProb_pos (s_max : ℕ) (s : Fin (s_max + 1)) :
    0 < trellisMaintainProb s_max s := by rw [trellisMaintainProb_apply]; split_ifs <;> positivity
/-- Nonnegativity of `trellisMaintainProb`. -/
theorem trellisMaintainProb_nonneg (s_max : ℕ) (s : Fin (s_max + 1)) :
    0 ≤ trellisMaintainProb s_max s := (trellisMaintainProb_pos s_max s).le

/-- State-dependent Markovian probability of a `grow` transition ($s \to s + 1$). -/
noncomputable def trellisGrowProb (s_max : ℕ) (s : Fin (s_max + 1)) : ℝ :=
  if s.1 < s_max then ((s.1 : ℝ) + 1 / 3) / ((s.1 : ℝ) + 1) else 0
/-- Definitional formula for `trellisGrowProb`. -/
theorem trellisGrowProb_def (s_max : ℕ) : trellisGrowProb s_max = fun s ↦
    if s.1 < s_max then ((s.1 : ℝ) + 1 / 3) / ((s.1 : ℝ) + 1) else 0 := by rfl
/-- Pointwise evaluation formula for `trellisGrowProb`. -/
@[simp, grind =] theorem trellisGrowProb_apply (s_max : ℕ) (s : Fin (s_max + 1)) :
    trellisGrowProb s_max s =
      if s.1 < s_max then ((s.1 : ℝ) + 1 / 3) / ((s.1 : ℝ) + 1) else 0 := by rfl
/-- Nonnegativity of `trellisGrowProb`. -/
theorem trellisGrowProb_nonneg (s_max : ℕ) (s : Fin (s_max + 1)) :
    0 ≤ trellisGrowProb s_max s := by rw [trellisGrowProb_apply]; split_ifs <;> positivity
/-- Property `trellisGrowProb_pos_of_lt` in `TrellisRecursion`. -/
theorem trellisGrowProb_pos_of_lt {s_max : ℕ} {s : Fin (s_max + 1)} (hs : s.1 < s_max) :
    0 < trellisGrowProb s_max s := by rw [trellisGrowProb_apply]; split_ifs; positivity
/-- Property `trellisGrowProb_eq_zero_of_eq` in `TrellisRecursion`. -/
theorem trellisGrowProb_eq_zero_of_eq {s_max : ℕ} {s : Fin (s_max + 1)} (hs : s.1 = s_max) :
    trellisGrowProb s_max s = 0 := by
  have hnot : ¬(s.1 < s_max) := by omega
  simp [trellisGrowProb_apply, hnot]

/-- State-dependent Markovian probability of a `reset` transition ($s \to 0$). -/
noncomputable def trellisResetProb (s_max : ℕ) (s : Fin (s_max + 1)) : ℝ :=
  if s.1 < s_max then (1 / 3 : ℝ) / ((s.1 : ℝ) + 1)
  else (1 / 2 : ℝ) / ((s_max : ℝ) + 1)
/-- Definitional formula for `trellisResetProb`. -/
theorem trellisResetProb_def (s_max : ℕ) : trellisResetProb s_max = fun s ↦
    if s.1 < s_max then (1 / 3 : ℝ) / ((s.1 : ℝ) + 1)
    else (1 / 2 : ℝ) / ((s_max : ℝ) + 1) := by rfl
/-- Pointwise evaluation formula for `trellisResetProb`. -/
@[simp, grind =] theorem trellisResetProb_apply (s_max : ℕ) (s : Fin (s_max + 1)) :
    trellisResetProb s_max s = if s.1 < s_max then (1 / 3 : ℝ) / ((s.1 : ℝ) + 1)
      else (1 / 2 : ℝ) / ((s_max : ℝ) + 1) := by rfl
/-- Strict positivity of `trellisResetProb`. -/
theorem trellisResetProb_pos (s_max : ℕ) (s : Fin (s_max + 1)) :
    0 < trellisResetProb s_max s := by rw [trellisResetProb_apply]; split_ifs <;> positivity
/-- Nonnegativity of `trellisResetProb`. -/
theorem trellisResetProb_nonneg (s_max : ℕ) (s : Fin (s_max + 1)) :
    0 ≤ trellisResetProb s_max s := (trellisResetProb_pos s_max s).le

/-- Action-level transition probabilities (`maintain`, `grow`, `reset`) sum to $1$ at every state.
-/
theorem trellisMaintainProb_add_trellisGrowProb_add_trellisResetProb
    (s_max : ℕ) (s : Fin (s_max + 1)) :
    trellisMaintainProb s_max s + trellisGrowProb s_max s + trellisResetProb s_max s = 1 := by
  simp only [trellisMaintainProb_apply, trellisGrowProb_apply, trellisResetProb_apply]
  split_ifs <;> · field_simp; ring

/-- Normalized state-to-state Markovian transition kernel $P_T(\mathrm{next} \mid s)$ summing all
admissible actions (`maintain`, `grow`, `reset`). -/
noncomputable def trellisTransition {s_max : ℕ} (s next : Fin (s_max + 1)) : ℝ :=
  (if next = s then trellisMaintainProb s_max s else 0) +
    (if next.1 = s.1 + 1 then trellisGrowProb s_max s else 0) +
    (if next.1 = 0 then trellisResetProb s_max s else 0)
/-- Definitional formula for `trellisTransition`. -/
theorem trellisTransition_def {s_max : ℕ} (s next : Fin (s_max + 1)) :
    trellisTransition s next = (if next = s then trellisMaintainProb s_max s else 0) +
      (if next.1 = s.1 + 1 then trellisGrowProb s_max s else 0) +
      (if next.1 = 0 then trellisResetProb s_max s else 0) := by rfl
/-- Pointwise evaluation formula for `trellisTransition`. -/
@[simp, grind =] theorem trellisTransition_apply {s_max : ℕ} (s next : Fin (s_max + 1)) :
    trellisTransition s next = (if next = s then trellisMaintainProb s_max s else 0) +
      (if next.1 = s.1 + 1 then trellisGrowProb s_max s else 0) +
      (if next.1 = 0 then trellisResetProb s_max s else 0) := by rfl
/-- Nonnegativity of `trellisTransition`. -/
theorem trellisTransition_nonneg {s_max : ℕ} (s next : Fin (s_max + 1)) :
    0 ≤ trellisTransition s next := by
  rw [trellisTransition_apply]
  refine add_nonneg (add_nonneg ?_ ?_) ?_ <;> split_ifs
  exacts [trellisMaintainProb_nonneg s_max s, le_rfl, trellisGrowProb_nonneg s_max s, le_rfl,
    trellisResetProb_nonneg s_max s, le_rfl]
/-- Strict positivity of `trellisTransition_self`. -/
theorem trellisTransition_self_pos {s_max : ℕ} (s : Fin (s_max + 1)) :
    0 < trellisTransition s s := by
  rw [trellisTransition_apply]
  have hm := trellisMaintainProb_pos s_max s
  have hg : 0 ≤ if s.1 = s.1 + 1 then trellisGrowProb s_max s else 0 := by
    split_ifs; exacts [trellisGrowProb_nonneg s_max s, le_rfl]
  have hr : 0 ≤ if s.1 = 0 then trellisResetProb s_max s else 0 := by
    split_ifs; exacts [trellisResetProb_nonneg s_max s, le_rfl]
  simp only [↓reduceIte]; linarith
/-- Property `trellisTransition_eq_zero_of_not_isAdmissibleTransition` in `TrellisRecursion`. -/
theorem trellisTransition_eq_zero_of_not_isAdmissibleTransition {s_max : ℕ}
    {s next : Fin (s_max + 1)} (h : ¬ isAdmissibleTransition s next) :
    trellisTransition s next = 0 := by
  rw [isAdmissibleTransition_iff, not_or, not_or] at h; rcases h with ⟨h1, h2, h3⟩
  have hne : next ≠ s := fun heq ↦ h1 (congrArg Fin.val heq)
  simp [trellisTransition_apply, hne, h2, h3]
/-- Property `trellisTransition_pos_iff_isAdmissibleTransition` in `TrellisRecursion`. -/
theorem trellisTransition_pos_iff_isAdmissibleTransition {s_max : ℕ} {s next : Fin (s_max + 1)} :
    0 < trellisTransition s next ↔ isAdmissibleTransition s next := by
  refine ⟨fun hpos ↦ by_contra fun hnot ↦ ?_, fun hadm ↦ ?_⟩
  · rw [trellisTransition_eq_zero_of_not_isAdmissibleTransition hnot] at hpos
    exact lt_irrefl 0 hpos
  · rw [isAdmissibleTransition_iff] at hadm
    have hm := trellisMaintainProb_nonneg s_max s
    have hg := trellisGrowProb_nonneg s_max s
    have hr := trellisResetProb_nonneg s_max s
    rcases hadm with h | h | h
    · have : next = s := Fin.ext h
      rw [trellisTransition_apply]; split_ifs <;> linarith [trellisMaintainProb_pos s_max s]
    · have hs : s.1 < s_max := by omega
      rw [trellisTransition_apply]; split_ifs <;> linarith [trellisGrowProb_pos_of_lt hs]
    · rw [trellisTransition_apply]; split_ifs <;> linarith [trellisResetProb_pos s_max s]

/-- Row-stochasticity of `trellisTransition`: outgoing transition probabilities sum to $1$. -/
theorem sum_trellisTransition {s_max : ℕ} (s : Fin (s_max + 1)) :
    ∑ next : Fin (s_max + 1), trellisTransition s next = 1 := by
  simp only [trellisTransition_apply, Finset.sum_add_distrib]
  have hmaint : ∑ x : Fin (s_max + 1), (if x = s then trellisMaintainProb s_max s else 0) =
      trellisMaintainProb s_max s := by simp
  have hgrow : ∑ x : Fin (s_max + 1), (if x.1 = s.1 + 1 then trellisGrowProb s_max s else 0) =
      trellisGrowProb s_max s := by
    by_cases hs : s.1 < s_max
    · have hiff : ∀ x : Fin (s_max + 1),
          (x.1 = s.1 + 1) ↔ x = ⟨s.1 + 1, Nat.add_lt_add_right hs 1⟩ :=
        fun x ↦ Fin.ext_iff (a := x) (b := ⟨s.1 + 1, Nat.add_lt_add_right hs 1⟩).symm
      simp [hiff]
    · rw [trellisGrowProb_eq_zero_of_eq (by omega)]; simp
  have hreset : ∑ x : Fin (s_max + 1), (if x.1 = 0 then trellisResetProb s_max s else 0) =
      trellisResetProb s_max s := by
    have hiff : ∀ x : Fin (s_max + 1), (x.1 = 0) ↔ x = ⟨0, Nat.zero_lt_succ s_max⟩ :=
      fun x ↦ Fin.ext_iff (a := x) (b := ⟨0, Nat.zero_lt_succ s_max⟩).symm
    simp [hiff]
  rw [hmaint, hgrow, hreset, trellisMaintainProb_add_trellisGrowProb_add_trellisResetProb]

/-- Matrix representation `trellisKernel s_max` of the Markovian trellis transition kernel. -/
noncomputable def trellisKernel (s_max : ℕ) :
    Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ :=
  Matrix.of (trellisTransition (s_max := s_max))
/-- Pointwise evaluation formula for `trellisKernel`. -/
@[simp, grind =] theorem trellisKernel_apply (s_max : ℕ) (s next : Fin (s_max + 1)) :
    trellisKernel s_max s next = trellisTransition s next := by rfl
/-- `trellisKernel s_max` is a row-stochastic matrix (`ProbabilityTheory.IsStochasticMatrix`). -/
theorem isStochasticMatrix_trellisKernel (s_max : ℕ) :
    ProbabilityTheory.IsStochasticMatrix (trellisKernel s_max) :=
  ⟨fun s next ↦ trellisTransition_nonneg s next, fun s ↦ sum_trellisTransition s⟩

instance instDecidablePredDyadicMem {s_max : ℕ} :
    DecidablePred (fun s : Fin (s_max + 1) ↦ s.1 = 0 ∨ ∃ r : ℕ, s.1 = 2 ^ r) := fun s ↦
  decidable_of_iff (s.1 = 0 ∨ ∃ r < s.1 + 1, s.1 = 2 ^ r) <|
    or_congr_right ⟨fun ⟨r, _, hr⟩ ↦ ⟨r, hr⟩,
      fun ⟨r, hr⟩ ↦ ⟨r, hr ▸ Nat.lt_succ_of_le (Nat.le_of_lt r.lt_two_pow_self), hr⟩⟩

/-- Sparse dyadic resolution state lattice $\mathbb{L}_{\mathrm{dyadic}} = \{0, 1, 2, 4, \dots,
s_{\max}\}$. -/
def dyadicLattice (s_max : ℕ) : Finset (Fin (s_max + 1)) :=
  Finset.univ.filter (fun s : Fin (s_max + 1) ↦ s.1 = 0 ∨ ∃ r : ℕ, s.1 = 2 ^ r) ∪
    {⟨s_max, Nat.lt_succ_self s_max⟩}
/-- Definitional formula for `dyadicLattice`. -/
theorem dyadicLattice_def (s_max : ℕ) : dyadicLattice s_max =
    Finset.univ.filter (fun s : Fin (s_max + 1) ↦ s.1 = 0 ∨ ∃ r : ℕ, s.1 = 2 ^ r) ∪
      {⟨s_max, Nat.lt_succ_self s_max⟩} := by rfl
/-- Property `mem_dyadicLattice_iff` in `TrellisRecursion`. -/
@[simp, grind =] theorem mem_dyadicLattice_iff {s_max : ℕ} {s : Fin (s_max + 1)} :
    s ∈ dyadicLattice s_max ↔ (s.1 = 0 ∨ ∃ r : ℕ, s.1 = 2 ^ r) ∨ s.1 = s_max := by
  simp only [dyadicLattice, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Fin.ext_iff]
/-- Property `zero_mem_dyadicLattice` in `TrellisRecursion`. -/
theorem zero_mem_dyadicLattice (s_max : ℕ) : (0 : Fin (s_max + 1)) ∈ dyadicLattice s_max := by
  rw [mem_dyadicLattice_iff]; exact Or.inl (Or.inl rfl)
/-- Property `max_mem_dyadicLattice` in `TrellisRecursion`. -/
theorem max_mem_dyadicLattice (s_max : ℕ) :
    (⟨s_max, Nat.lt_succ_self s_max⟩ : Fin (s_max + 1)) ∈ dyadicLattice s_max := by
  rw [mem_dyadicLattice_iff]; exact Or.inr rfl

/-- Cardinality of the sparse dyadic lattice $\mathbb{L}_{\mathrm{dyadic}} = \{0, 1, 2, 4, \dots,
s_{\max}\}$ is logarithmic in $s_{\max}$: $|\mathbb{L}_{\mathrm{dyadic}}| \le \lfloor \log_2
s_{\max} \rfloor + 3$. -/
theorem card_dyadicLattice_le (s_max : ℕ) :
    (dyadicLattice s_max).card ≤ Nat.log 2 s_max + 3 := by
  let endpoints : Finset (Fin (s_max + 1)) := {0, ⟨s_max, Nat.lt_succ_self s_max⟩}
  let pows : Finset (Fin (s_max + 1)) := (Finset.range (Nat.log 2 s_max + 1)).image
    (fun r ↦ ⟨min (2 ^ r) s_max, Nat.lt_succ_of_le (min_le_right _ _)⟩)
  have hsub : dyadicLattice s_max ⊆ endpoints ∪ pows := by
    intro s hs
    rw [mem_dyadicLattice_iff] at hs
    rcases hs with (hs0 | ⟨r, hr⟩) | hsm
    · have hs' : s = 0 := Fin.ext hs0
      subst hs'
      exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
    · refine Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r, ?_, ?_⟩)
      · exact Finset.mem_range.mpr (Nat.lt_succ_of_le
          (Nat.le_log_of_pow_le (by norm_num) (hr ▸ Nat.lt_succ_iff.mp s.2)))
      · refine Fin.ext ?_
        have hle : 2 ^ r ≤ s_max := hr ▸ Nat.lt_succ_iff.mp s.2
        simp [min_eq_left hle, hr]
    · exact Finset.mem_union_left _
        (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Fin.ext hsm)))
  have hend : endpoints.card ≤ 2 :=
    (Finset.card_insert_le _ _).trans (by simp)
  calc
    (dyadicLattice s_max).card ≤ (endpoints ∪ pows).card := Finset.card_le_card hsub
    _ ≤ endpoints.card + pows.card := Finset.card_union_le _ _
    _ ≤ 2 + (Finset.range (Nat.log 2 s_max + 1)).card :=
      Nat.add_le_add hend Finset.card_image_le
    _ = Nat.log 2 s_max + 3 := by rw [Finset.card_range]; omega

/-! ### Forward Trellis Filtering and Predictive Prior Propagation -/

/-- Uniform initial predictive state prior $\pi_0(s) = 1 / (s_{\max} + 1)$. -/
noncomputable def uniformInitialPrior (s_max : ℕ) : Fin (s_max + 1) → ℝ :=
  fun _ ↦ 1 / ((s_max : ℝ) + 1)
/-- Definitional formula for `uniformInitialPrior`. -/
theorem uniformInitialPrior_def (s_max : ℕ) :
    uniformInitialPrior s_max = fun _ ↦ 1 / ((s_max : ℝ) + 1) := by rfl
/-- Pointwise evaluation formula for `uniformInitialPrior`. -/
@[simp, grind =] theorem uniformInitialPrior_apply (s_max : ℕ) (s : Fin (s_max + 1)) :
    uniformInitialPrior s_max s = 1 / ((s_max : ℝ) + 1) := by rfl
/-- Strict positivity of `uniformInitialPrior`. -/
theorem uniformInitialPrior_pos (s_max : ℕ) (s : Fin (s_max + 1)) :
    0 < uniformInitialPrior s_max s := by rw [uniformInitialPrior_apply]; positivity
/-- Nonnegativity of `uniformInitialPrior`. -/
theorem uniformInitialPrior_nonneg (s_max : ℕ) (s : Fin (s_max + 1)) :
    0 ≤ uniformInitialPrior s_max s := (uniformInitialPrior_pos s_max s).le
/-- Property `sum_uniformInitialPrior_eq_one` in `TrellisRecursion`. -/
theorem sum_uniformInitialPrior_eq_one (s_max : ℕ) :
    ∑ s : Fin (s_max + 1), uniformInitialPrior s_max s = 1 := by
  simp only [uniformInitialPrior_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; exact mul_one_div_cancel (by positivity)
/-- `uniformInitialPrior s_max` is a finite probability distribution. -/
theorem isProbDist_uniformInitialPrior (s_max : ℕ) :
    ProbabilityTheory.IsProbDist (uniformInitialPrior s_max) :=
  ⟨uniformInitialPrior_nonneg s_max, sum_uniformInitialPrior_eq_one s_max⟩

/-- Local exponential frame likelihood $\exp(-\beta d_{m,s})$. -/
noncomputable def frameLikelihood {s_max : ℕ} (β : ℝ) (dm : Fin (s_max + 1) → ℝ)
    (s : Fin (s_max + 1)) : ℝ := Real.exp (-β * dm s)
/-- Definitional formula for `frameLikelihood`. -/
theorem frameLikelihood_def {s_max : ℕ} (β : ℝ) (dm : Fin (s_max + 1) → ℝ) :
    frameLikelihood β dm = fun s ↦ Real.exp (-β * dm s) := by rfl
/-- Pointwise evaluation formula for `frameLikelihood`. -/
@[simp, grind =] theorem frameLikelihood_apply {s_max : ℕ} (β : ℝ) (dm : Fin (s_max + 1) → ℝ)
    (s : Fin (s_max + 1)) : frameLikelihood β dm s = Real.exp (-β * dm s) := by rfl
/-- Strict positivity of `frameLikelihood`. -/
theorem frameLikelihood_pos {s_max : ℕ} (β : ℝ) (dm : Fin (s_max + 1) → ℝ)
    (s : Fin (s_max + 1)) : 0 < frameLikelihood β dm s := Real.exp_pos _
/-- Nonnegativity of `frameLikelihood`. -/
theorem frameLikelihood_nonneg {s_max : ℕ} (β : ℝ) (dm : Fin (s_max + 1) → ℝ)
    (s : Fin (s_max + 1)) : 0 ≤ frameLikelihood β dm s := (frameLikelihood_pos β dm s).le

/-- Marginal frame evidence $\sum_s \pi(s) \exp(-\beta d_{m,s})$, bridged to
`ProbabilityTheory.forwardExpEvidence`. -/
noncomputable abbrev marginalFrameEvidence {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) : ℝ :=
  ProbabilityTheory.forwardExpEvidence π β dm
/-- Definitional formula for `marginalFrameEvidence`. -/
theorem marginalFrameEvidence_def {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) :
    marginalFrameEvidence π β dm = ∑ s : Fin (s_max + 1), π s * frameLikelihood β dm s := by rfl
/-- Pointwise evaluation formula for `marginalFrameEvidence`. -/
@[simp, grind =] theorem marginalFrameEvidence_apply {s_max : ℕ} (π : Fin (s_max + 1) → ℝ)
    (β : ℝ) (dm : Fin (s_max + 1) → ℝ) :
    marginalFrameEvidence π β dm = ∑ s : Fin (s_max + 1), π s * frameLikelihood β dm s := by rfl
/-- Nonnegativity of `marginalFrameEvidence`. -/
theorem marginalFrameEvidence_nonneg {s_max : ℕ} {π : Fin (s_max + 1) → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (β : ℝ) (dm : Fin (s_max + 1) → ℝ) : 0 ≤ marginalFrameEvidence π β dm :=
  Finset.sum_nonneg fun s _ ↦ mul_nonneg (hπ s) (frameLikelihood_nonneg β dm s)
/-- Strict positivity of `marginalFrameEvidence`. -/
theorem marginalFrameEvidence_pos {s_max : ℕ} {π : Fin (s_max + 1) → ℝ}
    (hπ : ∀ s, 0 < π s) (β : ℝ) (dm : Fin (s_max + 1) → ℝ) : 0 < marginalFrameEvidence π β dm :=
  Finset.sum_pos (fun s _ ↦ mul_pos (hπ s) (frameLikelihood_pos β dm s)) Finset.univ_nonempty

/-- Filtered posterior distribution $\mu_m(s)$ via Bayes' rule, bridged to
`ProbabilityTheory.forwardExpPosterior`. -/
noncomputable abbrev filteredPosterior {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) (s : Fin (s_max + 1)) : ℝ :=
  ProbabilityTheory.forwardExpPosterior π β dm s
/-- Definitional formula for `filteredPosterior`. -/
theorem filteredPosterior_def {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) : filteredPosterior π β dm = fun s : Fin (s_max + 1) ↦
      (π s * frameLikelihood β dm s) / marginalFrameEvidence π β dm := by rfl
/-- Pointwise evaluation formula for `filteredPosterior`. -/
theorem filteredPosterior_apply {s_max : ℕ} (π : Fin (s_max + 1) → ℝ) (β : ℝ)
    (dm : Fin (s_max + 1) → ℝ) (s : Fin (s_max + 1)) : filteredPosterior π β dm s =
      (π s * frameLikelihood β dm s) / marginalFrameEvidence π β dm := by rfl
/-- Nonnegativity of `filteredPosterior`. -/
theorem filteredPosterior_nonneg {s_max : ℕ} {π : Fin (s_max + 1) → ℝ}
    (hπ : ∀ s, 0 ≤ π s) (β : ℝ) (dm : Fin (s_max + 1) → ℝ) (s : Fin (s_max + 1)) :
    0 ≤ filteredPosterior π β dm s :=
  div_nonneg (mul_nonneg (hπ s) (frameLikelihood_nonneg β dm s))
    (marginalFrameEvidence_nonneg hπ β dm)
/-- Strict positivity of `filteredPosterior`. -/
theorem filteredPosterior_pos {s_max : ℕ} {π : Fin (s_max + 1) → ℝ}
    (hπ : ∀ s, 0 < π s) (β : ℝ) (dm : Fin (s_max + 1) → ℝ) (s : Fin (s_max + 1)) :
    0 < filteredPosterior π β dm s :=
  div_pos (mul_pos (hπ s) (frameLikelihood_pos β dm s)) (marginalFrameEvidence_pos hπ β dm)
/-- Property `sum_filteredPosterior_eq_one` in `TrellisRecursion`. -/
theorem sum_filteredPosterior_eq_one {s_max : ℕ} {π : Fin (s_max + 1) → ℝ} {β : ℝ}
    {dm : Fin (s_max + 1) → ℝ} (hZ : 0 < marginalFrameEvidence π β dm) :
    ∑ s : Fin (s_max + 1), filteredPosterior π β dm s = 1 :=
  ProbabilityTheory.sum_forwardExpPosterior hZ.ne'

/-- Predictive prior propagation $\pi_m = \mu_m K$, bridged to
`ProbabilityTheory.forwardPriorPropagate`. -/
noncomputable abbrev propagatePrior {s_max : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ)
    (μ : Fin (s_max + 1) → ℝ) (next : Fin (s_max + 1)) : ℝ :=
  ProbabilityTheory.forwardPriorPropagate K μ next
/-- Definitional formula for `propagatePrior`. -/
theorem propagatePrior_def {s_max : ℕ} (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ)
    (μ : Fin (s_max + 1) → ℝ) :
    propagatePrior K μ = fun next : Fin (s_max + 1) ↦
      ∑ j : Fin (s_max + 1), μ j * K j next := rfl
/-- Pointwise evaluation formula for `propagatePrior`. -/
@[simp, grind =] theorem propagatePrior_apply {s_max : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (μ : Fin (s_max + 1) → ℝ)
    (next : Fin (s_max + 1)) :
    propagatePrior K μ next = ∑ j : Fin (s_max + 1), μ j * K j next := rfl
/-- Nonnegativity of `propagatePrior`. -/
theorem propagatePrior_nonneg {s_max : ℕ} {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ}
    (hK : ∀ s next, 0 ≤ K s next) {μ : Fin (s_max + 1) → ℝ} (hμ : ∀ s, 0 ≤ μ s)
    (next : Fin (s_max + 1)) : 0 ≤ propagatePrior K μ next := by
  rw [propagatePrior_apply]; exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hμ j) (hK j next)
/-- Strict positivity of `propagatePrior`. -/
theorem propagatePrior_pos {s_max : ℕ} {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ}
    (hK_nonneg : ∀ s next, 0 ≤ K s next) (hK_diag : ∀ s, 0 < K s s)
    {μ : Fin (s_max + 1) → ℝ} (hμ : ∀ s, 0 < μ s) (next : Fin (s_max + 1)) :
    0 < propagatePrior K μ next := by
  rw [propagatePrior_apply]
  exact Finset.sum_pos' (fun j _ ↦ mul_nonneg (hμ j).le (hK_nonneg j next))
    ⟨next, Finset.mem_univ next, mul_pos (hμ next) (hK_diag next)⟩
/-- Property `sum_propagatePrior_eq` in `TrellisRecursion`. -/
theorem sum_propagatePrior_eq {s_max : ℕ} {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ}
    (hK : ∀ s, ∑ next : Fin (s_max + 1), K s next = 1) (μ : Fin (s_max + 1) → ℝ) :
    ∑ next : Fin (s_max + 1), propagatePrior K μ next = ∑ s : Fin (s_max + 1), μ s :=
  ProbabilityTheory.sum_forwardPriorPropagate hK μ

/-- Explicit reset-state predictive prior update under `trellisKernel` at $\mathrm{next} = 0$. -/
theorem propagatePrior_trellisTransition_zero {s_max : ℕ} (μ : Fin (s_max + 1) → ℝ) :
    propagatePrior (trellisKernel s_max) μ ⟨0, Nat.zero_lt_succ s_max⟩ =
      μ ⟨0, Nat.zero_lt_succ s_max⟩ * trellisMaintainProb s_max ⟨0, Nat.zero_lt_succ s_max⟩ +
      ∑ j : Fin (s_max + 1), μ j * trellisResetProb s_max j := by
  simp [trellisKernel_apply, trellisTransition_apply, mul_add, Finset.sum_add_distrib, mul_ite,
    eq_comm]

/-- Explicit step predictive prior update under `trellisKernel` for
$0 < \mathrm{next} \le s_{\max}$. -/
theorem propagatePrior_trellisTransition_of_pos {s_max : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (next : Fin (s_max + 1)) (hpos : 0 < next.1) :
    propagatePrior (trellisKernel s_max) μ next = μ next * trellisMaintainProb s_max next +
        μ ⟨next.1 - 1, by omega⟩ * trellisGrowProb s_max ⟨next.1 - 1, by omega⟩ := by
  have hne0 : next.1 ≠ 0 := Nat.ne_of_gt hpos
  have hm : ∀ x : Fin (s_max + 1), (next = x) ↔ x = next := fun _ ↦ eq_comm
  have hg : ∀ x : Fin (s_max + 1), (next.1 = x.1 + 1) ↔ x = ⟨next.1 - 1, by omega⟩ := by
    intro x; rw [Fin.ext_iff]; dsimp; omega
  simp [trellisKernel_apply, trellisTransition_apply, hne0, mul_add, Finset.sum_add_distrib,
    mul_ite, hm, hg]

/-- Propagating a unit-sum posterior $\mu$ through `trellisKernel` yields a unit-sum prior. -/
theorem sum_propagatePrior_trellisTransition_eq_one {s_max : ℕ} {μ : Fin (s_max + 1) → ℝ}
    (hμ : ∑ s : Fin (s_max + 1), μ s = 1) :
    ∑ next : Fin (s_max + 1), propagatePrior (trellisKernel s_max) μ next = 1 :=
  (sum_propagatePrior_eq (fun s ↦ sum_trellisTransition s) μ).trans hμ

/-- Recursive sequence of predictive priors $\pi_m$, bridged to `ProbabilityTheory.forwardPriorSeq`.
-/
noncomputable abbrev trellisPriorSeq {s_max M : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) : ℕ → Fin (s_max + 1) → ℝ :=
  ProbabilityTheory.forwardPriorSeq K π₀ β d
/-- Property `trellisPriorSeq_zero` in `TrellisRecursion`. -/
@[simp, grind =] theorem trellisPriorSeq_zero {s_max M : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) : trellisPriorSeq K π₀ β d 0 = π₀ := rfl
/-- Property `trellisPriorSeq_succ_of_lt` in `TrellisRecursion`. -/
theorem trellisPriorSeq_succ_of_lt {s_max M : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) {m : ℕ} (hm : m < M) :
    trellisPriorSeq K π₀ β d (m + 1) =
      propagatePrior K (filteredPosterior (trellisPriorSeq K π₀ β d m) β (d ⟨m, hm⟩)) := by
  rw [trellisPriorSeq, ProbabilityTheory.forwardPriorSeq_succ,
    ProbabilityTheory.forwardPosteriorSeq_apply_lt K π₀ β d m hm]
/-- Strict positivity of `trellisPriorSeq`. -/
theorem trellisPriorSeq_pos {s_max M : ℕ}
    {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ} (hK_nonneg : ∀ s next, 0 ≤ K s next)
    (hK_diag : ∀ s, 0 < K s s) {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 < π₀ s)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) (m : ℕ) (s : Fin (s_max + 1)) :
    0 < trellisPriorSeq K π₀ β d m s := by
  induction m generalizing s with
  | zero => exact hπ₀ s
  | succ m ih =>
      rw [trellisPriorSeq, ProbabilityTheory.forwardPriorSeq_succ]
      exact propagatePrior_pos hK_nonneg hK_diag (filteredPosterior_pos ih β _) s
/-- Property `sum_trellisPriorSeq_trellisTransition_eq_one` in `TrellisRecursion`. -/
theorem sum_trellisPriorSeq_trellisTransition_eq_one {s_max M : ℕ}
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ProbabilityTheory.IsProbDist π₀) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) (m : ℕ) :
    ∑ s : Fin (s_max + 1), trellisPriorSeq (trellisKernel s_max) π₀ β d m s = 1 :=
  (ProbabilityTheory.isProbDist_forwardPriorSeq (isStochasticMatrix_trellisKernel s_max) hπ₀ β d
    m).sum_eq_one

/-- Sequence of filtered posteriors $\mu_m$, bridged to `ProbabilityTheory.forwardPosteriorSeq`. -/
noncomputable abbrev trellisPosteriorSeq {s_max M : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) (m : Fin M) : Fin (s_max + 1) → ℝ :=
  ProbabilityTheory.forwardPosteriorSeq K π₀ β d m.1
/-- Definitional formula for `trellisPosteriorSeq`. -/
theorem trellisPosteriorSeq_def {s_max M : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) (m : Fin M) :
    trellisPosteriorSeq K π₀ β d m =
      filteredPosterior (trellisPriorSeq K π₀ β d m.1) β (d m) :=
  ProbabilityTheory.forwardPosteriorSeq_apply_fin K π₀ β d m
/-- Pointwise evaluation formula for `trellisPosteriorSeq`. -/
@[simp, grind =] theorem trellisPosteriorSeq_apply {s_max M : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) (m : Fin M) (s : Fin (s_max + 1)) :
    trellisPosteriorSeq K π₀ β d m s =
      filteredPosterior (trellisPriorSeq K π₀ β d m.1) β (d m) s := by
  rw [trellisPosteriorSeq_def]
/-- Strict positivity of `trellisPosteriorSeq`. -/
theorem trellisPosteriorSeq_pos {s_max M : ℕ}
    {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ} (hK_nonneg : ∀ s next, 0 ≤ K s next)
    (hK_diag : ∀ s, 0 < K s s) {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 < π₀ s)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) (m : Fin M) (s : Fin (s_max + 1)) :
    0 < trellisPosteriorSeq K π₀ β d m s := by
  rw [trellisPosteriorSeq_apply]
  exact filteredPosterior_pos (trellisPriorSeq_pos hK_nonneg hK_diag hπ₀ β d m.1) β (d m) s
/-- Property `sum_trellisPosteriorSeq_eq_one` in `TrellisRecursion`. -/
theorem sum_trellisPosteriorSeq_eq_one {s_max M : ℕ}
    {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ} (hK_nonneg : ∀ s next, 0 ≤ K s next)
    (hK_diag : ∀ s, 0 < K s s) {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ∀ s, 0 < π₀ s)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) (m : Fin M) :
    ∑ s : Fin (s_max + 1), trellisPosteriorSeq K π₀ β d m s = 1 := by
  simp only [trellisPosteriorSeq_apply]
  exact sum_filteredPosterior_eq_one
    (marginalFrameEvidence_pos (trellisPriorSeq_pos hK_nonneg hK_diag hπ₀ β d m.1) β (d m))

/-! ### Exact State Aggregation on the Memory Trellis -/

/-- Markovian trellis schedule prior $\pi_0(s_1) \prod_{i=0}^{M-2} K(s_{i+1}, s_{i+2})$, bridged to
`ProbabilityTheory.markovPathWeight`. -/
noncomputable abbrev markovSchedulePrior {s_max M : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ)
    (τ : Fin M → Fin (s_max + 1)) : ℝ :=
  ProbabilityTheory.markovPathWeight K π₀ τ
/-- Definitional formula for `markovSchedulePrior`. -/
theorem markovSchedulePrior_def {s_max M : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ) :
    markovSchedulePrior K π₀ = fun τ : Fin M → Fin (s_max + 1) ↦ if hM : 0 < M then
        π₀ (τ ⟨0, hM⟩) * ∏ i : Fin (M - 1), K (τ ⟨i.1, by omega⟩) (τ ⟨i.1 + 1, by omega⟩)
      else 1 := rfl
/-- Pointwise evaluation formula for `markovSchedulePrior`. -/
@[simp, grind =] theorem markovSchedulePrior_apply {s_max M : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ)
    (τ : Fin M → Fin (s_max + 1)) :
    markovSchedulePrior K π₀ τ = if hM : 0 < M then
        π₀ (τ ⟨0, hM⟩) * ∏ i : Fin (M - 1), K (τ ⟨i.1, by omega⟩) (τ ⟨i.1 + 1, by omega⟩)
      else 1 := rfl
/-- Property `markovSchedulePrior_succ` in `TrellisRecursion`. -/
theorem markovSchedulePrior_succ {s_max r : ℕ}
    (K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ) (π₀ : Fin (s_max + 1) → ℝ)
    (τ : Fin (r + 1) → Fin (s_max + 1)) :
    markovSchedulePrior K π₀ τ =
      π₀ (τ 0) * ∏ i : Fin r, K (τ ⟨i.1, by omega⟩) (τ ⟨i.1 + 1, by omega⟩) := by
  rw [markovSchedulePrior_apply]; split_ifs with hM; exacts [rfl, absurd (Nat.zero_lt_succ r) hM]
/-- Property `markovSchedulePrior_eq_zero_of_not_isAdmissibleSchedule` in `TrellisRecursion`. -/
theorem markovSchedulePrior_eq_zero_of_not_isAdmissibleSchedule {s_max M : ℕ}
    {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ}
    (hK_adm : ∀ s next, ¬ isAdmissibleTransition s next → K s next = 0)
    (π₀ : Fin (s_max + 1) → ℝ) {τ : Fin M → Fin (s_max + 1)} (hnot : ¬ IsAdmissibleSchedule τ) :
    markovSchedulePrior K π₀ τ = 0 := by
  rw [isAdmissibleSchedule_iff_fin, not_forall] at hnot
  rcases hnot with ⟨i, hi⟩
  have hM : 0 < M := by have := i.2; omega
  exact ProbabilityTheory.markovPathWeight_eq_zero_of_edge_zero π₀ hM ⟨i, hK_adm _ _ hi⟩

instance {s_max M : ℕ} :
    DecidablePred
      (ProbabilityTheory.IsAdmissiblePath (@isAdmissibleTransition s_max) (M := M)) :=
  fun τ ↦ decidable_of_iff
    (∀ i : Fin (M - 1), isAdmissibleTransition (τ ⟨i.1, by omega⟩) (τ ⟨i.1 + 1, by omega⟩))
    (ProbabilityTheory.isAdmissiblePath_iff (@isAdmissibleTransition s_max) τ).symm

/-- Bridge equating `admissibleSchedules s_max M` to
`Finset.univ.filter (ProbabilityTheory.IsAdmissiblePath isAdmissibleTransition)`. -/
theorem admissibleSchedules_eq_filter_isAdmissiblePath (s_max M : ℕ) :
    admissibleSchedules s_max M =
      Finset.univ.filter (ProbabilityTheory.IsAdmissiblePath (@isAdmissibleTransition s_max)) := by
  ext τ
  simp only [mem_admissibleSchedules, isAdmissibleSchedule_iff_fin, Finset.mem_filter,
    Finset.mem_univ, true_and, ProbabilityTheory.isAdmissiblePath_iff]

/-- Exact state aggregation on the memory trellis (Theorem 3): for any row-stochastic matrix $K$
supported on causally admissible transitions and initial distribution $\pi_0$, the product of
marginal frame evidences equals `universalMixture (markovSchedulePrior K π₀) β d`. -/
theorem prod_marginalFrameEvidence_eq_universalMixture {s_max M : ℕ}
    {K : Matrix (Fin (s_max + 1)) (Fin (s_max + 1)) ℝ}
    (hK : ProbabilityTheory.IsStochasticMatrix K)
    (hK_adm : ∀ s next, ¬ isAdmissibleTransition s next → K s next = 0)
    {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ProbabilityTheory.IsProbDist π₀) (β : ℝ)
    (d : Fin M → Fin (s_max + 1) → ℝ) :
    (∏ m : Fin M, marginalFrameEvidence (trellisPriorSeq K π₀ β d m.1) β (d m)) =
      universalMixture (markovSchedulePrior K π₀) β d := by
  have hagg := ProbabilityTheory.prod_forwardExpEvidence_eq_sum_admissible
    hK hπ₀ β d (@isAdmissibleTransition s_max) hK_adm
  simpa [admissibleSchedules_eq_filter_isAdmissiblePath] using hagg

/-- Exact state aggregation specialized to `trellisKernel`: the product of marginal frame evidences
equals `universalMixture (markovSchedulePrior (trellisKernel s_max) π₀) β d`. -/
theorem prod_marginalFrameEvidence_trellisTransition_eq_universalMixture
    {s_max M : ℕ} {π₀ : Fin (s_max + 1) → ℝ} (hπ₀ : ProbabilityTheory.IsProbDist π₀)
    (β : ℝ) (d : Fin M → Fin (s_max + 1) → ℝ) :
    (∏ m : Fin M,
        marginalFrameEvidence (trellisPriorSeq (trellisKernel s_max) π₀ β d m.1) β (d m)) =
      universalMixture (markovSchedulePrior (trellisKernel s_max) π₀) β d :=
  prod_marginalFrameEvidence_eq_universalMixture (isStochasticMatrix_trellisKernel s_max)
    (fun _ _ ↦ trellisTransition_eq_zero_of_not_isAdmissibleTransition) hπ₀ β d

/-! ### Source-Note Counterexamples for Section V-A -/

/-- Unmerged prior update formula separating $s = 0$ reset sum and $s > 0$ maintain-plus-grow
step without adding the $0 \to 0$ maintain term $\mu(0) P_T(0 \mid 0)$. -/
noncomputable def literalPaperPriorUpdate {s_max : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (s : Fin (s_max + 1)) : ℝ :=
  if s.1 = 0 then ∑ j : Fin (s_max + 1), μ j * trellisResetProb s_max j
  else μ s * trellisMaintainProb s_max s +
      μ ⟨s.1 - 1, by omega⟩ * trellisGrowProb s_max ⟨s.1 - 1, by omega⟩
/-- Definitional formula for `literalPaperPriorUpdate`. -/
theorem literalPaperPriorUpdate_def {s_max : ℕ} (μ : Fin (s_max + 1) → ℝ) :
    literalPaperPriorUpdate μ = fun s : Fin (s_max + 1) ↦ if s.1 = 0 then
        ∑ j : Fin (s_max + 1), μ j * trellisResetProb s_max j
      else μ s * trellisMaintainProb s_max s +
          μ ⟨s.1 - 1, by omega⟩ * trellisGrowProb s_max ⟨s.1 - 1, by omega⟩ := by rfl
/-- Pointwise evaluation formula for `literalPaperPriorUpdate`. -/
@[simp, grind =] theorem literalPaperPriorUpdate_apply {s_max : ℕ} (μ : Fin (s_max + 1) → ℝ)
    (s : Fin (s_max + 1)) :
    literalPaperPriorUpdate μ s = if s.1 = 0 then
        ∑ j : Fin (s_max + 1), μ j * trellisResetProb s_max j
      else μ s * trellisMaintainProb s_max s +
          μ ⟨s.1 - 1, by omega⟩ * trellisGrowProb s_max ⟨s.1 - 1, by omega⟩ := by rfl

/-- Property `sum_literalPaperPriorUpdate_eq` in `TrellisRecursion`. -/
theorem sum_literalPaperPriorUpdate_eq {s_max : ℕ} (μ : Fin (s_max + 1) → ℝ) :
    ∑ s : Fin (s_max + 1), literalPaperPriorUpdate μ s = (∑ s : Fin (s_max + 1), μ s) -
        μ ⟨0, Nat.zero_lt_succ s_max⟩ * trellisMaintainProb s_max ⟨0, Nat.zero_lt_succ s_max⟩ := by
  have hpoint : ∀ s : Fin (s_max + 1), literalPaperPriorUpdate μ s =
        propagatePrior (trellisKernel s_max) μ s - if s = ⟨0, Nat.zero_lt_succ s_max⟩ then
            μ ⟨0, Nat.zero_lt_succ s_max⟩ * trellisMaintainProb s_max ⟨0, Nat.zero_lt_succ s_max⟩
          else 0 := fun s ↦ by
    by_cases hs : s.1 = 0
    · obtain rfl : s = ⟨0, Nat.zero_lt_succ s_max⟩ := Fin.ext hs
      rw [literalPaperPriorUpdate_apply, propagatePrior_trellisTransition_zero]; simp
    · have hne : s ≠ 0 := fun h ↦ hs (congrArg Fin.val h)
      rw [literalPaperPriorUpdate_apply,
        propagatePrior_trellisTransition_of_pos μ s (Nat.pos_of_ne_zero hs)]
      simp [hs, hne]
  simp_rw [hpoint, Finset.sum_sub_distrib]
  rw [sum_propagatePrior_eq (K := trellisKernel s_max) (fun s ↦ sum_trellisTransition s) μ]
  simp

/-- Source-note counterexample for unmerged $0 \to 0$ maintain/reset mass: at $s_{\max} = 1$ and
uniform $\mu$, `literalPaperPriorUpdate` sums to $5/6 \ne 1$. -/
theorem sum_literalPaperPriorUpdate_ne_one :
    ∑ s : Fin 2, literalPaperPriorUpdate (uniformInitialPrior 1) s = 5 / 6 ∧
      ∑ s : Fin 2, literalPaperPriorUpdate (uniformInitialPrior 1) s ≠ 1 := by
  have hval : ∑ s : Fin 2, literalPaperPriorUpdate (uniformInitialPrior 1) s = 5 / 6 := by
    rw [sum_literalPaperPriorUpdate_eq (s_max := 1), sum_uniformInitialPrior_eq_one 1,
      uniformInitialPrior_apply, trellisMaintainProb_apply]
    norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- Nonnegative 2-frame, 2-state loss matrix ($s_{\max} = 1, M = 2$): $d_{1,1} = 1$ and $0$
elsewhere. -/
def discrepancyCounterexampleLoss (m : Fin 2) (s : Fin 2) : ℝ :=
  if m.1 = 1 ∧ s.1 = 1 then 1 else 0
/-- Nonnegativity of `discrepancyCounterexampleLoss`. -/
theorem discrepancyCounterexampleLoss_nonneg (m : Fin 2) (s : Fin 2) :
    0 ≤ discrepancyCounterexampleLoss m s := by
  rw [discrepancyCounterexampleLoss]; split_ifs <;> norm_num

private def finTwoEquiv (α : Type*) : (Fin 2 → α) ≃ α × α where
  toFun τ := (τ 0, τ 1)
  invFun p := fun i ↦ if i.1 = 0 then p.1 else p.2
  left_inv τ := by ext i; fin_cases i <;> rfl
  right_inv p := by ext <;> rfl

/-- Evaluation of the 2-frame Markovian trellis evidence product on
`discrepancyCounterexampleLoss`: equals $(11 + 13 e^{-1}) / 24$. -/
theorem prod_marginalFrameEvidence_discrepancyCounterexampleLoss :
    (∏ m : Fin 2, marginalFrameEvidence
        (trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1
          discrepancyCounterexampleLoss m.1)
        1 (discrepancyCounterexampleLoss m)) = (11 + 13 * Real.exp (-1)) / 24 := by
  rw [prod_marginalFrameEvidence_trellisTransition_eq_universalMixture
    (isProbDist_uniformInitialPrior 1) 1 discrepancyCounterexampleLoss, universalMixture_apply]
  have hsub : ∑ τ ∈ admissibleSchedules 1 2,
          markovSchedulePrior (trellisKernel 1) (uniformInitialPrior 1) τ *
            pathLikelihood 1 discrepancyCounterexampleLoss τ =
        ∑ τ : Fin 2 → Fin 2,
          markovSchedulePrior (trellisKernel 1) (uniformInitialPrior 1) τ *
            pathLikelihood 1 discrepancyCounterexampleLoss τ := by
    refine Finset.sum_subset (Finset.subset_univ _) fun τ _ hnot ↦ ?_
    rw [mem_admissibleSchedules] at hnot
    rw [markovSchedulePrior_eq_zero_of_not_isAdmissibleSchedule (K := trellisKernel 1)
      (fun _ _ ↦ trellisTransition_eq_zero_of_not_isAdmissibleTransition)
      (uniformInitialPrior 1) hnot, zero_mul]
  rw [hsub]
  refine (Fintype.sum_equiv (finTwoEquiv (Fin 2)) _ (fun p : Fin 2 × Fin 2 ↦
      uniformInitialPrior 1 p.1 * trellisTransition p.1 p.2 *
        (frameLikelihood 1 (discrepancyCounterexampleLoss 0) p.1 *
          frameLikelihood 1 (discrepancyCounterexampleLoss 1) p.2)) fun τ ↦ ?_).trans ?_
  · rw [markovSchedulePrior_succ, Fin.prod_univ_one, pathLikelihood_apply, cumulativeLoss_apply,
      Fin.sum_univ_two, mul_add, Real.exp_add]; rfl
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [uniformInitialPrior_apply, trellisTransition_apply, trellisMaintainProb_apply,
      trellisGrowProb_apply, trellisResetProb_apply, frameLikelihood_apply,
      discrepancyCounterexampleLoss]
    norm_num; ring

/-- Evaluation of the 2-frame Dirichlet-multinomial mixture on `discrepancyCounterexampleLoss`:
equals $(8 + 8 e^{-1}) / 24$. -/
theorem universalMixture_dirichletSchedulePrior_discrepancyCounterexampleLoss :
    universalMixture (dirichletSchedulePrior (by decide : 0 < 2) (uniformInitialPrior 1)) 1
      discrepancyCounterexampleLoss = (8 + 8 * Real.exp (-1)) / 24 := by
  have hadm : admissibleSchedules 1 2 = Finset.univ := by
    ext τ; simp only [mem_admissibleSchedules, Finset.mem_univ, iff_true,
      isAdmissibleSchedule_iff_fin]
    intro i; obtain rfl : i = ⟨0, by decide⟩ := Fin.ext (by omega)
    change isAdmissibleTransition (τ 0) (τ 1)
    rcases Fin.eq_zero_or_eq_succ (τ 0) with h0 | ⟨j0, hj0⟩ <;>
      rcases Fin.eq_zero_or_eq_succ (τ 1) with h1 | ⟨j1, hj1⟩
    · simp [h1]
    · obtain rfl : j1 = 0 := Fin.ext (by omega); rw [isAdmissibleTransition_iff, h0, hj1]; decide
    · simp [h1]
    · obtain rfl : j0 = 0 := Fin.ext (by omega); obtain rfl : j1 = 0 := Fin.ext (by omega)
      rw [isAdmissibleTransition_iff, hj0, hj1]; decide
  have hprior : ∀ τ : Fin 2 → Fin 2,
      dirichletSchedulePrior (by decide : 0 < 2) (uniformInitialPrior 1) τ = 1 / 6 := by
    intro τ; rw [dirichletSchedulePrior_apply, uniformInitialPrior_apply, prod_transitionAction]
    have hG2 : Real.Gamma (2 : ℝ) = 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.Gamma_add_one one_ne_zero, Real.Gamma_one,
        mul_one]
    have hG13 : Real.Gamma (1 / 3 : ℝ) ≠ 0 := (Real.Gamma_pos_of_pos (by norm_num)).ne'
    have hratio1 : Real.Gamma ((1 : ℝ) + 1 / 3) / Real.Gamma (1 / 3) = 1 / 3 := by
      rw [add_comm (1 : ℝ), Real.Gamma_add_one (by norm_num), mul_div_cancel_right₀ _ hG13]
    have hcnt := actionCount_reset_add_grow_add_maintain τ
    rcases (by omega : actionCount τ .reset = 1 ∧ actionCount τ .grow = 0 ∧
        actionCount τ .maintain = 0 ∨ actionCount τ .reset = 0 ∧ actionCount τ .grow = 1 ∧
        actionCount τ .maintain = 0 ∨ actionCount τ .reset = 0 ∧ actionCount τ .grow = 0 ∧
        actionCount τ .maintain = 1) with ⟨hr, hg, hm⟩ | ⟨hr, hg, hm⟩ | ⟨hr, hg, hm⟩ <;>
      { rw [hr, hg, hm]; push_cast; rw [hG2, zero_add, div_self hG13, hratio1]; norm_num }
  rw [universalMixture_apply, hadm]; simp_rw [hprior, ← Finset.mul_sum]
  have hsum : (∑ τ : Fin 2 → Fin 2, pathLikelihood 1 discrepancyCounterexampleLoss τ) =
        2 + 2 * Real.exp (-1) := by
    refine (Fintype.sum_equiv (finTwoEquiv (Fin 2)) _ (fun p : Fin 2 × Fin 2 ↦
        frameLikelihood 1 (discrepancyCounterexampleLoss 0) p.1 *
          frameLikelihood 1 (discrepancyCounterexampleLoss 1) p.2) fun τ ↦ ?_).trans ?_
    · rw [pathLikelihood_apply, cumulativeLoss_apply, Fin.sum_univ_two, mul_add, Real.exp_add]; rfl
    · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      simp only [frameLikelihood_apply, discrepancyCounterexampleLoss]; norm_num; ring
  rw [hsum]; ring

/-- Source-note counterexample for Theorem 3: at $s_{\max} = 1, M = 2, \beta = 1$, the forward
trellis evidence product differs from the Dirichlet-multinomial universal mixture. -/
theorem trellis_prod_ne_dirichlet_universalMixture :
    (∏ m : Fin 2, marginalFrameEvidence
        (trellisPriorSeq (trellisKernel 1) (uniformInitialPrior 1) 1
          discrepancyCounterexampleLoss m.1)
        1 (discrepancyCounterexampleLoss m)) ≠
      universalMixture (dirichletSchedulePrior (by decide : 0 < 2) (uniformInitialPrior 1)) 1
        discrepancyCounterexampleLoss := by
  rw [prod_marginalFrameEvidence_discrepancyCounterexampleLoss,
    universalMixture_dirichletSchedulePrior_discrepancyCounterexampleLoss]
  linarith [Real.exp_pos (-1)]

/-! ### Non-Vacuity Witness -/

/-- Non-vacuity witness instantiating `ProbabilityTheory.IsStochasticMatrix (trellisKernel 2)`,
`ProbabilityTheory.IsProbDist (uniformInitialPrior 2)`, and
`prod_marginalFrameEvidence_trellisTransition_eq_universalMixture`. -/
theorem trellisRecursion_nonvacuous :
    ∃ (π₀ : Fin 3 → ℝ) (d : Fin 2 → Fin 3 → ℝ),
      ProbabilityTheory.IsStochasticMatrix (trellisKernel 2) ∧ ProbabilityTheory.IsProbDist π₀ ∧
      (∏ m : Fin 2,
        marginalFrameEvidence (trellisPriorSeq (trellisKernel 2) π₀ 1 d m.1) 1 (d m)) =
        universalMixture (markovSchedulePrior (trellisKernel 2) π₀) 1 d := by
  let d : Fin 2 → Fin 3 → ℝ := fun m s ↦ ((m.1 : ℝ) + 1) * ((s.1 : ℝ) + 1)
  exact ⟨uniformInitialPrior 2, d, isStochasticMatrix_trellisKernel 2,
    isProbDist_uniformInitialPrior 2,
    prod_marginalFrameEvidence_trellisTransition_eq_universalMixture
      (isProbDist_uniformInitialPrior 2) 1 d⟩

attribute [nolint defsWithUnderscore]
  trellisMaintainProb trellisGrowProb trellisResetProb trellisTransition trellisKernel
  instDecidablePredDyadicMem dyadicLattice uniformInitialPrior frameLikelihood
  marginalFrameEvidence filteredPosterior propagatePrior trellisPriorSeq trellisPosteriorSeq
  markovSchedulePrior instDecidablePredForallFinHAddNatOfNatIsAdmissiblePathIsAdmissibleTransition
  literalPaperPriorUpdate discrepancyCounterexampleLoss

end Papers.arxiv_2610_37795
