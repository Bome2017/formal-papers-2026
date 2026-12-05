module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Stan van Hoesel, Valentin
   Michaux, "Optimization and complexity of inertia-type bounds on the independence and
   chromatic numbers of graph powers", arXiv:2605.00524, https://arxiv.org/abs/2605.00524.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_00524.ChiComplexity

import Papers.arxiv_2605_00524.MilpImprovements

/-!
# $\mathcal{O}(n \log n)$ Quadratic Algorithm for the Second Inertia-Type Bound
(`arXiv:2605.00524v3`)

This module formalizes Theorem 4.7 and Appendix B.2.2 (Algorithm 1) of Aida Abiad, Stan van
Hoesel, and Valentin Michaux, *Optimization and complexity of inertia-type bounds on the
independence and chromatic numbers of graph powers* (`arXiv:2605.00524v3`):

1. **Trace-zero quadratic normalization**:
   for $p(x) = a_0 + a_1 x + a_2 x^2 \in \mathbb{R}_2[x]$ satisfying $\sum_{i=1}^n p(\lambda_i) = 0$
   on a nonempty finite graph $G$, $\sum_i \lambda_i = 0$ and $\sum_i \lambda_i^2 = 2|E(G)|$ imply
   $$a_0 = -\frac{2|E(G)|}{|V|}\,a_2.$$
2. **Breakpoint list and MergeSort sweep (`chiBreakpoints`, `chiSolveTwoCost`)**:
   each nonzero distinct eigenvalue $\theta_j \neq 0$ generates a breakpoint
   `((twoEN - θ_j^2) / θ_j, m_j, decide (0 < θ_j))` of total length $\le d + 1 \le |V|$.
   `chiSolveTwoCost` sorts the breakpoints via `HyperplaneArrangement.mergeSortCost`
   in $\mathcal{O}(n \log n)$ comparisons, groups coinciding breakpoints linearly, sweeps across
   every open interval and breakpoint tracking $(n_+(p_a), n_-(p_a))$ while evaluating
   `chiSolveOneCountsCost` (accounting for both $p_a$ and $-p_a$), and combines with
   `chiSolveOneCost` for the linear boundary case $a_2 = 0$.
3. **Exactness and $\mathcal{O}(n \log n)$ bound**:
   `chiSolveTwo_eq` proves `G.chiSolveTwo = G.chiInertiaPolyOpt 2`, and
   `chiSolveTwoOps_le` establishes `G.chiSolveTwoOps ≤ chiTwoOpsCoeff *
   (Fintype.card V + 1) * (Nat.clog 2 (Fintype.card V + 1) + 1)`.
4. **Concrete `[Nontrivial]` witnesses**: exact evaluations on $K_3$, $C_4$, and $P_3$.

## Main declarations

* **Trace-zero quadratic normalization**:
  `sum_sq_adjEigenvalues_eq_two_mul_card_edgeFinset`,
  `coeff_zero_eq_neg_two_mul_card_edges_div_card_mul_coeff_two`.
* **Breakpoints and $\mathcal{O}(n \log n)$ sweep**:
  `chiBreakpoints`, `chiBreakpoints_def`,
  `length_chiBreakpoints_le`, `chiSolveTwoCost`,
  `chiSolveTwoCost_def`, `chiSolveTwo`, `chiSolveTwo_def`,
  `chiSolveTwoOps`, `chiSolveTwoOps_def`, `chiTwoOpsCoeff`,
  `chiSolveTwoCost_ops_le`, `chiSolveTwoOps_le`,
  `chiSolveTwo_eq`.
* **Concrete witnesses**: `chiSolveTwo_completeGraph_fin_three`,
  `chiSolveTwo_cycleGraph_four`, `chiSolveTwo_pathGraph_three`.

## Source correspondence

* `FinalPaper.tex` (`arXiv:2605.00524v3`), Section 4.3 (Theorem 4.7) and Appendix B.2.2
  (Algorithm 1):
  - Trace-zero identity $a_0 = -(2|E(G)|/n)a_2$:
    `sum_sq_adjEigenvalues_eq_two_mul_card_edgeFinset`,
    `coeff_zero_eq_neg_two_mul_card_edges_div_card_mul_coeff_two`.
  - Normalized quadratic $p_a(x) = x^2 + ax - 2|E(G)|/n$ and breakpoint set:
    `chiBreakpoints`, `length_chiBreakpoints_le`.
  - MergeSort + linear breakpoint/interval sweep, exactness, and
    $\mathcal{O}(n \log n)$ post-preprocessing time: `chiSolveTwoCost`,
    `chiSolveTwo_eq`, `chiSolveTwoCost_ops_le`,
    `chiSolveTwoOps_le`.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2605_00524

open SimpleGraph

/-! ### 1. Trace-Zero Quadratic Normalization -/

section Normalization

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Sum of squared adjacency eigenvalues equals $2|E(G)|$:
$\sum_i \lambda_i^2 = \mathrm{tr}(A^2) = 2|E(G)|$. -/
theorem sum_sq_adjEigenvalues_eq_two_mul_card_edgeFinset (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    ∑ i : Fin (Fintype.card V), G.adjEigenvalues i ^ 2 = 2 * (G.edgeFinset.card : ℝ) := by
  have htr := G.trace_aeval_adjMatrix_eq_sum_eval_adjEigenvalues (Polynomial.X ^ 2)
  simp only [Polynomial.eval_pow, Polynomial.eval_X, map_pow, Polynomial.aeval_X,
    Matrix.trace, Matrix.diag_apply, adjMatrix_sq_apply_self] at htr
  rw [← htr, ← Nat.cast_sum, G.sum_degrees_eq_twice_card_edges, Nat.cast_mul, Nat.cast_ofNat]

private lemma eq_quadratic_of_natDegree_le_two {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    p = Polynomial.C (p.coeff 0) + Polynomial.C (p.coeff 1) * Polynomial.X +
      Polynomial.C (p.coeff 2) * Polynomial.X ^ 2 := by
  obtain ⟨a, rfl⟩ := exists_coeffPoly_eq_of_natDegree_le hp
  rw [coeff_coeffPoly, coeff_coeffPoly, coeff_coeffPoly, coeffPoly_def, Fin.sum_univ_three]
  simp [add_assoc]

/-- Trace-zero quadratic normalization: for $p \in \mathbb{R}_2[x]$ with
$\sum_i p(\lambda_i) = 0$ on a nonempty graph, $a_0 = -(2|E(G)| / |V|)\,a_2$. -/
theorem coeff_zero_eq_neg_two_mul_card_edges_div_card_mul_coeff_two [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ[X]} (hp : p.natDegree ≤ 2)
    (hsum : ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0) :
    p.coeff 0 = -(2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ)) * p.coeff 2 := by
  have hquad := eq_quadratic_of_natDegree_le_two hp
  have hev : ∀ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) =
      p.coeff 0 + p.coeff 1 * G.adjEigenvalues i + p.coeff 2 * G.adjEigenvalues i ^ 2 := fun i ↦ by
    conv_lhs => rw [hquad]; simp
  simp_rw [hev, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← Finset.mul_sum, G.sum_adjEigenvalues_eq_zero,
    sum_sq_adjEigenvalues_eq_two_mul_card_edgeFinset G, mul_zero, add_zero] at hsum
  have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp; linarith

end Normalization

/-! ### 2. Breakpoint Generation, Grouping, and $\mathcal{O}(n \log n)$ Sweep -/

section SweepAlgorithm

/-- Breakpoint list for the normalized quadratic $p_a(x) = x^2 + ax - \mathrm{twoEN}$:
each nonzero $\theta_j \neq 0$ produces `( (twoEN - θ_j^2) / θ_j, m_j, decide (0 < θ_j) )`. -/
noncomputable def chiBreakpoints (θ : List ℝ) (m : List ℕ) (twoEN : ℝ) :
    List (ℝ × ℕ × Bool) :=
  (θ.zip m).filterMap fun p ↦
    if p.1 = 0 then none else some ((twoEN - p.1 ^ 2) / p.1, p.2, decide (0 < p.1))

/-- Definitional unfolding of `chiBreakpoints`. -/
theorem chiBreakpoints_def (θ : List ℝ) (m : List ℕ) (twoEN : ℝ) :
    chiBreakpoints θ m twoEN =
      (θ.zip m).filterMap fun p ↦
        if p.1 = 0 then none else some ((twoEN - p.1 ^ 2) / p.1, p.2, decide (0 < p.1)) := rfl

/-- The number of breakpoints never exceeds `θ.length` (hence $\le d + 1 \le |V|$). -/
theorem length_chiBreakpoints_le (θ : List ℝ) (m : List ℕ) (twoEN : ℝ) :
    (chiBreakpoints θ m twoEN).length ≤ θ.length := by
  refine (List.length_filterMap_le _ _).trans ?_
  rw [List.length_zip]; exact min_le_left _ _

/-- Tally `(mZero, nPosInit, nNegInit)` where `mZero` counts $\theta_j = 0$, `nPosInit` counts
$\theta_j < 0$, and `nNegInit` counts $\theta_j \ge 0$ (sign counts of $p_a$ as $a \to -\infty$). -/
noncomputable def initTwoCountsCost : List (ℝ × ℕ) → (ℕ × ℕ × ℕ) × ℕ
  | [] => ((0, 0, 0), 0)
  | (θj, mj) :: rest =>
    let r := initTwoCountsCost rest
    ((if θj = 0 then r.1.1 + mj else r.1.1,
      if θj < 0 then r.1.2.1 + mj else r.1.2.1,
      if 0 ≤ θj then r.1.2.2 + mj else r.1.2.2), 3 + r.2)

private lemma initTwoCountsCost_ops_le :
    ∀ L : List (ℝ × ℕ), (initTwoCountsCost L).2 ≤ 3 * L.length
  | [] => by simp [initTwoCountsCost]
  | _ :: rest => by
    simp only [initTwoCountsCost, List.length_cons]
    have ih := initTwoCountsCost_ops_le rest; omega

private lemma initTwoCountsCost_eq :
    ∀ L : List (ℝ × ℕ),
      (initTwoCountsCost L).1 =
        ((L.map fun p ↦ if p.1 = 0 then p.2 else 0).sum,
         (L.map fun p ↦ if p.1 < 0 then p.2 else 0).sum,
         (L.map fun p ↦ if 0 ≤ p.1 then p.2 else 0).sum)
  | [] => by simp [initTwoCountsCost]
  | (θj, mj) :: rest => by
    have ih := initTwoCountsCost_eq rest
    simp only [initTwoCountsCost, List.map_cons, List.sum_cons, congrArg Prod.fst ih,
      congrArg (fun x ↦ x.2.1) ih, congrArg (fun x ↦ x.2.2) ih, Prod.mk.injEq]
    refine ⟨?_, ?_, ?_⟩ <;> split_ifs <;> simp [Nat.add_comm]

/-- Auxiliary linear grouping of sorted breakpoints `(b, m, posFlag)` into `(b, wPos, wNeg)`. -/
noncomputable def groupBpsAux : ℝ → ℕ → ℕ → List (ℝ × ℕ × Bool) → List (ℝ × ℕ × ℕ) × ℕ
  | b, wp, wn, [] => ([(b, wp, wn)], 0)
  | b, wp, wn, (b', m', fl) :: xs =>
    let rest :=
      if b' = b then
        if fl then groupBpsAux b (wp + m') wn xs else groupBpsAux b wp (wn + m') xs
      else
        let r := if fl then groupBpsAux b' m' 0 xs else groupBpsAux b' 0 m' xs
        ((b, wp, wn) :: r.1, r.2)
    (rest.1, rest.2 + 1)

/-- Linear grouping of sorted breakpoints into distinct-coordinate `(b, wPos, wNeg)` blocks. -/
noncomputable def groupBpsCost : List (ℝ × ℕ × Bool) → List (ℝ × ℕ × ℕ) × ℕ
  | [] => ([], 0)
  | (b, m, fl) :: xs => if fl then groupBpsAux b m 0 xs else groupBpsAux b 0 m xs

private lemma groupBpsAux_ops_le :
    ∀ (b : ℝ) (wp wn : ℕ) (xs : List (ℝ × ℕ × Bool)),
      (groupBpsAux b wp wn xs).2 ≤ xs.length ∧ (groupBpsAux b wp wn xs).1.length ≤ xs.length + 1
  | _, _, _, [] => by simp [groupBpsAux]
  | b, wp, wn, (b', m', fl) :: xs => by
    simp only [groupBpsAux, List.length_cons]
    split_ifs
    · obtain ⟨h1, h2⟩ := groupBpsAux_ops_le b (wp + m') wn xs; omega
    · obtain ⟨h1, h2⟩ := groupBpsAux_ops_le b wp (wn + m') xs; omega
    · obtain ⟨h1, h2⟩ := groupBpsAux_ops_le b' m' 0 xs
      simp only [List.length_cons]; omega
    · obtain ⟨h1, h2⟩ := groupBpsAux_ops_le b' 0 m' xs
      simp only [List.length_cons]; omega

private lemma groupBpsCost_ops_and_len_le (xs : List (ℝ × ℕ × Bool)) :
    (groupBpsCost xs).2 ≤ xs.length ∧ (groupBpsCost xs).1.length ≤ xs.length := by
  cases xs with
  | nil => simp [groupBpsCost]
  | cons p xs =>
    rcases p with ⟨b, m, fl⟩
    simp only [groupBpsCost, List.length_cons]
    split_ifs
    · obtain ⟨h1, h2⟩ := groupBpsAux_ops_le b m 0 xs; omega
    · obtain ⟨h1, h2⟩ := groupBpsAux_ops_le b 0 m xs; omega

private lemma mem_groupBpsAux_fst_iff :
    ∀ (b : ℝ) (wp wn : ℕ) (xs : List (ℝ × ℕ × Bool)) (x : ℝ),
      x ∈ (groupBpsAux b wp wn xs).1.map Prod.fst ↔ x = b ∨ x ∈ xs.map Prod.fst
  | b, wp, wn, [], x => by simp [groupBpsAux]
  | b, wp, wn, (b', m', fl) :: xs, x => by
    simp only [groupBpsAux, List.map_cons, List.mem_cons]
    split_ifs with h
    · rw [mem_groupBpsAux_fst_iff b _ _ xs x, h]; tauto
    · rw [mem_groupBpsAux_fst_iff b _ _ xs x, h]; tauto
    · simp only [List.map_cons, List.mem_cons, mem_groupBpsAux_fst_iff b' _ _ xs x]
    · simp only [List.map_cons, List.mem_cons, mem_groupBpsAux_fst_iff b' _ _ xs x]

private lemma groupBpsAux_pairwise_lt :
    ∀ (b : ℝ) (wp wn : ℕ) (xs : List (ℝ × ℕ × Bool)),
      (b :: xs.map Prod.fst).Pairwise (· ≤ ·) →
      ((groupBpsAux b wp wn xs).1.map Prod.fst).Pairwise (· < ·)
  | b, wp, wn, [], _ => by simp [groupBpsAux]
  | b, wp, wn, (b', m', fl) :: xs, hp => by
    simp only [groupBpsAux]
    have hp' : (b :: xs.map Prod.fst).Pairwise (· ≤ ·) := List.Pairwise.cons
      (fun y hy ↦ List.rel_of_pairwise_cons hp (List.mem_cons_of_mem b' hy)) hp.tail.tail
    split_ifs with h
    · exact groupBpsAux_pairwise_lt b (wp + m') wn xs hp'
    · exact groupBpsAux_pairwise_lt b wp (wn + m') xs hp'
    · have hlt : b < b' :=
        lt_of_le_of_ne (List.rel_of_pairwise_cons hp List.mem_cons_self) (fun h' ↦ h h'.symm)
      refine List.Pairwise.cons (fun z hz ↦ ?_) (groupBpsAux_pairwise_lt b' m' 0 xs hp.tail)
      rcases (mem_groupBpsAux_fst_iff b' m' 0 xs z).mp hz with rfl | hzx
      · exact hlt
      · exact lt_of_lt_of_le hlt (List.rel_of_pairwise_cons hp.tail hzx)
    · have hlt : b < b' :=
        lt_of_le_of_ne (List.rel_of_pairwise_cons hp List.mem_cons_self) (fun h' ↦ h h'.symm)
      refine List.Pairwise.cons (fun z hz ↦ ?_) (groupBpsAux_pairwise_lt b' 0 m' xs hp.tail)
      rcases (mem_groupBpsAux_fst_iff b' 0 m' xs z).mp hz with rfl | hzx
      · exact hlt
      · exact lt_of_lt_of_le hlt (List.rel_of_pairwise_cons hp.tail hzx)

private noncomputable def bpTermPos (a : ℝ) (p : ℝ × ℕ × Bool) : ℕ :=
  if p.2.2 then (if p.1 < a then p.2.1 else 0) else (if a < p.1 then p.2.1 else 0)

private noncomputable def bpTermNeg (a : ℝ) (p : ℝ × ℕ × Bool) : ℕ :=
  if p.2.2 then (if a < p.1 then p.2.1 else 0) else (if p.1 < a then p.2.1 else 0)

private noncomputable def bpsPos (bps : List (ℝ × ℕ × Bool)) (a : ℝ) : ℕ :=
  (bps.map (bpTermPos a)).sum

private noncomputable def bpsNeg (mZero : ℕ) (bps : List (ℝ × ℕ × Bool)) (a : ℝ) : ℕ :=
  mZero + (bps.map (bpTermNeg a)).sum

private noncomputable def grpTermPos (a : ℝ) (g : ℝ × ℕ × ℕ) : ℕ :=
  (if g.1 < a then g.2.1 else 0) + (if a < g.1 then g.2.2 else 0)

private noncomputable def grpTermNeg (a : ℝ) (g : ℝ × ℕ × ℕ) : ℕ :=
  (if a < g.1 then g.2.1 else 0) + (if g.1 < a then g.2.2 else 0)

private noncomputable def grpPos (grp : List (ℝ × ℕ × ℕ)) (a : ℝ) : ℕ :=
  (grp.map (grpTermPos a)).sum

private noncomputable def grpNeg (mZero : ℕ) (grp : List (ℝ × ℕ × ℕ)) (a : ℝ) : ℕ :=
  mZero + (grp.map (grpTermNeg a)).sum

private lemma groupBpsAux_invariants (a : ℝ) :
    ∀ (b : ℝ) (wp wn : ℕ) (xs : List (ℝ × ℕ × Bool)),
      grpPos (groupBpsAux b wp wn xs).1 a =
        grpTermPos a (b, wp, wn) + bpsPos xs a ∧
      ((groupBpsAux b wp wn xs).1.map (grpTermNeg a)).sum =
        grpTermNeg a (b, wp, wn) + (xs.map (bpTermNeg a)).sum ∧
      ((groupBpsAux b wp wn xs).1.map fun g ↦ g.2.1).sum =
        wp + (xs.map fun p ↦ if p.2.2 then p.2.1 else 0).sum ∧
      ((groupBpsAux b wp wn xs).1.map fun g ↦ g.2.2).sum =
        wn + (xs.map fun p ↦ if p.2.2 then 0 else p.2.1).sum
  | b, wp, wn, [] => by
    simp [groupBpsAux, grpPos, bpsPos]
  | b, wp, wn, (b', m', fl) :: xs => by
    simp only [groupBpsAux, bpsPos, List.map_cons, List.sum_cons]
    by_cases hb : b' = b <;> cases fl
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := groupBpsAux_invariants a b wp (wn + m') xs
      simp only [bpsPos] at h1
      rw [h1, h2, h3, h4]
      simp only [grpTermPos, grpTermNeg, bpTermPos, bpTermNeg, Bool.false_eq_true, ↓reduceIte]
      refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by omega, by omega⟩
    · simp only [hb, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := groupBpsAux_invariants a b (wp + m') wn xs
      simp only [bpsPos] at h1
      rw [h1, h2, h3, h4]
      simp only [grpTermPos, grpTermNeg, bpTermPos, bpTermNeg, ↓reduceIte]
      refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, by omega, by omega⟩
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := groupBpsAux_invariants a b' 0 m' xs
      simp only [grpPos] at h1
      change grpTermPos a (b, wp, wn) +
            (List.map (grpTermPos a) (groupBpsAux b' 0 m' xs).1).sum =
          grpTermPos a (b, wp, wn) +
            (bpTermPos a (b', m', false) + (List.map (bpTermPos a) xs).sum) ∧
        grpTermNeg a (b, wp, wn) +
            (List.map (grpTermNeg a) (groupBpsAux b' 0 m' xs).1).sum =
          grpTermNeg a (b, wp, wn) +
            (bpTermNeg a (b', m', false) + (List.map (bpTermNeg a) xs).sum) ∧
        wp + (List.map (fun g ↦ g.2.1) (groupBpsAux b' 0 m' xs).1).sum =
          wp + (0 + (List.map (fun p ↦ if p.2.2 = true then p.2.1 else 0) xs).sum) ∧
        wn + (List.map (fun g ↦ g.2.2) (groupBpsAux b' 0 m' xs).1).sum =
          wn + (m' + (List.map (fun p ↦ if p.2.2 = true then 0 else p.2.1) xs).sum)
      rw [h1, h2, h3, h4]
      simp only [bpsPos, grpTermPos, grpTermNeg, bpTermPos, bpTermNeg, Bool.false_eq_true,
        ↓reduceIte]
      refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, trivial, trivial⟩
    · simp only [hb, ↓reduceIte]
      obtain ⟨h1, h2, h3, h4⟩ := groupBpsAux_invariants a b' m' 0 xs
      simp only [grpPos] at h1
      change grpTermPos a (b, wp, wn) +
            (List.map (grpTermPos a) (groupBpsAux b' m' 0 xs).1).sum =
          grpTermPos a (b, wp, wn) +
            (bpTermPos a (b', m', true) + (List.map (bpTermPos a) xs).sum) ∧
        grpTermNeg a (b, wp, wn) +
            (List.map (grpTermNeg a) (groupBpsAux b' m' 0 xs).1).sum =
          grpTermNeg a (b, wp, wn) +
            (bpTermNeg a (b', m', true) + (List.map (bpTermNeg a) xs).sum) ∧
        wp + (List.map (fun g ↦ g.2.1) (groupBpsAux b' m' 0 xs).1).sum =
          wp + (m' + (List.map (fun p ↦ if p.2.2 = true then p.2.1 else 0) xs).sum) ∧
        wn + (List.map (fun g ↦ g.2.2) (groupBpsAux b' m' 0 xs).1).sum =
          wn + (0 + (List.map (fun p ↦ if p.2.2 = true then 0 else p.2.1) xs).sum)
      rw [h1, h2, h3, h4]
      simp only [bpsPos, grpTermPos, grpTermNeg, bpTermPos, bpTermNeg, ↓reduceIte]
      refine ⟨by split_ifs <;> omega, by split_ifs <;> omega, trivial, trivial⟩

private lemma groupBpsCost_spec (mZero : ℕ) (xs : List (ℝ × ℕ × Bool)) :
    (∀ a, grpPos (groupBpsCost xs).1 a = bpsPos xs a ∧
      grpNeg mZero (groupBpsCost xs).1 a = bpsNeg mZero xs a) ∧
    ((groupBpsCost xs).1.map fun g ↦ g.2.1).sum =
      (xs.map fun p ↦ if p.2.2 then p.2.1 else 0).sum ∧
    ((groupBpsCost xs).1.map fun g ↦ g.2.2).sum =
      (xs.map fun p ↦ if p.2.2 then 0 else p.2.1).sum := by
  cases xs with
  | nil => simp [groupBpsCost, grpPos, grpNeg, bpsPos, bpsNeg]
  | cons p xs =>
    rcases p with ⟨b, m, fl⟩
    simp only [groupBpsCost]
    split_ifs with hfl
    · refine ⟨fun a ↦ ?_, ?_, ?_⟩
      · obtain ⟨h1, h2, _, _⟩ := groupBpsAux_invariants a b m 0 xs
        simp only [grpNeg, bpsPos, bpsNeg, List.map_cons, List.sum_cons, grpTermPos, grpTermNeg,
          bpTermPos, bpTermNeg, hfl, ↓reduceIte, ite_self, add_zero] at h1 h2 ⊢
        exact ⟨h1, by omega⟩
      · obtain ⟨_, _, h3, _⟩ := groupBpsAux_invariants 0 b m 0 xs; simpa [hfl] using h3
      · obtain ⟨_, _, _, h4⟩ := groupBpsAux_invariants 0 b m 0 xs; simpa [hfl] using h4
    · refine ⟨fun a ↦ ?_, ?_, ?_⟩
      · obtain ⟨h1, h2, _, _⟩ := groupBpsAux_invariants a b 0 m xs
        simp only [grpNeg, bpsPos, bpsNeg, List.map_cons, List.sum_cons, grpTermPos, grpTermNeg,
          bpTermPos, bpTermNeg, hfl, Bool.false_eq_true, ↓reduceIte, ite_self, zero_add] at h1 h2 ⊢
        exact ⟨h1, by omega⟩
      · obtain ⟨_, _, h3, _⟩ := groupBpsAux_invariants 0 b 0 m xs; simpa [hfl] using h3
      · obtain ⟨_, _, _, h4⟩ := groupBpsAux_invariants 0 b 0 m xs; simpa [hfl] using h4

/-- Linear sweep over sorted grouped breakpoints `(b, wPos, wNeg)`, testing each breakpoint and
adjacent open interval via `chiSolveOneCountsCost`. -/
noncomputable def sweepBpsAuxCost :
    ℕ → ℕ → List (ℝ × ℕ × ℕ) → WithBot ℝ → WithBot ℝ × ℕ
  | _, _, [], acc => (acc, 0)
  | np, nn, (_, wp, wn) :: rest, acc =>
    let npAt := np - wn
    let nnAt := nn - wp
    let rAt := chiSolveOneCountsCost npAt nnAt
    let npNext := npAt + wp
    let nnNext := nnAt + wn
    let rNext := chiSolveOneCountsCost npNext nnNext
    let recRes := sweepBpsAuxCost npNext nnNext rest (max acc (max rAt.1 rNext.1))
    (recRes.1, rAt.2 + rNext.2 + 5 + recRes.2)

private lemma sweepBpsAuxCost_ops_le :
    ∀ (np nn : ℕ) (suf : List (ℝ × ℕ × ℕ)) (acc : WithBot ℝ),
      (sweepBpsAuxCost np nn suf acc).2 ≤ 13 * suf.length
  | _, _, [], _ => by simp [sweepBpsAuxCost]
  | np, nn, (_, wp, wn) :: rest, acc => by
    simp only [sweepBpsAuxCost, List.length_cons]
    have h1 := chiSolveOneCountsCost_ops_le (np - wn) (nn - wp)
    have h2 := chiSolveOneCountsCost_ops_le (np - wn + wp) (nn - wp + wn)
    have ih := sweepBpsAuxCost_ops_le (np - wn + wp) (nn - wp + wn) rest
      (max acc (max (chiSolveOneCountsCost (np - wn) (nn - wp)).1
        (chiSolveOneCountsCost (np - wn + wp) (nn - wp + wn)).1))
    omega

private lemma sweepBpsAuxCost_mono :
    ∀ (np nn : ℕ) (suf : List (ℝ × ℕ × ℕ)) (acc : WithBot ℝ),
      acc ≤ (sweepBpsAuxCost np nn suf acc).1
  | _, _, [], _ => le_rfl
  | np, nn, (_, wp, wn) :: rest, acc =>
    (le_max_left acc _).trans (sweepBpsAuxCost_mono (np - wn + wp) (nn - wp + wn) rest _)

private lemma grpPos_neg_split (mZero : ℕ) (pref suf : List (ℝ × ℕ × ℕ)) (a : ℝ)
    (hpref : ∀ g ∈ pref, g.1 < a) (hsuf : ∀ g ∈ suf, a < g.1) :
    grpPos (pref ++ suf) a =
      (pref.map fun g ↦ g.2.1).sum + (suf.map fun g ↦ g.2.2).sum ∧
    grpNeg mZero (pref ++ suf) a =
      mZero + (pref.map fun g ↦ g.2.2).sum + (suf.map fun g ↦ g.2.1).sum := by
  have h1 : (pref.map (grpTermPos a)).sum = (pref.map fun g ↦ g.2.1).sum := by
    congr 1; exact List.map_congr_left fun g hg ↦ by
      have hlt := hpref g hg; simp [grpTermPos, hlt, hlt.not_gt]
  have h2 : (suf.map (grpTermPos a)).sum = (suf.map fun g ↦ g.2.2).sum := by
    congr 1; exact List.map_congr_left fun g hg ↦ by
      have hlt := hsuf g hg; simp [grpTermPos, hlt, hlt.not_gt]
  have h3 : (pref.map (grpTermNeg a)).sum = (pref.map fun g ↦ g.2.2).sum := by
    congr 1; exact List.map_congr_left fun g hg ↦ by
      have hlt := hpref g hg; simp [grpTermNeg, hlt, hlt.not_gt]
  have h4 : (suf.map (grpTermNeg a)).sum = (suf.map fun g ↦ g.2.1).sum := by
    congr 1; exact List.map_congr_left fun g hg ↦ by
      have hlt := hsuf g hg; simp [grpTermNeg, hlt, hlt.not_gt]
  simp only [grpPos, grpNeg, List.map_append, List.sum_append, h1, h2, h3, h4]
  exact ⟨trivial, by omega⟩

private lemma sweepBpsAuxCost_spec (mZero : ℕ) :
    ∀ (suf pref : List (ℝ × ℕ × ℕ)) (np nn : ℕ) (acc : WithBot ℝ),
      ((pref ++ suf).map Prod.fst).Pairwise (· < ·) →
      np = (pref.map fun g ↦ g.2.1).sum + (suf.map fun g ↦ g.2.2).sum →
      nn = mZero + (pref.map fun g ↦ g.2.2).sum + (suf.map fun g ↦ g.2.1).sum →
      (chiSolveOneCountsCost np nn).1 ≤ acc →
      (acc ≠ ⊥ → ∃ a : ℝ,
        (chiSolveOneCountsCost (grpPos (pref ++ suf) a) (grpNeg mZero (pref ++ suf) a)).1 = acc) →
      (∀ a : ℝ, (∀ g ∈ pref, g.1 < a) →
        (chiSolveOneCountsCost (grpPos (pref ++ suf) a) (grpNeg mZero (pref ++ suf) a)).1 ≤
          (sweepBpsAuxCost np nn suf acc).1) ∧
      ((sweepBpsAuxCost np nn suf acc).1 ≠ ⊥ → ∃ a : ℝ,
        (chiSolveOneCountsCost (grpPos (pref ++ suf) a) (grpNeg mZero (pref ++ suf) a)).1 =
          (sweepBpsAuxCost np nn suf acc).1)
  | [], pref, np, nn, acc, _, hnp, hnn, hle, hex => by
    simp only [sweepBpsAuxCost, List.append_nil] at hex ⊢
    refine ⟨fun a ha ↦ ?_, hex⟩
    obtain ⟨hp, hn⟩ := grpPos_neg_split mZero pref [] a ha (fun _ h ↦ by simp at h)
    simp only [List.append_nil, List.map_nil, List.sum_nil, add_zero] at hp hn hnp hnn
    rw [hp, hn, ← hnp, ← hnn]; exact hle
  | (b, wp, wn) :: rest, pref, np, nn, acc, hpair, hnp, hnn, hle, hex => by
    simp only [sweepBpsAuxCost]
    have hpair' : ((pref ++ [(b, wp, wn)] ++ rest).map Prod.fst).Pairwise (· < ·) := by
      simpa [List.append_assoc] using hpair
    have hb_pref : ∀ g ∈ pref, g.1 < b := fun g hg ↦ by
      have hp_app := hpair
      rw [List.map_append, List.pairwise_append] at hp_app
      exact hp_app.2.2 g.1 (List.mem_map.mpr ⟨g, hg, rfl⟩) b List.mem_cons_self
    have hb_rest : ∀ g ∈ rest, b < g.1 := fun g hg ↦ by
      have hp_app := hpair
      rw [List.map_append, List.pairwise_append] at hp_app
      exact List.rel_of_pairwise_cons hp_app.2.1 (List.mem_map.mpr ⟨g, hg, rfl⟩)
    have hnp_eq : np = (pref.map fun g ↦ g.2.1).sum + wn + (rest.map fun g ↦ g.2.2).sum := by
      simp only [List.map_cons, List.sum_cons] at hnp; omega
    have hnn_eq : nn = mZero + (pref.map fun g ↦ g.2.2).sum + wp +
        (rest.map fun g ↦ g.2.1).sum := by
      simp only [List.map_cons, List.sum_cons] at hnn; omega
    have hnpAt : np - wn = (pref.map fun g ↦ g.2.1).sum + (rest.map fun g ↦ g.2.2).sum := by omega
    have hnnAt : nn - wp = mZero + (pref.map fun g ↦ g.2.2).sum + (rest.map fun g ↦ g.2.1).sum := by
      omega
    have hnpNext : np - wn + wp =
        ((pref ++ [(b, wp, wn)]).map fun g ↦ g.2.1).sum + (rest.map fun g ↦ g.2.2).sum := by
      simp [hnpAt]; omega
    have hnnNext : nn - wp + wn =
        mZero + ((pref ++ [(b, wp, wn)]).map fun g ↦ g.2.2).sum +
          (rest.map fun g ↦ g.2.1).sum := by
      simp [hnnAt]; omega
    have hat : grpPos (pref ++ (b, wp, wn) :: rest) b = np - wn ∧
        grpNeg mZero (pref ++ (b, wp, wn) :: rest) b = nn - wp := by
      have hp1 : (pref.map (grpTermPos b)).sum = (pref.map fun g ↦ g.2.1).sum := by
        congr 1; exact List.map_congr_left fun g hg ↦ by
          have := hb_pref g hg; simp [grpTermPos, this, this.not_gt]
      have hp2 : (rest.map (grpTermPos b)).sum = (rest.map fun g ↦ g.2.2).sum := by
        congr 1; exact List.map_congr_left fun g hg ↦ by
          have := hb_rest g hg; simp [grpTermPos, this, this.not_gt]
      have hn1 : (pref.map (grpTermNeg b)).sum = (pref.map fun g ↦ g.2.2).sum := by
        congr 1; exact List.map_congr_left fun g hg ↦ by
          have := hb_pref g hg; simp [grpTermNeg, this, this.not_gt]
      have hn2 : (rest.map (grpTermNeg b)).sum = (rest.map fun g ↦ g.2.1).sum := by
        congr 1; exact List.map_congr_left fun g hg ↦ by
          have := hb_rest g hg; simp [grpTermNeg, this, this.not_gt]
      simp only [grpPos, grpNeg, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
        grpTermPos, grpTermNeg, lt_self_iff_false, ↓reduceIte, zero_add, hp1, hp2, hn1, hn2]
      omega
    let aNext : ℝ := match rest with
      | [] => b + 1
      | (b', _, _) :: _ => (b + b') / 2
    have haNext_pref : ∀ g ∈ pref ++ [(b, wp, wn)], g.1 < aNext := fun g hg ↦ by
      have hb_lt_a : b < aNext := by
        cases hre : rest with
        | nil => simp [aNext, hre]
        | cons q qs =>
          rcases q with ⟨b', w1, w2⟩
          have hbb' : b < b' := hb_rest (b', w1, w2) (hre ▸ List.mem_cons_self)
          simp only [aNext, hre]; linarith
      rcases List.mem_append.mp hg with hgp | hgb
      · exact (hb_pref g hgp).trans hb_lt_a
      · rw [List.mem_singleton.mp hgb]; exact hb_lt_a
    have haNext_rest : ∀ g ∈ rest, aNext < g.1 := fun g hg ↦ by
      cases hre : rest with
      | nil => simp [hre] at hg
      | cons q qs =>
        rcases q with ⟨b', w1, w2⟩
        have hbb' : b < b' := hb_rest (b', w1, w2) (hre ▸ List.mem_cons_self)
        have hpair_rest : (b' :: qs.map Prod.fst).Pairwise (· < ·) := by
          have hp_app := hpair
          rw [List.map_append, List.pairwise_append] at hp_app
          simpa [hre] using hp_app.2.1.tail
        have hb'_le : b' ≤ g.1 := by
          rw [hre] at hg
          rcases List.mem_cons.mp hg with rfl | hqs
          · exact le_rfl
          · exact (List.rel_of_pairwise_cons hpair_rest (List.mem_map.mpr ⟨g, hqs, rfl⟩)).le
        simp only [aNext, hre]; linarith
    have hnext_split := grpPos_neg_split mZero (pref ++ [(b, wp, wn)]) rest aNext
      haNext_pref haNext_rest
    rw [List.append_assoc] at hnext_split
    set acc' := max acc (max (chiSolveOneCountsCost (np - wn) (nn - wp)).1
      (chiSolveOneCountsCost (np - wn + wp) (nn - wp + wn)).1)
    have hex' : acc' ≠ ⊥ →
        ∃ a : ℝ, (chiSolveOneCountsCost (grpPos (pref ++ [(b, wp, wn)] ++ rest) a)
          (grpNeg mZero (pref ++ [(b, wp, wn)] ++ rest) a)).1 = acc' := by
      intro hne
      rcases max_choice acc (max (chiSolveOneCountsCost (np - wn) (nn - wp)).1
          (chiSolveOneCountsCost (np - wn + wp) (nn - wp + wn)).1) with hm | hm
      · have hacc_ne : acc ≠ ⊥ := hm ▸ hne
        obtain ⟨a, ha⟩ := hex hacc_ne
        refine ⟨a, ?_⟩
        rw [show pref ++ [(b, wp, wn)] ++ rest = pref ++ (b, wp, wn) :: rest by simp]
        exact ha.trans hm.symm
      · rcases max_choice (chiSolveOneCountsCost (np - wn) (nn - wp)).1
            (chiSolveOneCountsCost (np - wn + wp) (nn - wp + wn)).1 with hm2 | hm2
        · refine ⟨b, ?_⟩
          rw [show pref ++ [(b, wp, wn)] ++ rest = pref ++ (b, wp, wn) :: rest by simp,
            hat.1, hat.2, ← hm2, ← hm]
        · refine ⟨aNext, ?_⟩
          have hp_eq : grpPos (pref ++ [(b, wp, wn)] ++ rest) aNext = np - wn + wp := by
            rw [List.append_assoc, hnext_split.1, hnpNext]
          have hn_eq : grpNeg mZero (pref ++ [(b, wp, wn)] ++ rest) aNext = nn - wp + wn := by
            rw [List.append_assoc, hnext_split.2, hnnNext]
          rw [hp_eq, hn_eq, ← hm2, ← hm]
    have ih := sweepBpsAuxCost_spec mZero rest (pref ++ [(b, wp, wn)]) (np - wn + wp)
      (nn - wp + wn) acc' hpair' hnpNext hnnNext (le_max_of_le_right (le_max_right _ _)) hex'
    refine ⟨fun a ha ↦ ?_, fun hne ↦ by simpa [List.append_assoc] using ih.2 hne⟩
    have ih1 := ih.1 a
    simp only [List.append_assoc, List.cons_append, List.nil_append] at ih1 ⊢
    rcases lt_trichotomy a b with hlt | rfl | hgt
    · have hsuf : ∀ g ∈ (b, wp, wn) :: rest, a < g.1 := fun g hg ↦ by
        rcases List.mem_cons.mp hg with rfl | hgr
        · exact hlt
        · exact hlt.trans (hb_rest g hgr)
      have hsp := grpPos_neg_split mZero pref ((b, wp, wn) :: rest) a ha hsuf
      rw [hsp.1, hsp.2, ← hnp, ← hnn]
      exact hle.trans ((le_max_left _ _).trans (sweepBpsAuxCost_mono _ _ _ _))
    · rw [hat.1, hat.2]
      exact (le_max_of_le_right (le_max_left _ _)).trans (sweepBpsAuxCost_mono _ _ _ _)
    · exact ih1 fun g hg ↦ by
        rcases List.mem_append.mp hg with hgp | hgb
        · exact (hb_pref g hgp).trans hgt
        · rw [List.mem_singleton.mp hgb]; exact hgt

/-- Embeds a breakpoint triple `(b, m, posFlag)` into the lexicographic linear order
`ℝ ×ₗ ℕ ×ₗ Bool`. -/
noncomputable def bpLexKey (p : ℝ × ℕ × Bool) : ℝ ×ₗ ℕ ×ₗ Bool :=
  toLex (p.1, toLex p.2)

/-- Inverse projection from `ℝ ×ₗ ℕ ×ₗ Bool` back to `ℝ × ℕ × Bool`. -/
noncomputable def bpUnlexKey (x : ℝ ×ₗ ℕ ×ₗ Bool) : ℝ × ℕ × Bool :=
  ((ofLex x).1, ofLex (ofLex x).2)

/-- $\mathcal{O}(n \log n)$ post-preprocessing algorithm for $\nu_2(G)$. -/
noncomputable def chiSolveTwoCost (θ : List ℝ) (m : List ℕ) (twoE n : ℕ) : WithBot ℝ × ℕ :=
  if twoE = 0 ∨ n = 0 then (⊥, 1)
  else
    let twoEN : ℝ := (twoE : ℝ) / (n : ℝ)
    let bps := chiBreakpoints θ m twoEN
    let init := initTwoCountsCost (θ.zip m)
    let sortedLex := HyperplaneArrangement.mergeSortCost
      (fun a b : ℝ ×ₗ ℕ ×ₗ Bool ↦ decide (a ≤ b)) (bps.map bpLexKey)
    let bpsSorted := sortedLex.1.map bpUnlexKey
    let grouped := groupBpsCost bpsSorted
    let rInit := chiSolveOneCountsCost init.1.2.1 init.1.2.2
    let sweep := sweepBpsAuxCost init.1.2.1 init.1.2.2 grouped.1 rInit.1
    let resOne := chiSolveOneCost θ m
    let ops := 2 + 5 * θ.length + init.2 + sortedLex.2 + bpsSorted.length +
      grouped.2 + rInit.2 + sweep.2 + resOne.2
    (max sweep.1 resOne.1, ops)

/-- Definitional unfolding of `chiSolveTwoCost`. -/
theorem chiSolveTwoCost_def (θ : List ℝ) (m : List ℕ) (twoE n : ℕ) :
    chiSolveTwoCost θ m twoE n =
      if twoE = 0 ∨ n = 0 then (⊥, 1)
      else
        let twoEN : ℝ := (twoE : ℝ) / (n : ℝ)
        let bps := chiBreakpoints θ m twoEN
        let init := initTwoCountsCost (θ.zip m)
        let sortedLex := HyperplaneArrangement.mergeSortCost
          (fun a b : ℝ ×ₗ ℕ ×ₗ Bool ↦ decide (a ≤ b)) (bps.map bpLexKey)
        let bpsSorted := sortedLex.1.map bpUnlexKey
        let grouped := groupBpsCost bpsSorted
        let rInit := chiSolveOneCountsCost init.1.2.1 init.1.2.2
        let sweep := sweepBpsAuxCost init.1.2.1 init.1.2.2 grouped.1 rInit.1
        let resOne := chiSolveOneCost θ m
        let ops := 2 + 5 * θ.length + init.2 + sortedLex.2 + bpsSorted.length +
          grouped.2 + rInit.2 + sweep.2 + resOne.2
        (max sweep.1 resOne.1, ops) := rfl

/-- Constant prefactor `32` in the $\mathcal{O}(n \log n)$ post-preprocessing bound for $k = 2$. -/
def chiTwoOpsCoeff : ℕ := 32

/-- General $\mathcal{O}(|\theta| \log |\theta|)$ operation bound for
`chiSolveTwoCost`. -/
theorem chiSolveTwoCost_ops_le (θ : List ℝ) (m : List ℕ) (twoE n : ℕ) :
    (chiSolveTwoCost θ m twoE n).2 ≤
      chiTwoOpsCoeff * (θ.length + 1) * (Nat.clog 2 (θ.length + 1) + 1) := by
  rw [chiSolveTwoCost_def]; dsimp only
  have hlog_pos : 1 ≤ Nat.clog 2 (θ.length + 1) + 1 := Nat.succ_pos _
  split_ifs
  · rw [chiTwoOpsCoeff]
    calc 1 ≤ 32 * (θ.length + 1) * 1 := by omega
      _ ≤ 32 * (θ.length + 1) * (Nat.clog 2 (θ.length + 1) + 1) :=
          Nat.mul_le_mul_left _ hlog_pos
  · set twoEN := (twoE : ℝ) / (n : ℝ)
    set bps := chiBreakpoints θ m twoEN
    set sortedLex := HyperplaneArrangement.mergeSortCost
      (fun a b : ℝ ×ₗ ℕ ×ₗ Bool ↦ decide (a ≤ b)) (bps.map bpLexKey)
    have hbps : bps.length ≤ θ.length := length_chiBreakpoints_le θ m twoEN
    have hperm := HyperplaneArrangement.mergeSortCost_perm
      (fun a b : ℝ ×ₗ ℕ ×ₗ Bool ↦ decide (a ≤ b)) (bps.map bpLexKey)
    have hslen : sortedLex.1.length ≤ θ.length := by
      have hp : sortedLex.1.length = (bps.map bpLexKey).length := hperm.length_eq
      rw [List.length_map] at hp
      omega
    have hzip : (θ.zip m).length ≤ θ.length := by rw [List.length_zip]; exact min_le_left _ _
    have hinit : (initTwoCountsCost (θ.zip m)).2 ≤ 3 * θ.length :=
      (initTwoCountsCost_ops_le _).trans (Nat.mul_le_mul_left 3 hzip)
    have hsort : sortedLex.2 ≤ 4 * (θ.length + 1) * (Nat.clog 2 (θ.length + 1) + 1) := by
      have hm := HyperplaneArrangement.mergeSortCost_ops_le
        (fun a b : ℝ ×ₗ ℕ ×ₗ Bool ↦ decide (a ≤ b)) (bps.map bpLexKey)
      rw [List.length_map] at hm
      exact hm.trans (Nat.mul_le_mul (Nat.mul_le_mul_left 4 (by omega))
        (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1))
    obtain ⟨hgrp1, hgrp2⟩ := groupBpsCost_ops_and_len_le (sortedLex.1.map bpUnlexKey)
    rw [List.length_map] at hgrp1 hgrp2
    have hgrp : (groupBpsCost (sortedLex.1.map bpUnlexKey)).2 ≤ θ.length := hgrp1.trans hslen
    have hrInit := chiSolveOneCountsCost_ops_le (initTwoCountsCost (θ.zip m)).1.2.1
      (initTwoCountsCost (θ.zip m)).1.2.2
    have hsw : (sweepBpsAuxCost (initTwoCountsCost (θ.zip m)).1.2.1
        (initTwoCountsCost (θ.zip m)).1.2.2 (groupBpsCost (sortedLex.1.map bpUnlexKey)).1
        (chiSolveOneCountsCost (initTwoCountsCost (θ.zip m)).1.2.1
          (initTwoCountsCost (θ.zip m)).1.2.2).1).2 ≤ 13 * θ.length :=
      (sweepBpsAuxCost_ops_le _ _ _ _).trans (Nat.mul_le_mul_left 13 (hgrp2.trans hslen))
    have hone := chiSolveOneCost_ops_le θ m
    have hlin : 2 + 5 * θ.length + 3 * θ.length + θ.length + θ.length + 4 + 13 * θ.length +
        4 * (θ.length + 1) ≤ 28 * (θ.length + 1) * (Nat.clog 2 (θ.length + 1) + 1) := by
      calc 2 + 5 * θ.length + 3 * θ.length + θ.length + θ.length + 4 + 13 * θ.length +
            4 * (θ.length + 1)
        _ = 27 * θ.length + 10 := by ring
        _ ≤ 28 * (θ.length + 1) := by omega
        _ = 28 * (θ.length + 1) * 1 := by ring
        _ ≤ 28 * (θ.length + 1) * (Nat.clog 2 (θ.length + 1) + 1) := Nat.mul_le_mul_left _ hlog_pos
    rw [chiTwoOpsCoeff]
    simp only [List.length_map]
    linarith

end SweepAlgorithm

/-! ### 3. Graph-Level Exactness and Complexity (Theorem 4.7) -/

section GraphDegreeTwo

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Degree-two value computed by `chiSolveTwoCost` on `G`. -/
noncomputable def chiSolveTwo (G : SimpleGraph V) [DecidableRel G.Adj] : WithBot ℝ :=
  (chiSolveTwoCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
    (2 * G.edgeFinset.card) (Fintype.card V)).1

/-- Definitional unfolding of `chiSolveTwo`. -/
theorem chiSolveTwo_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    chiSolveTwo G =
      (chiSolveTwoCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
        (2 * G.edgeFinset.card) (Fintype.card V)).1 := rfl

/-- Operation count of `chiSolveTwoCost` on `G`. -/
noncomputable def chiSolveTwoOps (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (chiSolveTwoCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
    (2 * G.edgeFinset.card) (Fintype.card V)).2

/-- Definitional unfolding of `chiSolveTwoOps`. -/
theorem chiSolveTwoOps_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    chiSolveTwoOps G =
      (chiSolveTwoCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
        (2 * G.edgeFinset.card) (Fintype.card V)).2 := rfl

/-- Post-preprocessing $\mathcal{O}(n \log n)$ operation bound for $k = 2$. -/
theorem chiSolveTwoOps_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    chiSolveTwoOps G ≤
      chiTwoOpsCoeff * (Fintype.card V + 1) * (Nat.clog 2 (Fintype.card V + 1) + 1) := by
  rw [chiSolveTwoOps_def]
  have h := chiSolveTwoCost_ops_le (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
    (2 * G.edgeFinset.card) (Fintype.card V)
  have hlen : (List.ofFn (distinctEig G)).length ≤ Fintype.card V := by
    rw [List.length_ofFn]; exact numDistinctEigenvalues_le_card G
  exact h.trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega))
    (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1))

private lemma filterMap_bps_sum (twoEN : ℝ) (g : ℝ × ℕ × Bool → ℕ) :
    ∀ L : List (ℝ × ℕ),
      ((L.filterMap fun p ↦ if p.1 = 0 then none
          else some ((twoEN - p.1 ^ 2) / p.1, p.2, decide (0 < p.1))).map g).sum =
        (L.map fun p ↦ if p.1 = 0 then 0
          else g ((twoEN - p.1 ^ 2) / p.1, p.2, decide (0 < p.1))).sum
  | [] => rfl
  | p :: L => by
    by_cases h0 : p.1 = 0 <;> simp [h0, filterMap_bps_sum twoEN g L]

private lemma bpsPos_neg_eq_card_filter [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hE : 0 < G.edgeFinset.card) (a : ℝ) :
    let twoEN : ℝ := ((2 * G.edgeFinset.card : ℕ) : ℝ) / (Fintype.card V : ℝ)
    let pairs := (List.ofFn (distinctEig G)).zip (List.ofFn (distinctEigMult G))
    let bps := chiBreakpoints (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G)) twoEN
    let mZero := (pairs.map fun p ↦ if p.1 = 0 then p.2 else 0).sum
    let pa : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X - Polynomial.C twoEN
    bpsPos bps a = #{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)} ∧
    bpsNeg mZero bps a = #{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0} := by
  intro twoEN pairs bps mZero pa
  have htwoEN_pos : 0 < twoEN := by
    have hV : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
    have hEp : (0 : ℝ) < ((2 * G.edgeFinset.card : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    exact div_pos hEp hV
  have hpa_eval : ∀ x : ℝ, pa.eval x = x ^ 2 + a * x - twoEN := fun x ↦ by simp [pa]
  have hsign_pos : ∀ (θ : ℝ) (m : ℕ),
      (if θ = 0 then 0 else
        bpTermPos a ((twoEN - θ ^ 2) / θ, m, decide (0 < θ))) =
      (if 0 < pa.eval θ then m else 0) := fun θ m ↦ by
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · have hiff : a < (twoEN - θ ^ 2) / θ ↔ 0 < pa.eval θ := by
        rw [hpa_eval, lt_div_iff_of_neg hlt]; constructor <;> intro h <;> nlinarith
      simp [bpTermPos, hlt.ne, hlt.not_gt, hiff]
    · have hnot : ¬ 0 < pa.eval 0 := by rw [hpa_eval]; linarith
      simp [hnot]
    · have hiff : (twoEN - θ ^ 2) / θ < a ↔ 0 < pa.eval θ := by
        rw [hpa_eval, div_lt_iff₀ hgt]; constructor <;> intro h <;> nlinarith
      simp [bpTermPos, hgt.ne', hgt, hiff]
  have hsign_neg : ∀ (θ : ℝ) (m : ℕ),
      (if θ = 0 then m else 0) +
        (if θ = 0 then 0 else bpTermNeg a ((twoEN - θ ^ 2) / θ, m, decide (0 < θ))) =
      (if pa.eval θ < 0 then m else 0) := fun θ m ↦ by
    rcases lt_trichotomy θ 0 with hlt | rfl | hgt
    · have hiff : (twoEN - θ ^ 2) / θ < a ↔ pa.eval θ < 0 := by
        rw [hpa_eval, div_lt_iff_of_neg hlt]; constructor <;> intro h <;> nlinarith
      simp [bpTermNeg, hlt.ne, hlt.not_gt, hiff]
    · have hlt0 : pa.eval 0 < 0 := by rw [hpa_eval]; linarith
      simp [hlt0]
    · have hiff : a < (twoEN - θ ^ 2) / θ ↔ pa.eval θ < 0 := by
        rw [hpa_eval, lt_div_iff₀ hgt]; constructor <;> intro h <;> nlinarith
      simp [bpTermNeg, hgt.ne', hgt, hiff]
  have hpairs_sum : ∀ f : ℝ × ℕ → ℕ,
      (((List.ofFn (distinctEig G)).zip (List.ofFn (distinctEigMult G))).map f).sum =
        ∑ j : Fin (numDistinctEigenvalues G), f (distinctEig G j, distinctEigMult G j) := fun f ↦ by
    rw [zip_distinctEig_eq G, List.map_ofFn, List.sum_ofFn]; rfl
  refine ⟨?_, ?_⟩
  · rw [bpsPos]
    dsimp only [bps]
    rw [chiBreakpoints_def, filterMap_bps_sum, hpairs_sum,
      card_adjEigenvalues_eval_filter_eq_sum_distinctEig G pa (fun x ↦ 0 < x), Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ hsign_pos (distinctEig G j) (distinctEigMult G j)
  · rw [bpsNeg]
    dsimp only [bps, mZero, pairs]
    rw [chiBreakpoints_def, filterMap_bps_sum, hpairs_sum, hpairs_sum, ← Finset.sum_add_distrib,
      card_adjEigenvalues_eval_filter_eq_sum_distinctEig G pa (fun x ↦ x < 0), Finset.sum_filter]
    exact Finset.sum_congr rfl fun j _ ↦ hsign_neg (distinctEig G j) (distinctEigMult G j)

private lemma chiSolveOneCountsCost_le_opt2 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (a : ℝ) :
    let twoEN : ℝ := ((2 * G.edgeFinset.card : ℕ) : ℝ) / (Fintype.card V : ℝ)
    let pa : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X - Polynomial.C twoEN
    (chiSolveOneCountsCost
      #{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)}
      #{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0}).1 ≤
      chiInertiaPolyOpt G 2 := by
  intro twoEN pa
  have hpa_deg : pa.natDegree ≤ 2 := by
    refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ (by simp))
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
  have hpa_tr : ∑ i : Fin (Fintype.card V), pa.eval (G.adjEigenvalues i) = 0 := by
    simp only [pa, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
      Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C, Finset.sum_sub_distrib,
      Finset.sum_add_distrib, ← Finset.mul_sum, G.sum_adjEigenvalues_eq_zero,
      sum_sq_adjEigenvalues_eq_two_mul_card_edgeFinset G, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]
    have hne : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    rw [show twoEN = (2 * (G.edgeFinset.card : ℝ)) / (Fintype.card V : ℝ) by
      simp [twoEN]]
    rw [mul_div_cancel₀ _ hne, sub_self]
  rw [chiSolveOneCountsCost_def]
  split_ifs with h0
  · exact bot_le
  · push Not at h0
    have hpos : 0 < #{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)} :=
      Nat.pos_of_ne_zero h0.1
    have hneg : 0 < #{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0} :=
      Nat.pos_of_ne_zero h0.2
    have h1 := le_chiInertiaPolyOpt G hpa_deg hpa_tr hpos
    have hneg_deg : (-pa).natDegree ≤ 2 := (Polynomial.natDegree_neg pa).trans_le hpa_deg
    have hneg_tr : ∑ i : Fin (Fintype.card V), (-pa).eval (G.adjEigenvalues i) = 0 := by
      simp [hpa_tr]
    have hneg_pos : 0 < #{i : Fin (Fintype.card V) | 0 < (-pa).eval (G.adjEigenvalues i)} := by
      simpa using hneg
    have h2 := le_chiInertiaPolyOpt G hneg_deg hneg_tr hneg_pos
    simp only [Polynomial.eval_neg, Left.neg_pos_iff, Left.neg_neg_iff] at h2
    rcases le_total
      ((#{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0} : ℝ) /
        (#{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)} : ℝ))
      ((#{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)} : ℝ) /
        (#{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0} : ℝ)) with hle | hle
    · rw [max_eq_right hle]; exact h2
    · rw [max_eq_left hle]; exact h1

/-- Exactness of `chiSolveTwo`: `G.chiSolveTwo = G.chiInertiaPolyOpt 2`. -/
theorem chiSolveTwo_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    chiSolveTwo G = chiInertiaPolyOpt G 2 := by
  rw [chiSolveTwo_def, chiSolveTwoCost_def]; dsimp only
  split_ifs with hbot_cond
  · have hbot : G = ⊥ := by
      rcases hbot_cond with hE | hV
      · exact G.edgeFinset_eq_empty.mp (Finset.card_eq_zero.mp (by omega))
      · exact eq_bot_iff_forall_not_adj.mpr fun u _ ↦
          (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨u⟩) hV).elim
    exact (chiInertiaPolyOpt_bot G hbot 2).symm
  · push Not at hbot_cond
    have hE : 0 < G.edgeFinset.card := by omega
    have hV_pos : 0 < Fintype.card V := Nat.pos_of_ne_zero hbot_cond.2
    have : Nonempty V := Fintype.card_pos_iff.mp hV_pos
    set θ := List.ofFn (distinctEig G)
    set m := List.ofFn (distinctEigMult G)
    set pairs := θ.zip m
    set twoEN : ℝ := ((2 * G.edgeFinset.card : ℕ) : ℝ) / (Fintype.card V : ℝ)
    set bps := chiBreakpoints θ m twoEN
    set init := initTwoCountsCost pairs
    set sortedLex := HyperplaneArrangement.mergeSortCost
      (fun a b : ℝ ×ₗ ℕ ×ₗ Bool ↦ decide (a ≤ b)) (bps.map bpLexKey)
    set bpsSorted := sortedLex.1.map bpUnlexKey
    set grouped := groupBpsCost bpsSorted
    set rInit := chiSolveOneCountsCost init.1.2.1 init.1.2.2
    set sweep := sweepBpsAuxCost init.1.2.1 init.1.2.2 grouped.1 rInit.1
    set resOne := chiSolveOneCost θ m
    have hperm_lex : sortedLex.1.Perm (bps.map bpLexKey) :=
      HyperplaneArrangement.mergeSortCost_perm _ _
    have hperm : bpsSorted.Perm bps := by
      simpa [bpsSorted, List.map_map, Function.comp_def, bpUnlexKey, bpLexKey] using
        hperm_lex.map bpUnlexKey
    have hpair_lex : sortedLex.1.Pairwise (· ≤ ·) :=
      HyperplaneArrangement.mergeSortCost_sorted (fun _ _ ↦ decide_eq_true_iff) (bps.map bpLexKey)
    have hpair_le : (bpsSorted.map Prod.fst).Pairwise (· ≤ ·) := by
      rw [show bpsSorted.map Prod.fst = sortedLex.1.map (fun x ↦ (ofLex x).1) by
        simp [bpsSorted, bpUnlexKey]]
      exact hpair_lex.map _ fun _ _ h ↦ Prod.Lex.monotone_fst _ _ h
    have hgrp_pair : (grouped.1.map Prod.fst).Pairwise (· < ·) := by
      cases hss : bpsSorted with
      | nil => simp [grouped, groupBpsCost, hss]
      | cons p xs =>
        rcases p with ⟨b, m', fl⟩
        have hp' : (b :: xs.map Prod.fst).Pairwise (· ≤ ·) := by simpa [hss] using hpair_le
        have hg_eq : grouped = groupBpsCost ((b, m', fl) :: xs) := by rw [← hss]
        rw [hg_eq]
        simp only [groupBpsCost]
        split_ifs
        · exact groupBpsAux_pairwise_lt b m' 0 xs hp'
        · exact groupBpsAux_pairwise_lt b 0 m' xs hp'
    have hinit_eq := initTwoCountsCost_eq pairs
    set mZero := (pairs.map fun p ↦ if p.1 = 0 then p.2 else 0).sum
    have hm0 : init.1.1 = mZero := congrArg Prod.fst hinit_eq
    have hnp0 : init.1.2.1 = (pairs.map fun p ↦ if p.1 < 0 then p.2 else 0).sum :=
      congrArg (fun x ↦ x.2.1) hinit_eq
    have hnn0 : init.1.2.2 = (pairs.map fun p ↦ if 0 ≤ p.1 then p.2 else 0).sum :=
      congrArg (fun x ↦ x.2.2) hinit_eq
    have hgrp_spec := groupBpsCost_spec mZero bpsSorted
    have hgrp_pos_eq : ∀ a, grpPos grouped.1 a = bpsPos bps a := fun a ↦
      ((hgrp_spec.1 a).1).trans (by simp only [bpsPos]; exact (hperm.map (bpTermPos a)).sum_eq)
    have hgrp_neg_eq : ∀ a, grpNeg mZero grouped.1 a = bpsNeg mZero bps a := fun a ↦
      ((hgrp_spec.1 a).2).trans (by
        simp only [bpsNeg]; exact congrArg (mZero + ·) (hperm.map (bpTermNeg a)).sum_eq)
    have hsum_wpos : (grouped.1.map fun g ↦ g.2.1).sum =
        (pairs.map fun p ↦ if 0 < p.1 then p.2 else 0).sum := by
      rw [hgrp_spec.2.1, (hperm.map _).sum_eq]
      dsimp only [bps]
      rw [chiBreakpoints_def, filterMap_bps_sum]
      congr 1; refine List.map_congr_left fun p _ ↦ ?_
      by_cases h0 : p.1 = 0 <;> by_cases hgt : 0 < p.1 <;> simp_all
    have hsum_wneg : (grouped.1.map fun g ↦ g.2.2).sum =
        (pairs.map fun p ↦ if p.1 < 0 then p.2 else 0).sum := by
      rw [hgrp_spec.2.2, (hperm.map _).sum_eq]
      dsimp only [bps]
      rw [chiBreakpoints_def, filterMap_bps_sum]
      congr 1; refine List.map_congr_left fun p _ ↦ ?_
      rcases lt_trichotomy p.1 0 with hlt | heq | hgt
      · simp [hlt.ne, hlt.not_gt, hlt]
      · simp [heq]
      · simp [hgt.ne', hgt, hgt.not_gt]
    have hnn_split : init.1.2.2 = mZero + (grouped.1.map fun g ↦ g.2.1).sum := by
      rw [hnn0, hsum_wpos, show mZero = _ from rfl, ← List.sum_map_add]
      congr 1; refine List.map_congr_left fun p _ ↦ ?_
      rcases lt_trichotomy p.1 0 with hlt | heq | hgt
      · simp [hlt.not_ge, hlt.ne, hlt.not_gt]
      · simp [heq]
      · simp [hgt.le, hgt.ne', hgt]
    have hnp_split : init.1.2.1 = 0 + (grouped.1.map fun g ↦ g.2.2).sum := by
      rw [zero_add, hnp0, hsum_wneg]
    let aInit : ℝ := match grouped.1 with
      | [] => 0
      | (b₀, _, _) :: _ => b₀ - 1
    have haInit_lt : ∀ g ∈ grouped.1, aInit < g.1 := fun g hg ↦ by
      cases hgr : grouped.1 with
      | nil => simp [hgr] at hg
      | cons g₀ gs =>
        rcases g₀ with ⟨b₀, w1, w2⟩
        have hpair_g : (b₀ :: gs.map Prod.fst).Pairwise (· < ·) := by simpa [hgr] using hgrp_pair
        rw [hgr] at hg
        simp only [aInit, hgr]
        rcases List.mem_cons.mp hg with rfl | hgs
        · linarith
        · have hb₀_lt := List.rel_of_pairwise_cons hpair_g (List.mem_map.mpr ⟨g, hgs, rfl⟩)
          linarith
    have hinit_split := grpPos_neg_split mZero [] grouped.1 aInit (fun _ h ↦ by simp at h) haInit_lt
    simp only [List.nil_append, List.map_nil, List.sum_nil, zero_add, add_zero] at hinit_split
    have hex_init : rInit.1 ≠ ⊥ → ∃ a : ℝ,
        (chiSolveOneCountsCost (grpPos grouped.1 a) (grpNeg mZero grouped.1 a)).1 = rInit.1 :=
      fun _ ↦ ⟨aInit, by rw [hinit_split.1, hinit_split.2, ← zero_add (List.sum _), ← hnp_split,
        ← hnn_split]⟩
    have hsw_spec := sweepBpsAuxCost_spec mZero grouped.1 [] init.1.2.1 init.1.2.2 rInit.1
      (by simpa using hgrp_pair) (by simpa using hnp_split)
      (by simpa [add_zero] using hnn_split) le_rfl (by simpa using hex_init)
    simp only [List.nil_append] at hsw_spec
    have hone_eq : resOne.1 = chiInertiaPolyOpt G 1 := chiSolveOne_eq G
    have hone_le_two : chiInertiaPolyOpt G 1 ≤ chiInertiaPolyOpt G 2 := by
      by_cases hb1 : chiInertiaPolyOpt G 1 = ⊥
      · rw [hb1]; exact bot_le
      · obtain ⟨p, hp_deg, hp_sum, hp_pos, hp_eq⟩ := exists_poly_eq_chiInertiaPolyOpt G hb1
        rw [← hp_eq]
        exact le_chiInertiaPolyOpt G (hp_deg.trans (by decide)) hp_sum hp_pos
    refine le_antisymm (max_le ?_ (hone_eq.trans_le hone_le_two)) ?_
    · by_cases hsw_bot : sweep.1 = ⊥
      · rw [hsw_bot]; exact bot_le
      · obtain ⟨a, ha⟩ := hsw_spec.2 hsw_bot
        rw [← ha, hgrp_pos_eq a, hgrp_neg_eq a]
        obtain ⟨hp_card, hn_card⟩ := bpsPos_neg_eq_card_filter G hE a
        rw [hp_card, hn_card]
        exact chiSolveOneCountsCost_le_opt2 G a
    · by_cases hb2 : chiInertiaPolyOpt G 2 = ⊥
      · rw [hb2]; exact bot_le
      · obtain ⟨p, hp_deg, hp_sum, hp_pos, hp_eq⟩ := exists_poly_eq_chiInertiaPolyOpt G hb2
        rw [← hp_eq]
        rcases eq_or_ne (p.coeff 2) 0 with hc2_0 | hc2_ne
        · have hp_deg1 : p.natDegree ≤ 1 := by
            by_contra hgt; push Not at hgt
            have hd2 : p.natDegree = 2 := by omega
            have hlc : p.coeff 2 ≠ 0 := by
              rw [← hd2, ← Polynomial.leadingCoeff, ne_eq, Polynomial.leadingCoeff_eq_zero]
              intro h0; simp [h0] at hd2
            exact hlc hc2_0
          exact (le_chiInertiaPolyOpt G hp_deg1 hp_sum hp_pos).trans
            (hone_eq.symm ▸ le_max_right _ _)
        · have ha0 := coeff_zero_eq_neg_two_mul_card_edges_div_card_mul_coeff_two G hp_deg hp_sum
          have htwoEN_eq : 2 * (G.edgeFinset.card : ℝ) / (Fintype.card V : ℝ) = twoEN := by
            simp [twoEN]
          let a : ℝ := p.coeff 1 / p.coeff 2
          let pa : ℝ[X] := Polynomial.X ^ 2 + Polynomial.C a * Polynomial.X - Polynomial.C twoEN
          have hp_scale : ∀ x : ℝ, p.eval x = p.coeff 2 * pa.eval x := fun x ↦ by
            conv_lhs => rw [eq_quadratic_of_natDegree_le_two hp_deg]
            simp only [pa, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_mul,
              Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, ha0, htwoEN_eq, a]
            field_simp [hc2_ne]; ring
          have hsw_a := hsw_spec.1 a (fun _ h ↦ by simp at h)
          rw [hgrp_pos_eq a, hgrp_neg_eq a] at hsw_a
          obtain ⟨hp_card, hn_card⟩ := bpsPos_neg_eq_card_filter G hE a
          rw [hp_card, hn_card] at hsw_a
          have hp_neg := card_neg_pos_of_sum_eval_eq_zero G hp_sum hp_pos
          rcases lt_or_gt_of_ne hc2_ne with hc2_lt | hc2_gt
          · have hpos_iff : #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} =
                #{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0} := by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_scale]
              exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos_of_neg_of_neg hc2_lt h⟩
            have hneg_iff : #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} =
                #{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)} := by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_scale]
              exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_neg_of_pos hc2_lt h⟩
            have hpa_pos : 0 < #{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)} :=
              hneg_iff ▸ hp_neg
            have hpa_neg : 0 < #{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0} :=
              hpos_iff ▸ hp_pos
            have hval_le : ((1 +
                (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
                  (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) : ℝ) :
                WithBot ℝ) ≤
                (chiSolveOneCountsCost
                  #{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)}
                  #{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0}).1 := by
              rw [chiSolveOneCountsCost_def,
                ite_eq_right_iff.mpr fun h0 ↦ (h0.elim (fun h1 ↦ (hpa_pos.ne' h1).elim)
                  (fun h2 ↦ (hpa_neg.ne' h2).elim)),
                hpos_iff, hneg_iff, WithBot.coe_le_coe]
              exact add_le_add le_rfl (le_max_right _ _)
            exact hval_le.trans (hsw_a.trans (le_max_left _ _))
          · have hpos_iff : #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} =
                #{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)} := by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_scale]
              exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_pos hc2_gt h⟩
            have hneg_iff : #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} =
                #{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0} := by
              congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hp_scale]
              exact ⟨fun h ↦ by nlinarith, fun h ↦ mul_neg_of_pos_of_neg hc2_gt h⟩
            have hpa_pos : 0 < #{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)} :=
              hpos_iff ▸ hp_pos
            have hpa_neg : 0 < #{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0} :=
              hneg_iff ▸ hp_neg
            have hval_le : ((1 +
                (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
                  (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) : ℝ) :
                WithBot ℝ) ≤
                (chiSolveOneCountsCost
                  #{i : Fin (Fintype.card V) | 0 < pa.eval (G.adjEigenvalues i)}
                  #{i : Fin (Fintype.card V) | pa.eval (G.adjEigenvalues i) < 0}).1 := by
              rw [chiSolveOneCountsCost_def,
                ite_eq_right_iff.mpr fun h0 ↦ (h0.elim (fun h1 ↦ (hpa_pos.ne' h1).elim)
                  (fun h2 ↦ (hpa_neg.ne' h2).elim)),
                hpos_iff, hneg_iff, WithBot.coe_le_coe]
              exact add_le_add le_rfl (le_max_left _ _)
            exact hval_le.trans (hsw_a.trans (le_max_left _ _))

end GraphDegreeTwo

/-! ### 4. Concrete `[Nontrivial]` Witnesses ($K_3$, $C_4$, and $P_3$) -/

section Witnesses

/-- Exact $k = 2$ evaluation and operation bound on $K_3$: $\nu_2(K_3) = 3$. -/
theorem chiSolveTwo_completeGraph_fin_three :
    chiSolveTwo (completeGraph (Fin 3)) = ((3 : ℝ) : WithBot ℝ) ∧
    chiSolveTwoOps (completeGraph (Fin 3)) ≤ chiTwoOpsCoeff * 4 * (Nat.clog 2 4 + 1) := by
  have hchi2 : chiInertiaPolyOpt (completeGraph (Fin 3)) 2 = ((3 : ℝ) : WithBot ℝ) := by
    refine le_antisymm ?_ ?_
    · have hb :=
        chiInertiaPolyOpt_le_distChromaticNum_of_isPartiallyWalkRegular
          (isPartiallyWalkRegular_completeGraph (Fin 3) 2)
      have hd : (completeGraph (Fin 3)).distChromaticNum 2 = 3 := by
        change (⊤ : SimpleGraph (Fin 3)).distChromaticNum 2 = 3
        rw [distChromaticNum_top (by decide)]; norm_num
      rwa [hd] at hb
    · rw [← chiInertiaPolyOpt_completeGraph_fin_three_one]
      have hne : chiInertiaPolyOpt (completeGraph (Fin 3)) 1 ≠ ⊥ := by
        rw [chiInertiaPolyOpt_completeGraph_fin_three_one]; exact WithBot.coe_ne_bot
      obtain ⟨p, hp_deg, hp_sum, hp_pos, hp_eq⟩ :=
        exists_poly_eq_chiInertiaPolyOpt (completeGraph (Fin 3)) hne
      rw [← hp_eq]
      exact le_chiInertiaPolyOpt (completeGraph (Fin 3)) (hp_deg.trans (by decide)) hp_sum hp_pos
  have hops := chiSolveTwoOps_le (completeGraph (Fin 3))
  simp only [Fintype.card_fin] at hops
  exact ⟨(chiSolveTwo_eq _).trans hchi2, hops⟩

/-- Exact $k = 2$ evaluation and operation bound on $C_4$: $\nu_2(C_4) = 4 > \nu_1(C_4) = 2$. -/
theorem chiSolveTwo_cycleGraph_four :
    chiSolveTwo (cycleGraph 4) = ((4 : ℝ) : WithBot ℝ) ∧
    chiSolveOne (cycleGraph 4) < chiSolveTwo (cycleGraph 4) ∧
    chiSolveTwoOps (cycleGraph 4) ≤ chiTwoOpsCoeff * 5 * (Nat.clog 2 5 + 1) := by
  have h2 : chiSolveTwo (cycleGraph 4) = ((4 : ℝ) : WithBot ℝ) :=
    (chiSolveTwo_eq _).trans chiInertiaPolyOpt_cycleGraph_four_two
  have h1 : chiSolveOne (cycleGraph 4) = ((2 : ℝ) : WithBot ℝ) :=
    chiInertiaPolyOpt_cycleGraph_four_one.2.1
  have hops := chiSolveTwoOps_le (cycleGraph 4)
  simp only [Fintype.card_fin] at hops
  refine ⟨h2, ?_, hops⟩
  rw [h1, h2]; exact WithBot.coe_lt_coe.mpr (by norm_num)

/-- Exact $k = 2$ evaluation on the non-$2$-partially-walk-regular graph $P_3$:
$\nu_2(P_3) = 3 > \nu_1(P_3) = 2$. -/
theorem chiSolveTwo_pathGraph_three :
    chiSolveTwo (pathGraph 3) = ((3 : ℝ) : WithBot ℝ) ∧
    chiSolveOne (pathGraph 3) < chiSolveTwo (pathGraph 3) ∧
    ¬ (pathGraph 3).IsPartiallyWalkRegular 2 := by
  have hnum : numDistinctEigenvalues (pathGraph 3) = 3 := numDistinctEigenvalues_pathGraph_three
  let e : Fin 3 ≃ Fin (numDistinctEigenvalues (pathGraph 3)) := (finCongr hnum).symm
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heig : ∀ j : Fin 3, distinctEig (pathGraph 3) (e j) =
      if j = 0 then Real.sqrt 2 else if j = 1 then 0 else -Real.sqrt 2 := fun j ↦ by
    fin_cases j <;> simp [e, distinctEig_pathGraph_three]
  have hmult : ∀ j : Fin 3, distinctEigMult (pathGraph 3) (e j) = 1 := fun j ↦
    distinctEigMult_pathGraph_three (e j)
  have hopt2 : chiInertiaPolyOpt (pathGraph 3) 2 = ((3 : ℝ) : WithBot ℝ) := by
    refine le_antisymm ?_ ?_
    · by_cases hbot : chiInertiaPolyOpt (pathGraph 3) 2 = ⊥
      · rw [hbot]; exact bot_le
      · obtain ⟨p, _, hp_sum, hp_pos, hp_eq⟩ :=
          exists_poly_eq_chiInertiaPolyOpt (pathGraph 3) hbot
        rw [← hp_eq, WithBot.coe_le_coe]
        have hneg := card_neg_pos_of_sum_eval_eq_zero (pathGraph 3) hp_sum hp_pos
        have hdisj : Disjoint
            (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦
              0 < p.eval ((pathGraph 3).adjEigenvalues i))
            (Finset.univ.filter fun i : Fin (Fintype.card (Fin 3)) ↦
              p.eval ((pathGraph 3).adjEigenvalues i) < 0) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
        have hsum_le : #{i | 0 < p.eval ((pathGraph 3).adjEigenvalues i)} +
            #{i | p.eval ((pathGraph 3).adjEigenvalues i) < 0} ≤ 3 := by
          rw [← Finset.card_union_of_disjoint hdisj]
          exact (Finset.card_le_univ _).trans_eq (by simp)
        have hdiv : (#{i | p.eval ((pathGraph 3).adjEigenvalues i) < 0} : ℝ) /
            (#{i | 0 < p.eval ((pathGraph 3).adjEigenvalues i)} : ℝ) ≤ 2 := by
          rw [div_le_iff₀ (Nat.cast_pos.mpr hp_pos)]
          exact_mod_cast (by omega : #{i | p.eval ((pathGraph 3).adjEigenvalues i) < 0} ≤
            2 * #{i | 0 < p.eval ((pathGraph 3).adjEigenvalues i)})
        linarith
    · let q : ℝ[X] := -Polynomial.X ^ 2 + Polynomial.C (4 / 3)
      have hq_deg : q.natDegree ≤ 2 := by
        refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ (by simp))
        simp [Polynomial.natDegree_neg]
      have hq_ev : ∀ x, q.eval x = -x ^ 2 + 4 / 3 := fun x ↦ by simp [q]
      have hq_sum : ∑ i : Fin (Fintype.card (Fin 3)),
          q.eval ((pathGraph 3).adjEigenvalues i) = 0 := by
        rw [sum_eval_adjEigenvalues_eq_sum_distinctEig (pathGraph 3) q,
          ← Fintype.sum_equiv e
            (fun j : Fin 3 ↦ (distinctEigMult (pathGraph 3) (e j) : ℝ) *
              q.eval (distinctEig (pathGraph 3) (e j)))
            (fun j ↦ (distinctEigMult (pathGraph 3) j : ℝ) * q.eval (distinctEig (pathGraph 3) j))
            (fun _ ↦ rfl),
          Fin.sum_univ_three, heig 0, heig 1, heig 2, hmult 0, hmult 1, hmult 2,
          hq_ev, hq_ev, hq_ev]
        simp only [ ↓reduceIte, Fin.isValue, one_ne_zero, Fin.reduceEq, Nat.cast_one, one_mul,
          neg_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hq_pos : #{i : Fin (Fintype.card (Fin 3)) |
          0 < q.eval ((pathGraph 3).adjEigenvalues i)} = 1 := by
        rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig (pathGraph 3) q (fun x ↦ 0 < x),
          Finset.sum_filter, ← Fintype.sum_equiv e
            (fun j : Fin 3 ↦ if 0 < q.eval (distinctEig (pathGraph 3) (e j))
              then distinctEigMult (pathGraph 3) (e j) else 0)
            (fun j ↦ if 0 < q.eval (distinctEig (pathGraph 3) j)
              then distinctEigMult (pathGraph 3) j else 0) (fun _ ↦ rfl),
          Fin.sum_univ_three, heig 0, heig 1, heig 2, hmult 0, hmult 1, hmult 2]
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, hq_ev, neg_sq,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hq_neg : #{i : Fin (Fintype.card (Fin 3)) |
          q.eval ((pathGraph 3).adjEigenvalues i) < 0} = 2 := by
        rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig (pathGraph 3) q (fun x ↦ x < 0),
          Finset.sum_filter, ← Fintype.sum_equiv e
            (fun j : Fin 3 ↦ if q.eval (distinctEig (pathGraph 3) (e j)) < 0
              then distinctEigMult (pathGraph 3) (e j) else 0)
            (fun j ↦ if q.eval (distinctEig (pathGraph 3) j) < 0
              then distinctEigMult (pathGraph 3) j else 0) (fun _ ↦ rfl),
          Fin.sum_univ_three, heig 0, heig 1, heig 2, hmult 0, hmult 1, hmult 2]
        simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq, hq_ev, neg_sq,
          Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hle := le_chiInertiaPolyOpt (pathGraph 3) hq_deg hq_sum (by rw [hq_pos]; norm_num)
      rw [hq_pos, hq_neg] at hle; norm_num at hle; exact hle
  have h2 : chiSolveTwo (pathGraph 3) = ((3 : ℝ) : WithBot ℝ) := (chiSolveTwo_eq _).trans hopt2
  refine ⟨h2, ?_, not_isPartiallyWalkRegular_pathGraph_three_two⟩
  rw [chiSolveOne_pathGraph_three, h2]; exact WithBot.coe_lt_coe.mpr (by norm_num)

end Witnesses

end Papers.arxiv_2605_00524
