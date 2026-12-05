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

public import PaperLib.Geometry.HyperplaneArrangement.FaceSampling
public import PaperLib.Geometry.HyperplaneArrangement.Regions
public import Papers.arxiv_2605_00524.Preliminaries
public import Papers.arxiv_2605_00524.ChiComplexity

import Papers.arxiv_2605_00524.MilpImprovements

/-!
# Complexity of the Inertia-Type Bound on $\alpha_k(G)$ (`arXiv:2605.00524v3`)

This module formalizes Section 4.1.1, Corollary 4.2, Theorem 4.4, and Appendix B.1.1 of Aida
Abiad, Stan van Hoesel, and Valentin Michaux, *Optimization and complexity of inertia-type bounds on
the independence and chromatic numbers of graph powers* (`arXiv:2605.00524v3`), under standard Lean
axioms:

1. **Diagonal and spectral preprocessing (Section 4.1)**: `matMulCost` and `diagPowersCost`
   iteratively form $A^0, \dots, A^k$ and extract $(A^i)_{vv}$ in
   $2 k n^3 + (k + 1) n = \mathcal{O}(k n^3)$ ops; `alphaPreprocessingCost` combines
   `sortAndGroupSpectrumCost` and `graphDiagPowersCost` in
   $(2 k + 6)(|V| + 1)^3 = \mathcal{O}(n^3)$ ops for fixed $k$, alongside explicit low-degree
   identities $(A^0)_{vv} = 1$, $(A^1)_{vv} = 0$, $(A^2)_{vv} = d(v)$ and boundary values
   $\mu_0(G) = |V|$, $\mu_k(\bot) = |V|$.
2. **Polynomial time for fixed $k$ (Proposition 4.1 & Corollary 4.2)**: `evalEigLin` and `diagLin`
   define the central arrangement `alphaArrangement` of at most $d + 1 + n \le 2 n$ hyperplanes in
   $\mathbb{R}^{k+1}$ (`alpha_feasible_and_obj_const_on_face`, Buck's bounds
   `card_faceOfDim_alphaArrangement_le` and `card_face_alphaArrangement_le`), and sampling via
   `HyperplaneArrangement.sampleArrangementCost (k + 1)` yields `alphaSolveFixedKCost`
   (`alphaSolveFixedK_eq`, `alphaSolveFixedKOps_le`).
3. **Linear-time algorithm for $k = 1$ (Theorem 4.4 & Appendix B.1.1)**: closed-form formulas
   `alphaInertiaPolyOpt_one` and `alphaInertiaPolyOpt_one_eq_min_sum_distinctEig`, constant-time
   `alphaSolveOneCountsCost`, linear-time `alphaSolveOneCost` (`alphaSolveOne_eq`), and combined
   spectral-grouping solver `sortGroupAndAlphaOneCost` in $\mathcal{O}(n \log n)$ ops.
4. **Concrete `[Nontrivial]` witnesses**: $K_3$, $C_4$, and $P_3$.

## Main declarations

* **Preprocessing**: `matMulCost`, `diagPowersCost`, `diagPowersCost_fst_eq`,
  `diagPowersCost_ops_eq`, `diagPowersCost_ops_le`, `graphDiagPowersCost`,
  `graphDiagPowersCost_fst_eq`, `graphDiagPowersCost_ops_le`, `adjMatrix_pow_zero_diag`,
  `adjMatrix_pow_one_diag`, `adjMatrix_pow_two_diag`, `alphaPreprocessingCost`,
  `alphaPreprocessingCost_fst_eq`, `alphaPreprocessingCost_ops_le`, `alphaInertiaPolyOpt_zero`,
  `alphaInertiaPolyOpt_bot`.
* **Fixed-$k$ arrangement and solver**: `diagLin`, `diagLin_eq_aeval_diag`, `alphaArrangement`,
  `alphaArrangement_card_le`, `alpha_feasible_and_obj_const_on_face`,
  `card_faceOfDim_alphaArrangement_le`, `card_face_alphaArrangement_le`, `alphaFixedKHyps`,
  `checkDiagsCost`, `evalAlphaObjCost`, `alphaDiagVectors`, `alphaSolveFixedKCost`,
  `alphaSolveFixedK`, `alphaSolveFixedKOps`, `alphaFixedKCoeff`, `alphaFixedKExp`,
  `alphaSolveFixedK_eq`, `alphaSolveFixedKOps_le`.
* **Degree-one algorithm and witnesses**: `alphaInertiaPolyOpt_one`,
  `alphaInertiaPolyOpt_one_eq_min_sum_distinctEig`, `alphaSolveOneCountsCost`,
  `tallyNonnegNonposCost`, `alphaSolveOneCost`, `alphaSolveOne`, `alphaSolveOneOps`,
  `alphaSolveOne_eq`, `sortGroupAndAlphaOneCost`, `sortGroupAndAlphaOneCost_adjEigenvalues_eq`,
  `sortGroupAndAlphaOneCost_ops_le`, `alphaSolveOne_completeGraph_fin_three`,
  `alphaSolveOne_cycleGraph_four`, `alphaSolveOne_pathGraph_three`.

## Source correspondence

* `FinalPaper.tex` (`arXiv:2605.00524v3`):
  - Section 4.1 (Diagonal and spectral preprocessing): `matMulCost`, `diagPowersCost`,
    `graphDiagPowersCost`, `alphaPreprocessingCost`, `adjMatrix_pow_zero_diag`,
    `adjMatrix_pow_one_diag`, `adjMatrix_pow_two_diag`.
  - Section 4.2, Proposition 4.1 & Corollary 4.2 (Fixed-$k$ polynomial-time algorithm for
    $\mu_k(G)$): `diagLin`, `alphaArrangement`, `alpha_feasible_and_obj_const_on_face`,
    `card_faceOfDim_alphaArrangement_le`, `card_face_alphaArrangement_le`, `alphaSolveFixedKCost`,
    `alphaSolveFixedK_eq`, `alphaSolveFixedKOps_le`.
  - Section 4.3 & Appendix B.1.1, Theorem 4.4 (Linear-time algorithm for $k = 1$):
    `alphaInertiaPolyOpt_one`, `alphaInertiaPolyOpt_one_eq_min_sum_distinctEig`,
    `alphaSolveOneCost`, `alphaSolveOne_eq`, `sortGroupAndAlphaOneCost`.
-/

public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2605_00524

open SimpleGraph

/-! ### 1. Diagonal and Spectral Preprocessing (Section 4.1) -/

section Preprocessing

/-- Standard $n \times n$ real matrix multiplication $A B$ paired with its arithmetic operation
count $2 n^3$ ($n^2$ inner products of length $n$). -/
noncomputable def matMulCost {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ × ℕ := (A * B, 2 * n ^ 3)

/-- Definitional unfolding of `matMulCost`. -/
theorem matMulCost_def {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    matMulCost A B = (A * B, 2 * n ^ 3) := by rfl

/-- First projection of `matMulCost`. -/
@[simp, grind =]
theorem matMulCost_fst {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (matMulCost A B).1 = A * B := by rfl

/-- Operation count of `matMulCost`. -/
@[simp, grind =]
theorem matMulCost_snd {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℝ) :
    (matMulCost A B).2 = 2 * n ^ 3 := by rfl

/-- Auxiliary accumulator computing `(diags, A^k, ops)` iteratively for $0 \le i \le k$. -/
noncomputable def diagPowersAux {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (k : ℕ) → (Fin (k + 1) → Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ × ℕ
  | 0 =>
    let M₀ : Matrix (Fin n) (Fin n) ℝ := 1
    (fun _ v ↦ M₀ v v, M₀, n)
  | k + 1 =>
    let prev := diagPowersAux A k
    let prod := matMulCost prev.2.1 A
    (Fin.snoc prev.1 (fun v ↦ prod.1 v v), prod.1, prev.2.2 + prod.2 + n)

private lemma diagPowersAux_mat_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, (diagPowersAux A k).2.1 = A ^ k
  | 0 => by simp [diagPowersAux]
  | k + 1 => by simp only [diagPowersAux, matMulCost_fst, diagPowersAux_mat_eq A k, pow_succ]

private lemma diagPowersAux_fst_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (i : Fin (k + 1)) (v : Fin n), (diagPowersAux A k).1 i v = (A ^ i.1) v v
  | 0, i, v => by have hi : i = 0 := Fin.eq_zero i; subst hi; simp [diagPowersAux]
  | k + 1, i, v => by
    simp only [diagPowersAux, matMulCost_fst, diagPowersAux_mat_eq A k, ← pow_succ]
    refine Fin.lastCases (by simp [Fin.snoc_last]) (fun j ↦ ?_) i
    simp [Fin.snoc_castSucc, diagPowersAux_fst_eq A k j v]

private lemma diagPowersAux_ops_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ k : ℕ, (diagPowersAux A k).2.2 = 2 * k * n ^ 3 + (k + 1) * n
  | 0 => by simp [diagPowersAux]
  | k + 1 => by simp only [diagPowersAux, matMulCost_snd, diagPowersAux_ops_eq A k]; ring

/-- Iteratively computes $A^0, \dots, A^k$ and extracts all diagonal entries $(A^i)_{vv}$ for
$0 \le i \le k$ and $v \in \mathrm{Fin}\,n$, paired with the arithmetic operation count. -/
noncomputable def diagPowersCost {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (Fin (k + 1) → Fin n → ℝ) × ℕ :=
  let res := diagPowersAux A k; (res.1, res.2.2)

/-- Definitional unfolding of `diagPowersCost`. -/
theorem diagPowersCost_def {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    diagPowersCost A k = ((diagPowersAux A k).1, (diagPowersAux A k).2.2) := by rfl

/-- Exactness of `diagPowersCost`: the $(i, v)$ entry equals $(A^i)_{vv}$. -/
@[simp, grind =]
theorem diagPowersCost_fst_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ)
    (i : Fin (k + 1)) (v : Fin n) :
    (diagPowersCost A k).1 i v = (A ^ i.1) v v := diagPowersAux_fst_eq A k i v

/-- Exact operation count of `diagPowersCost`: $2 k n^3 + (k + 1) n$ operations. -/
theorem diagPowersCost_ops_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (diagPowersCost A k).2 = 2 * k * n ^ 3 + (k + 1) * n := diagPowersAux_ops_eq A k

/-- Polynomial operation bound in $n$ for `diagPowersCost` at fixed degree $k$. -/
theorem diagPowersCost_ops_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (k : ℕ) :
    (diagPowersCost A k).2 ≤ (2 * k + 1) * (n + 1) ^ 3 := by
  rw [diagPowersCost_ops_eq]; nlinarith [pow_nonneg (Nat.zero_le n) 2]

section GraphPreprocessing

variable {V : Type*} [Fintype V]

private lemma submatrix_equiv_pow_apply [DecidableEq V] {n : ℕ} (M : Matrix V V ℝ)
    (e : V ≃ Fin n) :
    ∀ (m : ℕ) (u w : Fin n), ((M.submatrix e.symm e.symm) ^ m) u w = (M ^ m) (e.symm u) (e.symm w)
  | 0, u, w => by simp [Matrix.one_apply, e.symm.injective.eq_iff]
  | m + 1, u, w => by
    simp only [pow_succ, Matrix.mul_apply, submatrix_equiv_pow_apply M e m]
    exact Fintype.sum_equiv e.symm
      (fun j : Fin n ↦ (M ^ m) (e.symm u) (e.symm j) * M (e.symm j) (e.symm w))
      (fun x : V ↦ (M ^ m) (e.symm u) x * M x (e.symm w)) (fun _ ↦ rfl)

/-- Extracts the adjacency power diagonals $((A_G^i)_{vv})_{0 \le i \le k,\, v \in V}$ indexed via
`Fintype.equivFin V`, paired with the arithmetic operation count. -/
noncomputable def graphDiagPowersCost (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (Fin (k + 1) → Fin (Fintype.card V) → ℝ) × ℕ :=
  let e := Fintype.equivFin V
  diagPowersCost ((G.adjMatrix ℝ).submatrix e.symm e.symm) k

/-- Definitional unfolding of `graphDiagPowersCost`. -/
theorem graphDiagPowersCost_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    graphDiagPowersCost G k =
      diagPowersCost
        ((G.adjMatrix ℝ).submatrix (Fintype.equivFin V).symm (Fintype.equivFin V).symm) k := by rfl

/-- Polynomial operation bound for `graphDiagPowersCost`. -/
theorem graphDiagPowersCost_ops_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (graphDiagPowersCost G k).2 ≤ (2 * k + 1) * (Fintype.card V + 1) ^ 3 := by
  rw [graphDiagPowersCost_def]; exact diagPowersCost_ops_le _ k

variable [DecidableEq V]

/-- Exactness of `graphDiagPowersCost`: entry $(i, u)$ equals $(A_G^i)_{v v}$ at
$v = (\mathrm{Fintype.equivFin}\,V)^{-1}(u)$. -/
@[simp, grind =]
theorem graphDiagPowersCost_fst_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (i : Fin (k + 1)) (u : Fin (Fintype.card V)) :
    (graphDiagPowersCost G k).1 i u =
      ((G.adjMatrix ℝ) ^ i.1) ((Fintype.equivFin V).symm u) ((Fintype.equivFin V).symm u) := by
  rw [graphDiagPowersCost_def, diagPowersCost_fst_eq]
  exact submatrix_equiv_pow_apply (G.adjMatrix ℝ) (Fintype.equivFin V) i.1 u u

/-- Explicit degree-$0$ diagonal identity $(A_G^0)_{vv} = 1$. -/
theorem adjMatrix_pow_zero_diag (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.adjMatrix ℝ) ^ 0) v v = 1 := by simp

/-- Explicit degree-$1$ diagonal identity $(A_G^1)_{vv} = 0$ for loopless simple graphs. -/
theorem adjMatrix_pow_one_diag (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.adjMatrix ℝ) ^ 1) v v = 0 := by simp

/-- Explicit degree-$2$ diagonal identity $(A_G^2)_{vv} = d_G(v)$. -/
theorem adjMatrix_pow_two_diag (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    ((G.adjMatrix ℝ) ^ 2) v v = (G.degree v : ℝ) := adjMatrix_sq_apply_self G v

private lemma nat_add_one_le_two_pow : ∀ n : ℕ, n + 1 ≤ 2 ^ n
  | 0 => by decide
  | n + 1 => by
    have ih := nat_add_one_le_two_pow n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_pow n 2 (by decide)
    rw [pow_succ]; omega

private lemma clog_two_add_one_le (n : ℕ) : Nat.clog 2 (n + 1) ≤ n :=
  (Nat.clog_le_iff_le_pow (by decide)).mpr (nat_add_one_le_two_pow n)

/-- Combined post-spectrum preprocessing: sorts and groups the eigenvalue list into
$(\theta_j, m_j)$ pairs via `sortAndGroupSpectrumCost` and computes all adjacency power diagonals
up to degree $k$ via `graphDiagPowersCost`. -/
noncomputable def alphaPreprocessingCost (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (List (ℝ × ℕ) × (Fin (k + 1) → Fin (Fintype.card V) → ℝ)) × ℕ :=
  let sg := sortAndGroupSpectrumCost (List.ofFn G.adjEigenvalues)
  let dp := graphDiagPowersCost G k
  ((sg.1, dp.1), sg.2 + dp.2)

/-- Definitional unfolding of `alphaPreprocessingCost`. -/
theorem alphaPreprocessingCost_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    alphaPreprocessingCost G k =
      let sg := sortAndGroupSpectrumCost (List.ofFn G.adjEigenvalues)
      let dp := graphDiagPowersCost G k
      ((sg.1, dp.1), sg.2 + dp.2) := by rfl

/-- Exactness of `alphaPreprocessingCost`: recovers the strictly decreasing `(distinctEig,
distinctEigMult)` pair list and all power diagonals $((A_G^i)_{vv})_{i \le k}$. -/
theorem alphaPreprocessingCost_fst_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (alphaPreprocessingCost G k).1.1 =
      List.ofFn (fun j : Fin (numDistinctEigenvalues G) ↦
        (distinctEig G j, distinctEigMult G j)) ∧
    ∀ (i : Fin (k + 1)) (u : Fin (Fintype.card V)),
      (alphaPreprocessingCost G k).1.2 i u =
        ((G.adjMatrix ℝ) ^ i.1) ((Fintype.equivFin V).symm u)
          ((Fintype.equivFin V).symm u) := by
  rw [alphaPreprocessingCost_def]
  exact ⟨sortAndGroupSpectrumCost_adjEigenvalues_eq_ofFn G, graphDiagPowersCost_fst_eq G k⟩

/-- Cubic operation bound for `alphaPreprocessingCost`: given the spectrum list, sorting/grouping
eigenvalues and extracting all power diagonals up to fixed degree $k$ uses at most
$(2 k + 6) (|V| + 1)^3 = \mathcal{O}(n^3)$ operations. -/
theorem alphaPreprocessingCost_ops_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (alphaPreprocessingCost G k).2 ≤ (2 * k + 6) * (Fintype.card V + 1) ^ 3 := by
  rw [alphaPreprocessingCost_def]; dsimp only
  set n := Fintype.card V
  have hsg := sortAndGroupSpectrumCost_ops_le (List.ofFn G.adjEigenvalues)
  rw [List.length_ofFn] at hsg
  have hclog : Nat.clog 2 (n + 1) + 1 ≤ n + 1 := Nat.succ_le_succ (clog_two_add_one_le n)
  have hsg_cubic : (sortAndGroupSpectrumCost (List.ofFn G.adjEigenvalues)).2 ≤ 5 * (n + 1) ^ 3 :=
    calc (sortAndGroupSpectrumCost (List.ofFn G.adjEigenvalues)).2
      _ ≤ 5 * (n + 1) * (Nat.clog 2 (n + 1) + 1) := hsg
      _ ≤ 5 * (n + 1) * (n + 1) := Nat.mul_le_mul_left _ hclog
      _ ≤ 5 * (n + 1) * ((n + 1) * (n + 1)) :=
          Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos n))
      _ = 5 * (n + 1) ^ 3 := by ring
  have hdp := graphDiagPowersCost_ops_le G k
  linarith

/-- At degree $k = 0$, every admissible constant polynomial is nonnegative on all eigenvalues, so
$\mu_0(G) = |V|$. -/
@[simp, grind =]
theorem alphaInertiaPolyOpt_zero (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaInertiaPolyOpt G 0 = Fintype.card V := by
  refine le_antisymm (alphaInertiaPolyOpt_le_card G 0) ?_
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · simp
  · obtain ⟨p, hp_deg, hp_diag, hp_card⟩ := exists_poly_eq_alphaInertiaPolyOpt G 0
    obtain ⟨a, rfl⟩ := exists_coeffPoly_eq_of_natDegree_le hp_deg
    have ha0 : 0 ≤ a 0 := by
      have hv := hp_diag v₀
      rw [aeval_adjMatrix_coeffPoly_diag, Fin.sum_univ_one] at hv; simpa using hv
    have hall : ∀ i : Fin (Fintype.card V),
        0 ≤ (coeffPoly a).eval (G.adjEigenvalues i) := fun i ↦ by
      rw [eval_coeffPoly, Fin.sum_univ_one]; simpa using ha0
    rw [← hp_card, Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_univ, Fintype.card_fin]

/-- For an edgeless graph $G = \bot$, $\mu_k(G) = |V|$ for every $k \ge 0$. -/
theorem alphaInertiaPolyOpt_bot (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G = ⊥) (k : ℕ) :
    alphaInertiaPolyOpt G k = Fintype.card V := by
  refine le_antisymm (alphaInertiaPolyOpt_le_card G k) ?_
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · simp
  · obtain ⟨p, hp_deg, hp_diag, hp_card⟩ := exists_poly_eq_alphaInertiaPolyOpt G k
    obtain ⟨a, rfl⟩ := exists_coeffPoly_eq_of_natDegree_le hp_deg
    have hadj0 : G.adjMatrix ℝ = 0 := by subst hG; ext u w; simp
    have hp0 : 0 ≤ (coeffPoly a).eval 0 := by
      have hv := hp_diag v₀
      rw [aeval_adjMatrix_coeffPoly_diag, hadj0] at hv
      have hsum : (∑ i : Fin (k + 1), a i * ((0 : Matrix V V ℝ) ^ i.1) v₀ v₀) =
          (coeffPoly a).eval 0 := by
        rw [eval_coeffPoly]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rcases eq_or_ne i.1 0 with h0 | hne
        · simp [h0]
        · simp [zero_pow hne]
      rwa [hsum] at hv
    have heig0 : ∀ i : Fin (Fintype.card V), G.adjEigenvalues i = 0 := fun i ↦ by
      have hev := G.eval_signedAdjCharpoly_adjEigenvalues i
      subst hG
      rw [signedAdjCharpoly_bot, Polynomial.eval_pow, Polynomial.eval_neg, Polynomial.eval_X,
        pow_eq_zero_iff'] at hev
      exact neg_eq_zero.mp hev.1
    have hall : ∀ i : Fin (Fintype.card V),
        0 ≤ (coeffPoly a).eval (G.adjEigenvalues i) := fun i ↦ by rw [heig0 i]; exact hp0
    rw [← hp_card, Finset.filter_true_of_mem fun i _ ↦ hall i, Finset.card_univ, Fintype.card_fin]

end GraphPreprocessing

end Preprocessing

/-! ### 2. Polynomial Time for Fixed $k$ (Corollary 4.2) -/

section FixedK

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Linear functional $a \mapsto \sum_{i=0}^k a_i (A_G^i)_{vv}$ on $\mathbb{R}^{k+1}$ evaluating
the $(v, v)$ diagonal entry of $p_a(A_G)$. -/
noncomputable def diagLin (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V) :
    (Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ where
  toFun a := ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v
  map_add' _ _ := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, RingHom.id_apply]

/-- Application formula for `diagLin`. -/
@[simp, grind =]
theorem diagLin_apply (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V)
    (a : Fin (k + 1) → ℝ) :
    diagLin G k v a = ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v := by rfl

/-- `diagLin G k v a` equals the $(v, v)$ entry of `(coeffPoly a)(A_G)`. -/
theorem diagLin_eq_aeval_diag (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V)
    (a : Fin (k + 1) → ℝ) :
    diagLin G k v a = (Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)) v v :=
  (aeval_adjMatrix_coeffPoly_diag G a v).symm

/-- Central hyperplane arrangement in $\mathbb{R}^{k+1}$ governing $\mu_k(G)$, indexed by
`Fin (numDistinctEigenvalues G) ⊕ V`. -/
noncomputable def alphaArrangement (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    (Fin (numDistinctEigenvalues G) ⊕ V) → ((Fin (k + 1) → ℝ) →ₗ[ℝ] ℝ) × ℝ
  | Sum.inl j => (evalEigLin (distinctEig G j) k, 0)
  | Sum.inr v => (diagLin G k v, 0)

/-- Definitional unfolding of `alphaArrangement`. -/
theorem alphaArrangement_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (idx : Fin (numDistinctEigenvalues G) ⊕ V) :
    alphaArrangement G k idx =
      match idx with
      | Sum.inl j => (evalEigLin (distinctEig G j) k, 0)
      | Sum.inr v => (diagLin G k v, 0) := by rfl

/-- Evaluation of an eigenvalue hyperplane `Sum.inl j` in `alphaArrangement G k`. -/
@[simp, grind =]
theorem eval_alphaArrangement_inl (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (j : Fin (numDistinctEigenvalues G)) (a : Fin (k + 1) → ℝ) :
    HyperplaneArrangement.eval (alphaArrangement G k (Sum.inl j)) a =
      (coeffPoly a).eval (distinctEig G j) := by
  rw [alphaArrangement_def, HyperplaneArrangement.eval_mk, sub_zero, eval_coeffPoly]; rfl

/-- Evaluation of a vertex diagonal hyperplane `Sum.inr v` in `alphaArrangement G k`. -/
@[simp, grind =]
theorem eval_alphaArrangement_inr (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (v : V)
    (a : Fin (k + 1) → ℝ) :
    HyperplaneArrangement.eval (alphaArrangement G k (Sum.inr v)) a =
      (Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)) v v := by
  rw [alphaArrangement_def, HyperplaneArrangement.eval_mk, sub_zero, diagLin_eq_aeval_diag]

/-- The arrangement `alphaArrangement G k` has at most $d + 1 + |V| \le 2 |V|$ hyperplanes. -/
theorem alphaArrangement_card_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    Fintype.card (Fin (numDistinctEigenvalues G) ⊕ V) ≤ 2 * Fintype.card V := by
  rw [Fintype.card_sum, Fintype.card_fin]; have := numDistinctEigenvalues_le_card G; omega

private lemma nonneg_iff_of_sign_eq {x y : ℝ} (h : SignType.sign x = SignType.sign y) :
    0 ≤ x ↔ 0 ≤ y := by
  rcases lt_trichotomy x 0 with hx | rfl | hx <;> rcases lt_trichotomy y 0 with hy | rfl | hy
  all_goals simp [sign_neg, sign_pos, *] at h
  all_goals constructor <;> intro h0 <;> linarith

/-- On every face of `alphaArrangement G k`, both diagonal feasibility and the inertia objective
$|\{i : p_a(\lambda_i) \ge 0\}|$ are constant. -/
theorem alpha_feasible_and_obj_const_on_face (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (F : HyperplaneArrangement.Face (alphaArrangement G k)) {a b : Fin (k + 1) → ℝ}
    (ha : a ∈ F.1) (hb : b ∈ F.1) :
    ((∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)) v v) ↔
      (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly b)) v v)) ∧
    #{i : Fin (Fintype.card V) | 0 ≤ (coeffPoly a).eval (G.adjEigenvalues i)} =
      #{i : Fin (Fintype.card V) | 0 ≤ (coeffPoly b).eval (G.adjEigenvalues i)} := by
  have hs := (HyperplaneArrangement.signOfFace_eq_signVector ha).symm.trans
    (HyperplaneArrangement.signOfFace_eq_signVector hb)
  have hsgn_diag (v : V) :
      SignType.sign ((Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)) v v) =
        SignType.sign ((Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly b)) v v) := by
    simpa [HyperplaneArrangement.signVector_apply] using congrFun hs (Sum.inr v)
  have hsgn_eig (j : Fin (numDistinctEigenvalues G)) :
      SignType.sign ((coeffPoly a).eval (distinctEig G j)) =
        SignType.sign ((coeffPoly b).eval (distinctEig G j)) := by
    simpa [HyperplaneArrangement.signVector_apply] using congrFun hs (Sum.inl j)
  refine ⟨forall_congr' fun v ↦ nonneg_iff_of_sign_eq (hsgn_diag v), ?_⟩
  rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a) (fun x ↦ 0 ≤ x),
    card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly b) (fun x ↦ 0 ≤ x),
    Finset.sum_filter, Finset.sum_filter]
  exact Finset.sum_congr rfl fun j _ ↦ if_congr (nonneg_iff_of_sign_eq (hsgn_eig j)) rfl rfl

/-- Buck's upper bound on the number of full-dimensional cells of `alphaArrangement G k`:
at most $\sum_{r=0}^{k+1} \binom{2 |V|}{r}$. -/
theorem card_faceOfDim_alphaArrangement_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Fintype.card (HyperplaneArrangement.FaceOfDim (alphaArrangement G k) (k + 1)) ≤
      ∑ r ∈ Finset.range (k + 2), (2 * Fintype.card V).choose r := by
  have hdim : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := Module.finrank_fin_fun ℝ
  have hbuck := HyperplaneArrangement.card_faceOfDim_top_le (alphaArrangement G k)
  dsimp only at hbuck
  rw [Subsingleton.elim (Fintype.ofFinite (Fin (numDistinctEigenvalues G) ⊕ V))
    (instFintypeSum _ _), hdim] at hbuck
  exact hbuck.trans (Finset.sum_le_sum fun r _ ↦
    Nat.choose_le_choose r (alphaArrangement_card_le G))

/-- Buck's upper bound on the total number of faces of `alphaArrangement G k`:
at most $\sum_{r=0}^{k+1} 2^r \binom{2 |V|}{r}$. -/
theorem card_face_alphaArrangement_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    Fintype.card (HyperplaneArrangement.Face (alphaArrangement G k)) ≤
      ∑ r ∈ Finset.range (k + 2), 2 ^ r * (2 * Fintype.card V).choose r := by
  have hdim : Module.finrank ℝ (Fin (k + 1) → ℝ) = k + 1 := Module.finrank_fin_fun ℝ
  have hbuck := HyperplaneArrangement.card_face_le (alphaArrangement G k)
  dsimp only at hbuck
  rw [Subsingleton.elim (Fintype.ofFinite (Fin (numDistinctEigenvalues G) ⊕ V))
    (instFintypeSum _ _), hdim] at hbuck
  exact hbuck.trans (Finset.sum_le_sum fun r _ ↦
    Nat.mul_le_mul_left _ (Nat.choose_le_choose r (alphaArrangement_card_le G)))

/-- Hyperplane list in $\mathbb{R}^{k+1}$ built from `θ` and vertex diagonal vectors `diags`. -/
noncomputable def alphaFixedKHyps (k : ℕ) (θ : List ℝ) (diags : List (Fin (k + 1) → ℝ)) :
    List ((Fin (k + 1) → ℝ) × ℝ) :=
  (θ.map fun θj ↦ (fun r : Fin (k + 1) ↦ θj ^ r.1, 0)) ++ (diags.map fun d ↦ (d, 0))

/-- Definitional unfolding of `alphaFixedKHyps`. -/
theorem alphaFixedKHyps_def (k : ℕ) (θ : List ℝ) (diags : List (Fin (k + 1) → ℝ)) :
    alphaFixedKHyps k θ diags =
      (θ.map fun θj ↦ (fun r : Fin (k + 1) ↦ θj ^ r.1, 0)) ++ (diags.map fun d ↦ (d, 0)) := by rfl

/-- Checks whether `0 ≤ d ⬝ᵥ a` holds for every diagonal vector `d ∈ diags`, tracking ops. -/
noncomputable def checkDiagsCost {k : ℕ} (a : Fin (k + 1) → ℝ) :
    List (Fin (k + 1) → ℝ) → Bool × ℕ
  | [] => (true, 0)
  | d :: rest =>
    if decide (0 ≤ d ⬝ᵥ a) then
      let r := checkDiagsCost a rest; (r.1, 2 * (k + 1) + 1 + r.2)
    else (false, 2 * (k + 1) + 1)

private lemma checkDiagsCost_ops_le {k : ℕ} (a : Fin (k + 1) → ℝ) :
    ∀ diags : List (Fin (k + 1) → ℝ),
      (checkDiagsCost a diags).2 ≤ (2 * (k + 1) + 1) * diags.length
  | [] => by simp [checkDiagsCost]
  | _ :: rest => by
    simp only [checkDiagsCost, List.length_cons]
    split_ifs
    · have ih := checkDiagsCost_ops_le a rest; nlinarith
    · nlinarith

private lemma checkDiagsCost_fst_eq_true_iff {k : ℕ} (a : Fin (k + 1) → ℝ) :
    ∀ diags : List (Fin (k + 1) → ℝ), (checkDiagsCost a diags).1 = true ↔ ∀ d ∈ diags, 0 ≤ d ⬝ᵥ a
  | [] => by simp [checkDiagsCost]
  | d :: rest => by
    simp only [checkDiagsCost, List.mem_cons]
    split_ifs with hd
    · have hd' : 0 ≤ d ⬝ᵥ a := of_decide_eq_true hd
      rw [checkDiagsCost_fst_eq_true_iff a rest]
      exact ⟨fun h d' hm ↦ hm.elim (fun heq ↦ heq ▸ hd') (h d'), fun h d' hm ↦ h d' (Or.inr hm)⟩
    · have hd' : ¬ 0 ≤ d ⬝ᵥ a := by simpa using hd
      exact ⟨by simp, fun h ↦ (hd' (h d (Or.inl rfl))).elim⟩

/-- Evaluates $\sum_{\theta_j : p_a(\theta_j) \ge 0} m_j$ on `(θ_j, m_j)` pairs, tracking ops. -/
noncomputable def evalAlphaObjCost (k : ℕ) (a : Fin (k + 1) → ℝ) : List (ℝ × ℕ) → ℕ × ℕ
  | [] => (0, 0)
  | (θj, mj) :: rest =>
    let v := ∑ r : Fin (k + 1), a r * θj ^ r.1
    let rRest := evalAlphaObjCost k a rest
    ((if 0 ≤ v then rRest.1 + mj else rRest.1), 3 * (k + 1) + 2 + rRest.2)

private lemma evalAlphaObjCost_ops_le (k : ℕ) (a : Fin (k + 1) → ℝ) :
    ∀ L : List (ℝ × ℕ), (evalAlphaObjCost k a L).2 ≤ (3 * (k + 1) + 2) * L.length
  | [] => by simp [evalAlphaObjCost]
  | _ :: rest => by
    simp only [evalAlphaObjCost, List.length_cons]
    have ih := evalAlphaObjCost_ops_le k a rest; nlinarith

private lemma evalAlphaObjCost_spec (k : ℕ) (a : Fin (k + 1) → ℝ) :
    ∀ L : List (ℝ × ℕ), (evalAlphaObjCost k a L).1 =
        (L.map fun p ↦ if 0 ≤ (coeffPoly a).eval p.1 then p.2 else 0).sum
  | [] => by simp [evalAlphaObjCost]
  | (θj, mj) :: rest => by
    have ih := evalAlphaObjCost_spec k a rest
    have hv : (∑ r : Fin (k + 1), a r * θj ^ r.1) = (coeffPoly a).eval θj :=
      (eval_coeffPoly a θj).symm
    simp only [evalAlphaObjCost, List.map_cons, List.sum_cons, hv, ih]
    split_ifs <;> simp [Nat.add_comm]

/-- Minimizes `evalAlphaObjCost` across sampled coefficient vectors satisfying `checkDiagsCost`. -/
noncomputable def evalAlphaPointsCost (k : ℕ) (pairs : List (ℝ × ℕ))
    (diags : List (Fin (k + 1) → ℝ)) : List (Fin (k + 1) → ℝ) → ℕ → ℕ × ℕ
  | [], acc => (acc, 0)
  | a :: rest, acc =>
    let chk := checkDiagsCost a diags
    if chk.1 then
      let ev := evalAlphaObjCost k a pairs
      let recRes := evalAlphaPointsCost k pairs diags rest (min acc ev.1)
      (recRes.1, chk.2 + ev.2 + 2 + recRes.2)
    else
      let recRes := evalAlphaPointsCost k pairs diags rest acc; (recRes.1, chk.2 + 1 + recRes.2)

private lemma evalAlphaPointsCost_ops_le (k : ℕ) (pairs : List (ℝ × ℕ))
    (diags : List (Fin (k + 1) → ℝ)) :
    ∀ (pts : List (Fin (k + 1) → ℝ)) (acc : ℕ),
      (evalAlphaPointsCost k pairs diags pts acc).2 ≤
        ((2 * (k + 1) + 1) * diags.length + (3 * (k + 1) + 2) * pairs.length + 2) * pts.length
  | [], _ => by simp [evalAlphaPointsCost]
  | a :: rest, acc => by
    simp only [evalAlphaPointsCost, List.length_cons]
    have hchk := checkDiagsCost_ops_le a diags
    split_ifs
    · have hev := evalAlphaObjCost_ops_le k a pairs
      have ih := evalAlphaPointsCost_ops_le k pairs diags rest
        (min acc (evalAlphaObjCost k a pairs).1)
      nlinarith
    · have ih := evalAlphaPointsCost_ops_le k pairs diags rest acc; nlinarith

private lemma evalAlphaPointsCost_spec (k : ℕ) (pairs : List (ℝ × ℕ))
    (diags : List (Fin (k + 1) → ℝ)) :
    ∀ (pts : List (Fin (k + 1) → ℝ)) (acc : ℕ),
      (evalAlphaPointsCost k pairs diags pts acc).1 ≤ acc ∧
      (∀ a ∈ pts, (∀ d ∈ diags, 0 ≤ d ⬝ᵥ a) →
        (evalAlphaPointsCost k pairs diags pts acc).1 ≤ (evalAlphaObjCost k a pairs).1) ∧
      ((evalAlphaPointsCost k pairs diags pts acc).1 = acc ∨
        ∃ a ∈ pts, (∀ d ∈ diags, 0 ≤ d ⬝ᵥ a) ∧
          (evalAlphaObjCost k a pairs).1 = (evalAlphaPointsCost k pairs diags pts acc).1)
  | [], acc => ⟨le_rfl, fun _ h ↦ by simp at h, Or.inl rfl⟩
  | a :: rest, acc => by
    simp only [evalAlphaPointsCost]
    split_ifs with hchk
    · have hfeas_a : ∀ d ∈ diags, 0 ≤ d ⬝ᵥ a := (checkDiagsCost_fst_eq_true_iff a diags).mp hchk
      set ev := (evalAlphaObjCost k a pairs).1
      have ih := evalAlphaPointsCost_spec k pairs diags rest (min acc ev)
      refine ⟨ih.1.trans (min_le_left acc ev), fun b hb hfb ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hrest
        · exact ih.1.trans (min_le_right acc ev)
        · exact ih.2.1 b hrest hfb
      · rcases ih.2.2 with hmin | ⟨b, hb, hfb, hval⟩
        · rw [hmin]
          exact (min_choice acc ev).imp id fun hev ↦ ⟨a, List.mem_cons_self, hfeas_a, hev.symm⟩
        · exact Or.inr ⟨b, List.mem_cons_of_mem a hb, hfb, hval⟩
    · have hnot_a : ¬ ∀ d ∈ diags, 0 ≤ d ⬝ᵥ a := fun h ↦
        hchk ((checkDiagsCost_fst_eq_true_iff a diags).mpr h)
      have ih := evalAlphaPointsCost_spec k pairs diags rest acc
      refine ⟨ih.1, fun b hb hfb ↦ ?_, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | hrest
        · exact (hnot_a hfb).elim
        · exact ih.2.1 b hrest hfb
      · exact ih.2.2.imp id fun ⟨b, hb, hfb, hval⟩ ↦ ⟨b, List.mem_cons_of_mem a hb, hfb, hval⟩

/-- Sums a list of natural numbers while counting linear addition steps. -/
def sumNatListCost : List ℕ → ℕ × ℕ
  | [] => (0, 0)
  | x :: xs => let r := sumNatListCost xs; (x + r.1, 1 + r.2)

private lemma sumNatListCost_eq : ∀ ms : List ℕ, sumNatListCost ms = (ms.sum, ms.length)
  | [] => rfl
  | x :: xs => by
    simp only [sumNatListCost, sumNatListCost_eq xs, List.sum_cons, List.length_cons]
    ext <;> simp [Nat.add_comm]

/-- Constructive fixed-$k$ arrangement-sampling solver for $\mu_k(G)$ from `θ`, `m`, and `diags`. -/
noncomputable def alphaSolveFixedKCost (k : ℕ) (θ : List ℝ) (m : List ℕ)
    (diags : List (Fin (k + 1) → ℝ)) : ℕ × ℕ :=
  let pairs := θ.zip m
  let initSum := sumNatListCost m
  let hyps := alphaFixedKHyps k θ diags
  let hypBuildOps := (k + 1) * θ.length + diags.length
  let samp := HyperplaneArrangement.sampleArrangementCost (k + 1) hyps
  let evalRes := evalAlphaPointsCost k pairs diags samp.1 initSum.1
  (evalRes.1, initSum.2 + hypBuildOps + samp.2 + evalRes.2)

/-- Definitional unfolding of `alphaSolveFixedKCost`. -/
theorem alphaSolveFixedKCost_def (k : ℕ) (θ : List ℝ) (m : List ℕ)
    (diags : List (Fin (k + 1) → ℝ)) :
    alphaSolveFixedKCost k θ m diags =
      let pairs := θ.zip m
      let initSum := sumNatListCost m
      let hyps := alphaFixedKHyps k θ diags
      let hypBuildOps := (k + 1) * θ.length + diags.length
      let samp := HyperplaneArrangement.sampleArrangementCost (k + 1) hyps
      let evalRes := evalAlphaPointsCost k pairs diags samp.1 initSum.1
      (evalRes.1, initSum.2 + hypBuildOps + samp.2 + evalRes.2) := by rfl

/-- Vertex power-diagonal vectors $((A_G^0)_{vv}, \dots, (A_G^k)_{vv})$ via `Fintype.equivFin V`. -/
noncomputable def alphaDiagVectors (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    List (Fin (k + 1) → ℝ) :=
  List.ofFn fun u : Fin (Fintype.card V) ↦ fun i : Fin (k + 1) ↦
    ((G.adjMatrix ℝ) ^ i.1) ((Fintype.equivFin V).symm u) ((Fintype.equivFin V).symm u)

/-- Definitional unfolding of `alphaDiagVectors`. -/
theorem alphaDiagVectors_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    alphaDiagVectors G k =
      List.ofFn fun u : Fin (Fintype.card V) ↦ fun i : Fin (k + 1) ↦
        ((G.adjMatrix ℝ) ^ i.1) ((Fintype.equivFin V).symm u)
          ((Fintype.equivFin V).symm u) := by rfl

/-- `alphaDiagVectors G k` matches the columns extracted by `graphDiagPowersCost G k`. -/
theorem alphaDiagVectors_eq_ofFn_graphDiagPowersCost (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    alphaDiagVectors G k =
      List.ofFn fun u : Fin (Fintype.card V) ↦ fun i : Fin (k + 1) ↦
        (graphDiagPowersCost G k).1 i u := by
  rw [alphaDiagVectors_def]; congr 1; ext u i; exact (graphDiagPowersCost_fst_eq G k i u).symm

/-- Fixed-$k$ arrangement-sampling value computed by `alphaSolveFixedKCost` on `G`. -/
noncomputable def alphaSolveFixedK (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (alphaSolveFixedKCost k (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
    (alphaDiagVectors G k)).1

/-- Definitional unfolding of `alphaSolveFixedK`. -/
theorem alphaSolveFixedK_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    alphaSolveFixedK G k =
      (alphaSolveFixedKCost k (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
        (alphaDiagVectors G k)).1 := by rfl

/-- Post-preprocessing arithmetic operation count of `alphaSolveFixedKCost` on `G`. -/
noncomputable def alphaSolveFixedKOps (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : ℕ :=
  (alphaSolveFixedKCost k (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
    (alphaDiagVectors G k)).2

/-- Definitional unfolding of `alphaSolveFixedKOps`. -/
theorem alphaSolveFixedKOps_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    alphaSolveFixedKOps G k =
      (alphaSolveFixedKCost k (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
        (alphaDiagVectors G k)).2 := by rfl

private lemma forall_mem_alphaDiagVectors_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (a : Fin (k + 1) → ℝ) :
    (∀ d ∈ alphaDiagVectors G k, 0 ≤ d ⬝ᵥ a) ↔
      ∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) (coeffPoly a)) v v := by
  rw [alphaDiagVectors_def]
  simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, dotProduct,
    aeval_adjMatrix_coeffPoly_diag]
  let e := Fintype.equivFin V
  exact ⟨fun h v ↦ by simpa [mul_comm, e] using h (e v),
    fun h u ↦ by simpa [mul_comm, e] using h (e.symm u)⟩

private lemma evalAlphaObjCost_eq_for_graph (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (a : Fin (k + 1) → ℝ) :
    (evalAlphaObjCost k a ((List.ofFn (distinctEig G)).zip (List.ofFn (distinctEigMult G)))).1 =
      #{i : Fin (Fintype.card V) | 0 ≤ (coeffPoly a).eval (G.adjEigenvalues i)} := by
  rw [evalAlphaObjCost_spec, zip_distinctEig_eq, List.map_ofFn, List.sum_ofFn, Function.comp_def,
    card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a) (fun x ↦ 0 ≤ x),
    Finset.sum_filter]

/-- Exactness of `alphaSolveFixedK`: `alphaSolveFixedK G k = alphaInertiaPolyOpt G k`. -/
theorem alphaSolveFixedK_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    alphaSolveFixedK G k = alphaInertiaPolyOpt G k := by
  rw [alphaSolveFixedK_def, alphaSolveFixedKCost_def]; dsimp only
  set θ := List.ofFn (distinctEig G)
  set m := List.ofFn (distinctEigMult G)
  set diags := alphaDiagVectors G k
  set pairs := θ.zip m
  set hyps := alphaFixedKHyps k θ diags
  set samp := HyperplaneArrangement.sampleArrangementCost (k + 1) hyps
  have hsamp_eq : samp.1 = HyperplaneArrangement.sampleArrangement (k + 1) hyps :=
    (HyperplaneArrangement.sampleArrangement_def (k + 1) hyps).symm
  have hinit : (sumNatListCost m).1 = Fintype.card V := by
    rw [congrArg Prod.fst (sumNatListCost_eq m), List.sum_ofFn, sum_distinctEigMult G]
  have hspec := evalAlphaPointsCost_spec k pairs diags samp.1 (sumNatListCost m).1
  refine le_antisymm ?_ ?_
  · obtain ⟨p, hp_deg, hp_diag, hp_card⟩ := exists_poly_eq_alphaInertiaPolyOpt G k
    obtain ⟨a, rfl⟩ := exists_coeffPoly_eq_of_natDegree_le hp_deg
    obtain ⟨y, hy_mem, hy_sgn⟩ :=
      HyperplaneArrangement.exists_mem_sampleArrangement_of_point hyps a
    rw [← hsamp_eq] at hy_mem
    have hy_feas : ∀ d ∈ diags, 0 ≤ d ⬝ᵥ y := fun d hd ↦ by
      have hmem_h : (d, (0 : ℝ)) ∈ hyps := by
        dsimp only [hyps]; rw [alphaFixedKHyps_def, List.mem_append]
        exact Or.inr (List.mem_map.mpr ⟨d, hd, rfl⟩)
      have hsg := hy_sgn (d, 0) hmem_h
      rw [HyperplaneArrangement.signOf_def, HyperplaneArrangement.signOf_def, sub_zero,
        sub_zero] at hsg
      exact (nonneg_iff_of_sign_eq hsg).mpr
        ((forall_mem_alphaDiagVectors_iff G k a).mpr hp_diag d hd)
    have hy_eig_sgn (j : Fin (numDistinctEigenvalues G)) :
        SignType.sign ((coeffPoly y).eval (distinctEig G j)) =
          SignType.sign ((coeffPoly a).eval (distinctEig G j)) := by
      let h_j : (Fin (k + 1) → ℝ) × ℝ := (fun r : Fin (k + 1) ↦ (distinctEig G j) ^ r.1, 0)
      have hmem_j : h_j ∈ hyps := by
        dsimp only [hyps]; rw [alphaFixedKHyps_def, List.mem_append]
        exact Or.inl (List.mem_map.mpr ⟨distinctEig G j, List.mem_ofFn.mpr ⟨j, rfl⟩, rfl⟩)
      have hsg := hy_sgn h_j hmem_j
      have hdot (c : Fin (k + 1) → ℝ) : h_j.1 ⬝ᵥ c = (coeffPoly c).eval (distinctEig G j) := by
        rw [eval_coeffPoly]; exact Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
      have hj_snd : h_j.2 = 0 := rfl
      rw [HyperplaneArrangement.signOf_def, HyperplaneArrangement.signOf_def, hj_snd,
        sub_zero, sub_zero, hdot y, hdot a] at hsg
      exact hsg
    have hcard_eq : #{i : Fin (Fintype.card V) | 0 ≤ (coeffPoly y).eval (G.adjEigenvalues i)} =
        #{i : Fin (Fintype.card V) | 0 ≤ (coeffPoly a).eval (G.adjEigenvalues i)} := by
      rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly y) (fun x ↦ 0 ≤ x),
        card_adjEigenvalues_eval_filter_eq_sum_distinctEig G (coeffPoly a) (fun x ↦ 0 ≤ x),
        Finset.sum_filter, Finset.sum_filter]
      exact Finset.sum_congr rfl fun j _ ↦ if_congr (nonneg_iff_of_sign_eq (hy_eig_sgn j)) rfl rfl
    have hle := hspec.2.1 y hy_mem hy_feas
    rwa [evalAlphaObjCost_eq_for_graph G k y, hcard_eq, hp_card] at hle
  · rcases hspec.2.2 with hacc | ⟨a, _, hfeas, heq⟩
    · rw [hacc, hinit]; exact alphaInertiaPolyOpt_le_card G k
    · rw [← heq, evalAlphaObjCost_eq_for_graph G k a]
      exact alphaInertiaPolyOpt_le G (coeffPoly_natDegree_le a)
        ((forall_mem_alphaDiagVectors_iff G k a).mp hfeas)

/-- Polynomial-time coefficient (depending only on $k$) for `alphaSolveFixedKOps`. -/
def alphaFixedKCoeff (k : ℕ) : ℕ :=
  (k + 3) + 2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
    (HyperplaneArrangement.arrOpsCoeff (k + 1) +
      (5 * (k + 1) + 5) * HyperplaneArrangement.arrSampleCoeff (k + 1))

/-- Definitional unfolding of `alphaFixedKCoeff`. -/
theorem alphaFixedKCoeff_def (k : ℕ) :
    alphaFixedKCoeff k = (k + 3) + 2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
      (HyperplaneArrangement.arrOpsCoeff (k + 1) +
        (5 * (k + 1) + 5) * HyperplaneArrangement.arrSampleCoeff (k + 1)) := by rfl

/-- Polynomial-time exponent (depending only on $k$) for `alphaSolveFixedKOps`. -/
def alphaFixedKExp (k : ℕ) : ℕ := HyperplaneArrangement.arrOpsExp (k + 1)

/-- Definitional unfolding of `alphaFixedKExp`. -/
theorem alphaFixedKExp_def (k : ℕ) :
    alphaFixedKExp k = HyperplaneArrangement.arrOpsExp (k + 1) := by rfl

private lemma arrSampleExp_add_one_le_arrOpsExp_alpha :
    ∀ d : ℕ, HyperplaneArrangement.arrSampleExp (d + 1) + 1 ≤
      HyperplaneArrangement.arrOpsExp (d + 1)
  | 0 => by
    rw [HyperplaneArrangement.arrSampleExp_succ, HyperplaneArrangement.arrSampleExp_zero,
      HyperplaneArrangement.arrOpsExp_succ, HyperplaneArrangement.arrOpsExp_zero]
  | d + 1 => by
    have ih := arrSampleExp_add_one_le_arrOpsExp_alpha d
    rw [HyperplaneArrangement.arrSampleExp_succ, HyperplaneArrangement.arrOpsExp_succ]; omega

/-- Polynomial-time post-preprocessing operation bound for `alphaSolveFixedKOps` at fixed degree
$k$. -/
theorem alphaSolveFixedKOps_le (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) :
    alphaSolveFixedKOps G k ≤ alphaFixedKCoeff k * (Fintype.card V + 1) ^ alphaFixedKExp k := by
  rw [alphaSolveFixedKOps_def, alphaSolveFixedKCost_def]; dsimp only
  set θ := List.ofFn (distinctEig G)
  set m := List.ofFn (distinctEigMult G)
  set diags := alphaDiagVectors G k
  set pairs := θ.zip m
  set hyps := alphaFixedKHyps k θ diags
  set n := Fintype.card V
  have hθ_len : θ.length ≤ n := List.length_ofFn.trans_le (numDistinctEigenvalues_le_card G)
  have hm_len : m.length ≤ n := List.length_ofFn.trans_le (numDistinctEigenvalues_le_card G)
  have hdiags_len : diags.length = n := by
    dsimp only [diags]; rw [alphaDiagVectors_def, List.length_ofFn]
  have hpairs_len : pairs.length ≤ n := by
    have hp : pairs.length = θ.length := by simp [pairs, θ, m]
    omega
  have hhyps_len : hyps.length + 1 ≤ 2 * (n + 1) := by
    have hlen : hyps.length = θ.length + diags.length := by simp [hyps, alphaFixedKHyps_def]
    omega
  have hsamp_ops : (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).2 ≤
      2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
        HyperplaneArrangement.arrOpsCoeff (k + 1) * (n + 1) ^ alphaFixedKExp k := by
    have hs := HyperplaneArrangement.sampleArrangementOps_le (K := ℝ) (k + 1) hyps
    rw [HyperplaneArrangement.sampleArrangementOps_def] at hs
    calc (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).2
      _ ≤ HyperplaneArrangement.arrOpsCoeff (k + 1) *
            (hyps.length + 1) ^ HyperplaneArrangement.arrOpsExp (k + 1) := hs
      _ ≤ HyperplaneArrangement.arrOpsCoeff (k + 1) *
            (2 * (n + 1)) ^ HyperplaneArrangement.arrOpsExp (k + 1) := by gcongr
      _ = 2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
            HyperplaneArrangement.arrOpsCoeff (k + 1) * (n + 1) ^ alphaFixedKExp k := by
          rw [mul_pow, alphaFixedKExp_def]; ring
  have hsamp_len : (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1.length ≤
      2 ^ HyperplaneArrangement.arrSampleExp (k + 1) *
        HyperplaneArrangement.arrSampleCoeff (k + 1) *
        (n + 1) ^ HyperplaneArrangement.arrSampleExp (k + 1) := by
    have hl := HyperplaneArrangement.length_sampleArrangement_le (K := ℝ) (k + 1) hyps
    rw [HyperplaneArrangement.sampleArrangement_def] at hl
    calc (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1.length
      _ ≤ HyperplaneArrangement.arrSampleCoeff (k + 1) *
            (hyps.length + 1) ^ HyperplaneArrangement.arrSampleExp (k + 1) := hl
      _ ≤ HyperplaneArrangement.arrSampleCoeff (k + 1) *
            (2 * (n + 1)) ^ HyperplaneArrangement.arrSampleExp (k + 1) := by gcongr
      _ = 2 ^ HyperplaneArrangement.arrSampleExp (k + 1) *
            HyperplaneArrangement.arrSampleCoeff (k + 1) *
            (n + 1) ^ HyperplaneArrangement.arrSampleExp (k + 1) := by rw [mul_pow]; ring
  have heval_ops : (evalAlphaPointsCost k pairs diags
      (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1 (sumNatListCost m).1).2 ≤
      2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
        ((5 * (k + 1) + 5) * HyperplaneArrangement.arrSampleCoeff (k + 1)) *
        (n + 1) ^ alphaFixedKExp k := by
    have hev := evalAlphaPointsCost_ops_le k pairs diags
      (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1 (sumNatListCost m).1
    have hcoeff_le : (2 * (k + 1) + 1) * diags.length + (3 * (k + 1) + 2) * pairs.length + 2 ≤
        (5 * (k + 1) + 5) * (n + 1) := by nlinarith
    have hexp_le : HyperplaneArrangement.arrSampleExp (k + 1) + 1 ≤ alphaFixedKExp k := by
      rw [alphaFixedKExp_def]; exact arrSampleExp_add_one_le_arrOpsExp_alpha k
    have h2exp : 2 ^ HyperplaneArrangement.arrSampleExp (k + 1) ≤
        2 ^ HyperplaneArrangement.arrOpsExp (k + 1) :=
      Nat.pow_le_pow_right (by decide)
        (by have h := arrSampleExp_add_one_le_arrOpsExp_alpha k; omega)
    have hn_pos : 1 ≤ n + 1 := Nat.succ_pos n
    calc (evalAlphaPointsCost k pairs diags
          (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1 (sumNatListCost m).1).2
      _ ≤ ((2 * (k + 1) + 1) * diags.length + (3 * (k + 1) + 2) * pairs.length + 2) *
            (HyperplaneArrangement.sampleArrangementCost (k + 1) hyps).1.length := hev
      _ ≤ ((5 * (k + 1) + 5) * (n + 1)) *
            (2 ^ HyperplaneArrangement.arrSampleExp (k + 1) *
              HyperplaneArrangement.arrSampleCoeff (k + 1) *
              (n + 1) ^ HyperplaneArrangement.arrSampleExp (k + 1)) :=
          Nat.mul_le_mul hcoeff_le hsamp_len
      _ = 2 ^ HyperplaneArrangement.arrSampleExp (k + 1) *
            ((5 * (k + 1) + 5) * HyperplaneArrangement.arrSampleCoeff (k + 1)) *
            (n + 1) ^ (HyperplaneArrangement.arrSampleExp (k + 1) + 1) := by
          rw [pow_succ']; ring
      _ ≤ 2 ^ HyperplaneArrangement.arrOpsExp (k + 1) *
            ((5 * (k + 1) + 5) * HyperplaneArrangement.arrSampleCoeff (k + 1)) *
            (n + 1) ^ alphaFixedKExp k := by gcongr
  have hbuild_ops : (sumNatListCost m).2 + ((k + 1) * θ.length + diags.length) ≤
      (k + 3) * (n + 1) ^ alphaFixedKExp k := by
    have hinit_ops : (sumNatListCost m).2 = m.length := congrArg Prod.snd (sumNatListCost_eq m)
    have h1 : m.length + ((k + 1) * θ.length + diags.length) ≤ (k + 3) * (n + 1) := by nlinarith
    have hexp1 : 1 ≤ alphaFixedKExp k := by
      rw [alphaFixedKExp_def]; have := arrSampleExp_add_one_le_arrOpsExp_alpha k; omega
    calc (sumNatListCost m).2 + ((k + 1) * θ.length + diags.length)
      _ = m.length + ((k + 1) * θ.length + diags.length) := by rw [hinit_ops]
      _ ≤ (k + 3) * (n + 1) ^ 1 := by simpa using h1
      _ ≤ (k + 3) * (n + 1) ^ alphaFixedKExp k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (Nat.succ_pos n) hexp1)
  have htot := Nat.add_le_add (Nat.add_le_add hbuild_ops hsamp_ops) heval_ops
  refine htot.trans_eq ?_
  rw [alphaFixedKCoeff_def]; ring

end FixedK

/-! ### 3. Zero-Overhead / Linear-Time Algorithm for $k = 1$ (Theorem 4.4) -/

section DegreeOne

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact closed-form formula for $\mu_1(G)$: for every finite simple graph $G$,
$\mu_1(G) = \min(|\{i : \lambda_i \ge 0\}|,\, |\{i : \lambda_i \le 0\}|)$. -/
theorem alphaInertiaPolyOpt_one (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaInertiaPolyOpt G 1 =
      min #{i : Fin (Fintype.card V) | 0 ≤ G.adjEigenvalues i}
          #{i : Fin (Fintype.card V) | G.adjEigenvalues i ≤ 0} := by
  rcases isEmpty_or_nonempty V with hE | ⟨⟨v₀⟩⟩
  · have h0 : Fintype.card V = 0 := Fintype.card_eq_zero
    have hle := alphaInertiaPolyOpt_le_card G 1; rw [h0] at hle
    have hcard (P : ℝ → Prop) [DecidablePred P] :
        #{i : Fin (Fintype.card V) | P (G.adjEigenvalues i)} = 0 := by
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro i _; exact Fin.elim0 (h0 ▸ i)
    rw [Nat.eq_zero_of_le_zero hle, hcard (fun x ↦ 0 ≤ x), hcard (fun x ↦ x ≤ 0), min_self]
  · refine le_antisymm ?_ ?_
    · have hX : alphaInertiaPolyOpt G 1 ≤ #{i : Fin (Fintype.card V) | 0 ≤ G.adjEigenvalues i} := by
        simpa using alphaInertiaPolyOpt_le G (k := 1) (p := Polynomial.X) (by simp)
          (fun v ↦ by simp)
      have hnegX : alphaInertiaPolyOpt G 1 ≤
          #{i : Fin (Fintype.card V) | G.adjEigenvalues i ≤ 0} := by
        simpa [neg_nonneg] using alphaInertiaPolyOpt_le G (k := 1) (p := -Polynomial.X) (by simp)
          (fun v ↦ by simp)
      exact le_min hX hnegX
    · obtain ⟨p, hp_deg, hp_diag, hp_card⟩ := exists_poly_eq_alphaInertiaPolyOpt G 1
      obtain ⟨a, rfl⟩ := exists_coeffPoly_eq_of_natDegree_le hp_deg
      rw [← hp_card]
      have ha0 : 0 ≤ a 0 := by
        have hv := hp_diag v₀
        rw [aeval_adjMatrix_coeffPoly_diag, Fin.sum_univ_two] at hv; simpa using hv
      have heval (x : ℝ) : (coeffPoly a).eval x = a 0 + a 1 * x := by
        rw [eval_coeffPoly, Fin.sum_univ_two]; simp
      rcases le_or_gt 0 (a 1) with ha1 | ha1
      · refine (min_le_left _ _).trans (Finset.card_le_card fun i hi ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval] at hi ⊢
        exact add_nonneg ha0 (mul_nonneg ha1 hi)
      · refine (min_le_right _ _).trans (Finset.card_le_card fun i hi ↦ ?_)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, heval] at hi ⊢
        exact add_nonneg ha0 (mul_nonneg_of_nonpos_of_nonpos ha1.le hi)

/-- Distinct-eigenvalue multiplicity-sum form of $\mu_1(G)$:
$\mu_1(G) = \min\bigl(\sum_{\theta_j \ge 0} m_j,\, \sum_{\theta_j \le 0} m_j\bigr)$. -/
theorem alphaInertiaPolyOpt_one_eq_min_sum_distinctEig (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaInertiaPolyOpt G 1 =
      min (∑ j with 0 ≤ distinctEig G j, distinctEigMult G j)
          (∑ j with distinctEig G j ≤ 0, distinctEigMult G j) := by
  rw [alphaInertiaPolyOpt_one, card_adjEigenvalues_filter_eq_sum_distinctEig G (fun x ↦ 0 ≤ x),
    card_adjEigenvalues_filter_eq_sum_distinctEig G (fun x ↦ x ≤ 0)]

/-- Constant-time ($\le 1$ comparison) evaluation of $\mu_1(G)$ from `(nNonneg, nNonpos)`. -/
def alphaSolveOneCountsCost (nNonneg nNonpos : ℕ) : ℕ × ℕ := (min nNonneg nNonpos, 1)

/-- Definitional unfolding of `alphaSolveOneCountsCost`. -/
theorem alphaSolveOneCountsCost_def (nNonneg nNonpos : ℕ) :
    alphaSolveOneCountsCost nNonneg nNonpos = (min nNonneg nNonpos, 1) := by rfl

/-- Constant operation bound (`≤ 1`) for `alphaSolveOneCountsCost`. -/
theorem alphaSolveOneCountsCost_ops_le (nNonneg nNonpos : ℕ) :
    (alphaSolveOneCountsCost nNonneg nNonpos).2 ≤ 1 := by rw [alphaSolveOneCountsCost_def]

/-- Linear scan tallying `(∑_{θ_j ≥ 0} m_j, ∑_{θ_j ≤ 0} m_j)` over `(θ_j, m_j)` pairs. -/
noncomputable def tallyNonnegNonposCost : List (ℝ × ℕ) → (ℕ × ℕ) × ℕ
  | [] => ((0, 0), 0)
  | (θj, mj) :: rest =>
    let r := tallyNonnegNonposCost rest
    ((if 0 ≤ θj then r.1.1 + mj else r.1.1, if θj ≤ 0 then r.1.2 + mj else r.1.2), 3 + r.2)

private lemma tallyNonnegNonposCost_ops_le :
    ∀ L : List (ℝ × ℕ), (tallyNonnegNonposCost L).2 ≤ 3 * L.length
  | [] => by simp [tallyNonnegNonposCost]
  | _ :: rest => by
    simp only [tallyNonnegNonposCost, List.length_cons]
    have ih := tallyNonnegNonposCost_ops_le rest; omega

private lemma tallyNonnegNonposCost_eq :
    ∀ L : List (ℝ × ℕ), (tallyNonnegNonposCost L).1 =
        ((L.map fun p ↦ if 0 ≤ p.1 then p.2 else 0).sum,
         (L.map fun p ↦ if p.1 ≤ 0 then p.2 else 0).sum)
  | [] => by simp [tallyNonnegNonposCost]
  | (θj, mj) :: rest => by
    have ih := tallyNonnegNonposCost_eq rest
    simp only [tallyNonnegNonposCost, List.map_cons, List.sum_cons, congrArg Prod.fst ih,
      congrArg Prod.snd ih, Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp [Nat.add_comm]

/-- Linear-time degree-one solver for $\mu_1(G)$ from `θ` and `m`. -/
noncomputable def alphaSolveOneCost (θ : List ℝ) (m : List ℕ) : ℕ × ℕ :=
  let tally := tallyNonnegNonposCost (θ.zip m)
  let res := alphaSolveOneCountsCost tally.1.1 tally.1.2
  (res.1, tally.2 + res.2)

/-- Definitional unfolding of `alphaSolveOneCost`. -/
theorem alphaSolveOneCost_def (θ : List ℝ) (m : List ℕ) :
    alphaSolveOneCost θ m =
      let tally := tallyNonnegNonposCost (θ.zip m)
      let res := alphaSolveOneCountsCost tally.1.1 tally.1.2
      (res.1, tally.2 + res.2) := by rfl

/-- Linear operation bound (`≤ 3 * θ.length + 1`) for `alphaSolveOneCost`. -/
theorem alphaSolveOneCost_ops_le (θ : List ℝ) (m : List ℕ) :
    (alphaSolveOneCost θ m).2 ≤ 3 * θ.length + 1 := by
  rw [alphaSolveOneCost_def]; dsimp only
  have hzip : (θ.zip m).length ≤ θ.length := by rw [List.length_zip]; exact min_le_left _ _
  have ht := (tallyNonnegNonposCost_ops_le (θ.zip m)).trans (Nat.mul_le_mul_left 3 hzip)
  have hc := alphaSolveOneCountsCost_ops_le (tallyNonnegNonposCost (θ.zip m)).1.1
    (tallyNonnegNonposCost (θ.zip m)).1.2
  omega

/-- Degree-one value computed by `alphaSolveOneCost` on `G`. -/
noncomputable def alphaSolveOne (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (alphaSolveOneCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))).1

/-- Definitional unfolding of `alphaSolveOne`. -/
theorem alphaSolveOne_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSolveOne G =
      (alphaSolveOneCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))).1 := by rfl

/-- Operation count of `alphaSolveOneCost` on `G`. -/
noncomputable def alphaSolveOneOps (G : SimpleGraph V) [DecidableRel G.Adj] : ℕ :=
  (alphaSolveOneCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))).2

/-- Definitional unfolding of `alphaSolveOneOps`. -/
theorem alphaSolveOneOps_def (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSolveOneOps G =
      (alphaSolveOneCost (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))).2 := by rfl

/-- Linear operation bound (`≤ 3 * |V| + 1`) for `alphaSolveOneOps`. -/
theorem alphaSolveOneOps_le (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSolveOneOps G ≤ 3 * Fintype.card V + 1 := by
  rw [alphaSolveOneOps_def]
  have h := alphaSolveOneCost_ops_le (List.ofFn (distinctEig G)) (List.ofFn (distinctEigMult G))
  rw [List.length_ofFn] at h; have := numDistinctEigenvalues_le_card G; omega

/-- Exactness of `alphaSolveOne`: `alphaSolveOne G = alphaInertiaPolyOpt G 1`. -/
theorem alphaSolveOne_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    alphaSolveOne G = alphaInertiaPolyOpt G 1 := by
  rw [alphaSolveOne_def, alphaSolveOneCost_def]; dsimp only
  rw [alphaSolveOneCountsCost_def, alphaInertiaPolyOpt_one_eq_min_sum_distinctEig]
  set z := (List.ofFn (distinctEig G)).zip (List.ofFn (distinctEigMult G))
  have ht := tallyNonnegNonposCost_eq z
  have hz : z = List.ofFn fun j : Fin (numDistinctEigenvalues G) ↦
      (distinctEig G j, distinctEigMult G j) := zip_distinctEig_eq G
  have h1 : (tallyNonnegNonposCost z).1.1 = ∑ j with 0 ≤ distinctEig G j, distinctEigMult G j := by
    have hfst : (tallyNonnegNonposCost z).1.1 = (z.map fun p ↦ if 0 ≤ p.1 then p.2 else 0).sum :=
      congrArg Prod.fst ht
    rw [hfst, hz, List.map_ofFn, List.sum_ofFn, Finset.sum_filter]; rfl
  have h2 : (tallyNonnegNonposCost z).1.2 = ∑ j with distinctEig G j ≤ 0, distinctEigMult G j := by
    have hsnd : (tallyNonnegNonposCost z).1.2 = (z.map fun p ↦ if p.1 ≤ 0 then p.2 else 0).sum :=
      congrArg Prod.snd ht
    rw [hsnd, hz, List.map_ofFn, List.sum_ofFn, Finset.sum_filter]; rfl
  rw [h1, h2]

/-- Single-pass linear counter of nonnegative and nonpositive entries in a real eigenvalue list. -/
noncomputable def countRawNonnegNonposCost : List ℝ → (ℕ × ℕ) × ℕ
  | [] => ((0, 0), 0)
  | x :: xs =>
    let r := countRawNonnegNonposCost xs
    ((if 0 ≤ x then r.1.1 + 1 else r.1.1, if x ≤ 0 then r.1.2 + 1 else r.1.2), 2 + r.2)

private lemma countRawNonnegNonposCost_ops_le :
    ∀ eigs : List ℝ, (countRawNonnegNonposCost eigs).2 ≤ 2 * eigs.length
  | [] => by simp [countRawNonnegNonposCost]
  | _ :: xs => by
    simp only [countRawNonnegNonposCost, List.length_cons]
    have ih := countRawNonnegNonposCost_ops_le xs; omega

private lemma countRawNonnegNonposCost_eq :
    ∀ eigs : List ℝ, (countRawNonnegNonposCost eigs).1 =
        (eigs.countP (fun x ↦ decide (0 ≤ x)), eigs.countP (fun x ↦ decide (x ≤ 0)))
  | [] => by simp [countRawNonnegNonposCost]
  | x :: xs => by
    have ih := countRawNonnegNonposCost_eq xs
    simp only [countRawNonnegNonposCost, List.countP_cons, congrArg Prod.fst ih,
      congrArg Prod.snd ih, decide_eq_true_eq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩ <;> split_ifs <;> simp

/-- Combined spectral-preprocessing and degree-one solver in $\mathcal{O}(n \log n)$ operations. -/
noncomputable def sortGroupAndAlphaOneCost (eigs : List ℝ) : (List (ℝ × ℕ) × ℕ) × ℕ :=
  let sg := sortAndGroupSpectrumCost eigs
  let raw := countRawNonnegNonposCost eigs
  let res := alphaSolveOneCountsCost raw.1.1 raw.1.2
  ((sg.1, res.1), sg.2 + raw.2 + res.2)

/-- Definitional unfolding of `sortGroupAndAlphaOneCost`. -/
theorem sortGroupAndAlphaOneCost_def (eigs : List ℝ) :
    sortGroupAndAlphaOneCost eigs =
      let sg := sortAndGroupSpectrumCost eigs
      let raw := countRawNonnegNonposCost eigs
      let res := alphaSolveOneCountsCost raw.1.1 raw.1.2
      ((sg.1, res.1), sg.2 + raw.2 + res.2) := by rfl

private lemma countP_ofFn_eq_card_filter {n : ℕ} (f : Fin n → ℝ) (P : ℝ → Prop)
    [DecidablePred P] : (List.ofFn f).countP (fun x ↦ decide (P x)) = #{i : Fin n | P (f i)} := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [List.ofFn_succ, List.countP_cons, ih, Fin.card_filter_univ_succ', decide_eq_true_eq]
    by_cases h : P (f 0) <;> simp [h, Nat.add_comm]

/-- Exactness of `sortGroupAndAlphaOneCost` on `List.ofFn G.adjEigenvalues`. -/
theorem sortGroupAndAlphaOneCost_adjEigenvalues_eq (G : SimpleGraph V) [DecidableRel G.Adj] :
    (sortGroupAndAlphaOneCost (List.ofFn G.adjEigenvalues)).1 =
      (List.ofFn (fun j : Fin (numDistinctEigenvalues G) ↦
        (distinctEig G j, distinctEigMult G j)), alphaInertiaPolyOpt G 1) := by
  rw [sortGroupAndAlphaOneCost_def]; dsimp only
  have hc := countRawNonnegNonposCost_eq (List.ofFn G.adjEigenvalues)
  have hc1 : (countRawNonnegNonposCost (List.ofFn G.adjEigenvalues)).1.1 =
      (List.ofFn G.adjEigenvalues).countP (fun x ↦ decide (0 ≤ x)) := congrArg Prod.fst hc
  have hc2 : (countRawNonnegNonposCost (List.ofFn G.adjEigenvalues)).1.2 =
      (List.ofFn G.adjEigenvalues).countP (fun x ↦ decide (x ≤ 0)) := congrArg Prod.snd hc
  rw [sortAndGroupSpectrumCost_adjEigenvalues_eq_ofFn G, alphaSolveOneCountsCost_def, hc1, hc2,
    countP_ofFn_eq_card_filter G.adjEigenvalues (fun x ↦ 0 ≤ x),
    countP_ofFn_eq_card_filter G.adjEigenvalues (fun x ↦ x ≤ 0), alphaInertiaPolyOpt_one G]

/-- Operation bound for `sortGroupAndAlphaOneCost`: at most
$8 (|L| + 1) (\lceil \log_2(|L| + 1) \rceil + 1)$ operations. -/
theorem sortGroupAndAlphaOneCost_ops_le (eigs : List ℝ) :
    (sortGroupAndAlphaOneCost eigs).2 ≤
      8 * (eigs.length + 1) * (Nat.clog 2 (eigs.length + 1) + 1) := by
  rw [sortGroupAndAlphaOneCost_def]; dsimp only
  have hsg := sortAndGroupSpectrumCost_ops_le eigs
  have hr := countRawNonnegNonposCost_ops_le eigs
  have hc := alphaSolveOneCountsCost_ops_le (countRawNonnegNonposCost eigs).1.1
    (countRawNonnegNonposCost eigs).1.2
  have hraw : (countRawNonnegNonposCost eigs).2 +
      (alphaSolveOneCountsCost (countRawNonnegNonposCost eigs).1.1
        (countRawNonnegNonposCost eigs).1.2).2 ≤
      3 * (eigs.length + 1) * (Nat.clog 2 (eigs.length + 1) + 1) :=
    (by omega : _ ≤ 3 * (eigs.length + 1) * 1).trans (Nat.mul_le_mul_left _ (Nat.succ_pos _))
  linarith

end DegreeOne

/-! ### 4. Concrete `[Nontrivial]` Witnesses ($K_3$, $C_4$, and $P_3$) -/

section Witnesses

private lemma sum_distinctEig_filter_three {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (e : Fin 3 ≃ Fin (numDistinctEigenvalues G))
    (P : ℝ → Prop) [DecidablePred P] :
    (∑ j with P (distinctEig G j), distinctEigMult G j) =
      (if P (distinctEig G (e 0)) then distinctEigMult G (e 0) else 0) +
      (if P (distinctEig G (e 1)) then distinctEigMult G (e 1) else 0) +
      (if P (distinctEig G (e 2)) then distinctEigMult G (e 2) else 0) := by
  rw [Finset.sum_filter, ← Fintype.sum_equiv e
    (fun j : Fin 3 ↦ if P (distinctEig G (e j)) then distinctEigMult G (e j) else 0)
    (fun j ↦ if P (distinctEig G j) then distinctEigMult G j else 0) (fun _ ↦ rfl),
    Fin.sum_univ_three]

/-- Exact $k = 1$ and fixed-$k$ solver witnesses on $K_3$, plus degree-$2$ diagonal extraction. -/
theorem alphaSolveOne_completeGraph_fin_three :
    alphaSolveOne (completeGraph (Fin 3)) = 1 ∧
    alphaSolveFixedK (completeGraph (Fin 3)) 1 = 1 ∧
    (diagPowersCost ((completeGraph (Fin 3)).adjMatrix ℝ) 2).1 2 0 = 2 := by
  refine ⟨(alphaSolveOne_eq _).trans alphaInertiaPolyOpt_completeGraph_fin_three_one,
    (alphaSolveFixedK_eq _ 1).trans alphaInertiaPolyOpt_completeGraph_fin_three_one, ?_⟩
  rw [diagPowersCost_fst_eq]; change (((completeGraph (Fin 3)).adjMatrix ℝ) ^ 2) 0 0 = 2
  rw [adjMatrix_pow_two_diag]
  exact_mod_cast (show (completeGraph (Fin 3)).degree 0 = 2 by decide)

/-- Exact $k = 1$ and $k = 2$ values on $C_4$ ($\mu_1(C_4) = 3 > 1 = \mu_2(C_4)$), solver
exactness, and Buck's region and face bounds on `alphaArrangement (cycleGraph 4) 2`. -/
theorem alphaSolveOne_cycleGraph_four :
    alphaInertiaPolyOpt (cycleGraph 4) 1 = 3 ∧
    alphaSolveOne (cycleGraph 4) = 3 ∧
    alphaSolveFixedK (cycleGraph 4) 1 = 3 ∧
    alphaSolveFixedK (cycleGraph 4) 2 = 1 ∧
    Fintype.card (HyperplaneArrangement.FaceOfDim (alphaArrangement (cycleGraph 4) 2) 3) ≤ 93 ∧
    Fintype.card (HyperplaneArrangement.Face (alphaArrangement (cycleGraph 4) 2)) ≤ 577 := by
  let ec := (finCongr numDistinctEigenvalues_cycleGraph_four).symm
  have hnonneg : (∑ j with 0 ≤ distinctEig (cycleGraph 4) j,
      distinctEigMult (cycleGraph 4) j) = 3 := by
    rw [sum_distinctEig_filter_three (cycleGraph 4) ec (fun x ↦ 0 ≤ x)]
    simp [ec, distinctEig_cycleGraph_four, distinctEigMult_cycleGraph_four]
  have hnonpos : (∑ j with distinctEig (cycleGraph 4) j ≤ 0,
      distinctEigMult (cycleGraph 4) j) = 3 := by
    rw [sum_distinctEig_filter_three (cycleGraph 4) ec (fun x ↦ x ≤ 0)]
    simp [ec, distinctEig_cycleGraph_four, distinctEigMult_cycleGraph_four]
  have hmu1 : alphaInertiaPolyOpt (cycleGraph 4) 1 = 3 := by
    rw [alphaInertiaPolyOpt_one_eq_min_sum_distinctEig, hnonneg, hnonpos]; simp
  have hreg := card_faceOfDim_alphaArrangement_le (cycleGraph 4) 2
  have h93 : ∑ r ∈ Finset.range (2 + 2), (2 * Fintype.card (Fin 4)).choose r = 93 := by decide
  have hface := card_face_alphaArrangement_le (cycleGraph 4) 2
  have h577 : ∑ r ∈ Finset.range (2 + 2), 2 ^ r * (2 * Fintype.card (Fin 4)).choose r = 577 := by
    decide
  exact ⟨hmu1, (alphaSolveOne_eq _).trans hmu1, (alphaSolveFixedK_eq _ 1).trans hmu1,
    (alphaSolveFixedK_eq _ 2).trans alphaInertiaPolyOpt_cycleGraph_four_two,
    hreg.trans_eq h93, hface.trans_eq h577⟩

/-- Exact $k = 1$ evaluation $\mu_1(P_3) = 2$ and solver witnesses on $P_3$. -/
theorem alphaSolveOne_pathGraph_three :
    alphaInertiaPolyOpt (pathGraph 3) 1 = 2 ∧
    alphaSolveOne (pathGraph 3) = 2 ∧
    alphaSolveFixedK (pathGraph 3) 1 = 2 := by
  have hnum : numDistinctEigenvalues (pathGraph 3) = 3 := numDistinctEigenvalues_pathGraph_three
  let e : Fin 3 ≃ Fin (numDistinctEigenvalues (pathGraph 3)) := (finCongr hnum).symm
  have hsqrt : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have heig (j : Fin 3) : distinctEig (pathGraph 3) (e j) =
      if j = 0 then Real.sqrt 2 else if j = 1 then 0 else -Real.sqrt 2 := by
    fin_cases j <;> simp [e, distinctEig_pathGraph_three]
  have hmult (j : Fin 3) : distinctEigMult (pathGraph 3) (e j) = 1 :=
    distinctEigMult_pathGraph_three (e j)
  have hnonneg : (∑ j with 0 ≤ distinctEig (pathGraph 3) j,
      distinctEigMult (pathGraph 3) j) = 2 := by
    rw [sum_distinctEig_filter_three (pathGraph 3) e (fun x ↦ 0 ≤ x),
      heig 0, heig 1, heig 2, hmult 0, hmult 1, hmult 2]
    simp [hsqrt.le, not_le_of_gt (neg_neg_of_pos hsqrt)]
  have hnonpos : (∑ j with distinctEig (pathGraph 3) j ≤ 0,
      distinctEigMult (pathGraph 3) j) = 2 := by
    rw [sum_distinctEig_filter_three (pathGraph 3) e (fun x ↦ x ≤ 0),
      heig 0, heig 1, heig 2, hmult 0, hmult 1, hmult 2]
    simp [not_le_of_gt hsqrt, neg_nonpos.mpr hsqrt.le]
  have hmu1 : alphaInertiaPolyOpt (pathGraph 3) 1 = 2 := by
    rw [alphaInertiaPolyOpt_one_eq_min_sum_distinctEig, hnonneg, hnonpos]; simp
  exact ⟨hmu1, (alphaSolveOne_eq _).trans hmu1, (alphaSolveFixedK_eq _ 1).trans hmu1⟩

end Witnesses

end Papers.arxiv_2605_00524
