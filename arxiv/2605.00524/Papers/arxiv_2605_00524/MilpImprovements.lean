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

public import Papers.arxiv_2605_00524.Preliminaries

/-!
# MILP Improvements for Graph-Power Inertia Bounds (`arXiv:2605.00524v3`)

Formalization of Section 3 of Aida Abiad, Stan van Hoesel, and Valentin Michaux,
*Optimization and complexity of inertia-type bounds on the independence and chromatic numbers of
graph powers* (`arXiv:2605.00524v3`).

1. **Aggregated MILP 2 (Section 3.2)**: `IsFeasibleMilp2` and `milp2Opt` replace the
   vertex-dependent equality $(p(A))_{uu} = 0$ and big-$M$ of `IsFeasibleMilp1` with uniform
   diagonal nonnegativity $(p(A))_{vv} \ge 0$ and $M = 1$.
2. **Big-$M$ normalization and equivalence with $\mathrm{MILP}\,1(u)$ (Lemma 3.1 & Theorem 3.2)**:
   `exists_isFeasibleMilp1_of_isFeasibleMilp2` shifts any feasible solution of
   $\mathrm{MILP}\,2(\varepsilon / M)$ by $\gamma = \min_v (p(A))_{vv} \ge 0$ and scales by $M > 0$
   into `IsFeasibleMilp1` at some $u \in V$ with identical objective `milp1Obj`.
   `milp2Opt_eq_inf_milp1Opt` (and its $M = 1$ specialization `milp2Opt_eq_inf_milp1Opt_one`) proves
   $\mathrm{MILP}_2^*(\varepsilon / M) = \min_{u \in V} \mathrm{MILP}_{1,u}^*(M, \varepsilon)$.
3. **Necessity witnesses for $\min_{u \in V}$ and $\varepsilon / M$ scaling**: on `pathGraph 3`
   ($k = 2$, $M = 1$, $\varepsilon = 1/10$), `not_milp2Opt_eq_sup_milp1Opt_pathGraph_three` confirms
   that `milp2Opt = 1` matches the minimum over $u \in V$ (attained at vertices `0` and `2`) rather
   than the maximum (`2` at vertex `1`). On `completeGraph (Fin 3)` ($k = 1$, $M = 2$,
   $\varepsilon = 1/2$), `not_milp2Opt_eq_inf_milp1Opt_unnormalized_completeGraph_fin_three`
   exhibits why Lemma 3.1's rescaling of $\varepsilon$ to $\varepsilon / M$ is necessary when
   $M > 1$.
4. **Degree-$2$ closed-walk reduction (Theorem 3.3)**: `redundant_linear_ineq_of_extremal` and
   `redundant_linear_ineq_of_strict_between` reduce $a_0 + c_j a_2 \ge 0$ to extremal
   coefficients, and `quadratic_diag_iff_min_max_degree` specializes this to `G.minDegree` and
   `G.maxDegree`.
5. **Unified MILP for $\chi_k(G)$ (Theorem 3.4)**: `IsFeasibleMilpChi2`, `milpChi2Obj`, and
   `milpChi2Opt` encode selectors $y_\ell$ ($\ell = r + 1 \in \{1, \dots, |V| - 1\}$) and ratio $t$.
   `milpChi2Opt_eq_sup_milpChi1Opt` proves equivalence with `milpChi1Opt`, and
   `isFeasibleMilpChi2_iff_drop_le_card` with `milpChi2_without_bounds_opt_eq` prove redundancy of
   $0 \le t \le |V|$.
6. **Concrete `[Nontrivial]` witnesses**: evaluations on `pathGraph 3`, `completeGraph (Fin 3)`,
   and `cycleGraph 4`.

## Main declarations

* **Aggregated MILP 2**: `IsFeasibleMilp2`, `isFeasibleMilp2_def`, `milp2Opt`, `milp2Opt_def`,
  `milp2Opt_le_of_isFeasible`, `milp2Opt_eq_top_iff`, `exists_isFeasibleMilp2_eq_milp2Opt`,
  `distIndepNum_le_milp2Obj_of_isFeasible`, `distIndepNum_le_milp2Opt`.
* **Equivalence with $\mathrm{MILP}\,1$**: `isFeasibleMilp2_of_isFeasibleMilp1`,
  `isFeasibleMilp2_of_isFeasibleMilp1_one`, `exists_isFeasibleMilp1_of_isFeasibleMilp2`,
  `exists_isFeasibleMilp1_one_of_isFeasibleMilp2`, `milp2Opt_eq_inf_milp1Opt`,
  `milp2Opt_eq_inf_milp1Opt_one`.
* **Degree-2 redundancy**: `redundant_linear_ineq_of_extremal`,
  `redundant_linear_ineq_of_strict_between`, `forall_linear_ineq_iff_extremal`,
  `aeval_adjMatrix_diag_of_natDegree_le_two`, `quadratic_diag_iff_min_max_degree`,
  `isFeasibleMilp2_two_iff_min_max_degree`.
* **Unified chromatic MILP**: `IsFeasibleMilpChi2`, `isFeasibleMilpChi2_def`, `milpChi2Obj`,
  `milpChi2Obj_def`, `milpChi2Opt`, `milpChi2Opt_def`, `le_milpChi2Opt_of_isFeasible`,
  `milpChi2Opt_eq_bot_iff`, `isFeasibleMilpChi2_of_isFeasibleMilpChi1`,
  `exists_isFeasibleMilpChi1_of_isFeasibleMilpChi2`, `milpChi2Opt_eq_sup_milpChi1Opt`,
  `milpChi2Opt_eq_sup_milpChi1Opt_one`, `exists_isFeasibleMilpChi2_eq_milpChi2Opt`,
  `milpChi2Opt_le_distChromaticNum`, `t_le_card_of_milpChi2_constraints`,
  `isFeasibleMilpChi2_iff_drop_le_card`, `milpChi2_without_bounds_opt_eq`,
  `milpChi1Obj_le_chiInertiaPolyOpt_of_isFeasible`, `exists_eps_milpChi1Opt_eq_chiInertiaPolyOpt`,
  `exists_eps_milpChi2Opt_eq_chiInertiaPolyOpt`.
* **Concrete witnesses**: `distinctEigenvaluesList_pathGraph_three`,
  `numDistinctEigenvalues_pathGraph_three`, `distinctEig_pathGraph_three`,
  `distinctEigMult_pathGraph_three`, `minDegree_pathGraph_three`, `maxDegree_pathGraph_three`,
  `distIndepNum_pathGraph_three_two`, `milp2Opt_pathGraph_three_two`,
  `milp1Opt_pathGraph_three_two_one`, `milp1Opt_pathGraph_three_two_zero`,
  `milp1Opt_pathGraph_three_two_two`, `not_milp2Opt_eq_sup_milp1Opt_pathGraph_three`,
  `milp1Opt_completeGraph_fin_three_one_scaled`, `milp2Opt_completeGraph_fin_three_one_normalized`,
  `milp2Opt_completeGraph_fin_three_one_unnormalized`,
  `not_milp2Opt_eq_inf_milp1Opt_unnormalized_completeGraph_fin_three`,
  `milpChi2Opt_completeGraph_fin_three_one`, `milp2Opt_cycleGraph_four_two`,
  `milpChi2Opt_cycleGraph_four_two`.

## Source correspondence

* `FinalPaper.tex` (`arXiv:2605.00524v3`), Section 3:
  - Section 3.1, Lemma 3.1 (Big-$M$ normalization with $\widehat{\varepsilon} = \varepsilon / M$):
    `isFeasibleMilp2_of_isFeasibleMilp1`, `exists_isFeasibleMilp1_of_isFeasibleMilp2`,
    `milp2Opt_eq_inf_milp1Opt`, `isFeasibleMilpChi2_of_isFeasibleMilpChi1`,
    `exists_isFeasibleMilpChi1_of_isFeasibleMilpChi2`, `milpChi2Opt_eq_sup_milpChi1Opt`,
    `milp1Opt_completeGraph_fin_three_one_scaled`,
    `milp2Opt_completeGraph_fin_three_one_normalized`,
    `milp2Opt_completeGraph_fin_three_one_unnormalized`,
    `not_milp2Opt_eq_inf_milp1Opt_unnormalized_completeGraph_fin_three`.
  - Section 3.2, Aggregated $\mathrm{MILP}\,2$ and Theorem 3.2 ($z_2 = \min_{u \in V(G)} z_{1,u}$):
    `IsFeasibleMilp2`, `milp2Opt`, `milp2Opt_eq_inf_milp1Opt`, `milp2Opt_eq_inf_milp1Opt_one`,
    `not_milp2Opt_eq_sup_milp1Opt_pathGraph_three`.
  - Section 3.3, Theorem 3.3 (Redundant closed-walk constraints for $k = 2$):
    `redundant_linear_ineq_of_extremal`, `redundant_linear_ineq_of_strict_between`,
    `quadratic_diag_iff_min_max_degree`, `isFeasibleMilp2_two_iff_min_max_degree`.
  - Section 3.4, Unified MILP for $\chi_k(G)$ and Theorem 3.4:
    `IsFeasibleMilpChi2`, `milpChi2Obj`, `milpChi2Opt`, `isFeasibleMilpChi2_of_isFeasibleMilpChi1`,
    `exists_isFeasibleMilpChi1_of_isFeasibleMilpChi2`, `milpChi2Opt_eq_sup_milpChi1Opt`,
    `t_le_card_of_milpChi2_constraints`, `isFeasibleMilpChi2_iff_drop_le_card`,
    `milpChi2_without_bounds_opt_eq`.
-/

@[expose] public section

open scoped Finset Matrix Polynomial

namespace Papers.arxiv_2605_00524

open SimpleGraph

/-! ### 1. Aggregated MILP 2 and Equivalence with Vertex-Dependent MILP 1 -/

section AggregatedMilp2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for the aggregated MILP formulation for $\alpha_k(G)$ without a
distinguished vertex $u$ and with normalized constant $M = 1$. -/
def IsFeasibleMilp2 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ)
    (a : Fin (k + 1) → ℝ) (b : Fin (numDistinctEigenvalues G) → ℝ) : Prop :=
  (∀ v : V, 0 ≤ ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v) ∧
    (∀ j : Fin (numDistinctEigenvalues G),
      (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - b j + ε ≤ 0) ∧
    (∀ j : Fin (numDistinctEigenvalues G), b j = 0 ∨ b j = 1)

/-- Definitional characterization of `IsFeasibleMilp2`. -/
theorem isFeasibleMilp2_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ)
    (a : Fin (k + 1) → ℝ) (b : Fin (numDistinctEigenvalues G) → ℝ) :
    IsFeasibleMilp2 G k ε a b ↔
      (∀ v : V, 0 ≤ ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v) ∧
        (∀ j, (∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - b j + ε ≤ 0) ∧
        (∀ j, b j = 0 ∨ b j = 1) := Iff.rfl

/-- Optimal value of the aggregated MILP for $\alpha_k(G)$ in `WithTop ℕ` (evaluating to `⊤` when
infeasible). -/
noncomputable def milp2Opt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) : WithTop ℕ :=
  sInf {x : WithTop ℕ | ∃ a b, IsFeasibleMilp2 G k ε a b ∧ (milp1Obj G b : WithTop ℕ) = x}

/-- Definitional unfolding of `milp2Opt`. -/
theorem milp2Opt_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) :
    milp2Opt G k ε =
      sInf {x : WithTop ℕ | ∃ a b, IsFeasibleMilp2 G k ε a b ∧ (milp1Obj G b : WithTop ℕ) = x} :=
  rfl

/-- Any feasible solution of `IsFeasibleMilp2` bounds `milp2Opt` from above. -/
theorem milp2Opt_le_of_isFeasible (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {ε : ℝ}
    {a : Fin (k + 1) → ℝ} {b : Fin (numDistinctEigenvalues G) → ℝ} (h : IsFeasibleMilp2 G k ε a b) :
    milp2Opt G k ε ≤ milp1Obj G b := by rw [milp2Opt_def]; exact sInf_le ⟨a, b, h, rfl⟩

/-- `G.milp2Opt k ε = ⊤` if and only if no feasible solution exists. -/
theorem milp2Opt_eq_top_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) :
    milp2Opt G k ε = ⊤ ↔ ¬ ∃ a b, IsFeasibleMilp2 G k ε a b := by
  rw [milp2Opt_def, sInf_eq_top]
  exact ⟨fun h ⟨a, b, hab⟩ ↦ WithTop.natCast_ne_top _ (h _ ⟨a, b, hab, rfl⟩),
    fun h _ ⟨a, b, hab, _⟩ ↦ (h ⟨a, b, hab⟩).elim⟩

/-- Whenever `G.milp2Opt k ε ≠ ⊤`, the minimum is attained by a feasible solution `(a, b)`. -/
theorem exists_isFeasibleMilp2_eq_milp2Opt (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {ε : ℝ} (hne : milp2Opt G k ε ≠ ⊤) :
    ∃ a b, IsFeasibleMilp2 G k ε a b ∧ (milp1Obj G b : WithTop ℕ) = milp2Opt G k ε := by
  obtain ⟨a₀, b₀, hab₀⟩ : ∃ a b, IsFeasibleMilp2 G k ε a b := by
    by_contra hno; exact hne ((milp2Opt_eq_top_iff G k ε).mpr hno)
  obtain ⟨a, b, hab, hmin⟩ := Nat.sInf_mem (s := {n | ∃ a b, IsFeasibleMilp2 G k ε a b ∧
    milp1Obj G b = n}) ⟨milp1Obj G b₀, a₀, b₀, hab₀, rfl⟩
  refine ⟨a, b, hab, le_antisymm ?_ (milp2Opt_le_of_isFeasible G hab)⟩
  rw [milp2Opt_def]; refine le_sInf fun x ⟨a', b', ha'b', hx⟩ ↦ ?_
  rw [← hx, hmin]; exact WithTop.coe_le_coe.mpr (Nat.sInf_le ⟨a', b', ha'b', rfl⟩)

/-- Scaling any feasible solution of the vertex-dependent MILP with $M > 0$ by $1 / M$ yields a
feasible solution of the aggregated MILP at parameter $\varepsilon / M$ with identical objective. -/
theorem isFeasibleMilp2_of_isFeasibleMilp1 (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {M ε : ℝ} (hM : 0 < M) {u : V} {a : Fin (k + 1) → ℝ}
    {b : Fin (numDistinctEigenvalues G) → ℝ} (h : IsFeasibleMilp1 G k M ε u a b) :
    IsFeasibleMilp2 G k (ε / M) (fun i ↦ a i / M) b := by
  rcases (isFeasibleMilp1_def G k M ε u a b).mp h with ⟨hother, hu, hspec, hb⟩
  rw [isFeasibleMilp2_def]; refine ⟨fun v ↦ ?_, fun j ↦ ?_, hb⟩
  · have hdiag : 0 ≤ ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v := by
      by_cases hvu : v = u
      · subst hvu; exact le_of_eq hu.symm
      · exact hother v hvu
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; exact div_nonneg hdiag hM.le
  · rw [show (∑ i : Fin (k + 1), (a i / M) * (distinctEig G j) ^ i.1) - b j + ε / M =
        ((∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - M * b j + ε) / M by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]; field_simp [hM.ne']]
    exact div_nonpos_of_nonpos_of_nonneg (hspec j) hM.le

/-- When $M = 1$, every feasible solution of the vertex-dependent MILP is directly feasible for
the aggregated MILP with the same objective. -/
theorem isFeasibleMilp2_of_isFeasibleMilp1_one (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    {ε : ℝ} {u : V} {a : Fin (k + 1) → ℝ} {b : Fin (numDistinctEigenvalues G) → ℝ}
    (h : IsFeasibleMilp1 G k 1 ε u a b) : IsFeasibleMilp2 G k ε a b := by
  simpa using isFeasibleMilp2_of_isFeasibleMilp1 G one_pos h

private lemma shift_scale_coeff_sum {k : ℕ} (a : Fin (k + 1) → ℝ) (M γ : ℝ) (f : ℕ → ℝ)
    (hf0 : f 0 = 1) :
    ∑ i : Fin (k + 1), (if i.1 = 0 then M * (a 0 - γ) else M * a i) * f i.1 =
      M * ((∑ i : Fin (k + 1), a i * f i.1) - γ) := by
  have hterm : ∀ i : Fin (k + 1),
      (if i.1 = 0 then M * (a 0 - γ) else M * a i) * f i.1 =
        M * (a i * f i.1) - (if i.1 = 0 then M * γ else 0) := fun i ↦ by
    by_cases hi : i.1 = 0
    · obtain rfl : i = 0 := Fin.ext hi; simp only [Fin.val_zero, ↓reduceIte, hf0, mul_one]; ring
    · simp only [hi, ↓reduceIte, sub_zero]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hzero : (∑ i : Fin (k + 1), if i.1 = 0 then M * γ else 0) = M * γ := by
    rw [Finset.sum_eq_single (0 : Fin (k + 1))]
    · simp
    · intro i _ hne; simp [show i.1 ≠ 0 from fun h ↦ hne (Fin.ext h)]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  rw [hzero]; ring

/-- Shifting any feasible solution `(a, b)` of the aggregated MILP at parameter $\varepsilon / M$
($M > 0$) by the nonnegative constant $\gamma = \min_v (p(A))_{vv}$ and scaling by $M$ produces a
feasible solution `(a', b)` of the vertex-dependent MILP at some vertex $u \in V$ with the same
objective `G.milp1Obj b`. -/
theorem exists_isFeasibleMilp1_of_isFeasibleMilp2 [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {M ε : ℝ} (hM : 0 < M) {a : Fin (k + 1) → ℝ}
    {b : Fin (numDistinctEigenvalues G) → ℝ} (h : IsFeasibleMilp2 G k (ε / M) a b) :
    ∃ u : V, IsFeasibleMilp1 G k M ε u
      (fun i ↦ if i.1 = 0 then M * (a 0 - G.diagMin (coeffPoly a)) else M * a i) b := by
  rcases (isFeasibleMilp2_def G k (ε / M) a b).mp h with ⟨hdiag, hspec, hb⟩
  let γ : ℝ := G.diagMin (coeffPoly a)
  have hγ_nonneg : 0 ≤ γ := (G.le_diagMin_iff).mpr fun v ↦ by
    rw [aeval_adjMatrix_coeffPoly_diag]; exact hdiag v
  obtain ⟨u, hu_eq⟩ := G.exists_eq_diagMin (coeffPoly a)
  rw [aeval_adjMatrix_coeffPoly_diag] at hu_eq
  refine ⟨u, (isFeasibleMilp1_def G k M ε u _ b).mpr ⟨fun v _ ↦ ?_, ?_, fun j ↦ ?_, hb⟩⟩
  · rw [shift_scale_coeff_sum a M γ (fun m ↦ ((G.adjMatrix ℝ) ^ m) v v)
      (G.adjMatrix_pow_zero_apply_self v)]
    have hle : γ ≤ ∑ i : Fin (k + 1), a i * ((G.adjMatrix ℝ) ^ i.1) v v := by
      rw [← aeval_adjMatrix_coeffPoly_diag]; exact G.diagMin_le (coeffPoly a) v
    exact mul_nonneg hM.le (sub_nonneg.mpr hle)
  · rw [shift_scale_coeff_sum a M γ (fun m ↦ ((G.adjMatrix ℝ) ^ m) u u)
      (G.adjMatrix_pow_zero_apply_self u), hu_eq, sub_self, mul_zero]
  · rw [shift_scale_coeff_sum a M γ (fun m ↦ (distinctEig G j) ^ m) (pow_zero _)]
    have hMspec : M * ((∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - b j + ε / M) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hM.le (hspec j)
    have hid :
        M * ((∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - γ) - M * b j + ε =
          M * ((∑ i : Fin (k + 1), a i * (distinctEig G j) ^ i.1) - b j + ε / M) - M * γ := by
      field_simp [hM.ne']; ring
    rw [hid]
    linarith [mul_nonneg hM.le hγ_nonneg]

/-- Specialization of `exists_isFeasibleMilp1_of_isFeasibleMilp2` to $M = 1$, where
the coefficient vector shifts by subtracting `G.diagMin (coeffPoly a)` from its constant entry.
-/
theorem exists_isFeasibleMilp1_one_of_isFeasibleMilp2 [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {ε : ℝ} {a : Fin (k + 1) → ℝ}
    {b : Fin (numDistinctEigenvalues G) → ℝ} (h : IsFeasibleMilp2 G k ε a b) :
    ∃ u : V, IsFeasibleMilp1 G k 1 ε u
      (fun i ↦ if i.1 = 0 then a 0 - G.diagMin (coeffPoly a) else a i) b := by
  simpa using exists_isFeasibleMilp1_of_isFeasibleMilp2 G one_pos (by simpa using h)

/-- Validity of the aggregated MILP: for $0 < \varepsilon$, every feasible solution bounds
$\alpha_k(G)$ from above. -/
theorem distIndepNum_le_milp2Obj_of_isFeasible [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k : ℕ} {ε : ℝ} (hε : 0 < ε) {a : Fin (k + 1) → ℝ}
    {b : Fin (numDistinctEigenvalues G) → ℝ} (h : IsFeasibleMilp2 G k ε a b) :
    G.distIndepNum k ≤ milp1Obj G b := by
  obtain ⟨_, hu⟩ := exists_isFeasibleMilp1_one_of_isFeasibleMilp2 G h
  exact distIndepNum_le_milp1Obj_of_isFeasible G hε hu

/-- Repaired optimality equivalence between the aggregated MILP and the vertex-dependent MILP
family: for any nonempty finite graph and $M > 0$, `milp2Opt` at $\varepsilon / M$ equals the
minimum (not maximum) over $u \in V$ of `milp1Opt` at $(M, \varepsilon)$. -/
theorem milp2Opt_eq_inf_milp1Opt [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) {M : ℝ} (hM : 0 < M) (ε : ℝ) :
    milp2Opt G k (ε / M) =
      Finset.univ.inf' Finset.univ_nonempty (fun u ↦ milp1Opt G k M ε u) := by
  refine le_antisymm ?_ ?_
  · refine Finset.le_inf' Finset.univ_nonempty (fun u ↦ milp1Opt G k M ε u) fun u _ ↦ ?_
    by_cases htop : milp1Opt G k M ε u = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨a, b, hab, hobj⟩ := exists_isFeasibleMilp1_eq_milp1Opt G htop
      rw [← hobj]
      exact milp2Opt_le_of_isFeasible G (isFeasibleMilp2_of_isFeasibleMilp1 G hM hab)
  · by_cases htop : milp2Opt G k (ε / M) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨a, b, hab, hobj⟩ := exists_isFeasibleMilp2_eq_milp2Opt G htop
      obtain ⟨u, hu⟩ := exists_isFeasibleMilp1_of_isFeasibleMilp2 G hM hab
      rw [← hobj]
      exact (Finset.inf'_le (fun v ↦ milp1Opt G k M ε v) (Finset.mem_univ u)).trans
        (milp1Opt_le_of_isFeasible G hu)

/-- Specialization of `milp2Opt_eq_inf_milp1Opt` to $M = 1$. -/
theorem milp2Opt_eq_inf_milp1Opt_one [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (ε : ℝ) :
    milp2Opt G k ε = Finset.univ.inf' Finset.univ_nonempty (fun u ↦ milp1Opt G k 1 ε u) := by
  simpa using milp2Opt_eq_inf_milp1Opt G k one_pos ε

/-- For $0 < \varepsilon$, the optimal value `G.milp2Opt k ε` bounds $\alpha_k(G)$ from above. -/
theorem distIndepNum_le_milp2Opt [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {ε : ℝ} (hε : 0 < ε) :
    (G.distIndepNum k : WithTop ℕ) ≤ milp2Opt G k ε := by
  rw [milp2Opt_eq_inf_milp1Opt_one G k ε]
  exact Finset.le_inf' Finset.univ_nonempty _ fun u _ ↦ distIndepNum_le_milp1Opt G 1 hε u

end AggregatedMilp2

/-! ### 2. Degree-2 Redundancy of Closed-Walk Constraints -/

section DegreeTwoReduction

/-- Any finite family of linear inequalities $0 \le a_0 + c_j a_2$ follows from the two extremal
inequalities corresponding to $\min_j c_j$ and $\max_j c_j$. -/
theorem redundant_linear_ineq_of_extremal {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ)
    {a₀ a₂ : ℝ} :
    (0 ≤ a₀ + Finset.univ.inf' Finset.univ_nonempty c * a₂ ∧
      0 ≤ a₀ + Finset.univ.sup' Finset.univ_nonempty c * a₂) →
    ∀ j : ι, 0 ≤ a₀ + c j * a₂ := by
  rintro ⟨hmin, hmax⟩ j
  rcases le_total 0 a₂ with ha₂ | ha₂
  · nlinarith [Finset.inf'_le c (Finset.mem_univ j)]
  · nlinarith [Finset.le_sup' c (Finset.mem_univ j)]

/-- Every linear inequality $0 \le a_0 + c_j a_2$ with strictly interior coefficient
$c_{\min} < c_j < c_{\max}$ is implied by the two extremal inequalities. -/
theorem redundant_linear_ineq_of_strict_between {ι : Type*} [Fintype ι] [Nonempty ι]
    (c : ι → ℝ) {a₀ a₂ : ℝ} {j : ι}
    (hlt_min : Finset.univ.inf' Finset.univ_nonempty c < c j)
    (hlt_max : c j < Finset.univ.sup' Finset.univ_nonempty c)
    (hmin : 0 ≤ a₀ + Finset.univ.inf' Finset.univ_nonempty c * a₂)
    (hmax : 0 ≤ a₀ + Finset.univ.sup' Finset.univ_nonempty c * a₂) :
    0 ≤ a₀ + c j * a₂ := by
  rcases le_total 0 a₂ with ha₂ | ha₂ <;> nlinarith [hlt_min.le, hlt_max.le]

/-- Equivalence between satisfying $0 \le a_0 + c_j a_2$ for all $j$ and satisfying only the
minimum and maximum coefficient inequalities. -/
theorem forall_linear_ineq_iff_extremal {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ)
    (a₀ a₂ : ℝ) :
    (∀ j : ι, 0 ≤ a₀ + c j * a₂) ↔
      0 ≤ a₀ + Finset.univ.inf' Finset.univ_nonempty c * a₂ ∧
        0 ≤ a₀ + Finset.univ.sup' Finset.univ_nonempty c * a₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ redundant_linear_ineq_of_extremal c h⟩
  obtain ⟨jmin, -, hjmin⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty c
  obtain ⟨jmax, -, hjmax⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
  exact ⟨hjmin ▸ h jmin, hjmax ▸ h jmax⟩

/-- Diagonal entry formula for a real polynomial $p$ of degree at most $2$ evaluated at
`G.adjMatrix ℝ`: $(p(A))_{vv} = p_0 + d(v) \, p_2$. -/
theorem aeval_adjMatrix_diag_of_natDegree_le_two {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ[X]} (hp : p.natDegree ≤ 2) (v : V) :
    (Polynomial.aeval (G.adjMatrix ℝ) p) v v = p.coeff 0 + (G.degree v : ℝ) * p.coeff 2 := by
  have hp_eq : coeffPoly (fun i : Fin 3 ↦ p.coeff i.1) = p := by
    ext n; rw [coeff_coeffPoly]; split_ifs with hn
    · rfl
    · exact (Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt (not_lt.mp hn))).symm
  conv_lhs => rw [← hp_eq, aeval_adjMatrix_coeffPoly_diag, Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, pow_one, Fin.val_two, G.adjMatrix_pow_zero_apply_self v,
    G.adjMatrix_apply_self v, G.adjMatrix_sq_apply_self v]; ring

private lemma minDegree_coe_eq_inf' {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.minDegree : ℝ) = Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (G.degree v : ℝ)) := by
  obtain ⟨v₀, hv₀⟩ := G.exists_minimal_degree_vertex
  refine le_antisymm
    (Finset.le_inf' Finset.univ_nonempty _ fun v _ ↦ Nat.cast_le.mpr (G.minDegree_le_degree v)) ?_
  rw [hv₀]; exact Finset.inf'_le (fun v ↦ (G.degree v : ℝ)) (Finset.mem_univ v₀)

private lemma maxDegree_coe_eq_sup' {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    (G.maxDegree : ℝ) = Finset.univ.sup' Finset.univ_nonempty (fun v ↦ (G.degree v : ℝ)) := by
  obtain ⟨v₁, hv₁⟩ := G.exists_maximal_degree_vertex
  refine le_antisymm ?_
    (Finset.sup'_le Finset.univ_nonempty _ fun v _ ↦ Nat.cast_le.mpr (G.degree_le_maxDegree v))
  rw [hv₁]; exact Finset.le_sup' (fun v ↦ (G.degree v : ℝ)) (Finset.mem_univ v₁)

/-- Degree-$2$ closed-walk reduction: for any nonempty finite graph $G$ and real polynomial $p$ of
degree at most $2$, all $n$ diagonal nonnegativity constraints $0 \le (p(A))_{vv}$ hold if and
only if the two constraints corresponding to `G.minDegree` and `G.maxDegree` hold. -/
theorem quadratic_diag_iff_min_max_degree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {p : ℝ[X]} (hp : p.natDegree ≤ 2) :
    (∀ v : V, 0 ≤ (Polynomial.aeval (G.adjMatrix ℝ) p) v v) ↔
      0 ≤ p.coeff 0 + (G.minDegree : ℝ) * p.coeff 2 ∧
        0 ≤ p.coeff 0 + (G.maxDegree : ℝ) * p.coeff 2 := by
  simp_rw [aeval_adjMatrix_diag_of_natDegree_le_two G hp]
  rw [forall_linear_ineq_iff_extremal (fun v ↦ (G.degree v : ℝ)) (p.coeff 0) (p.coeff 2),
    ← minDegree_coe_eq_inf' G, ← maxDegree_coe_eq_sup' G]

/-- Equivalence for `G.IsFeasibleMilp2 2 ε a b` replacing all $|V|$ vertex closed-walk
constraints by the two extremal degree inequalities. -/
theorem isFeasibleMilp2_two_iff_min_max_degree {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (ε : ℝ) (a : Fin 3 → ℝ)
    (b : Fin (numDistinctEigenvalues G) → ℝ) :
    IsFeasibleMilp2 G 2 ε a b ↔
      (0 ≤ a 0 + (G.minDegree : ℝ) * a 2 ∧ 0 ≤ a 0 + (G.maxDegree : ℝ) * a 2) ∧
        (∀ j, (∑ i : Fin 3, a i * (distinctEig G j) ^ i.1) - b j + ε ≤ 0) ∧
        (∀ j, b j = 0 ∨ b j = 1) := by
  rw [isFeasibleMilp2_def]
  have hdiag : (∀ v : V, 0 ≤ ∑ i : Fin 3, a i * ((G.adjMatrix ℝ) ^ i.1) v v) ↔
      (0 ≤ a 0 + (G.minDegree : ℝ) * a 2 ∧ 0 ≤ a 0 + (G.maxDegree : ℝ) * a 2) := by
    simp_rw [← aeval_adjMatrix_coeffPoly_diag G a]
    simpa [coeff_coeffPoly] using quadratic_diag_iff_min_max_degree G (coeffPoly_natDegree_le a)
  rw [hdiag]

end DegreeTwoReduction

/-! ### 3. Unified Chromatic MILP and Equivalence with Fixed-`l` Formulations -/

section UnifiedMilpChi2

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Feasibility predicate for the unified MILP formulation for the second inertia-type lower bound
on $\chi_k(G)$, indexing $\ell = r + 1 \in \{1, \dots, |V| - 1\}$ via
`r : Fin (Fintype.card V - 1)`. -/
def IsFeasibleMilpChi2 (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ)
    (a : Fin (k + 1) → ℝ) (b c : Fin (numDistinctEigenvalues G) → ℝ)
    (y : Fin (Fintype.card V - 1) → ℝ) (t : ℝ) : Prop :=
  (∑ j, (distinctEigMult G j : ℝ) * (∑ i, a i * (distinctEig G j) ^ i.1) = 0) ∧
    (∀ j, (∑ i, a i * (distinctEig G j) ^ i.1) - b j + ε ≤ 0) ∧
    (∀ j, (∑ i, a i * (distinctEig G j) ^ i.1) - c j ≤ 0) ∧
    (∀ j, 0 ≤ (∑ i, a i * (distinctEig G j) ^ i.1) + (1 - c j) - ε) ∧
    (∑ r, y r = 1) ∧
    (∑ j, (distinctEigMult G j : ℝ) * c j = ∑ r, ((r.1 + 1 : ℕ) : ℝ) * y r) ∧
    (0 ≤ t ∧ t ≤ (Fintype.card V : ℝ)) ∧
    (∀ r, ((r.1 + 1 : ℕ) : ℝ) * t ≤ (Fintype.card V : ℝ) -
      ∑ j, (distinctEigMult G j : ℝ) * b j +
      ((r.1 + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (1 - y r)) ∧
    ((∀ j, (b j = 0 ∨ b j = 1) ∧ (c j = 0 ∨ c j = 1)) ∧ (∀ r, y r = 0 ∨ y r = 1))

/-- Definitional characterization of `IsFeasibleMilpChi2`. -/
theorem isFeasibleMilpChi2_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ)
    (a : Fin (k + 1) → ℝ) (b c : Fin (numDistinctEigenvalues G) → ℝ)
    (y : Fin (Fintype.card V - 1) → ℝ) (t : ℝ) :
    IsFeasibleMilpChi2 G k ε a b c y t ↔
      (∑ j, (distinctEigMult G j : ℝ) * (∑ i, a i * (distinctEig G j) ^ i.1) = 0) ∧
        (∀ j, (∑ i, a i * (distinctEig G j) ^ i.1) - b j + ε ≤ 0) ∧
        (∀ j, (∑ i, a i * (distinctEig G j) ^ i.1) - c j ≤ 0) ∧
        (∀ j, 0 ≤ (∑ i, a i * (distinctEig G j) ^ i.1) + (1 - c j) - ε) ∧
        (∑ r, y r = 1) ∧
        (∑ j, (distinctEigMult G j : ℝ) * c j = ∑ r, ((r.1 + 1 : ℕ) : ℝ) * y r) ∧
        (0 ≤ t ∧ t ≤ (Fintype.card V : ℝ)) ∧
        (∀ r, ((r.1 + 1 : ℕ) : ℝ) * t ≤ (Fintype.card V : ℝ) -
          ∑ j, (distinctEigMult G j : ℝ) * b j +
          ((r.1 + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (1 - y r)) ∧
        ((∀ j, (b j = 0 ∨ b j = 1) ∧ (c j = 0 ∨ c j = 1)) ∧ (∀ r, y r = 0 ∨ y r = 1)) :=
  Iff.rfl

/-- Objective value $1 + t$ of the unified MILP for $\chi_k(G)$. -/
def milpChi2Obj (t : ℝ) : ℝ := 1 + t

/-- Definitional unfolding of `milpChi2Obj`. -/
theorem milpChi2Obj_def (t : ℝ) : milpChi2Obj t = 1 + t := rfl

private lemma bddAbove_milpChi2ObjSet (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) :
    BddAbove {x : ℝ | ∃ a b c y t, IsFeasibleMilpChi2 G k ε a b c y t ∧ milpChi2Obj t = x} := by
  refine ⟨1 + (Fintype.card V : ℝ), ?_⟩
  rintro x ⟨a, b, c, y, t, hfeas, rfl⟩
  have ht := ((isFeasibleMilpChi2_def G k ε a b c y t).mp hfeas).2.2.2.2.2.2.1.2
  rw [milpChi2Obj_def]; linarith

/-- Optimal value of the unified MILP for $\chi_k(G)$ in `WithBot ℝ` (evaluating to `⊥` when
infeasible). -/
noncomputable def milpChi2Opt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) :
    WithBot ℝ :=
  @ite (WithBot ℝ)
    ({x : ℝ | ∃ a b c y t, IsFeasibleMilpChi2 G k ε a b c y t ∧ milpChi2Obj t = x}.Nonempty)
    (Classical.propDecidable _)
    ((sSup {x : ℝ |
      ∃ a b c y t, IsFeasibleMilpChi2 G k ε a b c y t ∧ milpChi2Obj t = x} : ℝ) : WithBot ℝ) ⊥

/-- Definitional unfolding of `milpChi2Opt`. -/
theorem milpChi2Opt_def (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) :
    milpChi2Opt G k ε =
      @ite (WithBot ℝ)
        ({x : ℝ | ∃ a b c y t, IsFeasibleMilpChi2 G k ε a b c y t ∧ milpChi2Obj t = x}.Nonempty)
        (Classical.propDecidable _)
        ((sSup {x : ℝ |
          ∃ a b c y t, IsFeasibleMilpChi2 G k ε a b c y t ∧ milpChi2Obj t = x} : ℝ) :
          WithBot ℝ) ⊥ := rfl

/-- Any feasible solution of `IsFeasibleMilpChi2` bounds `milpChi2Opt` from below. -/
theorem le_milpChi2Opt_of_isFeasible (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} {ε : ℝ}
    {a : Fin (k + 1) → ℝ} {b c : Fin (numDistinctEigenvalues G) → ℝ}
    {y : Fin (Fintype.card V - 1) → ℝ} {t : ℝ} (h : IsFeasibleMilpChi2 G k ε a b c y t) :
    (milpChi2Obj t : WithBot ℝ) ≤ milpChi2Opt G k ε := by
  rw [milpChi2Opt_def]; split_ifs with hne
  · exact WithBot.coe_le_coe.mpr (le_csSup (bddAbove_milpChi2ObjSet G k ε) ⟨a, b, c, y, t, h, rfl⟩)
  · exact (hne ⟨milpChi2Obj t, a, b, c, y, t, h, rfl⟩).elim

/-- `G.milpChi2Opt k ε = ⊥` if and only if no feasible solution exists. -/
theorem milpChi2Opt_eq_bot_iff (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) :
    milpChi2Opt G k ε = ⊥ ↔ ¬ ∃ a b c y t, IsFeasibleMilpChi2 G k ε a b c y t := by
  rw [milpChi2Opt_def]; split_ifs with hne
  · exact ⟨fun h ↦ (WithBot.coe_ne_bot h).elim,
      fun hno ↦ by obtain ⟨_, a, b, c, y, t, hab, _⟩ := hne; exact (hno ⟨a, b, c, y, t, hab⟩).elim⟩
  · exact ⟨fun _ ⟨a, b, c, y, t, hab⟩ ↦ hne ⟨milpChi2Obj t, a, b, c, y, t, hab, rfl⟩, fun _ ↦ rfl⟩

private lemma exists_unique_one_of_sum_eq_one {n : ℕ} {y : Fin n → ℝ}
    (hy_bin : ∀ r : Fin n, y r = 0 ∨ y r = 1) (hy_sum : ∑ r : Fin n, y r = 1) :
    ∃ r₀ : Fin n, y r₀ = 1 ∧ ∀ r : Fin n, r ≠ r₀ → y r = 0 := by
  have hy_nonneg : ∀ r : Fin n, 0 ≤ y r := fun r ↦ by rcases hy_bin r with h0 | h1 <;> linarith
  obtain ⟨r₀, hr₀⟩ : ∃ r₀ : Fin n, y r₀ = 1 := by
    by_contra hnone; push Not at hnone
    rw [Finset.sum_eq_zero fun r _ ↦ (hy_bin r).resolve_right (hnone r)] at hy_sum; linarith
  refine ⟨r₀, hr₀, fun r hne ↦ (hy_bin r).resolve_right fun h1 ↦ ?_⟩
  have hpair : ∑ x ∈ ({r₀, r} : Finset (Fin n)), y x ≤ ∑ x : Fin n, y x :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun x _ _ ↦ hy_nonneg x
  rw [Finset.sum_pair hne.symm] at hpair; linarith

private lemma sum_distinctEigMult_mul_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {b : Fin (numDistinctEigenvalues G) → ℝ} (hb : ∀ j, b j = 0 ∨ b j = 1) :
    0 ≤ ∑ j, (distinctEigMult G j : ℝ) * b j ∧
      ∑ j, (distinctEigMult G j : ℝ) * b j ≤ (Fintype.card V : ℝ) := by
  have hb_bounds : ∀ j, 0 ≤ b j ∧ b j ≤ 1 := fun j ↦ by
    rcases hb j with h0 | h1 <;> constructor <;> linarith
  refine ⟨Finset.sum_nonneg fun j _ ↦ mul_nonneg (Nat.cast_nonneg _) (hb_bounds j).1, ?_⟩
  refine (Finset.sum_le_sum fun j _ ↦
    mul_le_mul_of_nonneg_left (hb_bounds j).2 (Nat.cast_nonneg _)).trans_eq ?_
  simp_rw [mul_one]; exact_mod_cast sum_distinctEigMult G

private lemma card_sub_sum_div_le_card (G : SimpleGraph V) [DecidableRel G.Adj]
    {b : Fin (numDistinctEigenvalues G) → ℝ} (hb : ∀ j, b j = 0 ∨ b j = 1) (m : ℕ) :
    ((Fintype.card V : ℝ) - ∑ j, (distinctEigMult G j : ℝ) * b j) / ((m + 1 : ℕ) : ℝ) ≤
      (Fintype.card V : ℝ) := by
  have hSb := sum_distinctEigMult_mul_le_card G hb
  refine (div_le_div_of_nonneg_left (sub_nonneg.mpr hSb.2) zero_lt_one
    (by exact_mod_cast Nat.succ_pos m)).trans ?_
  rw [div_one]; linarith [hSb.1]

private lemma sum_chi_poly_div {k : ℕ} (a : Fin (k + 1) → ℝ) (M x : ℝ) :
    (∑ i : Fin (k + 1), (a i / M) * x ^ i.1) = (∑ i : Fin (k + 1), a i * x ^ i.1) / M := by
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]

private lemma sum_chi_poly_mul {k : ℕ} (a : Fin (k + 1) → ℝ) (M x : ℝ) :
    (∑ i : Fin (k + 1), (M * a i) * x ^ i.1) = M * (∑ i : Fin (k + 1), a i * x ^ i.1) := by
  simp_rw [mul_assoc, ← Finset.mul_sum]

/-- Every feasible solution `(a, b, c)` of the fixed-$\ell$ MILP for $\ell = r_0 + 1$ with
$M > 0$ lifts to a feasible solution of the unified MILP at parameter $\varepsilon / M$ with the
same objective value. -/
theorem isFeasibleMilpChi2_of_isFeasibleMilpChi1 (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {M ε : ℝ} (hM : 0 < M) (r₀ : Fin (Fintype.card V - 1)) {a : Fin (k + 1) → ℝ}
    {b c : Fin (numDistinctEigenvalues G) → ℝ}
    (h : IsFeasibleMilpChi1 G k M ε (r₀.1 + 1) a b c) :
    let y : Fin (Fintype.card V - 1) → ℝ := fun r ↦ if r = r₀ then 1 else 0
    let t : ℝ := ((Fintype.card V : ℝ) - ∑ j, (distinctEigMult G j : ℝ) * b j) /
      ((r₀.1 + 1 : ℕ) : ℝ)
    IsFeasibleMilpChi2 G k (ε / M) (fun i ↦ a i / M) b c y t ∧
      milpChi2Obj t = milpChi1Obj G (r₀.1 + 1) b := by
  rcases (isFeasibleMilpChi1_def G k M ε (r₀.1 + 1) a b c).mp h with
    ⟨htr, hcon_b, hcon_c1, hcon_c2, hsum_c, hbin⟩
  dsimp only
  have hSb := sum_distinctEigMult_mul_le_card G fun j ↦ (hbin j).1
  have hr₀_pos : (0 : ℝ) < ((r₀.1 + 1 : ℕ) : ℝ) := by positivity
  have ht_le := card_sub_sum_div_le_card G (fun j ↦ (hbin j).1) r₀.1
  refine ⟨(isFeasibleMilpChi2_def G k (ε / M) _ b c _ _).mpr ?_,
    by rw [milpChi2Obj_def, milpChi1Obj_def]⟩
  refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, by simp, ?_,
    ⟨div_nonneg (sub_nonneg.mpr hSb.2) hr₀_pos.le, ht_le⟩, fun r ↦ ?_,
    ⟨hbin, fun r ↦ by split_ifs <;> simp⟩⟩
  · simp_rw [sum_chi_poly_div, mul_div_assoc', ← Finset.sum_div, htr, zero_div]
  · rw [sum_chi_poly_div, show (∑ i, a i * (distinctEig G j) ^ i.1) / M - b j + ε / M =
      ((∑ i, a i * (distinctEig G j) ^ i.1) - M * b j + ε) / M by field_simp [hM.ne']]
    exact div_nonpos_of_nonpos_of_nonneg (hcon_b j) hM.le
  · rw [sum_chi_poly_div, show (∑ i, a i * (distinctEig G j) ^ i.1) / M - c j =
      ((∑ i, a i * (distinctEig G j) ^ i.1) - M * c j) / M by field_simp [hM.ne']]
    exact div_nonpos_of_nonpos_of_nonneg (hcon_c1 j) hM.le
  · rw [sum_chi_poly_div, show (∑ i, a i * (distinctEig G j) ^ i.1) / M + (1 - c j) - ε / M =
      ((∑ i, a i * (distinctEig G j) ^ i.1) + M * (1 - c j) - ε) / M by field_simp [hM.ne']]
    exact div_nonneg (hcon_c2 j) hM.le
  · rw [hsum_c]; symm; rw [Finset.sum_eq_single r₀]
    · simp
    · intro r _ hne; simp [hne]
    · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · by_cases hr : r = r₀
    · subst hr; simp only [↓reduceIte, sub_self, mul_zero, add_zero]
      rw [mul_div_cancel₀ _ hr₀_pos.ne']
    · simp only [hr, ↓reduceIte, sub_zero, mul_one]
      linarith [mul_le_mul_of_nonneg_left ht_le (Nat.cast_nonneg (r.1 + 1)), hSb.2]

/-- Every feasible solution of the unified MILP at $\varepsilon / M$ ($M > 0$) projects to a
feasible solution of the fixed-$\ell$ MILP for the unique selected $\ell = r_0 + 1$ with at least
as large an objective value. -/
theorem exists_isFeasibleMilpChi1_of_isFeasibleMilpChi2 (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {M ε : ℝ} (hM : 0 < M) {a : Fin (k + 1) → ℝ}
    {b c : Fin (numDistinctEigenvalues G) → ℝ} {y : Fin (Fintype.card V - 1) → ℝ} {t : ℝ}
    (h : IsFeasibleMilpChi2 G k (ε / M) a b c y t) :
    ∃ r₀ : Fin (Fintype.card V - 1),
      IsFeasibleMilpChi1 G k M ε (r₀.1 + 1) (fun i ↦ M * a i) b c ∧
        milpChi2Obj t ≤ milpChi1Obj G (r₀.1 + 1) b := by
  rcases (isFeasibleMilpChi2_def G k (ε / M) a b c y t).mp h with
    ⟨htr, hcon_b, hcon_c1, hcon_c2, hsum_y, hsum_c, _, hlin, ⟨hbin_bc, hbin_y⟩⟩
  obtain ⟨r₀, hr₀_one, hr₀_zero⟩ := exists_unique_one_of_sum_eq_one hbin_y hsum_y
  refine ⟨r₀, (isFeasibleMilpChi1_def G k M ε (r₀.1 + 1) _ b c).mpr ?_, ?_⟩
  · refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_, ?_, hbin_bc⟩
    · rw [show (∑ j, (distinctEigMult G j : ℝ) * ∑ i, (M * a i) * (distinctEig G j) ^ i.1) =
          M * ∑ j, (distinctEigMult G j : ℝ) * ∑ i, a i * (distinctEig G j) ^ i.1 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [sum_chi_poly_mul]; ring,
        htr, mul_zero]
    · rw [sum_chi_poly_mul, show M * (∑ i, a i * (distinctEig G j) ^ i.1) - M * b j + ε =
        M * ((∑ i, a i * (distinctEig G j) ^ i.1) - b j + ε / M) by field_simp [hM.ne']]
      exact mul_nonpos_of_nonneg_of_nonpos hM.le (hcon_b j)
    · rw [sum_chi_poly_mul, show M * (∑ i, a i * (distinctEig G j) ^ i.1) - M * c j =
        M * ((∑ i, a i * (distinctEig G j) ^ i.1) - c j) by ring]
      exact mul_nonpos_of_nonneg_of_nonpos hM.le (hcon_c1 j)
    · rw [sum_chi_poly_mul, show M * (∑ i, a i * (distinctEig G j) ^ i.1) + M * (1 - c j) - ε =
        M * ((∑ i, a i * (distinctEig G j) ^ i.1) + (1 - c j) - ε / M) by field_simp [hM.ne']]
      exact mul_nonneg hM.le (hcon_c2 j)
    · rw [hsum_c, Finset.sum_eq_single r₀]
      · rw [hr₀_one, mul_one]
      · intro r _ hne; rw [hr₀_zero r hne, mul_zero]
      · intro hmem; exact (hmem (Finset.mem_univ _)).elim
  · have hlin_r₀ := hlin r₀; rw [hr₀_one, sub_self, mul_zero, add_zero] at hlin_r₀
    have hr₀_pos : (0 : ℝ) < ((r₀.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r₀.1)
    have ht_le : t ≤ ((Fintype.card V : ℝ) - ∑ j, (distinctEigMult G j : ℝ) * b j) /
      ((r₀.1 + 1 : ℕ) : ℝ) := (le_div_iff₀ hr₀_pos).mpr (by linarith)
    rw [milpChi2Obj_def, milpChi1Obj_def]; linarith

/-- Equivalence between the unified MILP and the fixed-$\ell$ MILP family: for any $M > 0$,
`G.milpChi2Opt k (ε / M)` equals the supremum over `r : Fin (Fintype.card V - 1)` of
`G.milpChi1Opt k M ε (r.1 + 1)`. -/
theorem milpChi2Opt_eq_sup_milpChi1Opt (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    {M : ℝ} (hM : 0 < M) (ε : ℝ) :
    milpChi2Opt G k (ε / M) =
      Finset.univ.sup (fun r : Fin (Fintype.card V - 1) ↦ milpChi1Opt G k M ε (r.1 + 1)) := by
  let U : WithBot ℝ :=
    Finset.univ.sup (fun r : Fin (Fintype.card V - 1) ↦ milpChi1Opt G k M ε (r.1 + 1))
  refine le_antisymm ?_ (Finset.sup_le fun r _ ↦ ?_)
  · by_cases hbot : milpChi2Opt G k (ε / M) = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨a, b, c, y, t, hfeas⟩ :
          ∃ a b c y t, IsFeasibleMilpChi2 G k (ε / M) a b c y t := by
        by_contra hno; exact hbot ((milpChi2Opt_eq_bot_iff G k (ε / M)).mpr hno)
      have hne : ({x : ℝ | ∃ a b c y t,
            IsFeasibleMilpChi2 G k (ε / M) a b c y t ∧ milpChi2Obj t = x}).Nonempty :=
        ⟨milpChi2Obj t, a, b, c, y, t, hfeas, rfl⟩
      have hmem_le : ∀ x ∈ {x : ℝ | ∃ a b c y t,
          IsFeasibleMilpChi2 G k (ε / M) a b c y t ∧ milpChi2Obj t = x}, (x : WithBot ℝ) ≤ U := by
        rintro x ⟨a', b', c', y', t', hf', rfl⟩
        obtain ⟨r₀, hchi1, hle⟩ := exists_isFeasibleMilpChi1_of_isFeasibleMilpChi2 G hM hf'
        exact (WithBot.coe_le_coe.mpr hle).trans ((le_milpChi1Opt_of_isFeasible G hchi1).trans
          (Finset.le_sup (f := fun r : Fin (Fintype.card V - 1) ↦
            milpChi1Opt G k M ε (r.1 + 1)) (Finset.mem_univ r₀)))
      obtain ⟨x₀, hx₀⟩ := id hne
      have hU_ne : U ≠ ⊥ := fun hU ↦
        WithBot.coe_ne_bot (le_bot_iff.mp (hU ▸ hmem_le x₀ hx₀))
      obtain ⟨u, hu⟩ := WithBot.ne_bot_iff_exists.mp hU_ne
      rw [milpChi2Opt_def]; split_ifs
      change ((sSup _ : ℝ) : WithBot ℝ) ≤ U
      rw [← hu, WithBot.coe_le_coe]
      exact csSup_le hne fun x hx ↦ WithBot.coe_le_coe.mp (hu.symm ▸ hmem_le x hx)
  · by_cases hbot : milpChi1Opt G k M ε (r.1 + 1) = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨a, b, c, hfeas, hobj⟩ := exists_isFeasibleMilpChi1_eq_milpChi1Opt G hbot
      obtain ⟨hchi2, hobj_eq⟩ := isFeasibleMilpChi2_of_isFeasibleMilpChi1 G hM r hfeas
      rw [← hobj, ← hobj_eq]; exact le_milpChi2Opt_of_isFeasible G hchi2

/-- Specialization of `milpChi2Opt_eq_sup_milpChi1Opt` to $M = 1$. -/
theorem milpChi2Opt_eq_sup_milpChi1Opt_one (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (ε : ℝ) :
    milpChi2Opt G k ε =
      Finset.univ.sup (fun r : Fin (Fintype.card V - 1) ↦ milpChi1Opt G k 1 ε (r.1 + 1)) := by
  simpa using milpChi2Opt_eq_sup_milpChi1Opt G k one_pos ε

/-- Whenever `G.milpChi2Opt k ε ≠ ⊥`, the supremum is attained by a feasible solution
`(a, b, c, y, t)`. -/
theorem exists_isFeasibleMilpChi2_eq_milpChi2Opt (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {ε : ℝ} (hne : milpChi2Opt G k ε ≠ ⊥) :
    ∃ a b c y t, IsFeasibleMilpChi2 G k ε a b c y t ∧
      (milpChi2Obj t : WithBot ℝ) = milpChi2Opt G k ε := by
  rw [milpChi2Opt_eq_sup_milpChi1Opt_one G k ε] at hne
  let f : Fin (Fintype.card V - 1) → WithBot ℝ := fun r ↦ milpChi1Opt G k 1 ε (r.1 + 1)
  have hne_fin : (Finset.univ : Finset (Fin (Fintype.card V - 1))).Nonempty := by
    by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno
    exact hne (by rw [hno, Finset.sup_empty])
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_mem_eq_sup' hne_fin f
  have hsup_eq : Finset.univ.sup f = f r₀ := by
    rw [← hr₀]
    exact le_antisymm (Finset.sup_le fun r _ ↦ Finset.le_sup' f (Finset.mem_univ r))
      (Finset.sup'_le hne_fin f fun r _ ↦ Finset.le_sup (Finset.mem_univ r))
  have hr₀_ne : milpChi1Opt G k 1 ε (r₀.1 + 1) ≠ ⊥ := by
    change f r₀ ≠ ⊥; rwa [← hsup_eq]
  obtain ⟨a, b, c, hfeas, hobj⟩ := exists_isFeasibleMilpChi1_eq_milpChi1Opt G hr₀_ne
  obtain ⟨hchi2, hobj_eq⟩ := isFeasibleMilpChi2_of_isFeasibleMilpChi1 G one_pos r₀ hfeas
  refine ⟨a, b, c, fun r ↦ if r = r₀ then 1 else 0,
    ((Fintype.card V : ℝ) - ∑ j, (distinctEigMult G j : ℝ) * b j) / ((r₀.1 + 1 : ℕ) : ℝ),
    by simpa only [div_one] using hchi2, ?_⟩
  rw [hobj_eq, hobj]; change (f r₀ : WithBot ℝ) = _; rw [← hsup_eq,
    ← milpChi2Opt_eq_sup_milpChi1Opt_one G k ε]

/-- For a nonempty $k$-partially walk-regular graph with $0 < \varepsilon$, the unified MILP
optimum bounds $\chi_k(G)$ from below. -/
theorem milpChi2Opt_le_distChromaticNum [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {ε : ℝ} (hε : 0 < ε) (hG : G.IsPartiallyWalkRegular k) :
    milpChi2Opt G k ε ≤ (((G.distChromaticNum k).toNat : ℝ) : WithBot ℝ) := by
  rw [milpChi2Opt_eq_sup_milpChi1Opt_one G k ε]
  exact Finset.sup_le fun r _ ↦ milpChi1Opt_le_distChromaticNum G 1 (Nat.succ_pos r.1) hε hG

/-- The explicit upper bound $t \le |V|$ is implied by the selector, binary, and linearization
constraints of the unified MILP even without $0 \le t \le |V|$. -/
theorem t_le_card_of_milpChi2_constraints (G : SimpleGraph V) [DecidableRel G.Adj]
    {b : Fin (numDistinctEigenvalues G) → ℝ} {y : Fin (Fintype.card V - 1) → ℝ} {t : ℝ}
    (hb : ∀ j : Fin (numDistinctEigenvalues G), b j = 0 ∨ b j = 1)
    (hy_bin : ∀ r : Fin (Fintype.card V - 1), y r = 0 ∨ y r = 1)
    (hy_sum : ∑ r : Fin (Fintype.card V - 1), y r = 1)
    (hlin : ∀ r : Fin (Fintype.card V - 1),
      ((r.1 + 1 : ℕ) : ℝ) * t ≤ (Fintype.card V : ℝ) -
        ∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * b j +
        ((r.1 + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (1 - y r)) :
    t ≤ (Fintype.card V : ℝ) := by
  obtain ⟨r₀, hr₀_one, _⟩ := exists_unique_one_of_sum_eq_one hy_bin hy_sum
  have hlin_r₀ := hlin r₀; rw [hr₀_one, sub_self, mul_zero, add_zero] at hlin_r₀
  have hr₀_pos : (0 : ℝ) < ((r₀.1 + 1 : ℕ) : ℝ) := by positivity
  exact ((le_div_iff₀ hr₀_pos).mpr (by linarith)).trans (card_sub_sum_div_le_card G hb r₀.1)

/-- Dropping $t \le |V|$ (while retaining $0 \le t$) yields an equivalent feasibility predicate
for the unified MILP. -/
theorem isFeasibleMilpChi2_iff_drop_le_card (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (ε : ℝ) (a : Fin (k + 1) → ℝ) (b c : Fin (numDistinctEigenvalues G) → ℝ)
    (y : Fin (Fintype.card V - 1) → ℝ) (t : ℝ) :
    IsFeasibleMilpChi2 G k ε a b c y t ↔
      (∑ j, (distinctEigMult G j : ℝ) * (∑ i, a i * (distinctEig G j) ^ i.1) = 0) ∧
        (∀ j, (∑ i, a i * (distinctEig G j) ^ i.1) - b j + ε ≤ 0) ∧
        (∀ j, (∑ i, a i * (distinctEig G j) ^ i.1) - c j ≤ 0) ∧
        (∀ j, 0 ≤ (∑ i, a i * (distinctEig G j) ^ i.1) + (1 - c j) - ε) ∧
        (∑ r, y r = 1) ∧
        (∑ j, (distinctEigMult G j : ℝ) * c j = ∑ r, ((r.1 + 1 : ℕ) : ℝ) * y r) ∧
        (0 ≤ t) ∧
        (∀ r, ((r.1 + 1 : ℕ) : ℝ) * t ≤ (Fintype.card V : ℝ) -
          ∑ j, (distinctEigMult G j : ℝ) * b j +
          ((r.1 + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (1 - y r)) ∧
        ((∀ j, (b j = 0 ∨ b j = 1) ∧ (c j = 0 ∨ c j = 1)) ∧ (∀ r, y r = 0 ∨ y r = 1)) := by
  rw [isFeasibleMilpChi2_def]
  exact ⟨fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7.1, h8, h9⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ ↦ ⟨h1, h2, h3, h4, h5, h6,
      ⟨h7, t_le_card_of_milpChi2_constraints G (fun j ↦ (h9.1 j).1) h9.2 h5 h8⟩, h8, h9⟩⟩

/-- Dropping both bounds $0 \le t \le |V|$ from `IsFeasibleMilpChi2` preserves both feasibility
nonemptiness and the supremum objective value `G.milpChi2Opt k ε`. -/
theorem milpChi2_without_bounds_opt_eq (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) (ε : ℝ) :
    let S : Set ℝ :=
      {x : ℝ | ∃ (a : Fin (k + 1) → ℝ) (b c : Fin (numDistinctEigenvalues G) → ℝ)
        (y : Fin (Fintype.card V - 1) → ℝ) (t : ℝ),
        (∑ j, (distinctEigMult G j : ℝ) * (∑ i, a i * (distinctEig G j) ^ i.1) = 0) ∧
          (∀ j, (∑ i, a i * (distinctEig G j) ^ i.1) - b j + ε ≤ 0) ∧
          (∀ j, (∑ i, a i * (distinctEig G j) ^ i.1) - c j ≤ 0) ∧
          (∀ j, 0 ≤ (∑ i, a i * (distinctEig G j) ^ i.1) + (1 - c j) - ε) ∧
          (∑ r, y r = 1) ∧
          (∑ j, (distinctEigMult G j : ℝ) * c j = ∑ r, ((r.1 + 1 : ℕ) : ℝ) * y r) ∧
          (∀ r, ((r.1 + 1 : ℕ) : ℝ) * t ≤ (Fintype.card V : ℝ) -
            ∑ j, (distinctEigMult G j : ℝ) * b j +
            ((r.1 + 1 : ℕ) : ℝ) * (Fintype.card V : ℝ) * (1 - y r)) ∧
          ((∀ j, (b j = 0 ∨ b j = 1) ∧ (c j = 0 ∨ c j = 1)) ∧ (∀ r, y r = 0 ∨ y r = 1)) ∧
          milpChi2Obj t = x}
    (S.Nonempty ↔ milpChi2Opt G k ε ≠ ⊥) ∧
      (S.Nonempty → ((sSup S : ℝ) : WithBot ℝ) = milpChi2Opt G k ε) := by
  intro S
  have hmem_le : ∀ x ∈ S, (x : WithBot ℝ) ≤ milpChi2Opt G k ε := by
    rintro x ⟨a, b, c, y, t, h1, h2, h3, h4, h5, h6, h8, h9, rfl⟩
    obtain ⟨r₀, hr₀_one, hr₀_zero⟩ := exists_unique_one_of_sum_eq_one h9.2 h5
    have hchi1 : IsFeasibleMilpChi1 G k 1 ε (r₀.1 + 1) a b c := by
      rw [isFeasibleMilpChi1_def]
      refine ⟨h1, by simpa using h2, by simpa using h3, by simpa using h4, ?_, h9.1⟩
      rw [h6, Finset.sum_eq_single r₀]
      · rw [hr₀_one, mul_one]
      · intro r _ hne; rw [hr₀_zero r hne, mul_zero]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    obtain ⟨hchi2, hobj_eq⟩ := isFeasibleMilpChi2_of_isFeasibleMilpChi1 G one_pos r₀ hchi1
    let y₀ : Fin (Fintype.card V - 1) → ℝ := fun r ↦ if r = r₀ then 1 else 0
    let t₀ : ℝ := ((Fintype.card V : ℝ) -
        ∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * b j) /
      ((r₀.1 + 1 : ℕ) : ℝ)
    have hchi2' : IsFeasibleMilpChi2 G k ε a b c y₀ t₀ := by simpa only [div_one] using hchi2
    have hlin_r₀ := h8 r₀; rw [hr₀_one, sub_self, mul_zero, add_zero] at hlin_r₀
    have hr₀_pos : (0 : ℝ) < ((r₀.1 + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos r₀.1)
    have ht_le : milpChi2Obj t ≤ milpChi1Obj G (r₀.1 + 1) b := by
      have hdiv : t ≤ ((Fintype.card V : ℝ) -
          ∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * b j) /
          ((r₀.1 + 1 : ℕ) : ℝ) := (le_div_iff₀ hr₀_pos).mpr (by linarith)
      rw [milpChi2Obj_def, milpChi1Obj_def]; linarith
    exact (WithBot.coe_le_coe.mpr (ht_le.trans_eq hobj_eq.symm)).trans
      (le_milpChi2Opt_of_isFeasible G hchi2')
  have hsub : ∀ x : ℝ,
      (∃ a b c y t, IsFeasibleMilpChi2 G k ε a b c y t ∧ milpChi2Obj t = x) → x ∈ S := by
    rintro x ⟨a, b, c, y, t, hfeas, rfl⟩
    rcases (isFeasibleMilpChi2_def G k ε a b c y t).mp hfeas with
      ⟨h1, h2, h3, h4, h5, h6, _, h8, h9⟩
    exact ⟨a, b, c, y, t, h1, h2, h3, h4, h5, h6, h8, h9, rfl⟩
  have hiff : S.Nonempty ↔ milpChi2Opt G k ε ≠ ⊥ := by
    refine ⟨fun ⟨x, hx⟩ hbot ↦ WithBot.coe_ne_bot (le_bot_iff.mp (hbot ▸ hmem_le x hx)),
      fun hne ↦ ?_⟩
    obtain ⟨a, b, c, y, t, hfeas, _⟩ := exists_isFeasibleMilpChi2_eq_milpChi2Opt G hne
    exact ⟨milpChi2Obj t, hsub _ ⟨a, b, c, y, t, hfeas, rfl⟩⟩
  refine ⟨hiff, fun hne ↦ ?_⟩
  have hne_opt : milpChi2Opt G k ε ≠ ⊥ := hiff.mp hne
  obtain ⟨a, b, c, y, t, hfeas, hobj⟩ := exists_isFeasibleMilpChi2_eq_milpChi2Opt G hne_opt
  obtain ⟨u, hu⟩ := WithBot.ne_bot_iff_exists.mp hne_opt
  have hle_u : ∀ x ∈ S, x ≤ u := fun x hx ↦ by
    have hx_le := hmem_le x hx; rw [← hu, WithBot.coe_le_coe] at hx_le; exact hx_le
  refine le_antisymm ?_ ?_
  · rw [← hu, WithBot.coe_le_coe]; exact csSup_le hne hle_u
  · rw [← hobj, WithBot.coe_le_coe]
    exact le_csSup ⟨u, hle_u⟩ (hsub _ ⟨a, b, c, y, t, hfeas, rfl⟩)

/-- Every feasible solution of the fixed-$\ell$ MILP for $\chi_k(G)$ with $1 \le \ell$ and
$0 < \varepsilon$ bounds $\nu_k(G)$ from below. -/
theorem milpChi1Obj_le_chiInertiaPolyOpt_of_isFeasible (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} {M ε : ℝ} {l : ℕ} (hl : 1 ≤ l) (hε : 0 < ε)
    {a : Fin (k + 1) → ℝ} {b c : Fin (numDistinctEigenvalues G) → ℝ}
    (h : IsFeasibleMilpChi1 G k M ε l a b c) :
    (milpChi1Obj G l b : WithBot ℝ) ≤ chiInertiaPolyOpt G k := by
  rcases (isFeasibleMilpChi1_def G k M ε l a b c).mp h with ⟨htr, hb1, hc1, hc2, hsum_c, hbin⟩
  let p : ℝ[X] := coeffPoly a
  have hp_sum : ∑ i : Fin (Fintype.card V), p.eval (G.adjEigenvalues i) = 0 := by
    rw [sum_eval_adjEigenvalues_eq_sum_distinctEig G p]; simpa [p, eval_coeffPoly] using htr
  have hc_pos : ∀ j, c j = 1 ↔ 0 < p.eval (distinctEig G j) := fun j ↦ by
    have h1 := hc1 j; have h2 := hc2 j; rw [← eval_coeffPoly a (distinctEig G j)] at h1 h2
    rcases (hbin j).2 with hc0 | hc1'
    · exact ⟨fun h ↦ by exfalso; linarith,
        fun hp ↦ by exfalso; rw [hc0, mul_zero, sub_zero] at h1; linarith⟩
    · exact ⟨fun _ ↦ by rw [hc1', sub_self, mul_zero, add_zero] at h2; linarith, fun _ ↦ hc1'⟩
  have hl_eq : (l : ℝ) = (#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} : ℝ) := by
    rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ 0 < x),
      Nat.cast_sum, Finset.sum_filter, ← hsum_c]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hp : 0 < p.eval (distinctEig G j)
    · simp [hp, (hc_pos j).mpr hp]
    · simp [hp, ((hbin j).2).resolve_right fun h1 ↦ hp ((hc_pos j).mp h1)]
  have hpos_card : 0 < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} :=
    Nat.cast_pos.mp (hl_eq ▸ Nat.cast_pos.mpr hl)
  have hnum_le : (Fintype.card V : ℝ) -
      ∑ j : Fin (numDistinctEigenvalues G), (distinctEigMult G j : ℝ) * b j ≤
      (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) := by
    have hcard : (Fintype.card V : ℝ) = ∑ j, (distinctEigMult G j : ℝ) := by
      exact_mod_cast (sum_distinctEigMult G).symm
    rw [hcard, ← Finset.sum_sub_distrib,
      card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ x < 0),
      Nat.cast_sum, Finset.sum_filter]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases (hbin j).1 with hb0 | hb1'
    · have hcon := hb1 j
      rw [← eval_coeffPoly a (distinctEig G j), hb0, mul_zero, sub_zero] at hcon
      simp [hb0, show p.eval (distinctEig G j) < 0 by linarith]
    · rw [hb1', mul_one, sub_self]; split_ifs <;> positivity
  have hpos_r : (0 : ℝ) < #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} :=
    Nat.cast_pos.mpr hpos_card
  have hdiv : milpChi1Obj G l b ≤ 1 + (#{i | p.eval (G.adjEigenvalues i) < 0} : ℝ) /
      (#{i | 0 < p.eval (G.adjEigenvalues i)} : ℝ) := by rw [milpChi1Obj_def, ← hl_eq]; gcongr
  exact (WithBot.coe_le_coe.mpr hdiv).trans
    (le_chiInertiaPolyOpt G (coeffPoly_natDegree_le a) hp_sum hpos_card)

/-- Equivalence between the fixed-$\ell$ MILP family and $\nu_k(G)$: for every $M > 0$, there
exists $\varepsilon_0 > 0$ such that the supremum over $r : \mathrm{Fin}\,(|V| - 1)$ of
`milpChi1Opt G k M ε (r.1 + 1)` equals `chiInertiaPolyOpt G k` for
$\varepsilon \in (0, \varepsilon_0)$. -/
theorem exists_eps_milpChi1Opt_eq_chiInertiaPolyOpt (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) {M : ℝ} (hM : 0 < M) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀,
      Finset.univ.sup (fun r : Fin (Fintype.card V - 1) ↦ milpChi1Opt G k M ε (r.1 + 1)) =
        chiInertiaPolyOpt G k := by
  have hle_opt : ∀ ε > 0,
      Finset.univ.sup (fun r : Fin (Fintype.card V - 1) ↦ milpChi1Opt G k M ε (r.1 + 1)) ≤
        chiInertiaPolyOpt G k := fun ε hε ↦ Finset.sup_le fun r _ ↦ by
    by_cases hbot : milpChi1Opt G k M ε (r.1 + 1) = ⊥
    · rw [hbot]; exact bot_le
    · obtain ⟨a, b, c, habc, hobj⟩ := exists_isFeasibleMilpChi1_eq_milpChi1Opt G hbot
      rw [← hobj]
      exact milpChi1Obj_le_chiInertiaPolyOpt_of_isFeasible G (Nat.succ_pos r.1) hε habc
  by_cases hbot : chiInertiaPolyOpt G k = ⊥
  · exact ⟨1, one_pos, fun ε hε ↦ le_antisymm (hle_opt ε hε.1) (hbot ▸ bot_le)⟩
  · obtain ⟨p, hp_deg, hp_sum, hp_pos, hp_eq⟩ := exists_poly_eq_chiInertiaPolyOpt G hbot
    have hp_neg : 0 < #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} := by
      by_contra hz; rw [Nat.not_lt, Nat.le_zero, Finset.card_eq_zero] at hz
      have hnn : ∀ i, 0 ≤ p.eval (G.adjEigenvalues i) := fun i ↦ by
        by_contra hlt; push Not at hlt
        exact Finset.notMem_empty i (hz ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hlt⟩)
      obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp hp_pos
      exact (Finset.mem_filter.mp hi₀).2.ne'
        ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hnn i).mp hp_sum i₀ (Finset.mem_univ i₀))
    have hdisj : Disjoint
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ 0 < p.eval (G.adjEigenvalues i))
        (Finset.univ.filter fun i : Fin (Fintype.card V) ↦ p.eval (G.adjEigenvalues i) < 0) :=
      Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ lt_asymm h1 h2
    have hsum_le : #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} +
        #{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} ≤ Fintype.card V := by
      rw [← Finset.card_union_of_disjoint hdisj]; exact (Finset.card_le_univ _).trans_eq (by simp)
    let r₀ : Fin (Fintype.card V - 1) :=
      ⟨#{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} - 1, by omega⟩
    have hr₀ : r₀.1 + 1 = #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} := by
      change #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} - 1 + 1 = _; omega
    let S : ℝ := 1 + ∑ j : Fin (numDistinctEigenvalues G), |p.eval (distinctEig G j)|
    have hS : 0 < S := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    let t : ℝ := M / (2 * S)
    have ht : 0 < t := div_pos hM (by linarith)
    have hq_bd : ∀ j, |t * p.eval (distinctEig G j)| ≤ M / 2 := fun j ↦ by
      have hj : |p.eval (distinctEig G j)| ≤ S := le_add_of_nonneg_of_le zero_le_one
        (Finset.single_le_sum (f := fun j' ↦ |p.eval (distinctEig G j')|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ j))
      rw [abs_mul, abs_of_pos ht]
      calc t * |p.eval (distinctEig G j)| ≤ t * S := mul_le_mul_of_nonneg_left hj ht.le
        _ = M / 2 := by dsimp only [t]; field_simp [hS.ne']
    let nzIdx := Finset.univ.filter fun j : Fin (numDistinctEigenvalues G) ↦
      p.eval (distinctEig G j) ≠ 0
    have hnz : nzIdx.Nonempty := by
      by_contra hnone; rw [Finset.not_nonempty_iff_eq_empty] at hnone
      have hp0 : #{i : Fin (Fintype.card V) | 0 < p.eval (G.adjEigenvalues i)} = 0 := by
        rw [card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ 0 < x),
          Finset.sum_filter]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 : p.eval (distinctEig G j) = 0 := by
          by_contra hne0
          exact Finset.notMem_empty j (hnone ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne0⟩)
        simp [h0]
      omega
    let ε₀ : ℝ := min (M / 2) (nzIdx.inf' hnz fun j ↦ t * |p.eval (distinctEig G j)|)
    refine ⟨ε₀, lt_min (by linarith) ((Finset.lt_inf'_iff hnz).mpr fun j hj ↦
      mul_pos ht (abs_pos.mpr (Finset.mem_filter.mp hj).2)),
      fun ε hε ↦ le_antisymm (hle_opt ε hε.1) ?_⟩
    obtain ⟨a, ha⟩ := exists_coeffPoly_eq_of_natDegree_le
      ((Polynomial.natDegree_C_mul_le t p).trans hp_deg)
    let b : Fin (numDistinctEigenvalues G) → ℝ :=
      fun j ↦ if 0 ≤ p.eval (distinctEig G j) then 1 else 0
    let c : Fin (numDistinctEigenvalues G) → ℝ :=
      fun j ↦ if 0 < p.eval (distinctEig G j) then 1 else 0
    have hq : ∀ x, (coeffPoly a).eval x = t * p.eval x := fun x ↦ by simp [ha]
    have hεM : ε < M / 2 := hε.2.trans_le (min_le_left _ _)
    have hε_nz : ∀ j, p.eval (distinctEig G j) ≠ 0 → ε < |t * p.eval (distinctEig G j)| :=
      fun j hj ↦ by
        have h1 := hε.2.trans_le ((min_le_right _ _).trans
          (Finset.inf'_le _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)))
        rwa [abs_mul, abs_of_pos ht]
    have hfeas : IsFeasibleMilpChi1 G k M ε (r₀.1 + 1) a b c := by
      refine (isFeasibleMilpChi1_def G k M ε (r₀.1 + 1) a b c).mpr ⟨?_, fun j ↦ ?_, fun j ↦ ?_,
        fun j ↦ ?_, ?_, fun j ↦ ⟨by dsimp [b]; split_ifs <;> simp,
          by dsimp [c]; split_ifs <;> simp⟩⟩
      · have hs : ∑ j, (distinctEigMult G j : ℝ) * (coeffPoly a).eval (distinctEig G j) = 0 := by
          rw [← sum_eval_adjEigenvalues_eq_sum_distinctEig G (coeffPoly a)]
          simp_rw [hq, ← Finset.mul_sum, hp_sum, mul_zero]
        simpa [eval_coeffPoly] using hs
      · rw [← eval_coeffPoly a (distinctEig G j), hq]; have hbd := (abs_le.mp (hq_bd j)).2
        by_cases hj : 0 ≤ p.eval (distinctEig G j)
        · simp only [b, hj, ↓reduceIte, mul_one]; linarith
        · have hne := (not_le.mp hj).ne; have hz := hε_nz j hne
          rw [abs_of_neg (mul_neg_of_pos_of_neg ht (not_le.mp hj))] at hz
          simp only [b, hj, ↓reduceIte, mul_zero, sub_zero]; linarith
      · rw [← eval_coeffPoly a (distinctEig G j), hq]; have hbd := (abs_le.mp (hq_bd j)).2
        by_cases hj : 0 < p.eval (distinctEig G j)
        · simp only [c, hj, ↓reduceIte, mul_one]; linarith
        · simp only [c, hj, ↓reduceIte, mul_zero, sub_zero]
          exact mul_nonpos_of_nonneg_of_nonpos ht.le (not_lt.mp hj)
      · rw [← eval_coeffPoly a (distinctEig G j), hq]; have hbd := (abs_le.mp (hq_bd j)).1
        by_cases hj : 0 < p.eval (distinctEig G j)
        · have hz := hε_nz j hj.ne'; rw [abs_of_pos (mul_pos ht hj)] at hz
          simp only [c, hj, ↓reduceIte, sub_self, mul_zero, add_zero]; linarith
        · simp only [c, hj, ↓reduceIte, sub_zero, mul_one]; linarith
      · rw [hr₀, card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ 0 < x),
          Finset.sum_filter, Nat.cast_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases hj : 0 < p.eval (distinctEig G j) <;> simp [c, hj]
    have hb_sum : (Fintype.card V : ℝ) - ∑ j, (distinctEigMult G j : ℝ) * b j =
        (#{i : Fin (Fintype.card V) | p.eval (G.adjEigenvalues i) < 0} : ℝ) := by
      have hcard : (Fintype.card V : ℝ) = ∑ j, (distinctEigMult G j : ℝ) := by
        exact_mod_cast (sum_distinctEigMult G).symm
      rw [hcard, ← Finset.sum_sub_distrib,
        card_adjEigenvalues_eval_filter_eq_sum_distinctEig G p (fun x ↦ x < 0),
        Finset.sum_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rcases lt_trichotomy (p.eval (distinctEig G j)) 0 with h | h | h
      · simp [b, h, h.not_ge]
      · simp [b, h]
      · simp [b, h.le, h.not_gt]
    have hobj_eq : (milpChi1Obj G (r₀.1 + 1) b : WithBot ℝ) = chiInertiaPolyOpt G k := by
      rw [← hp_eq, WithBot.coe_eq_coe, milpChi1Obj_def, hb_sum, hr₀]
    exact hobj_eq.symm.le.trans ((le_milpChi1Opt_of_isFeasible G hfeas).trans
      (Finset.le_sup (f := fun r : Fin (Fintype.card V - 1) ↦ milpChi1Opt G k M ε (r.1 + 1))
        (Finset.mem_univ r₀)))

/-- Equivalence between the unified MILP and $\nu_k(G)$: there exists $\varepsilon_0 > 0$ such
that `milpChi2Opt G k ε = chiInertiaPolyOpt G k` for all $\varepsilon \in (0, \varepsilon_0)$. -/
theorem exists_eps_milpChi2Opt_eq_chiInertiaPolyOpt (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) :
    ∃ ε₀ > 0, ∀ ε ∈ Set.Ioo 0 ε₀, milpChi2Opt G k ε = chiInertiaPolyOpt G k := by
  obtain ⟨ε₀, hε₀, heq⟩ := exists_eps_milpChi1Opt_eq_chiInertiaPolyOpt G k one_pos
  exact ⟨ε₀, hε₀, fun ε hε ↦ (milpChi2Opt_eq_sup_milpChi1Opt_one G k ε).trans (heq ε hε)⟩

end UnifiedMilpChi2

/-! ### 4. Concrete `[Nontrivial]` Witnesses (`P_3`, `K_3`, `C_4`) -/

section Witnesses

private lemma distinctEigenvaluesList_eq_of_roots {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {r : Multiset ℝ} {l : List ℝ}
    (hr : G.spectrumMultiset = r) (hl_pair : l.Pairwise (· > ·))
    (hl_mem : ∀ θ : ℝ, θ ∈ l ↔ θ ∈ r) :
    distinctEigenvaluesList G = l := by
  have hl_nodup : l.Nodup := (hl_pair.imp (fun {a b} hab ↦ ne_of_gt hab)).nodup
  have hm_eq : (distinctEigenvaluesList G : Multiset ℝ) = (l : Multiset ℝ) := by
    rw [Multiset.Nodup.ext (Multiset.coe_nodup.mpr (distinctEigenvaluesList_nodup G))
      (Multiset.coe_nodup.mpr hl_nodup)]
    intro θ
    rw [Multiset.mem_coe, Multiset.mem_coe, mem_distinctEigenvaluesList_iff G, hr, hl_mem]
  exact (Multiset.coe_eq_coe.mp hm_eq).eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ (asymm h1 h2).elim)
    (distinctEigenvaluesList_pairwise_gt G) hl_pair

private lemma sum_numDistinct_cast {V M : Type*} [Fintype V] [DecidableEq V] [AddCommMonoid M]
    (G : SimpleGraph V) [DecidableRel G.Adj] {n : ℕ} (hn : numDistinctEigenvalues G = n)
    (g : Fin (numDistinctEigenvalues G) → M) :
    ∑ j : Fin (numDistinctEigenvalues G), g j = ∑ j : Fin n, g ((finCongr hn).symm j) :=
  (Fintype.sum_equiv (finCongr hn).symm _ _ fun _ ↦ rfl).symm

private lemma sum_fin_card_sub_one {W M : Type*} [Fintype W] [AddCommMonoid M]
    {n : ℕ} (hn : Fintype.card W - 1 = n) (g : Fin (Fintype.card W - 1) → M) :
    ∑ r : Fin (Fintype.card W - 1), g r = ∑ r : Fin n, g ((finCongr hn).symm r) :=
  (Fintype.sum_equiv (finCongr hn).symm _ _ fun _ ↦ rfl).symm

private lemma sum_fin_two_eval (a : Fin 2 → ℝ) (x : ℝ) :
    ∑ i : Fin 2, a i * x ^ i.1 = a 0 + a 1 * x := by
  rw [Fin.sum_univ_two]; simp

private lemma sum_fin_three_eval (a : Fin 3 → ℝ) (x : ℝ) :
    ∑ i : Fin 3, a i * x ^ i.1 = a 0 + a 1 * x + a 2 * x ^ 2 := by
  rw [Fin.sum_univ_three]; simp

private lemma sum_fin_two_diag {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (a : Fin 2 → ℝ) (v : W) :
    ∑ i : Fin 2, a i * ((G.adjMatrix ℝ) ^ i.1) v v = a 0 := by
  rw [Fin.sum_univ_two]; simp

private lemma sum_fin_three_diag {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W)
    [DecidableRel G.Adj] (a : Fin 3 → ℝ) (v : W) :
    ∑ i : Fin 3, a i * ((G.adjMatrix ℝ) ^ i.1) v v = a 0 + (G.degree v : ℝ) * a 2 := by
  rw [Fin.sum_univ_three]
  simp only [Fin.val_zero, Fin.val_one, pow_one, Fin.val_two, G.adjMatrix_pow_zero_apply_self v,
    G.adjMatrix_apply_self v, G.adjMatrix_sq_apply_self v]
  ring

private lemma spectrumMultiset_pathGraph_three :
    (pathGraph 3).spectrumMultiset = ({Real.sqrt 2, 0, -Real.sqrt 2} : Multiset ℝ) := by
  have hsig : (pathGraph 3).signedAdjCharpoly ℝ = -Polynomial.X ^ 3 + 2 * Polynomial.X := by
    simpa [signedAdjCharpoly_pathGraph_three] using
      ((pathGraph 3).signedAdjCharpoly_map (Int.castRingHom ℝ)).symm
  have hsq : Polynomial.C (Real.sqrt 2) ^ 2 = (2 : ℝ[X]) := by
    rw [← Polynomial.C_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Polynomial.C_ofNat]
  have hchar : ((pathGraph 3).adjMatrix ℝ).charpoly =
      (Polynomial.X - Polynomial.C (Real.sqrt 2)) * Polynomial.X *
        (Polynomial.X - Polynomial.C (-Real.sqrt 2)) := by
    rw [(pathGraph 3).charpoly_adjMatrix_eq_neg_one_pow_mul_signedAdjCharpoly ℝ, hsig,
      Fintype.card_fin]
    have h1 : (-1 : ℝ[X]) ^ 3 * (-Polynomial.X ^ 3 + 2 * Polynomial.X) =
        Polynomial.X * (Polynomial.X ^ 2 - Polynomial.C (Real.sqrt 2) ^ 2) := by rw [hsq]; ring
    rw [h1]; simp only [Polynomial.C_neg]; ring
  rw [spectrumMultiset_def, hchar, Polynomial.roots_mul, Polynomial.roots_mul,
    Polynomial.roots_X_sub_C, Polynomial.roots_X, Polynomial.roots_X_sub_C]
  · simp only [Multiset.insert_eq_cons]; abel
  · exact mul_ne_zero (Polynomial.X_sub_C_ne_zero _) Polynomial.X_ne_zero
  · exact mul_ne_zero (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) Polynomial.X_ne_zero)
      (Polynomial.X_sub_C_ne_zero _)

/-- The strictly decreasing list of distinct eigenvalues of $P_3$ is
`[Real.sqrt 2, 0, -Real.sqrt 2]`. -/
theorem distinctEigenvaluesList_pathGraph_three :
    distinctEigenvaluesList (pathGraph 3) = [Real.sqrt 2, 0, -Real.sqrt 2] := by
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hpair : ([Real.sqrt 2, 0, -Real.sqrt 2] : List ℝ).Pairwise (· > ·) := by
    simp [List.pairwise_cons, hpos]
  refine distinctEigenvaluesList_eq_of_roots (pathGraph 3)
    spectrumMultiset_pathGraph_three hpair fun θ ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false, Multiset.insert_eq_cons,
    Multiset.mem_cons, Multiset.mem_singleton]

/-- Number of distinct eigenvalues of $P_3$: `3`. -/
@[simp]
theorem numDistinctEigenvalues_pathGraph_three :
    numDistinctEigenvalues (pathGraph 3) = 3 := by
  rw [numDistinctEigenvalues_def, distinctEigenvaluesList_pathGraph_three]; rfl

/-- Exact distinct eigenvalues of $P_3$: $\theta_0 = \sqrt{2}$, $\theta_1 = 0$,
$\theta_2 = -\sqrt{2}$. -/
theorem distinctEig_pathGraph_three (j : Fin (numDistinctEigenvalues (pathGraph 3))) :
    distinctEig (pathGraph 3) j =
      if j.1 = 0 then Real.sqrt 2 else if j.1 = 1 then 0 else -Real.sqrt 2 := by
  simp only [distinctEig_def, distinctEigenvaluesList_pathGraph_three]
  have hj : j.1 < 3 := by simpa [numDistinctEigenvalues_pathGraph_three] using j.2
  rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h <;> simp [h]

/-- Exact multiplicities of the distinct eigenvalues of $P_3$: $m_j = 1$ for all $j$. -/
theorem distinctEigMult_pathGraph_three (j : Fin (numDistinctEigenvalues (pathGraph 3))) :
    distinctEigMult (pathGraph 3) j = 1 := by
  rw [distinctEigMult_def, eigenvalueMultiplicity_def, spectrumMultiset_pathGraph_three,
    distinctEig_pathGraph_three j]
  have hpos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hj : j.1 < 3 := by simpa [numDistinctEigenvalues_pathGraph_three] using j.2
  rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h <;>
    simp [h, Multiset.insert_eq_cons, hpos.ne', hpos.ne,
      show Real.sqrt 2 ≠ -Real.sqrt 2 by linarith,
      show (-Real.sqrt 2 : ℝ) ≠ Real.sqrt 2 by linarith,
      show (-Real.sqrt 2 : ℝ) ≠ 0 by linarith, show (0 : ℝ) ≠ -Real.sqrt 2 by linarith]

private lemma degree_pathGraph_three (v : Fin 3) :
    (pathGraph 3).degree v = match v with | 0 => 1 | 1 => 2 | 2 => 1 := by fin_cases v <;> decide

/-- Minimum degree of $P_3$: `1`. -/
theorem minDegree_pathGraph_three : (pathGraph 3).minDegree = 1 :=
  le_antisymm (by simpa [degree_pathGraph_three] using (pathGraph 3).minDegree_le_degree 0)
    ((pathGraph 3).le_minDegree_of_forall_le_degree 1 fun v ↦ by
      rw [degree_pathGraph_three]; fin_cases v <;> decide)

/-- Maximum degree of $P_3$: `2`. -/
theorem maxDegree_pathGraph_three : (pathGraph 3).maxDegree = 2 :=
  le_antisymm ((pathGraph 3).maxDegree_le_of_forall_degree_le 2 fun v ↦ by
      rw [degree_pathGraph_three]; fin_cases v <;> decide)
    (by simpa [degree_pathGraph_three] using (pathGraph 3).degree_le_maxDegree 1)

/-- Exact $2$-independence number of $P_3$: $\alpha_2(P_3) = 1$. -/
theorem distIndepNum_pathGraph_three_two : (pathGraph 3).distIndepNum 2 = 1 := by
  refine le_antisymm ?_ ((pathGraph 3).distIndepNum_pos 2)
  rw [distIndepNum_le_iff]; intro s hs; by_contra hgt; push Not at hgt
  obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp hgt
  have hed : (2 : ℕ∞) < (pathGraph 3).edist u v := isDistIndepSet_iff.mp hs hu hv huv
  have h01 : (pathGraph 3).edist 0 1 ≤ 1 :=
    (edist_le ((by simp [pathGraph_adj] : (pathGraph 3).Adj 0 1).toWalk)).trans (by simp)
  have h12 : (pathGraph 3).edist 1 2 ≤ 1 :=
    (edist_le ((by simp [pathGraph_adj] : (pathGraph 3).Adj 1 2).toWalk)).trans (by simp)
  have h02 : (pathGraph 3).edist 0 2 ≤ 2 :=
    ((pathGraph 3).edist_triangle (v := 1)).trans (add_le_add h01 h12)
  have hle : (pathGraph 3).edist u v ≤ 2 := by
    fin_cases u <;> fin_cases v <;> dsimp
    · simp
    · exact h01.trans (by norm_num)
    · exact h02
    · rw [(pathGraph 3).edist_comm]; exact h01.trans (by norm_num)
    · simp
    · exact h12.trans (by norm_num)
    · rw [(pathGraph 3).edist_comm]; exact h02
    · rw [(pathGraph 3).edist_comm]; exact h12.trans (by norm_num)
    · simp
  exact hed.not_ge hle

private lemma milp1Obj_pathGraph_three (b : Fin (numDistinctEigenvalues (pathGraph 3)) → ℝ) :
    milp1Obj (pathGraph 3) b =
      ∑ j : Fin 3,
        if b ((finCongr numDistinctEigenvalues_pathGraph_three).symm j) = 1 then 1 else 0 := by
  rw [milp1Obj_def, show (∑ j, if b j = 1 then distinctEigMult (pathGraph 3) j else 0) =
      ∑ j, if b j = 1 then 1 else 0 from
    Finset.sum_congr rfl fun j _ ↦ by rw [distinctEigMult_pathGraph_three j],
    sum_numDistinct_cast (pathGraph 3) numDistinctEigenvalues_pathGraph_three]

private lemma sqrt_two_bounds : (7 / 5 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 :=
  ⟨Real.lt_sqrt_of_sq_lt (by norm_num), Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)⟩

private noncomputable def path3Milp2WitnessA : Fin 3 → ℝ :=
  fun i ↦ if i.1 = 0 then -1 / 4 else if i.1 = 1 then 3 / 10 else 1 / 4

private def path3Milp2WitnessB : Fin (numDistinctEigenvalues (pathGraph 3)) → ℝ :=
  fun j ↦ if j.1 = 0 then 1 else 0

private lemma isFeasibleMilp1_pathGraph_three_two_endpoints (u : Fin 3) (hu : u = 0 ∨ u = 2) :
    IsFeasibleMilp1 (pathGraph 3) 2 1 (1 / 10) u path3Milp2WitnessA path3Milp2WitnessB := by
  have hsqrt := sqrt_two_bounds
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [isFeasibleMilp1_def]; refine ⟨fun v _ ↦ ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩
  · rw [sum_fin_three_diag, degree_pathGraph_three]
    fin_cases v <;> simp [path3Milp2WitnessA] <;> norm_num
  · rw [sum_fin_three_diag, degree_pathGraph_three]
    rcases hu with rfl | rfl <;> simp [path3Milp2WitnessA] <;> norm_num
  · rw [sum_fin_three_eval, distinctEig_pathGraph_three j]
    have hj : j.1 < 3 := by simpa [numDistinctEigenvalues_pathGraph_three] using j.2
    rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h
    · simp only [path3Milp2WitnessA, path3Milp2WitnessB, h, Fin.val_zero, Fin.val_one, Fin.val_two,
        ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      nlinarith [hsqrt.2, hsq]
    · simp only [path3Milp2WitnessA, path3Milp2WitnessB, h, Fin.val_zero, Fin.val_one, Fin.val_two,
        ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      norm_num
    · simp only [path3Milp2WitnessA, path3Milp2WitnessB, h, Fin.val_zero, Fin.val_one, Fin.val_two,
        ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one]
      nlinarith [hsqrt.1, hsq]
  · dsimp only [path3Milp2WitnessB]; split_ifs <;> simp

private lemma milp1Obj_path3Milp2WitnessB : milp1Obj (pathGraph 3) path3Milp2WitnessB = 1 := by
  rw [milp1Obj_pathGraph_three, Fin.sum_univ_three]; simp [path3Milp2WitnessB]

/-- Exact value of the aggregated MILP on $P_3$ at $k = 2$, $\varepsilon = 1/10$: `1`. -/
theorem milp2Opt_pathGraph_three_two : milp2Opt (pathGraph 3) 2 (1 / 10) = 1 :=
  le_antisymm ((milp2Opt_le_of_isFeasible (pathGraph 3)
    (isFeasibleMilp2_of_isFeasibleMilp1_one (pathGraph 3)
      (isFeasibleMilp1_pathGraph_three_two_endpoints 0 (Or.inl rfl)))).trans_eq
    (by rw [milp1Obj_path3Milp2WitnessB]; rfl))
    (by simpa [distIndepNum_pathGraph_three_two] using
      distIndepNum_le_milp2Opt (pathGraph 3) (k := 2) (by norm_num : (0 : ℝ) < 1 / 10))

private lemma milp1Opt_pathGraph_three_two_endpoint (u : Fin 3) (hu : u = 0 ∨ u = 2) :
    milp1Opt (pathGraph 3) 2 1 (1 / 10) u = 1 :=
  le_antisymm ((milp1Opt_le_of_isFeasible (pathGraph 3)
    (isFeasibleMilp1_pathGraph_three_two_endpoints u hu)).trans_eq
    (by rw [milp1Obj_path3Milp2WitnessB]; rfl))
    (by simpa [distIndepNum_pathGraph_three_two] using
      distIndepNum_le_milp1Opt (pathGraph 3) 1 (k := 2) (by norm_num : (0 : ℝ) < 1 / 10) u)

/-- At vertex `0` of $P_3$ ($k = 2$, $M = 1$, $\varepsilon = 1/10$), `milp1Opt` equals `1`. -/
theorem milp1Opt_pathGraph_three_two_zero : milp1Opt (pathGraph 3) 2 1 (1 / 10) 0 = 1 :=
  milp1Opt_pathGraph_three_two_endpoint 0 (Or.inl rfl)

/-- At vertex `2` of $P_3$ ($k = 2$, $M = 1$, $\varepsilon = 1/10$), `milp1Opt` equals `1`. -/
theorem milp1Opt_pathGraph_three_two_two : milp1Opt (pathGraph 3) 2 1 (1 / 10) 2 = 1 :=
  milp1Opt_pathGraph_three_two_endpoint 2 (Or.inr rfl)

/-- At the middle vertex `1` of $P_3$ ($k = 2$, $M = 1$, $\varepsilon = 1/10$), `milp1Opt` equals
`2`. -/
theorem milp1Opt_pathGraph_three_two_one :
    milp1Opt (pathGraph 3) 2 1 (1 / 10) 1 = 2 := by
  have hsqrt := sqrt_two_bounds
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  refine le_antisymm ?_ ?_
  · let a : Fin 3 → ℝ := fun i ↦ if i.1 = 1 then 1 / 2 else 0
    let b : Fin (numDistinctEigenvalues (pathGraph 3)) → ℝ := fun j ↦ if j.1 = 2 then 0 else 1
    have hfeas : IsFeasibleMilp1 (pathGraph 3) 2 1 (1 / 10) 1 a b := by
      rw [isFeasibleMilp1_def]
      refine ⟨fun v _ ↦ by rw [sum_fin_three_diag]; simp [a],
        by rw [sum_fin_three_diag]; simp [a], fun j ↦ ?_, fun j ↦ by dsimp [b]; split_ifs <;> simp⟩
      rw [sum_fin_three_eval, distinctEig_pathGraph_three j]
      have hj : j.1 < 3 := by simpa [numDistinctEigenvalues_pathGraph_three] using j.2
      rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h
      · simp [a, b, h]; linarith [hsqrt.2]
      · simp [a, b, h]; norm_num
      · simp [a, b, h]; linarith [hsqrt.1]
    have hobj : milp1Obj (pathGraph 3) b = 2 := by
      rw [milp1Obj_pathGraph_three, Fin.sum_univ_three]; simp [b]
    exact (milp1Opt_le_of_isFeasible (pathGraph 3) hfeas).trans_eq (by rw [hobj]; rfl)
  · by_cases htop : milp1Opt (pathGraph 3) 2 1 (1 / 10) 1 = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨a, b, hab, hobj⟩ := exists_isFeasibleMilp1_eq_milp1Opt (pathGraph 3) htop
      rw [← hobj]; refine WithTop.coe_le_coe.mpr ?_
      rcases (isFeasibleMilp1_def (pathGraph 3) 2 1 (1 / 10) 1 a b).mp hab with
        ⟨hother, hu, hspec, hb⟩
      have h1_eq : a 0 + 2 * a 2 = 0 := by
        have h := hu; rw [sum_fin_three_diag, degree_pathGraph_three] at h; simpa using h
      have h0_ge : 0 ≤ a 0 + a 2 := by
        have h := hother 0 (by decide)
        rw [sum_fin_three_diag, degree_pathGraph_three] at h; simpa using h
      let e : Fin 3 → Fin (numDistinctEigenvalues (pathGraph 3)) :=
        (finCongr numDistinctEigenvalues_pathGraph_three).symm
      have heval : ∀ r : Fin 3,
          ∑ i : Fin 3, a i * (distinctEig (pathGraph 3) (e r)) ^ i.1 =
            match r with
            | 0 => a 0 + a 1 * Real.sqrt 2 + a 2 * 2
            | 1 => a 0
            | 2 => a 0 - a 1 * Real.sqrt 2 + a 2 * 2 := fun r ↦ by
        rw [sum_fin_three_eval, distinctEig_pathGraph_three (e r)]
        fin_cases r <;> simp [e, hsq]; ring
      have hb1 : b (e 1) = 1 :=
        (hb (e 1)).resolve_left fun h0 ↦ by have hs := hspec (e 1); rw [heval 1] at hs; linarith
      have hb0_or_2 : b (e 0) = 1 ∨ b (e 2) = 1 := by
        have hs0 := hspec (e 0); have hs2 := hspec (e 2); rw [heval 0] at hs0; rw [heval 2] at hs2
        rcases hb (e 0) with _ | h01
        · right; exact (hb (e 2)).resolve_left fun _ ↦ by linarith
        · exact Or.inl h01
      rw [milp1Obj_pathGraph_three, Fin.sum_univ_three]
      change 2 ≤ (if b (e 0) = 1 then 1 else 0) + (if b (e 1) = 1 then 1 else 0) +
        (if b (e 2) = 1 then 1 else 0)
      rcases hb0_or_2 with h | h <;> simp [h, hb1]

/-- Counterexample refuting the $\max_{u \in V}$ optimality claim on `pathGraph 3` ($k = 2$,
$M = 1$, $\varepsilon = 1/10$). -/
theorem not_milp2Opt_eq_sup_milp1Opt_pathGraph_three :
    milp2Opt (pathGraph 3) 2 (1 / 10) ≠
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ milp1Opt (pathGraph 3) 2 1 (1 / 10) u) := by
  have h2 : milp2Opt (pathGraph 3) 2 (1 / 10) = 1 := milp2Opt_pathGraph_three_two
  have hle : (2 : WithTop ℕ) ≤
      Finset.univ.sup' Finset.univ_nonempty (fun u ↦ milp1Opt (pathGraph 3) 2 1 (1 / 10) u) :=
    milp1Opt_pathGraph_three_two_one.symm.le.trans (Finset.le_sup'
      (fun u ↦ milp1Opt (pathGraph 3) 2 1 (1 / 10) u) (Finset.mem_univ (1 : Fin 3)))
  intro heq; rw [← heq, h2] at hle; exact absurd hle (by decide)

private lemma milp1Obj_completeGraph_fin_three
    (b : Fin (numDistinctEigenvalues (completeGraph (Fin 3))) → ℝ) :
    milp1Obj (completeGraph (Fin 3)) b =
      (if b ((finCongr numDistinctEigenvalues_completeGraph_fin_three).symm 0) = 1 then 1 else 0) +
        (if b ((finCongr numDistinctEigenvalues_completeGraph_fin_three).symm 1) = 1 then 2
          else 0) := by
  rw [milp1Obj_def, sum_numDistinct_cast (completeGraph (Fin 3))
      numDistinctEigenvalues_completeGraph_fin_three, Fin.sum_univ_two]
  simp [distinctEigMult_completeGraph_fin_three]

/-- Exact value of `milp1Opt` on $K_3$ with $k = 1$, $M = 2$, $\varepsilon = 1/2$: `1` for every
vertex $u \in \mathrm{Fin}\;3$. -/
theorem milp1Opt_completeGraph_fin_three_one_scaled (u : Fin 3) :
    milp1Opt (completeGraph (Fin 3)) 1 2 (1 / 2) u = 1 := by
  have hK3 : (completeGraph (Fin 3)).distIndepNum 1 = 1 := distIndepNum_top (V := Fin 3) le_rfl
  refine le_antisymm ?_ ?_
  · let a : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 0 else 1 / 2
    let b : Fin (numDistinctEigenvalues (completeGraph (Fin 3))) → ℝ :=
      fun j ↦ if j.1 = 0 then 1 else 0
    have hfeas : IsFeasibleMilp1 (completeGraph (Fin 3)) 1 2 (1 / 2) u a b := by
      rw [isFeasibleMilp1_def]
      refine ⟨fun v _ ↦ by rw [sum_fin_two_diag]; simp [a],
        by rw [sum_fin_two_diag]; simp [a], fun j ↦ ?_, fun j ↦ by dsimp [b]; split_ifs <;> simp⟩
      rw [sum_fin_two_eval, distinctEig_completeGraph_fin_three j]
      by_cases hj : j.1 = 0 <;> simp [a, b, hj]; norm_num
    have hobj : milp1Obj (completeGraph (Fin 3)) b = 1 := by
      rw [milp1Obj_completeGraph_fin_three]; simp [b]
    exact (milp1Opt_le_of_isFeasible (completeGraph (Fin 3)) hfeas).trans_eq (by rw [hobj]; rfl)
  · simpa [hK3] using
      distIndepNum_le_milp1Opt (completeGraph (Fin 3)) 2 (k := 1) (by norm_num : (0 : ℝ) < 1 / 2) u

/-- With $\varepsilon / M$ normalization, `milp2Opt` on $K_3$ at $k = 1$, $(1 / 2) / 2$ equals
`1`. -/
theorem milp2Opt_completeGraph_fin_three_one_normalized :
    milp2Opt (completeGraph (Fin 3)) 1 ((1 / 2) / 2) = 1 := by
  rw [milp2Opt_eq_inf_milp1Opt (completeGraph (Fin 3)) 1 (by norm_num : (0 : ℝ) < 2) (1 / 2)]
  simp_rw [milp1Opt_completeGraph_fin_three_one_scaled]; simp

/-- Without dividing $\varepsilon$ by $M$, `milp2Opt` on $K_3$ at $k = 1$, $\varepsilon = 1/2$
equals `2` instead of `1`. -/
theorem milp2Opt_completeGraph_fin_three_one_unnormalized :
    milp2Opt (completeGraph (Fin 3)) 1 (1 / 2) = 2 := by
  refine le_antisymm ?_ ?_
  · let a : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 0 else -1 / 4
    let b : Fin (numDistinctEigenvalues (completeGraph (Fin 3))) → ℝ :=
      fun j ↦ if j.1 = 0 then 0 else 1
    have hfeas : IsFeasibleMilp2 (completeGraph (Fin 3)) 1 (1 / 2) a b := by
      rw [isFeasibleMilp2_def]
      refine ⟨fun v ↦ by rw [sum_fin_two_diag]; simp [a], fun j ↦ ?_,
        fun j ↦ by dsimp [b]; split_ifs <;> simp⟩
      rw [sum_fin_two_eval, distinctEig_completeGraph_fin_three j]
      by_cases hj : j.1 = 0 <;> simp [a, b, hj] <;> norm_num
    have hobj : milp1Obj (completeGraph (Fin 3)) b = 2 := by
      rw [milp1Obj_completeGraph_fin_three]; simp [b]
    exact (milp2Opt_le_of_isFeasible (completeGraph (Fin 3)) hfeas).trans_eq (by rw [hobj]; rfl)
  · by_cases htop : milp2Opt (completeGraph (Fin 3)) 1 (1 / 2) = ⊤
    · rw [htop]; exact le_top
    · obtain ⟨a, b, hab, hobj⟩ := exists_isFeasibleMilp2_eq_milp2Opt (completeGraph (Fin 3)) htop
      rw [← hobj]; refine WithTop.coe_le_coe.mpr ?_
      rcases (isFeasibleMilp2_def (completeGraph (Fin 3)) 1 (1 / 2) a b).mp hab with
        ⟨hdiag, hspec, hb⟩
      have ha0 : 0 ≤ a 0 := by have h := hdiag 0; rw [sum_fin_two_diag] at h; exact h
      let j0 := (finCongr numDistinctEigenvalues_completeGraph_fin_three).symm 0
      let j1 := (finCongr numDistinctEigenvalues_completeGraph_fin_three).symm 1
      have hs0 := hspec j0; have hs1 := hspec j1
      rw [sum_fin_two_eval, distinctEig_completeGraph_fin_three j0,
        show j0.1 = 0 by simp [j0]] at hs0
      rw [sum_fin_two_eval, distinctEig_completeGraph_fin_three j1,
        show j1.1 = 1 by simp [j1]] at hs1
      simp only [↓reduceIte, one_ne_zero] at hs0 hs1
      have hb1 : b j1 = 1 := (hb j1).resolve_left fun _ ↦ by rcases hb j0 with _ | _ <;> linarith
      rw [milp1Obj_completeGraph_fin_three]
      change 2 ≤ (if b j0 = 1 then 1 else 0) + (if b j1 = 1 then 2 else 0); simp [hb1]

/-- Scaling witness on $K_3$: without dividing $\varepsilon$ by $M = 2$, `milp2Opt` fails to
match $\min_{u \in V} \mathrm{MILP}_{1,u}^*$. -/
theorem not_milp2Opt_eq_inf_milp1Opt_unnormalized_completeGraph_fin_three :
    milp2Opt (completeGraph (Fin 3)) 1 (1 / 2) ≠
      Finset.univ.inf' Finset.univ_nonempty
        (fun u ↦ milp1Opt (completeGraph (Fin 3)) 1 2 (1 / 2) u) := by
  rw [milp2Opt_completeGraph_fin_three_one_unnormalized,
    show Finset.univ.inf' Finset.univ_nonempty
      (fun u ↦ milp1Opt (completeGraph (Fin 3)) 1 2 (1 / 2) u) = 1 by
      simp_rw [milp1Opt_completeGraph_fin_three_one_scaled]; simp]
  decide

/-- Exact value of the unified chromatic MILP on $K_3$ ($k = 1$, $\varepsilon = 1/4$): `3`. -/
theorem milpChi2Opt_completeGraph_fin_three_one :
    milpChi2Opt (completeGraph (Fin 3)) 1 (1 / 4) = ((3 : ℝ) : WithBot ℝ) := by
  refine le_antisymm ?_ ?_
  · have hbound := milpChi2Opt_le_distChromaticNum (completeGraph (Fin 3))
      (k := 1) (by norm_num : (0 : ℝ) < 1 / 4) (isPartiallyWalkRegular_completeGraph (Fin 3) 1)
    rw [distChromaticNum_completeGraph_fin_three_one] at hbound; simpa using hbound
  · let a : Fin 2 → ℝ := fun i ↦ if i.1 = 0 then 0 else 1 / 3
    let b : Fin (numDistinctEigenvalues (completeGraph (Fin 3))) → ℝ :=
      fun j ↦ if j.1 = 0 then 1 else 0
    let y : Fin (Fintype.card (Fin 3) - 1) → ℝ := fun r ↦ if r.1 = 0 then 1 else 0
    have heval : ∀ j : Fin (numDistinctEigenvalues (completeGraph (Fin 3))),
        ∑ i : Fin 2, a i * (distinctEig (completeGraph (Fin 3)) j) ^ i.1 =
          if j.1 = 0 then 2 / 3 else -1 / 3 := fun j ↦ by
      rw [sum_fin_two_eval, distinctEig_completeGraph_fin_three j]
      by_cases hj : j.1 = 0 <;> simp [a, hj] <;> norm_num
    have hsum_b : ∑ j, (distinctEigMult (completeGraph (Fin 3)) j : ℝ) * b j = 1 := by
      rw [sum_numDistinct_cast (completeGraph (Fin 3))
        numDistinctEigenvalues_completeGraph_fin_three, Fin.sum_univ_two]
      simp [distinctEigMult_completeGraph_fin_three, b]
    have hfeas : IsFeasibleMilpChi2 (completeGraph (Fin 3)) 1 (1 / 4) a b b y 2 := by
      rw [isFeasibleMilpChi2_def]
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, by constructor <;> norm_num, fun r ↦ ?_,
        ⟨fun j ↦ by dsimp [b]; split_ifs <;> simp, fun r ↦ by dsimp [y]; split_ifs <;> simp⟩⟩
      · simp_rw [heval]
        rw [sum_numDistinct_cast (completeGraph (Fin 3))
          numDistinctEigenvalues_completeGraph_fin_three, Fin.sum_univ_two]
        simp [distinctEigMult_completeGraph_fin_three]; norm_num
      all_goals try (intro j; rw [heval j]; by_cases hj : j.1 = 0 <;> simp [b, hj] <;> norm_num)
      · rw [sum_fin_card_sub_one (by decide : Fintype.card (Fin 3) - 1 = 2), Fin.sum_univ_two]
        simp [y]
      · rw [hsum_b, sum_fin_card_sub_one (by decide : Fintype.card (Fin 3) - 1 = 2),
          Fin.sum_univ_two]; simp [y]
      · rw [hsum_b, show (Fintype.card (Fin 3) : ℝ) = 3 by norm_num]
        have hr : r.1 < 2 := by simpa using r.2
        rcases (by omega : r.1 = 0 ∨ r.1 = 1) with hr' | hr' <;> simp [y, hr'] <;> norm_num
    have hle := le_milpChi2Opt_of_isFeasible (completeGraph (Fin 3)) hfeas
    rw [milpChi2Obj_def] at hle; norm_num at hle; exact hle

/-- Exact value of the aggregated MILP on $C_4$ ($k = 2$, $\varepsilon = 1/8$): `1`. -/
theorem milp2Opt_cycleGraph_four_two : milp2Opt (cycleGraph 4) 2 (1 / 8) = 1 := by
  refine le_antisymm ?_ ?_
  · let a : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then -1 / 4 else if i.1 = 1 then 1 / 4 else 1 / 8
    let b : Fin (numDistinctEigenvalues (cycleGraph 4)) → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
    have hfeas : IsFeasibleMilp2 (cycleGraph 4) 2 (1 / 8) a b := by
      rw [isFeasibleMilp2_def]
      refine ⟨fun v ↦ by rw [sum_fin_three_diag, cycleGraph_degree_three_le]; simp [a]; norm_num,
        fun j ↦ ?_, fun j ↦ by dsimp [b]; split_ifs <;> simp⟩
      rw [sum_fin_three_eval, distinctEig_cycleGraph_four j]
      have hj : j.1 < 3 := by simpa [numDistinctEigenvalues_cycleGraph_four] using j.2
      rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h <;>
        · simp [a, b, h]; norm_num
    have hobj : milp1Obj (cycleGraph 4) b = 1 := by
      rw [milp1Obj_def, sum_numDistinct_cast (cycleGraph 4) numDistinctEigenvalues_cycleGraph_four,
        Fin.sum_univ_three]; simp [distinctEigMult_cycleGraph_four, b]
    exact (milp2Opt_le_of_isFeasible (cycleGraph 4) hfeas).trans_eq (by rw [hobj]; rfl)
  · simpa [distIndepNum_cycleGraph_four_two] using
      distIndepNum_le_milp2Opt (cycleGraph 4) (k := 2) (by norm_num : (0 : ℝ) < 1 / 8)

/-- Exact value of the unified chromatic MILP on $C_4$ ($k = 2$, $\varepsilon = 1/8$): `4`. -/
theorem milpChi2Opt_cycleGraph_four_two :
    milpChi2Opt (cycleGraph 4) 2 (1 / 8) = ((4 : ℝ) : WithBot ℝ) := by
  refine le_antisymm ?_ ?_
  · have hbound := milpChi2Opt_le_distChromaticNum (cycleGraph 4)
      (k := 2) (by norm_num : (0 : ℝ) < 1 / 8) (isPartiallyWalkRegular_cycleGraph 4 2)
    rw [distChromaticNum_cycleGraph_four_two] at hbound; simpa using hbound
  · let a : Fin 3 → ℝ := fun i ↦ if i.1 = 0 then -1 / 4 else if i.1 = 1 then 1 / 4 else 1 / 8
    let b : Fin (numDistinctEigenvalues (cycleGraph 4)) → ℝ := fun j ↦ if j.1 = 0 then 1 else 0
    have heval : ∀ j : Fin (numDistinctEigenvalues (cycleGraph 4)),
        ∑ i : Fin 3, a i * (distinctEig (cycleGraph 4) j) ^ i.1 =
          if j.1 = 0 then 3 / 4 else -1 / 4 := fun j ↦ by
      rw [sum_fin_three_eval, distinctEig_cycleGraph_four j]
      have hj : j.1 < 3 := by simpa [numDistinctEigenvalues_cycleGraph_four] using j.2
      rcases (by omega : j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2) with h | h | h
      · simp [a, h]; norm_num
      · simp [a, h]
      · simp [a, h]; norm_num
    have hchi1 : IsFeasibleMilpChi1 (cycleGraph 4) 2 1 (1 / 8) 1 a b b := by
      rw [isFeasibleMilpChi1_def]
      refine ⟨?_, ?_, ?_, ?_, ?_, fun j ↦ by dsimp [b]; split_ifs <;> simp⟩
      · simp_rw [heval]
        rw [sum_numDistinct_cast (cycleGraph 4) numDistinctEigenvalues_cycleGraph_four,
          Fin.sum_univ_three]; simp [distinctEigMult_cycleGraph_four]; norm_num
      all_goals try (intro j; rw [heval j]; by_cases hj : j.1 = 0 <;> simp [b, hj] <;> norm_num)
      · rw [sum_numDistinct_cast (cycleGraph 4) numDistinctEigenvalues_cycleGraph_four,
          Fin.sum_univ_three]; simp [distinctEigMult_cycleGraph_four, b]
    have hobj : milpChi1Obj (cycleGraph 4) 1 b = 4 := by
      rw [milpChi1Obj_def,
        sum_numDistinct_cast (cycleGraph 4) numDistinctEigenvalues_cycleGraph_four,
        Fin.sum_univ_three]; simp [distinctEigMult_cycleGraph_four, b]
    rw [milpChi2Opt_eq_sup_milpChi1Opt_one (cycleGraph 4) 2 (1 / 8), ← hobj]
    exact (le_milpChi1Opt_of_isFeasible (cycleGraph 4) hchi1).trans
      (Finset.le_sup (f := fun r : Fin (Fintype.card (Fin 4) - 1) ↦
        milpChi1Opt (cycleGraph 4) 2 1 (1 / 8) (r.1 + 1)) (Finset.mem_univ (0 : Fin 3)))

end Witnesses

end Papers.arxiv_2605_00524
