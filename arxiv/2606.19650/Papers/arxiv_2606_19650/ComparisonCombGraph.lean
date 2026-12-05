module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Jleli, Bessem Samet, "A Capacitary
   Approach to Semilinear Elliptic Inequalities with Potentials on Weighted Graphs",
   arXiv:2606.19650 (v1), https://arxiv.org/abs/2606.19650. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_19650.CapacitaryNonexistence

/-!
# Comparison Comb Graph and Capacitary Cutoff Estimates

This module constructs the weighted comb graph on $\mathbb{N} \oplus \mathbb{N}$ with parameter
$D > 2$ from Mohamed Jleli and Bessem Samet, *A Capacitary Approach to Semilinear Elliptic
Inequalities with Potentials on Weighted Graphs* (`arXiv:2606.19650v1`), establishes its local
finiteness, explicit neighbor sets, and connectivity, and verifies the structural cutoff,
capacitary Laplacian, and escape-to-infinity hypotheses `(A1)`–`(A3)`. All results are proved
under standard Lean axioms.

Here `Sum.inl n` represents the backbone vertex $a_n$ and `Sum.inr n` represents the pendant leaf
$b_n$ attached exclusively to $a_n$.

## Main declarations

- **Comb graph weights, vertex measure, neighbors, and connectivity**:
  `Papers.arxiv_2606_19650.comparisonEdgeSeq`,
  `Papers.arxiv_2606_19650.comparisonEdgeSeq_pos`,
  `Papers.arxiv_2606_19650.comparisonWeight`,
  `Papers.arxiv_2606_19650.comparisonMeasure`,
  `Papers.arxiv_2606_19650.comparisonMeasure_pos`,
  `Papers.arxiv_2606_19650.isLocallyFiniteWeight_comparisonWeight`,
  `Papers.arxiv_2606_19650.isGraphWeight_comparisonWeight`,
  `Papers.arxiv_2606_19650.neighborSet_supportGraph_comparisonWeight_inl_zero`,
  `Papers.arxiv_2606_19650.neighborSet_supportGraph_comparisonWeight_inl_of_one_le`,
  `Papers.arxiv_2606_19650.neighborSet_supportGraph_comparisonWeight_inl_succ`,
  `Papers.arxiv_2606_19650.neighborSet_supportGraph_comparisonWeight_inr`,
  `Papers.arxiv_2606_19650.connected_supportGraph_comparisonWeight`.
- **Cutoff family, capacitary Laplacian estimate, and escape-to-infinity**:
  `Papers.arxiv_2606_19650.comparisonCutoff`,
  `Papers.arxiv_2606_19650.comparisonCapSet`,
  `Papers.arxiv_2606_19650.comparisonCutoff_mem_Icc`,
  `Papers.arxiv_2606_19650.finite_support_comparisonCutoff`,
  `Papers.arxiv_2606_19650.tendsto_comparisonCutoff_atTop`,
  `Papers.arxiv_2606_19650.comparisonCutoff_quinticCutoff_mem_Icc`,
  `Papers.arxiv_2606_19650.finite_support_comparisonCutoff_quinticCutoff`,
  `Papers.arxiv_2606_19650.tendsto_comparisonCutoff_quinticCutoff_atTop`,
  `Papers.arxiv_2606_19650.exists_posPart_neg_muLaplacian_comparisonCutoff_le`,
  `Papers.arxiv_2606_19650.exists_posPart_neg_muHLaplacian_comparisonCutoff_le`,
  `Papers.arxiv_2606_19650.exists_posPart_neg_muLaplacian_comparisonCutoff_quinticCutoff_le`,
  `Papers.arxiv_2606_19650.exists_posPart_neg_muHLaplacian_comparisonCutoff_quinticCutoff_le`,
  `Papers.arxiv_2606_19650.escapesToInfinity_comparisonCapSet`.

## Source correspondence

Corresponds to `article.tex` (`arXiv:2606.19650v1`):
- Section 5: construction of $(V, \omega, \mu)$ on
  $A \cup \bigcup_{n \ge 0} B_n$, neighbor sets and connectivity, and verification of `(A1)`–`(A3)`
  (`\eqref{Deltavarphi-ex1}`, `\eqref{Deltaan-ex1}`, `\eqref{newf-Delta}`,
  `\eqref{esteta1}`–`\eqref{esteta4}`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped ENNReal Topology

namespace Papers.arxiv_2606_19650

open WeightedGraph

/-! ### Comb Graph $(V, \omega, \mu)$ on $\mathbb{N} \oplus \mathbb{N}$ -/

section CombGraph

/-- The backbone edge-weight sequence $c_n = (n + 1)^{D - 1}$ ($n \ge 0$) of the comparison comb
graph with parameter $D \in \mathbb{R}$. -/
noncomputable def comparisonEdgeSeq (D : ℝ) (n : ℕ) : ℝ :=
  ((n : ℝ) + 1) ^ (D - 1)

lemma comparisonEdgeSeq_def (D : ℝ) (n : ℕ) :
    comparisonEdgeSeq D n = ((n : ℝ) + 1) ^ (D - 1) := rfl

@[simp, grind =] theorem comparisonEdgeSeq_zero (D : ℝ) :
    comparisonEdgeSeq D 0 = 1 := by
  simp [comparisonEdgeSeq_def]

/-- For every $D \in \mathbb{R}$ and $n \in \mathbb{N}$, $c_n = (n + 1)^{D - 1} > 0$. -/
theorem comparisonEdgeSeq_pos (D : ℝ) (n : ℕ) :
    0 < comparisonEdgeSeq D n := by
  rw [comparisonEdgeSeq_def]
  exact Real.rpow_pos_of_pos (by positivity) (D - 1)

lemma comparisonEdgeSeq_nonneg (D : ℝ) (n : ℕ) :
    0 ≤ comparisonEdgeSeq D n :=
  (comparisonEdgeSeq_pos D n).le

/-- The symmetric loopless edge weight $\omega : (\mathbb{N} \oplus \mathbb{N}) \to
(\mathbb{N} \oplus \mathbb{N}) \to \mathbb{R}$ of the comparison comb graph, equal to $c_n$
between $\mathrm{inl}\, n$ and $\mathrm{inl}\,(n + 1)$, equal to $1$ between $\mathrm{inl}\, n$
and $\mathrm{inr}\, n$, and $0$ on all other vertex pairs. -/
noncomputable def comparisonWeight (D : ℝ) : (ℕ ⊕ ℕ) → (ℕ ⊕ ℕ) → ℝ
  | Sum.inl m, Sum.inl n =>
    if m + 1 = n then comparisonEdgeSeq D m
    else if n + 1 = m then comparisonEdgeSeq D n
    else 0
  | Sum.inl m, Sum.inr n => if m = n then 1 else 0
  | Sum.inr m, Sum.inl n => if m = n then 1 else 0
  | Sum.inr _, Sum.inr _ => 0

lemma comparisonWeight_def (D : ℝ) (x y : ℕ ⊕ ℕ) :
    comparisonWeight D x y =
      match x, y with
      | Sum.inl m, Sum.inl n =>
        if m + 1 = n then comparisonEdgeSeq D m
        else if n + 1 = m then comparisonEdgeSeq D n
        else 0
      | Sum.inl m, Sum.inr n => if m = n then 1 else 0
      | Sum.inr m, Sum.inl n => if m = n then 1 else 0
      | Sum.inr _, Sum.inr _ => 0 := rfl

@[simp, grind =] lemma comparisonWeight_inl_succ (D : ℝ) (n : ℕ) :
    comparisonWeight D (Sum.inl n) (Sum.inl (n + 1)) = comparisonEdgeSeq D n := by
  simp [comparisonWeight_def]

@[simp, grind =] lemma comparisonWeight_succ_inl (D : ℝ) (n : ℕ) :
    comparisonWeight D (Sum.inl (n + 1)) (Sum.inl n) = comparisonEdgeSeq D n := by
  rw [comparisonWeight_def]
  dsimp only
  split_ifs <;> first | rfl | omega

@[simp, grind =] lemma comparisonWeight_inl_inr_self (D : ℝ) (n : ℕ) :
    comparisonWeight D (Sum.inl n) (Sum.inr n) = 1 := by
  simp [comparisonWeight_def]

@[simp, grind =] lemma comparisonWeight_inr_inl_self (D : ℝ) (n : ℕ) :
    comparisonWeight D (Sum.inr n) (Sum.inl n) = 1 := by
  simp [comparisonWeight_def]

@[simp, grind =] lemma comparisonWeight_inr_inr (D : ℝ) (m n : ℕ) :
    comparisonWeight D (Sum.inr m) (Sum.inr n) = 0 := rfl

@[simp, grind =] lemma comparisonWeight_self (D : ℝ) (x : ℕ ⊕ ℕ) :
    comparisonWeight D x x = 0 := by
  cases x with
  | inl n =>
    rw [comparisonWeight_def]
    dsimp only
    split_ifs <;> first | rfl | omega
  | inr n => rfl

lemma comparisonWeight_inl_inl_of_ne (D : ℝ) {m n : ℕ} (h1 : m + 1 ≠ n) (h2 : n + 1 ≠ m) :
    comparisonWeight D (Sum.inl m) (Sum.inl n) = 0 := by
  rw [comparisonWeight_def]
  dsimp only
  split_ifs <;> first | rfl | contradiction

lemma comparisonWeight_inl_inr_of_ne (D : ℝ) {m n : ℕ} (h : m ≠ n) :
    comparisonWeight D (Sum.inl m) (Sum.inr n) = 0 := by
  simp [comparisonWeight_def, h]

lemma comparisonWeight_inr_inl_of_ne (D : ℝ) {m n : ℕ} (h : m ≠ n) :
    comparisonWeight D (Sum.inr m) (Sum.inl n) = 0 := by
  simp [comparisonWeight_def, h]

lemma comparisonWeight_nonneg (D : ℝ) (x y : ℕ ⊕ ℕ) :
    0 ≤ comparisonWeight D x y := by
  cases x with
  | inl m =>
    cases y with
    | inl n =>
      rw [comparisonWeight_def]
      dsimp only
      split_ifs
      · exact comparisonEdgeSeq_nonneg D m
      · exact comparisonEdgeSeq_nonneg D n
      · exact le_rfl
    | inr n =>
      rw [comparisonWeight_def]
      dsimp only
      split_ifs <;> norm_num
  | inr m =>
    cases y with
    | inl n =>
      rw [comparisonWeight_def]
      dsimp only
      split_ifs <;> norm_num
    | inr n => exact le_rfl

lemma comparisonWeight_symm (D : ℝ) (x y : ℕ ⊕ ℕ) :
    comparisonWeight D x y = comparisonWeight D y x := by
  cases x with
  | inl m =>
    cases y with
    | inl n =>
      rw [comparisonWeight_def, comparisonWeight_def]
      dsimp only
      split_ifs <;> first | rfl | omega
    | inr n =>
      rw [comparisonWeight_def, comparisonWeight_def]
      dsimp only
      split_ifs <;> first | rfl | omega
  | inr m =>
    cases y with
    | inl n =>
      rw [comparisonWeight_def, comparisonWeight_def]
      dsimp only
      split_ifs <;> first | rfl | omega
    | inr n => rfl

/-- The vertex measure $\mu : \mathbb{N} \oplus \mathbb{N} \to \mathbb{R}$ of the comparison comb
graph, defined by $\mu(\mathrm{inl}\, 0) = c_0$, $\mu(\mathrm{inl}\,(n + 1)) = c_{n + 1} + c_n$
(matching $c_n + c_{n - 1}$ with $c_{-1} = 0$), and $\mu(\mathrm{inr}\, n) = e^{n^2}$. -/
noncomputable def comparisonMeasure (D : ℝ) : (ℕ ⊕ ℕ) → ℝ
  | Sum.inl 0 => comparisonEdgeSeq D 0
  | Sum.inl (n + 1) => comparisonEdgeSeq D (n + 1) + comparisonEdgeSeq D n
  | Sum.inr n => Real.exp ((n : ℝ) ^ 2)

lemma comparisonMeasure_def (D : ℝ) (x : ℕ ⊕ ℕ) :
    comparisonMeasure D x =
      match x with
      | Sum.inl 0 => comparisonEdgeSeq D 0
      | Sum.inl (n + 1) => comparisonEdgeSeq D (n + 1) + comparisonEdgeSeq D n
      | Sum.inr n => Real.exp ((n : ℝ) ^ 2) := rfl

lemma comparisonMeasure_inl_zero_eq_edgeSeq (D : ℝ) :
    comparisonMeasure D (Sum.inl 0) = comparisonEdgeSeq D 0 := rfl

@[simp, grind =] lemma comparisonMeasure_inl_zero (D : ℝ) :
    comparisonMeasure D (Sum.inl 0) = 1 := by
  simp [comparisonMeasure_def]

@[simp, grind =] lemma comparisonMeasure_inl_succ (D : ℝ) (n : ℕ) :
    comparisonMeasure D (Sum.inl (n + 1)) =
      comparisonEdgeSeq D (n + 1) + comparisonEdgeSeq D n := rfl

@[simp, grind =] lemma comparisonMeasure_inr (D : ℝ) (n : ℕ) :
    comparisonMeasure D (Sum.inr n) = Real.exp ((n : ℝ) ^ 2) := rfl

lemma comparisonMeasure_inl_of_one_le (D : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    comparisonMeasure D (Sum.inl n) =
      comparisonEdgeSeq D n + comparisonEdgeSeq D (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

/-- Every vertex of the comparison comb graph has strictly positive vertex measure $\mu(x) > 0$. -/
theorem comparisonMeasure_pos (D : ℝ) (x : ℕ ⊕ ℕ) :
    0 < comparisonMeasure D x := by
  cases x with
  | inl n =>
    cases n with
    | zero => simp
    | succ m =>
      exact add_pos (comparisonEdgeSeq_pos D (m + 1)) (comparisonEdgeSeq_pos D m)
  | inr n => exact Real.exp_pos ((n : ℝ) ^ 2)

private lemma support_comparisonWeight_inl_zero_subset (D : ℝ) :
    {y : ℕ ⊕ ℕ | comparisonWeight D (Sum.inl 0) y ≠ 0} ⊆
      ({Sum.inl 1, Sum.inr 0} : Finset (ℕ ⊕ ℕ)) := by
  intro y hy
  rw [Set.mem_ofPred_eq] at hy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  cases y with
  | inl k =>
    by_contra hnot
    have hk1 : k ≠ 1 := fun h ↦ hnot (Or.inl (congrArg Sum.inl h))
    exact hy (comparisonWeight_inl_inl_of_ne D (by omega) (by omega))
  | inr k =>
    by_contra hnot
    have hk0 : 0 ≠ k := fun h ↦ hnot (Or.inr (congrArg Sum.inr h.symm))
    exact hy (comparisonWeight_inl_inr_of_ne D hk0)

private lemma support_comparisonWeight_inl_of_one_le_subset (D : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    {y : ℕ ⊕ ℕ | comparisonWeight D (Sum.inl n) y ≠ 0} ⊆
      ({Sum.inl (n - 1), Sum.inl (n + 1), Sum.inr n} : Finset (ℕ ⊕ ℕ)) := by
  intro y hy
  rw [Set.mem_ofPred_eq] at hy
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton]
  cases y with
  | inl k =>
    by_contra hnot
    push Not at hnot
    have hk1 : n + 1 ≠ k := fun h ↦ hnot.2.1 (congrArg Sum.inl h.symm)
    have hk2 : k + 1 ≠ n := fun h ↦ hnot.1 (congrArg Sum.inl (by omega))
    exact hy (comparisonWeight_inl_inl_of_ne D hk1 hk2)
  | inr k =>
    by_contra hnot
    push Not at hnot
    have hkn : n ≠ k := fun h ↦ hnot.2.2 (congrArg Sum.inr h.symm)
    exact hy (comparisonWeight_inl_inr_of_ne D hkn)

private lemma support_comparisonWeight_inr_subset (D : ℝ) (n : ℕ) :
    {y : ℕ ⊕ ℕ | comparisonWeight D (Sum.inr n) y ≠ 0} ⊆
      ({Sum.inl n} : Finset (ℕ ⊕ ℕ)) := by
  intro y hy
  rw [Set.mem_ofPred_eq] at hy
  simp only [Finset.mem_coe, Finset.mem_singleton]
  cases y with
  | inl k =>
    by_contra hnot
    have hnk : n ≠ k := fun h ↦ hnot (congrArg Sum.inl h.symm)
    exact hy (comparisonWeight_inr_inl_of_ne D hnk)
  | inr k => exact (hy rfl).elim

/-- The comparison comb edge weight `comparisonWeight D` is locally finite. -/
theorem isLocallyFiniteWeight_comparisonWeight (D : ℝ) :
    IsLocallyFiniteWeight (comparisonWeight D) := by
  rw [isLocallyFiniteWeight_iff]
  intro x
  cases x with
  | inl n =>
    cases n with
    | zero =>
      exact ({Sum.inl 1, Sum.inr 0} : Finset (ℕ ⊕ ℕ)).finite_toSet.subset
        (support_comparisonWeight_inl_zero_subset D)
    | succ m =>
      exact ({Sum.inl m, Sum.inl (m + 2), Sum.inr (m + 1)} : Finset (ℕ ⊕ ℕ)).finite_toSet.subset
        (support_comparisonWeight_inl_of_one_le_subset D (Nat.succ_pos m))
  | inr n =>
    exact ({Sum.inl n} : Finset (ℕ ⊕ ℕ)).finite_toSet.subset
      (support_comparisonWeight_inr_subset D n)

/-- The comparison comb edge weight `comparisonWeight D` satisfies `IsGraphWeight`. -/
theorem isGraphWeight_comparisonWeight (D : ℝ) :
    IsGraphWeight (comparisonWeight D) :=
  isGraphWeight_of_locallyFinite (comparisonWeight_nonneg D) (comparisonWeight_symm D)
    (comparisonWeight_self D) (isLocallyFiniteWeight_comparisonWeight D)

/-- In the support graph of `comparisonWeight D`, the neighbor set of the root backbone vertex
`Sum.inl 0` ($a_0$) is `{Sum.inl 1, Sum.inr 0}` ($\{a_1, b_0\}$). -/
@[simp] theorem neighborSet_supportGraph_comparisonWeight_inl_zero (D : ℝ) :
    (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).neighborSet
      (Sum.inl 0) = {Sum.inl 1, Sum.inr 0} := by
  ext y
  rw [SimpleGraph.mem_neighborSet, supportGraph_adj]
  constructor
  · intro hpos
    have hmem := support_comparisonWeight_inl_zero_subset D hpos.ne'
    simpa using hmem
  · rintro (rfl | rfl)
    · rw [comparisonWeight_inl_succ]; exact comparisonEdgeSeq_pos D 0
    · rw [comparisonWeight_inl_inr_self]; exact one_pos

/-- In the support graph of `comparisonWeight D`, for every $n \ge 1$, the neighbor set of the
backbone vertex `Sum.inl n` ($a_n$) is `{Sum.inl (n - 1), Sum.inl (n + 1), Sum.inr n}`
($\{a_{n - 1}, a_{n + 1}, b_n\}$). -/
theorem neighborSet_supportGraph_comparisonWeight_inl_of_one_le (D : ℝ) {n : ℕ} (hn : 1 ≤ n) :
    (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).neighborSet
      (Sum.inl n) = {Sum.inl (n - 1), Sum.inl (n + 1), Sum.inr n} := by
  ext y
  rw [SimpleGraph.mem_neighborSet, supportGraph_adj]
  constructor
  · intro hpos
    have hmem := support_comparisonWeight_inl_of_one_le_subset D hn hpos.ne'
    simpa using hmem
  · rintro (rfl | rfl | rfl)
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel, comparisonWeight_succ_inl]
      exact comparisonEdgeSeq_pos D m
    · rw [comparisonWeight_inl_succ]; exact comparisonEdgeSeq_pos D n
    · rw [comparisonWeight_inl_inr_self]; exact one_pos

/-- Successor specialization of `neighborSet_supportGraph_comparisonWeight_inl_of_one_le`. -/
@[simp] theorem neighborSet_supportGraph_comparisonWeight_inl_succ (D : ℝ) (n : ℕ) :
    (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).neighborSet
      (Sum.inl (n + 1)) = {Sum.inl n, Sum.inl (n + 2), Sum.inr (n + 1)} :=
  neighborSet_supportGraph_comparisonWeight_inl_of_one_le D (Nat.succ_pos n)

/-- In the support graph of `comparisonWeight D`, the neighbor set of each pendant vertex
`Sum.inr n` ($b_n$) is `{Sum.inl n}` ($\{a_n\}$). -/
@[simp] theorem neighborSet_supportGraph_comparisonWeight_inr (D : ℝ) (n : ℕ) :
    (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).neighborSet
      (Sum.inr n) = {Sum.inl n} := by
  ext y
  rw [SimpleGraph.mem_neighborSet, supportGraph_adj]
  constructor
  · intro hpos
    have hmem := support_comparisonWeight_inr_subset D n hpos.ne'
    simpa using hmem
  · rintro rfl
    rw [comparisonWeight_inr_inl_self]; exact one_pos

private lemma reachable_inl_zero_comparisonWeight (D : ℝ) :
    ∀ n : ℕ, (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Reachable
      (Sum.inl 0) (Sum.inl n)
  | 0 => SimpleGraph.Reachable.rfl
  | n + 1 =>
    (reachable_inl_zero_comparisonWeight D n).trans
      (SimpleGraph.Adj.reachable ((supportGraph_adj _ _ _ _).mpr
        (by rw [comparisonWeight_inl_succ]; exact comparisonEdgeSeq_pos D n)))

private lemma reachable_zero_comparisonWeight (D : ℝ) (x : ℕ ⊕ ℕ) :
    (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Reachable
      (Sum.inl 0) x := by
  cases x with
  | inl n => exact reachable_inl_zero_comparisonWeight D n
  | inr n =>
    exact (reachable_inl_zero_comparisonWeight D n).trans
      (SimpleGraph.Adj.reachable ((supportGraph_adj _ _ _ _).mpr
        (by rw [comparisonWeight_inl_inr_self]; exact one_pos)))

/-- The support graph of `comparisonWeight D` on $\mathbb{N} \oplus \mathbb{N}$ is connected. -/
theorem connected_supportGraph_comparisonWeight (D : ℝ) :
    (supportGraph (comparisonWeight D) (isGraphWeight_comparisonWeight D)).Connected :=
  SimpleGraph.Connected.mk fun x y ↦
    (reachable_zero_comparisonWeight D x).symm.trans (reachable_zero_comparisonWeight D y)

end CombGraph

/-! ### Verification of `(A1)`–`(A3)` Cutoff Laplacian and Escape Estimates -/

section CapacitaryCutoffEstimates

/-- Cutoff family $\varphi_R : \mathbb{N} \oplus \mathbb{N} \to \mathbb{R}$ on the comparison comb
graph defined from a profile $\eta : \mathbb{R} \to \mathbb{R}$ by
$\varphi_R(\mathrm{inl}\, n) = \varphi_R(\mathrm{inr}\, n) = \eta(n / R)$. -/
noncomputable def comparisonCutoff (η : ℝ → ℝ) (R : ℝ) : (ℕ ⊕ ℕ) → ℝ
  | Sum.inl n => η ((n : ℝ) / R)
  | Sum.inr n => η ((n : ℝ) / R)

lemma comparisonCutoff_def (η : ℝ → ℝ) (R : ℝ) (x : ℕ ⊕ ℕ) :
    comparisonCutoff η R x =
      match x with
      | Sum.inl n => η ((n : ℝ) / R)
      | Sum.inr n => η ((n : ℝ) / R) := rfl

@[simp, grind =] lemma comparisonCutoff_inl (η : ℝ → ℝ) (R : ℝ) (n : ℕ) :
    comparisonCutoff η R (Sum.inl n) = η ((n : ℝ) / R) := rfl

@[simp, grind =] lemma comparisonCutoff_inr (η : ℝ → ℝ) (R : ℝ) (n : ℕ) :
    comparisonCutoff η R (Sum.inr n) = η ((n : ℝ) / R) := rfl

/-- Capacitary backbone set $E_R = \{\mathrm{inl}\, n \mid R - 1 \le n \le 2R + 1\}$ on which the
discrete Laplacian of `comparisonCutoff` is supported for $R \ge 2$. -/
def comparisonCapSet (R : ℝ) : Set (ℕ ⊕ ℕ) :=
  {x | ∃ n : ℕ, x = Sum.inl n ∧ R - 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * R + 1}

lemma comparisonCapSet_def (R : ℝ) :
    comparisonCapSet R =
      {x | ∃ n : ℕ, x = Sum.inl n ∧ R - 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * R + 1} := rfl

@[simp, grind =] lemma mem_comparisonCapSet_inl (R : ℝ) (n : ℕ) :
    Sum.inl n ∈ comparisonCapSet R ↔ R - 1 ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * R + 1 := by
  simp [comparisonCapSet_def]

@[simp] lemma inr_notMem_comparisonCapSet (R : ℝ) (n : ℕ) :
    Sum.inr n ∉ comparisonCapSet R := by
  simp [comparisonCapSet_def]

/-- For every cutoff profile $\eta$ taking values in $[0, 1]$ on $[0, \infty)$ and every $R \ge 2$,
`comparisonCutoff η R` takes values in $[0, 1]$ on $\mathbb{N} \oplus \mathbb{N}$. -/
theorem comparisonCutoff_mem_Icc {η : ℝ → ℝ} (hη_mem : ∀ t ≥ 0, η t ∈ Set.Icc (0 : ℝ) 1)
    {R : ℝ} (hR : 2 ≤ R) (x : ℕ ⊕ ℕ) :
    comparisonCutoff η R x ∈ Set.Icc (0 : ℝ) 1 := by
  cases x with
  | inl n => exact hη_mem ((n : ℝ) / R) (div_nonneg (Nat.cast_nonneg n) (by linarith))
  | inr n => exact hη_mem ((n : ℝ) / R) (div_nonneg (Nat.cast_nonneg n) (by linarith))

/-- For every cutoff profile $\eta$ vanishing on $[2, \infty)$ and every $R \ge 2$,
`comparisonCutoff η R` has finite support in $\mathbb{N} \oplus \mathbb{N}$. -/
theorem finite_support_comparisonCutoff {η : ℝ → ℝ} (hη_zero : ∀ t ≥ 2, η t = 0)
    {R : ℝ} (hR : 2 ≤ R) :
    (Function.support (comparisonCutoff η R)).Finite := by
  have hR_pos : 0 < R := by linarith
  let N : ℕ := ⌊2 * R⌋₊ + 1
  let S : Finset (ℕ ⊕ ℕ) :=
    (Finset.range N).map Function.Embedding.inl ∪ (Finset.range N).map Function.Embedding.inr
  refine S.finite_toSet.subset fun x hx ↦ ?_
  rw [Function.mem_support] at hx
  have hlt : ∀ n : ℕ, η ((n : ℝ) / R) ≠ 0 → n < N := fun n hne ↦ by
    by_contra hge
    push Not at hge
    have hn_ge : 2 * R ≤ (n : ℝ) := by
      have h1 : (⌊2 * R⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hge
      linarith [Nat.lt_floor_add_one (2 * R)]
    exact hne (hη_zero ((n : ℝ) / R) ((le_div_iff₀ hR_pos).mpr hn_ge))
  cases x with
  | inl n =>
    exact Finset.mem_coe.mpr (Finset.mem_union_left _
      (Finset.mem_map.mpr ⟨n, Finset.mem_range.mpr (hlt n hx), rfl⟩))
  | inr n =>
    exact Finset.mem_coe.mpr (Finset.mem_union_right _
      (Finset.mem_map.mpr ⟨n, Finset.mem_range.mpr (hlt n hx), rfl⟩))

/-- For every cutoff profile $\eta$ equal to $1$ on $[0, 1]$ and every vertex
$x \in \mathbb{N} \oplus \mathbb{N}$, $\varphi_R(x) \to 1$ as $R \to \infty$. -/
theorem tendsto_comparisonCutoff_atTop {η : ℝ → ℝ}
    (hη_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = 1) (x : ℕ ⊕ ℕ) :
    Filter.Tendsto (fun R ↦ comparisonCutoff η R x) Filter.atTop (nhds 1) := by
  let n : ℕ := Sum.elim id id x
  have hx_eq : ∀ R : ℝ, comparisonCutoff η R x = η ((n : ℝ) / R) := fun R ↦ by
    cases x <;> rfl
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (max 2 (n : ℝ))] with R hR
  have hR2 : (2 : ℝ) ≤ R := le_trans (le_max_left 2 (n : ℝ)) hR
  have hRn : (n : ℝ) ≤ R := le_trans (le_max_right 2 (n : ℝ)) hR
  have hR_pos : 0 < R := by linarith
  rw [hx_eq R, hη_one ((n : ℝ) / R)
    ⟨div_nonneg (Nat.cast_nonneg n) hR_pos.le, (div_le_one hR_pos).mpr hRn⟩]

/-- Specialization of `comparisonCutoff_mem_Icc` to `quinticCutoff`. -/
theorem comparisonCutoff_quinticCutoff_mem_Icc {R : ℝ} (hR : 2 ≤ R) (x : ℕ ⊕ ℕ) :
    comparisonCutoff quinticCutoff R x ∈ Set.Icc (0 : ℝ) 1 :=
  comparisonCutoff_mem_Icc (fun t _ ↦ ⟨quinticCutoff_nonneg t, quinticCutoff_le_one t⟩) hR x

/-- Specialization of `finite_support_comparisonCutoff` to `quinticCutoff`. -/
theorem finite_support_comparisonCutoff_quinticCutoff {R : ℝ} (hR : 2 ≤ R) :
    (Function.support (comparisonCutoff quinticCutoff R)).Finite :=
  finite_support_comparisonCutoff (fun _ ht ↦ quinticCutoff_of_two_le ht) hR

/-- Specialization of `tendsto_comparisonCutoff_atTop` to `quinticCutoff`. -/
theorem tendsto_comparisonCutoff_quinticCutoff_atTop (x : ℕ ⊕ ℕ) :
    Filter.Tendsto (fun R ↦ comparisonCutoff quinticCutoff R x) Filter.atTop (nhds 1) :=
  tendsto_comparisonCutoff_atTop (fun _ ht ↦ quinticCutoff_of_le_one ht.2) x

private lemma muLaplacian_comparisonCutoff_inr (D : ℝ) (η : ℝ → ℝ) (R : ℝ) (n : ℕ) :
    muLaplacian (comparisonWeight D) (comparisonMeasure D) (comparisonCutoff η R)
      (Sum.inr n) = 0 := by
  rw [muLaplacian_eq_sum_of_support_subset _ _ _ _ (support_comparisonWeight_inr_subset D n),
    Finset.sum_singleton, comparisonCutoff_inl, comparisonCutoff_inr, sub_self, mul_zero,
    mul_zero]

private lemma muLaplacian_comparisonCutoff_inl_zero (D : ℝ) (η : ℝ → ℝ) (R : ℝ) :
    muLaplacian (comparisonWeight D) (comparisonMeasure D) (comparisonCutoff η R) (Sum.inl 0) =
      η ((1 : ℝ) / R) - η 0 := by
  have hne : (Sum.inl 1 : ℕ ⊕ ℕ) ≠ Sum.inr 0 := Sum.inl_ne_inr
  rw [muLaplacian_eq_sum_of_support_subset _ _ _ _ (support_comparisonWeight_inl_zero_subset D),
    Finset.sum_pair hne, comparisonMeasure_inl_zero_eq_edgeSeq, comparisonWeight_inl_succ,
    comparisonWeight_inl_inr_self, comparisonCutoff_inl, comparisonCutoff_inl,
    comparisonCutoff_inr]
  have hc0 : comparisonEdgeSeq D 0 ≠ 0 := (comparisonEdgeSeq_pos D 0).ne'
  simp only [Nat.cast_zero, Nat.cast_one, zero_div, sub_self, mul_zero, add_zero]
  field_simp [hc0]

private lemma muLaplacian_comparisonCutoff_inl_of_one_le (D : ℝ) (η : ℝ → ℝ) (R : ℝ)
    {n : ℕ} (hn : 1 ≤ n) :
    muLaplacian (comparisonWeight D) (comparisonMeasure D) (comparisonCutoff η R) (Sum.inl n) =
      (1 / (comparisonEdgeSeq D n + comparisonEdgeSeq D (n - 1))) *
        (comparisonEdgeSeq D n * (η (((n + 1 : ℕ) : ℝ) / R) - η ((n : ℝ) / R)) +
          comparisonEdgeSeq D (n - 1) * (η (((n - 1 : ℕ) : ℝ) / R) - η ((n : ℝ) / R))) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h12 : (Sum.inl m : ℕ ⊕ ℕ) ≠ Sum.inl (m + 2) := fun h ↦ by injection h; omega
  have h13 : (Sum.inl m : ℕ ⊕ ℕ) ≠ Sum.inr (m + 1) := Sum.inl_ne_inr
  have h23 : (Sum.inl (m + 2) : ℕ ⊕ ℕ) ≠ Sum.inr (m + 1) := Sum.inl_ne_inr
  have hsub_m : {y : ℕ ⊕ ℕ | comparisonWeight D (Sum.inl (m + 1)) y ≠ 0} ⊆
      ({Sum.inl m, Sum.inl (m + 2), Sum.inr (m + 1)} : Finset (ℕ ⊕ ℕ)) :=
    support_comparisonWeight_inl_of_one_le_subset D (by omega : 1 ≤ m + 1)
  rw [muLaplacian_eq_sum_of_support_subset _ _ _ _ hsub_m,
    Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23]
  simp only [Nat.add_sub_cancel, comparisonMeasure_inl_succ, comparisonWeight_succ_inl,
    comparisonWeight_inl_succ, comparisonWeight_inl_inr_self, comparisonCutoff_inl,
    comparisonCutoff_inr, sub_self, mul_zero, add_zero]
  ring

private lemma muLaplacian_comparisonCutoff_inl_notMem_capSet (D : ℝ) {η : ℝ → ℝ}
    (hη_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = 1) (hη_zero : ∀ t ≥ 2, η t = 0)
    {R : ℝ} (hR : 2 ≤ R) {n : ℕ} (hnot : Sum.inl n ∉ comparisonCapSet R) :
    muLaplacian (comparisonWeight D) (comparisonMeasure D) (comparisonCutoff η R)
      (Sum.inl n) = 0 := by
  have hR_pos : 0 < R := by linarith
  rw [mem_comparisonCapSet_inl] at hnot
  rcases lt_or_ge (n : ℝ) (R - 1) with hlow | hge
  · cases n with
    | zero =>
      rw [muLaplacian_comparisonCutoff_inl_zero,
        hη_one (1 / R) ⟨by positivity, (div_le_one hR_pos).mpr (by linarith)⟩,
        hη_one 0 ⟨le_rfl, zero_le_one⟩, sub_self]
    | succ m =>
      rw [muLaplacian_comparisonCutoff_inl_of_one_le D η R (by omega : 1 ≤ m + 1)]
      have hm1 : ((m + 1 + 1 : ℕ) : ℝ) / R ≤ 1 := by
        rw [div_le_one hR_pos]; push_cast at hlow ⊢; linarith
      have hm0 : ((m + 1 : ℕ) : ℝ) / R ≤ 1 := by
        rw [div_le_one hR_pos]; push_cast at hlow ⊢; linarith
      have hmm : (m : ℝ) / R ≤ 1 := by
        rw [div_le_one hR_pos]; push_cast at hlow; linarith
      rw [Nat.add_sub_cancel, hη_one _ ⟨by positivity, hm1⟩, hη_one _ ⟨by positivity, hm0⟩,
        hη_one _ ⟨by positivity, hmm⟩]
      ring
  · have hhigh : 2 * R + 1 < (n : ℝ) := lt_of_not_ge fun hle ↦ hnot ⟨hge, hle⟩
    have hn1 : 1 ≤ n := by
      have : (1 : ℝ) < (n : ℝ) := by linarith
      exact_mod_cast this.le
    rw [muLaplacian_comparisonCutoff_inl_of_one_le D η R hn1]
    have hsub_ge : 2 * R ≤ ((n - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub hn1]; push_cast; linarith
    have hn_ge : 2 * R ≤ (n : ℝ) := by linarith
    have hadd_ge : 2 * R ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
    rw [hη_zero _ ((le_div_iff₀ hR_pos).mpr hadd_ge),
      hη_zero _ ((le_div_iff₀ hR_pos).mpr hn_ge),
      hη_zero _ ((le_div_iff₀ hR_pos).mpr hsub_ge)]
    ring

private lemma abs_muLaplacian_comparisonCutoff_inl_mem_capSet_le {D : ℝ} (hD : 2 < D)
    {η : ℝ → ℝ} {M₁ M₂ : ℝ} (hM₁ : 0 < M₁)
    (h1 : ∀ a, 0 ≤ a → ∀ b, 0 ≤ b → |η b - η a| ≤ M₁ * |b - a|)
    (h2 : ∀ t h, 0 ≤ h → h ≤ t → |η (t + h) - 2 * η t + η (t - h)| ≤ M₂ * h ^ 2)
    {R : ℝ} (hR : 2 ≤ R) {n : ℕ} (hmem : Sum.inl n ∈ comparisonCapSet R) :
    |muLaplacian (comparisonWeight D) (comparisonMeasure D) (comparisonCutoff η R) (Sum.inl n)| ≤
      (M₂ + 2 * (D - 1) * M₁) / R ^ 2 := by
  have hR_pos : 0 < R := by linarith
  have hmem' := (mem_comparisonCapSet_inl R n).mp hmem
  have hnR : R / 2 ≤ (n : ℝ) := by linarith [hmem'.1]
  have hn1 : 1 ≤ n := by
    have : (1 : ℝ) ≤ (n : ℝ) := by linarith [hmem'.1]
    exact_mod_cast this
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  let cn : ℝ := comparisonEdgeSeq D n
  let cm : ℝ := comparisonEdgeSeq D (n - 1)
  have hcn : 0 < cn := comparisonEdgeSeq_pos D n
  have hcm : 0 < cm := comparisonEdgeSeq_pos D (n - 1)
  have hsum_pos : 0 < cn + cm := add_pos hcn hcm
  let αn : ℝ := cn / (cn + cm)
  let βn : ℝ := cm / (cn + cm)
  let ηp : ℝ := η (((n + 1 : ℕ) : ℝ) / R)
  let η0 : ℝ := η ((n : ℝ) / R)
  let ηm : ℝ := η (((n - 1 : ℕ) : ℝ) / R)
  have hlap_eq : muLaplacian (comparisonWeight D) (comparisonMeasure D) (comparisonCutoff η R)
      (Sum.inl n) = αn * (ηp - 2 * η0 + ηm) + (αn - βn) * (η0 - ηm) := by
    rw [muLaplacian_comparisonCutoff_inl_of_one_le D η R hn1]
    dsimp [αn, βn, cn, cm, ηp, η0, ηm]
    field_simp [hsum_pos.ne']
    ring
  have hα_nn : 0 ≤ αn := div_nonneg hcn.le hsum_pos.le
  have hα_le : αn ≤ 1 := (div_le_one hsum_pos).mpr (by linarith)
  have hdiff1 : |η0 - ηm| ≤ M₁ / R := by
    have h := h1 (((n - 1 : ℕ) : ℝ) / R) (by positivity) ((n : ℝ) / R) (by positivity)
    have hsub : |(n : ℝ) / R - ((n - 1 : ℕ) : ℝ) / R| = 1 / R := by
      rw [Nat.cast_sub hn1, Nat.cast_one]
      rw [show (n : ℝ) / R - ((n : ℝ) - 1) / R = 1 / R by field_simp [hR_pos.ne']; ring,
        abs_of_pos (one_div_pos.mpr hR_pos)]
    rw [hsub, mul_one_div] at h
    exact h
  have hdiff2 : |ηp - 2 * η0 + ηm| ≤ M₂ / R ^ 2 := by
    have ht_ge : 1 / R ≤ (n : ℝ) / R := div_le_div_of_nonneg_right
      (by exact_mod_cast hn1 : (1 : ℝ) ≤ (n : ℝ)) hR_pos.le
    have h := h2 ((n : ℝ) / R) (1 / R) (by positivity) ht_ge
    have hp : (n : ℝ) / R + 1 / R = ((n + 1 : ℕ) : ℝ) / R := by
      push_cast; field_simp [hR_pos.ne']
    have hm : (n : ℝ) / R - 1 / R = ((n - 1 : ℕ) : ℝ) / R := by
      rw [Nat.cast_sub hn1, Nat.cast_one]; field_simp [hR_pos.ne']
    rw [hp, hm] at h
    exact h.trans_eq (by ring)
  have hratio : |αn - βn| ≤ (D - 1) / (n : ℝ) := by
    have heq : αn - βn = (cn - cm) / (cn + cm) := by
      dsimp [αn, βn]; ring
    have hcm_eq : cm = (n : ℝ) ^ (D - 1) := by
      dsimp [cm]; rw [comparisonEdgeSeq_def, Nat.cast_sub hn1, Nat.cast_one, sub_add_cancel]
    rw [heq, abs_div, abs_of_pos hsum_pos]
    dsimp [cn]
    rw [comparisonEdgeSeq_def, hcm_eq]
    exact abs_rpow_add_one_sub_div_add_le (by linarith : 0 < D - 1) hn1
  have hterm1 : |αn * (ηp - 2 * η0 + ηm)| ≤ M₂ / R ^ 2 := by
    rw [abs_mul, abs_of_nonneg hα_nn]
    exact (mul_le_of_le_one_left (abs_nonneg _) hα_le).trans hdiff2
  have hterm2 : |(αn - βn) * (η0 - ηm)| ≤ 2 * (D - 1) * M₁ / R ^ 2 := by
    rw [abs_mul]
    have hprod : |αn - βn| * |η0 - ηm| ≤ ((D - 1) / (n : ℝ)) * (M₁ / R) :=
      mul_le_mul hratio hdiff1 (abs_nonneg _) (div_nonneg (by linarith) hn_pos.le)
    have hnR_prod : R ^ 2 / 2 ≤ (n : ℝ) * R := by nlinarith
    have hdiv_le : ((D - 1) * M₁) / ((n : ℝ) * R) ≤ ((D - 1) * M₁) / (R ^ 2 / 2) :=
      div_le_div_of_nonneg_left (mul_nonneg (by linarith) hM₁.le) (by positivity) hnR_prod
    calc |αn - βn| * |η0 - ηm|
        ≤ ((D - 1) / (n : ℝ)) * (M₁ / R) := hprod
      _ = ((D - 1) * M₁) / ((n : ℝ) * R) := div_mul_div_comm _ _ _ _
      _ ≤ ((D - 1) * M₁) / (R ^ 2 / 2) := hdiv_le
      _ = 2 * (D - 1) * M₁ / R ^ 2 := by field_simp [hR_pos.ne']
  rw [hlap_eq]
  exact ((abs_add_le _ _).trans (add_le_add hterm1 hterm2)).trans_eq
    (by field_simp [hR_pos.ne'])

/-- **Capacitary Laplacian bound on the comparison comb graph**: for $D > 2$ and any profile
$\eta \in C^2([0, \infty))$ equal to $1$ on $[0, 1]$ and $0$ on $[2, \infty)$, there exists $C > 0$
such that for all $R \ge 2$ and $x \in \mathbb{N} \oplus \mathbb{N}$,
$(-\Delta \varphi_R)^+(x) \le (C / R^2) \mathbf{1}_{E_R}(x)$. -/
theorem exists_posPart_neg_muLaplacian_comparisonCutoff_le {D : ℝ} (hD : 2 < D)
    {η : ℝ → ℝ} (hη_smooth : ContDiffOn ℝ 2 η (Set.Ici 0))
    (hη_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = 1) (hη_zero : ∀ t ≥ 2, η t = 0) :
    ∃ C > 0, ∀ R ≥ 2, ∀ x : ℕ ⊕ ℕ,
      posPart (-muLaplacian (comparisonWeight D) (comparisonMeasure D)
        (comparisonCutoff η R) x) ≤ (C / R ^ 2) * (comparisonCapSet R).indicator 1 x := by
  obtain ⟨M₁, hM₁, M₂, _, h1, h2⟩ :=
    exists_deriv_bounds_of_contDiffOn_Ici hη_smooth hη_one hη_zero
  let C : ℝ := M₂ + 2 * (D - 1) * M₁
  have hC_pos : 0 < C := by
    have : 0 < D - 1 := by linarith
    positivity
  refine ⟨C, hC_pos, fun R hR x ↦ ?_⟩
  cases x with
  | inr n =>
    rw [muLaplacian_comparisonCutoff_inr, neg_zero, posPart_zero,
      Set.indicator_of_notMem (inr_notMem_comparisonCapSet R n), mul_zero]
  | inl n =>
    by_cases hmem : Sum.inl n ∈ comparisonCapSet R
    · rw [Set.indicator_of_mem hmem, Pi.one_apply, mul_one, posPart_le_iff]
      refine ⟨?_, div_nonneg hC_pos.le (sq_nonneg R)⟩
      have habs := abs_muLaplacian_comparisonCutoff_inl_mem_capSet_le hD hM₁ h1 h2 hR hmem
      exact (neg_le_abs _).trans habs
    · rw [muLaplacian_comparisonCutoff_inl_notMem_capSet D hη_one hη_zero hR hmem,
        neg_zero, posPart_zero, Set.indicator_of_notMem hmem, mul_zero]

/-- $H$-Laplacian form ($H \equiv 1$) of `exists_posPart_neg_muLaplacian_comparisonCutoff_le`. -/
theorem exists_posPart_neg_muHLaplacian_comparisonCutoff_le {D : ℝ} (hD : 2 < D)
    {η : ℝ → ℝ} (hη_smooth : ContDiffOn ℝ 2 η (Set.Ici 0))
    (hη_one : ∀ t ∈ Set.Icc (0 : ℝ) 1, η t = 1) (hη_zero : ∀ t ≥ 2, η t = 0) :
    ∃ C > 0, ∀ R ≥ 2, ∀ x : ℕ ⊕ ℕ,
      posPart (-muHLaplacian (comparisonWeight D) (comparisonMeasure D) (fun _ ↦ 1)
        (comparisonCutoff η R) x) ≤ (C / R ^ 2) * (comparisonCapSet R).indicator 1 x := by
  obtain ⟨C, hC, hbound⟩ :=
    exists_posPart_neg_muLaplacian_comparisonCutoff_le hD hη_smooth hη_one hη_zero
  refine ⟨C, hC, fun R hR x ↦ ?_⟩
  rw [muHLaplacian_one]
  exact hbound R hR x

/-- Specialization of `exists_posPart_neg_muLaplacian_comparisonCutoff_le` to `quinticCutoff`. -/
theorem exists_posPart_neg_muLaplacian_comparisonCutoff_quinticCutoff_le {D : ℝ} (hD : 2 < D) :
    ∃ C > 0, ∀ R ≥ 2, ∀ x : ℕ ⊕ ℕ,
      posPart (-muLaplacian (comparisonWeight D) (comparisonMeasure D)
        (comparisonCutoff quinticCutoff R) x) ≤
          (C / R ^ 2) * (comparisonCapSet R).indicator 1 x :=
  exists_posPart_neg_muLaplacian_comparisonCutoff_le hD contDiffOn_quinticCutoff_Ici
    (fun _ ht ↦ quinticCutoff_of_le_one ht.2) (fun _ ht ↦ quinticCutoff_of_two_le ht)

/-- Specialization of `exists_posPart_neg_muHLaplacian_comparisonCutoff_le` to `quinticCutoff`. -/
theorem exists_posPart_neg_muHLaplacian_comparisonCutoff_quinticCutoff_le {D : ℝ} (hD : 2 < D) :
    ∃ C > 0, ∀ R ≥ 2, ∀ x : ℕ ⊕ ℕ,
      posPart (-muHLaplacian (comparisonWeight D) (comparisonMeasure D) (fun _ ↦ 1)
        (comparisonCutoff quinticCutoff R) x) ≤
          (C / R ^ 2) * (comparisonCapSet R).indicator 1 x :=
  exists_posPart_neg_muHLaplacian_comparisonCutoff_le hD contDiffOn_quinticCutoff_Ici
    (fun _ ht ↦ quinticCutoff_of_le_one ht.2) (fun _ ht ↦ quinticCutoff_of_two_le ht)

/-- **Escape-to-infinity property for `comparisonCapSet`**: for every finite subset
$K \subseteq \mathbb{N} \oplus \mathbb{N}$, there exists $R_K > 0$ such that
$E_R \cap K = \emptyset$ for all $R \ge R_K$. -/
theorem escapesToInfinity_comparisonCapSet (K : Set (ℕ ⊕ ℕ)) (hK : K.Finite) :
    ∃ R_K > 0, ∀ R ≥ R_K, comparisonCapSet R ∩ K = ∅ := by
  classical
  let idx : ℕ ⊕ ℕ → ℕ := Sum.elim id id
  let N_K : ℕ := ∑ x ∈ hK.toFinset, idx x
  refine ⟨(N_K : ℝ) + 2, by positivity, fun R hR ↦ ?_⟩
  rw [Set.eq_empty_iff_forall_notMem]
  rintro x ⟨hxE, hxK⟩
  rw [comparisonCapSet_def] at hxE
  rcases hxE with ⟨n, rfl, hn_low, _⟩
  have hn_le : n ≤ N_K :=
    Finset.single_le_sum (f := idx) (fun _ _ ↦ Nat.zero_le _) (hK.mem_toFinset.mpr hxK)
  have hn_cast : (n : ℝ) ≤ (N_K : ℝ) := by exact_mod_cast hn_le
  linarith

end CapacitaryCutoffEstimates

end Papers.arxiv_2606_19650
