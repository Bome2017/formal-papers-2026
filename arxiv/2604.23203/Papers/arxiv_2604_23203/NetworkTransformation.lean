module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haotian Xu, Bohui Wang, Shuai Liu, Chao
   Shen, Xiangyu Meng, Guanghui Wen, "A Network Transformation Mapping Approach to
   Synchronization of Multi-Agent Systems With Disconnected Switching Topologies",
   arXiv:2604.23203, https://arxiv.org/abs/2604.23203. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23203.Defs
import PaperLib.LinearAlgebra.Matrix.MMatrixLyapunov

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Network Transformation Mapping, Reachability, and Preliminary Examples

Formalizes the matrix-Lyapunov preliminaries (`\label{M1}`, `\label{M2}`), link-availability
remarks (`\label{probability}`), matrix-power reachability (`IEEE_TAC2022-V2.tex:364`), Lemma 3
network transformation decomposition (`\label{trans}`, `\label{app-L3}`) and properties (i)–(iii),
Figures 1–2 examples (`\label{calexample}`, `\label{counterexample}`), and Algorithm 1
(`\label{alg1}`) for Haotian Xu, Bohui Wang, Shuai Liu, Chao Shen, Xiangyu Meng, and Guanghui
Wen, *A Network Transformation Mapping Approach to Synchronization of Multi-Agent Systems With
Disconnected Switching Topologies* (`arXiv:2604.23203`). Proved under standard Lean axioms.

## Source correspondence

- Qu (2009) Lemmas 1–2 (`\label{M1}`–`\label{M2}`, `IEEE_TAC2022-V2.tex:289-295`).
- Remark `\label{probability}` (`IEEE_TAC2022-V2.tex:322-324`).
- Matrix-power reachability (`IEEE_TAC2022-V2.tex:364`).
- Figures 1–2 (`\label{calexample}`, `\label{counterexample}`, `IEEE_TAC2022-V2.tex:366-383`,
  `calexample.png`, `counterexample.png`).
- Lemma 3 (`\label{trans}`, `IEEE_TAC2022-V2.tex:387-389`), Properties (i)–(iii) (`L394`), and
  Appendix A (`\label{app-L3}`, `IEEE_TAC2022-V2.tex:898-915`).
- Algorithm 1 (`\label{alg1}`, `IEEE_TAC2022-V2.tex:400-418`).

## Formalization notes

- Lemma 1 (`\label{M1}`, `IEEE_TAC2022-V2.tex:290`) omits the Z-matrix assumption in its literal
  converse (`qu_lemma1_literal_converse_counterexample`).
- `IEEE_TAC2022-V2.tex:364` describes `1` to `N - 1` hops while summing from `A^0 = I`; `l = 0`
  is needed for 0-hop self-pinned nodes.
- Literal Algorithm 1 (`IEEE_TAC2022-V2.tex:406-413`) starts at `α[1] = α` with no 0-hop check,
  failing on pinned nodes with no incoming pinning arc (`calExampleNet_literalAlg1_step1_fails`).
- `IEEE_TAC2022-V2.tex:366` prose writes `\beta_{23}` and `\beta_{43}` whereas `calexample.png`
  has arcs `1 → 2`, `4 → 2` (`adj 1 3 = true`), and `4 → 3` (`adj 2 3 = true`).
-/

namespace Papers.arxiv_2604_23203

open Filter Matrix MeasureTheory ProbabilityTheory BigOperators

public section

noncomputable section

/-! ### 1. Qu (2009) Diagonal Lyapunov Lemmas (`\label{M1}`, `\label{M2}`) -/

/-- Qu (2009) Lemma 1 (`\label{M1}`, `IEEE_TAC2022-V2.tex:289-291`) with standing Z-matrix
condition. -/
theorem qu_lemma1_nonsingularMMatrix_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} :
    A.IsNonsingularMMatrix ↔
      A.IsZMatrix ∧ ∃ (d : ι → ℝ) (ε : ℝ), (∀ i, 0 < d i) ∧ 0 < ε ∧
        (diagonal d * A + Aᵀ * diagonal d - ε • (1 : Matrix ι ι ℝ)).PosSemidef :=
  Matrix.isNonsingularMMatrix_iff_isZMatrix_and_exists_pos_diagonal_sub

/-- Counterexample refuting the literal converse of Lemma `\label{M1}` (`IEEE_TAC2022-V2.tex:290`)
without `IsZMatrix`: `![![1, 1], ![0, 1]]` fails `IsZMatrix`, yet `d = 1`, `ε = 1 / 2` works. -/
theorem qu_lemma1_literal_converse_counterexample :
    ∃ A : Matrix (Fin 2) (Fin 2) ℝ,
      ¬ A.IsZMatrix ∧ ¬ A.IsNonsingularMMatrix ∧
        ∃ (d : Fin 2 → ℝ) (ε : ℝ), (∀ i, 0 < d i) ∧ 0 < ε ∧
          (diagonal d * A + Aᵀ * diagonal d - ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosDef ∧
          (diagonal d * A + Aᵀ * diagonal d - ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![0, 1]]
  have hnotZ : ¬ A.IsZMatrix := fun hZ ↦ by
    have h01 := hZ.offDiag_nonpos (by decide : (0 : Fin 2) ≠ 1); norm_num [A] at h01
  let d : Fin 2 → ℝ := fun _ ↦ 1; let ε : ℝ := 1 / 2
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    diagonal d * A + Aᵀ * diagonal d - ε • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hPD : S.PosDef := by
    rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx ↦ ?_⟩
    · ext i j
      simp only [Matrix.conjTranspose_apply, star_trivial, S, Matrix.sub_apply, Matrix.add_apply,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, d, ε]
      fin_cases i <;> fin_cases j <;> simp [A]
    have hquad : star x ⬝ᵥ (S *ᵥ x) =
        (x 0 + x 1) ^ 2 + (1 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, Matrix.mulVec, S, Matrix.sub_apply,
        Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.transpose_apply,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, d, ε]
      simp [A]; norm_num; ring
    have hsum : 0 < x 0 ^ 2 + x 1 ^ 2 := by
      by_contra hle; push Not at hle
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      have hx1 : x 1 = 0 := sq_eq_zero_iff.mp (by linarith [sq_nonneg (x 0), sq_nonneg (x 1)])
      exact hx (funext fun i ↦ by fin_cases i <;> simp [hx0, hx1])
    rw [hquad]; nlinarith [sq_nonneg (x 0 + x 1)]
  exact ⟨A, hnotZ, fun hM ↦ hnotZ hM.isZMatrix, d, ε, fun _ ↦ zero_lt_one, by norm_num [ε],
    hPD, hPD.posSemidef⟩

/-- Qu (2009) Lemma 2 (`\label{M2}`, `IEEE_TAC2022-V2.tex:293-295`). -/
theorem qu_lemma2_mMatrix_lyapunov {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsMMatrix)
    (hx : ∃ x : ι → ℝ, (∀ i, 0 < x i) ∧ ∀ i, 0 ≤ (A *ᵥ x) i) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (Nonempty ι → ∃ i, 0 < d i) ∧
      (diagonal d).PosSemidef ∧ (diagonal d * A + Aᵀ * diagonal d).PosSemidef := by
  obtain ⟨d, hd, hne, hpsd⟩ := hA.exists_posSemidef_diagonal_mul_add_transpose hx
  exact ⟨d, hd, hne, posSemidef_diagonal_iff.mpr hd, hpsd⟩

/-! ### 2. Link-Availability Probabilities and Simultaneous-Activity Obstruction -/

/-- Single-arc availability probability $\mu / (\lambda + \mu)$ and simultaneous path
operational probability $(\mu / (\lambda + \mu))^m$ are strictly positive when $\lambda > 0$
and $\mu > 0$ (Remark `\label{probability}`, `IEEE_TAC2022-V2.tex:322-324`). -/
theorem remark_probability_pos {lam mu : ℝ} (hlam : 0 < lam) (hmu : 0 < mu) (m : ℕ) :
    0 < mu / (lam + mu) ∧ 0 < pathOperationalProb lam mu m :=
  ⟨div_pos hmu (add_pos hlam hmu), pathOperationalProb_pos hlam hmu m⟩

/-- Under `IsRealTimeDisconnectedJointlyConnected`, all links in `UnionLink nets` cannot be
simultaneously active in any single mode `p : P` (`IEEE_TAC2022-V2.tex:270,322-324`). -/
theorem not_forall_isUnionLinkActive_of_isRealTimeDisconnectedJointlyConnected
    {P V : Type*} [Fintype P] {nets : P → DirectedCommNetwork V}
    (hconn : IsRealTimeDisconnectedJointlyConnected nets) (p : P) :
    ¬ ∀ e : UnionLink nets, isUnionLinkActive (nets p) e = true := by
  rw [isRealTimeDisconnectedJointlyConnected_def] at hconn
  intro hact; apply hconn.1 p; rw [hasLeaderSpanningTree_def]; intro i
  have htree := hconn.2; rw [hasLeaderSpanningTree_def] at htree
  obtain ⟨k, hk_pin, hk_path⟩ := (isLeaderReachable_iff _ _).mp (htree i)
  rw [isLeaderReachable_iff]
  refine ⟨k, by have h := hact (Sum.inr ⟨k, hk_pin⟩); rwa [isUnionLinkActive_inr] at h, ?_⟩
  rw [hasDirectedPath_def] at hk_path ⊢
  induction hk_path with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c _ hbc ih =>
    refine ih.tail ?_; have h := hact (Sum.inl ⟨(c, b), hbc⟩); rwa [isUnionLinkActive_inl] at h

/-- Switching-signal form of
`not_forall_isUnionLinkActive_of_isRealTimeDisconnectedJointlyConnected`. -/
theorem not_forall_isUnionLinkActive_signal
    {P V : Type*} [Fintype P] {nets : P → DirectedCommNetwork V}
    (hconn : IsRealTimeDisconnectedJointlyConnected nets) (σ : ℝ → P) (t : ℝ) :
    ¬ ∀ e : UnionLink nets, isUnionLinkActive (nets (σ t)) e = true :=
  not_forall_isUnionLinkActive_of_isRealTimeDisconnectedJointlyConnected hconn (σ t)

/-! ### 3. Matrix-Power Reachability (`IEEE_TAC2022-V2.tex:364`) -/

private lemma adjMatrix_nonneg {V : Type*} (G : DirectedCommNetwork V) (i j : V) :
    0 ≤ G.adjMatrix i j := by rw [G.adjMatrix_apply]; split_ifs <;> norm_num

private lemma adjMatrix_pow_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) : ∀ (l : ℕ) (i j : V), 0 ≤ (G.adjMatrix ^ l) i j
  | 0, i, j => by rw [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | l + 1, i, j => by
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun u _ ↦
      mul_nonneg (adjMatrix_nonneg G i u) (adjMatrix_pow_nonneg G l u j)

private lemma adjMatrix_pow_succ_pos_iff {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) (l : ℕ) (i k : V) :
    0 < (G.adjMatrix ^ (l + 1)) i k ↔
      ∃ j : V, G.adj i j = true ∧ 0 < (G.adjMatrix ^ l) j k := by
  rw [pow_succ', Matrix.mul_apply, Finset.sum_pos_iff_of_nonneg (fun j _ ↦
    mul_nonneg (adjMatrix_nonneg G i j) (adjMatrix_pow_nonneg G l j k))]
  constructor
  · rintro ⟨j, _, hj⟩
    rcases mul_pos_iff.mp hj with ⟨ha, hb⟩ | ⟨ha, _⟩
    · refine ⟨j, ?_, hb⟩
      rw [G.adjMatrix_apply] at ha; by_contra hf; simp [hf] at ha
    · exact absurd (adjMatrix_nonneg G i j) ha.not_ge
  · rintro ⟨j, hij, hj⟩
    exact ⟨j, Finset.mem_univ j, by rw [G.adjMatrix_apply]; simp [hij, hj]⟩

private lemma hasDirectedPath_of_adjMatrix_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) :
    ∀ {l : ℕ} {i k : V}, 0 < (G.adjMatrix ^ l) i k → HasDirectedPath G k i
  | 0, i, k, h => by
    rw [pow_zero] at h
    have hik : i = k := by by_contra hne; simp [Matrix.one_apply_ne hne] at h
    subst hik; rw [hasDirectedPath_def]
  | l + 1, i, k, h => by
    obtain ⟨j, hij, hj⟩ := (adjMatrix_pow_succ_pos_iff G l i k).mp h
    have ih := hasDirectedPath_of_adjMatrix_pow_pos G hj
    rw [hasDirectedPath_def] at ih ⊢; exact ih.tail hij

/-- Matrix-power characterization of directed reachability (`IEEE_TAC2022-V2.tex:364`):
`HasDirectedPath G k i` iff `0 < (G.adjMatrix ^ l) i k` for some `l < Fintype.card V` (including
`l = 0` for 0-hop self-pinned nodes). -/
theorem hasDirectedPath_iff_exists_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) (k i : V) :
    HasDirectedPath G k i ↔ ∃ l < Fintype.card V, 0 < (G.adjMatrix ^ l) i k := by
  constructor
  · intro hpath
    let reachIn : ℕ → Finset V :=
      fun n ↦ Finset.univ.filter fun v ↦ ∃ l ≤ n, 0 < (G.adjMatrix ^ l) v k
    have hsub : ∀ n, reachIn n ⊆ reachIn (n + 1) := fun n v hv ↦ by
      rcases Finset.mem_filter.mp hv with ⟨hm, l, hl, hp⟩
      exact Finset.mem_filter.mpr ⟨hm, l, Nat.le_succ_of_le hl, hp⟩
    have hex : ∃ n < Fintype.card V, reachIn n = reachIn (n + 1) := by
      by_contra hno; push Not at hno
      have hcard : ∀ m ≤ Fintype.card V, m + 1 ≤ (reachIn m).card := fun m hm ↦ by
        induction m with
        | zero => exact Finset.card_pos.mpr ⟨k, Finset.mem_filter.mpr
            ⟨Finset.mem_univ k, 0, le_rfl, by simp [pow_zero]⟩⟩
        | succ m ih =>
          have hlt := Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub m, hno m hm⟩)
          have := ih (Nat.le_of_lt hm); omega
      have hle := Finset.card_le_univ (reachIn (Fintype.card V))
      have hge := hcard (Fintype.card V) le_rfl; omega
    obtain ⟨n, hn_lt, hstab⟩ := hex
    have hkn : k ∈ reachIn n :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ k, 0, Nat.zero_le n, by simp [pow_zero]⟩
    have hi_mem : i ∈ reachIn n := by
      rw [hasDirectedPath_def] at hpath
      induction hpath with
      | refl => exact hkn
      | @tail a b _ hab ih =>
        rw [hstab]; rcases Finset.mem_filter.mp ih with ⟨_, l, hl, hp⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, l + 1, Nat.succ_le_succ hl,
          (adjMatrix_pow_succ_pos_iff G l b k).mpr ⟨a, hab, hp⟩⟩
    rcases Finset.mem_filter.mp hi_mem with ⟨_, l, hl, hp⟩
    exact ⟨l, lt_of_le_of_lt hl hn_lt, hp⟩
  · rintro ⟨l, _, hl⟩; exact hasDirectedPath_of_adjMatrix_pow_pos G hl

/-- Distinct-node specialization: when `k ≠ i`, any witness power has `1 ≤ l < Fintype.card V`. -/
theorem hasDirectedPath_iff_exists_pos_pow_of_ne {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) {k i : V} (hne : k ≠ i) :
    HasDirectedPath G k i ↔ ∃ l, 1 ≤ l ∧ l < Fintype.card V ∧ 0 < (G.adjMatrix ^ l) i k := by
  rw [hasDirectedPath_iff_exists_pow_pos]
  refine ⟨fun ⟨l, hl_lt, hl_pos⟩ ↦ ?_, fun ⟨l, _, hl_lt, hl_pos⟩ ↦ ⟨l, hl_lt, hl_pos⟩⟩
  rcases Nat.eq_zero_or_pos l with rfl | hl1
  · exfalso; rw [pow_zero, Matrix.one_apply_ne hne.symm] at hl_pos; exact lt_irrefl 0 hl_pos
  · exact ⟨l, hl1, hl_lt, hl_pos⟩

/-- Matrix-power sum characterization of directed reachability (`IEEE_TAC2022-V2.tex:364`). -/
theorem hasDirectedPath_iff_sum_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) (k i : V) :
    HasDirectedPath G k i ↔
      0 < (∑ l ∈ Finset.range (Fintype.card V), G.adjMatrix ^ l) i k := by
  rw [hasDirectedPath_iff_exists_pow_pos, Matrix.sum_apply,
    Finset.sum_pos_iff_of_nonneg (fun l _ ↦ adjMatrix_pow_nonneg G l i k)]
  simp only [Finset.mem_range]

/-- Matrix-power sum characterization of `isLeaderReachable`. -/
theorem isLeaderReachable_iff_sum_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) (i : V) :
    isLeaderReachable G i ↔
      ∃ k : V, G.pinning k = true ∧
        0 < (∑ l ∈ Finset.range (Fintype.card V), G.adjMatrix ^ l) i k := by
  rw [isLeaderReachable_iff]; simp_rw [hasDirectedPath_iff_sum_pow_pos]

/-! ### 4. Lemma 3 (`\label{trans}`, `\label{app-L3}`), Properties (i)–(iii), M-Matrix Property -/

/-- Exact logical characterization of `transformDelta` (`\label{b2}`, `IEEE_TAC2022-V2.tex:360`). -/
@[simp] theorem transformDelta_eq_true_iff {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (i j : V) :
    transformDelta G i j = true ↔ isLeaderReachable G i ∧ isLeaderReachable G j := by
  rw [transformDelta_def, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]

/-- Disjointness of the reachable/unreachable vertex sets (`\label{app-L3}`). -/
theorem reachable_disjoint_unreachable {V : Type*} (G : DirectedCommNetwork V) :
    Disjoint {i : V | isLeaderReachable G i} {i : V | ¬ isLeaderReachable G i} :=
  Set.disjoint_left.mpr fun _ hi hni ↦ hni hi

/-- Covering of the vertex set by `ReachableNode G` and `UnreachableNode G` (`\label{app-L3}`). -/
theorem reachable_union_unreachable {V : Type*} (G : DirectedCommNetwork V) :
    {i : V | isLeaderReachable G i} ∪ {i : V | ¬ isLeaderReachable G i} = Set.univ := by
  ext i; simp only [Set.mem_union, Set.mem_univ, iff_true]; exact em (isLeaderReachable G i)

/-- Sum-type equivalence partitioning `V` into `ReachableNode G` and `UnreachableNode G`. -/
def reachablePartitionEquiv {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] :
    ReachableNode G ⊕ UnreachableNode G ≃ V where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if hi : isLeaderReachable G i then Sum.inl ⟨i, hi⟩ else Sum.inr ⟨i, hi⟩
  left_inv x := by
    rcases x with ⟨i, hi⟩ | ⟨i, hi⟩ <;> [exact dite_eq_left hi; exact dite_eq_right hi]
  right_inv i := by dsimp; split_ifs <;> rfl

/-- Lemma 3 (`\label{trans}`, `\label{app-L3}` Case 1): edges inside `ReachableNode G` stay. -/
theorem transformNetwork_adj_of_reachable {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u v : ReachableNode G) :
    (transformNetwork G).adj u.1 v.1 = G.adj u.1 v.1 := by
  rw [transformNetwork_adj, (transformDelta_eq_true_iff G u.1 v.1).mpr ⟨u.2, v.2⟩, Bool.and_true]

/-- Induced edge preservation on `reachableSubnetwork G`. -/
@[simp] theorem reachableSubnetwork_adj_eq {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u v : ReachableNode G) :
    (reachableSubnetwork G).adj u v = G.adj u.1 v.1 := by
  rw [reachableSubnetwork_adj, transformNetwork_adj_of_reachable]

/-- Lemma 3 (`\label{trans}`, `\label{app-L3}` Case 2): edges inside `UnreachableNode G` vanish. -/
theorem transformNetwork_adj_of_unreachable {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u v : UnreachableNode G) :
    (transformNetwork G).adj u.1 v.1 = false := by
  rw [transformNetwork_adj, Bool.eq_false_iff.mpr fun h ↦
    u.2 ((transformDelta_eq_true_iff G u.1 v.1).mp h).1, Bool.and_false]

/-- All edges in `unreachableSubnetwork G` vanish identically. -/
@[simp] theorem unreachableSubnetwork_adj_eq_false {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u v : UnreachableNode G) :
    (unreachableSubnetwork G).adj u v = false := by
  rw [unreachableSubnetwork_adj, transformNetwork_adj_of_unreachable]

/-- Lemma 3 (`\label{trans}`, `\label{app-L3}` Case 3, left-cross): edges from unreachable to
reachable nodes vanish. -/
theorem transformNetwork_adj_cross_left {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u : ReachableNode G) (v : UnreachableNode G) :
    (transformNetwork G).adj u.1 v.1 = false := by
  rw [transformNetwork_adj, Bool.eq_false_iff.mpr fun h ↦
    v.2 ((transformDelta_eq_true_iff G u.1 v.1).mp h).2, Bool.and_false]

/-- Lemma 3 (`\label{trans}`, `\label{app-L3}` Case 3, right-cross): edges from reachable to
unreachable nodes vanish. -/
theorem transformNetwork_adj_cross_right {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u : UnreachableNode G) (v : ReachableNode G) :
    (transformNetwork G).adj u.1 v.1 = false := by
  rw [transformNetwork_adj, Bool.eq_false_iff.mpr fun h ↦
    u.2 ((transformDelta_eq_true_iff G u.1 v.1).mp h).1, Bool.and_false]

/-- The Laplacian matrix `unreachableLaplacian G` of the unreachable subgraph is zero. -/
@[simp] theorem unreachableLaplacian_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    unreachableLaplacian G = 0 := by
  rw [unreachableLaplacian_def, DirectedCommNetwork.laplacianMatrix_def]
  have hadj : (unreachableSubnetwork G).adjMatrix = 0 := by ext u v; simp
  have hdeg : (unreachableSubnetwork G).inDegree = 0 := by
    ext u; rw [(unreachableSubnetwork G).inDegree_def, hadj]; simp
  simp [hdeg, hadj]

/-- Every node `u : ReachableNode G` remains leader-reachable in `reachableSubnetwork G`. -/
theorem isLeaderReachable_of_reachableSubnetwork {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] (u : ReachableNode G) :
    isLeaderReachable (reachableSubnetwork G) u := by
  rw [isLeaderReachable_iff]
  obtain ⟨k, hk_pin, hk_path⟩ := (isLeaderReachable_iff G u.1).mp u.2
  have hk_reach : isLeaderReachable G k := by
    rw [isLeaderReachable_iff]; exact ⟨k, hk_pin, by rw [hasDirectedPath_def]⟩
  have hsub : ∀ {v : V} (hv : isLeaderReachable G v), HasDirectedPath G k v →
      HasDirectedPath (reachableSubnetwork G) ⟨k, hk_reach⟩ ⟨v, hv⟩ := by
    intro v hv hkv; rw [hasDirectedPath_def] at hkv ⊢
    induction hkv with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b ha_path hab ih =>
      have ha_reach : isLeaderReachable G a := by
        rw [isLeaderReachable_iff]; exact ⟨k, hk_pin, by rw [hasDirectedPath_def]; exact ha_path⟩
      refine (ih ha_reach).tail ?_; rw [reachableSubnetwork_adj_eq]; exact hab
  exact ⟨⟨k, hk_reach⟩, by rw [reachableSubnetwork_pinning]; exact hk_pin, hsub u.2 hk_path⟩

/-- `reachableSubnetwork G` always contains a leader-rooted spanning tree. -/
theorem hasLeaderSpanningTree_reachableSubnetwork {V : Type*} (G : DirectedCommNetwork V)
    [DecidablePred (isLeaderReachable G)] :
    HasLeaderSpanningTree (reachableSubnetwork G) := by
  rw [hasLeaderSpanningTree_def]; exact isLeaderReachable_of_reachableSubnetwork G

/-- Any finite network with a leader-rooted spanning tree has a nonsingular M-matrix
augmented Laplacian. -/
theorem DirectedCommNetwork.isNonsingularMMatrix_augmentedLaplacian {W : Type*}
    [Fintype W] [DecidableEq W] (G' : DirectedCommNetwork W)
    (htree : HasLeaderSpanningTree G') :
    G'.augmentedLaplacian.IsNonsingularMMatrix := by
  let H := G'.augmentedLaplacian
  have hH_entry : ∀ i j : W, H i j =
      (if i = j then G'.inDegree i + (if G'.pinning i then (1 : ℝ) else 0) else 0) -
        G'.adjMatrix i j := fun i j ↦ by
    change G'.augmentedLaplacian i j = _
    rw [G'.augmentedLaplacian_def, G'.laplacianMatrix_def, G'.pinningMatrix_def]
    by_cases hij : i = j
    · subst hij; simp [add_sub_right_comm]
    · simp [hij]
  have hZ : H.IsZMatrix := by
    rw [Matrix.isZMatrix_iff]; intro i j hij
    rw [hH_entry i j, ite_eq_right hij, zero_sub, neg_nonpos]; exact adjMatrix_nonneg G' i j
  have hrowSum : ∀ i : W, ∑ j : W, H i j = if G'.pinning i then (1 : ℝ) else 0 := fun i ↦ by
    have hdiag : (∑ j : W, if i = j then G'.inDegree i +
        (if G'.pinning i then (1 : ℝ) else 0) else 0) =
        G'.inDegree i + (if G'.pinning i then (1 : ℝ) else 0) := by simp
    simp_rw [hH_entry i, Finset.sum_sub_distrib, hdiag, ← G'.inDegree_def]; ring
  have hrow : ∀ i : W, 0 ≤ ∑ j : W, H i j := fun i ↦ by rw [hrowSum i]; split_ifs <;> norm_num
  have hreach_neg : ∀ {k i : W}, HasDirectedPath G' k i →
      Relation.ReflTransGen (fun a b ↦ H b a < 0) k i := fun hki ↦ by
    rw [hasDirectedPath_def] at hki
    induction hki with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih =>
      refine ih.tail ?_
      have hne : b ≠ a := fun hba ↦ by subst hba; simp [G'.adj_self] at hab
      rw [hH_entry b a, G'.adjMatrix_apply]; simp [hne, hab]
  refine Matrix.isNonsingularMMatrix_of_isZMatrix_of_rowSum_nonneg_of_reachable hZ hrow fun i ↦ ?_
  rw [hasLeaderSpanningTree_def] at htree
  obtain ⟨k, hk_pin, hk_path⟩ := (isLeaderReachable_iff G' i).mp (htree i)
  exact ⟨k, by rw [hrowSum k]; simp [hk_pin], hreach_neg hk_path⟩

/-- The augmented Laplacian $\mathcal{H}_\star^\sigma$ of `reachableSubnetwork G` is a nonsingular
M-matrix (`IEEE_TAC2022-V2.tex:430-450`). -/
theorem isNonsingularMMatrix_augmentedReachableLaplacian {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)] :
    (augmentedReachableLaplacian G).IsNonsingularMMatrix := by
  rw [augmentedReachableLaplacian_def]
  exact (reachableSubnetwork G).isNonsingularMMatrix_augmentedLaplacian
    (hasLeaderSpanningTree_reachableSubnetwork G)

/-- Property (i) (`IEEE_TAC2022-V2.tex:394`): uniqueness of `transformDelta` and
`transformNetwork` independent of the `DecidablePred` instance. -/
theorem transformNetwork_unique {V : Type*} (G : DirectedCommNetwork V)
    (d₁ d₂ : DecidablePred (isLeaderReachable G)) :
    @transformDelta V G d₁ = @transformDelta V G d₂ ∧
      @transformNetwork V G d₁ = @transformNetwork V G d₂ := by
  have hdelta : @transformDelta V G d₁ = @transformDelta V G d₂ := by
    funext i j; exact Bool.eq_iff_iff.mpr
      (by rw [@transformDelta_eq_true_iff V G d₁, @transformDelta_eq_true_iff V G d₂])
  refine ⟨hdelta, ?_⟩; ext i j
  · simp only [@transformNetwork_adj V G d₁, @transformNetwork_adj V G d₂, hdelta]
  · simp only [@transformNetwork_pinning V G d₁, @transformNetwork_pinning V G d₂]

/-- Property (ii) (`IEEE_TAC2022-V2.tex:394`): on any piecewise-constant interval `[t k, t (k+1))`,
`transformNetwork (S.activeGraph s)` equals `transformNetwork (S.activeGraph (t k))`. -/
theorem transformNetwork_activeGraph_const_on_Ico {P V : Type*} (S : SwitchingNetwork P V)
    [∀ G : DirectedCommNetwork V, DecidablePred (isLeaderReachable G)]
    {t : ℕ → ℝ} (hpc : IsPiecewiseConstantOn t S.signal) (k : ℕ)
    {s : ℝ} (hs : s ∈ Set.Ico (t k) (t (k + 1))) :
    transformNetwork (S.activeGraph s) = transformNetwork (S.activeGraph (t k)) := by
  rw [isPiecewiseConstantOn_def] at hpc
  have hgr : S.activeGraph s = S.activeGraph (t k) := by
    rw [S.activeGraph_def, S.activeGraph_def, hpc.2 k s hs]
  simp only [hgr]

/-- Outgoing arcs preserve leader reachability. -/
theorem isLeaderReachable_of_adj {V : Type*} (G : DirectedCommNetwork V) {i j : V}
    (hj : isLeaderReachable G j) (hij : G.adj i j = true) :
    isLeaderReachable G i := by
  rw [isLeaderReachable_iff] at hj ⊢
  obtain ⟨k, hk_pin, hk_path⟩ := hj
  exact ⟨k, hk_pin, by rw [hasDirectedPath_def] at hk_path ⊢; exact hk_path.tail hij⟩

/-- Property (iii) (`IEEE_TAC2022-V2.tex:394`): `{i | isLeaderReachable G i}` is the maximal
leader-reachable node set. -/
theorem reachable_subset_maximal {V : Type*} (G : DirectedCommNetwork V) (S : Set V)
    (hS : ∀ i ∈ S, ∃ k ∈ S, G.pinning k = true ∧
      Relation.ReflTransGen (fun a b ↦ a ∈ S ∧ b ∈ S ∧ G.adj b a = true) k i) :
    S ⊆ {i : V | isLeaderReachable G i} := by
  intro i hi; obtain ⟨k, _, hk_pin, hpath⟩ := hS i hi; clear hi
  rw [Set.mem_ofPred_eq, isLeaderReachable_iff]
  refine ⟨k, hk_pin, ?_⟩; rw [hasDirectedPath_def]
  induction hpath with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b _ hab ih => exact ih.tail hab.2.2

/-! ### 5. Figures 1–2 (`\label{calexample}`, `\label{counterexample}`) and ODE Contrast -/

/-- Figure 1(a) network `calExampleNet : DirectedCommNetwork (Fin 4)` (`\label{calexample}`,
`calexample.png`): node `0` (agent `1`) is pinned, with arcs `1 → 2`, `4 → 2`, and `4 → 3`. -/
def calExampleNet : DirectedCommNetwork (Fin 4) where
  adj i j := decide ((i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3))
  pinning i := decide (i = 0)
  adj_self i := by fin_cases i <;> decide

@[simp] theorem calExampleNet_adj (i j : Fin 4) : calExampleNet.adj i j =
    decide ((i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3)) := by rfl

@[simp] theorem calExampleNet_pinning (i : Fin 4) :
    calExampleNet.pinning i = decide (i = 0) := by rfl

/-- Exact leader reachability in Figure 1 (`calexample.png`): `{0, 1}` reachable, `{2, 3}` not. -/
theorem calExampleNet_isLeaderReachable_iff (i : Fin 4) :
    isLeaderReachable calExampleNet i ↔ i = 0 ∨ i = 1 := by
  constructor
  · intro hi; rw [isLeaderReachable_iff] at hi
    obtain ⟨k, hk_pin, hk_path⟩ := hi
    rw [calExampleNet_pinning, decide_eq_true_eq] at hk_pin; subst hk_pin
    rw [hasDirectedPath_def] at hk_path
    induction hk_path with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      rw [calExampleNet_adj, decide_eq_true_eq] at hab
      rcases ih with rfl | rfl <;> fin_cases b <;> simp_all
  · rintro (rfl | rfl) <;> rw [isLeaderReachable_iff]
    · exact ⟨0, by simp, by rw [hasDirectedPath_def]⟩
    · exact ⟨0, by simp, by rw [hasDirectedPath_def]; exact Relation.ReflTransGen.single (by simp)⟩

/-- Figure 1(b) transformed network (`\label{calexample}`, `calexample.png`): only `1 → 2`
(`adj 1 0 = true`) survives. -/
theorem calExampleNet_transformNetwork_adj [DecidablePred (isLeaderReachable calExampleNet)]
    (i j : Fin 4) :
    (transformNetwork calExampleNet).adj i j = decide (i = 1 ∧ j = 0) := by
  rw [transformNetwork_adj, Bool.eq_iff_iff, Bool.and_eq_true, transformDelta_eq_true_iff,
    calExampleNet_isLeaderReachable_iff, calExampleNet_isLeaderReachable_iff, calExampleNet_adj,
    decide_eq_true_eq, decide_eq_true_eq]
  fin_cases i <;> fin_cases j <;> decide

/-- Figure 2 switching family `counterexampleNets : Fin 3 → DirectedCommNetwork (Fin 3)`
(`\label{counterexample}`, `counterexample.png`): mode `p` pins node `p` and adds `(p + 1) → p`. -/
def counterexampleNets (p : Fin 3) : DirectedCommNetwork (Fin 3) where
  adj i j := decide (i = p ∧ j = p + 1)
  pinning i := decide (i = p)
  adj_self i := by fin_cases p <;> fin_cases i <;> decide

@[simp] theorem counterexampleNets_adj (p i j : Fin 3) :
    (counterexampleNets p).adj i j = decide (i = p ∧ j = p + 1) := by rfl

@[simp] theorem counterexampleNets_pinning (p i : Fin 3) :
    (counterexampleNets p).pinning i = decide (i = p) := by rfl

/-- In mode `p` of `counterexampleNets`, only node `p` is leader-reachable. -/
theorem counterexampleNets_isLeaderReachable_iff (p i : Fin 3) :
    isLeaderReachable (counterexampleNets p) i ↔ i = p := by
  constructor
  · intro hi; rw [isLeaderReachable_iff] at hi
    obtain ⟨k, hk_pin, hk_path⟩ := hi
    rw [counterexampleNets_pinning, decide_eq_true_eq] at hk_pin; subst k
    rw [hasDirectedPath_def] at hk_path
    induction hk_path with
    | refl => rfl
    | @tail a b _ hab ih =>
      rw [ih, counterexampleNets_adj, decide_eq_true_eq] at hab
      rcases hab with ⟨_, hp⟩; exfalso; fin_cases p <;> revert hp <;> decide
  · intro hip; rw [isLeaderReachable_iff]
    exact ⟨p, by simp, by subst hip; rw [hasDirectedPath_def]⟩

/-- Figure 2 satisfies Assumption 1 part 1 (`IsRealTimeDisconnectedJointlyConnected`). -/
theorem counterexampleNets_isRealTimeDisconnectedJointlyConnected :
    IsRealTimeDisconnectedJointlyConnected counterexampleNets := by
  rw [isRealTimeDisconnectedJointlyConnected_def]
  refine ⟨fun p htree ↦ ?_, ?_⟩
  · rw [hasLeaderSpanningTree_def] at htree
    have h := (counterexampleNets_isLeaderReachable_iff p (p + 1)).mp (htree (p + 1))
    fin_cases p <;> contradiction
  · rw [hasLeaderSpanningTree_def]; intro i; rw [isLeaderReachable_iff]
    refine ⟨i, ?_, by rw [hasDirectedPath_def]⟩
    rw [unionNetwork_pinning]
    exact @decide_eq_true _ Fintype.decidableExistsFintype ⟨i, by simp⟩

/-- Network transformation removes the contaminating edge in every mode of `counterexampleNets`. -/
theorem counterexampleNets_transformNetwork_adj_false (p : Fin 3)
    [DecidablePred (isLeaderReachable (counterexampleNets p))] (i j : Fin 3) :
    (transformNetwork (counterexampleNets p)).adj i j = false := by
  rw [transformNetwork_adj, Bool.eq_false_iff, ne_eq, Bool.and_eq_true,
    transformDelta_eq_true_iff, counterexampleNets_isLeaderReachable_iff,
    counterexampleNets_isLeaderReachable_iff, counterexampleNets_adj, decide_eq_true_eq]
  rintro ⟨⟨_, hj⟩, _, hji⟩; rw [hji] at hj; fin_cases p <;> revert hj <;> decide

/-- Concrete 1D ODE on mode `0` of `counterexampleNets` (`Fig. 2a`): untransformed neighbor `1`
with error `c > 2 * e0` drives `d/dt e_0 > 0` at pinned node `0`, while `transformNetwork`
isolates `0` so `xTrans` solves `IsFixedGainTrajectoryOn` and converges to `0`. -/
theorem counterexampleNets_untransformed_contamination_ode (e0 c : ℝ) (hc : 2 * e0 < c)
    [DecidablePred (isLeaderReachable (counterexampleNets 0))] :
    let G : DirectedCommNetwork (Fin 3) := counterexampleNets 0
    let xL : ℝ → Fin 1 → ℝ := fun _ _ ↦ 0
    let x : Fin 3 → ℝ → Fin 1 → ℝ := fun i t _ ↦
      if i = 0 then c / 2 + (e0 - c / 2) * Real.exp (-2 * t) else if i = 1 then c else 0
    let xTrans : Fin 3 → ℝ → Fin 1 → ℝ := fun i t _ ↦
      if i = 0 then e0 * Real.exp (-t) else if i = 1 then c else 0
    (x 0 0 0 - xL 0 0 = e0 ∧ x 1 0 0 - xL 0 0 = c) ∧
    (∀ t : ℝ, HasDerivAt xL (0 *ᵥ xL t + 0) t ∧
      ∀ i : Fin 3, HasDerivAt (x i)
        ((0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x i t + 0 +
          (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ
            ((∑ j : Fin 3, G.adjMatrix i j • (x j t - x i t)) +
              (if G.pinning i then (1 : ℝ) else 0) • (xL t - x i t))) t) ∧
    (∀ t : ℝ,
      HasDerivAt (fun s ↦ (x 0 s - xL s) 0) ((c - 2 * e0) * Real.exp (-2 * t)) t ∧
      0 < (c - 2 * e0) * Real.exp (-2 * t)) ∧
    IsFixedGainTrajectoryOn (0 : Matrix (Fin 1) (Fin 1) ℝ) (1 : Matrix (Fin 1) (Fin 1) ℝ)
      (fun _ ↦ 0) G (fun _ ↦ 1) 1 Set.univ xL xTrans ∧
    Tendsto (fun t ↦ xTrans 0 t - xL t) atTop (nhds 0) := by
  intro G xL x xTrans
  have hxL_deriv : ∀ t : ℝ, HasDerivAt xL (0 *ᵥ xL t + 0) t := fun t ↦ by
    rw [Matrix.zero_mulVec, zero_add]
    exact hasDerivAt_pi.mpr fun _ ↦ hasDerivAt_const t (0 : ℝ)
  have hderiv_err : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ c / 2 + (e0 - c / 2) * Real.exp (-2 * s))
        ((c - 2 * e0) * Real.exp (-2 * t)) t := fun t ↦ by
    have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (Real.exp (-2 * t) * (-2)) t :=
      (by simpa using (hasDerivAt_id t).const_mul (-2 : ℝ) :
        HasDerivAt (fun s : ℝ ↦ -2 * s) (-2) t).exp
    convert (hasDerivAt_const t (c / 2)).add (hexp.const_mul (e0 - c / 2)) using 1; ring
  have hderiv_trans : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ ↦ e0 * Real.exp (-s)) (-(e0 * Real.exp (-t))) t := fun t ↦ by
    convert ((hasDerivAt_neg t).exp).const_mul e0 using 1; ring
  refine ⟨⟨by simp [x, xL], by simp [x, xL]⟩, fun t ↦ ⟨hxL_deriv t, fun i ↦ ?_⟩,
    fun t ↦ ⟨by simpa [x, xL] using hderiv_err t, mul_pos (sub_pos.mpr hc) (Real.exp_pos _)⟩,
    ?_, ?_⟩
  · rw [hasDerivAt_pi, Fin.forall_fin_one]; fin_cases i <;> dsimp only
    · convert hderiv_err t using 1
      · ext s; simp [x]
      · simp [G, DirectedCommNetwork.adjMatrix_apply, x, xL]; ring
    · convert hasDerivAt_const t c using 1
      · ext s; simp [x]
      · simp [G, DirectedCommNetwork.adjMatrix_apply]
    · convert hasDerivAt_const t (0 : ℝ) using 1
      · ext s; simp [x]
      · simp [G, DirectedCommNetwork.adjMatrix_apply]
  · rw [isFixedGainTrajectoryOn_def]; intro t _
    refine ⟨hxL_deriv t, fun i ↦ ?_⟩
    rw [fixedControlInput_def, neighborSyncSignal_def, hasDerivAt_pi, Fin.forall_fin_one]
    fin_cases i <;> dsimp only
    · convert hderiv_trans t using 1
      · ext s; simp [xTrans]
      · dsimp only [G]
        simp_rw [DirectedCommNetwork.adjMatrix_apply,
          counterexampleNets_transformNetwork_adj_false 0]
        simp [xTrans, xL]
    · convert hasDerivAt_const t c using 1
      · ext s; simp [xTrans]
      · simp [G, DirectedCommNetwork.adjMatrix_apply]
    · convert hasDerivAt_const t (0 : ℝ) using 1
      · ext s; simp [xTrans]
      · simp [G, DirectedCommNetwork.adjMatrix_apply]
  · rw [tendsto_pi_nhds]; intro _
    simpa [xTrans, xL] using
      tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot)

/-- Zero-initial-error specialization (`e0 = 0, c = 2`): `1 - exp (-2 * t)` stays positive
for `t > 0` and converges to `1 ≠ 0`. -/
theorem counterexampleNets_untransformed_diverge_from_zero :
    let x0 : ℝ → ℝ := fun t ↦ 1 - Real.exp (-2 * t)
    x0 0 = 0 ∧ (∀ t : ℝ, 0 < t → 0 < x0 t) ∧ Tendsto x0 atTop (nhds 1) := by
  refine ⟨by norm_num, fun t ht ↦ ?_, ?_⟩
  · linarith [Real.exp_lt_one_iff.mpr (by linarith : -2 * t < 0)]
  · have hlin := tendsto_id.const_mul_atTop_of_neg (by norm_num : (-2 : ℝ) < 0)
    simpa using tendsto_const_nhds.sub (Real.tendsto_exp_atBot.comp hlin)

/-! ### 6. Algorithm 1 (`\label{alg1}`, `IEEE_TAC2022-V2.tex:400-418`) -/

/-- Corrected distributed hop-DP reachability recurrence (`\label{alg1}` line 412 with `0`-hop
identity base `α[0] = I`). -/
def algReach {V : Type*} [Fintype V] [DecidableEq V] (G : DirectedCommNetwork V) :
    ℕ → V → V → Bool
  | 0, i, j => decide (i = j)
  | t + 1, i, j =>
    decide (∃ l : V, (l = i ∨ G.adj i l = true) ∧ algReach G t l j = true)

@[simp] theorem algReach_zero {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) (i j : V) : algReach G 0 i j = decide (i = j) := by rfl

theorem algReach_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) (t : ℕ) (i j : V) : algReach G (t + 1) i j =
    decide (∃ l : V, (l = i ∨ G.adj i l = true) ∧ algReach G t l j = true) := by rfl

theorem algReach_succ_iff {V : Type*} [Fintype V] [DecidableEq V] (G : DirectedCommNetwork V)
    (t : ℕ) (i j : V) :
    algReach G (t + 1) i j = true ↔
      algReach G t i j = true ∨ ∃ l : V, G.adj i l = true ∧ algReach G t l j = true := by
  rw [algReach_succ, decide_eq_true_eq]
  exact ⟨fun ⟨l, h, hl⟩ ↦ h.elim (fun hli ↦ Or.inl (hli ▸ hl)) fun ha ↦ Or.inr ⟨l, ha, hl⟩,
    fun h ↦ h.elim (fun hi ↦ ⟨i, Or.inl rfl, hi⟩) fun ⟨l, ha, hl⟩ ↦ ⟨l, Or.inr ha, hl⟩⟩

/-- Distributed leader-reachability indicator after `t` hops of `algReach`. -/
def algLeaderReach {V : Type*} [Fintype V] [DecidableEq V] (G : DirectedCommNetwork V)
    (t : ℕ) (i : V) : Bool :=
  decide (∃ k : V, G.pinning k = true ∧ algReach G t i k = true)

theorem algLeaderReach_def {V : Type*} [Fintype V] [DecidableEq V] (G : DirectedCommNetwork V)
    (t : ℕ) (i : V) : algLeaderReach G t i =
    decide (∃ k : V, G.pinning k = true ∧ algReach G t i k = true) := by rfl

/-- Distributed filter weight $\delta_{ij}^\sigma$ computed after `t` hops of `algReach`. -/
def algDelta {V : Type*} [Fintype V] [DecidableEq V] (G : DirectedCommNetwork V)
    (t : ℕ) (i j : V) : Bool :=
  algLeaderReach G t i && algLeaderReach G t j

theorem algDelta_def {V : Type*} [Fintype V] [DecidableEq V] (G : DirectedCommNetwork V)
    (t : ℕ) (i j : V) : algDelta G t i j = (algLeaderReach G t i && algLeaderReach G t j) := by
  rfl

/-- Exact hop-bounded matrix-power characterization of `algReach`. -/
theorem algReach_eq_true_iff_exists_pow_pos {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) (t : ℕ) (i j : V) :
    algReach G t i j = true ↔ ∃ l ≤ t, 0 < (G.adjMatrix ^ l) i j := by
  induction t generalizing i with
  | zero =>
    rw [algReach_zero, decide_eq_true_eq]
    refine ⟨fun h ↦ h ▸ ⟨0, le_rfl, by simp [pow_zero]⟩, fun ⟨l, hl, hp⟩ ↦ ?_⟩
    obtain rfl : l = 0 := Nat.le_zero.mp hl
    rw [pow_zero] at hp; by_contra hne; simp [Matrix.one_apply_ne hne] at hp
  | succ t ih =>
    rw [algReach_succ_iff, ih]
    constructor
    · rintro (⟨l, hl, hp⟩ | ⟨u, hiu, hreach⟩)
      · exact ⟨l, Nat.le_succ_of_le hl, hp⟩
      · obtain ⟨l, hl, hp⟩ := (ih u).mp hreach
        exact ⟨l + 1, Nat.succ_le_succ hl, (adjMatrix_pow_succ_pos_iff G l i j).mpr ⟨u, hiu, hp⟩⟩
    · rintro ⟨l, hl, hp⟩
      rcases Nat.eq_zero_or_pos l with rfl | hl_pos
      · exact Or.inl ⟨0, Nat.zero_le t, hp⟩
      · obtain ⟨l', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl_pos.ne'
        obtain ⟨u, hiu, hu⟩ := (adjMatrix_pow_succ_pos_iff G l' i j).mp hp
        exact Or.inr ⟨u, hiu, (ih u).mpr ⟨l', Nat.succ_le_succ_iff.mp hl, hu⟩⟩

/-- Corrected Algorithm 1 converges in `Fintype.card V - 1` steps to `HasDirectedPath`. -/
theorem algReach_card_sub_one_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : DirectedCommNetwork V) (i j : V) :
    algReach G (Fintype.card V - 1) i j = true ↔ HasDirectedPath G j i := by
  rw [algReach_eq_true_iff_exists_pow_pos, hasDirectedPath_iff_exists_pow_pos]
  have hcard : 0 < Fintype.card V := Fintype.card_pos
  exact ⟨fun ⟨l, hl, h⟩ ↦ ⟨l, by omega, h⟩, fun ⟨l, hl, h⟩ ↦ ⟨l, by omega, h⟩⟩

/-- Corrected Algorithm 1 recovers `isLeaderReachable` in `Fintype.card V - 1` steps. -/
theorem algLeaderReach_card_sub_one_eq_true_iff {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : DirectedCommNetwork V) (i : V) :
    algLeaderReach G (Fintype.card V - 1) i = true ↔ isLeaderReachable G i := by
  rw [algLeaderReach_def, decide_eq_true_eq, isLeaderReachable_iff]
  simp_rw [algReach_card_sub_one_eq_true_iff]

/-- Corrected Algorithm 1 recovers `transformDelta` in `Fintype.card V - 1` steps. -/
theorem algDelta_card_sub_one_eq_transformDelta {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] (G : DirectedCommNetwork V) [DecidablePred (isLeaderReachable G)]
    (i j : V) : algDelta G (Fintype.card V - 1) i j = transformDelta G i j := by
  rw [Bool.eq_iff_iff, algDelta_def, Bool.and_eq_true, transformDelta_eq_true_iff,
    algLeaderReach_card_sub_one_eq_true_iff, algLeaderReach_card_sub_one_eq_true_iff]

/-- Literal Algorithm 1 (`IEEE_TAC2022-V2.tex:406-413`) initialized at `α[1] = G.adj` with no
0-hop self-reachability check and multiplying by `α[1]` at line 412. -/
def literalAlgReach {V : Type*} [Fintype V] [DecidableEq V] (G : DirectedCommNetwork V) :
    ℕ → V → V → Bool
  | 0, _, _ => false
  | 1, i, j => G.adj i j
  | t + 2, i, j =>
    decide (∃ l : V, (l = i ∨ G.adj i l = true) ∧ G.adj i l = true ∧
      literalAlgReach G (t + 1) l j = true)

private theorem literalAlgReach_succ_succ {V : Type*} [Fintype V] [DecidableEq V]
    (G : DirectedCommNetwork V) (t : ℕ) (i j : V) : literalAlgReach G (t + 2) i j =
    decide (∃ l : V, (l = i ∨ G.adj i l = true) ∧ G.adj i l = true ∧
      literalAlgReach G (t + 1) l j = true) := by rfl

/-- On `calExampleNet`, node `0` is pinned, yet literal Algorithm 1 step 1 (`α[1] = G.adj`) fails
to detect node `0`, and `literalAlgReach` remains `false` at node `0` for all `t`. -/
theorem calExampleNet_literalAlg1_step1_fails :
    calExampleNet.pinning 0 = true ∧ isLeaderReachable calExampleNet 0 ∧
      (¬ ∃ j : Fin 4, calExampleNet.pinning j = true ∧ calExampleNet.adj 0 j = true) ∧
      ∀ (t : ℕ) (j : Fin 4), literalAlgReach calExampleNet t 0 j = false := by
  refine ⟨by simp, (calExampleNet_isLeaderReachable_iff 0).mpr (Or.inl rfl), ?_, ?_⟩
  · rintro ⟨j, hj_pin, hj_adj⟩; fin_cases j <;> simp at hj_pin hj_adj
  · intro t j; rcases t with _ | _ | t
    · rfl
    · change calExampleNet.adj 0 j = false; fin_cases j <;> decide
    · rw [literalAlgReach_succ_succ, decide_eq_false_iff_not]
      rintro ⟨l, _, hl, _⟩; fin_cases l <;> simp at hl

end
end
end Papers.arxiv_2604_23203
