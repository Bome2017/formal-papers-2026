module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yicheng Pan, Ruisong Zhou, Haijun Zou,
   Tianyou Li, Zaiwen Wen, "Learning to Solve the Quadratic Assignment Problem with Warm-Started
   MCMC Finetuning", arXiv:2604.20109 (v1), https://arxiv.org/abs/2604.20109. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20109.QAP
public import PaperLib.Combinatorics.SimpleGraph.Bandwidth.Basic
public import PaperLib.Optimization.Conic.SymmetricBarrier
public import PaperLib.Analysis.Toeplitz.Basic
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix

/-!
# Bandwidth Minimization via Sequence of QAPs and Bi-PLMA Bisection

Formalization under standard Lean axioms of the graph-to-matrix bandwidth equivalence, Toeplitz
QAP reduction, monotone feasibility criterion, and Bi-PLMA bisection algorithm:

1. **Graph bandwidth and matrix bandwidth equivalence**: `permGraphBandwidth`,
   `permGraphBandwidth_eq_matrixBandwidth`,
   `simpleGraph_hasBandwidthLe_iff_exists_matrixBandwidth_le`,
   and `simpleGraph_bandwidth_eq_sInf_matrixBandwidth`.
2. **Symmetric Toeplitz matrix $B_m$ and QAP value $h(m)$**: `bmToeplitz` (via canonical
   `Matrix.toeplitz`), `bmQapVal`, `bmQapVal_eq_minKoopmansBeckmann`, `bmQapVal_nonneg`,
   `bmQapVal_anti`, `bmQapVal_eq_zero_iff_exists_matrixBandwidth_le`,
   `bmQapVal_eq_zero_iff_bandwidth_le`, `sInf_bmQapVal_eq_zero_eq_bandwidth`, and
   `eq_bandwidth_iff_unique_bm_min`.
3. **Bi-PLMA bisection algorithm and edgeless-graph boundary discrepancy**: `biPlmaStep`,
   `biPlmaLoop`, invariant and termination proofs, `biPlmaLoop_eq_bandwidth` /
   `biPlmaLoop_eq_bandwidth_of_ne_bot` (for `1 ≤ G.bandwidth` / `G ≠ ⊥`), explicit counterexample
   `erratum_biPlmaLoop_bot_counterexample` for edgeless graphs (`2 ≤ n`), repaired
   `biPlmaExact_eq_bandwidth`, and concrete `Fin 4` witnesses on `pathGraph 4` and `cycleGraph 4`.
-/

public section

namespace Papers.arxiv_2604_20109

open Finset
open scoped Matrix

/-! ### Graph bandwidth and matrix bandwidth equivalence -/

section BandwidthEquivalence

/-- Bandwidth of a simple graph `G : SimpleGraph (Fin n)` under vertex labeling
`π : Equiv.Perm (Fin n)`: $\max_{(i,j) \in E} |\pi(i) - \pi(j)|$ (and `0` if `E = ∅`). -/
noncomputable def permGraphBandwidth {n : ℕ} (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) : ℕ :=
  let _ := Classical.propDecidable
  Finset.univ.sup fun p : Fin n × Fin n ↦
    if G.Adj p.1 p.2 then Int.natAbs ((π p.1 : ℤ) - (π p.2 : ℤ)) else 0

/-- Function-level definition of `permGraphBandwidth`. -/
theorem permGraphBandwidth_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    permGraphBandwidth G = fun π ↦
      let _ := Classical.propDecidable
      Finset.univ.sup fun p : Fin n × Fin n ↦
        if G.Adj p.1 p.2 then Int.natAbs ((π p.1 : ℤ) - (π p.2 : ℤ)) else 0 := by rfl

/-- Evaluation formula for `permGraphBandwidth`. -/
@[simp, grind =]
theorem permGraphBandwidth_apply {n : ℕ} (G : SimpleGraph (Fin n)) (π : Equiv.Perm (Fin n)) :
    permGraphBandwidth G π =
      let _ := Classical.propDecidable
      Finset.univ.sup fun p : Fin n × Fin n ↦
        if G.Adj p.1 p.2 then Int.natAbs ((π p.1 : ℤ) - (π p.2 : ℤ)) else 0 := by rfl

/-- Characterization of `permGraphBandwidth G π ≤ m`. -/
theorem permGraphBandwidth_le_iff {n : ℕ} (G : SimpleGraph (Fin n))
    (π : Equiv.Perm (Fin n)) {m : ℕ} :
    permGraphBandwidth G π ≤ m ↔
      ∀ i j : Fin n, G.Adj i j → Int.natAbs ((π i : ℤ) - (π j : ℤ)) ≤ m := by
  classical
  rw [permGraphBandwidth_apply, Finset.sup_le_iff]
  refine ⟨fun h i j hij ↦ by simpa [hij] using h (i, j) (Finset.mem_univ _), fun h p _ ↦ ?_⟩
  split_ifs with hp
  · exact h p.1 p.2 hp
  · exact Nat.zero_le m

/-- Permutation-matrix conjugation `σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ` coincides with
`Matrix.permuteMatrix σ A`. -/
theorem permMatrix_mul_mul_transpose_eq_permuteMatrix {n : Type*} [Fintype n] [DecidableEq n]
    (σ : Equiv.Perm n) (A : Matrix n n ℝ) :
    σ.permMatrix ℝ * A * (σ.permMatrix ℝ)ᵀ = Matrix.permuteMatrix σ A := by
  ext i j
  rw [QuadraticAssignment.permMatrix_mul_mul_transpose_permMatrix_apply, Matrix.permuteMatrix_apply]

/-- Graph bandwidth under `π` equals the matrix bandwidth of `Matrix.permuteMatrix π⁻¹ A`. -/
theorem permGraphBandwidth_eq_matrixBandwidth {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (π : Equiv.Perm (Fin n)) :
    permGraphBandwidth G π = (Matrix.permuteMatrix π⁻¹ (G.adjMatrix ℝ)).bandwidth := by
  refine le_antisymm ?_ ?_
  · rw [permGraphBandwidth_le_iff]
    intro i j hij
    have hnz : Matrix.permuteMatrix π⁻¹ (G.adjMatrix ℝ) (π i) (π j) ≠ 0 := by
      simp [Matrix.permuteMatrix_apply, SimpleGraph.adjMatrix_apply, hij]
    exact Matrix.bandwidth_le_iff.mp le_rfl (π i) (π j) hnz
  · rw [Matrix.bandwidth_le_iff]
    intro i j hnz
    simp only [Matrix.permuteMatrix_apply, SimpleGraph.adjMatrix_apply, ne_eq,
      ite_eq_right_iff, one_ne_zero, imp_false, Classical.not_not] at hnz
    have hle := (permGraphBandwidth_le_iff G π).mp le_rfl (π⁻¹ i) (π⁻¹ j) hnz
    simpa using hle

/-- Graph bandwidth under `π` equals the matrix bandwidth of
`π⁻¹.permMatrix ℝ * G.adjMatrix ℝ * (π⁻¹.permMatrix ℝ)ᵀ`. -/
theorem permGraphBandwidth_eq_permMatrix_bandwidth {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (π : Equiv.Perm (Fin n)) :
    permGraphBandwidth G π =
      (π⁻¹.permMatrix ℝ * G.adjMatrix ℝ * (π⁻¹.permMatrix ℝ)ᵀ).bandwidth := by
  rw [permMatrix_mul_mul_transpose_eq_permuteMatrix, permGraphBandwidth_eq_matrixBandwidth]

/-- `G.HasBandwidthLe m` holds iff some permutation achieves `permGraphBandwidth G π ≤ m`. -/
theorem simpleGraph_hasBandwidthLe_iff_exists_permGraphBandwidth_le {n : ℕ}
    (G : SimpleGraph (Fin n)) (m : ℕ) :
    G.HasBandwidthLe m ↔ ∃ π : Equiv.Perm (Fin n), permGraphBandwidth G π ≤ m := by
  rw [SimpleGraph.hasBandwidthLe_iff]
  constructor
  · rintro ⟨k, v, hv⟩
    have hkn : k = n := by simpa using Fintype.card_congr v
    subst k
    refine ⟨v.symm, (permGraphBandwidth_le_iff G v.symm).mpr fun i j hij ↦ ?_⟩
    have hadj : G.Adj (v (v.symm i)) (v (v.symm j)) := by simpa using hij
    exact hv hadj
  · rintro ⟨π, hπ⟩
    refine ⟨n, π⁻¹, fun i j hij ↦ ?_⟩
    have hle := (permGraphBandwidth_le_iff G π).mp hπ (π⁻¹ i) (π⁻¹ j) hij
    simpa using hle

/-- `G.HasBandwidthLe m` holds iff some permutation matrix achieves matrix bandwidth `≤ m`. -/
theorem simpleGraph_hasBandwidthLe_iff_exists_matrixBandwidth_le {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) :
    G.HasBandwidthLe m ↔
      ∃ σ : Equiv.Perm (Fin n), (Matrix.permuteMatrix σ (G.adjMatrix ℝ)).bandwidth ≤ m := by
  rw [simpleGraph_hasBandwidthLe_iff_exists_permGraphBandwidth_le]
  constructor
  · rintro ⟨π, hπ⟩
    exact ⟨π⁻¹, by rwa [← permGraphBandwidth_eq_matrixBandwidth]⟩
  · rintro ⟨σ, hσ⟩
    refine ⟨σ⁻¹, ?_⟩
    rw [permGraphBandwidth_eq_matrixBandwidth, inv_inv]
    exact hσ

/-- `G.HasBandwidthLe m` holds iff some permutation conjugation `P A Pᵀ` has bandwidth `≤ m`. -/
theorem simpleGraph_hasBandwidthLe_iff_exists_permMatrix_bandwidth_le {n : ℕ}
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (m : ℕ) :
    G.HasBandwidthLe m ↔
      ∃ σ : Equiv.Perm (Fin n),
        (σ.permMatrix ℝ * G.adjMatrix ℝ * (σ.permMatrix ℝ)ᵀ).bandwidth ≤ m := by
  simp_rw [permMatrix_mul_mul_transpose_eq_permuteMatrix]
  exact simpleGraph_hasBandwidthLe_iff_exists_matrixBandwidth_le G m

/-- `G.bandwidth` equals the minimum achievable `permGraphBandwidth G π`. -/
theorem simpleGraph_bandwidth_eq_sInf_permGraphBandwidth {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.bandwidth = sInf (Set.range (permGraphBandwidth G)) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨π, rfl⟩
    exact SimpleGraph.bandwidth_le_iff.mpr
      ((simpleGraph_hasBandwidthLe_iff_exists_permGraphBandwidth_le G _).mpr ⟨π, le_rfl⟩)
  · obtain ⟨π, hπ⟩ :=
      (simpleGraph_hasBandwidthLe_iff_exists_permGraphBandwidth_le G G.bandwidth).mp
        G.hasBandwidthLe_bandwidth
    exact (Nat.sInf_le (⟨π, rfl⟩ :
      permGraphBandwidth G π ∈ Set.range (permGraphBandwidth G))).trans hπ

/-- `G.bandwidth` equals the infimum of `k` admitting a matrix permutation of bandwidth `≤ k`. -/
theorem simpleGraph_bandwidth_eq_sInf_matrixBandwidth {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    G.bandwidth =
      sInf {k : ℕ | ∃ σ : Equiv.Perm (Fin n),
        (Matrix.permuteMatrix σ (G.adjMatrix ℝ)).bandwidth ≤ k} := by
  rw [SimpleGraph.bandwidth_def]
  congr 1
  ext k
  exact simpleGraph_hasBandwidthLe_iff_exists_matrixBandwidth_le G k

end BandwidthEquivalence

/-! ### Symmetric Toeplitz matrix $B_m$ and QAP reformulation $h(m)$ -/

section ToeplitzQAP

/-- Symmetric Toeplitz matrix $B_m \in \mathbb{R}^{n \times n}$ with entries
$(B_m)_{ij} = \max\{|i - j| - m, 0\}$, constructed via canonical `Matrix.toeplitz`. -/
noncomputable def bmToeplitz (n m : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.toeplitz n (fun d : ℤ ↦ max ((d.natAbs : ℝ) - (m : ℝ)) 0)

/-- Definitional equality for `bmToeplitz`. -/
theorem bmToeplitz_def (n m : ℕ) :
    bmToeplitz n m = Matrix.toeplitz n (fun d : ℤ ↦ max ((d.natAbs : ℝ) - (m : ℝ)) 0) := by rfl

/-- Entrywise evaluation formula for `bmToeplitz`. -/
@[simp, grind =]
theorem bmToeplitz_apply (n m : ℕ) (i j : Fin n) :
    bmToeplitz n m i j = max ((Int.natAbs ((i : ℤ) - (j : ℤ)) : ℝ) - (m : ℝ)) 0 := by rfl

/-- `bmToeplitz n m` satisfies `Matrix.IsToeplitz`. -/
theorem bmToeplitz_isToeplitz (n m : ℕ) : (bmToeplitz n m).IsToeplitz :=
  Matrix.isToeplitz_toeplitz n _

/-- The Toeplitz matrix `bmToeplitz n m` is symmetric. -/
theorem bmToeplitz_isSymm (n m : ℕ) : (bmToeplitz n m).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, bmToeplitz_apply]
  rw [← Int.natAbs_neg, neg_sub]

/-- Every entry of `bmToeplitz n m` is nonnegative. -/
theorem bmToeplitz_nonneg (n m : ℕ) (i j : Fin n) : 0 ≤ bmToeplitz n m i j := by
  rw [bmToeplitz_apply]
  exact le_max_right _ _

/-- Diagonal entries of `bmToeplitz n m` vanish. -/
theorem bmToeplitz_diag (n m : ℕ) (i : Fin n) : bmToeplitz n m i i = 0 := by
  simp [bmToeplitz_apply]

/-- Antitonicity of `bmToeplitz n m` in the bandwidth threshold `m`. -/
theorem bmToeplitz_anti {n m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (i j : Fin n) :
    bmToeplitz n m₂ i j ≤ bmToeplitz n m₁ i j := by
  rw [bmToeplitz_apply, bmToeplitz_apply]
  exact max_le_max_right 0 (sub_le_sub_left (Nat.cast_le.mpr hm) _)

/-- `(bmToeplitz n m) i j = 0` iff `|i - j| ≤ m`. -/
theorem bmToeplitz_eq_zero_iff {n m : ℕ} {i j : Fin n} :
    bmToeplitz n m i j = 0 ↔ Int.natAbs ((i : ℤ) - (j : ℤ)) ≤ m := by
  rw [bmToeplitz_apply, max_eq_right_iff, sub_nonpos, Nat.cast_le]

/-- `0 < (bmToeplitz n m) i j` iff `m < |i - j|`. -/
theorem bmToeplitz_pos_iff {n m : ℕ} {i j : Fin n} :
    0 < bmToeplitz n m i j ↔ m < Int.natAbs ((i : ℤ) - (j : ℤ)) := by
  rw [bmToeplitz_apply, lt_max_iff, lt_self_iff_false, or_false, sub_pos, Nat.cast_lt]

private lemma adjMatrix_eq_classical {n : ℕ} (G : SimpleGraph (Fin n)) [inst : DecidableRel G.Adj] :
    @SimpleGraph.adjMatrix ℝ (Fin n) G (fun _ _ ↦ Classical.propDecidable _) _ _ =
      @SimpleGraph.adjMatrix ℝ (Fin n) G inst _ _ := by
  ext i j
  by_cases h : G.Adj i j <;> simp [SimpleGraph.adjMatrix_apply, h]

/-- QAP objective value $h(m) = \min_{X \in \Pi_n} \langle B_m, X A X^{\mathsf{T}} \rangle$
for the bandwidth minimization subproblem at threshold `m`. -/
noncomputable def bmQapVal {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : ℝ :=
  let _ := Classical.propDecidable
  sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦
    qapFrobeniusCost (bmToeplitz n m) (G.adjMatrix ℝ) (σ.permMatrix ℝ))

/-- Function-level definition of `bmQapVal`. -/
theorem bmQapVal_def {n : ℕ} (G : SimpleGraph (Fin n)) :
    bmQapVal G = fun m ↦
      let _ := Classical.propDecidable
      sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦
        qapFrobeniusCost (bmToeplitz n m) (G.adjMatrix ℝ) (σ.permMatrix ℝ)) := by rfl

/-- Evaluation formula for `bmQapVal`. -/
@[simp, grind =]
theorem bmQapVal_apply {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    bmQapVal G m =
      let _ := Classical.propDecidable
      sInf (Set.range fun σ : Equiv.Perm (Fin n) ↦
        qapFrobeniusCost (bmToeplitz n m) (G.adjMatrix ℝ) (σ.permMatrix ℝ)) := by rfl

/-- Equivalence between `bmQapVal G m` and the minimum Koopmans–Beckmann QAP cost for
`(bmToeplitz n m, G.adjMatrix ℝ)`. -/
theorem bmQapVal_eq_minKoopmansBeckmann {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (m : ℕ) :
    bmQapVal G m =
      sInf (Set.range (QuadraticAssignment.koopmansBeckmannCost (bmToeplitz n m)
        (G.adjMatrix ℝ))) := by
  rw [bmQapVal_apply]
  dsimp only
  rw [adjMatrix_eq_classical G]
  simp_rw [qapFrobeniusCost_permMatrix]

/-- Equivalence between `bmQapVal G m` and `QuadraticAssignment.minQuadAssignmentCost`. -/
theorem bmQapVal_eq_minQuadAssignmentCost {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (m : ℕ) :
    bmQapVal G m =
      QuadraticAssignment.minQuadAssignmentCost
        (fun i k j l ↦ bmToeplitz n m i k * (G.adjMatrix ℝ) j l) := by
  rw [bmQapVal_eq_minKoopmansBeckmann,
    QuadraticAssignment.sInf_range_koopmansBeckmannCost_eq_minQuadAssignmentCost]

private lemma adjMatrix_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (i j : Fin n) : 0 ≤ (G.adjMatrix ℝ) i j := by
  rw [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

/-- For all `G` and `m`, `0 ≤ bmQapVal G m`. -/
theorem bmQapVal_nonneg {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) : 0 ≤ bmQapVal G m := by
  classical
  rw [bmQapVal_eq_minQuadAssignmentCost]
  exact QuadraticAssignment.minQuadAssignmentCost_nonneg fun i k j l ↦
    mul_nonneg (bmToeplitz_nonneg n m i k) (adjMatrix_nonneg G j l)

/-- `bmQapVal G m` is antitone (non-increasing) in the bandwidth threshold `m`. -/
theorem bmQapVal_anti {n : ℕ} (G : SimpleGraph (Fin n)) {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) :
    bmQapVal G m₂ ≤ bmQapVal G m₁ := by
  classical
  rw [bmQapVal_eq_minQuadAssignmentCost, bmQapVal_eq_minQuadAssignmentCost]
  exact QuadraticAssignment.minQuadAssignmentCost_mono fun i k j l ↦
    mul_le_mul_of_nonneg_right (bmToeplitz_anti hm i k) (adjMatrix_nonneg G j l)

private lemma koopmansBeckmann_bm_eq_zero_iff {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (m : ℕ) (σ : Equiv.Perm (Fin n)) :
    QuadraticAssignment.koopmansBeckmannCost (bmToeplitz n m) (G.adjMatrix ℝ) σ = 0 ↔
      (Matrix.permuteMatrix σ (G.adjMatrix ℝ)).bandwidth ≤ m := by
  rw [QuadraticAssignment.koopmansBeckmannCost_eq_sum]
  have hrow : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      0 ≤ ∑ k : Fin n, bmToeplitz n m i k * (G.adjMatrix ℝ) (σ i) (σ k) := fun i _ ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (bmToeplitz_nonneg n m i k) (adjMatrix_nonneg G _ _)
  rw [Finset.sum_eq_zero_iff_of_nonneg hrow]
  simp only [Finset.mem_univ, forall_true_left]
  have hcol : ∀ i,
      (∑ k : Fin n, bmToeplitz n m i k * (G.adjMatrix ℝ) (σ i) (σ k) = 0) ↔
        ∀ k : Fin n, bmToeplitz n m i k * (G.adjMatrix ℝ) (σ i) (σ k) = 0 := fun i ↦ by
    rw [Finset.sum_eq_zero_iff_of_nonneg (fun k _ ↦
      mul_nonneg (bmToeplitz_nonneg n m i k) (adjMatrix_nonneg G _ _))]
    simp only [Finset.mem_univ, forall_true_left]
  simp_rw [hcol, mul_eq_zero, bmToeplitz_eq_zero_iff]
  rw [Matrix.bandwidth_le_iff]
  refine ⟨fun h i k hik ↦ (h i k).resolve_right ?_, fun h i k ↦ ?_⟩
  · simpa [Matrix.permuteMatrix_apply] using hik
  · by_cases hik : Matrix.permuteMatrix σ (G.adjMatrix ℝ) i k = 0
    · exact Or.inr (by simpa [Matrix.permuteMatrix_apply] using hik)
    · exact Or.inl (h i k hik)

/-- **Exact QAP-to-bandwidth equivalence**: `h(m) = 0` iff there exists a permutation matrix
such that the permuted adjacency matrix has bandwidth at most `m`. -/
theorem bmQapVal_eq_zero_iff_exists_matrixBandwidth_le {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (m : ℕ) :
    bmQapVal G m = 0 ↔
      ∃ σ : Equiv.Perm (Fin n), (Matrix.permuteMatrix σ (G.adjMatrix ℝ)).bandwidth ≤ m := by
  constructor
  · intro h0
    rw [bmQapVal_eq_minQuadAssignmentCost] at h0
    obtain ⟨σ, hσ⟩ :=
      QuadraticAssignment.exists_quadAssignmentCost_eq_minQuadAssignmentCost
        (fun i k j l ↦ bmToeplitz n m i k * (G.adjMatrix ℝ) j l)
    rw [← QuadraticAssignment.koopmansBeckmannCost_eq_quadAssignmentCost] at hσ
    exact ⟨σ, (koopmansBeckmann_bm_eq_zero_iff G m σ).mp (hσ.trans h0)⟩
  · rintro ⟨σ, hσ⟩
    have hcost : QuadraticAssignment.koopmansBeckmannCost (bmToeplitz n m) (G.adjMatrix ℝ) σ =
        0 := (koopmansBeckmann_bm_eq_zero_iff G m σ).mpr hσ
    have hle : bmQapVal G m ≤ 0 := by
      rw [bmQapVal_eq_minQuadAssignmentCost, ← hcost,
        QuadraticAssignment.koopmansBeckmannCost_eq_quadAssignmentCost]
      exact QuadraticAssignment.minQuadAssignmentCost_le _ σ
    exact le_antisymm hle (bmQapVal_nonneg G m)

/-- **Graph bandwidth feasibility equivalence**: `h(m) = 0` iff `G.bandwidth ≤ m`. -/
theorem bmQapVal_eq_zero_iff_bandwidth_le {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    bmQapVal G m = 0 ↔ G.bandwidth ≤ m := by
  classical
  rw [bmQapVal_eq_zero_iff_exists_matrixBandwidth_le,
    ← simpleGraph_hasBandwidthLe_iff_exists_matrixBandwidth_le, SimpleGraph.bandwidth_le_iff]

/-- If `G.bandwidth ≤ m`, then `bmQapVal G m = 0`. -/
theorem bmQapVal_eq_zero_of_bandwidth_le {n : ℕ} (G : SimpleGraph (Fin n)) {m : ℕ}
    (hm : G.bandwidth ≤ m) : bmQapVal G m = 0 :=
  (bmQapVal_eq_zero_iff_bandwidth_le G m).mpr hm

/-- If `m < G.bandwidth`, then `0 < bmQapVal G m`. -/
theorem bmQapVal_pos_of_lt_bandwidth {n : ℕ} (G : SimpleGraph (Fin n)) {m : ℕ}
    (hm : m < G.bandwidth) : 0 < bmQapVal G m := by
  refine lt_of_le_of_ne (bmQapVal_nonneg G m) (fun h0 ↦ ?_)
  have hle := (bmQapVal_eq_zero_iff_bandwidth_le G m).mp h0.symm
  omega

/-- Strict positivity characterization: `0 < bmQapVal G m` iff `m < G.bandwidth`. -/
theorem bmQapVal_pos_iff_lt_bandwidth {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    0 < bmQapVal G m ↔ m < G.bandwidth :=
  ⟨fun hpos ↦ not_le.mp fun hle ↦ hpos.ne' (bmQapVal_eq_zero_of_bandwidth_le G hle),
    bmQapVal_pos_of_lt_bandwidth G⟩

/-- **BM reformulation as smallest zero**: `sInf {m | h(m) = 0} = G.bandwidth`. -/
theorem sInf_bmQapVal_eq_zero_eq_bandwidth {n : ℕ} (G : SimpleGraph (Fin n)) :
    sInf {m : ℕ | bmQapVal G m = 0} = G.bandwidth := by
  simp_rw [bmQapVal_eq_zero_iff_bandwidth_le]
  exact le_antisymm (Nat.sInf_le (show G.bandwidth ≤ G.bandwidth from le_rfl))
    (le_csInf ⟨G.bandwidth, Set.mem_ofPred.mpr le_rfl⟩ fun _ hm ↦ hm)

/-- **Uniqueness of the optimal bandwidth**: `m = G.bandwidth` iff `m` minimizes
`{m' | h(m') = 0}`. -/
theorem eq_bandwidth_iff_unique_bm_min {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    m = G.bandwidth ↔ bmQapVal G m = 0 ∧ ∀ m', bmQapVal G m' = 0 → m ≤ m' := by
  simp_rw [bmQapVal_eq_zero_iff_bandwidth_le]
  exact ⟨fun hm ↦ hm ▸ ⟨le_rfl, fun _ h ↦ h⟩, fun ⟨h1, h2⟩ ↦ le_antisymm (h2 _ le_rfl) h1⟩

/-- Monotone feasibility characterization: `m = G.bandwidth` iff `h(m) = 0` and `h(m') > 0` for all
`m' < m`. -/
theorem eq_bandwidth_iff_bmQapVal_zero_and_pos_below {n : ℕ} (G : SimpleGraph (Fin n)) (m : ℕ) :
    m = G.bandwidth ↔ bmQapVal G m = 0 ∧ ∀ m' < m, 0 < bmQapVal G m' := by
  refine ⟨fun hm ↦ hm ▸ ⟨bmQapVal_eq_zero_of_bandwidth_le G le_rfl,
    fun _ hm' ↦ bmQapVal_pos_of_lt_bandwidth G hm'⟩, fun ⟨h0, hpos⟩ ↦ ?_⟩
  have hle : G.bandwidth ≤ m := (bmQapVal_eq_zero_iff_bandwidth_le G m).mp h0
  by_contra hne
  have hlt : G.bandwidth < m := lt_of_le_of_ne hle (Ne.symm hne)
  exact (hpos G.bandwidth hlt).ne' (bmQapVal_eq_zero_of_bandwidth_le G le_rfl)

/-- For any simple graph on `Fin n`, `G.bandwidth ≤ n - 1`. -/
theorem bandwidth_le_sub_one {n : ℕ} (G : SimpleGraph (Fin n)) :
    G.bandwidth ≤ n - 1 :=
  SimpleGraph.bandwidth_le_iff.mpr (by simpa using G.hasBandwidthLe_card_sub_one)

/-- On a nonempty vertex set `Fin n` (`0 < n`), `G.bandwidth ∈ Set.Ico 0 n`. -/
theorem bandwidth_mem_Ico_of_pos {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n) :
    G.bandwidth ∈ Set.Ico 0 n :=
  ⟨Nat.zero_le _, Nat.lt_of_le_pred hn (bandwidth_le_sub_one G)⟩

/-- `1 ≤ G.bandwidth` holds iff `G ≠ ⊥`. -/
theorem one_le_bandwidth_iff_ne_bot {n : ℕ} (G : SimpleGraph (Fin n)) :
    1 ≤ G.bandwidth ↔ G ≠ ⊥ := by
  have h0 : G.bandwidth = 0 ↔ G = ⊥ := by
    rw [← Nat.le_zero, SimpleGraph.bandwidth_le_iff, SimpleGraph.hasBandwidthLe_iff]
    constructor
    · rintro ⟨k, v, hv⟩
      ext a b
      simp only [SimpleGraph.bot_adj, iff_false]
      intro hab
      have hab' : G.Adj (v (v.symm a)) (v (v.symm b)) := by simpa using hab
      have hle := hv hab'
      have hne : v.symm a ≠ v.symm b := v.symm.injective.ne (G.ne_of_adj hab)
      have hval : (v.symm a).val ≠ (v.symm b).val := Fin.val_injective.ne hne
      omega
    · rintro rfl
      exact ⟨n, Equiv.refl (Fin n), fun _ _ h ↦ False.elim h⟩
  rw [Nat.one_le_iff_ne_zero, not_iff_not, h0]

end ToeplitzQAP

/-! ### Bi-PLMA bisection algorithm -/

section Bisection

/-- Single bisection update of Bi-PLMA: computes
$m = \lceil (\underline{m} + \overline{m}) / 2 \rceil$ and returns `(m, hi)` when `h m > 0`
or `(lo, m)` when `h m ≤ 0`. -/
noncomputable def biPlmaStep (h : ℕ → ℝ) (lo hi : ℕ) : ℕ × ℕ :=
  let _ := Classical.propDecidable
  let m := (lo + hi + 1) / 2
  if 0 < h m then (m, hi) else (lo, m)

/-- Function-level definition of `biPlmaStep`. -/
theorem biPlmaStep_def (h : ℕ → ℝ) (lo : ℕ) :
    biPlmaStep h lo = fun hi ↦
      let _ := Classical.propDecidable
      let m := (lo + hi + 1) / 2
      if 0 < h m then (m, hi) else (lo, m) := by rfl

/-- Evaluation formula for `biPlmaStep`. -/
@[simp, grind =]
theorem biPlmaStep_apply (h : ℕ → ℝ) (lo hi : ℕ) :
    biPlmaStep h lo hi =
      let _ := Classical.propDecidable
      let m := (lo + hi + 1) / 2
      if 0 < h m then (m, hi) else (lo, m) := by rfl

/-- When `1 < hi - lo`, `biPlmaStep` strictly decreases the interval length `hi - lo`. -/
theorem biPlmaStep_measure_lt {h : ℕ → ℝ} {lo hi : ℕ} (hgt : 1 < hi - lo) :
    (biPlmaStep h lo hi).2 - (biPlmaStep h lo hi).1 < hi - lo := by
  classical
  rw [biPlmaStep_apply]
  dsimp only
  split_ifs <;> omega

/-- `biPlmaStep` preserves the strict-lower / weak-upper bracket `lo < mStar ∧ mStar ≤ hi`
under a monotone feasibility criterion `h m = 0 ↔ mStar ≤ m` with `0 ≤ h m`. -/
theorem biPlmaStep_invariant {h : ℕ → ℝ} {mStar lo hi : ℕ}
    (hcrit : ∀ m, h m = 0 ↔ mStar ≤ m) (hnonneg : ∀ m, 0 ≤ h m)
    (hbracket : lo < mStar ∧ mStar ≤ hi) :
    (biPlmaStep h lo hi).1 < mStar ∧ mStar ≤ (biPlmaStep h lo hi).2 := by
  classical
  rw [biPlmaStep_apply]
  dsimp only
  split_ifs with hpos
  · refine ⟨?_, hbracket.2⟩
    by_contra! hle
    exact hpos.ne' ((hcrit _).mpr hle)
  · refine ⟨hbracket.1, (hcrit _).mp ?_⟩
    exact le_antisymm (not_lt.mp hpos) (hnonneg _)

/-- Bi-PLMA bisection loop iterating `biPlmaStep` while `1 < hi - lo` and returning `hi`. -/
noncomputable def biPlmaLoop (h : ℕ → ℝ) (lo hi : ℕ) : ℕ :=
  if _hgt : 1 < hi - lo then
    let next := biPlmaStep h lo hi
    biPlmaLoop h next.1 next.2
  else
    hi
termination_by hi - lo
decreasing_by
  exact biPlmaStep_measure_lt _hgt

/-- Function-level definition of `biPlmaLoop`. -/
theorem biPlmaLoop_def (h : ℕ → ℝ) (lo : ℕ) :
    biPlmaLoop h lo = fun hi ↦
      if 1 < hi - lo then
        let next := biPlmaStep h lo hi
        biPlmaLoop h next.1 next.2
      else
        hi := by
  funext hi
  rw [biPlmaLoop, dite_eq_ite]

/-- Unfolding formula for `biPlmaLoop`. -/
theorem biPlmaLoop_apply (h : ℕ → ℝ) (lo hi : ℕ) :
    biPlmaLoop h lo hi =
      if 1 < hi - lo then
        let next := biPlmaStep h lo hi
        biPlmaLoop h next.1 next.2
      else
        hi := by
  rw [biPlmaLoop, dite_eq_ite]

/-- Base case: when `hi - lo ≤ 1`, `biPlmaLoop h lo hi` terminates immediately returning `hi`. -/
@[simp, grind =]
theorem biPlmaLoop_of_le (h : ℕ → ℝ) {lo hi : ℕ} (hle : hi - lo ≤ 1) :
    biPlmaLoop h lo hi = hi := by
  rw [biPlmaLoop_apply, ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr hle))]

/-- Step unfolding: when `1 < hi - lo`, `biPlmaLoop` recurses via `biPlmaStep`. -/
theorem biPlmaLoop_of_lt (h : ℕ → ℝ) {lo hi : ℕ} (hgt : 1 < hi - lo) :
    biPlmaLoop h lo hi = biPlmaLoop h (biPlmaStep h lo hi).1 (biPlmaStep h lo hi).2 := by
  rw [biPlmaLoop_apply, ite_eq_left_iff.mpr (fun hle ↦ absurd hgt hle)]

/-- Correctness of `biPlmaLoop` for any nonnegative monotone feasibility criterion bracketing
`lo < mStar ∧ mStar ≤ hi`. -/
theorem biPlmaLoop_eq_of_invariant (h : ℕ → ℝ) (mStar : ℕ)
    (hcrit : ∀ m, h m = 0 ↔ mStar ≤ m) (hnonneg : ∀ m, 0 ≤ h m) :
    ∀ (lo hi : ℕ), lo < mStar ∧ mStar ≤ hi → biPlmaLoop h lo hi = mStar := by
  intro lo hi hbracket
  induction hdiff : hi - lo using Nat.strong_induction_on generalizing lo hi with
  | ind d ih =>
    by_cases hgt : 1 < hi - lo
    · rw [biPlmaLoop_of_lt h hgt]
      have hstep_lt : (biPlmaStep h lo hi).2 - (biPlmaStep h lo hi).1 < d :=
        hdiff ▸ biPlmaStep_measure_lt hgt
      exact ih _ hstep_lt _ _ (biPlmaStep_invariant hcrit hnonneg hbracket) rfl
    · rw [biPlmaLoop_of_le h (not_lt.mp hgt)]
      omega

/-- **Exact Bi-PLMA convergence theorem**: for any nonempty finite graph with `1 ≤ G.bandwidth`
(equivalently `G ≠ ⊥`), `biPlmaLoop (bmQapVal G) 0 (n - 1)` returns `G.bandwidth`. -/
theorem biPlmaLoop_eq_bandwidth {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hbw : 1 ≤ G.bandwidth) :
    biPlmaLoop (bmQapVal G) 0 (n - 1) = G.bandwidth :=
  biPlmaLoop_eq_of_invariant (bmQapVal G) G.bandwidth
    (bmQapVal_eq_zero_iff_bandwidth_le G) (bmQapVal_nonneg G) 0 (n - 1)
    ⟨hbw, Nat.le_sub_one_of_lt (bandwidth_mem_Ico_of_pos G hn).2⟩

/-- Companion convergence theorem stated directly with `G ≠ ⊥`. -/
theorem biPlmaLoop_eq_bandwidth_of_ne_bot {n : ℕ} (G : SimpleGraph (Fin n)) (hn : 0 < n)
    (hne : G ≠ ⊥) :
    biPlmaLoop (bmQapVal G) 0 (n - 1) = G.bandwidth :=
  biPlmaLoop_eq_bandwidth G hn ((one_le_bandwidth_iff_ne_bot G).mpr hne)

/-- Counterexample showing `alg:bi-plma` (`biPlmaLoop (bmQapVal G) 0 (n - 1)`) fails without
either `1 ≤ G.bandwidth` (`G ≠ ⊥`) or an explicit `m = 0` check: on any edgeless graph
`⊥ : SimpleGraph (Fin n)` with `2 ≤ n`, `G.bandwidth = 0` while `biPlmaLoop` returns `1`. -/
theorem erratum_biPlmaLoop_bot_counterexample {n : ℕ} (hn : 2 ≤ n) :
    (⊥ : SimpleGraph (Fin n)).bandwidth = 0 ∧
      biPlmaLoop (bmQapVal (⊥ : SimpleGraph (Fin n))) 0 (n - 1) = 1 ∧
      biPlmaLoop (bmQapVal (⊥ : SimpleGraph (Fin n))) 0 (n - 1) ≠
        (⊥ : SimpleGraph (Fin n)).bandwidth := by
  have hbw : (⊥ : SimpleGraph (Fin n)).bandwidth = 0 := by
    rw [← Nat.lt_one_iff]
    exact not_le.mp (fun h1 ↦ (one_le_bandwidth_iff_ne_bot (⊥ : SimpleGraph (Fin n))).mp h1 rfl)
  have hloop : ∀ hi : ℕ, 1 ≤ hi → biPlmaLoop (bmQapVal (⊥ : SimpleGraph (Fin n))) 0 hi = 1 := by
    intro hi
    induction hi using Nat.strong_induction_on with
    | ind hi ih =>
      intro h1
      by_cases hgt : 1 < hi - 0
      · rw [biPlmaLoop_of_lt _ hgt, biPlmaStep_apply]
        dsimp only
        have hm0 : bmQapVal (⊥ : SimpleGraph (Fin n)) ((0 + hi + 1) / 2) = 0 :=
          bmQapVal_eq_zero_of_bandwidth_le _ (by rw [hbw]; exact Nat.zero_le _)
        rw [ite_eq_right_iff.mpr (by rw [hm0]; exact fun h ↦ absurd h (lt_irrefl 0))]
        exact ih ((0 + hi + 1) / 2) (by omega) (by omega)
      · rw [biPlmaLoop_of_le _ (not_lt.mp hgt)]
        omega
  have h1 : biPlmaLoop (bmQapVal (⊥ : SimpleGraph (Fin n))) 0 (n - 1) = 1 :=
    hloop (n - 1) (by omega)
  exact ⟨hbw, h1, by rw [hbw, h1]; decide⟩

/-- Concrete `Fin 2` counterexample showing `alg:bi-plma` returns `1` instead of `0` on the
edgeless two-vertex graph `⊥ : SimpleGraph (Fin 2)`. -/
theorem erratum_biPlmaLoop_bot_fin_two :
    (⊥ : SimpleGraph (Fin 2)).bandwidth = 0 ∧
      biPlmaLoop (bmQapVal (⊥ : SimpleGraph (Fin 2))) 0 1 = 1 ∧
      biPlmaLoop (bmQapVal (⊥ : SimpleGraph (Fin 2))) 0 1 ≠
        (⊥ : SimpleGraph (Fin 2)).bandwidth := by
  simp [erratum_biPlmaLoop_bot_counterexample (n := 2) (by decide)]

/-- Repaired Bi-PLMA bisection checking feasibility at `m = 0` before calling `biPlmaLoop` on
`(0, n - 1)`. -/
noncomputable def biPlmaExact (h : ℕ → ℝ) (n : ℕ) : ℕ :=
  let _ := Classical.propDecidable
  if h 0 ≤ 0 then 0 else biPlmaLoop h 0 (n - 1)

/-- Function-level definition of `biPlmaExact`. -/
theorem biPlmaExact_def (h : ℕ → ℝ) :
    biPlmaExact h = fun n ↦
      let _ := Classical.propDecidable
      if h 0 ≤ 0 then 0 else biPlmaLoop h 0 (n - 1) := by rfl

/-- Evaluation formula for `biPlmaExact`. -/
@[simp, grind =]
theorem biPlmaExact_apply (h : ℕ → ℝ) (n : ℕ) :
    biPlmaExact h n =
      let _ := Classical.propDecidable
      if h 0 ≤ 0 then 0 else biPlmaLoop h 0 (n - 1) := by rfl

/-- **Repaired Bi-PLMA convergence theorem**: checking `h(0) ≤ 0` handles edgeless graphs
(`G.bandwidth = 0`) as well as graphs with `1 ≤ G.bandwidth`, returning `G.bandwidth` for every
finite simple graph `G : SimpleGraph (Fin n)`. -/
theorem biPlmaExact_eq_bandwidth {n : ℕ} (G : SimpleGraph (Fin n)) :
    biPlmaExact (bmQapVal G) n = G.bandwidth := by
  classical
  rw [biPlmaExact_apply]
  dsimp only
  split_ifs with h0
  · have heq : bmQapVal G 0 = 0 := le_antisymm h0 (bmQapVal_nonneg G 0)
    exact ((Nat.le_zero.mp ((bmQapVal_eq_zero_iff_bandwidth_le G 0).mp heq))).symm
  · have hbw : 1 ≤ G.bandwidth := by
      rw [Nat.one_le_iff_ne_zero]
      intro hz
      exact h0 (bmQapVal_eq_zero_of_bandwidth_le G hz.le).le
    exact biPlmaLoop_eq_of_invariant (bmQapVal G) G.bandwidth
      (bmQapVal_eq_zero_iff_bandwidth_le G) (bmQapVal_nonneg G) 0 (n - 1)
      ⟨hbw, bandwidth_le_sub_one G⟩

end Bisection

/-! ### Concrete `Fin 4` witnesses -/

section Witnesses

/-- Concrete `Fin 4` witness on `pathGraph 4`: `bmQapVal (pathGraph 4) 0 > 0`,
`bmQapVal (pathGraph 4) 1 = 0`, and `biPlmaLoop (bmQapVal (pathGraph 4)) 0 3 = 1`. -/
theorem pathGraph_four_bmQapVal_witness :
    0 < bmQapVal (SimpleGraph.pathGraph 4) 0 ∧
      bmQapVal (SimpleGraph.pathGraph 4) 1 = 0 ∧
      biPlmaLoop (bmQapVal (SimpleGraph.pathGraph 4)) 0 3 = 1 := by
  have hbw : (SimpleGraph.pathGraph 4).bandwidth = 1 := SimpleGraph.bandwidth_pathGraph_four
  refine ⟨bmQapVal_pos_of_lt_bandwidth _ (by rw [hbw]; decide),
    bmQapVal_eq_zero_of_bandwidth_le _ (by rw [hbw]), ?_⟩
  rw [show (3 : ℕ) = 4 - 1 by rfl,
    biPlmaLoop_eq_bandwidth (SimpleGraph.pathGraph 4) (by decide) (by rw [hbw]), hbw]

/-- Exact bandwidth of `cycleGraph 4` is `2`. -/
theorem bandwidth_cycleGraph_four : (SimpleGraph.cycleGraph 4).bandwidth = 2 := by
  refine le_antisymm ?_ ?_
  · exact SimpleGraph.bandwidth_le_iff.mpr
      (SimpleGraph.HasBandwidthEffectiveMinDegree.hasBandwidthLe
        ((SimpleGraph.coe_le_bandwidthEffectiveMinDegree_iff_of_pos
          (by decide : 1 ≤ 2)).mp SimpleGraph.two_le_bandwidthEffectiveMinDegree_cycleGraph_four))
  · rw [SimpleGraph.le_bandwidth_iff]
    rintro m ⟨k, v, hv⟩
    have hkn : 4 = k := by
      simpa using ((Fintype.card_fin 4).symm.trans (Fintype.card_congr v.symm)).trans
        (Fintype.card_fin k)
    subst k
    by_contra! hm
    have hadj1 : ∀ x : Fin 4, (SimpleGraph.cycleGraph 4).Adj x (x + 1) := by decide
    have hadj2 : ∀ x : Fin 4, (SimpleGraph.cycleGraph 4).Adj x (x - 1) := by decide
    have hne : ∀ x : Fin 4, x + 1 ≠ x - 1 := by decide
    have hne01' : ∀ x : Fin 4, x ≠ x + 1 := by decide
    have hne02' : ∀ x : Fin 4, x ≠ x - 1 := by decide
    have h01 := hv (i := 0) (j := v.symm (v 0 + 1)) (by simpa using hadj1 (v 0))
    have h02 := hv (i := 0) (j := v.symm (v 0 - 1)) (by simpa using hadj2 (v 0))
    have hne01 : (0 : Fin 4) ≠ v.symm (v 0 + 1) :=
      fun h ↦ hne01' (v 0) (by simpa using congrArg v h)
    have hne02 : (0 : Fin 4) ≠ v.symm (v 0 - 1) :=
      fun h ↦ hne02' (v 0) (by simpa using congrArg v h)
    have hne12 : v.symm (v 0 + 1) ≠ v.symm (v 0 - 1) :=
      v.symm.injective.ne (hne (v 0))
    have hv01 : 0 ≠ (v.symm (v 0 + 1)).val := Fin.val_injective.ne hne01
    have hv02 : 0 ≠ (v.symm (v 0 - 1)).val := Fin.val_injective.ne hne02
    have hv12 : (v.symm (v 0 + 1)).val ≠ (v.symm (v 0 - 1)).val := Fin.val_injective.ne hne12
    omega

/-- Concrete `Fin 4` witness on `cycleGraph 4` exercising both `biPlmaStep` branches
(`(0, 3) ↦ (0, 2) ↦ (1, 2)`) and converging to `(cycleGraph 4).bandwidth = 2`. -/
theorem cycleGraph_four_bmQapVal_witness :
    0 < bmQapVal (SimpleGraph.cycleGraph 4) 1 ∧
      bmQapVal (SimpleGraph.cycleGraph 4) 2 = 0 ∧
      biPlmaStep (bmQapVal (SimpleGraph.cycleGraph 4)) 0 3 = (0, 2) ∧
      biPlmaStep (bmQapVal (SimpleGraph.cycleGraph 4)) 0 2 = (1, 2) ∧
      biPlmaLoop (bmQapVal (SimpleGraph.cycleGraph 4)) 0 3 = 2 := by
  have hbw : (SimpleGraph.cycleGraph 4).bandwidth = 2 := bandwidth_cycleGraph_four
  have hpos1 : 0 < bmQapVal (SimpleGraph.cycleGraph 4) 1 :=
    bmQapVal_pos_of_lt_bandwidth _ (by rw [hbw]; decide)
  have hz2 : bmQapVal (SimpleGraph.cycleGraph 4) 2 = 0 :=
    bmQapVal_eq_zero_of_bandwidth_le _ (by rw [hbw])
  refine ⟨hpos1, hz2, ?_, ?_, ?_⟩
  · classical
    rw [biPlmaStep_apply]
    dsimp only
    rw [show (0 + 3 + 1) / 2 = 2 by decide,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (not_lt.mpr hz2.le))]
  · classical
    rw [biPlmaStep_apply]
    dsimp only
    rw [show (0 + 2 + 1) / 2 = 1 by decide, ite_eq_left_iff.mpr (fun h ↦ absurd hpos1 h)]
  · rw [show (3 : ℕ) = 4 - 1 by rfl,
      biPlmaLoop_eq_bandwidth (SimpleGraph.cycleGraph 4) (by decide) (by rw [hbw]; decide), hbw]

end Witnesses

end Papers.arxiv_2604_20109
