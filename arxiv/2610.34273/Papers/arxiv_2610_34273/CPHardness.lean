module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huanyi Zhou, "Asymptotic Rank of Weighted
   Graph Tensors via Completely Positive Bounds", arXiv:2610.34273,
   https://arxiv.org/abs/2610.34273. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Problems.Copositivity
public import CslibFrontier.Computability.Complexity.Reduction.Turing
public import PaperLib.Computability.Complexity.ConvexWeakMembership
public import Papers.arxiv_2610_34273.WeightedCP

import CslibFrontier.Computability.Complexity.Classes.Oracle.Monotone
import CslibFrontier.Computability.Complexity.Problems.Clique
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.IntBinary.Decode
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListLookup
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.PolyTimeListMap
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.MotzkinStraus
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 5.4 (`prop:cp-hardness`): NP-Hardness of Approximating `U_CP(W)`

This module formalizes Proposition 5.9 (`prop:cp-hardness`): when the number of vertices `n` is
part of the input, evaluating `U_CP(W)` on a binary-encoded nonnegative zero-diagonal symmetric
rational matrix `W` to a prescribed positive rational additive accuracy `ε` is NP-hard under
polynomial-time oracle (Turing) reductions.

Following the paper's proof (`graph_tensor_cp_bounds.tex`,
lines 2243–2308):
1. We identify symmetric zero-diagonal matrices of order `n ≥ 2` with their `m = \binom{n}{2}`
   upper-triangular entries (`upperPairList n`) and prove that the dual feasible body
   `K_n = {p ≥ 0 | J - 2 P(p) ∈ COP_n}` satisfies `[0, 1/2]^m ⊆ K_n ⊆ [0, 1]^m`, is downward
   closed, and is a well-bounded centered convex body around `c = (1/4, ..., 1/4)` with inner
   radius `r = 1/4` and outer radius `R = n`, with support function `h_{K_n}(v) = U_CP(v_+)`.
2. Any rational additive-accuracy oracle `B` for `U_CP` (`IsUcpApproxLanguage B`, including the
   canonical threshold language `ucpApproxLangOfEval eval` of any additive-accuracy evaluator
   `IsUcpAdditiveEvaluator eval`) supplies a valid weak-validity (`WVAL`) oracle for `K_n` via a
   polynomial-time query translation, and the polynomial-precision `WVAL` → `WMEM` oracle reduction
   (`PaperLib.Complexity.exists_oraclePPT_centeredWmem_polyPrecision`) reduces centered weak
   membership (`WMEM`) for `K_n` (with `R / δ = 64 n^3`) to `WVAL`.
3. Given an instance of `Cslib.Complexity.Clique`, adjoining an apex vertex yields a graph `H` on
   `n ≥ 3` vertices with threshold `2 ≤ k < n`, and the Motzkin–Straus quadratic-form gap on
   `P_0 = (t / 2) A_H + η (J - I_n)` (`t = (1/2)(k/(k-1) + (k+1)/k)`, `η = 1/(16 n^2)`) separates
   `ω(H) ≤ k` (`B(P_0, η / 2) ⊆ K_n`) from `ω(H) ≥ k + 1` (`B(P_0, η / 2) ∩ K_n = ∅`), so `WMEM`
   at tolerance `η / 4` decides `Clique` in polynomial time relative to `B`.
-/

public section

namespace Papers.arxiv_2610_34273

open PaperLib PaperLib.Complexity Matrix
open Cslib Cslib.Complexity Cslib.Probability Turing.MultiTapeTM
open scoped RealInnerProductSpace PaperLib.Complexity

/-! ### Binary-Encoded Additive-Accuracy Queries and Evaluators for `U_CP` -/

/-- Interpret a symmetric rational matrix `M : SymRatMatrix` as a real `n × n` matrix, where
`n = M.rows.length`. -/
@[expose] noncomputable def symRatToReal (M : SymRatMatrix) :
    Matrix (Fin M.rows.length) (Fin M.rows.length) ℝ :=
  M.toMatrix.map (Rat.cast : ℚ → ℝ)

/-- A `SymRatMatrix` is a *nonnegative zero-diagonal rational weight matrix* if all its entries are
nonnegative and its diagonal vanishes. -/
@[expose] def IsNonnegZeroDiagSymRat (M : SymRatMatrix) : Prop :=
  (∀ i j, 0 ≤ M.toMatrix i j) ∧ (∀ i, M.toMatrix i i = 0)

theorem isWeightMatrix_symRatToReal {M : SymRatMatrix} (hM : IsNonnegZeroDiagSymRat M) :
    IsWeightMatrix (symRatToReal M) where
  symm := by
    ext i j
    simp only [Matrix.transpose_apply, symRatToReal, Matrix.map_apply]
    exact_mod_cast M.isSymm_toMatrix.apply i j
  diag_zero i := by
    simp only [symRatToReal, Matrix.map_apply]
    exact_mod_cast hM.2 i
  nonneg i j := by
    simp only [symRatToReal, Matrix.map_apply]
    exact_mod_cast hM.1 i j

/-- Binary-encoded decision query `(matrix, threshold, tol)` asking whether `U_CP(matrix)` is at
least `threshold` up to prescribed rational additive accuracy `tol > 0`. -/
@[ext]
structure UcpApproxQuery where
  /-- Nonnegative zero-diagonal symmetric rational edge-weight matrix `W`. -/
  matrix : SymRatMatrix
  /-- Rational comparison threshold `γ`. -/
  threshold : ℚ
  /-- Positive rational additive error tolerance `ε > 0`. -/
  tol : ℚ

/-- Binary encoding of `UcpApproxQuery` from `encSymRatMatrix` and `encRat`. -/
enc_structure encUcpApproxQuery : UcpApproxQuery where
  matrix : encSymRatMatrix,
  threshold : encRat,
  tol : encRat

attribute [local fun_prop] encUcpApproxQuery_matrix_polyTime
  encUcpApproxQuery_threshold_polyTime encUcpApproxQuery_tol_polyTime
  encUcpApproxQuery_mk_polyTime

/-- Relational admissibility of an oracle language `B : Set UcpApproxQuery` answering `U_CP(W)` to
prescribed rational additive accuracy `ε > 0` on nonnegative zero-diagonal rational inputs `W`:
accepting implies `U_CP(W) ≥ γ - ε`, and rejecting implies `U_CP(W) ≤ γ + ε`. -/
@[expose] def IsUcpApproxLanguage (B : Set UcpApproxQuery) : Prop :=
  ∀ q : UcpApproxQuery, IsNonnegZeroDiagSymRat q.matrix → 0 < q.tol →
    (q ∈ B → (q.threshold : ℝ) - (q.tol : ℝ) ≤ uCp (symRatToReal q.matrix)) ∧
    (q ∉ B → uCp (symRatToReal q.matrix) ≤ (q.threshold : ℝ) + (q.tol : ℝ))

/-- Functional specification of an evaluator `eval : SymRatMatrix × ℚ → ℚ` computing `U_CP(W)` to
within prescribed rational additive error `ε > 0` on every nonnegative zero-diagonal symmetric
rational matrix `W`. -/
@[expose] def IsUcpAdditiveEvaluator (eval : SymRatMatrix × ℚ → ℚ) : Prop :=
  ∀ (M : SymRatMatrix) (ε : ℚ), IsNonnegZeroDiagSymRat M → 0 < ε →
    |(eval (M, ε) : ℝ) - uCp (symRatToReal M)| ≤ (ε : ℝ)

/-- Canonical threshold oracle language `{q | q.threshold ≤ eval (q.matrix, q.tol)}` induced by a
functional evaluator `eval`. -/
@[expose] def ucpApproxLangOfEval (eval : SymRatMatrix × ℚ → ℚ) : Set UcpApproxQuery :=
  {q | q.threshold ≤ eval (q.matrix, q.tol)}

/-- Every rational additive-accuracy evaluator for `U_CP` induces an admissible
`IsUcpApproxLanguage`. -/
theorem isUcpApproxLanguage_of_evaluator {eval : SymRatMatrix × ℚ → ℚ}
    (heval : IsUcpAdditiveEvaluator eval) :
    IsUcpApproxLanguage (ucpApproxLangOfEval eval) := by
  intro q hM htol
  have habs := abs_le.mp (heval q.matrix q.tol hM htol)
  constructor
  · intro hmem
    have hle : (q.threshold : ℝ) ≤ (eval (q.matrix, q.tol) : ℝ) := by exact_mod_cast hmem
    linarith
  · intro hnot
    have hlt : (eval (q.matrix, q.tol) : ℝ) < (q.threshold : ℝ) := by
      exact_mod_cast not_le.mp hnot
    linarith

/-! ### Row-Major Upper-Triangular Coordinates and the Dual Convex Body `K_n` -/

/-- Row-major enumeration of upper-triangular index pairs `(i, j)` with `0 ≤ i < j < n`. -/
@[expose] def upperPairList (n : ℕ) : List (ℕ × ℕ) :=
  (List.range n).flatMap fun i ↦
    (List.range n).flatMap fun j ↦ if decide (i < j) then [(i, j)] else []

private theorem mem_upperPairList {n : ℕ} {p : ℕ × ℕ} :
    p ∈ upperPairList n ↔ p.1 < p.2 ∧ p.2 < n := by
  rcases p with ⟨i, j⟩
  simp only [upperPairList, List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨i', hi', j', hj', hmem⟩
    split_ifs at hmem with hij
    · simp only [List.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩
      exact ⟨of_decide_eq_true hij, hj'⟩
    · simp at hmem
  · rintro ⟨hij, hjn⟩
    exact ⟨i, lt_trans hij hjn, j, hjn, by simp [hij]⟩

private theorem nodup_upperPairList (n : ℕ) : (upperPairList n).Nodup := by
  dsimp only [upperPairList]
  rw [List.nodup_flatMap]
  refine ⟨fun i _ ↦ ?_, ?_⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun j _ ↦ by split_ifs <;> simp, ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun j₁ _ j₂ _ hj x hx₁ hx₂ ↦ ?_
    dsimp only at hx₁ hx₂
    split_ifs at hx₁ hx₂ <;> simp_all
  · refine List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hi x hx₁ hx₂ ↦ ?_
    simp only [List.mem_flatMap, List.mem_range] at hx₁ hx₂
    obtain ⟨j₁, _, h₁⟩ := hx₁
    obtain ⟨j₂, _, h₂⟩ := hx₂
    split_ifs at h₁ h₂ <;> simp_all

/-- Equivalence between `Fin (upperPairList n).length` and `upperPairs n`. -/
private def upperPairFinEquiv (n : ℕ) :
    Fin (upperPairList n).length ≃ {p : Fin n × Fin n // p ∈ upperPairs n} where
  toFun k :=
    let p := (upperPairList n)[k.1]
    have hp : p.1 < p.2 ∧ p.2 < n := mem_upperPairList.mp (List.getElem_mem k.2)
    ⟨(⟨p.1, lt_trans hp.1 hp.2⟩, ⟨p.2, hp.2⟩), mem_upperPairs.mpr hp.1⟩
  invFun q :=
    have hmem : (q.1.1.1, q.1.2.1) ∈ upperPairList n :=
      mem_upperPairList.mpr ⟨mem_upperPairs.mp q.2, q.1.2.2⟩
    ⟨(upperPairList n).idxOf (q.1.1.1, q.1.2.1), List.idxOf_lt_length_of_mem hmem⟩
  left_inv k := by
    ext
    exact (nodup_upperPairList n).idxOf_getElem k.1 k.2
  right_inv q := by
    rcases q with ⟨⟨i, j⟩, hij⟩
    have hmem : (i.1, j.1) ∈ upperPairList n :=
      mem_upperPairList.mpr ⟨mem_upperPairs.mp hij, j.2⟩
    have hget := List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem)
    ext <;> [exact congrArg Prod.fst hget; exact congrArg Prod.snd hget]

private theorem length_upperPairList (n : ℕ) :
    (upperPairList n).length = n * (n - 1) / 2 := by
  have hcard : (upperPairList n).length = (upperPairs n).card := by
    have h := Fintype.card_congr (upperPairFinEquiv n)
    rwa [Fintype.card_fin, Fintype.card_coe] at h
  rw [hcard]
  have hoff : (Finset.univ : Finset (Fin n)).offDiag =
      upperPairs n ∪ (upperPairs n).image Prod.swap := by
    ext ⟨i, j⟩
    simp only [Finset.mem_offDiag, Finset.mem_univ, true_and, Finset.mem_union, mem_upperPairs,
      Finset.mem_image, Prod.swap, Prod.mk.injEq]
    constructor
    · intro hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact .inl h
      · exact .inr ⟨(j, i), h, rfl, rfl⟩
    · rintro (h | ⟨⟨u, v⟩, huv, rfl, rfl⟩)
      · exact h.ne
      · exact huv.ne'
  have hd : Disjoint (upperPairs n) ((upperPairs n).image Prod.swap) := by
    rw [Finset.disjoint_left]
    intro ⟨i, j⟩ h1 h2
    obtain ⟨⟨u, v⟩, huv, heq⟩ := Finset.mem_image.mp h2; cases heq
    exact lt_asymm (mem_upperPairs.mp h1) (mem_upperPairs.mp huv)
  have hcard_off : (Finset.univ : Finset (Fin n)).offDiag.card = n * n - n := by
    simp [Finset.offDiag_card]
  rw [hoff, Finset.card_union_of_disjoint hd,
    Finset.card_image_of_injective _ Prod.swap_injective] at hcard_off
  rcases n with _ | m
  · simp at hcard_off ⊢; omega
  · have hsub : (m + 1) * (m + 1) - (m + 1) = (m + 1) * m := by
      have : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
      omega
    rw [Nat.add_sub_cancel]
    omega

/-- Reconstruct a symmetric zero-diagonal `n × n` real matrix from its upper-triangular coordinate
vector `p : EuclideanSpace ℝ (Fin (upperPairList n).length)`. -/
private noncomputable def matOfVec {n : ℕ}
    (p : EuclideanSpace ℝ (Fin (upperPairList n).length)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if hij : i < j then p ((upperPairFinEquiv n).symm ⟨(i, j), mem_upperPairs.mpr hij⟩)
    else if hji : j < i then p ((upperPairFinEquiv n).symm ⟨(j, i), mem_upperPairs.mpr hji⟩)
    else 0

/-- Extract the upper-triangular coordinate vector of `P : Matrix (Fin n) (Fin n) ℝ`. -/
private noncomputable def vecOfMat {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin (upperPairList n).length) :=
  WithLp.toLp 2 fun k ↦
    let q := upperPairFinEquiv n k
    P q.1.1 q.1.2

private theorem matOfVec_isSymm {n : ℕ} (p : EuclideanSpace ℝ (Fin (upperPairList n).length)) :
    (matOfVec p).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, matOfVec, Matrix.of_apply]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [difNeg (lt_asymm h), difPos h, difPos h]
  · simp
  · rw [difPos h, difNeg (lt_asymm h), difPos h]

private theorem matOfVec_diag {n : ℕ} (p : EuclideanSpace ℝ (Fin (upperPairList n).length))
    (i : Fin n) : matOfVec p i i = 0 := by
  simp [matOfVec]

private theorem vecOfMat_matOfVec {n : ℕ} (p : EuclideanSpace ℝ (Fin (upperPairList n).length)) :
    vecOfMat (matOfVec p) = p := by
  ext k
  dsimp only [vecOfMat, WithLp.ofLp_toLp, matOfVec, Matrix.of_apply]
  have hlt : ((upperPairFinEquiv n k).1).1 < ((upperPairFinEquiv n k).1).2 :=
    mem_upperPairs.mp (upperPairFinEquiv n k).2
  rw [difPos hlt]
  simp

private theorem matOfVec_vecOfMat {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ}
    (hsym : P.IsSymm) (hdiag : ∀ i, P i i = 0) :
    matOfVec (vecOfMat P) = P := by
  ext i j
  dsimp only [matOfVec, Matrix.of_apply, vecOfMat, WithLp.ofLp_toLp]
  split_ifs with hij hji
  · simp
  · simp only [Equiv.apply_symm_apply]
    exact hsym.apply i j
  · have heq : i = j := le_antisymm (not_lt.mp hji) (not_lt.mp hij)
    subst heq; exact (hdiag i).symm

private theorem continuous_matOfVec (n : ℕ) :
    Continuous (matOfVec (n := n)) := by
  refine continuous_matrix fun i j ↦ ?_
  dsimp only [matOfVec]
  simp only [Matrix.of_apply]
  split_ifs with hij hji
  · exact PiLp.continuous_apply 2 _ _
  · exact PiLp.continuous_apply 2 _ _
  · exact continuous_const

/-- Upper-triangular dual feasible body `K_n = {p ∈ ℝ^m | P(p) ∈ cpDualSet n}` (`m = \binom{n}{2}`).
-/
private def cpDualBody (n : ℕ) : Set (EuclideanSpace ℝ (Fin (upperPairList n).length)) :=
  {p | matOfVec p ∈ cpDualSet n}

private theorem cpDualBody_downward {n : ℕ}
    {p q : EuclideanSpace ℝ (Fin (upperPairList n).length)}
    (hp : p ∈ cpDualBody n) (hq0 : ∀ k, 0 ≤ q k) (hqp : ∀ k, q k ≤ p k) :
    q ∈ cpDualBody n := by
  refine ⟨⟨matOfVec_isSymm q, matOfVec_diag q, fun i j ↦ ?_⟩, fun x hx ↦ ?_⟩
  · dsimp only [matOfVec, Matrix.of_apply]
    split_ifs <;> [exact hq0 _; exact hq0 _; exact le_rfl]
  · have hp_cop := hp.2 x hx
    have hle : ∀ i j, matOfVec q i j ≤ matOfVec p i j := fun i j ↦ by
      dsimp only [matOfVec, Matrix.of_apply]
      split_ifs <;> [exact hqp _; exact hqp _; exact le_rfl]
    have hquad_le : x ⬝ᵥ (matOfVec q *ᵥ x) ≤ x ⬝ᵥ (matOfVec p *ᵥ x) := by
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (hx i)
      exact Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hle i j) (hx j)
    have hexpand : ∀ M : Matrix (Fin n) (Fin n) ℝ,
        x ⬝ᵥ ((allOnesMatrix n - (2 : ℝ) • M) *ᵥ x) =
          x ⬝ᵥ (allOnesMatrix n *ᵥ x) - 2 * (x ⬝ᵥ (M *ᵥ x)) := fun M ↦ by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [hexpand] at hp_cop ⊢
    linarith

private theorem box_half_subset_cpDualBody {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (upperPairList n).length)}
    (hp0 : ∀ k, 0 ≤ p k) (hp_half : ∀ k, p k ≤ 1 / 2) :
    p ∈ cpDualBody n := by
  refine ⟨⟨matOfVec_isSymm p, matOfVec_diag p, fun i j ↦ ?_⟩, fun x hx ↦ ?_⟩
  · dsimp only [matOfVec, Matrix.of_apply]
    split_ifs <;> [exact hp0 _; exact hp0 _; exact le_rfl]
  · simp only [dotProduct, Matrix.mulVec]
    refine Finset.sum_nonneg fun i _ ↦ mul_nonneg (hx i) (Finset.sum_nonneg fun j _ ↦ ?_)
    refine mul_nonneg ?_ (hx j)
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, allOnesMatrix_apply, matOfVec,
      Matrix.of_apply]
    split_ifs with hij hji
    · linarith [hp_half ((upperPairFinEquiv n).symm ⟨(i, j), mem_upperPairs.mpr hij⟩)]
    · linarith [hp_half ((upperPairFinEquiv n).symm ⟨(j, i), mem_upperPairs.mpr hji⟩)]
    · norm_num

private theorem cpDualBody_subset_unit_box {n : ℕ}
    {p : EuclideanSpace ℝ (Fin (upperPairList n).length)} (hp : p ∈ cpDualBody n)
    (k : Fin (upperPairList n).length) :
    0 ≤ p k ∧ p k ≤ 1 := by
  have hb := cpDualSet_entry_bounds hp (upperPairFinEquiv n k).1.1 (upperPairFinEquiv n k).1.2
  have hk : matOfVec p (upperPairFinEquiv n k).1.1 (upperPairFinEquiv n k).1.2 = p k := by
    simpa [vecOfMat] using congrFun (congrArg WithLp.ofLp (vecOfMat_matOfVec p)) k
  rwa [hk] at hb

/-- Rational center list `[1/4, ..., 1/4]` of length `(upperPairList n).length`. -/
@[expose] def cpCenterList (n : ℕ) : List ℚ :=
  (upperPairList n).map fun _ ↦ (1 / 4 : ℚ)

@[simp]
private theorem length_cpCenterList (n : ℕ) :
    (cpCenterList n).length = (upperPairList n).length := by
  simp [cpCenterList]

private theorem isWellBoundedCenteredBody_cpDualBody {n : ℕ} (hn : 2 ≤ n) :
    IsWellBoundedCenteredBody (cpDualBody n)
      (ratListToEuclid (upperPairList n).length (cpCenterList n))
      ((1 / 4 : ℚ) : ℝ) ((n : ℚ) : ℝ) := by
  set m := (upperPairList n).length
  set c := ratListToEuclid m (cpCenterList n)
  have hc_coord : ∀ k : Fin m, c k = (1 / 4 : ℝ) := fun k ↦ by
    have hk : k.1 < (upperPairList n).length := k.2
    simp [c, cpCenterList, List.getD_eq_getElem?_getD, hk]
  have hclosed : IsClosed (cpDualBody n) :=
    (isClosed_cpDualSet n).preimage (continuous_matOfVec n)
  have hsub_ball : cpDualBody n ⊆ Metric.closedBall c (n : ℝ) := by
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm, PiLp.norm_eq_of_L2]
    have hterm : ∀ k : Fin m, (p k - c k) ^ 2 ≤ 1 := fun k ↦ by
      obtain ⟨h0, h1⟩ := cpDualBody_subset_unit_box hp k
      rw [hc_coord k]
      nlinarith
    have hsum_le : ∑ k : Fin m, ‖(p - c) k‖ ^ 2 ≤ (n : ℝ) ^ 2 := by
      have h1 : ∑ k : Fin m, ‖(p - c) k‖ ^ 2 ≤ ∑ _ : Fin m, (1 : ℝ) := by
        refine Finset.sum_le_sum fun k _ ↦ ?_
        simpa [Real.norm_eq_abs, sq_abs] using hterm k
      have hm_le : m ≤ n * n := by
        rw [show m = n * (n - 1) / 2 from length_upperPairList n]
        have : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
        omega
      calc ∑ k : Fin m, ‖(p - c) k‖ ^ 2
          ≤ (m : ℝ) := by simpa using h1
        _ ≤ ((n * n : ℕ) : ℝ) := by exact_mod_cast hm_le
        _ = (n : ℝ) ^ 2 := by push_cast; ring
    have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (Real.sqrt_le_sqrt hsum_le).trans_eq (Real.sqrt_sq hn0)
  have hball_sub : Metric.closedBall c ((1 / 4 : ℚ) : ℝ) ⊆ cpDualBody n := by
    intro p hp
    rw [Metric.mem_closedBall, dist_eq_norm] at hp
    have hcoord : ∀ k : Fin m, 0 ≤ p k ∧ p k ≤ 1 / 2 := fun k ↦ by
      have hk : |p k - c k| ≤ ‖p - c‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p - c) k
      have habs := abs_le.mp (hk.trans (by simpa using hp))
      rw [hc_coord k] at habs
      exact ⟨by linarith, by linarith⟩
    exact box_half_subset_cpDualBody (fun k ↦ (hcoord k).1) (fun k ↦ (hcoord k).2)
  have hconv : Convex ℝ (cpDualBody n) := by
    intro p hp q hq a b ha hb hab
    have hlin : matOfVec (a • p + b • q) = a • matOfVec p + b • matOfVec q := by
      ext i j
      simp only [matOfVec, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        PiLp.add_apply, PiLp.smul_apply]
      split_ifs <;> ring
    change matOfVec (a • p + b • q) ∈ cpDualSet n
    rw [hlin]
    exact convex_cpDualSet n hp hq ha hb hab
  exact
    { r_pos := by norm_num
      r_le_R := by
        have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        push_cast; linarith
      isCompact :=
        Metric.isCompact_of_isClosed_isBounded hclosed
          ((Metric.isBounded_closedBall (x := c) (r := (n : ℝ))).subset hsub_ball)
      convex := hconv
      ball_subset := hball_sub
      subset_ball := hsub_ball }

/-! ### Polynomial-Time Query Translation from `WvalQuery` to `UcpApproxQuery` -/

/-- Recover `n ≥ 2` from `m = \binom{n}{2}`, defaulting to `≥ 2` on all lengths. -/
private def recoverOrder (m : ℕ) : ℕ :=
  max 2 (((List.range (m + 2)).filter fun t ↦
    decide (t < 1) || decide (t * (t - 1) < 2 * m)).length)

private theorem two_le_recoverOrder (m : ℕ) : 2 ≤ recoverOrder m :=
  le_max_left 2 _

private theorem filter_range_lt {k n : ℕ} (hnk : n ≤ k) :
    ((List.range k).filter fun t ↦ decide (t < n)) = List.range n := by
  induction k with
  | zero =>
    have : n = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases hne : n = k + 1
    · subst hne
      rw [List.filter_eq_self.mpr]
      intro t ht
      simp [List.mem_range.mp ht]
    · have hle : n ≤ k := by omega
      rw [List.range_succ, List.filter_append, ih hle]
      have hnot : ¬ (k < n) := by omega
      simp [hnot]

private theorem recoverOrder_upperPairList {n : ℕ} (hn : 2 ≤ n) :
    recoverOrder (upperPairList n).length = n := by
  rw [length_upperPairList n]
  set m := n * (n - 1) / 2
  have h2m : n * (n - 1) = 2 * m := by
    have hdvd : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
    dsimp [m]
    omega
  have hn_le : n ≤ m + 2 := by
    rcases n with _ | _ | _ | k
    · omega
    · omega
    · dsimp [m]; omega
    · have hsub : (k + 3) * (k + 3 - 1) = (k + 3) * (k + 2) := rfl
      rw [hsub] at h2m
      have : (k + 3) * 2 ≤ (k + 3) * (k + 2) := Nat.mul_le_mul_left _ (by omega)
      omega
  have hpred : ∀ t : ℕ,
      (decide (t < 1) || decide (t * (t - 1) < 2 * m)) = decide (t < n) := fun t ↦ by
    rw [Bool.eq_iff_iff, Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq]
    constructor
    · rintro (ht0 | hlt)
      · omega
      · by_contra hge
        have h1 : n * (n - 1) ≤ t * (t - 1) := Nat.mul_le_mul (by omega) (by omega)
        omega
    · intro htn
      rcases t with _ | _ | t'
      · exact .inl (by omega)
      · right
        have : 2 * 1 ≤ n * (n - 1) := Nat.mul_le_mul hn (by omega)
        simp only [Nat.sub_self, mul_zero]
        omega
      · right
        have h1 : (t' + 2) * (t' + 1) < n * (n - 1) :=
          Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
        simpa using h1.trans_eq h2m
  dsimp [recoverOrder]
  rw [List.filter_congr fun t _ ↦ hpred t, filter_range_lt hn_le, List.length_range,
    max_eq_right hn]

@[local fun_prop]
private theorem computableInPolyTime_recoverOrder :
    ComputableInPolyTime recoverOrder encUnary encUnary := by
  unfold recoverOrder
  fun_prop

@[local fun_prop]
private theorem computableInPolyTime_upperPairList :
    ComputableInPolyTime upperPairList encUnary (encList (encPair encUnary encUnary)) := by
  unfold upperPairList
  fun_prop

private def ratMaxZero (q : ℚ) : ℚ :=
  if decide (0 ≤ q) then q else 0

@[local fun_prop]
private theorem computableInPolyTime_ratMaxZero :
    ComputableInPolyTime ratMaxZero encRat encRat := by
  unfold ratMaxZero
  fun_prop

private def wvalEntry (c : List ℚ) (n i j : ℕ) : ℚ :=
  if decide (i < j) then
    ratMaxZero (c.getD ((upperPairList n).idxOf (i, j)) 0)
  else if decide (j < i) then
    ratMaxZero (c.getD ((upperPairList n).idxOf (j, i)) 0)
  else 0

private def wvalRows (c : List ℚ) : List (List ℚ) :=
  let n := recoverOrder c.length
  (List.range n).map fun i ↦ (List.range n).map fun j ↦ wvalEntry c n i j

private theorem wvalRows_square (c : List ℚ) :
    ∀ r ∈ wvalRows c, r.length = (wvalRows c).length := by
  intro r hr
  dsimp only [wvalRows] at hr ⊢
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  simp

private theorem wvalRows_getD (c : List ℚ) (i j : ℕ) :
    ((wvalRows c).getD i []).getD j 0 =
      if i < recoverOrder c.length ∧ j < recoverOrder c.length then
        wvalEntry c (recoverOrder c.length) i j
      else 0 := by
  dsimp only [wvalRows]
  by_cases hi : i < recoverOrder c.length
  · by_cases hj : j < recoverOrder c.length <;> simp [List.getD_eq_getElem?_getD, hi, hj]
  · simp [List.getD_eq_getElem?_getD, hi]

private theorem wvalRows_symm (c : List ℚ) (i j : ℕ) :
    ((wvalRows c).getD i []).getD j 0 = ((wvalRows c).getD j []).getD i 0 := by
  rw [wvalRows_getD, wvalRows_getD]
  by_cases h : i < recoverOrder c.length ∧ j < recoverOrder c.length
  · rw [ifPos h, ifPos ⟨h.2, h.1⟩]; dsimp only [wvalEntry]
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · simp [hlt, lt_asymm hlt]
    · simp
    · simp [hgt, lt_asymm hgt]
  · rw [ifNeg h, ifNeg (fun h' ↦ h ⟨h'.2, h'.1⟩)]

/-- Nonnegative zero-diagonal `SymRatMatrix` built from `c : List ℚ` by taking `max(0, c_k)` on
upper-triangular entries. -/
private def wvalCoeffsToSymRat (c : List ℚ) : SymRatMatrix where
  rows := wvalRows c
  square := wvalRows_square c
  symm := wvalRows_symm c

private theorem isNonnegZeroDiagSymRat_wvalCoeffsToSymRat (c : List ℚ) :
    IsNonnegZeroDiagSymRat (wvalCoeffsToSymRat c) := by
  have hmax_nn : ∀ q : ℚ, 0 ≤ ratMaxZero q := fun q ↦ by
    dsimp [ratMaxZero]; split_ifs with hq <;> [exact of_decide_eq_true hq; exact le_rfl]
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · change 0 ≤ ((wvalRows c).getD i.1 []).getD j.1 0
    rw [wvalRows_getD]; split_ifs
    · dsimp only [wvalEntry]; split_ifs <;> [exact hmax_nn _; exact hmax_nn _; exact le_rfl]
    · exact le_rfl
  · change ((wvalRows c).getD i.1 []).getD i.1 0 = 0
    rw [wvalRows_getD]; split_ifs <;> simp [wvalEntry]

@[local fun_prop]
private theorem computableInPolyTime_wvalCoeffsToSymRat :
    ComputableInPolyTime wvalCoeffsToSymRat (encList encRat) encSymRatMatrix := by
  have hrows : ComputableInPolyTime wvalRows (encList encRat) encRatMatrixRows := by
    unfold wvalRows wvalEntry
    fun_prop
  exact hrows.of_enc_eq fun _ ↦ rfl

/-- Support-function identity `sup_{x ∈ K_n} ⟪c, x⟫ = U_CP(W(c_+))` for `2 ≤ n` and
`c.length = (upperPairList n).length`. -/
private theorem sSup_inner_cpDualBody_eq_uCp {n : ℕ} (hn : 2 ≤ n) {c : List ℚ}
    (hclen : c.length = (upperPairList n).length) :
    sSup ((fun x ↦ ⟪ratListToEuclid (upperPairList n).length c, x⟫) '' cpDualBody n) =
      uCp (symRatToReal (wvalCoeffsToSymRat c)) := by
  have : Fact (2 ≤ n) := ⟨hn⟩
  set m := (upperPairList n).length
  set cE := ratListToEuclid m c
  have hrec : recoverOrder c.length = n := hclen ▸ recoverOrder_upperPairList hn
  have hlenM : (wvalCoeffsToSymRat c).rows.length = n := by
    simp [wvalCoeffsToSymRat, wvalRows, hrec]
  let eFin : Fin n ≃ Fin (wvalCoeffsToSymRat c).rows.length := finCongr hlenM.symm
  let W : Matrix (Fin n) (Fin n) ℝ :=
    (symRatToReal (wvalCoeffsToSymRat c)).submatrix eFin eFin
  have hW_wt : IsWeightMatrix W := by
    have hM := isWeightMatrix_symRatToReal (isNonnegZeroDiagSymRat_wvalCoeffsToSymRat c)
    exact
      { symm := by
          ext i j
          simpa [W] using Matrix.IsSymm.ext_iff.mp hM.symm (eFin i) (eFin j)
        diag_zero := fun i ↦ hM.diag_zero (eFin i)
        nonneg := fun i j ↦ hM.nonneg (eFin i) (eFin j) }
  have huCp_sub : uCp W = uCp (symRatToReal (wvalCoeffsToSymRat c)) := by
    subst hlenM
    rfl
  rw [← huCp_sub]
  -- Entry formula on upperPairs n: W (q.1.1) (q.1.2) = max 0 (cE k) for q = upperPairFinEquiv n k!
  have hW_upper : ∀ k : Fin m,
      let q := upperPairFinEquiv n k
      W q.1.1 q.1.2 = max 0 (cE k) := fun k ↦ by
    intro q
    have hlt : q.1.1 < q.1.2 := mem_upperPairs.mp q.2
    have hidx : (upperPairList n).idxOf (q.1.1.1, q.1.2.1) = k.1 := by
      have hk := (upperPairFinEquiv n).left_inv k
      exact congrArg Fin.val hk
    have hi : q.1.1.1 < recoverOrder c.length := hrec ▸ q.1.1.2
    have hj : q.1.2.1 < recoverOrder c.length := hrec ▸ q.1.2.2
    have hval : W q.1.1 q.1.2 =
        (((wvalRows c).getD q.1.1.1 []).getD q.1.2.1 0 : ℝ) := rfl
    rw [hval, wvalRows_getD, ifPos ⟨hi, hj⟩]
    dsimp only [wvalEntry]
    have hlt_nat : q.1.1.1 < q.1.2.1 := hlt
    rw [ifPos (decide_eq_true hlt_nat), hrec, hidx]
    dsimp only [ratMaxZero, cE]; rw [ratListToEuclid_apply]
    by_cases h0 : (0 : ℚ) ≤ c.getD k.1 0
    · rw [ifPos (decide_eq_true h0), max_eq_right (by exact_mod_cast h0)]
    · have hlt0 : c.getD k.1 0 < 0 := not_le.mp h0
      rw [ifNeg (mt of_decide_eq_true h0), Rat.cast_zero, max_eq_left (by exact_mod_cast hlt0.le)]
  have hsum_upper : ∀ P : Matrix (Fin n) (Fin n) ℝ,
      ∑ p ∈ upperPairs n, W p.1 p.2 * P p.1 p.2 =
        ∑ k : Fin m, max 0 (cE k) * (vecOfMat P) k := fun P ↦ by
    rw [← Finset.sum_coe_sort (upperPairs n), ← (upperPairFinEquiv n).sum_comp]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hW_upper k]; rfl
  obtain ⟨_, ⟨⟨P_opt, hP_opt, hval_opt⟩, hmax_cp⟩, _⟩ := prop_cp_duality hW_wt
  have hbody := isWellBoundedCenteredBody_cpDualBody hn
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪cE, x⟫) (cpDualBody n) :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x_max, hx_max, hmax_x⟩ := hbody.isCompact.exists_isMaxOn hbody.nonempty hcont
  have hbdd_sup : BddAbove ((fun x ↦ ⟪cE, x⟫) '' cpDualBody n) :=
    ⟨⟪cE, x_max⟫, by rintro _ ⟨x, hx, rfl⟩; exact hmax_x hx⟩
  refine le_antisymm ?_ ?_
  · refine csSup_le (hbody.nonempty.image _) ?_
    rintro _ ⟨p, hp, rfl⟩
    have h1 : ⟪cE, p⟫ ≤ ∑ k : Fin m, max 0 (cE k) * p k := by
      rw [PiLp.inner_apply]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hp0 := (cpDualBody_subset_unit_box hp k).1
      simpa [mul_comm] using mul_le_mul_of_nonneg_right (le_max_right 0 (cE k)) hp0
    have h2 : ∑ k : Fin m, max 0 (cE k) * p k =
        ∑ q ∈ upperPairs n, W q.1 q.2 * (matOfVec p) q.1 q.2 := by
      rw [hsum_upper (matOfVec p), vecOfMat_matOfVec]
    rw [h2] at h1
    exact h1.trans (hmax_cp ⟨matOfVec p, hp, rfl⟩)
  · classical
    let p_opt : EuclideanSpace ℝ (Fin m) := vecOfMat P_opt
    have hp_opt : p_opt ∈ cpDualBody n := by
      change matOfVec (vecOfMat P_opt) ∈ cpDualSet n
      rwa [matOfVec_vecOfMat hP_opt.1.symm hP_opt.1.diag_zero]
    let p_pos : EuclideanSpace ℝ (Fin m) :=
      WithLp.toLp 2 fun k : Fin m ↦ if 0 ≤ cE k then p_opt k else 0
    have hp_pos_mem : p_pos ∈ cpDualBody n := by
      refine cpDualBody_downward hp_opt (fun k ↦ ?_) (fun k ↦ ?_)
      · dsimp [p_pos]; split_ifs <;> first | exact (cpDualBody_subset_unit_box hp_opt k).1 | rfl
      · dsimp [p_pos]; split_ifs <;> first | rfl | exact (cpDualBody_subset_unit_box hp_opt k).1
    have hinner_eq : ⟪cE, p_pos⟫ = uCp W := by
      dsimp only at hval_opt
      rw [← hval_opt, hsum_upper P_opt, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [p_pos, RCLike.inner_apply, conj_trivial]
      by_cases h0 : 0 ≤ cE k
      · rw [ifPos h0, max_eq_right h0, mul_comm]
      · rw [ifNeg h0, max_eq_left (le_of_lt (not_le.mp h0)), zero_mul, zero_mul]
    rw [← hinner_eq]
    exact le_csSup hbdd_sup ⟨p_pos, hp_pos_mem, rfl⟩

/-- Total polynomial-time decoder from `List Bool` to `ℚ` inverting `encRat`. -/
private def decodeRatWord (bits : List Bool) : ℚ :=
  let p := (Decoder.pair Decoder.intBin Decoder.nat).decode bits
  (p.1 : ℚ) / (p.2 : ℚ)

private theorem decodeRatWord_encRat (q : ℚ) : decodeRatWord (encRat q) = q := by
  dsimp only [decodeRatWord]
  rw [encRat_apply, (Decoder.pair Decoder.intBin Decoder.nat).decode_enc]
  exact Rat.num_div_den q

@[local fun_prop]
private theorem computableInPolyTime_decodeRatWord :
    ComputableInPolyTime decodeRatWord encBits encRat := by
  unfold decodeRatWord
  fun_prop

/-- Total polynomial-time decoder from `List Bool` to `WvalQuery` inverting `encWvalQuery`. -/
private def decodeWvalQuery (bits : List Bool) : WvalQuery :=
  let raw := (Decoder.pair (Decoder.list Decoder.bits)
    (Decoder.pair Decoder.bits Decoder.bits)).decode bits
  ⟨raw.1.map decodeRatWord, decodeRatWord raw.2.1, decodeRatWord raw.2.2⟩

private theorem decodeWvalQuery_enc (w : WvalQuery) :
    decodeWvalQuery (encWvalQuery w) = w := by
  rcases w with ⟨coeffs, rhs, tol⟩
  have hbits : encWvalQuery ⟨coeffs, rhs, tol⟩ =
      encPair (encList encBits) (encPair encBits encBits)
        (coeffs.map encRat, encRat rhs, encRat tol) := by
    rw [encWvalQuery_apply]
    dsimp only [encWvalQueryFields]
    rw [encPair_apply, encPair_apply, encPair_apply, encPair_apply, encList_eq_encList_bits_map]
    rfl
  dsimp only [decodeWvalQuery]
  rw [hbits, (Decoder.pair (Decoder.list Decoder.bits)
    (Decoder.pair Decoder.bits Decoder.bits)).decode_enc]
  simp only [List.map_map, Function.comp_def, decodeRatWord_encRat, List.map_id']

@[local fun_prop]
private theorem computableInPolyTime_decodeWvalQuery :
    ComputableInPolyTime decodeWvalQuery encBits encWvalQuery := by
  unfold decodeWvalQuery
  fun_prop

private def wvalToUcpQuery (w : WvalQuery) : UcpApproxQuery where
  matrix := wvalCoeffsToSymRat w.coeffs
  threshold := w.rhs
  tol := if decide (0 < w.tol) then w.tol / 2 else 1

private def wvalWordToUcpWord (bits : List Bool) : List Bool :=
  encUcpApproxQuery (wvalToUcpQuery (decodeWvalQuery bits))

private theorem computableInPolyTime_wvalWordToUcpWord :
    ComputableInPolyTime wvalWordToUcpWord encBits encBits := by
  have hq : ComputableInPolyTime (fun bits ↦ wvalToUcpQuery (decodeWvalQuery bits))
      encBits encUcpApproxQuery := by
    unfold wvalToUcpQuery
    fun_prop
  exact hq.encoding_comp

/-- Preimage word language `wvalWordToUcpWord ⁻¹' (encUcpApproxQuery '' B)` realizes a valid
`WVAL` oracle on `cpDualBody n` for every `n ≥ 2` whenever `IsUcpApproxLanguage B`. -/
private theorem isWvalOracleFor_preimage_ucp {B : Set UcpApproxQuery}
    (hB : IsUcpApproxLanguage B) {n : ℕ} (hn : 2 ≤ n) :
    IsWvalOracleFor (upperPairList n).length (cpDualBody n)
      (wvalWordToUcpWord ⁻¹' (encUcpApproxQuery '' B)) := by
  intro w hw_len htol
  classical
  set m := (upperPairList n).length
  set q := wvalToUcpQuery w
  have hq_mat : IsNonnegZeroDiagSymRat q.matrix :=
    isNonnegZeroDiagSymRat_wvalCoeffsToSymRat w.coeffs
  have hq_tol_eq : q.tol = w.tol / 2 := by
    dsimp [q, wvalToUcpQuery]; rw [ifPos (decide_eq_true htol)]
  have hq_tol_pos : 0 < q.tol := by rw [hq_tol_eq]; positivity
  have hmem_iff : encWvalQuery w ∈ wvalWordToUcpWord ⁻¹' (encUcpApproxQuery '' B) ↔ q ∈ B := by
    simp only [Set.mem_preimage, wvalWordToUcpWord, decodeWvalQuery_enc,
      encUcpApproxQuery.injective.mem_set_image, q]
  obtain ⟨hacc, hrej⟩ := hB q hq_mat hq_tol_pos
  have hsup := sSup_inner_cpDualBody_eq_uCp hn hw_len
  have hbody := isWellBoundedCenteredBody_cpDualBody hn
  set cE := ratListToEuclid m w.coeffs
  have hcont : ContinuousOn (fun x : EuclideanSpace ℝ (Fin m) ↦ ⟪cE, x⟫) (cpDualBody n) :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨x_max, hx_K, hmax_x⟩ := hbody.isCompact.exists_isMaxOn hbody.nonempty hcont
  have hbdd : BddAbove ((fun x ↦ ⟪cE, x⟫) '' cpDualBody n) :=
    ⟨⟪cE, x_max⟫, by rintro _ ⟨x, hx, rfl⟩; exact hmax_x hx⟩
  have hsSup_eq : sSup ((fun x ↦ ⟪cE, x⟫) '' cpDualBody n) = ⟪cE, x_max⟫ :=
    le_antisymm (csSup_le (hbody.nonempty.image _) (by rintro _ ⟨x, hx, rfl⟩; exact hmax_x hx))
      (le_csSup hbdd ⟨x_max, hx_K, rfl⟩)
  have htolR : (0 : ℝ) < (w.tol : ℝ) := by exact_mod_cast htol
  by_cases hmem : encWvalQuery w ∈ wvalWordToUcpWord ⁻¹' (encUcpApproxQuery '' B)
  · simp only [decide_eq_true hmem, validWvalReply_true]
    have hge := hacc (hmem_iff.mp hmem)
    rw [hq_tol_eq] at hge
    dsimp only [q, wvalToUcpQuery] at hge
    rw [← hsup, hsSup_eq] at hge
    push_cast at hge
    exact ⟨x_max, subset_outerParallel htolR.le hx_K, by linarith⟩
  · simp only [decide_eq_false hmem, validWvalReply_false]
    have hle := hrej (mt hmem_iff.mpr hmem)
    rw [hq_tol_eq] at hle
    dsimp only [q, wvalToUcpQuery] at hle
    rw [← hsup, hsSup_eq] at hle
    push_cast at hle
    intro x hx
    have hx_K' : x ∈ cpDualBody n := innerParallel_subset htolR.le hx
    have hx_le : ⟪cE, x⟫ ≤ ⟪cE, x_max⟫ := hmax_x hx_K'
    linarith

/-! ### Reduction from `Clique` to Centered Weak Membership on `cpDualBody` -/

/-- Augmented simple graph `H` on `Fin (d + 2)` (`d = G.distinctVertices.length`): induced copy of
`G` on `0 .. d - 1`, apex vertex `d` joined to all `0 .. d - 1`, and isolated vertex `d + 1`. -/
private def augGraph (G : Graph) : _root_.SimpleGraph (Fin (G.distinctVertices.length + 2)) where
  Adj i j :=
    i ≠ j ∧
      ((i.1 < G.distinctVertices.length ∧ j.1 = G.distinctVertices.length) ∨
       (j.1 < G.distinctVertices.length ∧ i.1 = G.distinctVertices.length) ∨
       (i.1 < G.distinctVertices.length ∧ j.1 < G.distinctVertices.length ∧
         G.toSimpleGraph.Adj (G.distinctVertices.getD i.1 0) (G.distinctVertices.getD j.1 0)))
  symm := ⟨fun _ _ h ↦ by
    refine ⟨h.1.symm, ?_⟩
    rcases h.2 with h1 | h2 | ⟨hi, hj, hadj⟩
    · exact .inr (.inl h1)
    · exact .inl h2
    · exact .inr (.inr ⟨hj, hi, hadj.symm⟩)⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private def augAdjUpperBool (G : Graph) (d i j : ℕ) : Bool :=
  if decide (j = d) then decide (i < d)
  else if decide (j < d) then G.adjBool (G.distinctVertices.getD i 0) (G.distinctVertices.getD j 0)
  else false

private noncomputable instance instDecidableRelAugGraphAdj (G : Graph) :
    DecidableRel (augGraph G).Adj := fun _ _ ↦
  Classical.propDecidable _

private theorem augAdjUpperBool_eq_true_iff (G : Graph)
    {i j : Fin (G.distinctVertices.length + 2)} (hlt : i < j) :
    augAdjUpperBool G G.distinctVertices.length i.1 j.1 = true ↔ (augGraph G).Adj i j := by
  let d := G.distinctVertices.length
  have hij_ne : i ≠ j := hlt.ne
  have hlt_val : i.1 < j.1 := hlt
  dsimp only [augAdjUpperBool, augGraph]
  by_cases hjd : j.1 = d
  · rw [ifPos (decide_eq_true hjd)]
    have hid : i.1 < d := by omega
    simp [hij_ne, hjd, hid, d]
  · rw [ifNeg (by simp [hjd, d])]
    by_cases hj_lt : j.1 < d
    · have hi_lt : i.1 < d := lt_trans hlt_val hj_lt
      rw [ifPos (decide_eq_true hj_lt), G.adjBool_eq_true_iff]
      simp [hij_ne, hjd, hj_lt, hi_lt, show i.1 ≠ d by omega, d]
    · rw [ifNeg (by simp [hj_lt, d])]
      simp [hjd, hj_lt, d]

/-- For `2 ≤ m₀ ≤ G.distinctVertices.length`, `(G, m₀) ∈ Clique ↔ m₀ + 1 ≤ (augGraph G).cliqueNum`.
-/
private theorem mem_Clique_iff_augGraph_cliqueNum {G : Graph} {m₀ : ℕ}
    (hm2 : 2 ≤ m₀) (_hmd : m₀ ≤ G.distinctVertices.length) :
    (⟨G, m₀⟩ : CliqueInstance) ∈ Clique ↔ m₀ + 1 ≤ (augGraph G).cliqueNum := by
  set d := G.distinctVertices.length
  let apex : Fin (d + 2) := ⟨d, by omega⟩
  let iso : Fin (d + 2) := ⟨d + 1, by omega⟩
  rw [mem_Clique_iff]
  constructor
  · rintro ⟨S, hSV, hS⟩
    dsimp only at hSV hS
    let S_aug : Finset (Fin (d + 2)) :=
      insert apex (Finset.univ.filter fun i : Fin (d + 2) ↦
        i.1 < d ∧ G.distinctVertices.getD i.1 0 ∈ S)
    have hapex_not : apex ∉ Finset.univ.filter (fun i : Fin (d + 2) ↦
        i.1 < d ∧ G.distinctVertices.getD i.1 0 ∈ S) := by
      simp [apex]
    have hcard_base : (Finset.univ.filter fun i : Fin (d + 2) ↦
        i.1 < d ∧ G.distinctVertices.getD i.1 0 ∈ S).card = S.card := by
      have himg : (Finset.univ.filter fun i : Fin (d + 2) ↦
          i.1 < d ∧ G.distinctVertices.getD i.1 0 ∈ S).image
          (fun i ↦ G.distinctVertices.getD i.1 0) = S := by
        ext v
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rintro ⟨_, ⟨_, hv⟩, rfl⟩; exact hv, fun hvS ↦ ?_⟩
        obtain ⟨idx, hidx, hget⟩ :=
          List.mem_iff_getElem.mp (Graph.mem_distinctVertices.mpr (hSV v hvS))
        refine ⟨⟨idx, by omega⟩, ⟨hidx, ?_⟩, ?_⟩
        · rwa [List.getD_eq_getElem _ _ hidx, hget]
        · rw [List.getD_eq_getElem _ _ hidx, hget]
      conv_rhs => rw [← himg]
      rw [Finset.card_image_of_injOn]
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 : i₁.1 < d := (Finset.mem_filter.mp hi₁).2.1
      have h2 : i₂.1 < d := (Finset.mem_filter.mp hi₂).2.1
      dsimp only at heq
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
      exact Fin.ext (G.nodup_distinctVertices.getElem_inj_iff.mp heq)
    have hclique : (augGraph G).IsClique (S_aug : Set (Fin (d + 2))) := by
      intro i hi j hj hij
      rcases Finset.mem_insert.mp hi with rfl | hi' <;>
        rcases Finset.mem_insert.mp hj with rfl | hj'
      · exact absurd rfl hij
      · obtain ⟨hj_lt, _⟩ := (Finset.mem_filter.mp hj').2
        exact ⟨hij, .inr (.inl ⟨hj_lt, rfl⟩)⟩
      · obtain ⟨hi_lt, _⟩ := (Finset.mem_filter.mp hi').2
        exact ⟨hij, .inl ⟨hi_lt, rfl⟩⟩
      · obtain ⟨hi_lt, hiS⟩ := (Finset.mem_filter.mp hi').2
        obtain ⟨hj_lt, hjS⟩ := (Finset.mem_filter.mp hj').2
        have hv_ne : G.distinctVertices.getD i.1 0 ≠ G.distinctVertices.getD j.1 0 := by
          rw [List.getD_eq_getElem _ _ hi_lt, List.getD_eq_getElem _ _ hj_lt]
          exact fun h ↦ hij (Fin.ext (G.nodup_distinctVertices.getElem_inj_iff.mp h))
        exact ⟨hij, .inr (.inr ⟨hi_lt, hj_lt, hS.isClique hiS hjS hv_ne⟩)⟩
    have hcard_aug : S_aug.card = m₀ + 1 := by
      dsimp [S_aug]
      rw [Finset.card_insert_of_notMem hapex_not, hcard_base, hS.card_eq]
    exact hcard_aug ▸ hclique.card_le_cliqueNum
  · intro hle
    obtain ⟨T_max, hT_max⟩ := (augGraph G).exists_isNClique_cliqueNum
    obtain ⟨T, hT_sub, hT_card⟩ :=
      Finset.exists_subset_card_eq (n := m₀ + 1) (hT_max.card_eq ▸ hle)
    have hT_cl : (augGraph G).IsClique (T : Set (Fin (d + 2))) :=
      hT_max.isClique.subset hT_sub
    have hiso_not : iso ∉ T := by
      intro hiso
      have hcard_ge : 2 ≤ T.card := by omega
      obtain ⟨u, huT, v, hvT, huv⟩ := Finset.one_lt_card.mp hcard_ge
      by_cases hu : u = iso
      · subst hu
        have hadj := hT_cl huT hvT huv
        rcases hadj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> (dsimp [iso] at h1 h2; omega)
      · have hadj := hT_cl huT hiso hu
        rcases hadj.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2, _⟩ <;> (dsimp [iso] at h1 h2; omega)
    let T_base : Finset (Fin (d + 2)) := T.erase apex
    have hT_base_lt : ∀ i ∈ T_base, i.1 < d := by
      intro i hi
      have hne_apex : i ≠ apex := Finset.ne_of_mem_erase hi
      have hiT : i ∈ T := Finset.mem_of_mem_erase hi
      have hne_iso : i ≠ iso := fun h ↦ hiso_not (h ▸ hiT)
      have h1 : i.1 ≠ d := fun h ↦ hne_apex (Fin.ext h)
      have h2 : i.1 ≠ d + 1 := fun h ↦ hne_iso (Fin.ext h)
      have := i.2
      omega
    have hT_base_card : m₀ ≤ T_base.card := by
      by_cases ha : apex ∈ T
      · dsimp only [T_base]; rw [Finset.card_erase_of_mem ha, hT_card]; omega
      · dsimp only [T_base]; rw [Finset.erase_eq_of_notMem ha, hT_card]; omega
    obtain ⟨U, hU_sub, hU_card⟩ := Finset.exists_subset_card_eq hT_base_card
    let S : Finset ℕ := U.image (fun i : Fin (d + 2) ↦ G.distinctVertices.getD i.1 0)
    have hinj : Set.InjOn (fun i : Fin (d + 2) ↦ G.distinctVertices.getD i.1 0) U := by
      intro i₁ hi₁ i₂ hi₂ heq
      have h1 := hT_base_lt i₁ (hU_sub hi₁)
      have h2 := hT_base_lt i₂ (hU_sub hi₂)
      dsimp only at heq
      rw [List.getD_eq_getElem _ _ h1, List.getD_eq_getElem _ _ h2] at heq
      exact Fin.ext (G.nodup_distinctVertices.getElem_inj_iff.mp heq)
    refine ⟨S, fun v hv ↦ ?_, ?_⟩
    · obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hv
      have hilt := hT_base_lt i (hU_sub hiU)
      rw [List.getD_eq_getElem _ _ hilt]
      exact Graph.mem_distinctVertices.mp (List.getElem_mem hilt)
    · rw [SimpleGraph.isNClique_iff]
      refine ⟨fun u hu v hv huv ↦ ?_, by rw [Finset.card_image_of_injOn hinj, hU_card]⟩
      obtain ⟨i, hiU, rfl⟩ := Finset.mem_image.mp hu
      obtain ⟨j, hjU, rfl⟩ := Finset.mem_image.mp hv
      have hij : i ≠ j :=
        fun h ↦ huv (congrArg (fun x : Fin (d + 2) ↦ G.distinctVertices.getD x.1 0) h)
      have hiT : i ∈ T := Finset.mem_of_mem_erase (hU_sub hiU)
      have hjT : j ∈ T := Finset.mem_of_mem_erase (hU_sub hjU)
      have hi_lt := hT_base_lt i (hU_sub hiU)
      have hj_lt := hT_base_lt j (hU_sub hjU)
      rcases (hT_cl hiT hjT hij).2 with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨_, _, hadj⟩
      · omega
      · omega
      · exact hadj

private def cliqueMainPoint (gk : CliqueInstance) : List ℚ :=
  let d := gk.graph.distinctVertices.length
  let nQ : ℚ := (d : ℚ) + 2
  let rQ : ℚ := (gk.m : ℚ)
  let t : ℚ := (rQ / (rQ - 1) + (rQ + 1) / rQ) / 2
  let η : ℚ := 1 / (16 * (nQ * nQ))
  (upperPairList (d + 2)).map fun p ↦
    (if augAdjUpperBool gk.graph d p.1 p.2 then t / 2 else 0) + η

private def cliqueMainInput (gk : CliqueInstance) : CenteredWmemInput :=
  let d := gk.graph.distinctVertices.length
  let nQ : ℚ := (d : ℚ) + 2
  { center := cpCenterList (d + 2)
    r := 1 / 4
    R := nQ
    point := cliqueMainPoint gk
    tol := (1 / (16 * (nQ * nQ))) / 4 }

/-- Construct the `CenteredWmemInput` for `gk : CliqueInstance`. -/
private def cliqueToWmemInput (gk : CliqueInstance) : CenteredWmemInput :=
  if decide (gk.m < 2) || decide (gk.graph.distinctVertices.length < gk.m) then
    { center := cpCenterList 3, r := 1 / 4, R := 3, point := cpCenterList 3, tol := 1 / 8 }
  else cliqueMainInput gk

private theorem computableInPolyTime_cliqueToWmemInput :
    ComputableInPolyTime cliqueToWmemInput encCliqueInstance encCenteredWmemInput := by
  have hg : ComputableInPolyTime (fun gk : CliqueInstance ↦ gk.graph) encCliqueInstance encGraph :=
    encCliqueInstance_graph_polyTime ComputableInPolyTime.id'
  have hm : ComputableInPolyTime (fun gk : CliqueInstance ↦ gk.m) encCliqueInstance encNat :=
    encCliqueInstance_m_polyTime ComputableInPolyTime.id'
  have hd_u : ComputableInPolyTime (fun gk : CliqueInstance ↦ gk.graph.distinctVertices.length)
      encCliqueInstance encUnary :=
    (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hg)
  have hd_b : ComputableInPolyTime (fun gk : CliqueInstance ↦ gk.graph.distinctVertices.length)
      encCliqueInstance encNat :=
    (ComputableInPolyTime.length_list_binary encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hg)
  have hguard : ComputableInPolyTime
      (fun gk : CliqueInstance ↦
        decide (gk.m < 2) || decide (gk.graph.distinctVertices.length < gk.m))
      encCliqueInstance encBool :=
    ComputableInPolyTime.bool_or.comp
      ((ComputableInPolyTime.binary_lt' hm (ComputableInPolyTime.const 2)).prod
       (ComputableInPolyTime.binary_lt' hd_b hm))
  have hn_u := ComputableInPolyTime.unary_add' hd_u (ComputableInPolyTime.const 2)
  have hnQ := ComputableInPolyTime.rat_add'
    (ComputableInPolyTime.rat_natCast.comp hd_b) (ComputableInPolyTime.const 2)
  have hrQ := ComputableInPolyTime.rat_natCast.comp hm
  have ht := ComputableInPolyTime.rat_div'
    (ComputableInPolyTime.rat_add'
      (ComputableInPolyTime.rat_div' hrQ
        (ComputableInPolyTime.rat_sub' hrQ (ComputableInPolyTime.const 1)))
      (ComputableInPolyTime.rat_div'
        (ComputableInPolyTime.rat_add' hrQ (ComputableInPolyTime.const 1)) hrQ))
    (ComputableInPolyTime.const 2)
  have hη := ComputableInPolyTime.rat_div' (ComputableInPolyTime.const 1)
    (ComputableInPolyTime.rat_mul' (ComputableInPolyTime.const 16)
      (ComputableInPolyTime.rat_mul' hnQ hnQ))
  have hpairs := computableInPolyTime_upperPairList.comp hn_u
  have hcenter : ComputableInPolyTime
      (fun gk : CliqueInstance ↦ cpCenterList (gk.graph.distinctVertices.length + 2))
      encCliqueInstance (encList encRat) := by
    unfold cpCenterList
    exact ComputableInPolyTime.mapWithInput hpairs (ComputableInPolyTime.const (1 / 4 : ℚ))
  have hadj_step : ComputableInPolyTime
      (fun q : CliqueInstance × (ℕ × ℕ) ↦
        augAdjUpperBool q.1.graph q.1.graph.distinctVertices.length q.2.1 q.2.2)
      (encPair encCliqueInstance (encPair encUnary encUnary)) encBool := by
    have := hd_u.comp (ComputableInPolyTime.fst encCliqueInstance (encPair encUnary encUnary))
    unfold augAdjUpperBool; fun_prop
  have hpoint : ComputableInPolyTime cliqueMainPoint encCliqueInstance (encList encRat) :=
    ComputableInPolyTime.mapWithInput hpairs
      (ComputableInPolyTime.rat_add'
        (hadj_step.ite'
          (ComputableInPolyTime.rat_div' (ht.comp (ComputableInPolyTime.fst _ _))
            (ComputableInPolyTime.const 2))
          (ComputableInPolyTime.const 0))
        (hη.comp (ComputableInPolyTime.fst _ _)))
  have hmain : ComputableInPolyTime cliqueMainInput encCliqueInstance encCenteredWmemInput :=
    encCenteredWmemInput_mk_polyTime hcenter (ComputableInPolyTime.const (1 / 4 : ℚ)) hnQ hpoint
      (ComputableInPolyTime.rat_div' hη (ComputableInPolyTime.const 4))
  exact hguard.ite' (ComputableInPolyTime.const _) hmain

/-- Soundness of the Motzkin–Straus `WMEM` gap when `2 ≤ gk.m ≤ d`: any valid `WMEM` reply `b` on
`cliqueToWmemInput gk` against `cpDualBody (d + 2)` satisfies `!b = true ↔ gk ∈ Clique`. -/
private theorem validWmemReply_clique_iff {gk : CliqueInstance}
    (hm2 : 2 ≤ gk.m) (hmd : gk.m ≤ gk.graph.distinctVertices.length) {b : Bool}
    (hvalid : ValidWmemReply (cpDualBody (gk.graph.distinctVertices.length + 2))
      (cliqueToWmemInput gk).point (cliqueToWmemInput gk).tol b) :
    (!b = true) ↔ gk ∈ Clique := by
  set d := gk.graph.distinctVertices.length
  set n := d + 2
  have hn2 : 2 ≤ n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  set m := (upperPairList n).length
  have hguard_false : (decide (gk.m < 2) || decide (d < gk.m)) = false := by
    simp [not_lt.mpr hm2, not_lt.mpr hmd]
  set rQ : ℚ := (gk.m : ℚ)
  set tQ : ℚ := (rQ / (rQ - 1) + (rQ + 1) / rQ) / 2
  set nQ : ℚ := (d : ℚ) + 2
  set ηQ : ℚ := 1 / (16 * (nQ * nQ))
  have hpoint_eq : (cliqueToWmemInput gk).point =
      (upperPairList n).map fun p ↦
        (if augAdjUpperBool gk.graph d p.1 p.2 then tQ / 2 else 0) + ηQ := by
    dsimp only [cliqueToWmemInput]
    rw [show (decide (gk.m < 2) || decide (gk.graph.distinctVertices.length < gk.m)) = false
      from hguard_false]
    rfl
  have htol_eq : (cliqueToWmemInput gk).tol = ηQ / 4 := by
    dsimp only [cliqueToWmemInput]
    rw [show (decide (gk.m < 2) || decide (gk.graph.distinctVertices.length < gk.m)) = false
      from hguard_false]
    rfl
  rw [hpoint_eq, htol_eq] at hvalid
  set yL := (upperPairList n).map fun p ↦
    (if augAdjUpperBool gk.graph d p.1 p.2 then tQ / 2 else 0) + ηQ
  set yE := ratListToEuclid m yL
  set rR : ℝ := (gk.m : ℝ)
  set tR : ℝ := (rR / (rR - 1) + (rR + 1) / rR) / 2
  set ηR : ℝ := 1 / (16 * (n : ℝ) ^ 2)
  have hrR_ge2 : (2 : ℝ) ≤ rR := by dsimp only [rR]; exact_mod_cast hm2
  have hrR_lt_n : rR + 1 ≤ (n : ℝ) := by
    dsimp only [rR, n]; exact_mod_cast (show gk.m + 1 ≤ d + 2 by omega)
  have hrR1_pos : 0 < rR - 1 := by linarith
  have hrR_pos : 0 < rR := by linarith
  have hnR_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hηR_pos : 0 < ηR := by dsimp [ηR]; positivity
  have hη_cast : (ηQ : ℝ) = ηR := by
    dsimp [ηQ, nQ, ηR, n]; push_cast; ring
  have ht_cast : (tQ : ℝ) = tR := by
    dsimp [tQ, rQ, tR, rR]; push_cast; rfl
  -- Coordinate formula for yE k!
  have hyE_coord : ∀ k : Fin m,
      let q := upperPairFinEquiv n k
      yE k = (if (augGraph gk.graph).Adj q.1.1 q.1.2 then tR / 2 else 0) + ηR := fun k ↦ by
    intro q
    have hk : k.1 < (upperPairList n).length := k.2
    have hlt : q.1.1 < q.1.2 := mem_upperPairs.mp q.2
    have hp_eq : (upperPairList n)[k.1] = (q.1.1.1, q.1.2.1) := rfl
    simp only [yE, ratListToEuclid_apply, yL, List.getD_eq_getElem?_getD,
      List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some, hp_eq]
    by_cases hadj : (augGraph gk.graph).Adj q.1.1 q.1.2
    · have hb : augAdjUpperBool gk.graph d q.1.1.1 q.1.2.1 = true :=
        (augAdjUpperBool_eq_true_iff gk.graph hlt).mpr hadj
      rw [ifPos hb, ifPos hadj]; push_cast; rw [ht_cast, hη_cast]
    · have hb : augAdjUpperBool gk.graph d q.1.1.1 q.1.2.1 = false :=
        Bool.eq_false_iff.mpr (mt (augAdjUpperBool_eq_true_iff gk.graph hlt).mp hadj)
      rw [ifNeg (by simp [hb]), ifNeg hadj]; push_cast; rw [hη_cast]
  -- Quadratic identity 2 * ∑_{p ∈ upperPairs n} w p.1 * w p.2 * (if Adj then 1 else 0) = w ⬝ᵥ A_H
  -- *ᵥ
  -- w
  have hadj_sum : ∀ w : Fin n → ℝ,
      2 * (∑ p ∈ upperPairs n,
        w p.1 * w p.2 * (if (augGraph gk.graph).Adj p.1 p.2 then (1 : ℝ) else 0)) =
      w ⬝ᵥ ((augGraph gk.graph).adjMatrix ℝ *ᵥ w) := fun w ↦ by
    let AH : Matrix (Fin n) (Fin n) ℝ := (augGraph gk.graph).adjMatrix ℝ
    have hAH_sym : AH.IsSymm := (augGraph gk.graph).isSymm_adjMatrix
    have hAH_diag : ∀ i, AH i i = 0 := fun i ↦ by simp [AH]
    have hquad := quadForm_allOnes_sub_two hAH_sym hAH_diag w
    have hw1 : w ⬝ᵥ (allOnesMatrix n *ᵥ w) = (∑ i : Fin n, w i) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, ← Finset.sum_mul, sq]
    rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hw1] at hquad
    have hcongr : ∑ p ∈ upperPairs n, w p.1 * w p.2 * AH p.1 p.2 =
        ∑ p ∈ upperPairs n,
          w p.1 * w p.2 * (if (augGraph gk.graph).Adj p.1 p.2 then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl fun p _ ↦ by simp [AH, SimpleGraph.adjMatrix_apply]
    rw [hcongr] at hquad
    linarith
  have h2pairs_le : ∀ w : Fin n → ℝ, (∀ i, 0 ≤ w i) → ∑ i : Fin n, w i = 1 →
      2 * (∑ p ∈ upperPairs n, w p.1 * w p.2) ≤ 1 := fun w hw0 hw1 ↦ by
    have hI := quadForm_allOnes_sub_two
      ((allOnesMatrix_isSymm n).sub Matrix.isSymm_one)
      (fun i ↦ by simp) w
    have h1 : allOnesMatrix n - (2 : ℝ) • (allOnesMatrix n - 1) =
        (2 : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) - allOnesMatrix n := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.smul_apply, allOnesMatrix_apply,
        Matrix.one_apply, smul_eq_mul]
      split_ifs <;> ring
    rw [h1, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_smul, smul_eq_mul] at hI
    have hww : 0 ≤ w ⬝ᵥ w := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (w i)
    have hw1w : w ⬝ᵥ (allOnesMatrix n *ᵥ w) = 1 := by
      simp [dotProduct, Matrix.mulVec, hw1]
    have hp1 : ∑ p ∈ upperPairs n, w p.1 * w p.2 * (allOnesMatrix n - 1) p.1 p.2 =
        ∑ p ∈ upperPairs n, w p.1 * w p.2 :=
      Finset.sum_congr rfl fun p hp ↦ by simp [(mem_upperPairs.mp hp).ne]
    rw [hw1w, hp1, hw1, one_pow] at hI
    linarith
  rw [mem_Clique_iff_augGraph_cliqueNum hm2 hmd]
  by_cases hcl : gk.m + 1 ≤ (augGraph gk.graph).cliqueNum
  · -- YES-instance: show yE ∉ outerParallel (cpDualBody n) (ηQ / 4), forcing b = false!
    refine iff_of_true ?_ hcl
    by_contra hb_not
    have hb_true : b = true := by cases b <;> first | exact absurd rfl hb_not | rfl
    rw [hb_true, validWmemReply_true] at hvalid
    obtain ⟨z, hz_body, hdist⟩ := hvalid
    obtain ⟨T_max, hT_max⟩ := (augGraph gk.graph).exists_isNClique_cliqueNum
    obtain ⟨S, hS_sub, hS_card⟩ :=
      Finset.exists_subset_card_eq (n := gk.m + 1) (hT_max.card_eq ▸ hcl)
    have hS_cl : (augGraph gk.graph).IsNClique (gk.m + 1) S := ⟨hT_max.isClique.subset hS_sub,
      hS_card⟩
    obtain ⟨wSimp, hw_quad⟩ :=
      SimpleGraph.exists_stdSimplex_quadraticForm_adjMatrix_eq_of_isNClique
        (K := ℝ) (augGraph gk.graph) (by omega) hS_cl
    set w : Fin n → ℝ := fun i ↦ wSimp.weights i
    have hw0 : ∀ i, 0 ≤ w i := wSimp.weights_nonneg
    have hw1 : ∑ i : Fin n, w i = 1 := wSimp.total_of_fintype
    have hz_ge : ∀ p ∈ upperPairs n,
        (tR / 2) * (if (augGraph gk.graph).Adj p.1 p.2 then 1 else 0) ≤
          matOfVec z p.1 p.2 := fun p hp ↦ by
      let k : Fin m := (upperPairFinEquiv n).symm ⟨p, hp⟩
      have hqk : upperPairFinEquiv n k = ⟨p, hp⟩ := Equiv.apply_symm_apply _ _
      have hcoord : |yE k - z k| ≤ (ηR / 4) := by
        have h1 : |yE k - z k| ≤ ‖yE - z‖ := by
          simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (yE - z) k
        have h2 : ((ηQ / 4 : ℚ) : ℝ) = ηR / 4 := by push_cast; rw [hη_cast]
        exact h1.trans (h2 ▸ hdist)
      have hyk := hyE_coord k
      rw [hqk] at hyk
      dsimp only at hyk
      have hzk : matOfVec z p.1 p.2 = z k := by
        dsimp [matOfVec, k]; rw [difPos (mem_upperPairs.mp hp)]
      rw [hzk]
      have habs := (abs_le.mp hcoord).2
      split_ifs at hyk ⊢ <;> linarith
    have hcop := hz_body.2 w hw0
    rw [quadForm_allOnes_sub_two (matOfVec_isSymm z) (matOfVec_diag z) w, hw1, one_pow] at hcop
    have hsum_ge : tR * (w ⬝ᵥ ((augGraph gk.graph).adjMatrix ℝ *ᵥ w)) ≤
        4 * ∑ p ∈ upperPairs n, w p.1 * w p.2 * matOfVec z p.1 p.2 := by
      rw [← hadj_sum w]
      have h1 : tR * (2 * ∑ p ∈ upperPairs n,
          w p.1 * w p.2 * (if (augGraph gk.graph).Adj p.1 p.2 then (1 : ℝ) else 0)) =
          4 * ∑ p ∈ upperPairs n,
            w p.1 * w p.2 * ((tR / 2) *
              (if (augGraph gk.graph).Adj p.1 p.2 then (1 : ℝ) else 0)) := by
        simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ ↦ by ring
      rw [h1]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by norm_num)
      exact mul_le_mul_of_nonneg_left (hz_ge p hp) (mul_nonneg (hw0 p.1) (hw0 p.2))
    have ht_prod : 1 < tR * (1 - 1 / ((gk.m + 1 : ℕ) : ℝ)) := by
      have hcast1 : ((gk.m + 1 : ℕ) : ℝ) = rR + 1 := by dsimp [rR]; push_cast; rfl
      rw [hcast1]
      have hr1_pos : 0 < rR + 1 := by linarith
      have hr2_ne : rR ^ 2 - 1 ≠ 0 := by nlinarith
      have hid : tR * (1 - 1 / (rR + 1)) = 1 + 1 / (2 * (rR ^ 2 - 1)) := by
        dsimp [tR]
        field_simp [hrR1_pos.ne', hrR_pos.ne', hr1_pos.ne', hr2_ne]
        ring
      rw [hid]
      have : 0 < 1 / (2 * (rR ^ 2 - 1)) := div_pos zero_lt_one (by nlinarith)
      linarith
    rw [hw_quad] at hsum_ge
    linarith
  · -- NO-instance: ω(H) ≤ gk.m, so yE ∈ innerParallel (cpDualBody n) (ηQ / 4), forcing b = true!
    have homega_le : (augGraph gk.graph).cliqueNum ≤ gk.m := Nat.lt_succ_iff.mp (not_le.mp hcl)
    refine iff_of_false ?_ hcl
    intro hb_false_eq
    have hb_eq_false : b = false := by cases b <;> first | rfl | simp at hb_false_eq
    rw [hb_eq_false, validWmemReply_false] at hvalid
    apply hvalid
    intro q hq_ball
    rw [Metric.mem_closedBall, dist_eq_norm] at hq_ball
    have htol_R : ((ηQ / 4 : ℚ) : ℝ) = ηR / 4 := by push_cast; rw [hη_cast]
    rw [htol_R] at hq_ball
    have hq_diff : ∀ k : Fin m, |q k - yE k| ≤ ηR / 4 := fun k ↦ by
      have h1 : |q k - yE k| ≤ ‖q - yE‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (q - yE) k
      exact h1.trans hq_ball
    have ht_nn : 0 ≤ tR := by dsimp [tR]; positivity
    have hq0 : ∀ k : Fin m, 0 ≤ q k := fun k ↦ by
      have hyk := hyE_coord k
      have habs := (abs_le.mp (hq_diff k)).1
      have hy_ge : ηR ≤ yE k := by
        rw [hyk]
        split_ifs <;> linarith
      linarith
    refine ⟨⟨matOfVec_isSymm q, matOfVec_diag q, fun i j ↦ ?_⟩, fun x hx ↦ ?_⟩
    · dsimp only [matOfVec, Matrix.of_apply]
      split_ifs <;> [exact hq0 _; exact hq0 _; exact le_rfl]
    · by_cases hx0 : ∑ i : Fin n, x i = 0
      · have hall0 : ∀ i, x i = 0 := fun i ↦
          (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ hx j).mp hx0 i (Finset.mem_univ i)
        rw [show x = 0 from funext hall0]; simp
      · have hs_pos : 0 < ∑ i : Fin n, x i :=
          lt_of_le_of_ne (Finset.sum_nonneg fun i _ ↦ hx i) (Ne.symm hx0)
        set s := ∑ i : Fin n, x i
        let w : Fin n → ℝ := fun i ↦ x i / s
        have hw0 : ∀ i, 0 ≤ w i := fun i ↦ div_nonneg (hx i) hs_pos.le
        have hw1 : ∑ i : Fin n, w i = 1 := by
          dsimp [w]; rw [← Finset.sum_div, div_self hs_pos.ne']
        let wSimp : Convexity.StdSimplex ℝ (Fin n) :=
          ⟨Finsupp.equivFunOnFinite.symm w, fun i ↦ by simpa using hw0 i,
            by simpa [Finsupp.sum_fintype] using hw1⟩
        have hms := SimpleGraph.quadraticForm_adjMatrix_le_stdSimplex (augGraph gk.graph) wSimp
        have hw_eq : (wSimp.weights : Fin n → ℝ) = w := Finsupp.coe_equivFunOnFinite_symm w
        rw [hw_eq] at hms
        have hcliq_pos : 1 ≤ (augGraph gk.graph).cliqueNum :=
          Nat.one_le_iff_ne_zero.mpr (augGraph gk.graph).cliqueNum_ne_zero_of_finite
        have hms_r : w ⬝ᵥ ((augGraph gk.graph).adjMatrix ℝ *ᵥ w) ≤ 1 - 1 / rR := by
          have hc1 : (0 : ℝ) < ((augGraph gk.graph).cliqueNum : ℝ) := by exact_mod_cast hcliq_pos
          have hc2 : ((augGraph gk.graph).cliqueNum : ℝ) ≤ rR := by
            dsimp only [rR]; exact_mod_cast homega_le
          linarith [one_div_le_one_div_of_le hc1 hc2]
        have hq_le : ∀ p ∈ upperPairs n,
            matOfVec q p.1 p.2 ≤
              (tR / 2) * (if (augGraph gk.graph).Adj p.1 p.2 then 1 else 0) +
                (5 / 4 : ℝ) * ηR := fun p hp ↦ by
          let k : Fin m := (upperPairFinEquiv n).symm ⟨p, hp⟩
          have hqk : upperPairFinEquiv n k = ⟨p, hp⟩ := Equiv.apply_symm_apply _ _
          have hyk := hyE_coord k
          rw [hqk] at hyk
          dsimp only at hyk
          have hqk_val : matOfVec q p.1 p.2 = q k := by
            dsimp [matOfVec, k]; rw [difPos (mem_upperPairs.mp hp)]
          rw [hqk_val]
          have habs := (abs_le.mp (hq_diff k)).2
          split_ifs at hyk ⊢ <;> linarith
        have h4w_le : 4 * (∑ p ∈ upperPairs n, w p.1 * w p.2 * matOfVec q p.1 p.2) ≤ 1 := by
          have hstep1 : 4 * (∑ p ∈ upperPairs n, w p.1 * w p.2 * matOfVec q p.1 p.2) ≤
              tR * (w ⬝ᵥ ((augGraph gk.graph).adjMatrix ℝ *ᵥ w)) +
                (5 / 2 : ℝ) * ηR * (2 * ∑ p ∈ upperPairs n, w p.1 * w p.2) := by
            rw [← hadj_sum w]
            have hrhs_eq : tR * (2 * ∑ p ∈ upperPairs n,
                w p.1 * w p.2 * (if (augGraph gk.graph).Adj p.1 p.2 then (1 : ℝ) else 0)) +
                (5 / 2 : ℝ) * ηR * (2 * ∑ p ∈ upperPairs n, w p.1 * w p.2) =
                4 * ∑ p ∈ upperPairs n, w p.1 * w p.2 *
                  ((tR / 2) * (if (augGraph gk.graph).Adj p.1 p.2 then (1 : ℝ) else 0) +
                    (5 / 4 : ℝ) * ηR) := by
              simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun p _ ↦ by ring
            rw [hrhs_eq]
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p hp ↦ ?_) (by norm_num)
            exact mul_le_mul_of_nonneg_left (hq_le p hp) (mul_nonneg (hw0 p.1) (hw0 p.2))
          have ht_prod : tR * (1 - 1 / rR) = 1 - 1 / (2 * rR ^ 2) := by
            dsimp [tR]
            field_simp [hrR1_pos.ne', hrR_pos.ne']
            ring
          have hr_sq_le_n : rR ^ 2 ≤ (n : ℝ) ^ 2 :=
            pow_le_pow_left₀ hrR_pos.le (by linarith) 2
          have hgap_ge : 1 / (2 * (n : ℝ) ^ 2) ≤ 1 / (2 * rR ^ 2) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          have hpair_bd := h2pairs_le w hw0 hw1
          have hη_val : (5 / 2 : ℝ) * ηR = 5 / (32 * (n : ℝ) ^ 2) := by
            dsimp [ηR]; ring
          have hgap_eta : (5 / 2 : ℝ) * ηR ≤ 1 / (2 * (n : ℝ) ^ 2) := by
            have h16 : (1 : ℝ) / (2 * (n : ℝ) ^ 2) = 16 / (32 * (n : ℝ) ^ 2) := by
              field_simp; ring
            rw [hη_val, h16]
            exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
          have h1 : tR * (w ⬝ᵥ ((augGraph gk.graph).adjMatrix ℝ *ᵥ w)) ≤
              1 - 1 / (2 * (n : ℝ) ^ 2) := by
            calc tR * (w ⬝ᵥ ((augGraph gk.graph).adjMatrix ℝ *ᵥ w))
                ≤ tR * (1 - 1 / rR) := mul_le_mul_of_nonneg_left hms_r ht_nn
              _ = 1 - 1 / (2 * rR ^ 2) := ht_prod
              _ ≤ 1 - 1 / (2 * (n : ℝ) ^ 2) := by linarith
          have h2 : (5 / 2 : ℝ) * ηR * (2 * ∑ p ∈ upperPairs n, w p.1 * w p.2) ≤
              (5 / 2 : ℝ) * ηR := by
            nlinarith [hηR_pos]
          linarith
        -- Rescale from w = x / s back to x!
        rw [quadForm_allOnes_sub_two (matOfVec_isSymm q) (matOfVec_diag q) x]
        have hscale : ∑ p ∈ upperPairs n, x p.1 * x p.2 * matOfVec q p.1 p.2 =
            s ^ 2 * ∑ p ∈ upperPairs n, w p.1 * w p.2 * matOfVec q p.1 p.2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun p _ ↦ ?_
          dsimp [w]; field_simp [hs_pos.ne']
        rw [hscale]
        nlinarith [sq_nonneg s]

/-- **Proposition 5.9 (`prop:cp-hardness`, oracle language form)**: every oracle language
`B : Set UcpApproxQuery` answering `U_CP(W)` to prescribed rational additive accuracy on
nonnegative zero-diagonal symmetric rational matrices (`IsUcpApproxLanguage B`) is `NP`-hard under
polynomial-time Turing reductions (`NPTuringHard encUcpApproxQuery B`). -/
theorem prop_cp_hardness {B : Set UcpApproxQuery} (hB : IsUcpApproxLanguage B) :
    NPTuringHard encUcpApproxQuery B := by
  let A_B : Set (List Bool) := wvalWordToUcpWord ⁻¹' (encUcpApproxQuery '' B)
  have hred_oracle : PolyTimeReducible encBits encBits A_B (encUcpApproxQuery '' B) :=
    ⟨wvalWordToUcpWord, computableInPolyTime_wvalWordToUcpWord, fun _ ↦ Iff.rfl⟩
  let invTol (gk : CliqueInstance) : ℕ :=
    let n := gk.graph.distinctVertices.length + 2
    64 * (n * (n * n))
  have hinv_poly : ComputableInPolyTime invTol encCliqueInstance encUnary := by
    have hd := (ComputableInPolyTime.length_list encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp
        (encCliqueInstance_graph_polyTime ComputableInPolyTime.id'))
    have hn := ComputableInPolyTime.unary_add' hd (ComputableInPolyTime.const 2)
    have hn3 := ComputableInPolyTime.unary_mul.comp
      (hn.prod (ComputableInPolyTime.unary_mul.comp (hn.prod hn)))
    exact (ComputableInPolyTime.unary_mul.comp ((ComputableInPolyTime.const 64).prod hn3)).of_enc_eq
      fun _ ↦ congrArg encUnary rfl
  obtain ⟨prog, hPPT, hSpec⟩ :=
    exists_oraclePPT_centeredWmem_polyPrecision encCliqueInstance cliqueToWmemInput invTol
      computableInPolyTime_cliqueToWmemInput hinv_poly
  let wmemDec (gk : CliqueInstance) : Bool :=
    OracleComp.interpret (m := Id) (languageOracle A_B) (prog gk)
  have hwmem_poly : ComputableInPolyTimeWithOracle A_B wmemDec encCliqueInstance encBool :=
    ⟨prog, hPPT, fun _ ↦ rfl⟩
  let combine (gk : CliqueInstance) (b : Bool) : Bool :=
    if decide (gk.m < 1) then true
    else if decide (gk.m < 2) then !gk.graph.distinctVertices.isEmpty
    else if decide (gk.graph.distinctVertices.length < gk.m) then false
    else !b
  have hcombine_poly : ComputableInPolyTime (fun p : CliqueInstance × Bool ↦ combine p.1 p.2)
      (encPair encCliqueInstance encBool) encBool := by
    have hg := encCliqueInstance_graph_polyTime (ComputableInPolyTime.fst encCliqueInstance encBool)
    have hd_bin := (ComputableInPolyTime.length_list_binary encNat).comp
      (Graph.computableInPolyTime_distinctVertices.comp hg)
    have hm_bin := encCliqueInstance_m_polyTime (ComputableInPolyTime.fst encCliqueInstance encBool)
    have his_empty := ComputableInPolyTime.bool_not.comp
      ((ComputableInPolyTime.listIsEmpty' encNat).comp
        (Graph.computableInPolyTime_distinctVertices.comp hg))
    exact (ComputableInPolyTime.binary_lt' hm_bin (ComputableInPolyTime.const 1)).ite'
      (ComputableInPolyTime.const true)
      ((ComputableInPolyTime.binary_lt' hm_bin (ComputableInPolyTime.const 2)).ite' his_empty
        ((ComputableInPolyTime.binary_lt' hd_bin hm_bin).ite' (ComputableInPolyTime.const false)
          (ComputableInPolyTime.bool_not.comp (ComputableInPolyTime.snd _ _))))
  have hdec_AB : Clique ∈ PWithOracle A_B encCliqueInstance := by
    refine ⟨fun gk ↦ combine gk (wmemDec gk), hwmem_poly.map_with hcombine_poly, fun gk ↦ ?_⟩
    dsimp only [combine]
    by_cases hm0 : gk.m < 1
    · rw [ifPos (decide_eq_true hm0)]
      rcases gk with ⟨G, m₀⟩
      have hm0' : m₀ = 0 := by dsimp at hm0; omega
      subst hm0'
      exact iff_of_true
        (mem_Clique_iff.mpr ⟨∅, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp⟩) rfl
    · rw [ifNeg (by simp [hm0])]
      by_cases hm1 : gk.m < 2
      · rw [ifPos (decide_eq_true hm1)]
        rcases gk with ⟨G, m₀⟩
        have hm1' : m₀ = 1 := by dsimp at hm0 hm1; omega
        subst hm1'
        by_cases hemp : G.distinctVertices.isEmpty = true
        · simp only [hemp, Bool.not_true, Bool.false_eq_true, iff_false]
          intro hmem
          obtain ⟨S, hSG, hS⟩ := mem_Clique_iff.mp hmem
          obtain ⟨v, hvS⟩ := Finset.card_pos.mp (by rw [hS.card_eq]; exact Nat.zero_lt_one)
          simpa [List.isEmpty_iff.mp hemp] using Graph.mem_distinctVertices.mpr (hSG v hvS)
        · have hemp' : G.distinctVertices.isEmpty = false := Bool.eq_false_iff.mpr hemp
          simp only [hemp', Bool.not_false, iff_true]
          obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil G.distinctVertices
            (by intro hnil; simp [hnil] at hemp')
          exact mem_Clique_iff.mpr
            ⟨{v}, fun _ hw ↦ Finset.mem_singleton.mp hw ▸ Graph.mem_distinctVertices.mp hv,
              by simp⟩
      · rw [ifNeg (by simp [hm1])]
        by_cases hlt : gk.graph.distinctVertices.length < gk.m
        · rw [ifPos (decide_eq_true hlt)]
          simp only [Bool.false_eq_true, iff_false]
          intro hmem; rcases gk with ⟨G, m₀⟩
          have hle := Graph.le_card_of_mem_Clique hmem
          rw [← G.length_distinctVertices] at hle; dsimp at hlt; omega
        · rw [ifNeg (by simp [hlt])]
          have hm2 : 2 ≤ gk.m := not_lt.mp hm1
          have hmd : gk.m ≤ gk.graph.distinctVertices.length := not_lt.mp hlt
          have hguard_false :
              (decide (gk.m < 2) || decide (gk.graph.distinctVertices.length < gk.m)) = false := by
            simp [not_lt.mpr hm2, hlt]
          set d := gk.graph.distinctVertices.length
          set n := d + 2
          have hcenter_eq : (cliqueToWmemInput gk).center = cpCenterList n := by
            dsimp only [cliqueToWmemInput]; rw [hguard_false]; rfl
          have hlen_pt : (cliqueToWmemInput gk).point.length =
              (cliqueToWmemInput gk).center.length := by
            rw [hcenter_eq, length_cpCenterList]
            dsimp only [cliqueToWmemInput]; rw [hguard_false]
            simp [cliqueMainInput, cliqueMainPoint, d, n]
          have htol_pos : 0 < (cliqueToWmemInput gk).tol := by
            dsimp only [cliqueToWmemInput]; rw [hguard_false]
            simp only [cliqueMainInput, Bool.false_eq_true, ↓reduceIte]; positivity
          have hr_eq : (cliqueToWmemInput gk).r = 1 / 4 := by
            dsimp only [cliqueToWmemInput]; rw [hguard_false]; rfl
          have hR_eq : ((cliqueToWmemInput gk).R : ℝ) = ((n : ℚ) : ℝ) := by
            dsimp only [cliqueToWmemInput]; rw [hguard_false]; simp [cliqueMainInput, d, n]
          have hinv_le : ((cliqueToWmemInput gk).R : ℝ) / ((cliqueToWmemInput gk).tol : ℝ) ≤
              (invTol gk : ℝ) := by
            dsimp only [cliqueToWmemInput, invTol]; rw [hguard_false]
            simp only [cliqueMainInput, Bool.false_eq_true, ↓reduceIte]
            have : (0 : ℝ) < (d : ℝ) + 2 := by positivity
            exact le_of_eq (by push_cast; field_simp; ring)
          have hvalid_n : ValidWmemReply (cpDualBody n)
              (cliqueToWmemInput gk).point (cliqueToWmemInput gk).tol (wmemDec gk) := by
            have hgen : ∀ (inp : CenteredWmemInput) (_ : inp.center = cpCenterList n)
                (_ : inp.r = 1 / 4) (_ : (inp.R : ℝ) = ((n : ℚ) : ℝ)),
                (∀ (K : Set (EuclideanSpace ℝ (Fin inp.center.length))),
                  IsWellBoundedCenteredBody K (ratListToEuclid inp.center.length inp.center)
                    (inp.r : ℝ) (inp.R : ℝ) →
                  IsWvalOracleFor inp.center.length K A_B →
                  ValidWmemReply K inp.point inp.tol (wmemDec gk)) →
                ValidWmemReply (cpDualBody n) inp.point inp.tol (wmemDec gk) := by
              rintro ⟨center, r, R, point, tol⟩ rfl rfl hR hall
              dsimp only at hR hall ⊢; rw [length_cpCenterList, hR] at hall
              exact hall (cpDualBody n) (isWellBoundedCenteredBody_cpDualBody (by omega))
                (isWvalOracleFor_preimage_ucp hB (by omega))
            exact hgen (cliqueToWmemInput gk) hcenter_eq hr_eq hR_eq
              fun K hbody horacle ↦ hSpec gk K A_B hlen_pt htol_pos hinv_le hbody horacle
          exact (validWmemReply_clique_iff hm2 hmd hvalid_n).symm
  have hred_clique : PolyTimeTuringReducible encCliqueInstance encUcpApproxQuery Clique B :=
    hred_oracle.PWithOracle_subset encCliqueInstance hdec_AB
  exact Clique_npHard.polyTimeTuringHard_of_turing hred_clique

/-- **Proposition 5.9 (`prop:cp-hardness`, functional evaluator form)**: for every rational
additive-accuracy evaluator `eval : SymRatMatrix × ℚ → ℚ` computing `U_CP(W)` within prescribed
error `ε > 0` (`IsUcpAdditiveEvaluator eval`), its threshold language `ucpApproxLangOfEval eval` is
`NP`-hard under polynomial-time Turing reductions. -/
theorem prop_cp_hardness_evaluator {eval : SymRatMatrix × ℚ → ℚ}
    (heval : IsUcpAdditiveEvaluator eval) :
    NPTuringHard encUcpApproxQuery (ucpApproxLangOfEval eval) :=
  prop_cp_hardness (isUcpApproxLanguage_of_evaluator heval)

/-- **Non-vacuity of `IsUcpAdditiveEvaluator` and `IsUcpApproxLanguage`**: under standard Lean
axioms, there exists a rational evaluator `eval : SymRatMatrix × ℚ → ℚ` satisfying
`IsUcpAdditiveEvaluator eval` on all inputs. -/
theorem exists_ucpAdditiveEvaluator :
    ∃ eval : SymRatMatrix × ℚ → ℚ, IsUcpAdditiveEvaluator eval := by
  classical
  let eval : SymRatMatrix × ℚ → ℚ := fun ⟨M, ε⟩ ↦
    if hε : 0 < ε then
      Classical.choose (exists_rat_btwn (x := uCp (symRatToReal M) - (ε : ℝ) / 2)
        (y := uCp (symRatToReal M) + (ε : ℝ) / 2)
        (by have hεR : (0 : ℝ) < (ε : ℝ) := Rat.cast_pos.mpr hε; linarith))
    else 0
  refine ⟨eval, fun M ε _ hε ↦ ?_⟩
  have hεR : (0 : ℝ) < (ε : ℝ) := by exact_mod_cast hε
  dsimp only [eval]
  rw [difPos hε]
  obtain ⟨h1, h2⟩ := Classical.choose_spec
    (exists_rat_btwn (x := uCp (symRatToReal M) - (ε : ℝ) / 2)
      (y := uCp (symRatToReal M) + (ε : ℝ) / 2) (by linarith))
  rw [abs_le]
  exact ⟨by linarith, by linarith⟩

end Papers.arxiv_2610_34273
