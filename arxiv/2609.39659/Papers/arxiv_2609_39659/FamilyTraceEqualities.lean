module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Amine Aouichaoui, Eun-Young Lee, "A
   Grassmann formula for the spectral order of matrices", arXiv:2609.39659,
   https://arxiv.org/abs/2609.39659. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_39659.TraceEqualities

/-!
# Finite-Family Spectral Order Identities and Direct-Sum Range Criteria (Section 2, Part II)

This module formalizes the second half of Section 2 ("Unitary equivalence and trace equalities") of
Mohamed Amine Aouichaoui and Eun-Young Lee, *"A Grassmann formula for the spectral order of
matrices"* (`arXiv:2609.39659`):

1. **Finite-family recursion `(2.6)` and Corollary 2.3
   (`\label{cor:family}`, equations `(2.7)`–`(2.8)`)**:
   With $C_0 = A_0$, $C_{j+1} = C_j \vee A_{j+1}$, and $D_{j+1} = C_j \wedge A_{j+1}$
   (`familyJoinSeq`, `familyMeetSeq`),
   $$C_m \oplus D_1 \oplus \cdots \oplus D_m \simeq A_0 \oplus \cdots \oplus A_m$$
   (`unitarilyEquiv_blockDiagonal_familyJoinMeetBlock`) and
   $$\mathrm{Tr}\,f(C_m) + \sum_{j=1}^m \mathrm{Tr}\,f(D_j) = \sum_{j=0}^m \mathrm{Tr}\,f(A_j)$$
   (`trace_cfc_familyJoinSeq_add_sum_trace_cfc_familyMeetSeq` and
   `trace_scalarCfc_familyJoinSeq_add_sum_trace_scalarCfc_familyMeetSeq`).
2. **Corollary 2.4 (`\label{cor:family-trace}`, equation `(2.9)`)**:
   $\mathrm{Tr}\,S - \mathrm{Tr}\,C_m = \sum_{j=1}^m \mathrm{Tr}\,D_j$
   (`trace_sum_sub_trace_familyJoinSeq`), and for positive semidefinite $A_0, \dots, A_m \ge 0$,
   $$\mathrm{Tr}\,C_m = \mathrm{Tr}\,S \iff \forall j,\, D_j = 0 \iff
   \mathrm{Ran}\,A_0 + \cdots + \mathrm{Ran}\,A_m \text{ is an internal direct sum}$$
   (`trace_familyJoinSeq_eq_trace_sum_iff_forall_familyMeetSeq_eq_zero`,
   `forall_familyMeetSeq_eq_zero_iff_iSupIndep_matRange`,
   `trace_familyJoinSeq_eq_trace_sum_iff_iSupIndep_matRange`).
3. **Three-projection counterexample (Section 2, lines 296–309)**:
   Three rank-one projections $P, Q, R \in \mathbb{M}_2$ (`projExampleP`, `projExampleQ`,
   `projExampleR`) whose ranges have pairwise zero intersection while
   $P \vee Q \vee R = I_2$ and $\mathrm{Tr}(P \vee Q \vee R) = 2 < 3 = \mathrm{Tr}(P + Q + R)$
   (`projExample_pairwise_inf_eq_bot_and_trace_lt`).
-/

public section

noncomputable section

namespace Papers.arxiv_2609_39659

open Matrix Submodule
open scoped ComplexOrder MatrixOrder Polynomial

variable {n : Type*} {𝕜 : Type*} [RCLike 𝕜]

section FiniteFamily

variable [Fintype n] [DecidableEq n]

/-! ### 1. Finite-Family Recursion `(2.6)` and Corollary 2.3 -/

/-- The cumulative spectral join sequence $C_j$ of a family
$A : \mathbb{N} \to \mathbb{M}_n(\mathbb{K})$ (Section 2, equation `(2.6)`,
$0$-indexed so $C_0 = A_0$ and $C_{j+1} = C_j \vee A_{j+1}$). -/
def familyJoinSeq (A : ℕ → Matrix n n 𝕜) : ℕ → Matrix n n 𝕜
  | 0 => A 0
  | j + 1 => spectralJoin (familyJoinSeq A j) (A (j + 1))

/-- The auxiliary spectral meet sequence $D_{j+1} = C_j \wedge A_{j+1}$ of a family
$A : \mathbb{N} \to \mathbb{M}_n(\mathbb{K})$
(Section 2, equation `(2.6)`). -/
def familyMeetSeq (A : ℕ → Matrix n n 𝕜) : ℕ → Matrix n n 𝕜
  | 0 => 0
  | j + 1 => spectralMeet (familyJoinSeq A j) (A (j + 1))

@[simp]
theorem familyJoinSeq_zero (A : ℕ → Matrix n n 𝕜) :
    familyJoinSeq A 0 = A 0 := by
  rfl

@[simp]
theorem familyJoinSeq_succ (A : ℕ → Matrix n n 𝕜) (j : ℕ) :
    familyJoinSeq A (j + 1) = spectralJoin (familyJoinSeq A j) (A (j + 1)) := by
  rfl

@[simp]
theorem familyMeetSeq_zero (A : ℕ → Matrix n n 𝕜) :
    familyMeetSeq A 0 = 0 := by
  rfl

@[simp]
theorem familyMeetSeq_succ (A : ℕ → Matrix n n 𝕜) (j : ℕ) :
    familyMeetSeq A (j + 1) = spectralMeet (familyJoinSeq A j) (A (j + 1)) := by
  rfl

/-- If $A_0, \dots, A_m$ are Hermitian, then $C_m = \mathrm{familyJoinSeq}\,A\,m$ is Hermitian. -/
theorem isHermitian_familyJoinSeq {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).IsHermitian) :
    (familyJoinSeq A m).IsHermitian := by
  cases m with
  | zero => exact hA 0 le_rfl
  | succ _ => exact isHermitian_spectralJoin _ _

/-- Every $D_j = \mathrm{familyMeetSeq}\,A\,j$ is Hermitian. -/
theorem isHermitian_familyMeetSeq (A : ℕ → Matrix n n 𝕜) :
    ∀ j : ℕ, (familyMeetSeq A j).IsHermitian
  | 0 => isHermitian_zero
  | _ + 1 => isHermitian_spectralMeet _ _

/-- If $A_0, \dots, A_m$ are positive semidefinite, then $C_m = \mathrm{familyJoinSeq}\,A\,m$
is positive semidefinite. -/
theorem posSemidef_familyJoinSeq {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    (familyJoinSeq A m).PosSemidef := by
  induction m with
  | zero => exact hA 0 le_rfl
  | succ m ih =>
    exact posSemidef_spectralJoin
      (ih fun j hj ↦ hA j (Nat.le_succ_of_le hj)) (hA (m + 1) le_rfl)

/-- If $A_0, \dots, A_j$ are positive semidefinite, then $D_j = \mathrm{familyMeetSeq}\,A\,j$
is positive semidefinite (for $j = 0$, $D_0 = 0$ is positive semidefinite unconditionally). -/
theorem posSemidef_familyMeetSeq {A : ℕ → Matrix n n 𝕜}
    (j : ℕ) (hA : ∀ k ≤ j, (A k).PosSemidef) :
    (familyMeetSeq A j).PosSemidef := by
  cases j with
  | zero => exact Matrix.PosSemidef.zero
  | succ j =>
    exact posSemidef_spectralMeet
      (posSemidef_familyJoinSeq j fun k hk ↦ hA k (Nat.le_succ_of_le hk))
      (hA (j + 1) le_rfl)

/-- At each recursion step $j + 1$, Theorem 2.1 gives
$C_{j+1} \oplus D_{j+1} \simeq C_j \oplus A_{j+1}$ (proof of Corollary 2.3, line 260). -/
theorem unitarilyEquiv_fromBlocks_familyJoinSeq_familyMeetSeq {A : ℕ → Matrix n n 𝕜}
    (j : ℕ) (hA : ∀ k ≤ j + 1, (A k).IsHermitian) :
    UnitarilyEquiv
      (fromBlocks (familyJoinSeq A (j + 1)) 0 0 (familyMeetSeq A (j + 1)))
      (fromBlocks (familyJoinSeq A j) 0 0 (A (j + 1))) :=
  unitarilyEquiv_fromBlocks_spectralJoin_spectralMeet
    (isHermitian_familyJoinSeq j fun k hk ↦ hA k (Nat.le_succ_of_le hk)) (hA (j + 1) le_rfl)

/-- The $(m + 1)$-block family $(C_m, D_1, \dots, D_m)$ appearing on the left-hand side of
Corollary 2.3, equation `(2.7)`. -/
def familyJoinMeetBlock (A : ℕ → Matrix n n 𝕜) (m : ℕ) (k : Fin (m + 1)) : Matrix n n 𝕜 :=
  Fin.cases (familyJoinSeq A m) (fun j : Fin m ↦ familyMeetSeq A (j.1 + 1)) k

theorem familyJoinMeetBlock_def (A : ℕ → Matrix n n 𝕜) (m : ℕ) (k : Fin (m + 1)) :
    familyJoinMeetBlock A m k =
      Fin.cases (familyJoinSeq A m) (fun j : Fin m ↦ familyMeetSeq A (j.1 + 1)) k := by
  rfl

@[simp]
theorem familyJoinMeetBlock_zero (A : ℕ → Matrix n n 𝕜) (m : ℕ) :
    familyJoinMeetBlock A m 0 = familyJoinSeq A m := by
  rfl

@[simp]
theorem familyJoinMeetBlock_succ (A : ℕ → Matrix n n 𝕜) (m : ℕ) (j : Fin m) :
    familyJoinMeetBlock A m j.succ = familyMeetSeq A (j.1 + 1) := by
  rfl

theorem isHermitian_familyJoinMeetBlock {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).IsHermitian) (k : Fin (m + 1)) :
    (familyJoinMeetBlock A m k).IsHermitian := by
  induction k using Fin.cases with
  | zero => exact isHermitian_familyJoinSeq m hA
  | succ j => exact isHermitian_familyMeetSeq A (j.1 + 1)

private lemma aeval_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : ι → Matrix n n 𝕜) (q : ℝ[X]) :
    Polynomial.aeval (blockDiagonal M) q =
      blockDiagonal (fun k ↦ Polynomial.aeval (M k) q) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hkl : k = l <;> simp [map_add, hp, hq, blockDiagonal_apply, hkl]
  | monomial d c =>
    have hpow : ∀ r : ℕ,
        (blockDiagonal M) ^ r = blockDiagonal (fun k ↦ (M k) ^ r) := by
      intro r
      induction r with
      | zero =>
        ext ⟨i, k⟩ ⟨j, l⟩
        by_cases hkl : k = l <;> simp [blockDiagonal_apply, Matrix.one_apply, hkl]
      | succ r ihr =>
        rw [pow_succ, ihr, ← blockDiagonal_mul]
        rfl
    have halg : ∀ Z : Matrix n n 𝕜,
        (algebraMap ℝ (Matrix n n 𝕜)) c * Z = c • Z := fun Z ↦ by
      ext i j
      simp [Algebra.algebraMap_eq_smul_one]
    have halgBD :
        (algebraMap ℝ (Matrix (n × ι) (n × ι) 𝕜)) c * (blockDiagonal M) ^ d =
          c • (blockDiagonal M) ^ d := by
      ext i j
      simp [Algebra.algebraMap_eq_smul_one]
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, halgBD, hpow d]
    ext ⟨i, k⟩ ⟨j, l⟩
    by_cases hkl : k = l <;> simp [halg, blockDiagonal_apply, hkl]

/-- Continuous functional calculus commutes with `Matrix.blockDiagonal`. -/
theorem cfc_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Matrix n n 𝕜} (hM : ∀ k, (M k).IsHermitian) (f : ℝ → ℝ) :
    cfc f (blockDiagonal M) = blockDiagonal (fun k ↦ cfc f (M k)) := by
  classical
  have hBD : (blockDiagonal M).IsHermitian := isHermitian_blockDiagonal hM
  set s : Finset ℝ :=
    (blockDiagonal M).finite_real_spectrum.toFinset ∪
      Finset.biUnion Finset.univ (fun k : ι ↦ (M k).finite_real_spectrum.toFinset)
  set q : ℝ[X] := Lagrange.interpolate s id f
  have hq : ∀ t ∈ s, q.eval t = f t := fun t ht ↦
    Lagrange.eval_interpolate_at_node f (Set.injOn_id (s := (s : Set ℝ))) ht
  have h1 : cfc f (blockDiagonal M) = Polynomial.aeval (blockDiagonal M) q := by
    rw [← cfc_polynomial q (blockDiagonal M) hBD.isSelfAdjoint]
    exact cfc_congr fun t ht ↦ (hq t (by simp [s, ht])).symm
  have h2 : ∀ k : ι, cfc f (M k) = Polynomial.aeval (M k) q := fun k ↦ by
    rw [← cfc_polynomial q (M k) (hM k).isSelfAdjoint]
    refine cfc_congr fun t ht ↦ (hq t ?_).symm
    rw [Finset.mem_union, Finset.mem_biUnion]
    exact Or.inr ⟨k, Finset.mem_univ k, (M k).finite_real_spectrum.mem_toFinset.mpr ht⟩
  rw [h1, aeval_blockDiagonal]
  congr 1
  ext1 k
  exact (h2 k).symm

/-- Spectral projection of `Matrix.blockDiagonal M`:
$E_{\bigoplus_k M_k}(t) = \bigoplus_k E_{M_k}(t)$. -/
theorem spectralProj_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Matrix n n 𝕜} (hM : ∀ k, (M k).IsHermitian) (t : ℝ) :
    spectralProj (blockDiagonal M) t = blockDiagonal (fun k ↦ spectralProj (M k) t) := by
  simp only [spectralProj_def, cfc_blockDiagonal hM]

/-- The rank of `spectralProj (blockDiagonal M) t` is the sum of the ranks of
`spectralProj (M k) t`. -/
theorem rank_spectralProj_blockDiagonal {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : ι → Matrix n n 𝕜} (hM : ∀ k, (M k).IsHermitian) (t : ℝ) :
    (spectralProj (blockDiagonal M) t).rank =
      ∑ k : ι, (spectralProj (M k) t).rank := by
  have h1 := Matrix.isStarProjection_re_trace_eq_rank
    (isStarProjection_spectralProj (blockDiagonal M) t)
  have htr : RCLike.re (spectralProj (blockDiagonal M) t).trace =
      ∑ k : ι, ((spectralProj (M k) t).rank : ℝ) := by
    rw [spectralProj_blockDiagonal hM t, Matrix.trace_blockDiagonal, map_sum]
    exact Finset.sum_congr rfl fun k _ ↦
      Matrix.isStarProjection_re_trace_eq_rank (isStarProjection_spectralProj (M k) t)
  rw [htr] at h1
  exact_mod_cast h1.symm

/-- Recursive spectral-projection rank conservation for a finite family $A_0, \dots, A_m$:
$\mathrm{rank}\,E_{C_m}(t) + \sum_{j=0}^{m-1} \mathrm{rank}\,E_{D_{j+1}}(t) =
\sum_{j=0}^m \mathrm{rank}\,E_{A_j}(t)$. -/
theorem rank_spectralProj_familyJoinSeq_add_sum_familyMeetSeq {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).IsHermitian) (t : ℝ) :
    (spectralProj (familyJoinSeq A m) t).rank +
        ∑ j : Fin m, (spectralProj (familyMeetSeq A (j.1 + 1)) t).rank =
      ∑ j : Fin (m + 1), (spectralProj (A j) t).rank := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := m + 1)]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    have hAm : ∀ j ≤ m, (A j).IsHermitian := fun j hj ↦ hA j (Nat.le_succ_of_le hj)
    have hstep :
        (spectralProj (familyJoinSeq A (m + 1)) t).rank +
            (spectralProj (familyMeetSeq A (m + 1)) t).rank =
          (spectralProj (familyJoinSeq A m) t).rank + (spectralProj (A (m + 1)) t).rank := by
      rw [familyJoinSeq_succ, familyMeetSeq_succ,
        spectralProj_spectralJoin (isHermitian_familyJoinSeq m hAm) (hA (m + 1) le_rfl) t,
        spectralProj_spectralMeet (isHermitian_familyJoinSeq m hAm) (hA (m + 1) le_rfl) t,
        rank_projJoin_add_rank_projMeet]
    have ihm := ih hAm
    omega

/-- **Corollary 2.3, equation `(2.7)`**:
With $C_1 = A_1$, $C_j = C_{j-1} \vee A_j$, and $D_j = C_{j-1} \wedge A_j$ ($2 \le j \le m$),
$C_m \oplus D_2 \oplus \cdots \oplus D_m \simeq A_1 \oplus \cdots \oplus A_m$. -/
theorem unitarilyEquiv_blockDiagonal_familyJoinMeetBlock {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).IsHermitian) :
    UnitarilyEquiv
      (blockDiagonal (familyJoinMeetBlock A m))
      (blockDiagonal (fun j : Fin (m + 1) ↦ A j)) := by
  have hA' : ∀ j : Fin (m + 1), (A j).IsHermitian := fun j ↦ hA j (Nat.le_of_lt_succ j.2)
  have hLHS := isHermitian_blockDiagonal (isHermitian_familyJoinMeetBlock m hA)
  have hRHS := isHermitian_blockDiagonal hA'
  refine unitarilyEquiv_of_card_eigenvalues_gt_eq hLHS hRHS fun t ↦ ?_
  rw [← rank_spectralProj hLHS t, ← rank_spectralProj hRHS t,
    rank_spectralProj_blockDiagonal (isHermitian_familyJoinMeetBlock m hA) t,
    rank_spectralProj_blockDiagonal hA' t,
    Fin.sum_univ_succ]
  simpa using rank_spectralProj_familyJoinSeq_add_sum_familyMeetSeq m hA t

/-- **Corollary 2.3, equation `(2.8)`**:
For every function $f : \mathbb{R} \to \mathbb{R}$,
$\mathrm{Tr}\,f(C_m) + \sum_{j=2}^m \mathrm{Tr}\,f(D_j) = \sum_{j=1}^m \mathrm{Tr}\,f(A_j)$. -/
theorem trace_cfc_familyJoinSeq_add_sum_trace_cfc_familyMeetSeq {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).IsHermitian) (f : ℝ → ℝ) :
    (cfc f (familyJoinSeq A m)).trace +
        ∑ j : Fin m, (cfc f (familyMeetSeq A (j.1 + 1))).trace =
      ∑ j : Fin (m + 1), (cfc f (A j)).trace := by
  have hA' : ∀ j : Fin (m + 1), (A j).IsHermitian := fun j ↦ hA j (Nat.le_of_lt_succ j.2)
  have hU := (unitarilyEquiv_blockDiagonal_familyJoinMeetBlock m hA).cfc
    (isHermitian_blockDiagonal hA') f
  have htr := hU.trace_eq
  rw [cfc_blockDiagonal (isHermitian_familyJoinMeetBlock m hA) f,
    cfc_blockDiagonal hA' f,
    Matrix.trace_blockDiagonal, Matrix.trace_blockDiagonal, Fin.sum_univ_succ] at htr
  simpa using htr

/-- **Corollary 2.3, equation `(2.8)` for scalar-valued functions**:
For every $f : \mathbb{R} \to \mathbb{K}$,
$\mathrm{Tr}\,f(C_m) + \sum_{j=2}^m \mathrm{Tr}\,f(D_j) = \sum_{j=1}^m \mathrm{Tr}\,f(A_j)$. -/
theorem trace_scalarCfc_familyJoinSeq_add_sum_trace_scalarCfc_familyMeetSeq
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).IsHermitian) (f : ℝ → 𝕜) :
    (scalarCfc f (familyJoinSeq A m)).trace +
        ∑ j : Fin m, (scalarCfc f (familyMeetSeq A (j.1 + 1))).trace =
      ∑ j : Fin (m + 1), (scalarCfc f (A j)).trace := by
  have hre :=
    trace_cfc_familyJoinSeq_add_sum_trace_cfc_familyMeetSeq m hA (fun t ↦ RCLike.re (f t))
  have him :=
    trace_cfc_familyJoinSeq_add_sum_trace_cfc_familyMeetSeq m hA (fun t ↦ RCLike.im (f t))
  simp only [scalarCfc_def, Matrix.trace_add, Matrix.trace_smul, Finset.sum_add_distrib,
    ← Finset.smul_sum]
  calc ((cfc (fun t ↦ RCLike.re (f t)) (familyJoinSeq A m)).trace +
          (RCLike.I : 𝕜) • (cfc (fun t ↦ RCLike.im (f t)) (familyJoinSeq A m)).trace) +
        ((∑ j : Fin m, (cfc (fun t ↦ RCLike.re (f t)) (familyMeetSeq A (j.1 + 1))).trace) +
          (RCLike.I : 𝕜) •
            ∑ j : Fin m, (cfc (fun t ↦ RCLike.im (f t)) (familyMeetSeq A (j.1 + 1))).trace)
      = ((cfc (fun t ↦ RCLike.re (f t)) (familyJoinSeq A m)).trace +
          ∑ j : Fin m, (cfc (fun t ↦ RCLike.re (f t)) (familyMeetSeq A (j.1 + 1))).trace) +
        (RCLike.I : 𝕜) • ((cfc (fun t ↦ RCLike.im (f t)) (familyJoinSeq A m)).trace +
          ∑ j : Fin m, (cfc (fun t ↦ RCLike.im (f t)) (familyMeetSeq A (j.1 + 1))).trace) := by
        simp only [smul_eq_mul]
        ring
    _ = (∑ j : Fin (m + 1), (cfc (fun t ↦ RCLike.re (f t)) (A j)).trace) +
          (RCLike.I : 𝕜) • ∑ j : Fin (m + 1), (cfc (fun t ↦ RCLike.im (f t)) (A j)).trace := by
        rw [hre, him]

/-! ### 2. Corollary 2.4: Finite-Family Trace Difference and Direct-Sum Range Criterion -/

/-- **Corollary 2.4, equation `(2.9)`**:
For $A_0, \dots, A_m \in \mathbb{M}_n^{\mathrm{h}}$ with $C = C_m$ and
$S = \sum_{j=0}^m A_j$,
$\mathrm{Tr}\,S - \mathrm{Tr}\,C = \sum_{j=0}^{m-1} \mathrm{Tr}\,D_{j+1}$. -/
theorem trace_sum_sub_trace_familyJoinSeq {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).IsHermitian) :
    (∑ j : Fin (m + 1), A j).trace - (familyJoinSeq A m).trace =
      ∑ j : Fin m, (familyMeetSeq A (j.1 + 1)).trace := by
  have h := trace_cfc_familyJoinSeq_add_sum_trace_cfc_familyMeetSeq m hA (id : ℝ → ℝ)
  have hcid : ∀ (X : Matrix n n 𝕜), X.IsHermitian → cfc (id : ℝ → ℝ) X = X :=
    fun X hX ↦ cfc_id ℝ X hX.isSelfAdjoint
  rw [hcid (familyJoinSeq A m) (isHermitian_familyJoinSeq m hA)] at h
  have hD : (∑ j : Fin m, (cfc (id : ℝ → ℝ) (familyMeetSeq A (j.1 + 1))).trace) =
      ∑ j : Fin m, (familyMeetSeq A (j.1 + 1)).trace :=
    Finset.sum_congr rfl fun j _ ↦ by
      rw [hcid _ (isHermitian_familyMeetSeq A (j.1 + 1))]
  have hS : (∑ j : Fin (m + 1), (cfc (id : ℝ → ℝ) (A j)).trace) =
      (∑ j : Fin (m + 1), A j).trace := by
    rw [Matrix.trace_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcid _ (hA j (Nat.le_of_lt_succ j.2))]
  rw [hD, hS] at h
  rw [← h, add_sub_cancel_left]

/-- **Corollary 2.4, first equivalence**:
For positive semidefinite matrices $A_0, \dots, A_m \in \mathbb{M}_n^+$,
$\mathrm{Tr}\,C_m = \mathrm{Tr}\left(\sum_{j=0}^m A_j\right) \iff
\forall j : \mathrm{Fin}\,m,\, D_{j+1} = 0$. -/
theorem trace_familyJoinSeq_eq_trace_sum_iff_forall_familyMeetSeq_eq_zero
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    (familyJoinSeq A m).trace = (∑ j : Fin (m + 1), A j).trace ↔
      ∀ j : Fin m, familyMeetSeq A (j.1 + 1) = 0 := by
  have hdiff := trace_sum_sub_trace_familyJoinSeq m fun j hj ↦ (hA j hj).isHermitian
  refine ⟨fun heq j ↦ ?_, fun hzero ↦ ?_⟩
  · have hsum0 : (∑ i : Fin m, (familyMeetSeq A (i.1 + 1)).trace) = 0 := by
      rw [← hdiff, heq, sub_self]
    have hre0 : ∑ i : Fin m, RCLike.re (familyMeetSeq A (i.1 + 1)).trace = 0 := by
      simpa using congrArg RCLike.re hsum0
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin m)),
        0 ≤ RCLike.re (familyMeetSeq A (i.1 + 1)).trace := fun i _ ↦ by
      have hpsd := posSemidef_familyMeetSeq (i.1 + 1) fun k hk ↦ hA k (le_trans hk i.2)
      have htr := congrArg RCLike.re hpsd.isHermitian.trace_eq_sum_eigenvalues
      rw [map_sum] at htr
      rw [htr]
      exact Finset.sum_nonneg fun k _ ↦ by simpa using hpsd.eigenvalues_nonneg k
    have hj_re : RCLike.re (familyMeetSeq A (j.1 + 1)).trace = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hre0 j (Finset.mem_univ j)
    have hpsd_j := posSemidef_familyMeetSeq (j.1 + 1) fun k hk ↦ hA k (le_trans hk j.2)
    have hj_tr : (familyMeetSeq A (j.1 + 1)).trace = 0 := by
      rw [hpsd_j.isHermitian.trace_eq_sum_eigenvalues]
      have htr_re := congrArg RCLike.re hpsd_j.isHermitian.trace_eq_sum_eigenvalues
      rw [hj_re, map_sum] at htr_re
      have hsum_eig : ∑ k : n, hpsd_j.isHermitian.eigenvalues k = 0 := by
        simpa using htr_re.symm
      rw [← RCLike.ofReal_sum, hsum_eig, RCLike.ofReal_zero]
    exact (trace_eq_zero_iff_of_posSemidef hpsd_j).mp hj_tr
  · have hsum0 : (∑ j : Fin m, (familyMeetSeq A (j.1 + 1)).trace) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by rw [hzero j, Matrix.trace_zero]
    rw [hsum0, sub_eq_zero] at hdiff
    exact hdiff.symm

private lemma iSup_fin_one {α : Type*} [CompleteLattice α] (f : ℕ → α) :
    (⨆ i : Fin 1, f i.1) = f 0 :=
  le_antisymm (iSup_le fun i ↦ by rw [Fin.eq_zero i]; rfl)
    (le_iSup (fun i : Fin 1 ↦ f i.1) 0)

private lemma iSup_fin_succ {α : Type*} [CompleteLattice α] (f : ℕ → α) (m : ℕ) :
    (⨆ i : Fin (m + 2), f i.1) = (⨆ i : Fin (m + 1), f i.1) ⊔ f (m + 1) := by
  apply le_antisymm
  · refine iSup_le fun i ↦ ?_
    exact Fin.lastCases (n := m + 1)
      (motive := fun i ↦ f i.1 ≤ (⨆ j : Fin (m + 1), f j.1) ⊔ f (m + 1))
      le_sup_right
      (fun j ↦ le_sup_of_le_left (le_iSup (fun k : Fin (m + 1) ↦ f k.1) j)) i
  · refine sup_le (iSup_le fun i ↦ ?_) ?_
    · exact le_iSup (fun k : Fin (m + 2) ↦ f k.1) i.castSucc
    · exact le_iSup (fun k : Fin (m + 2) ↦ f k.1) (Fin.last (m + 1))

/-- Range formula for the cumulative join $C_m$ of positive semidefinite matrices
(proof of Corollary 2.4, line 287):
$\mathrm{Ran}\,C_m = \bigsqcup_{i : \mathrm{Fin}(m+1)} \mathrm{Ran}\,A_i$. -/
theorem matRange_familyJoinSeq {A : ℕ → Matrix n n 𝕜}
    (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    matRange (familyJoinSeq A m) = ⨆ i : Fin (m + 1), matRange (A i.1) := by
  induction m with
  | zero => exact (iSup_fin_one (fun j ↦ matRange (A j))).symm
  | succ m ih =>
    have hAm : ∀ j ≤ m, (A j).PosSemidef := fun j hj ↦ hA j (Nat.le_succ_of_le hj)
    rw [familyJoinSeq_succ,
      matRange_spectralJoin (posSemidef_familyJoinSeq m hAm) (hA (m + 1) le_rfl),
      ih hAm, iSup_fin_succ (fun j ↦ matRange (A j)) m]

/-- Range formula for the auxiliary meet $D_{j+1}$ of positive semidefinite matrices
(proof of Corollary 2.4, line 289):
$\mathrm{Ran}\,D_{j+1} = \left(\bigsqcup_{i : \mathrm{Fin}(j+1)} \mathrm{Ran}\,A_i\right) \sqcap
\mathrm{Ran}\,A_{j+1}$. -/
theorem matRange_familyMeetSeq_succ {A : ℕ → Matrix n n 𝕜}
    (j : ℕ) (hA : ∀ k ≤ j + 1, (A k).PosSemidef) :
    matRange (familyMeetSeq A (j + 1)) =
      (⨆ i : Fin (j + 1), matRange (A i.1)) ⊓ matRange (A (j + 1)) := by
  have hAj : ∀ k ≤ j, (A k).PosSemidef := fun k hk ↦ hA k (Nat.le_succ_of_le hk)
  rw [familyMeetSeq_succ,
    matRange_spectralMeet (posSemidef_familyJoinSeq j hAj) (hA (j + 1) le_rfl),
    matRange_familyJoinSeq j hAj]

private lemma finrank_iSup_add_sum_finrank_inf {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (U : ℕ → Submodule 𝕜 V) :
    ∀ m : ℕ,
      Module.finrank 𝕜 (⨆ i : Fin (m + 1), U i.1 : Submodule 𝕜 V) +
          ∑ j : Fin m,
            Module.finrank 𝕜 (((⨆ i : Fin (j.1 + 1), U i.1) ⊓ U (j.1 + 1)) : Submodule 𝕜 V) =
        ∑ i : Fin (m + 1), Module.finrank 𝕜 (U i.1)
  | 0 => by
    rw [iSup_fin_one U]
    simp
  | m + 1 => by
    rw [iSup_fin_succ U m, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc (n := m + 1)]
    dsimp only [Fin.val_castSucc, Fin.val_last]
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (⨆ i : Fin (m + 1), U i.1 : Submodule 𝕜 V) (U (m + 1))
    have ihm := finrank_iSup_add_sum_finrank_inf U m
    omega

private lemma finrank_biSup_le_sum {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] {ι : Type*} (s : Finset ι) (U : ι → Submodule 𝕜 V) :
    Module.finrank 𝕜 (⨆ i ∈ s, U i : Submodule 𝕜 V) ≤ ∑ i ∈ s, Module.finrank 𝕜 (U i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hbot : (⨆ i ∈ (∅ : Finset ι), U i : Submodule 𝕜 V) = ⊥ := by simp
    rw [hbot]
    simp
  | @insert a s ha ih =>
    have hins : (⨆ i ∈ insert a s, U i : Submodule 𝕜 V) =
        U a ⊔ (⨆ i ∈ s, U i : Submodule 𝕜 V) := Finset.iSup_insert a s U
    rw [hins, Finset.sum_insert ha]
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (U a) (⨆ i ∈ s, U i : Submodule 𝕜 V)
    omega

/-- A finite family of subspaces $U_0, \dots, U_m$ of a finite-dimensional vector space forms an
internal direct sum (`iSupIndep`) if and only if each $U_{j+1}$ has zero intersection with the sum
of its predecessors $\bigsqcup_{i \le j} U_i$. -/
theorem iSupIndep_fin_iff_forall_inf_eq_bot {V : Type*} [AddCommGroup V] [Module 𝕜 V]
    [FiniteDimensional 𝕜 V] (U : ℕ → Submodule 𝕜 V) (m : ℕ) :
    iSupIndep (fun i : Fin (m + 1) ↦ U i.1) ↔
      ∀ j : Fin m, (⨆ i : Fin (j.1 + 1), U i.1) ⊓ U (j.1 + 1) = ⊥ := by
  refine ⟨fun hind j ↦ ?_, fun hbot ↦ ?_⟩
  · have hj := hind ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩
    rw [inf_comm]
    refine eq_bot_iff.mpr (le_trans (inf_le_inf_left _ ?_) (le_of_eq (disjoint_iff.mp hj)))
    refine iSup_le fun i ↦ ?_
    have hik : (⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ j.2)⟩ : Fin (m + 1)) ≠
        ⟨j.1 + 1, Nat.succ_lt_succ j.2⟩ := by
      intro heq
      have hval : i.1 = j.1 + 1 := congrArg Fin.val heq
      omega
    exact le_iSup_of_le ⟨i.1, Nat.lt_trans i.2 (Nat.succ_lt_succ j.2)⟩ (le_iSup_of_le hik le_rfl)
  · have hsum_zero :
        ∑ j : Fin m,
          Module.finrank 𝕜 (((⨆ i : Fin (j.1 + 1), U i.1) ⊓ U (j.1 + 1)) : Submodule 𝕜 V) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [hbot j]
        exact finrank_bot 𝕜 V
    have htot := finrank_iSup_add_sum_finrank_inf U m
    rw [hsum_zero, add_zero] at htot
    intro k
    rw [disjoint_iff]
    let s : Finset (Fin (m + 1)) := Finset.univ.erase k
    have hsup_eq : (⨆ i ≠ k, U i.1 : Submodule 𝕜 V) = (⨆ i ∈ s, U i.1 : Submodule 𝕜 V) := by
      simp [s, Finset.mem_erase]
    rw [hsup_eq]
    have hjoin : U k.1 ⊔ (⨆ i ∈ s, U i.1 : Submodule 𝕜 V) =
        (⨆ i : Fin (m + 1), U i.1 : Submodule 𝕜 V) := by
      have hins := (Finset.iSup_insert k s (fun i : Fin (m + 1) ↦ U i.1)).symm
      rw [hins, Finset.insert_erase (Finset.mem_univ k)]
      simp
    have hgrass := Submodule.finrank_sup_add_finrank_inf_eq
      (U k.1) (⨆ i ∈ s, U i.1 : Submodule 𝕜 V)
    have htot' : Module.finrank 𝕜 (U k.1) + ∑ i ∈ s, Module.finrank 𝕜 (U i.1) =
        ∑ i : Fin (m + 1), Module.finrank 𝕜 (U i.1) :=
      Finset.add_sum_erase Finset.univ (fun i : Fin (m + 1) ↦ Module.finrank 𝕜 (U i.1))
        (Finset.mem_univ k)
    rw [hjoin, htot, ← htot'] at hgrass
    have hle := finrank_biSup_le_sum s (fun i : Fin (m + 1) ↦ U i.1)
    have hinf0 : Module.finrank 𝕜 (U k.1 ⊓ (⨆ i ∈ s, U i.1) : Submodule 𝕜 V) = 0 := by
      omega
    exact Submodule.finrank_eq_zero.mp hinf0

/-- **Corollary 2.4, second equivalence**:
For positive semidefinite matrices $A_0, \dots, A_m \in \mathbb{M}_n^+$,
$(\forall j : \mathrm{Fin}\,m,\, D_{j+1} = 0) \iff
\mathrm{iSupIndep}(\fun i : \mathrm{Fin}(m+1) \mapsto \mathrm{Ran}\,A_i)$,
and therefore $\mathrm{Tr}\,C_m = \mathrm{Tr}(\sum_{j=0}^m A_j)$ if and only if
$\mathrm{Ran}\,A_0 + \cdots + \mathrm{Ran}\,A_m$ is an algebraic direct sum. -/
theorem forall_familyMeetSeq_eq_zero_iff_iSupIndep_matRange
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    (∀ j : Fin m, familyMeetSeq A (j.1 + 1) = 0) ↔
      iSupIndep (fun i : Fin (m + 1) ↦ matRange (A i.1)) := by
  rw [iSupIndep_fin_iff_forall_inf_eq_bot (fun i ↦ matRange (A i)) m]
  refine forall_congr' fun j ↦ ?_
  rw [← matRange_familyMeetSeq_succ j.1 fun k hk ↦ hA k (le_trans hk j.2), matRange_eq_bot_iff]

theorem trace_familyJoinSeq_eq_trace_sum_iff_iSupIndep_matRange
    {A : ℕ → Matrix n n 𝕜} (m : ℕ) (hA : ∀ j ≤ m, (A j).PosSemidef) :
    (familyJoinSeq A m).trace = (∑ j : Fin (m + 1), A j).trace ↔
      iSupIndep (fun i : Fin (m + 1) ↦ matRange (A i.1)) :=
  (trace_familyJoinSeq_eq_trace_sum_iff_forall_familyMeetSeq_eq_zero m hA).trans
    (forall_familyMeetSeq_eq_zero_iff_iSupIndep_matRange m hA)

end FiniteFamily

/-! ### 3. Three-Projection Counterexample (Section 2, lines 296–309) -/

/-- The rank-one projection $P = \begin{pmatrix} 1 & 0 \\ 0 & 0 \end{pmatrix}$ in Section 2
(line 300). -/
def projExampleP : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![1, 0; 0, 0]

theorem projExampleP_def :
    (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) = !![1, 0; 0, 0] := by
  rfl

/-- The rank-one projection $Q = \begin{pmatrix} 0 & 0 \\ 0 & 1 \end{pmatrix}$ in Section 2
(line 301). -/
def projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![0, 0; 0, 1]

theorem projExampleQ_def :
    (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜) = !![0, 0; 0, 1] := by
  rfl

/-- The rank-one projection $R = \frac{1}{2} \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$ in
Section 2 (line 302). -/
def projExampleR : Matrix (Fin 2) (Fin 2) 𝕜 :=
  !![(2 : 𝕜)⁻¹, (2 : 𝕜)⁻¹; (2 : 𝕜)⁻¹, (2 : 𝕜)⁻¹]

theorem projExampleR_def :
    (projExampleR : Matrix (Fin 2) (Fin 2) 𝕜) =
      !![(2 : 𝕜)⁻¹, (2 : 𝕜)⁻¹; (2 : 𝕜)⁻¹, (2 : 𝕜)⁻¹] := by
  rfl

theorem isStarProjection_projExampleP :
    IsStarProjection (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) := by
  rw [isStarProjection_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExampleP, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExampleP]

theorem isStarProjection_projExampleQ :
    IsStarProjection (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜) := by
  rw [isStarProjection_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExampleQ, Matrix.mul_apply, Fin.sum_univ_two]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExampleQ]

theorem isStarProjection_projExampleR :
    IsStarProjection (projExampleR : Matrix (Fin 2) (Fin 2) 𝕜) := by
  have h2 : ((2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹) = 1 := by
    have hne : (2 : 𝕜) ≠ 0 := two_ne_zero
    calc (2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹ = 2 * (2 : 𝕜)⁻¹ := (two_mul _).symm
      _ = 1 := mul_inv_cancel₀ hne
  have hmul : (2 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹ = (2 : 𝕜)⁻¹ := by
    calc (2 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹ * (2 : 𝕜)⁻¹
        = ((2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹) * (2 : 𝕜)⁻¹ := (add_mul _ _ _).symm
      _ = (2 : 𝕜)⁻¹ := by rw [h2, one_mul]
  rw [isStarProjection_iff']
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExampleR, Matrix.mul_apply, Fin.sum_univ_two, hmul]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [projExampleR]

/-- The join $P \vee Q$ of `projExampleP` and `projExampleQ` is $I_2$. -/
theorem spectralJoin_projExampleP_projExampleQ :
    spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) projExampleQ = 1 := by
  have hPQ : projExampleP + projExampleQ = (1 : Matrix (Fin 2) (Fin 2) 𝕜) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [projExampleP, projExampleQ]
  have htop : matRange (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) ⊔ matRange projExampleQ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    have hx : (projExampleP + projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜).toEuclideanLin x = x := by
      rw [hPQ]
      ext i
      simp [Matrix.toEuclideanLin]
    rw [← hx, map_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (mem_matRange_iff.mpr ⟨x, rfl⟩) (mem_matRange_iff.mpr ⟨x, rfl⟩)
  rw [spectralJoin_eq_projJoin isStarProjection_projExampleP isStarProjection_projExampleQ,
    projJoin_def, htop, subspaceProj_top]

/-- Every pair among `projExampleP`, `projExampleQ`, `projExampleR` has zero range intersection,
yet $P \vee Q \vee R = I_2$ and $\mathrm{Tr}(P \vee Q \vee R) = 2 < 3 = \mathrm{Tr}(P + Q + R)$
(Section 2, lines 298–309). -/
theorem projExample_pairwise_inf_eq_bot_and_trace_lt :
    matRange (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) ⊓ matRange projExampleQ = ⊥ ∧
      matRange (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) ⊓ matRange projExampleR = ⊥ ∧
      matRange (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜) ⊓ matRange projExampleR = ⊥ ∧
      spectralJoin (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) projExampleQ)
        projExampleR = 1 ∧
      RCLike.re (spectralJoin (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) projExampleQ)
        projExampleR).trace = 2 ∧
      RCLike.re (projExampleP + projExampleQ + projExampleR :
        Matrix (Fin 2) (Fin 2) 𝕜).trace = 3 ∧
      RCLike.re (spectralJoin (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜)
        projExampleQ) projExampleR).trace <
        RCLike.re (projExampleP + projExampleQ + projExampleR :
          Matrix (Fin 2) (Fin 2) 𝕜).trace := by
  have hne2 : (2 : 𝕜) ≠ 0 := two_ne_zero
  have hPQ : matRange (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) ⊓ matRange projExampleQ = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxP, hxQ⟩
    rw [SetLike.mem_coe, mem_matRange_iff] at hxP hxQ
    rcases hxP with ⟨u, rfl⟩
    rcases hxQ with ⟨v, hv⟩
    ext i
    have h0 := congrFun (congrArg WithLp.ofLp hv) 0
    have h1 := congrFun (congrArg WithLp.ofLp hv) 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, projExampleP, projExampleQ, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, zero_mul, zero_add] at h0 h1
    fin_cases i
    · simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, projExampleP] using h0.symm
    · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_two, projExampleP]
  have hPR : matRange (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) ⊓ matRange projExampleR = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxP, hxR⟩
    rw [SetLike.mem_coe, mem_matRange_iff] at hxP hxR
    rcases hxP with ⟨u, rfl⟩
    rcases hxR with ⟨v, hv⟩
    have h0 := congrFun (congrArg WithLp.ofLp hv) 0
    have h1 := congrFun (congrArg WithLp.ofLp hv) 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, projExampleP, projExampleR, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, zero_mul] at h0 h1
    ext i
    fin_cases i
    · simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, projExampleP] using h0.symm.trans h1
    · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_two, projExampleP]
  have hQR : matRange (projExampleQ : Matrix (Fin 2) (Fin 2) 𝕜) ⊓ matRange projExampleR = ⊥ := by
    rw [eq_bot_iff]
    rintro x ⟨hxQ, hxR⟩
    rw [SetLike.mem_coe, mem_matRange_iff] at hxQ hxR
    rcases hxQ with ⟨u, rfl⟩
    rcases hxR with ⟨v, hv⟩
    have h0 := congrFun (congrArg WithLp.ofLp hv) 0
    have h1 := congrFun (congrArg WithLp.ofLp hv) 1
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, projExampleQ, projExampleR, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, add_zero, zero_mul, zero_add] at h0 h1
    ext i
    fin_cases i
    · simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct,
        Fin.sum_univ_two, projExampleQ]
    · simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, projExampleQ] using h1.symm.trans h0
  have hPQR :
      spectralJoin (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) projExampleQ)
        projExampleR = 1 := by
    rw [spectralJoin_projExampleP_projExampleQ,
      spectralJoin_eq_projJoin (IsStarProjection.one _) isStarProjection_projExampleR,
      projJoin_def, matRange_one, top_sup_eq, subspaceProj_top]
  have htr1 :
      RCLike.re (spectralJoin (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜) projExampleQ)
        projExampleR).trace = 2 := by
    rw [hPQR, Matrix.trace_one, Fintype.card_fin]
    norm_num
  have h2 : ((2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹) = 1 := by
    calc (2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹ = 2 * (2 : 𝕜)⁻¹ := (two_mul _).symm
      _ = 1 := mul_inv_cancel₀ hne2
  have htr2 :
      RCLike.re (projExampleP + projExampleQ + projExampleR :
        Matrix (Fin 2) (Fin 2) 𝕜).trace = 3 := by
    have hsum :
        (projExampleP + projExampleQ + projExampleR : Matrix (Fin 2) (Fin 2) 𝕜).trace = 3 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.add_apply,
        projExampleP, projExampleQ, projExampleR, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]
      calc (1 + 0 + (2 : 𝕜)⁻¹) + (0 + 1 + (2 : 𝕜)⁻¹)
          = 1 + 1 + ((2 : 𝕜)⁻¹ + (2 : 𝕜)⁻¹) := by ring
        _ = 3 := by rw [h2]; norm_num
    rw [hsum]
    norm_num
  have hlt :
      RCLike.re (spectralJoin (spectralJoin (projExampleP : Matrix (Fin 2) (Fin 2) 𝕜)
        projExampleQ) projExampleR).trace <
        RCLike.re (projExampleP + projExampleQ + projExampleR :
          Matrix (Fin 2) (Fin 2) 𝕜).trace := by
    rw [htr1, htr2]
    norm_num
  exact ⟨hPQ, hPR, hQR, hPQR, htr1, htr2, hlt⟩

end Papers.arxiv_2609_39659

end
