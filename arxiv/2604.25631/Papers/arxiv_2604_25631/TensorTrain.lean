module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sreeraj Rajindran Nair, Christopher Ferrie,
   "Local tensor-train surrogates for quantum learning models", arXiv:2604.25631,
   https://arxiv.org/abs/2604.25631. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.OrderedSVD.Basic
public import Papers.arxiv_2604_25631.TaylorEmbedding
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Topology.MetricSpace.Basic
import PaperLib.LinearAlgebra.Matrix.OrderedSVD.WeylMirskyEckart

/-!
# Tensor-Train Representations, TT-SVD, Deterministic Error Bounds, and ERM Existence

This module formalizes Sections 5, 6, and 7.1–7.3 of Nair & Ferrie (arXiv:2604.25631),
"Local tensor-train surrogates for quantum learning models":

- `TTCores`, `ttEval`, `HasTTRankLe`, and `ttTensorClass` (Definition `def:tt`)
- `epsTT` (Definition `def:epsTT`)
- Left-canonical TT-SVD `ttSVD` and the Oseledets (2011) quasi-optimality bound
  `ttSVD_error_sq_le` (Lemma `lem:ttsvd`), proved unconditionally from
  `PaperLib.LinearAlgebra.Matrix.OrderedSVD`
- Exact unfolding-rank characterization `hasTTRankLe_iff_unfolding_rank_le`
- `ttPredictor`, `ttHypClass` (Definition `def:hypclass`), and `localTTHypClass`
  (Definition `def:localhypclass`)
- Prediction boundedness and Lipschitz continuity `abs_ttPredictor_le` and
  `abs_ttPredictor_sub_le` (Lemma `lem:predbound`)
- TT approximation propagation `abs_taylorPoly_sub_ttPredictor_le` (Lemma `lem:tt_comp`)
- Deterministic Taylor-TT error decomposition `deterministic_taylor_tt_error_bound`
  (Theorem `thm:deterministic`)
- Compactness of `ttTensorClass` and existence of an empirical risk minimizer
  `isCompact_ttTensorClass`, `exists_erm_ttTensor`, and `exists_erm_ttHypClass`
  (Lemma `lem:compact`)
-/

public section

namespace Papers.arxiv_2604_25631

open scoped BigOperators Matrix Matrix.Norms.Frobenius
open Matrix.OrderedSVD

/-! ### Index Bijections and Tensor Unfoldings -/

/-- Canonical bijection `(Fin k → Fin m) ≃ Fin (m ^ k)` by lexicographic peeling from the left. -/
def finPowEquiv (m : ℕ) : (k : ℕ) → (Fin k → Fin m) ≃ Fin (m ^ k)
  | 0 =>
    { toFun := fun _ ↦ ⟨0, Nat.one_pos⟩
      invFun := fun _ i ↦ i.elim0
      left_inv := fun f ↦ funext fun i ↦ i.elim0
      right_inv := fun i ↦ Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp i.isLt)).symm }
  | k + 1 =>
    let eHead : (Fin (k + 1) → Fin m) ≃ Fin m × (Fin k → Fin m) :=
      { toFun := fun α ↦ (α 0, Fin.tail α)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun α ↦ Fin.cons_self_tail α
        right_inv := fun p ↦ Prod.ext (by simp) (by simp) }
    eHead.trans <|
      (Equiv.prodCongr (Equiv.refl (Fin m)) (finPowEquiv m k)).trans <|
        finProdFinEquiv.trans (finCongr (pow_succ' m k).symm)

/-- Splitting bijection `(Fin k → Fin m) × (Fin (N - k) → Fin m) ≃ (Fin N → Fin m)` for `k ≤ N`. -/
def splitBoxEquiv (m N k : ℕ) (hk : k ≤ N) :
    (Fin k → Fin m) × (Fin (N - k) → Fin m) ≃ (Fin N → Fin m) :=
  let eSum : Fin k ⊕ Fin (N - k) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  (Equiv.sumArrowEquivProdArrow (Fin k) (Fin (N - k)) (Fin m)).symm.trans
    (Equiv.arrowCongr eSum (Equiv.refl (Fin m)))

private lemma splitBoxEquiv_apply_of_lt {m N k : ℕ} (hk : k ≤ N)
    (αL : Fin k → Fin m) (αR : Fin (N - k) → Fin m) {j : Fin N} (hj : j.1 < k) :
    splitBoxEquiv m N k hk (αL, αR) j = αL ⟨j.1, hj⟩ := by
  have hpre : finSumFinEquiv.symm (j.cast (Nat.add_sub_of_le hk).symm) =
      Sum.inl ⟨j.1, hj⟩ := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_left]
    exact Fin.ext rfl
  simp [splitBoxEquiv, hpre]

private lemma splitBoxEquiv_apply_of_le {m N k : ℕ} (hk : k ≤ N)
    (αL : Fin k → Fin m) (αR : Fin (N - k) → Fin m) {j : Fin N} (hj : k ≤ j.1) :
    splitBoxEquiv m N k hk (αL, αR) j = αR ⟨j.1 - k, by omega⟩ := by
  have hpre : finSumFinEquiv.symm (j.cast (Nat.add_sub_of_le hk).symm) =
      Sum.inr ⟨j.1 - k, by omega⟩ := by
    apply finSumFinEquiv.injective
    simp only [Equiv.apply_symm_apply, finSumFinEquiv_apply_right]
    apply Fin.ext
    simp only [Fin.val_natAdd, Fin.val_cast]
    omega
  simp [splitBoxEquiv, hpre]

/-- The $k$-th unfolding (matricization) $A^{\langle k \rangle} \in \mathbb{R}^{(p+1)^k \times
(p+1)^{N-k}}$ of an order-$N$ box tensor $A \in \mathbb{R}^{(p+1) \times \cdots \times (p+1)}$. -/
def unfolding {N p : ℕ} (A : BoxTensor N p) (k : ℕ) (hk : k ≤ N) :
    Matrix (Fin ((p + 1) ^ k)) (Fin ((p + 1) ^ (N - k))) ℝ :=
  Matrix.of fun row col ↦
    A (splitBoxEquiv (p + 1) N k hk
      ((finPowEquiv (p + 1) k).symm row, (finPowEquiv (p + 1) (N - k)).symm col))

private lemma frobNorm_sq_eq_sum_sq_matrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = ∑ i : Fin m, ∑ j : Fin n, (M i j) ^ 2 := by
  rw [Matrix.frobenius_norm_def]
  have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _
  rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hnn]
  norm_num

/-! ### Tensor-Train Cores, TT-Rank, and Constrained Class (`def:tt`, `def:epsTT`) -/

/-- Tensor-train (TT) core representation of an order-$N$ tensor in
$\mathbb{R}^{(p+1) \times \cdots \times (p+1)}$ with uniform bond-dimension cap $\chi$
(Definition `def:tt`): cores $G_k[\alpha_k] \in \mathbb{R}^{r_{k-1} \times r_k}$ with
$r_0 = r_N = 1$ and $r_k \le \chi$ for $1 \le k \le N - 1$. -/
structure TTCores (N p χ : ℕ) where
  /-- Bond dimensions $r_0, r_1, \dots, r_N$. -/
  rank : Fin (N + 1) → ℕ
  /-- Left boundary bond dimension $r_0 = 1$. -/
  rank_zero : rank 0 = 1
  /-- Right boundary bond dimension $r_N = 1$. -/
  rank_last : rank (Fin.last N) = 1
  /-- Interior bond-dimension cap $r_k \le \chi$ for $1 \le k \le N - 1$. -/
  rank_le : ∀ k : Fin (N + 1), 0 < k.1 → k.1 < N → rank k ≤ χ
  /-- Core matrix slices $G_k[\alpha_k] \in \mathbb{R}^{r_{k-1} \times r_k}$. -/
  core : (k : Fin N) → Fin (p + 1) → Matrix (Fin (rank k.castSucc)) (Fin (rank k.succ)) ℝ

/-- Prefix matrix product $G_1[\alpha_1] \cdots G_k[\alpha_k] \in \mathbb{R}^{r_0 \times r_k}$. -/
def ttPrefixProd {N p χ : ℕ} (G : TTCores N p χ) (α : BoxIndex N p) :
    (k : Fin (N + 1)) → Matrix (Fin (G.rank 0)) (Fin (G.rank k)) ℝ :=
  Fin.induction (1 : Matrix (Fin (G.rank 0)) (Fin (G.rank 0)) ℝ)
    (fun k acc ↦ acc * G.core k (α k))

/-- Suffix matrix product $G_{k+1}[\alpha_{k+1}] \cdots G_N[\alpha_N]
\in \mathbb{R}^{r_k \times r_N}$. -/
def ttSuffixProd {N p χ : ℕ} (G : TTCores N p χ) (α : BoxIndex N p) :
    (k : Fin (N + 1)) → Matrix (Fin (G.rank k)) (Fin (G.rank (Fin.last N))) ℝ :=
  Fin.reverseInduction (1 : Matrix (Fin (G.rank (Fin.last N))) (Fin (G.rank (Fin.last N))) ℝ)
    (fun k acc ↦ G.core k (α k) * acc)

lemma ttPrefixProd_zero {N p χ : ℕ} (G : TTCores N p χ) (α : BoxIndex N p) :
    ttPrefixProd G α 0 = 1 :=
  Fin.induction_zero _ _

lemma ttPrefixProd_succ {N p χ : ℕ} (G : TTCores N p χ) (α : BoxIndex N p) (k : Fin N) :
    ttPrefixProd G α k.succ = ttPrefixProd G α k.castSucc * G.core k (α k) :=
  Fin.induction_succ _ _ k

private lemma ttSuffixProd_last {N p χ : ℕ} (G : TTCores N p χ) (α : BoxIndex N p) :
    ttSuffixProd G α (Fin.last N) = 1 :=
  Fin.reverseInduction_last

private lemma ttSuffixProd_castSucc {N p χ : ℕ} (G : TTCores N p χ) (α : BoxIndex N p)
    (k : Fin N) :
    ttSuffixProd G α k.castSucc = G.core k (α k) * ttSuffixProd G α k.succ :=
  Fin.reverseInduction_castSucc k

private lemma ttPrefixProd_mul_ttSuffixProd {N p χ : ℕ} (G : TTCores N p χ) (α : BoxIndex N p)
    (k : Fin (N + 1)) :
    ttPrefixProd G α k * ttSuffixProd G α k = ttPrefixProd G α (Fin.last N) := by
  refine Fin.reverseInduction (motive := fun j ↦
    ttPrefixProd G α j * ttSuffixProd G α j = ttPrefixProd G α (Fin.last N)) ?_ ?_ k
  · rw [ttSuffixProd_last, Matrix.mul_one]
  · intro j ih
    rw [ttSuffixProd_castSucc, ← Matrix.mul_assoc, ← ttPrefixProd_succ, ih]

private lemma ttPrefixProd_congr {N p χ : ℕ} (G : TTCores N p χ) {α β : BoxIndex N p}
    (k : Fin (N + 1)) (h : ∀ j : Fin N, j.1 < k.1 → α j = β j) :
    ttPrefixProd G α k = ttPrefixProd G β k := by
  refine Fin.induction (motive := fun m ↦
    (∀ j : Fin N, j.1 < m.1 → α j = β j) → ttPrefixProd G α m = ttPrefixProd G β m)
    ?_ ?_ k h
  · intro _; rw [ttPrefixProd_zero, ttPrefixProd_zero]
  · intro m ih hm
    rw [ttPrefixProd_succ, ttPrefixProd_succ,
      ih (fun j hj ↦ hm j (Nat.lt_succ_of_lt hj)),
      hm m (Nat.lt_succ_self m.1)]

private lemma ttSuffixProd_congr {N p χ : ℕ} (G : TTCores N p χ) {α β : BoxIndex N p}
    (k : Fin (N + 1)) (h : ∀ j : Fin N, k.1 ≤ j.1 → α j = β j) :
    ttSuffixProd G α k = ttSuffixProd G β k := by
  refine Fin.reverseInduction (motive := fun m ↦
    (∀ j : Fin N, m.1 ≤ j.1 → α j = β j) → ttSuffixProd G α m = ttSuffixProd G β m)
    ?_ ?_ k h
  · intro _; rw [ttSuffixProd_last, ttSuffixProd_last]
  · intro m ih hm
    rw [ttSuffixProd_castSucc, ttSuffixProd_castSucc,
      hm m (le_refl m.1),
      ih (fun j hj ↦ hm j (Nat.le_of_succ_le hj))]

/-- Tensor represented by a tensor-train core tuple `G` (Definition `def:tt`):
$A[\alpha_1, \dots, \alpha_N] = (G_1[\alpha_1] G_2[\alpha_2] \cdots G_N[\alpha_N])_{0,0}$. -/
def ttEval {N p χ : ℕ} (G : TTCores N p χ) : BoxTensor N p :=
  fun α ↦ ttPrefixProd G α (Fin.last N)
    ⟨0, by rw [G.rank_zero]; exact Nat.one_pos⟩
    ⟨0, by rw [G.rank_last]; exact Nat.one_pos⟩

lemma ttEval_apply {N p χ : ℕ} (G : TTCores N p χ) (α : BoxIndex N p) :
    ttEval G α = ttPrefixProd G α (Fin.last N)
      ⟨0, by rw [G.rank_zero]; exact Nat.one_pos⟩
      ⟨0, by rw [G.rank_last]; exact Nat.one_pos⟩ := by
  unfold ttEval; rfl

/-- A tensor $A \in \mathbb{R}^{(p+1) \times \cdots \times (p+1)}$ has TT-rank at most $\chi$
(Definition `def:tt`) if it admits a representation `ttEval G = A` with interior bond dimensions
at most $\chi$. -/
def HasTTRankLe {N p : ℕ} (A : BoxTensor N p) (χ : ℕ) : Prop :=
  ∃ G : TTCores N p χ, ttEval G = A

lemma hasTTRankLe_iff {N p χ : ℕ} {A : BoxTensor N p} :
    HasTTRankLe A χ ↔ ∃ G : TTCores N p χ, ttEval G = A := by
  unfold HasTTRankLe; rfl

/-- Left-orthonormality (left-canonical form) of cores $G_1, \dots, G_{N-1}$: for each interior
mode $k < N - 1$, $\sum_{\alpha=0}^{p} G_k[\alpha]^\top G_k[\alpha] = I_{r_k}$. -/
def TTCores.IsLeftCanonical {N p χ : ℕ} (G : TTCores N p χ) : Prop :=
  ∀ k : Fin N, k.1 + 1 < N →
    ∑ a : Fin (p + 1), (G.core k a)ᵀ * G.core k a = 1

/-- Constrained TT tensor class $\mathcal{A}_{\mathrm{TT}}(\Lambda, \chi)$ (Definition `def:tt`):
$\{A \in \mathbb{R}^{(p+1)^N} : \mathrm{rank}_{\mathrm{TT}}(A) \le \chi,\ \|A\|_F \le \Lambda\}$. -/
def ttTensorClass (N p : ℕ) (Λ : ℝ) (χ : ℕ) : Set (BoxTensor N p) :=
  {A : BoxTensor N p | HasTTRankLe A χ ∧ frobNorm A ≤ Λ}

lemma mem_ttTensorClass {N p χ : ℕ} {Λ : ℝ} {A : BoxTensor N p} :
    A ∈ ttTensorClass N p Λ χ ↔ HasTTRankLe A χ ∧ frobNorm A ≤ Λ := by
  unfold ttTensorClass; rfl

/-- Best TT approximation error in the constrained class $\mathcal{A}_{\mathrm{TT}}(\Lambda, \chi)$
(Definition `def:epsTT`):
$\varepsilon_{\mathrm{TT}}(\Lambda, \chi) := \inf \{\|A^\star - A\|_F : A \in
\mathcal{A}_{\mathrm{TT}}(\Lambda, \chi)\}$. -/
noncomputable def epsTT {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ)
    (p : ℕ) (Λ : ℝ) (χ : ℕ) : ℝ :=
  sInf {t : ℝ | ∃ A ∈ ttTensorClass N p Λ χ, t = frobNorm (taylorCoeffTensor g x₀ r p - A)}

lemma zero_hasTTRankLe {N p χ : ℕ} (hN : 0 < N) :
    HasTTRankLe (0 : BoxTensor N p) χ := by
  let G : TTCores N p χ :=
    { rank := fun k ↦ if k.1 = 0 ∨ k.1 = N then 1 else 0
      rank_zero := by simp
      rank_last := by simp
      rank_le := fun k hk0 hkN ↦ by
        have h1 : k.1 ≠ 0 := by omega
        have h2 : k.1 ≠ N := by omega
        simp [h1, h2]
      core := fun _ _ ↦ 0 }
  refine ⟨G, ?_⟩
  ext α
  have hzero : ∀ k : Fin (N + 1), 0 < k.1 → ttPrefixProd G α k = 0 := by
    intro k
    refine Fin.cases (fun h ↦ (Nat.lt_irrefl 0 h).elim) (fun m _ ↦ ?_) k
    rw [ttPrefixProd_succ]
    exact Matrix.mul_zero _
  unfold ttEval
  rw [hzero (Fin.last N) hN]
  rfl

lemma zero_mem_ttTensorClass {N p χ : ℕ} {Λ : ℝ} (hN : 0 < N) (hΛ : 0 ≤ Λ) :
    (0 : BoxTensor N p) ∈ ttTensorClass N p Λ χ := by
  refine ⟨zero_hasTTRankLe hN, ?_⟩
  rw [frobNorm_zero]
  exact hΛ

lemma hasTTRankLe_mono {N p χ₁ χ₂ : ℕ} {A : BoxTensor N p}
    (h : HasTTRankLe A χ₁) (hle : χ₁ ≤ χ₂) : HasTTRankLe A χ₂ := by
  rcases h with ⟨G, rfl⟩
  exact ⟨{ G with rank_le := fun k h0 hN ↦ (G.rank_le k h0 hN).trans hle }, rfl⟩

/-- Necessity direction: every TT representation with rank cap $\chi$ has all unfolding ranks
bounded by $\chi$. -/
theorem unfolding_rank_le_of_hasTTRankLe {N p χ : ℕ} {A : BoxTensor N p}
    (hA : HasTTRankLe A χ) (k : ℕ) (hk0 : 0 < k) (hkN : k < N) :
    (unfolding A k hkN.le).rank ≤ χ := by
  rcases hA with ⟨G, rfl⟩
  let kf : Fin (N + 1) := ⟨k, Nat.lt_succ_of_lt hkN⟩
  let i₀ : Fin (G.rank 0) := ⟨0, by rw [G.rank_zero]; exact Nat.one_pos⟩
  let iN : Fin (G.rank (Fin.last N)) := ⟨0, by rw [G.rank_last]; exact Nat.one_pos⟩
  let padLeft : (Fin k → Fin (p + 1)) → BoxIndex N p := fun αL ↦
    splitBoxEquiv (p + 1) N k hkN.le (αL, fun _ ↦ ⟨0, Nat.succ_pos p⟩)
  let padRight : (Fin (N - k) → Fin (p + 1)) → BoxIndex N p := fun αR ↦
    splitBoxEquiv (p + 1) N k hkN.le (fun _ ↦ ⟨0, Nat.succ_pos p⟩, αR)
  let L : Matrix (Fin ((p + 1) ^ k)) (Fin (G.rank kf)) ℝ :=
    Matrix.of fun row c ↦ ttPrefixProd G (padLeft ((finPowEquiv (p + 1) k).symm row)) kf i₀ c
  let R : Matrix (Fin (G.rank kf)) (Fin ((p + 1) ^ (N - k))) ℝ :=
    Matrix.of fun c col ↦
      ttSuffixProd G (padRight ((finPowEquiv (p + 1) (N - k)).symm col)) kf c iN
  have hfac : unfolding (ttEval G) k hkN.le = L * R := by
    ext row col
    simp only [unfolding, ttEval, Matrix.of_apply, Matrix.mul_apply, L, R]
    let αL := (finPowEquiv (p + 1) k).symm row
    let αR := (finPowEquiv (p + 1) (N - k)).symm col
    let α := splitBoxEquiv (p + 1) N k hkN.le (αL, αR)
    have hL : ttPrefixProd G (padLeft αL) kf = ttPrefixProd G α kf := by
      refine ttPrefixProd_congr G kf fun j hj ↦ ?_
      change splitBoxEquiv (p + 1) N k hkN.le (αL, _) j =
        splitBoxEquiv (p + 1) N k hkN.le (αL, αR) j
      rw [splitBoxEquiv_apply_of_lt hkN.le _ _ hj, splitBoxEquiv_apply_of_lt hkN.le _ _ hj]
    have hR : ttSuffixProd G (padRight αR) kf = ttSuffixProd G α kf := by
      refine ttSuffixProd_congr G kf fun j hj ↦ ?_
      change splitBoxEquiv (p + 1) N k hkN.le (_, αR) j =
        splitBoxEquiv (p + 1) N k hkN.le (αL, αR) j
      rw [splitBoxEquiv_apply_of_le hkN.le _ _ hj, splitBoxEquiv_apply_of_le hkN.le _ _ hj]
    rw [hL, hR]
    have hprod := congrFun (congrFun (ttPrefixProd_mul_ttSuffixProd G α kf) i₀) iN
    simpa [Matrix.mul_apply] using hprod.symm
  rw [hfac]
  calc (L * R).rank ≤ L.rank := Matrix.rank_mul_le_left L R
    _ ≤ G.rank kf := Matrix.rank_le_width L
    _ ≤ χ := G.rank_le kf hk0 hkN

/-! ### Left-Canonical TT-SVD Construction and Oseledets Error Bound (`lem:ttsvd`) -/

private lemma singVal_submatrix_equiv {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (ea : Fin a ≃ Fin a) (eb : Fin b ≃ Fin b) :
    singVal (M.submatrix ea.symm eb.symm) = singVal M := by
  let P : Matrix (Fin a) (Fin a) ℝ := Matrix.of fun i j ↦ if ea.symm i = j then 1 else 0
  let Q : Matrix (Fin b) (Fin b) ℝ := Matrix.of fun i j ↦ if i = eb.symm j then 1 else 0
  have hP : P ∈ Matrix.unitaryGroup (Fin a) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, P, Matrix.of_apply]
    rw [Finset.sum_eq_single (ea i)]
    · simp
    · intro k _ hne
      have : ea.symm k ≠ i := fun h ↦ hne (by rw [← h, Equiv.apply_symm_apply])
      simp [this]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hQ : Q ∈ Matrix.unitaryGroup (Fin b) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff']
    ext i j
    simp only [Matrix.mul_apply, Matrix.one_apply, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single (eb.symm i)]
    · simp [eb.symm.injective.eq_iff]
    · intro k _ hne
      simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmul : M.submatrix ea.symm eb.symm = P * M * Q := by
    ext i j
    simp only [Matrix.submatrix_apply, Matrix.mul_apply, P, Q, Matrix.of_apply]
    rw [Finset.sum_eq_single (eb.symm j)]
    · simp only [↓reduceIte, mul_one]
      rw [Finset.sum_eq_single (ea.symm i)]
      · simp
      · intro k _ hne; simp [Ne.symm hne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro k _ hne; simp [hne]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hmul]
  exact singVal_unitary_mul_mul_unitary M ⟨P, hP⟩ ⟨Q, hQ⟩

private lemma spectralOpNorm_le_one_of_mul_transpose_eq_one {a b : ℕ}
    (Q : Matrix (Fin a) (Fin b) ℝ) (hQ : Q * Qᵀ = 1) :
    spectralOpNorm Q ≤ 1 := by
  rw [← spectralOpNorm_transpose, spectralOpNorm_eq_opNorm_toEuclideanLin]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hnorm_sq : ‖(Matrix.toEuclideanLin Qᵀ).toContinuousLinearMap x‖ ^ 2 = ‖x‖ ^ 2 := by
    have hcoord : ∀ j : Fin b,
        ((Matrix.toEuclideanLin Qᵀ).toContinuousLinearMap x).ofLp j =
          ∑ i : Fin a, Q i j * x.ofLp i := by
      intro j
      simp [Matrix.toEuclideanLin, Matrix.mulVec, dotProduct]
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp_rw [Real.norm_eq_abs, sq_abs, hcoord]
    calc ∑ j : Fin b, (∑ i : Fin a, Q i j * x.ofLp i) ^ 2
        = ∑ j : Fin b,
            (∑ i₁ : Fin a, Q i₁ j * x.ofLp i₁) * (∑ i₂ : Fin a, Q i₂ j * x.ofLp i₂) := by
          refine Finset.sum_congr rfl fun _ _ ↦ sq _
      _ = ∑ i₁ : Fin a, ∑ i₂ : Fin a,
            (∑ j : Fin b, Q i₁ j * Q i₂ j) * (x.ofLp i₁ * x.ofLp i₂) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i₂ _ ↦ ?_
          refine Finset.sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i₁ : Fin a, ∑ i₂ : Fin a,
            (if i₁ = i₂ then (1 : ℝ) else 0) * (x.ofLp i₁ * x.ofLp i₂) := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ Finset.sum_congr rfl fun i₂ _ ↦ ?_
          have hij := congrFun (congrFun hQ i₁) i₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hij
          rw [hij]
      _ = ∑ i₁ : Fin a, x.ofLp i₁ ^ 2 := by
          refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
          rw [Finset.sum_eq_single i₁]
          · simp [sq]
          · intro i₂ _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
  nlinarith [norm_nonneg ((Matrix.toEuclideanLin Qᵀ).toContinuousLinearMap x), norm_nonneg x]

private lemma pythagorean_frob_of_left_orthonormal {m n r : ℕ}
    (U₁ : Matrix (Fin m) (Fin r) ℝ) (hU₁ : U₁ᵀ * U₁ = 1)
    (M : Matrix (Fin m) (Fin n) ℝ) (Bhat : Matrix (Fin r) (Fin n) ℝ) :
    ‖M - U₁ * Bhat‖ ^ 2 = ‖M - U₁ * (U₁ᵀ * M)‖ ^ 2 + ‖U₁ᵀ * M - Bhat‖ ^ 2 := by
  let B := U₁ᵀ * M
  let E := M - U₁ * B
  let Δ := B - Bhat
  have hsplit : M - U₁ * Bhat = E + U₁ * Δ := by
    simp only [E, Δ, Matrix.mul_sub, sub_add_sub_cancel]
  have hUE : U₁ᵀ * E = 0 := by
    simp only [E, B, Matrix.mul_sub, ← Matrix.mul_assoc, hU₁, Matrix.one_mul, sub_self]
  have hcross : ∑ i : Fin m, ∑ j : Fin n, E i j * (U₁ * Δ) i j = 0 := by
    calc ∑ i : Fin m, ∑ j : Fin n, E i j * (U₁ * Δ) i j
        = ∑ i : Fin m, ∑ j : Fin n, ∑ c : Fin r, E i j * (U₁ i c * Δ c j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ c : Fin r, ∑ j : Fin n, (∑ i : Fin m, U₁ i c * E i j) * Δ c j := by
          rw [Finset.sum_comm]
          have hswap : ∀ j : Fin n,
              ∑ i : Fin m, ∑ c : Fin r, E i j * (U₁ i c * Δ c j) =
                ∑ c : Fin r, (∑ i : Fin m, U₁ i c * E i j) * Δ c j := by
            intro j
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
          simp_rw [hswap]
          exact Finset.sum_comm
      _ = ∑ c : Fin r, ∑ j : Fin n, (0 : ℝ) * Δ c j := by
          refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          have hcj := congrFun (congrFun hUE c) j
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply] at hcj
          rw [hcj]
      _ = 0 := by simp
  have hUΔ : ‖U₁ * Δ‖ ^ 2 = ‖Δ‖ ^ 2 := by
    rw [frobNorm_sq_eq_sum_sq_matrix, frobNorm_sq_eq_sum_sq_matrix]
    calc ∑ i : Fin m, ∑ j : Fin n, ((U₁ * Δ) i j) ^ 2
        = ∑ i : Fin m, ∑ j : Fin n,
            (∑ c₁ : Fin r, U₁ i c₁ * Δ c₁ j) * (∑ c₂ : Fin r, U₁ i c₂ * Δ c₂ j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [sq, Matrix.mul_apply]
      _ = ∑ j : Fin n, ∑ c₁ : Fin r, ∑ c₂ : Fin r,
            (∑ i : Fin m, U₁ i c₁ * U₁ i c₂) * (Δ c₁ j * Δ c₂ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ ↦ ?_
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ c₁ : Fin r, ∑ c₂ : Fin r, ∑ j : Fin n,
            (∑ i : Fin m, U₁ i c₁ * U₁ i c₂) * (Δ c₁ j * Δ c₂ j) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_comm
      _ = ∑ c₁ : Fin r, ∑ c₂ : Fin r, ∑ j : Fin n,
            (if c₁ = c₂ then (1 : ℝ) else 0) * (Δ c₁ j * Δ c₂ j) := by
          refine Finset.sum_congr rfl fun c₁ _ ↦ Finset.sum_congr rfl fun c₂ _ ↦
            Finset.sum_congr rfl fun j _ ↦ ?_
          have hc := congrFun (congrFun hU₁ c₁) c₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hc
          rw [hc]
      _ = ∑ c₁ : Fin r, ∑ j : Fin n, (Δ c₁ j) ^ 2 := by
          refine Finset.sum_congr rfl fun c₁ _ ↦ ?_
          rw [Finset.sum_eq_single c₁]
          · refine Finset.sum_congr rfl fun j _ ↦ by simp [sq]
          · intro c₂ _ hne; simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hsplit, frobNorm_sq_eq_sum_sq_matrix]
  have hexp_row : ∀ i : Fin m,
      ∑ j : Fin n, ((E + U₁ * Δ) i j) ^ 2 =
        (∑ j : Fin n, (E i j) ^ 2) +
        (∑ j : Fin n, ((U₁ * Δ) i j) ^ 2) +
        2 * (∑ j : Fin n, E i j * (U₁ * Δ) i j) := by
    intro i
    calc ∑ j : Fin n, ((E + U₁ * Δ) i j) ^ 2
        = ∑ j : Fin n, ((E i j) ^ 2 + ((U₁ * Δ) i j) ^ 2 + 2 * (E i j * (U₁ * Δ) i j)) := by
          refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.add_apply]; ring
      _ = (∑ j : Fin n, (E i j) ^ 2) + (∑ j : Fin n, ((U₁ * Δ) i j) ^ 2) +
            2 * (∑ j : Fin n, E i j * (U₁ * Δ) i j) := by
          simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hexp :
      ∑ i : Fin m, ∑ j : Fin n, ((E + U₁ * Δ) i j) ^ 2 =
        (∑ i : Fin m, ∑ j : Fin n, (E i j) ^ 2) +
        (∑ i : Fin m, ∑ j : Fin n, ((U₁ * Δ) i j) ^ 2) +
        2 * (∑ i : Fin m, ∑ j : Fin n, E i j * (U₁ * Δ) i j) := by
    simp_rw [hexp_row, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, hcross, mul_zero, add_zero, ← frobNorm_sq_eq_sum_sq_matrix,
    ← frobNorm_sq_eq_sum_sq_matrix, hUΔ]

private lemma exists_left_orthonormal_truncSVD {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) (χ : ℕ) :
    let r := min χ (min m n)
    ∃ U₁ : Matrix (Fin m) (Fin r) ℝ,
      U₁ᵀ * U₁ = 1 ∧ U₁ * (U₁ᵀ * M) = truncSVD M χ := by
  intro r
  rcases exists_svd_factorization_truncSVD M χ with ⟨U, V, hM, htrunc⟩
  have hrm : r ≤ m := (min_le_right _ _).trans (min_le_left _ _)
  let U₁ : Matrix (Fin m) (Fin r) ℝ :=
    Matrix.of fun i c ↦ (U : Matrix (Fin m) (Fin m) ℝ) i ⟨c.1, lt_of_lt_of_le c.isLt hrm⟩
  have hU_orth : (U : Matrix (Fin m) (Fin m) ℝ)ᵀ * (U : Matrix (Fin m) (Fin m) ℝ) = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp U.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  have hU₁ : U₁ᵀ * U₁ = 1 := by
    ext c₁ c₂
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, U₁, Matrix.of_apply]
    have h := congrFun (congrFun hU_orth ⟨c₁.1, lt_of_lt_of_le c₁.isLt hrm⟩)
      ⟨c₂.1, lt_of_lt_of_le c₂.isLt hrm⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Fin.mk.injEq] at h
    convert h using 2
    exact Fin.ext_iff
  refine ⟨U₁, hU₁, ?_⟩
  have hU₁U : ∀ (c : Fin r) (j : Fin m),
      (U₁ᵀ * (U : Matrix (Fin m) (Fin m) ℝ)) c j = if c.1 = j.1 then 1 else 0 := by
    intro c j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, U₁, Matrix.of_apply]
    have h := congrFun (congrFun hU_orth ⟨c.1, lt_of_lt_of_le c.isLt hrm⟩) j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
    rw [h]
    by_cases hcj : c.1 = j.1
    · simp [hcj]
    · simp [hcj, Fin.ext_iff]
  have hproj :
      (U₁ * (U₁ᵀ * (U : Matrix (Fin m) (Fin m) ℝ))) *
          rectDiag m n (fun k ↦ singVal M k) =
        (U : Matrix (Fin m) (Fin m) ℝ) *
          rectDiag m n (fun k ↦ if k.1 < χ then singVal M k else 0) := by
    ext i j
    simp only [Matrix.mul_apply]
    calc ∑ t : Fin m,
            (∑ c : Fin r, U₁ i c * (U₁ᵀ * (U : Matrix (Fin m) (Fin m) ℝ)) c t) *
              rectDiag m n (fun k ↦ singVal M k) t j
        = ∑ t : Fin m,
            (if t.1 < r then (U : Matrix (Fin m) (Fin m) ℝ) i t else 0) *
              rectDiag m n (fun k ↦ singVal M k) t j := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          congr 1
          simp_rw [hU₁U]
          by_cases ht : t.1 < r
          · rw [Finset.sum_eq_single ⟨t.1, ht⟩]
            · simp [U₁, ht]
            · intro c _ hne
              have : c.1 ≠ t.1 := fun h ↦ hne (Fin.ext h)
              simp [this]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · rw [ite_eq_right_iff.mpr (fun h ↦ (ht h).elim)]
            refine Finset.sum_eq_zero fun c _ ↦ ?_
            have : c.1 ≠ t.1 := by omega
            simp [this]
      _ = ∑ t : Fin m,
            (U : Matrix (Fin m) (Fin m) ℝ) i t *
              rectDiag m n (fun k ↦ if k.1 < χ then singVal M k else 0) t j := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          by_cases htj : t.1 = j.1
          · rw [rectDiag_apply_of_eq _ _ _ htj, rectDiag_apply_of_eq _ _ _ htj]
            have htm : t.1 < min m n := Nat.lt_min.mpr ⟨t.isLt, htj ▸ j.isLt⟩
            have hiff : t.1 < r ↔ t.1 < χ := by simp [r, htm]
            by_cases htc : t.1 < χ
            · simp [hiff.mpr htc, htc]
            · simp [mt hiff.mp htc, htc]
          · rw [rectDiag_apply_of_ne _ _ _ htj, rectDiag_apply_of_ne _ _ _ htj,
              mul_zero, mul_zero]
  rw [htrunc]
  conv_lhs => rw [hM]
  calc U₁ * (U₁ᵀ * ((U : Matrix (Fin m) (Fin m) ℝ) *
          rectDiag m n (fun k ↦ singVal M k) * (V : Matrix (Fin n) (Fin n) ℝ)ᴴ))
      = ((U₁ * (U₁ᵀ * (U : Matrix (Fin m) (Fin m) ℝ))) *
          rectDiag m n (fun k ↦ singVal M k)) * (V : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
        simp only [Matrix.mul_assoc]
    _ = (U : Matrix (Fin m) (Fin m) ℝ) *
          rectDiag m n (fun k ↦ if k.1 < χ then singVal M k else 0) *
          (V : Matrix (Fin n) (Fin n) ℝ)ᴴ := by
        rw [hproj]

/-- Unfolding of a mixed tensor `T : Fin n₀ → (Fin (k + 1) → Fin m) → ℝ` along split `s : Fin k`,
placing `(Fin n₀, Fin (s.1 + 1) → Fin m)` on the rows and `Fin (k - s.1) → Fin m` on the columns. -/
private def mixedUnfold {n₀ m k : ℕ} (T : Fin n₀ → (Fin (k + 1) → Fin m) → ℝ) (s : Fin k) :
    Matrix (Fin (n₀ * m ^ (s.1 + 1))) (Fin (m ^ (k - s.1))) ℝ :=
  Matrix.of fun row col ↦
    let p := finProdFinEquiv.symm row
    let αL := (finPowEquiv m (s.1 + 1)).symm p.2
    let αR := (finPowEquiv m (k - s.1)).symm col
    have hsplit : s.1 + 1 ≤ k + 1 := Nat.succ_le_succ s.isLt.le
    have hsub : k + 1 - (s.1 + 1) = k - s.1 := Nat.succ_sub_succ k s.1
    T p.1 (splitBoxEquiv m (k + 1) (s.1 + 1) hsplit (αL, fun j ↦ αR (j.cast hsub)))

/-- Tail sum of squared singular values $\sum_{j \ge \chi} \sigma_j(M)^2$. -/
private noncomputable def tailSingValSq {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (χ : ℕ) : ℝ :=
  ∑ j : Fin (min a b), if χ ≤ j.1 then singVal M j ^ 2 else 0

private lemma tailSingValSq_submatrix_cast {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ = a₂) (hb : b₁ = b₂)
    (X : Matrix (Fin a₂) (Fin b₂) ℝ) (χ : ℕ) :
    tailSingValSq (X.submatrix (Fin.cast ha) (Fin.cast hb)) χ = tailSingValSq X χ := by
  subst ha hb; rfl

private lemma tailSingValSq_submatrix_equiv {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ)
    (ea : Fin a ≃ Fin a) (eb : Fin b ≃ Fin b) (χ : ℕ) :
    tailSingValSq (M.submatrix ea.symm eb.symm) χ = tailSingValSq M χ := by
  simp only [tailSingValSq, singVal_submatrix_equiv]

private lemma tailSingValSq_le_of_mul_contraction {a b c : ℕ} (hab : a ≤ b)
    (Q : Matrix (Fin a) (Fin b) ℝ) (hQ : Q * Qᵀ = 1) (M : Matrix (Fin b) (Fin c) ℝ) (χ : ℕ) :
    tailSingValSq (Q * M) χ ≤ tailSingValSq M χ := by
  have hmin : min a c ≤ min b c := min_le_min_right c hab
  have hspec : spectralOpNorm Q ≤ 1 := spectralOpNorm_le_one_of_mul_transpose_eq_one Q hQ
  unfold tailSingValSq
  let f : Fin (min a c) ↪ Fin (min b c) :=
    ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.isLt hmin⟩, fun _ _ h ↦ Fin.ext (Fin.mk.inj h)⟩
  calc ∑ j : Fin (min a c), (if χ ≤ j.1 then singVal (Q * M) j ^ 2 else 0)
      ≤ ∑ j : Fin (min a c), (if χ ≤ (f j).1 then singVal M (f j) ^ 2 else 0) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        change (if χ ≤ j.1 then singVal (Q * M) j ^ 2 else 0) ≤
          if χ ≤ j.1 then singVal M ⟨j.1, lt_of_lt_of_le j.isLt hmin⟩ ^ 2 else 0
        split_ifs with h
        · have hle : singVal (Q * M) j ≤ singVal M ⟨j.1, lt_of_lt_of_le j.isLt hmin⟩ := by
            have h1 := singVal_mul_le_spectralOpNorm_mul Q M (k := j)
              (lt_of_lt_of_le j.isLt hmin)
            have h2 := mul_le_mul_of_nonneg_right hspec
              (singVal_nonneg M ⟨j.1, lt_of_lt_of_le j.isLt hmin⟩)
            linarith
          have hnn := singVal_nonneg (Q * M) j
          nlinarith
        · exact le_refl 0
    _ = ∑ j ∈ Finset.univ.map f, (if χ ≤ j.1 then singVal M j ^ 2 else 0) :=
        (Finset.sum_map Finset.univ f (fun j ↦ if χ ≤ j.1 then singVal M j ^ 2 else 0)).symm
    _ ≤ ∑ j : Fin (min b c), (if χ ≤ j.1 then singVal M j ^ 2 else 0) := by
        refine Finset.sum_le_univ_sum_of_nonneg fun j ↦ by split_ifs <;> positivity

/-- Auxiliary mixed-mode TT core chain with left bond dimension `n₀`, right bond dimension `1`,
and `k + 1` modes of size `m`. -/
private structure MixedTTCores (n₀ m χ : ℕ) (k : ℕ) where
  rank : Fin (k + 2) → ℕ
  rank_zero : rank 0 = n₀
  rank_last : rank (Fin.last (k + 1)) = 1
  rank_le : ∀ j : Fin (k + 2), 0 < j.1 → j.1 < k + 1 → rank j ≤ χ
  core : (j : Fin (k + 1)) → Fin m → Matrix (Fin (rank j.castSucc)) (Fin (rank j.succ)) ℝ

private def mixedPrefixProd {n₀ m χ k : ℕ} (G : MixedTTCores n₀ m χ k) (α : Fin (k + 1) → Fin m) :
    (j : Fin (k + 2)) → Matrix (Fin (G.rank 0)) (Fin (G.rank j)) ℝ :=
  Fin.induction (1 : Matrix (Fin (G.rank 0)) (Fin (G.rank 0)) ℝ)
    (fun j acc ↦ acc * G.core j (α j))

private def mixedEval {n₀ m χ k : ℕ} (G : MixedTTCores n₀ m χ k) :
    Fin n₀ → (Fin (k + 1) → Fin m) → ℝ :=
  fun i α ↦ mixedPrefixProd G α (Fin.last (k + 1))
    (i.cast G.rank_zero.symm) ⟨0, by rw [G.rank_last]; exact Nat.one_pos⟩

private def mixedCons {n₀ r m χ k : ℕ} (hr : r ≤ χ)
    (G₀ : Fin m → Matrix (Fin n₀) (Fin r) ℝ) (Grest : MixedTTCores r m χ k) :
    MixedTTCores n₀ m χ (k + 1) where
  rank := Fin.cons n₀ (fun j ↦ Grest.rank j)
  rank_zero := Fin.cons_zero _ _
  rank_last := by
    have : Fin.last (k + 2) = (Fin.last (k + 1)).succ := rfl
    rw [this, Fin.cons_succ]
    exact Grest.rank_last
  rank_le := fun j hj0 hjN ↦ by
    cases j using Fin.cases with
    | zero => exact (Nat.lt_irrefl 0 hj0).elim
    | succ j' =>
      rw [Fin.cons_succ]
      cases j' using Fin.cases with
      | zero => simpa [Grest.rank_zero] using hr
      | succ j'' =>
        exact Grest.rank_le j''.succ (Nat.succ_pos _) (by simpa using hjN)
  core := fun j a ↦
    Fin.cases
      (G₀ a |>.submatrix (Fin.cast rfl) (Fin.cast Grest.rank_zero))
      (fun j' ↦ Grest.core j' a) j

private lemma mixedPrefixProd_succ_apply {n₀ m χ k : ℕ} (G : MixedTTCores n₀ m χ k)
    (α : Fin (k + 1) → Fin m) (j : Fin (k + 1)) (i : Fin (G.rank 0)) (t : Fin (G.rank j.succ)) :
    mixedPrefixProd G α j.succ i t =
      ∑ s : Fin (G.rank j.castSucc), mixedPrefixProd G α j.castSucc i s * G.core j (α j) s t := by
  have h : mixedPrefixProd G α j.succ = mixedPrefixProd G α j.castSucc * G.core j (α j) :=
    Fin.induction_succ _ _ j
  exact (congrFun (congrFun h i) t).trans Matrix.mul_apply

private lemma mixedPrefixProd_zero_succ_apply {n₀ m χ k : ℕ} (G : MixedTTCores n₀ m χ k)
    (α : Fin (k + 1) → Fin m) (i : Fin (G.rank 0)) (t : Fin (G.rank (0 : Fin (k + 1)).succ)) :
    mixedPrefixProd G α (0 : Fin (k + 1)).succ i t =
      G.core 0 (α 0) (i.cast (by rw [Fin.castSucc_zero])) t := by
  rw [mixedPrefixProd_succ_apply]
  have h0 : ∀ s : Fin (G.rank (0 : Fin (k + 1)).castSucc),
      mixedPrefixProd G α (0 : Fin (k + 1)).castSucc i s = if i.1 = s.1 then 1 else 0 := by
    intro s
    have hcast : ∀ (j : Fin (k + 2)) (hj : j = 0) (s' : Fin (G.rank j)),
        mixedPrefixProd G α j i s' = if i.1 = s'.1 then 1 else 0 := by
      rintro _ rfl s'
      rw [show mixedPrefixProd G α 0 = 1 from Fin.induction_zero _ _, Matrix.one_apply]
      simp [Fin.ext_iff]
    exact hcast _ Fin.castSucc_zero s
  simp_rw [h0]
  rw [Finset.sum_eq_single (i.cast (by rw [Fin.castSucc_zero]))]
  · simp
  · intro s _ hne
    have : i.1 ≠ s.1 := fun h ↦ hne (Fin.ext (by simpa using h.symm))
    simp [this]
  · intro h; exact (h (Finset.mem_univ _)).elim

private lemma mixedEval_cons {n₀ r m χ k : ℕ} (hr : r ≤ χ)
    (G₀ : Fin m → Matrix (Fin n₀) (Fin r) ℝ) (Grest : MixedTTCores r m χ k)
    (i : Fin n₀) (α : Fin (k + 2) → Fin m) :
    mixedEval (mixedCons hr G₀ Grest) i α =
      ∑ c : Fin r, G₀ (α 0) i c * mixedEval Grest c (Fin.tail α) := by
  let G := mixedCons hr G₀ Grest
  have hprefix : ∀ (j : Fin (k + 2)) (i' : Fin n₀) (t : Fin (Grest.rank j)),
      mixedPrefixProd G α j.succ i' t =
        ∑ c : Fin r, G₀ (α 0) i' c *
          mixedPrefixProd Grest (Fin.tail α) j (c.cast Grest.rank_zero.symm) t := by
    intro j
    refine Fin.induction (motive := fun j ↦ ∀ (i' : Fin n₀) (t : Fin (Grest.rank j)),
      mixedPrefixProd G α j.succ i' t =
        ∑ c : Fin r, G₀ (α 0) i' c *
          mixedPrefixProd Grest (Fin.tail α) j (c.cast Grest.rank_zero.symm) t) ?_ ?_ j
    · intro i' t
      have h0 := mixedPrefixProd_zero_succ_apply G α i' t
      have hgz : mixedPrefixProd Grest (Fin.tail α) 0 = 1 := Fin.induction_zero _ _
      rw [h0, hgz]
      change G₀ (α 0) i' (t.cast Grest.rank_zero) =
        ∑ c : Fin r, G₀ (α 0) i' c *
          (1 : Matrix (Fin (Grest.rank 0)) (Fin (Grest.rank 0)) ℝ)
            (c.cast Grest.rank_zero.symm) t
      rw [Finset.sum_eq_single (t.cast Grest.rank_zero)]
      · simp [Matrix.one_apply]
      · intro c _ hne
        have hne' : c.cast Grest.rank_zero.symm ≠ t := by
          intro heq
          apply hne
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        simp [hne']
      · intro h; exact (h (Finset.mem_univ _)).elim
    · intro j ih i' t
      have hstep := mixedPrefixProd_succ_apply G α j.succ i' t
      have hstep' : mixedPrefixProd Grest (Fin.tail α) j.succ =
          mixedPrefixProd Grest (Fin.tail α) j.castSucc * Grest.core j (Fin.tail α j) :=
        Fin.induction_succ _ _ j
      have hstep_at : mixedPrefixProd G α j.succ.succ i' t =
          ∑ s : Fin (Grest.rank j.castSucc),
            mixedPrefixProd G α j.castSucc.succ i' s * Grest.core j (Fin.tail α j) s t := hstep
      rw [hstep_at]
      simp_rw [ih, hstep', Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
  unfold mixedEval
  exact hprefix (Fin.last (k + 1)) i ⟨0, by rw [Grest.rank_last]; omega⟩

private lemma exists_mixedTTSVD (m χ : ℕ) :
    ∀ (k n₀ : ℕ) (T : Fin n₀ → (Fin (k + 1) → Fin m) → ℝ),
      ∃ G : MixedTTCores n₀ m χ k,
        (∀ j : Fin (k + 1), j.1 < k →
          ∑ a : Fin m, (G.core j a)ᵀ * G.core j a = 1) ∧
        (∑ i : Fin n₀, ∑ α : Fin (k + 1) → Fin m, (T i α - mixedEval G i α) ^ 2) ≤
          ∑ s : Fin k, tailSingValSq (mixedUnfold T s) χ := by
  intro k
  induction k with
  | zero =>
    intro n₀ T
    let G : MixedTTCores n₀ m χ 0 :=
      { rank := Fin.cons n₀ (fun _ ↦ 1)
        rank_zero := rfl
        rank_last := rfl
        rank_le := fun j h0 h1 ↦ by omega
        core := fun j a ↦
          Fin.cases (Matrix.of fun i _ ↦ T i (fun _ ↦ a)) (fun j' ↦ j'.elim0) j }
    refine ⟨G, fun j hj ↦ (Nat.not_lt_zero _ hj).elim, ?_⟩
    have heq : ∀ i α, mixedEval G i α = T i α := by
      intro i α
      have h0 := mixedPrefixProd_zero_succ_apply G α i ⟨0, Nat.one_pos⟩
      have hα : (fun _ : Fin 1 ↦ α 0) = α := by
        ext t
        have ht : t = 0 := Fin.ext (Nat.eq_zero_of_le_zero (Nat.lt_succ_iff.mp t.isLt))
        rw [ht]
      exact h0.trans (by simp [G, hα]; rfl)
    simp [heq]
  | succ k ih =>
    intro n₀ T
    let M : Matrix (Fin (n₀ * m)) (Fin (m ^ (k + 1))) ℝ :=
      Matrix.of fun row col ↦
        let p := finProdFinEquiv.symm row
        T p.1 (Fin.cons p.2 ((finPowEquiv m (k + 1)).symm col))
    let r := min χ (min (n₀ * m) (m ^ (k + 1)))
    have hrχ : r ≤ χ := min_le_left _ _
    have hrn : r ≤ n₀ * m := (min_le_right _ _).trans (min_le_left _ _)
    obtain ⟨U₁, hU₁, hU₁M⟩ := exists_left_orthonormal_truncSVD M χ
    let B : Matrix (Fin r) (Fin (m ^ (k + 1))) ℝ := U₁ᵀ * M
    let T' : Fin r → (Fin (k + 1) → Fin m) → ℝ := fun c β ↦ B c (finPowEquiv m (k + 1) β)
    obtain ⟨Grest, hGrest_orth, hGrest_err⟩ := ih r T'
    let G₀ : Fin m → Matrix (Fin n₀) (Fin r) ℝ :=
      fun a ↦ Matrix.of fun i c ↦ U₁ (finProdFinEquiv (i, a)) c
    let G := mixedCons hrχ G₀ Grest
    refine ⟨G, ?_, ?_⟩
    · intro j hj
      cases j using Fin.cases with
      | zero =>
        ext c₁ c₂
        have hLHS_at :
            (∑ a : Fin m, (G.core 0 a)ᵀ * G.core 0 a) c₁ c₂ =
              ∑ a : Fin m, ∑ i : Fin n₀,
                U₁ (finProdFinEquiv (i, a)) (c₁.cast Grest.rank_zero) *
                  U₁ (finProdFinEquiv (i, a)) (c₂.cast Grest.rank_zero) := by
          rw [Matrix.sum_apply]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [Matrix.mul_apply]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rfl
        rw [hLHS_at]
        have h := congrFun (congrFun hU₁ (c₁.cast Grest.rank_zero)) (c₂.cast Grest.rank_zero)
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at h
        have hsum :
            ∑ a : Fin m, ∑ i : Fin n₀,
                U₁ (finProdFinEquiv (i, a)) (c₁.cast Grest.rank_zero) *
                  U₁ (finProdFinEquiv (i, a)) (c₂.cast Grest.rank_zero) =
              ∑ j : Fin (n₀ * m),
                U₁ j (c₁.cast Grest.rank_zero) * U₁ j (c₂.cast Grest.rank_zero) := by
          let f : Fin n₀ × Fin m → ℝ := fun p ↦
            U₁ (finProdFinEquiv p) (c₁.cast Grest.rank_zero) *
              U₁ (finProdFinEquiv p) (c₂.cast Grest.rank_zero)
          change ∑ a : Fin m, ∑ i : Fin n₀, f (i, a) = _
          rw [← Fintype.sum_prod_type_right f]
          exact Fintype.sum_equiv finProdFinEquiv f _ (fun _ ↦ rfl)
        rw [hsum, h, Matrix.one_apply]
        split_ifs with h1 h2 h2
        · rfl
        · exact (h2 (Fin.ext (congrArg (Fin.val : Fin r → ℕ) h1))).elim
        · subst h2; exact (h1 rfl).elim
        · rfl
      | succ j' =>
        exact hGrest_orth j' (Nat.lt_of_succ_lt_succ hj)
    · let Bhat : Matrix (Fin r) (Fin (m ^ (k + 1))) ℝ :=
        Matrix.of fun c col ↦ mixedEval Grest c ((finPowEquiv m (k + 1)).symm col)
      have hLHS :
          (∑ i : Fin n₀, ∑ α : Fin (k + 2) → Fin m, (T i α - mixedEval G i α) ^ 2) =
            ‖M - U₁ * Bhat‖ ^ 2 := by
        rw [frobNorm_sq_eq_sum_sq_matrix]
        let eRow : Fin n₀ × Fin m ≃ Fin (n₀ * m) := finProdFinEquiv
        let eCol : (Fin (k + 1) → Fin m) ≃ Fin (m ^ (k + 1)) := finPowEquiv m (k + 1)
        let eAll : Fin n₀ × (Fin (k + 2) → Fin m) ≃ Fin (n₀ * m) × Fin (m ^ (k + 1)) :=
          { toFun := fun p ↦ (eRow (p.1, p.2 0), eCol (Fin.tail p.2))
            invFun := fun q ↦ ((eRow.symm q.1).1, Fin.cons (eRow.symm q.1).2 (eCol.symm q.2))
            left_inv := fun p ↦ by simp [Fin.cons_self_tail]
            right_inv := fun q ↦ by simp }
        rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
        refine Fintype.sum_equiv eAll _ _ fun p ↦ ?_
        have hM_val : M (eRow (p.1, p.2 0)) (eCol (Fin.tail p.2)) = T p.1 p.2 := by
          simp only [M, eRow, eCol, Matrix.of_apply, Equiv.symm_apply_apply, Fin.cons_self_tail]
        have hUB_val : (U₁ * Bhat) (eRow (p.1, p.2 0)) (eCol (Fin.tail p.2)) =
            mixedEval G p.1 p.2 := by
          rw [mixedEval_cons, Matrix.mul_apply]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          simp [G₀, Bhat, eRow, eCol]
        simp only [eAll, Equiv.coe_fn_mk, Matrix.sub_apply, hM_val, hUB_val]
      have hBerr :
          ‖B - Bhat‖ ^ 2 =
            ∑ c : Fin r, ∑ β : Fin (k + 1) → Fin m, (T' c β - mixedEval Grest c β) ^ 2 := by
        rw [frobNorm_sq_eq_sum_sq_matrix]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        refine (Fintype.sum_equiv (finPowEquiv m (k + 1)) _ _ fun β ↦ ?_).symm
        simp [Bhat, T']
      have hPyth : ‖M - U₁ * Bhat‖ ^ 2 = tailSingValSq M χ + ‖B - Bhat‖ ^ 2 := by
        rw [pythagorean_frob_of_left_orthonormal U₁ hU₁ M Bhat, hU₁M,
          frobenius_norm_sub_truncSVD_sq]
        rfl
      have hM_eq_unfold0 : tailSingValSq M χ = tailSingValSq (mixedUnfold T 0) χ := by
        have hdim : n₀ * m ^ ((0 : Fin (k + 1)).1 + 1) = n₀ * m := by simp
        have hdimc : m ^ (k + 1 - (0 : Fin (k + 1)).1) = m ^ (k + 1) := by simp
        have hM_eq : mixedUnfold T 0 = M.submatrix (Fin.cast hdim) (Fin.cast hdimc) := by
          ext row col
          simp only [mixedUnfold, M, Matrix.submatrix_apply, Matrix.of_apply]
          have hm1 : m ^ ((0 : Fin (k + 1)).1 + 1) = m := pow_one m
          have hp1 : (finProdFinEquiv.symm row).1 =
              (finProdFinEquiv.symm (row.cast hdim)).1 := by
            apply Fin.ext
            change row.1 / m ^ ((0 : Fin (k + 1)).1 + 1) = (row.cast hdim).1 / m
            rw [Fin.val_cast]
            exact congrArg (row.1 / ·) hm1
          have hp2 : (finPowEquiv m ((0 : Fin (k + 1)).1 + 1)).symm (finProdFinEquiv.symm row).2 0 =
              (finProdFinEquiv.symm (row.cast hdim)).2 := by
            have hpow1 : ∀ y : Fin 1 → Fin m, (finPowEquiv m 1 y).1 = (y 0).1 := by
              intro y
              simp [finPowEquiv, finProdFinEquiv]
              rfl
            have h1 := congrArg Fin.val ((finPowEquiv m 1).apply_symm_apply
              (finProdFinEquiv.symm row).2)
            rw [hpow1] at h1
            apply Fin.ext
            calc ((finPowEquiv m ((0 : Fin (k + 1)).1 + 1)).symm (finProdFinEquiv.symm row).2 0).1
                = (finProdFinEquiv.symm row).2.1 := h1
              _ = row.1 % m ^ ((0 : Fin (k + 1)).1 + 1) := rfl
              _ = row.1 % m := congrArg (row.1 % ·) hm1
              _ = (row.cast hdim).1 % m := by rw [Fin.val_cast]
              _ = (finProdFinEquiv.symm (row.cast hdim)).2.1 := rfl
          refine congrArg₂ T hp1 ?_
          ext j
          cases j using Fin.cases with
          | zero =>
            rw [splitBoxEquiv_apply_of_lt _ _ _ (Nat.zero_lt_one), Fin.cons_zero]
            exact congrArg Fin.val hp2
          | succ j' =>
            rw [splitBoxEquiv_apply_of_le _ _ _ (Nat.succ_le_succ (Nat.zero_le _)), Fin.cons_succ]
            congr 1
        rw [hM_eq, tailSingValSq_submatrix_cast]
      have hstep_sv : ∀ s : Fin k,
          tailSingValSq (mixedUnfold T' s) χ ≤ tailSingValSq (mixedUnfold T s.succ) χ := by
        intro s
        let pS := m ^ (s.1 + 1)
        let Q : Matrix (Fin (r * pS)) (Fin ((n₀ * m) * pS)) ℝ :=
          Matrix.of fun row col ↦
            let pr := finProdFinEquiv.symm row
            let pc := finProdFinEquiv.symm col
            if pr.2 = pc.2 then U₁ pc.1 pr.1 else 0
        have hQ : Q * Qᵀ = 1 := by
          ext row₁ row₂
          simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Q, Matrix.of_apply]
          let pr₁ := finProdFinEquiv.symm row₁
          let pr₂ := finProdFinEquiv.symm row₂
          have hrew :
              (∑ j : Fin ((n₀ * m) * pS),
                (if pr₁.2 = (finProdFinEquiv.symm j).2 then
                  U₁ (finProdFinEquiv.symm j).1 pr₁.1 else 0) *
                (if pr₂.2 = (finProdFinEquiv.symm j).2 then
                  U₁ (finProdFinEquiv.symm j).1 pr₂.1 else 0)) =
              ∑ b : Fin pS, ∑ a : Fin (n₀ * m),
                (if pr₁.2 = b then U₁ a pr₁.1 else 0) *
                (if pr₂.2 = b then U₁ a pr₂.1 else 0) := by
            let f : Fin (n₀ * m) × Fin pS → ℝ := fun p ↦
              (if pr₁.2 = p.2 then U₁ p.1 pr₁.1 else 0) *
              (if pr₂.2 = p.2 then U₁ p.1 pr₂.1 else 0)
            change ∑ j : Fin ((n₀ * m) * pS), f (finProdFinEquiv.symm j) =
              ∑ b : Fin pS, ∑ a : Fin (n₀ * m), f (a, b)
            rw [← Fintype.sum_prod_type_right f]
            exact Fintype.sum_equiv finProdFinEquiv.symm _ f (fun _ ↦ rfl)
          rw [hrew]
          by_cases h2 : pr₁.2 = pr₂.2
          · rw [Finset.sum_eq_single pr₁.2]
            · simp only [↓reduceIte, h2.symm]
              have hU := congrFun (congrFun hU₁ pr₁.1) pr₂.1
              simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] at hU
              rw [hU]
              by_cases h1 : pr₁.1 = pr₂.1
              · have hrow : row₁ = row₂ :=
                  finProdFinEquiv.symm.injective (Prod.ext h1 h2)
                simp [h1, hrow]
              · have hrow : row₁ ≠ row₂ := fun heq ↦ h1 (congrArg (fun x ↦
                  (finProdFinEquiv.symm x).1) heq)
                simp [h1, hrow]
            · intro b _ hne
              refine Finset.sum_eq_zero fun a _ ↦ ?_
              simp [Ne.symm hne]
            · intro h; exact (h (Finset.mem_univ _)).elim
          · have hrow : row₁ ≠ row₂ := fun heq ↦ h2 (congrArg (fun x ↦
              (finProdFinEquiv.symm x).2) heq)
            rw [ite_eq_right_iff.mpr (fun h ↦ (hrow h).elim)]
            refine Finset.sum_eq_zero fun b _ ↦ Finset.sum_eq_zero fun a _ ↦ ?_
            by_cases hb : pr₁.2 = b
            · have hb2 : pr₂.2 ≠ b := fun h ↦ h2 (hb.trans h.symm)
              simp [hb, hb2]
            · simp [hb]
        have hdim_row : (n₀ * m) * pS = n₀ * m ^ (s.succ.1 + 1) := by
          dsimp only [pS]
          simp only [Fin.val_succ]
          ring
        have hdim_col : m ^ (k - s.1) = m ^ (k + 1 - s.succ.1) := by
          simp only [Fin.val_succ, Nat.succ_sub_succ]
        let eCons : Fin m × (Fin (s.1 + 1) → Fin m) ≃ (Fin (s.succ.1 + 1) → Fin m) :=
          { toFun := fun p ↦ Fin.cons p.1 p.2
            invFun := fun α ↦ (α 0, Fin.tail α)
            left_inv := fun p ↦ Prod.ext (by simp) (by simp)
            right_inv := fun α ↦ Fin.cons_self_tail α }
        let eLeft : Fin ((n₀ * m) * pS) ≃ Fin (n₀ * m ^ (s.succ.1 + 1)) :=
          (finProdFinEquiv.symm.trans <|
            Equiv.prodCongr finProdFinEquiv.symm (finPowEquiv m (s.1 + 1)).symm).trans <|
          (Equiv.prodAssoc (Fin n₀) (Fin m) (Fin (s.1 + 1) → Fin m)).trans <|
          (Equiv.prodCongr (Equiv.refl (Fin n₀)) (eCons.trans (finPowEquiv m (s.succ.1 + 1)))).trans
            finProdFinEquiv
        let U_reidx : Matrix (Fin ((n₀ * m) * pS)) (Fin (m ^ (k - s.1))) ℝ :=
          (mixedUnfold T s.succ).submatrix eLeft (Fin.cast hdim_col)
        have hfac : mixedUnfold T' s = Q * U_reidx := by
          ext row col
          rw [Matrix.mul_apply]
          let pr := finProdFinEquiv.symm row
          have hrew :
              (∑ j : Fin ((n₀ * m) * pS), Q row j * U_reidx j col) =
              ∑ b : Fin pS, ∑ a : Fin (n₀ * m),
                (if pr.2 = b then U₁ a pr.1 else 0) *
                U_reidx (finProdFinEquiv (a, b)) col := by
            let f : Fin (n₀ * m) × Fin pS → ℝ := fun p ↦
              (if pr.2 = p.2 then U₁ p.1 pr.1 else 0) * U_reidx (finProdFinEquiv p) col
            have hstep_f : ∀ j : Fin ((n₀ * m) * pS),
                Q row j * U_reidx j col = f (finProdFinEquiv.symm j) := by
              intro j
              dsimp only [Q, f, pr]
              rw [Matrix.of_apply, Equiv.apply_symm_apply]
            simp_rw [hstep_f]
            rw [← Fintype.sum_prod_type_right f]
            exact Fintype.sum_equiv finProdFinEquiv.symm _ f (fun _ ↦ rfl)
          rw [hrew, Finset.sum_eq_single pr.2]
          · simp only [↓reduceIte]
            simp only [mixedUnfold, T', B, M, Matrix.mul_apply, Matrix.transpose_apply,
              U_reidx, Matrix.submatrix_apply, Matrix.of_apply]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            congr 1
            let pa := finProdFinEquiv.symm a
            have heLeft : finProdFinEquiv.symm (eLeft (finProdFinEquiv (a, pr.2))) =
                (pa.1, finPowEquiv m (s.succ.1 + 1)
                  (Fin.cons pa.2 ((finPowEquiv m (s.1 + 1)).symm pr.2))) := by
              simp [eLeft, eCons, pa]
            rw [heLeft]
            refine congrArg₂ T rfl ?_
            dsimp only
            rw [Equiv.symm_apply_apply (finPowEquiv m (k + 1)),
              Equiv.symm_apply_apply (finPowEquiv m (s.succ.1 + 1))]
            ext j
            cases j using Fin.cases with
            | zero =>
              rw [Fin.cons_zero, splitBoxEquiv_apply_of_lt _ _ _ (Nat.succ_pos _)]
              rfl
            | succ j' =>
              rw [Fin.cons_succ]
              by_cases hj : j'.1 < s.1 + 1
              · rw [splitBoxEquiv_apply_of_lt _ _ _ hj,
                  splitBoxEquiv_apply_of_lt _ _ _ (Nat.succ_lt_succ hj)]
                rfl
              · have hjge : s.1 + 1 ≤ j'.1 := Nat.le_of_not_lt hj
                rw [splitBoxEquiv_apply_of_le _ _ _ hjge,
                  splitBoxEquiv_apply_of_le _ _ _ (Nat.succ_le_succ hjge)]
                have hsub : k - s.1 = k + 1 - s.succ.1 := (Nat.succ_sub_succ k s.1).symm
                have hcast_eq : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (c : Fin (m ^ d₁))
                    (t₁ : Fin d₁) (t₂ : Fin d₂) (ht : t₁.1 = t₂.1),
                    (finPowEquiv m d₁).symm c t₁ =
                      (finPowEquiv m d₂).symm (c.cast (by rw [hd])) t₂ := by
                  intro d₁ d₂ hd c t₁ t₂ ht; subst hd
                  exact congrArg ((finPowEquiv m d₁).symm c) (Fin.ext ht)
                exact congrArg Fin.val (hcast_eq (k - s.1) (k + 1 - s.succ.1) hsub col _ _
                  (by simp))
          · intro b _ hne
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            simp [Ne.symm hne]
          · intro h; exact (h (Finset.mem_univ _)).elim
        have htail_eq : tailSingValSq U_reidx χ = tailSingValSq (mixedUnfold T s.succ) χ := by
          let eCast : Fin ((n₀ * m) * pS) ≃ Fin (n₀ * m ^ (s.succ.1 + 1)) := finCongr hdim_row
          let ePerm : Fin (n₀ * m ^ (s.succ.1 + 1)) ≃ Fin (n₀ * m ^ (s.succ.1 + 1)) :=
            eLeft.symm.trans eCast
          have hreidx : U_reidx =
              ((mixedUnfold T s.succ).submatrix ePerm.symm (Equiv.refl _)).submatrix
                (Fin.cast hdim_row) (Fin.cast hdim_col) := by
            ext i j
            simp [U_reidx, ePerm, eCast]
          rw [hreidx, tailSingValSq_submatrix_cast]
          exact tailSingValSq_submatrix_equiv (mixedUnfold T s.succ) ePerm (Equiv.refl _) χ
        rw [hfac, ← htail_eq]
        exact tailSingValSq_le_of_mul_contraction (Nat.mul_le_mul_right pS hrn) Q hQ U_reidx χ
      rw [hLHS, hPyth, hM_eq_unfold0, hBerr]
      calc tailSingValSq (mixedUnfold T 0) χ +
              ∑ c : Fin r, ∑ β : Fin (k + 1) → Fin m, (T' c β - mixedEval Grest c β) ^ 2
          ≤ tailSingValSq (mixedUnfold T 0) χ + ∑ s : Fin k, tailSingValSq (mixedUnfold T' s) χ :=
            add_le_add le_rfl hGrest_err
        _ ≤ tailSingValSq (mixedUnfold T 0) χ +
              ∑ s : Fin k, tailSingValSq (mixedUnfold T s.succ) χ :=
            add_le_add le_rfl (Finset.sum_le_sum fun s _ ↦ hstep_sv s)
        _ = ∑ s : Fin (k + 1), tailSingValSq (mixedUnfold T s) χ :=
            (Fin.sum_univ_succ (fun s ↦ tailSingValSq (mixedUnfold T s) χ)).symm

private lemma exists_ttSVD_full {N p : ℕ} (hN : 0 < N) (A : BoxTensor N p) (χ : ℕ) :
    ∃ G : TTCores N p χ, G.IsLeftCanonical ∧
      (frobNorm (A - ttEval G)) ^ 2 ≤
        ∑ k : Fin (N - 1),
          ∑ j : Fin (min ((p + 1) ^ (k.1 + 1)) ((p + 1) ^ (N - (k.1 + 1)))),
            if χ ≤ j.1 then
              singVal (unfolding A (k.1 + 1) (by omega)) j ^ 2
            else 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hN)
  let T : Fin 1 → (Fin (k + 1) → Fin (p + 1)) → ℝ := fun _ α ↦ A α
  obtain ⟨Gm, hGm_orth, hGm_err⟩ := exists_mixedTTSVD (p + 1) χ k 1 T
  let G : TTCores (k + 1) p χ :=
    { rank := Gm.rank
      rank_zero := Gm.rank_zero
      rank_last := Gm.rank_last
      rank_le := Gm.rank_le
      core := Gm.core }
  have heval : ∀ α, ttEval G α = mixedEval Gm 0 α := fun _ ↦ rfl
  refine ⟨G, fun j hj ↦ hGm_orth j (by omega), ?_⟩
  have hLHS : (frobNorm (A - ttEval G)) ^ 2 =
      ∑ i : Fin 1, ∑ α : Fin (k + 1) → Fin (p + 1), (T i α - mixedEval Gm i α) ^ 2 := by
    rw [frobNorm_sq, Fin.sum_univ_one]
    refine Finset.sum_congr rfl fun α _ ↦ by simp [T, heval]
  rw [hLHS]
  refine hGm_err.trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  have hdim_row : 1 * (p + 1) ^ (s.1 + 1) = (p + 1) ^ (s.1 + 1) := one_mul _
  have hdim_col : (p + 1) ^ (k - s.1) = (p + 1) ^ (k + 1 - (s.1 + 1)) := by
    rw [Nat.succ_sub_succ]
  have hmat : mixedUnfold T s =
      (unfolding A (s.1 + 1) (by omega)).submatrix (Fin.cast hdim_row) (Fin.cast hdim_col) := by
    ext row col
    simp only [mixedUnfold, unfolding, Matrix.submatrix_apply, Matrix.of_apply, T]
    refine congrArg A (congrArg (splitBoxEquiv (p + 1) (k + 1) (s.1 + 1) (by omega))
      (Prod.ext ?_ ?_))
    · refine congrArg (finPowEquiv (p + 1) (s.1 + 1)).symm (Fin.ext ?_)
      have hlt : row.1 < (p + 1) ^ (s.1 + 1) := by simpa [hdim_row] using row.isLt
      simp [finProdFinEquiv_symm_apply, Fin.modNat, Nat.mod_eq_of_lt hlt]
    · ext j
      have hsub : k + 1 - (s.1 + 1) = k - s.1 := Nat.succ_sub_succ k s.1
      have hcast_eq : ∀ (d₁ d₂ : ℕ) (hd : d₁ = d₂) (c : Fin ((p + 1) ^ d₂)) (t : Fin d₁),
          (finPowEquiv (p + 1) d₂).symm c (t.cast hd) =
            (finPowEquiv (p + 1) d₁).symm (c.cast (by rw [hd])) t := by
        intro d₁ d₂ hd c t; subst hd; rfl
      exact congrArg Fin.val (hcast_eq (k + 1 - (s.1 + 1)) (k - s.1) hsub col j)
  rw [hmat, tailSingValSq_submatrix_cast]
  rfl

/-- Left-canonical TT-SVD decomposition of an order-$N$ tensor `A` with uniform rank cap `χ`
(Oseledets 2011; Lemma `lem:ttsvd`). -/
noncomputable def ttSVDCores {N p : ℕ} (hN : 0 < N) (A : BoxTensor N p) (χ : ℕ) :
    TTCores N p χ :=
  (exists_ttSVD_full hN A χ).choose

/-- Tensor obtained by left-canonical TT-SVD with uniform rank cap `χ` (Lemma `lem:ttsvd`). -/
noncomputable def ttSVD {N p : ℕ} (hN : 0 < N) (A : BoxTensor N p) (χ : ℕ) : BoxTensor N p :=
  ttEval (ttSVDCores hN A χ)

/-- Left-canonical property of `ttSVDCores`. -/
theorem ttSVDCores_isLeftCanonical {N p : ℕ} (hN : 0 < N) (A : BoxTensor N p) (χ : ℕ) :
    (ttSVDCores hN A χ).IsLeftCanonical :=
  (exists_ttSVD_full hN A χ).choose_spec.1

/-- `ttSVD` has TT-rank at most `χ`. -/
theorem hasTTRankLe_ttSVD {N p : ℕ} (hN : 0 < N) (A : BoxTensor N p) (χ : ℕ) :
    HasTTRankLe (ttSVD hN A χ) χ :=
  ⟨ttSVDCores hN A χ, rfl⟩

/-- **Lemma `lem:ttsvd` (TT-SVD error bound; Oseledets 2011, Eq. 2.4)**:
For any order-$N$ tensor $A \in \mathbb{R}^{(p+1)^N}$ ($N \ge 1$) and uniform rank cap $\chi$,
the left-canonical TT-SVD approximation $A_{\mathrm{TT}}$ satisfies
$\|A - A_{\mathrm{TT}}\|_F^2 \le \sum_{k=1}^{N-1} \sum_{j > \chi} \sigma_{k, j}^2$,
where $\sigma_{k, j}$ are the ordered singular values of the $k$-th unfolding
$A^{\langle k \rangle}$ (0-indexed `j ≥ χ` matches 1-indexed `j > χ`). -/
theorem ttSVD_error_sq_le {N p : ℕ} (hN : 0 < N) (A : BoxTensor N p) (χ : ℕ) :
    (frobNorm (A - ttSVD hN A χ)) ^ 2 ≤
      ∑ k : Fin (N - 1),
        ∑ j : Fin (min ((p + 1) ^ (k.1 + 1)) ((p + 1) ^ (N - (k.1 + 1)))),
          if χ ≤ j.1 then
            singVal (unfolding A (k.1 + 1) (by omega)) j ^ 2
          else 0 :=
  (exists_ttSVD_full hN A χ).choose_spec.2

/-- Exact unfolding-rank characterization of TT-rank (used in Lemma `lem:compact`):
for $N \ge 1$, $\mathrm{rank}_{\mathrm{TT}}(A) \le \chi$ iff every unfolding
$A^{\langle k \rangle}$ ($1 \le k \le N - 1$) has matrix rank at most $\chi$. -/
theorem hasTTRankLe_iff_unfolding_rank_le {N p χ : ℕ} (hN : 0 < N) (A : BoxTensor N p) :
    HasTTRankLe A χ ↔
      ∀ k : ℕ, 0 < k → (hk : k < N) → (unfolding A k hk.le).rank ≤ χ := by
  constructor
  · intro hA k hk0 hkN
    exact unfolding_rank_le_of_hasTTRankLe hA k hk0 hkN
  · intro hranks
    have herr := ttSVD_error_sq_le hN A χ
    have hzero :
        (∑ k : Fin (N - 1),
          ∑ j : Fin (min ((p + 1) ^ (k.1 + 1)) ((p + 1) ^ (N - (k.1 + 1)))),
            if χ ≤ j.1 then
              singVal (unfolding A (k.1 + 1) (by omega)) j ^ 2
            else 0) = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ Finset.sum_eq_zero fun j _ ↦ ?_
      split_ifs with hχ
      · have hrk : (unfolding A (k.1 + 1) (by omega)).rank ≤ j.1 :=
          (hranks (k.1 + 1) (Nat.succ_pos _) (by omega)).trans hχ
        rw [(singVal_eq_zero_iff_rank_le _ j).mpr hrk, zero_pow two_ne_zero]
      · rfl
    rw [hzero] at herr
    have hfn : frobNorm (A - ttSVD hN A χ) = 0 :=
      sq_eq_zero_iff.mp (le_antisymm herr (sq_nonneg _))
    have hdiff : A - ttSVD hN A χ = 0 := by
      ext α
      have hsq : ∑ β : BoxIndex N p, ((A - ttSVD hN A χ) β) ^ 2 = 0 := by
        rw [← frobNorm_sq, hfn, zero_pow two_ne_zero]
      have hterm : ((A - ttSVD hN A χ) α) ^ 2 = 0 :=
        le_antisymm ((Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)).trans
          hsq.le) (sq_nonneg _)
      exact sq_eq_zero_iff.mp hterm
    rw [sub_eq_zero.mp hdiff]
    exact hasTTRankLe_ttSVD hN A χ

/-! ### TT Hypothesis Class, Prediction Bounds, and Deterministic Decomposition -/

/-- Normalized TT predictor $\tilde{h}_A(\xi) = \langle A, \Phi(\xi) \rangle$
(Definition `def:hypclass`). -/
noncomputable def ttNormalizedPredictor {N p : ℕ} (A : BoxTensor N p) (ξ : Fin N → ℝ) : ℝ :=
  frobInner A (featureMap p ξ)

/-- Patch-local TT predictor $h_A(x) = \langle A, \Phi((x - x_0)/r) \rangle$
(Definition `def:hypclass`). -/
noncomputable def ttPredictor {N p : ℕ} (x₀ : Fin N → ℝ) (r : ℝ)
    (A : BoxTensor N p) (x : Fin N → ℝ) : ℝ :=
  ttNormalizedPredictor A (normalizedCoord x₀ r x)

lemma ttPredictor_eq_frobInner {N p : ℕ} (x₀ : Fin N → ℝ) (r : ℝ)
    (A : BoxTensor N p) (x : Fin N → ℝ) :
    ttPredictor x₀ r A x = frobInner A (featureMap p (normalizedCoord x₀ r x)) := by
  unfold ttPredictor ttNormalizedPredictor; rfl

lemma continuous_ttPredictor {N p : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) (A : BoxTensor N p) :
    Continuous (ttPredictor x₀ r A) := by
  have heq : ttPredictor x₀ r A = fun x ↦
      ∑ α : BoxIndex N p, A α * featureMap p (normalizedCoord x₀ r x) α :=
    funext fun x ↦ frobInner_eq_sum A _
  have hfm : Continuous (fun x ↦ featureMap p (normalizedCoord x₀ r x)) :=
    (continuous_featureMap p).comp (continuous_normalizedCoord x₀ r)
  have hterm : ∀ α : BoxIndex N p,
      Continuous (fun x ↦ A α * featureMap p (normalizedCoord x₀ r x) α) :=
    fun α ↦ continuous_const.mul ((continuous_apply α).comp hfm)
  rw [heq]; fun_prop

/-- TT hypothesis class $\mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)$ (Definition `def:hypclass`). -/
def ttHypClass {N : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) (p : ℕ) (Λ : ℝ) (χ : ℕ) :
    Set ((Fin N → ℝ) → ℝ) :=
  {h | ∃ A ∈ ttTensorClass N p Λ χ, h = ttPredictor x₀ r A}

lemma mem_ttHypClass {N p χ : ℕ} {x₀ : Fin N → ℝ} {r Λ : ℝ} {h : (Fin N → ℝ) → ℝ} :
    h ∈ ttHypClass x₀ r p Λ χ ↔ ∃ A ∈ ttTensorClass N p Λ χ, h = ttPredictor x₀ r A := by
  unfold ttHypClass; rfl

/-- Canonical local TT tensor class $\mathcal{A}_{\mathrm{TT}}(\Lambda^\star(r), \chi)$
(Definition `def:localhypclass`). -/
noncomputable def localTTTensorClass {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ)
    (p χ : ℕ) : Set (BoxTensor N p) :=
  ttTensorClass N p (lambdaStar g x₀ r p) χ

/-- Canonical local TT hypothesis class $\mathcal{H}_{\mathrm{TT}}(\Lambda^\star(r), \chi)$
(Definition `def:localhypclass`). -/
noncomputable def localTTHypClass {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ)
    (p χ : ℕ) : Set ((Fin N → ℝ) → ℝ) :=
  ttHypClass x₀ r p (lambdaStar g x₀ r p) χ

lemma localTTHypClass_eq {N : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r : ℝ) (p χ : ℕ) :
    localTTHypClass g x₀ r p χ = ttHypClass x₀ r p (lambdaStar g x₀ r p) χ := by
  unfold localTTHypClass; rfl

/-- Membership of the embedded Taylor tensor in `localTTTensorClass` whenever its TT-rank is at
most $\chi$ (Definition `def:localhypclass`). -/
theorem taylorCoeffTensor_mem_localTTTensorClass {N : ℕ} {g : (Fin N → ℝ) → ℝ}
    {x₀ : Fin N → ℝ} {r : ℝ} {p χ : ℕ} (hr : 0 < r)
    (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r))
    (hrank : HasTTRankLe (taylorCoeffTensor g x₀ r p) χ) :
    taylorCoeffTensor g x₀ r p ∈ localTTTensorClass g x₀ r p χ :=
  ⟨hrank, frobNorm_taylorCoeffTensor_le hr hg⟩

lemma ttNormalizedPredictor_sub {N p : ℕ} (A B : BoxTensor N p) (ξ : Fin N → ℝ) :
    ttNormalizedPredictor A ξ - ttNormalizedPredictor B ξ =
      ttNormalizedPredictor (A - B) ξ :=
  (frobInner_sub_left A B (featureMap p ξ)).symm

lemma ttPredictor_sub {N p : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) (A B : BoxTensor N p) (x : Fin N → ℝ) :
    ttPredictor x₀ r A x - ttPredictor x₀ r B x = ttPredictor x₀ r (A - B) x :=
  ttNormalizedPredictor_sub A B _

/-- **Lemma `lem:predbound` (Prediction boundedness)**:
For any tensor $A \in \mathbb{R}^{(p+1)^N}$ and $x \in \mathcal{B}(x_0, r)$,
$|h_A(x)| \le \|A\|_F K^N$. -/
theorem abs_ttPredictor_le {N p : ℕ} {x₀ x : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ patch x₀ r) (A : BoxTensor N p) :
    |ttPredictor x₀ r A x| ≤ frobNorm A * featureNormConst ^ N := by
  have hξ : normalizedCoord x₀ r x ∈ unitCube N := normalizedCoord_mem_unitCube hr hx
  calc |ttPredictor x₀ r A x|
      = |frobInner A (featureMap p (normalizedCoord x₀ r x))| := rfl
    _ ≤ frobNorm A * frobNorm (featureMap p (normalizedCoord x₀ r x)) := abs_frobInner_le _ _
    _ ≤ frobNorm A * featureNormConst ^ N :=
        mul_le_mul_of_nonneg_left (frobNorm_featureMap_le p hξ) (frobNorm_nonneg A)

/-- **Lemma `lem:predbound` (Lipschitz continuity in $A$)**:
For any tensors $A, B \in \mathbb{R}^{(p+1)^N}$ and $x \in \mathcal{B}(x_0, r)$,
$|h_A(x) - h_B(x)| \le \|A - B\|_F K^N$. -/
theorem abs_ttPredictor_sub_le {N p : ℕ} {x₀ x : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hx : x ∈ patch x₀ r) (A B : BoxTensor N p) :
    |ttPredictor x₀ r A x - ttPredictor x₀ r B x| ≤
      frobNorm (A - B) * featureNormConst ^ N := by
  rw [ttPredictor_sub]
  exact abs_ttPredictor_le hr hx (A - B)

/-- **Lemma `lem:predbound` (Uniform bound over $\mathcal{A}_{\mathrm{TT}}(\Lambda, \chi)$)**:
For $A \in \mathcal{A}_{\mathrm{TT}}(\Lambda, \chi)$ and $x \in \mathcal{B}(x_0, r)$,
$|h_A(x)| \le \Lambda K^N$. -/
theorem abs_ttPredictor_le_of_mem {N p χ : ℕ} {x₀ x : Fin N → ℝ} {r Λ : ℝ} (hr : 0 < r)
    (hx : x ∈ patch x₀ r) {A : BoxTensor N p} (hA : A ∈ ttTensorClass N p Λ χ) :
    |ttPredictor x₀ r A x| ≤ Λ * featureNormConst ^ N :=
  (abs_ttPredictor_le hr hx A).trans
    (mul_le_mul_of_nonneg_right hA.2 (pow_nonneg featureNormConst_pos.le N))

/-- **Lemma `lem:tt_comp` (TT approximation error propagates with $K^N$)**:
For $\xi = (x - x_0)/r$ with $x \in \mathcal{B}(x_0, r)$,
$|T_p(\xi) - h_{A_{\mathrm{TT}}}(x)| \le \|A^\star - A_{\mathrm{TT}}\|_F K^N$. -/
theorem abs_taylorPoly_sub_ttPredictor_le {N p : ℕ} {g : (Fin N → ℝ) → ℝ}
    {x₀ x : Fin N → ℝ} {r : ℝ} (hr : 0 < r) (hx : x ∈ patch x₀ r) (A_TT : BoxTensor N p) :
    |taylorPoly g x₀ r p (normalizedCoord x₀ r x) - ttPredictor x₀ r A_TT x| ≤
      frobNorm (taylorCoeffTensor g x₀ r p - A_TT) * featureNormConst ^ N := by
  rw [taylorPoly_eq_frobInner]
  exact abs_ttPredictor_sub_le hr hx (taylorCoeffTensor g x₀ r p) A_TT

/-- **Theorem `thm:deterministic` (Deterministic error decomposition — Taylor-TT certificate)**:
For $g \in C^{p+1}(\mathcal{B}(x_0, r))$, any $A_{\mathrm{TT}} \in \mathbb{R}^{(p+1)^N}$
(in particular any $A_{\mathrm{TT}} \in \mathcal{A}_{\mathrm{TT}}(\Lambda, \chi)$), and any
$x \in \mathcal{B}(x_0, r)$,
$|g(x) - h_{A_{\mathrm{TT}}}(x)| \le \frac{C_{p+1}^{(x)} r^{p+1} N^{p+1}}{(p+1)!} +
\|A^\star - A_{\mathrm{TT}}\|_F K^N$. -/
theorem deterministic_taylor_tt_error_bound {N p : ℕ} {g : (Fin N → ℝ) → ℝ}
    {x₀ x : Fin N → ℝ} {r : ℝ} (hr : 0 < r)
    (hg : ContDiffOn ℝ (p + 1) g (patch x₀ r)) (hx : x ∈ patch x₀ r)
    (A_TT : BoxTensor N p) :
    |g x - ttPredictor x₀ r A_TT x| ≤
      derivBound g x₀ r p * r ^ (p + 1) * (N : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ) +
        frobNorm (taylorCoeffTensor g x₀ r p - A_TT) * featureNormConst ^ N := by
  let ξ := normalizedCoord x₀ r x
  have hξ : ξ ∈ unitCube N := normalizedCoord_mem_unitCube hr hx
  have hx_eq : x₀ + r • ξ = x := add_smul_normalizedCoord hr.ne'
  calc |g x - ttPredictor x₀ r A_TT x|
      = |(g (x₀ + r • ξ) - taylorPoly g x₀ r p ξ) +
          (taylorPoly g x₀ r p ξ - ttPredictor x₀ r A_TT x)| := by
        rw [hx_eq]; ring_nf
    _ ≤ |g (x₀ + r • ξ) - taylorPoly g x₀ r p ξ| +
          |taylorPoly g x₀ r p ξ - ttPredictor x₀ r A_TT x| := abs_add_le _ _
    _ ≤ derivBound g x₀ r p * r ^ (p + 1) * (N : ℝ) ^ (p + 1) / ((p + 1).factorial : ℝ) +
          frobNorm (taylorCoeffTensor g x₀ r p - A_TT) * featureNormConst ^ N :=
        add_le_add (taylor_truncation_error hr hg hξ)
          (abs_taylorPoly_sub_ttPredictor_le hr hx A_TT)

/-! ### Compactness of $\mathcal{A}_{\mathrm{TT}}(\Lambda, \chi)$ and ERM Existence
(`lem:compact`) -/

private lemma continuous_frobNorm {N p : ℕ} : Continuous (frobNorm (N := N) (p := p)) := by
  have heq : (frobNorm (N := N) (p := p)) = fun A ↦ Real.sqrt (∑ α : BoxIndex N p, (A α) ^ 2) :=
    funext fun A ↦ by rw [← frobNorm_sq, Real.sqrt_sq (frobNorm_nonneg A)]
  rw [heq]; fun_prop

private lemma continuous_unfolding {N p : ℕ} (k : ℕ) (hk : k ≤ N) :
    Continuous (fun A : BoxTensor N p ↦ unfolding A k hk) :=
  continuous_pi fun _ ↦ continuous_pi fun _ ↦ continuous_apply _

private lemma isClosed_rank_le {m n : ℕ} (χ : ℕ) :
    IsClosed {M : Matrix (Fin m) (Fin n) ℝ | M.rank ≤ χ} := by
  rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
  intro M hM
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hM
  have hχ_lt : χ < min m n :=
    lt_of_lt_of_le hM (le_min (Matrix.rank_le_height M) (Matrix.rank_le_width M))
  let k : Fin (min m n) := ⟨χ, hχ_lt⟩
  have hpos : 0 < singVal M k := (singVal_pos_iff_lt_rank M k).mpr hM
  have hm : 0 < m := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hχ_lt (min_le_left _ _))
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) (lt_of_lt_of_le hχ_lt (min_le_right _ _))
  have hmn : 0 < m * n := Nat.mul_pos hm hn
  let C : ℝ := Real.sqrt ((m * n : ℕ) : ℝ)
  have hC_pos : 0 < C := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hmn)
  refine ⟨Set.univ.pi fun i ↦ Set.univ.pi fun j ↦ Metric.ball (M i j) (singVal M k / C), ?_,
    isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_set_pi Set.finite_univ fun _ _ ↦
      Metric.isOpen_ball, fun _ _ _ _ ↦ Metric.mem_ball_self (div_pos hpos hC_pos)⟩
  intro B hB
  simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le]
  by_contra hBrank; push Not at hBrank
  have hsingB : singVal B k = 0 := (singVal_eq_zero_iff_rank_le B k).mpr hBrank
  have hterm : (singVal M k - singVal B k) ^ 2 ≤ ‖M - B‖ ^ 2 :=
    (Finset.single_le_sum (f := fun j ↦ (singVal M j - singVal B j) ^ 2)
      (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)).trans (mirsky_frob_perturbation M B)
  rw [hsingB, sub_zero] at hterm
  have hfrob_lt : ‖M - B‖ ^ 2 < (singVal M k) ^ 2 := by
    rw [frobNorm_sq_eq_sum_sq_matrix]
    have hEntry : ∀ i j, ((M - B) i j) ^ 2 < (singVal M k / C) ^ 2 := fun i j ↦ by
      have hbij := hB i (Set.mem_univ i) j (Set.mem_univ j)
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm] at hbij
      have : |(M - B) i j| < singVal M k / C := by simpa [Matrix.sub_apply] using hbij
      nlinarith [sq_abs ((M - B) i j), abs_nonneg ((M - B) i j), div_pos hpos hC_pos]
    calc ∑ i : Fin m, ∑ j : Fin n, ((M - B) i j) ^ 2
        < ∑ _i : Fin m, ∑ _j : Fin n, (singVal M k / C) ^ 2 :=
          Finset.sum_lt_sum_of_nonempty ⟨⟨0, hm⟩, Finset.mem_univ _⟩ fun i _ ↦
            Finset.sum_lt_sum_of_nonempty ⟨⟨0, hn⟩, Finset.mem_univ _⟩ fun j _ ↦ hEntry i j
      _ = ((m * n : ℕ) : ℝ) * (singVal M k / C) ^ 2 := by
          simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_mul, mul_assoc]
      _ = (singVal M k) ^ 2 := by
          rw [div_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
          have hne : ((m * n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hmn.ne'
          field_simp [hne]
  linarith

/-- Closedness of the set of tensors of TT-rank at most $\chi$ (Lemma `lem:compact`). -/
theorem isClosed_hasTTRankLe {N p : ℕ} (hN : 0 < N) (χ : ℕ) :
    IsClosed {A : BoxTensor N p | HasTTRankLe A χ} := by
  have heq : {A : BoxTensor N p | HasTTRankLe A χ} =
      ⋂ k : Fin (N - 1),
        (fun A : BoxTensor N p ↦ unfolding A (k.1 + 1) (by omega)) ⁻¹'
          {M : Matrix (Fin ((p + 1) ^ (k.1 + 1))) (Fin ((p + 1) ^ (N - (k.1 + 1)))) ℝ |
            M.rank ≤ χ} := by
    ext A
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      hasTTRankLe_iff_unfolding_rank_le hN A]
    constructor
    · intro h k; exact h (k.1 + 1) (Nat.succ_pos _) (by omega)
    · intro h k hk0 hkN
      have hk1 : k - 1 + 1 = k := by omega
      have hspec := h ⟨k - 1, by omega⟩
      have hcast : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (h1 : k₁ ≤ N) (h2 : k₂ ≤ N),
          (unfolding A k₁ h1).rank = (unfolding A k₂ h2).rank := by
        intro k₁ k₂ hk _ _; subst hk; rfl
      simpa [hcast (k - 1 + 1) k hk1 (by omega) hkN.le] using hspec
  rw [heq]
  exact isClosed_iInter fun k ↦
    (isClosed_rank_le χ).preimage (continuous_unfolding (k.1 + 1) (by omega))

/-- **Lemma `lem:compact` (Compactness of the TT constraint set)**:
For fixed $(N, p, \chi, \Lambda)$ with $N \ge 1$, the set
$\mathcal{A}_{\mathrm{TT}}(\Lambda, \chi) \subset \mathbb{R}^{(p+1)^N}$ is compact. -/
theorem isCompact_ttTensorClass {N p : ℕ} (hN : 0 < N) (Λ : ℝ) (χ : ℕ) :
    IsCompact (ttTensorClass N p Λ χ) := by
  have hball_compact : IsCompact {A : BoxTensor N p | frobNorm A ≤ Λ} := by
    refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le continuous_frobNorm continuous_const) ?_
    rw [Metric.isBounded_iff_subset_closedBall (0 : BoxTensor N p)]
    refine ⟨max Λ 0, fun A hA ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (le_max_right Λ 0)]
    intro α
    have hsq : (A α) ^ 2 ≤ (frobNorm A) ^ 2 :=
      frobNorm_sq A ▸ Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ α)
    have hα : |A α| ≤ frobNorm A := by nlinarith [sq_abs (A α), abs_nonneg (A α), frobNorm_nonneg A]
    exact (Real.norm_eq_abs (A α) ▸ hα).trans (hA.trans (le_max_left Λ 0))
  have hinter : ttTensorClass N p Λ χ =
      {A : BoxTensor N p | frobNorm A ≤ Λ} ∩ {A : BoxTensor N p | HasTTRankLe A χ} :=
    Set.ext fun _ ↦ and_comm
  rw [hinter]
  exact hball_compact.inter_right (isClosed_hasTTRankLe hN χ)

/-- Existence of a best TT approximation attaining `epsTT` (Definition `def:epsTT` +
Lemma `lem:compact`). -/
theorem exists_best_tt_approx {N p χ : ℕ} (hN : 0 < N) {g : (Fin N → ℝ) → ℝ}
    {x₀ : Fin N → ℝ} {r Λ : ℝ} (hΛ : 0 ≤ Λ) :
    ∃ A_best ∈ ttTensorClass N p Λ χ,
      frobNorm (taylorCoeffTensor g x₀ r p - A_best) = epsTT g x₀ r p Λ χ := by
  obtain ⟨A_best, hA_mem, hA_min⟩ := (isCompact_ttTensorClass hN Λ χ).exists_isMinOn
    ⟨0, zero_mem_ttTensorClass hN hΛ⟩
    (continuous_frobNorm.comp
      (continuous_const.sub (continuous_id (X := BoxTensor N p)))).continuousOn
  refine ⟨A_best, hA_mem, le_antisymm ?_ ?_⟩
  · exact le_csInf ⟨_, ⟨A_best, hA_mem, rfl⟩⟩ fun _ ⟨_, hA, ht⟩ ↦ ht ▸ hA_min hA
  · exact csInf_le ⟨0, fun _ ⟨_, _, ht⟩ ↦ ht ▸ frobNorm_nonneg _⟩ ⟨A_best, hA_mem, rfl⟩

lemma epsTT_le_of_mem {N p χ : ℕ} {g : (Fin N → ℝ) → ℝ} {x₀ : Fin N → ℝ} {r Λ : ℝ}
    {A : BoxTensor N p} (hA : A ∈ ttTensorClass N p Λ χ) :
    epsTT g x₀ r p Λ χ ≤ frobNorm (taylorCoeffTensor g x₀ r p - A) :=
  csInf_le ⟨0, fun _ ⟨_, _, ht⟩ ↦ ht ▸ frobNorm_nonneg _⟩ ⟨A, hA, rfl⟩

lemma epsTT_nonneg {N p χ : ℕ} (g : (Fin N → ℝ) → ℝ) (x₀ : Fin N → ℝ) (r Λ : ℝ) :
    0 ≤ epsTT g x₀ r p Λ χ := by
  by_cases hne : {t : ℝ | ∃ A ∈ ttTensorClass N p Λ χ,
      t = frobNorm (taylorCoeffTensor g x₀ r p - A)}.Nonempty
  · exact le_csInf hne fun _ ⟨_, _, ht⟩ ↦ ht ▸ frobNorm_nonneg _
  · rw [epsTT, Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]

private lemma continuous_ttPredictor_tensor {N p : ℕ} (x₀ : Fin N → ℝ) (r : ℝ) (x : Fin N → ℝ) :
    Continuous (fun A : BoxTensor N p ↦ ttPredictor x₀ r A x) := by
  have heq : (fun A : BoxTensor N p ↦ ttPredictor x₀ r A x) =
      fun A ↦ ∑ α : BoxIndex N p, A α * featureMap p (normalizedCoord x₀ r x) α :=
    funext fun A ↦ frobInner_eq_sum A _
  rw [heq]; fun_prop

/-- Empirical squared loss on a sample `(X_i, Y_i)_{i=1}^n` for predictor `h`. -/
noncomputable def empSqRisk {N n : ℕ} (X : Fin n → Fin N → ℝ) (Y : Fin n → ℝ)
    (h : (Fin N → ℝ) → ℝ) : ℝ :=
  ((n : ℝ)⁻¹) * ∑ i : Fin n, (h (X i) - Y i) ^ 2

lemma empSqRisk_eq {N n : ℕ} (X : Fin n → Fin N → ℝ) (Y : Fin n → ℝ) (h : (Fin N → ℝ) → ℝ) :
    empSqRisk X Y h = ((n : ℝ)⁻¹) * ∑ i : Fin n, (h (X i) - Y i) ^ 2 := by
  unfold empSqRisk; rfl

/-- **Lemma `lem:compact` (Existence of a TT empirical risk minimizer)**:
For $N \ge 1$ and $\Lambda \ge 0$, there exists
$\hat{A} \in \arg\min_{A \in \mathcal{A}_{\mathrm{TT}}(\Lambda, \chi)} \hat{L}_n(h_A)$. -/
theorem exists_erm_ttTensor {N p χ n : ℕ} (hN : 0 < N) (x₀ : Fin N → ℝ) (r : ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (X : Fin n → Fin N → ℝ) (Y : Fin n → ℝ) :
    ∃ A_hat ∈ ttTensorClass N p Λ χ,
      ∀ A ∈ ttTensorClass N p Λ χ,
        empSqRisk X Y (ttPredictor x₀ r A_hat) ≤ empSqRisk X Y (ttPredictor x₀ r A) := by
  have hcont : Continuous (fun A : BoxTensor N p ↦ empSqRisk X Y (ttPredictor x₀ r A)) := by
    unfold empSqRisk
    have hterm : ∀ i : Fin n,
        Continuous (fun A : BoxTensor N p ↦ (ttPredictor x₀ r A (X i) - Y i) ^ 2) :=
      fun i ↦ ((continuous_ttPredictor_tensor x₀ r (X i)).sub continuous_const).pow 2
    fun_prop
  obtain ⟨A_hat, hA_mem, hA_min⟩ := (isCompact_ttTensorClass hN Λ χ).exists_isMinOn
    ⟨0, zero_mem_ttTensorClass hN hΛ⟩ hcont.continuousOn
  exact ⟨A_hat, hA_mem, fun A hA ↦ hA_min hA⟩

/-- **Lemma `lem:compact` (Existence of an ERM in $\mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)$)**:
There exists $\hat{h} \in \mathcal{H}_{\mathrm{TT}}(\Lambda, \chi)$ minimizing $\hat{L}_n(h)$. -/
theorem exists_erm_ttHypClass {N p χ n : ℕ} (hN : 0 < N) (x₀ : Fin N → ℝ) (r : ℝ)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (X : Fin n → Fin N → ℝ) (Y : Fin n → ℝ) :
    ∃ h_hat ∈ ttHypClass x₀ r p Λ χ,
      ∀ h ∈ ttHypClass x₀ r p Λ χ, empSqRisk X Y h_hat ≤ empSqRisk X Y h := by
  obtain ⟨A_hat, hA_mem, hA_min⟩ := exists_erm_ttTensor hN x₀ r hΛ X Y
  exact ⟨ttPredictor x₀ r A_hat, ⟨A_hat, hA_mem, rfl⟩, fun _ ⟨A, hA, hh⟩ ↦ hh ▸ hA_min A hA⟩

end Papers.arxiv_2604_25631
