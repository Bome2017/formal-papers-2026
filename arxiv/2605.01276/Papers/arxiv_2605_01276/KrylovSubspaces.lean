module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Catherine E. Powell,
   Valeria Simoncini, "A class of low-rank short recurrences for nonsymmetric linear matrix
   equations", arXiv:2605.01276, https://arxiv.org/abs/2605.01276. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_01276.ShortRecurrences
public import Papers.arxiv_2605_01276.FactoredSolvers
public import PaperLib.LinearAlgebra.End.Cyclic

/-!
# Generalized Multiterm Krylov Subspaces, Untruncated Spans, and Thick Restarting

Generalized multiterm Krylov
spaces `𝒦_k(A_⋆, R_0)`, untruncated factor spans for `SS-MR` and `SS-GCR(1)`, Petrov-Galerkin
optimality over Kronecker subspaces, column-space `SS-GCR(1)` versus `SS-MR` residual reduction,
and thick-restarting subspace inclusions and descent/stagnation criteria for `arXiv:2605.01276v2`
(Section 6, `main_rev.tex` lines 822–988), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_01276.iterBlockIdx`,
  `Papers.arxiv_2605_01276.iteratedBlockRowAction`,
  `Papers.arxiv_2605_01276.multitermKrylovMatrix`,
  `Papers.arxiv_2605_01276.multitermKrylovSubspace`,
  `Papers.arxiv_2605_01276.multitermKrylovSubspace_mono`,
  `Papers.arxiv_2605_01276.multitermKrylovSubspace_p_eq_one_eq_span`,
  `Papers.arxiv_2605_01276.multitermKrylovSubspace_p_eq_one_eq_krylovSubspace`:
  column space `LinearMap.range (·.mulVecLin)` lemmas, iterated block-row actions `A_⋆^k • R_0`,
  nested generalized multiterm Krylov subspaces `𝒦_k(A_⋆, R_0)`, and specialization to classical
  Krylov subspaces via `Module.End.krylovEval` on `Polynomial.degreeLT ℝ (k + 1)` at `p = 1`.
* `Papers.arxiv_2605_01276.UntruncState`, `Papers.arxiv_2605_01276.untruncIterates`,
  `Papers.arxiv_2605_01276.untruncLeftFactor`, `Papers.arxiv_2605_01276.untruncRightFactor`,
  `Papers.arxiv_2605_01276.colSpace_untruncLeftFactor`,
  `Papers.arxiv_2605_01276.colSpace_untruncRightFactor`,
  `Papers.arxiv_2605_01276.untrunc_petrovGalerkin_iff_projectedAlpha`,
  `Papers.arxiv_2605_01276.exists_untrunc_krylov_shift_witness`,
  `Papers.arxiv_2605_01276.exists_untrunc_krylov_right_transpose_witness`: untruncated `SS-MR` and
  `SS-GCR(1)` factor sequences, exact Krylov subspace spans, Petrov-Galerkin optimality over
  `(𝒦_k(A_⋆, R_0^(l)), 𝒦_k(B_⋆ᵀ, R_0^(r)))`, and witnesses clarifying the `k` vs `k + 1`
  index shift and the `B_⋆ᵀ` transpose on right factors.
* `Papers.arxiv_2605_01276.thickRestart_residual_colSpace_le`,
  `Papers.arxiv_2605_01276.thickRestart_residual_strict_decrease`,
  `Papers.arxiv_2605_01276.thickRestart_stagnation_of_colSpace_le`,
  `Papers.arxiv_2605_01276.ssgcr_residual_le_ssmr_of_colSpace_le`: thick-restarting subspace
  inclusions, strict residual reduction upon genuine subspace enlargement, stagnation without new
  directions, and column-space-based `SS-GCR(1)` vs `SS-MR` residual reduction comparison.

## Source correspondence

* `main_rev.tex`, `SS-GCR(1)` vs `SS-MR` residual reduction remark
  (line 928): `ssgcr_residual_le_ssmr_of_colSpace_le`.
* `main_rev.tex`, Generalized multiterm Krylov subspaces and thick
  restarting (lines 947–988): `LinearMap.range (·.mulVecLin)`, `iterBlockIdx`,
  `iteratedBlockRowAction`, `multitermKrylovMatrix`, `multitermKrylovSubspace`,
  `multitermKrylovSubspace_p_eq_one_eq_span`, `multitermKrylovSubspace_p_eq_one_eq_krylovSubspace`,
  `untruncLeftFactor`, `untruncRightFactor`, `colSpace_untruncLeftFactor`,
  `colSpace_untruncRightFactor`, `untrunc_petrovGalerkin_iff_projectedAlpha`,
  `exists_untrunc_krylov_shift_witness`, `exists_untrunc_krylov_right_transpose_witness`,
  `thickRestart_residual_colSpace_le`, `thickRestart_residual_strict_decrease`,
  `thickRestart_stagnation_of_colSpace_le`.

## Source formalization notes

* `main_rev.tex`, lines 958–969: line 959 states that after `k`
  iterations of untruncated `SS-GCR(1)` or `SS-MR` (starting from `R_0` and computing `R_{k+1}`
  via `0..k`), `R_{k+1}^{(l)}` and `P_{k+1}^{(l)}` span `𝒦_k(A_⋆, R_0^{(l)})` (while lines
  966–975 write `range(R_{k+1}^{(l)}) ⊂ 𝒦_{k+1}(A_⋆, R_0^{(l)})` and `⊄ 𝒦_k(A_⋆, R_0^{(l)})`);
  furthermore line 969 writes `range(R_{k+1}^{(r)}) ⊂ 𝒦_{k+1}(B_⋆, R_0^{(r)})` without the
  transpose on `B_⋆`. In fact, `R_k^{(l)}, P_k^{(l)}` span `𝒦_k(A_⋆, R_0^{(l)})`
  (`colSpace_untruncLeftFactor`) and `R_k^{(r)}, P_k^{(r)}` span `𝒦_k(B_⋆ᵀ, R_0^{(r)})`
  (`colSpace_untruncRightFactor`); `exists_untrunc_krylov_shift_witness` gives a concrete
  strictly accretive 2-term witness at `k = 0` where `colSpace R_1^{(l)} = 𝒦_1 ≠ 𝒦_0`, and
  `exists_untrunc_krylov_right_transpose_witness` gives a concrete strictly accretive 2-term
  witness at `k = 1` where `colSpace R_1^{(r)} = 𝒦_1(B_⋆ᵀ, D) ⊄ 𝒦_1(B_⋆, D)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01276

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Column spaces and generalized multiterm Krylov subspaces `𝒦_k(A_⋆, R_0)` -/

section MultitermKrylov

/-- Column space of horizontal concatenation `[M₁, M₂]` equals `colSpace M₁ ⊔ colSpace M₂`. -/
theorem colSpace_fromCols {m s₁ s₂ : Type*} [Fintype s₁] [Fintype s₂]
    (M₁ : Matrix m s₁ ℝ) (M₂ : Matrix m s₂ ℝ) :
    LinearMap.range (fromCols M₁ M₂).mulVecLin =
      LinearMap.range M₁.mulVecLin ⊔ LinearMap.range M₂.mulVecLin := by
  ext v; simp only [LinearMap.mem_range, Submodule.mem_sup]
  constructor
  · rintro ⟨x, rfl⟩
    refine ⟨M₁ *ᵥ (x ∘ Sum.inl), ⟨x ∘ Sum.inl, rfl⟩,
      M₂ *ᵥ (x ∘ Sum.inr), ⟨x ∘ Sum.inr, rfl⟩, ?_⟩
    ext i
    simp [fromCols, mulVec, dotProduct, Fintype.sum_sum_type]
  · rintro ⟨_, ⟨c₁, rfl⟩, _, ⟨c₂, rfl⟩, rfl⟩
    refine ⟨Sum.elim c₁ c₂, ?_⟩
    ext i
    simp [fromCols, mulVec, dotProduct, Fintype.sum_sum_type]

/-- Reindexing columns along an equivalence preserves `colSpace`. -/
theorem colSpace_submatrix_equiv {m s₁ s₂ : Type*} [Fintype s₁] [Fintype s₂]
    (M : Matrix m s₁ ℝ) (e : s₂ ≃ s₁) :
    LinearMap.range (M.submatrix id e).mulVecLin = LinearMap.range M.mulVecLin := by
  ext v; simp only [LinearMap.mem_range]
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun i ↦ c (e.symm i), ?_⟩
    change M *ᵥ (fun i ↦ c (e.symm i)) = v
    change (M.submatrix id e) *ᵥ c = v at hc
    rw [← hc]; ext r
    change ∑ x : s₁, M r x * c (e.symm x) = ∑ x : s₂, M r (e x) * c x
    rw [← e.sum_comp (fun a ↦ M r a * c (e.symm a))]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [e.symm_apply_apply]
  · rintro ⟨c, hc⟩
    refine ⟨c ∘ e, ?_⟩
    change (M.submatrix id e) *ᵥ (c ∘ e) = v
    change M *ᵥ c = v at hc
    rw [← hc]; ext r
    change ∑ x : s₂, M r (e x) * c (e x) = ∑ x : s₁, M r x * c x
    exact e.sum_comp (fun a ↦ M r a * c a)

/-- `colSpace (M * N) ≤ colSpace M`. -/
theorem colSpace_mul_le {m k n : Type*} [Fintype k] [Fintype n]
    (M : Matrix m k ℝ) (N : Matrix k n ℝ) :
    LinearMap.range (M * N).mulVecLin ≤ LinearMap.range M.mulVecLin := by
  rintro v ⟨c, rfl⟩
  refine ⟨N *ᵥ c, ?_⟩
  change M *ᵥ (N *ᵥ c) = (M * N) *ᵥ c
  exact mulVec_mulVec c M N

/-- `colSpace (A * M) = (colSpace M).map A.mulVecLin`. -/
theorem colSpace_mul_left {m k : Type*} [Fintype m] [Fintype k]
    (A : Matrix m m ℝ) (M : Matrix m k ℝ) :
    LinearMap.range (A * M).mulVecLin = (LinearMap.range M.mulVecLin).map A.mulVecLin := by
  ext v; simp only [LinearMap.mem_range, Submodule.mem_map]
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨M *ᵥ c, ⟨c, rfl⟩, ?_⟩
    change A *ᵥ (M *ᵥ c) = (A * M) *ᵥ c
    exact mulVec_mulVec c A M
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨c, ?_⟩
    change (A * M) *ᵥ c = A *ᵥ (M *ᵥ c)
    exact (mulVec_mulVec c A M).symm

/-- `colSpace (blockRowAction A M) = ⨆ i, (colSpace M).map (A i).mulVecLin`. -/
theorem colSpace_blockRowAction {ι m s : Type*} [Fintype ι] [Fintype m] [Fintype s]
    (A : ι → Matrix m m ℝ) (M : Matrix m s ℝ) :
    LinearMap.range (blockRowAction A M).mulVecLin =
      ⨆ i : ι, (LinearMap.range M.mulVecLin).map (A i).mulVecLin := by
  classical
  have hcol : ∀ i : ι, (LinearMap.range M.mulVecLin).map (A i).mulVecLin ≤
    LinearMap.range (blockRowAction A M).mulVecLin := by
    rintro i _ ⟨_, ⟨c, rfl⟩, rfl⟩
    refine ⟨fun pq ↦ if pq.1 = i then c pq.2 else 0, ?_⟩
    change (blockRowAction A M) *ᵥ (fun pq ↦ if pq.1 = i then c pq.2 else 0) =
      (A i).mulVecLin (M *ᵥ c)
    ext r
    simp only [mulVec, dotProduct, blockRowAction_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]
      exact congr_fun (mulVec_mulVec c (A i) M).symm r
    · intro j _ hji; simp [hji]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  refine le_antisymm ?_ (iSup_le hcol)
  rintro _ ⟨x, rfl⟩
  have hsum : blockRowAction A M *ᵥ x = ∑ i : ι, (A i).mulVecLin (M *ᵥ fun c ↦ x (i, c)) := by
    ext r
    simp only [mulVec, dotProduct, blockRowAction_apply, Fintype.sum_prod_type, Finset.sum_apply,
      mulVecLin_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (∑ c : s, (A i * M) r c * x (i, c)) = (A i *ᵥ (M *ᵥ fun c ↦ x (i, c))) r
    rw [mulVec_mulVec]; rfl
  change (blockRowAction A M) *ᵥ x ∈ _
  rw [hsum]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.mem_iSup_of_mem i ⟨M *ᵥ fun c ↦ x (i, c), ⟨_, rfl⟩, rfl⟩

/-- `colSpace (blockRowTransposeAction B M) = ⨆ i, (colSpace M).map (B i)ᵀ.mulVecLin`. -/
theorem colSpace_blockRowTransposeAction {ι n s : Type*} [Fintype ι] [Fintype n] [Fintype s]
    (B : ι → Matrix n n ℝ) (M : Matrix n s ℝ) :
    LinearMap.range (blockRowTransposeAction B M).mulVecLin =
      ⨆ i : ι, (LinearMap.range M.mulVecLin).map (B i)ᵀ.mulVecLin := by
  have h : blockRowTransposeAction B M = blockRowAction (fun i ↦ (B i)ᵀ) M := by
    ext r ⟨i, c⟩; simp [blockRowTransposeAction_apply, blockRowAction_apply]
  rw [h, colSpace_blockRowAction]

private lemma mul_pinv_mul_eq_self_of_colSpace_le {m n q : Type*}
    [Fintype m] [Fintype n] [Fintype q]
    {U : Matrix m n ℝ} {P : Matrix m q ℝ} (h : LinearMap.range U.mulVecLin ≤
      LinearMap.range P.mulVecLin) :
    P * P.pinv * U = U := by
  classical
  ext i j
  obtain ⟨c, hc⟩ : U *ᵥ Pi.single j 1 ∈ LinearMap.range P.mulVecLin := h ⟨Pi.single j 1, rfl⟩
  let b : EuclideanSpace ℝ m := WithLp.toLp 2 (U *ᵥ Pi.single j 1)
  have hls : P.IsLeastSquaresSol b (WithLp.toLp 2 c) :=
    Matrix.isLeastSquaresSol_of_toEuclideanLin_eq <| WithLp.ofLp_injective 2 <| by
      simpa [b, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hc
  have heq := Matrix.isLeastSquaresSol_iff_toEuclideanLin_eq.mp hls
  have hcol : (P * P.pinv * U) *ᵥ Pi.single j 1 = U *ᵥ Pi.single j 1 := by
    have heq' := congr_arg WithLp.ofLp heq
    have hP : P.mulVec c = (P * P.pinv).mulVec (U *ᵥ Pi.single j 1) := by
      simpa [b, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using heq'
    rw [← mulVec_mulVec, ← hP]
    exact hc
  simpa [mulVec_single] using congr_fun hcol i

/-- Two-sided factor characterization: if `colSpace U ≤ colSpace P_l` and
`colSpace Uᵀ ≤ colSpace P_r`, then `U = P_l * β * P_rᵀ` for `β = P_l.pinv * U * P_r.pinvᵀ`. -/
theorem exists_twoSided_factor_of_colSpace_le {m n q_l q_r : Type*}
    [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    {U : Matrix m n ℝ} {P_l : Matrix m q_l ℝ} {P_r : Matrix n q_r ℝ}
    (hL : LinearMap.range U.mulVecLin ≤
      LinearMap.range P_l.mulVecLin) (hR : LinearMap.range Uᵀ.mulVecLin ≤
        LinearMap.range P_r.mulVecLin) :
    ∃ β : Matrix q_l q_r ℝ, P_l * β * P_rᵀ = U := by
  have h1 : P_l * P_l.pinv * U = U := mul_pinv_mul_eq_self_of_colSpace_le hL
  have h2 : P_r * P_r.pinv * Uᵀ = Uᵀ := mul_pinv_mul_eq_self_of_colSpace_le hR
  have h2t : U * P_r.pinvᵀ * P_rᵀ = U := by
    have ht := congr_arg Matrix.transpose h2
    simpa only [transpose_mul, transpose_transpose, Matrix.mul_assoc] using ht
  refine ⟨P_l.pinv * U * P_r.pinvᵀ, ?_⟩
  calc P_l * (P_l.pinv * U * P_r.pinvᵀ) * P_rᵀ
      = (P_l * P_l.pinv * U) * P_r.pinvᵀ * P_rᵀ := by simp only [Matrix.mul_assoc]
    _ = U := by rw [h1, h2t]

/-- Column index type `(Fin k → ι) × s` for the `k`-th iterated block-row action `A_⋆^k • R₀`. -/
abbrev iterBlockIdx (ι s : Type*) (k : ℕ) : Type _ :=
  (Fin k → ι) × s

/-- Iterated block-row matrix action `A_⋆^k • R₀` defined by `A_⋆^0 • R₀ = R₀` and
`A_⋆^{k+1} • R₀ = A_⋆ • (A_⋆^k • R₀)` (`main_rev.tex` lines 950–952). -/
def iteratedBlockRowAction {ι m s : Type*} [Fintype m] (A : ι → Matrix m m ℝ)
    (R₀ : Matrix m s ℝ) : ∀ k : ℕ, Matrix m (iterBlockIdx ι s k) ℝ
  | 0 => Matrix.of fun r p ↦ R₀ r p.2
  | k + 1 => Matrix.of fun r p ↦
      (A (p.1 0) * iteratedBlockRowAction A R₀ k) r (Fin.tail p.1, p.2)

/-- At `k = 0`, `colSpace (iteratedBlockRowAction A R₀ 0) = colSpace R₀`. -/
theorem colSpace_iteratedBlockRowAction_zero {ι m s : Type*} [Fintype m] [Fintype s]
    (A : ι → Matrix m m ℝ) (R₀ : Matrix m s ℝ) :
    LinearMap.range (iteratedBlockRowAction A R₀ 0).mulVecLin = LinearMap.range R₀.mulVecLin := by
  let e : iterBlockIdx ι s 0 ≃ s :=
    { toFun := fun p ↦ p.2
      invFun := fun j ↦ (Fin.elim0, j)
      left_inv := fun ⟨f, j⟩ ↦ Prod.ext (funext fun i ↦ Fin.elim0 i) rfl
      right_inv := fun _ ↦ rfl }
  change LinearMap.range (R₀.submatrix id e).mulVecLin = LinearMap.range R₀.mulVecLin
  exact colSpace_submatrix_equiv R₀ e

/-- At step `k + 1`, `colSpace (iteratedBlockRowAction A R₀ (k + 1))` equals
`colSpace (blockRowAction A (iteratedBlockRowAction A R₀ k))`. -/
theorem colSpace_iteratedBlockRowAction_succ {ι m s : Type*}
    [Fintype ι] [Fintype m] [Fintype s]
    (A : ι → Matrix m m ℝ) (R₀ : Matrix m s ℝ) (k : ℕ) :
    LinearMap.range (iteratedBlockRowAction A R₀ (k + 1)).mulVecLin =
      LinearMap.range (blockRowAction A (iteratedBlockRowAction A R₀ k)).mulVecLin := by
  let e : iterBlockIdx ι s (k + 1) ≃ ι × iterBlockIdx ι s k :=
    { toFun := fun p ↦ (p.1 0, (Fin.tail p.1, p.2))
      invFun := fun q ↦ (Fin.cons q.1 q.2.1, q.2.2)
      left_inv := fun ⟨f, j⟩ ↦ Prod.ext (Fin.cons_self_tail f) rfl
      right_inv := fun ⟨i, ⟨g, j⟩⟩ ↦ by
        simp only [Fin.cons_zero, Fin.tail_cons] }
  have hsub : iteratedBlockRowAction A R₀ (k + 1) =
      (blockRowAction A (iteratedBlockRowAction A R₀ k)).submatrix id e := by
    ext r p; simp [iteratedBlockRowAction, blockRowAction_apply, e]
  rw [hsub]
  exact colSpace_submatrix_equiv _ e

/-- Block Krylov matrix `[R₀, A_⋆ • R₀, …, A_⋆^k • R₀]` (`main_rev.tex` line 954). -/
def multitermKrylovMatrix {ι m s : Type*} [Fintype m]
    (A : ι → Matrix m m ℝ) (R₀ : Matrix m s ℝ) (k : ℕ) :
    Matrix m (Σ j : Fin (k + 1), iterBlockIdx ι s j) ℝ :=
  Matrix.of fun r p ↦ iteratedBlockRowAction A R₀ p.1 r p.2

/-- Generalized multiterm Krylov subspace `𝒦_k(A_⋆, R₀) = range([R₀, A_⋆ • R₀, …, A_⋆^k • R₀])`
(`main_rev.tex` line 954). -/
def multitermKrylovSubspace {ι m s : Type*} [Fintype ι] [Fintype m] [Fintype s]
    (A : ι → Matrix m m ℝ) (R₀ : Matrix m s ℝ) (k : ℕ) : Submodule ℝ (m → ℝ) :=
  LinearMap.range (multitermKrylovMatrix A R₀ k).mulVecLin

theorem multitermKrylovSubspace_eq_iSup {ι m s : Type*} [Fintype ι] [Fintype m] [Fintype s]
    (A : ι → Matrix m m ℝ) (R₀ : Matrix m s ℝ) (k : ℕ) :
    multitermKrylovSubspace A R₀ k =
      ⨆ j : Fin (k + 1), LinearMap.range (iteratedBlockRowAction A R₀ j).mulVecLin := by
  classical
  have hle : ∀ j : Fin (k + 1),
      LinearMap.range (iteratedBlockRowAction A R₀ j).mulVecLin ≤
        multitermKrylovSubspace A R₀ k := by
    rintro j _ ⟨c, rfl⟩
    refine ⟨fun p ↦ if h : p.1 = j then c (h ▸ p.2) else 0, ?_⟩
    change multitermKrylovMatrix A R₀ k *ᵥ (fun p ↦ if h : p.1 = j then c (h ▸ p.2) else 0) =
      iteratedBlockRowAction A R₀ j *ᵥ c
    ext r
    simp only [mulVec, dotProduct, multitermKrylovMatrix, Matrix.of_apply, Fintype.sum_sigma]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceDIte]
    · intro j' _ hne; simp [hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  refine le_antisymm ?_ (iSup_le hle)
  rw [multitermKrylovSubspace]
  rintro _ ⟨x, rfl⟩
  have hsum : multitermKrylovMatrix A R₀ k *ᵥ x =
      ∑ j : Fin (k + 1), iteratedBlockRowAction A R₀ j *ᵥ (fun p ↦ x ⟨j, p⟩) := by
    ext r
    simp only [mulVec, dotProduct, multitermKrylovMatrix, Matrix.of_apply, Fintype.sum_sigma,
      Finset.sum_apply]
  change multitermKrylovMatrix A R₀ k *ᵥ x ∈ _
  rw [hsum]
  exact Submodule.sum_mem _ fun j _ ↦
    Submodule.mem_iSup_of_mem j ⟨fun p ↦ x ⟨j, p⟩, rfl⟩

@[simp]
theorem multitermKrylovSubspace_zero {ι m s : Type*} [Fintype ι] [Fintype m] [Fintype s]
    (A : ι → Matrix m m ℝ) (R₀ : Matrix m s ℝ) :
    multitermKrylovSubspace A R₀ 0 = LinearMap.range R₀.mulVecLin := by
  rw [multitermKrylovSubspace_eq_iSup]
  have hcol0 : ∀ (n : ℕ), n = 0 →
      LinearMap.range (iteratedBlockRowAction A R₀ n).mulVecLin = LinearMap.range R₀.mulVecLin := by
    rintro _ rfl
    refine le_antisymm ?_ ?_
    · rintro v ⟨c, hc⟩
      change (iteratedBlockRowAction A R₀ 0) *ᵥ c = v at hc
      refine ⟨fun x ↦ c (Fin.elim0, x), ?_⟩
      change R₀ *ᵥ (fun x ↦ c (Fin.elim0, x)) = v
      rw [← hc]; ext r
      simp only [mulVec, dotProduct, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      symm
      rw [Finset.sum_eq_single Fin.elim0]
      · simp only [iteratedBlockRowAction, Matrix.of_apply]
      · intro f _ hf; exact absurd (funext fun i ↦ Fin.elim0 i) hf
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · rintro v ⟨c, rfl⟩
      refine ⟨fun p ↦ c p.2, ?_⟩
      change iteratedBlockRowAction A R₀ 0 *ᵥ (fun p ↦ c p.2) = R₀ *ᵥ c
      ext r
      simp only [mulVec, dotProduct, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [Finset.sum_eq_single Fin.elim0]
      · simp only [iteratedBlockRowAction, Matrix.of_apply]
      · intro f _ hf; exact absurd (funext fun i ↦ Fin.elim0 i) hf
      · intro hm; exact absurd (Finset.mem_univ _) hm
  refine le_antisymm (iSup_le fun j ↦ (hcol0 (j : ℕ) (Fin.eq_zero j ▸ rfl)).le) ?_
  exact le_trans (hcol0 ((0 : Fin 1) : ℕ) rfl).symm.le
    (le_iSup (fun t : Fin 1 ↦ LinearMap.range (iteratedBlockRowAction A R₀ (t : ℕ)).mulVecLin) 0)

/-- Inductive recurrence `𝒦_{k+1}(A_⋆, R₀) = 𝒦_k(A_⋆, R₀) ⊔ ⨆ i, A_i(𝒦_k(A_⋆, R₀))`. -/
theorem multitermKrylovSubspace_succ {ι m s : Type*} [Fintype ι] [Fintype m] [Fintype s]
    (A : ι → Matrix m m ℝ) (R₀ : Matrix m s ℝ) (k : ℕ) :
    multitermKrylovSubspace A R₀ (k + 1) =
      multitermKrylovSubspace A R₀ k ⊔
        ⨆ i : ι, (multitermKrylovSubspace A R₀ k).map (A i).mulVecLin := by
  rw [multitermKrylovSubspace_eq_iSup, multitermKrylovSubspace_eq_iSup]
  have hiter : ∀ j : ℕ,
      LinearMap.range (iteratedBlockRowAction A R₀ (j + 1)).mulVecLin =
        ⨆ i : ι, (LinearMap.range (iteratedBlockRowAction A R₀ j).mulVecLin).map (A i).mulVecLin :=
          fun j ↦ by
    rw [colSpace_iteratedBlockRowAction_succ, colSpace_blockRowAction]
  refine le_antisymm ?_ ?_
  · refine iSup_le fun j ↦ ?_
    rcases Fin.eq_zero_or_eq_succ j with rfl | ⟨j', rfl⟩
    · exact le_sup_of_le_left
        (le_iSup (fun t : Fin (k +
          1) ↦ LinearMap.range (iteratedBlockRowAction A R₀ (t : ℕ)).mulVecLin) 0)
    · rw [Fin.val_succ, hiter (j' : ℕ)]
      exact le_sup_of_le_right (iSup_mono fun i ↦ Submodule.map_mono
        (le_iSup (fun t : Fin (k +
          1) ↦ LinearMap.range (iteratedBlockRowAction A R₀ (t : ℕ)).mulVecLin) j'))
  · refine sup_le ?_ ?_
    · refine iSup_le fun j ↦ le_iSup (fun t : Fin (k + 2) ↦
        LinearMap.range (iteratedBlockRowAction A R₀ (t : ℕ)).mulVecLin) (Fin.castSucc j)
    · refine iSup_le fun i ↦ Submodule.map_le_iff_le_comap.mpr (iSup_le fun j ↦ ?_)
      rw [← Submodule.map_le_iff_le_comap]
      have hmem : ⨆ t : ι, (LinearMap.range (iteratedBlockRowAction A R₀ (j : ℕ)).mulVecLin).map
          (A t).mulVecLin ≤
          ⨆ t : Fin (k + 2), LinearMap.range (iteratedBlockRowAction A R₀ (t : ℕ)).mulVecLin := by
        rw [← hiter (j : ℕ)]
        exact le_iSup (fun t : Fin (k +
          2) ↦ LinearMap.range (iteratedBlockRowAction A R₀ (t : ℕ)).mulVecLin)
          j.succ
      exact (le_iSup (fun t : ι ↦ (LinearMap.range
        (iteratedBlockRowAction A R₀ (j : ℕ)).mulVecLin).map (A t).mulVecLin) i).trans hmem

/-- Nestedness `𝒦_k(A_⋆, R₀) ≤ 𝒦_{k'}(A_⋆, R₀)` for `k ≤ k'` (`main_rev.tex` lines 955–956). -/
theorem multitermKrylovSubspace_mono {ι m s : Type*} [Fintype ι] [Fintype m] [Fintype s]
    (A : ι → Matrix m m ℝ) (R₀ : Matrix m s ℝ) {k k' : ℕ} (hkk : k ≤ k') :
    multitermKrylovSubspace A R₀ k ≤ multitermKrylovSubspace A R₀ k' := by
  induction hkk with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans ((multitermKrylovSubspace_succ A R₀ _).symm ▸ le_sup_left)

/-- For `p = 1` (`ι = Unit`) and a single column `R₀ : Matrix m (Fin 1) ℝ`,
`𝒦_k([A₁], R₀)` coincides with the span of the first `k + 1` iterates
`A₁^j • col₀ R₀` (`0 ≤ j < k + 1`). -/
theorem multitermKrylovSubspace_p_eq_one_eq_span {m : Type*} [Fintype m]
    (A₁ : Matrix m m ℝ) (R₀ : Matrix m (Fin 1) ℝ) (k : ℕ) :
    multitermKrylovSubspace (fun _ : Unit ↦ A₁) R₀ k =
      Submodule.span ℝ
        ((fun j : ℕ ↦ ((A₁.mulVecLin : Module.End ℝ (m → ℝ)) ^ j) (fun i : m ↦ R₀ i 0)) ''
          Set.Iio (k + 1)) := by
  let f : Module.End ℝ (m → ℝ) := A₁.mulVecLin
  let v : m → ℝ := fun i : m ↦ R₀ i 0
  induction k with
  | zero =>
    rw [multitermKrylovSubspace_zero, Matrix.range_mulVecLin]
    congr 1
    ext w
    rw [Set.mem_range, Unique.exists_iff, Fin.default_eq_zero]
    have hcol : R₀.col 0 = fun i ↦ R₀ i 0 := rfl
    refine ⟨fun h ↦ ⟨0, Nat.zero_lt_one, ?_⟩, fun ⟨x, hx, h⟩ ↦ ?_⟩
    · simpa [pow_zero] using hcol ▸ h
    · obtain rfl : x = 0 := Nat.lt_one_iff.mp (Nat.zero_add 1 ▸ hx)
      exact hcol.symm ▸ (by simpa [pow_zero] using h)
  | succ k ih =>
    rw [multitermKrylovSubspace_succ, ih, iSup_unique]
    refine le_antisymm (sup_le (Submodule.span_mono ?_) ?_) (Submodule.span_le.mpr ?_)
    · exact Set.image_mono (Set.Iio_subset_Iio (Nat.le_succ _))
    · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
      rintro _ ⟨j, hj, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_comap]
      change (f * (f ^ j)) v ∈ _
      rw [← pow_succ']
      exact Submodule.subset_span ⟨j + 1, Nat.succ_lt_succ hj, rfl⟩
    · rintro _ ⟨j, hj, rfl⟩
      rcases eq_or_ne j 0 with rfl | hj0
      · exact Submodule.mem_sup_left (Submodule.subset_span ⟨0, Nat.zero_lt_succ k, rfl⟩)
      · obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        dsimp only
        rw [pow_succ']
        exact Submodule.mem_sup_right
          ⟨(f ^ j') v, Submodule.subset_span ⟨j', Nat.lt_of_succ_lt_succ hj, rfl⟩, rfl⟩

/-- For `p = 1` (`ι = Unit`) and a single column `R₀ : Matrix m (Fin 1) ℝ`,
`𝒦_k([A₁], R₀)` coincides with the image of `Polynomial.degreeLT ℝ (k + 1)` under
`Module.End.krylovEval A₁.mulVecLin (col₀ R₀)`. -/
theorem multitermKrylovSubspace_p_eq_one_eq_krylovSubspace {m : Type*} [Fintype m]
    (A₁ : Matrix m m ℝ) (R₀ : Matrix m (Fin 1) ℝ) (k : ℕ) :
    multitermKrylovSubspace (fun _ : Unit ↦ A₁) R₀ k =
      (Polynomial.degreeLT ℝ (k + 1)).map
        (Module.End.krylovEval (A₁.mulVecLin : Module.End ℝ (m → ℝ)) (fun i : m ↦ R₀ i 0)) := by
  classical
  rw [multitermKrylovSubspace_p_eq_one_eq_span, Polynomial.degreeLT_eq_span_X_pow,
    Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_Iio, Finset.mem_coe, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨Polynomial.X ^ j, ⟨j, hj, rfl⟩,
      Module.End.krylovEval_X_pow (A₁.mulVecLin : Module.End ℝ (m → ℝ)) (fun i ↦ R₀ i 0) j⟩
  · rintro ⟨p, ⟨j, hj, rfl⟩, rfl⟩
    exact ⟨j, hj,
      (Module.End.krylovEval_X_pow (A₁.mulVecLin : Module.End ℝ (m → ℝ))
        (fun i ↦ R₀ i 0) j).symm⟩

end MultitermKrylov

/-! ### 2. Untruncated `SS-MR` and `SS-GCR(1)` factor spans and Petrov-Galerkin projection -/

section UntruncatedIterates

/-- Uncompressed low-rank iterate factors `(X_k, R_k^{(l)} ρ_k (R_k^{(r)})ᵀ,
P_k^{(l)} γ_k (P_k^{(r)})ᵀ)` for untruncated `SS-MR` and `SS-GCR(1)`. -/
structure UntruncState (m n : Type*) where
  /-- Current iterate `X_k`. -/
  X : Matrix m n ℝ
  /-- Left residual factor column count. -/
  r_l : ℕ
  /-- Right residual factor column count. -/
  r_r : ℕ
  /-- Left residual factor `R_k^{(l)}`. -/
  R_l : Matrix m (Fin r_l) ℝ
  /-- Core residual matrix `ρ_k`. -/
  ρ : Matrix (Fin r_l) (Fin r_r) ℝ
  /-- Right residual factor `R_k^{(r)}`. -/
  R_r : Matrix n (Fin r_r) ℝ
  /-- Left search direction factor column count. -/
  p_l : ℕ
  /-- Right search direction factor column count. -/
  p_r : ℕ
  /-- Left search direction factor `P_k^{(l)}`. -/
  P_l : Matrix m (Fin p_l) ℝ
  /-- Core search direction matrix `γ_k`. -/
  γ : Matrix (Fin p_l) (Fin p_r) ℝ
  /-- Right search direction factor `P_k^{(r)}`. -/
  P_r : Matrix n (Fin p_r) ℝ

/-- Dense residual matrix `R_k^{(l)} * ρ_k * (R_k^{(r)})ᵀ`. -/
def UntruncState.R_eval {m n : Type*} (st : UntruncState m n) : Matrix m n ℝ :=
  st.R_l * st.ρ * st.R_rᵀ

/-- Dense search direction matrix `P_k^{(l)} * γ_k * (P_k^{(r)})ᵀ`. -/
def UntruncState.P_eval {m n : Type*} (st : UntruncState m n) : Matrix m n ℝ :=
  st.P_l * st.γ * st.P_rᵀ

private def blockRowFin {p r : ℕ} {m : Type*} [Fintype m]
    (A : Fin p → Matrix m m ℝ) (R : Matrix m (Fin r) ℝ) : Matrix m (Fin (p * r)) ℝ :=
  (blockRowAction A R).submatrix id finProdFinEquiv.symm

private lemma colSpace_blockRowFin {p r : ℕ} {m : Type*} [Fintype m]
    (A : Fin p → Matrix m m ℝ) (R : Matrix m (Fin r) ℝ) :
    LinearMap.range (blockRowFin A R).mulVecLin =
      ⨆ i : Fin p, (LinearMap.range R.mulVecLin).map (A i).mulVecLin := by
  rw [blockRowFin, colSpace_submatrix_equiv, colSpace_blockRowAction]

/-- One uncompressed step of `SS-GCR(1)` (`useBeta = true`) or `SS-MR` (`useBeta = false`),
expanding `R_{k+1}^{(l)} = [R_k^{(l)}, A_⋆ • P_k^{(l)}]` and `P_{k+1}^{(l)} = [R_{k+1}^{(l)},
P_k^{(l)}]` without rank truncation. -/
def untruncStep {p : ℕ} {m n : Type*} [Fintype m] [Fintype n] (useBeta : Bool)
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ) (st : UntruncState m n) :
    UntruncState m n :=
  let α_k := solveProjectedAlpha A B st.R_eval st.P_l st.P_r
  let X_next := lowRankUpdate st.X st.P_l α_k st.P_r
  let R_next_l : Matrix m (Fin (st.r_l + p * st.p_l)) ℝ :=
    (fromCols st.R_l (blockRowFin A st.P_l)).submatrix id finSumFinEquiv.symm
  let R_next_r : Matrix n (Fin (st.r_r + p * st.p_r)) ℝ :=
    (fromCols st.R_r (blockRowFin (fun i ↦ (B i)ᵀ) st.P_r)).submatrix id finSumFinEquiv.symm
  let negIα : Matrix (Fin (p * st.p_l)) (Fin (p * st.p_r)) ℝ :=
    (-((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ α_k)).submatrix
      finProdFinEquiv.symm finProdFinEquiv.symm
  let ρ_next := (fromBlocks st.ρ 0 0 negIα).submatrix finSumFinEquiv.symm finSumFinEquiv.symm
  match useBeta with
  | true =>
    let R_next_eval := R_next_l * ρ_next * R_next_rᵀ
    let β_k := solveProjectedBeta A B R_next_eval st.P_l st.P_r
    let P_next_l := (fromCols R_next_l st.P_l).submatrix id finSumFinEquiv.symm
    let P_next_r := (fromCols R_next_r st.P_r).submatrix id finSumFinEquiv.symm
    let γ_next := (fromBlocks ρ_next 0 0 β_k).submatrix
      finSumFinEquiv.symm finSumFinEquiv.symm
    ⟨X_next, _, _, R_next_l, ρ_next, R_next_r, _, _, P_next_l, γ_next, P_next_r⟩
  | false =>
    ⟨X_next, _, _, R_next_l, ρ_next, R_next_r, _, _, R_next_l, ρ_next, R_next_r⟩

/-- Uncompressed iterate sequence initialized from `R₀ = R₀_l * ρ₀ * R₀_rᵀ = C * Dᵀ - L(X₀)`. -/
def untruncIterates {p q_l q_r : ℕ} {m n : Type*} [Fintype m] [Fintype n] (useBeta : Bool)
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (X₀ : Matrix m n ℝ) (R₀_l : Matrix m (Fin q_l) ℝ)
    (ρ₀ : Matrix (Fin q_l) (Fin q_r) ℝ) (R₀_r : Matrix n (Fin q_r) ℝ) :
    ℕ → UntruncState m n
  | 0 => ⟨X₀, q_l, q_r, R₀_l, ρ₀, R₀_r, q_l, q_r, R₀_l, ρ₀, R₀_r⟩
  | k + 1 => untruncStep useBeta A B (untruncIterates useBeta A B X₀ R₀_l ρ₀ R₀_r k)

/-- Left residual factor `R_k^{(l)}` of the uncompressed iterate at step `k`. -/
def untruncLeftFactor {p q_l q_r : ℕ} {m n : Type*} [Fintype m] [Fintype n] (useBeta : Bool)
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (X₀ : Matrix m n ℝ) (R₀_l : Matrix m (Fin q_l) ℝ)
    (ρ₀ : Matrix (Fin q_l) (Fin q_r) ℝ) (R₀_r : Matrix n (Fin q_r) ℝ) (k : ℕ) :
    Matrix m (Fin (untruncIterates useBeta A B X₀ R₀_l ρ₀ R₀_r k).r_l) ℝ :=
  (untruncIterates useBeta A B X₀ R₀_l ρ₀ R₀_r k).R_l

/-- Right residual factor `R_k^{(r)}` of the uncompressed iterate at step `k`. -/
def untruncRightFactor {p q_l q_r : ℕ} {m n : Type*} [Fintype m] [Fintype n] (useBeta : Bool)
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (X₀ : Matrix m n ℝ) (R₀_l : Matrix m (Fin q_l) ℝ)
    (ρ₀ : Matrix (Fin q_l) (Fin q_r) ℝ) (R₀_r : Matrix n (Fin q_r) ℝ) (k : ℕ) :
    Matrix n (Fin (untruncIterates useBeta A B X₀ R₀_l ρ₀ R₀_r k).r_r) ℝ :=
  (untruncIterates useBeta A B X₀ R₀_l ρ₀ R₀_r k).R_r

private lemma blockRowFin_mul_one_kron {p a b : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (P_l : Matrix m (Fin a) ℝ) (P_r : Matrix n (Fin b) ℝ) (α : Matrix (Fin a) (Fin b) ℝ) :
    blockRowFin A P_l *
        ((-((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ α)).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm) *
        (blockRowFin (fun i ↦ (B i)ᵀ) P_r)ᵀ =
      -(multitermSylvesterMap A B (P_l * α * P_rᵀ)) := by
  dsimp only [blockRowFin]
  rw [transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    submatrix_id_id]
  ext u v
  rw [Matrix.neg_apply, multitermSylvesterMap_apply, Matrix.sum_apply]
  rw [Matrix.mul_neg, Matrix.neg_mul, Matrix.neg_apply]
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hcol : ∀ (x : Fin p × Fin b),
      (blockRowAction A P_l * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ α)) u x =
        (A x.1 * P_l * α) u x.2 := fun ⟨j, c⟩ ↦ by
    simp only [Matrix.mul_apply, blockRowAction_apply, kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single j]
    · simp only [↓reduceIte, one_mul, ← Matrix.mul_apply]
    · intro i' _ hi'; simp [hi']
    · intro hj; exact absurd (Finset.mem_univ j) hj
  have hM₃ : ∀ (i : Fin p) (y : Fin b),
      (blockRowAction (fun k ↦ (B k)ᵀ) P_r)ᵀ (i, y) v = (P_rᵀ * B i) y v := fun i y ↦ by
    rw [transpose_apply, blockRowAction_apply, ← transpose_apply ((B i)ᵀ * P_r) y v,
      transpose_mul, transpose_transpose]
  change ∑ y : Fin b,
      (blockRowAction A P_l * ((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ α)) u (i, y) *
        (blockRowAction (fun k ↦ (B k)ᵀ) P_r)ᵀ (i, y) v =
    (A i * (P_l * α * P_rᵀ) * B i) u v
  simp_rw [hcol, hM₃]
  rw [← Matrix.mul_apply]
  simp only [Matrix.mul_assoc]

private lemma untruncStep_residual_eval {p : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (useBeta : Bool) (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (st : UntruncState m n) :
    (untruncStep useBeta A B st).R_eval =
      st.R_eval - multitermSylvesterMap A B
        (st.P_l * solveProjectedAlpha A B st.R_eval st.P_l st.P_r * st.P_rᵀ) := by
  let α := solveProjectedAlpha A B st.R_eval st.P_l st.P_r
  have heq :
      ((fromCols st.R_l (blockRowFin A st.P_l)).submatrix id finSumFinEquiv.symm) *
        ((fromBlocks st.ρ 0 0 ((-((1 : Matrix (Fin p) (Fin p) ℝ) ⊗ₖ α)).submatrix
          finProdFinEquiv.symm finProdFinEquiv.symm)).submatrix
          finSumFinEquiv.symm finSumFinEquiv.symm) *
        ((fromCols st.R_r (blockRowFin (fun i ↦ (B i)ᵀ) st.P_r)).submatrix
          id finSumFinEquiv.symm)ᵀ =
      st.R_eval - multitermSylvesterMap A B (st.P_l * α * st.P_rᵀ) := by
    rw [transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
      submatrix_id_id, factoredLowRankUpdate_eq, blockRowFin_mul_one_kron, ← sub_eq_add_neg]
    rfl
  cases useBeta
  · exact heq
  · exact heq

/-- Invariants of `untruncIterates`: exact residual tracking `R_k = C Dᵀ - L(X_k)` and
`SS-MR` search direction coincidence `P_k = R_k` when `useBeta = false`. -/
theorem untruncIterates_invariants {p q q_l q_r : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (useBeta : Bool) (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ) (X₀ : Matrix m n ℝ)
    (R₀_l : Matrix m (Fin q_l) ℝ) (ρ₀ : Matrix (Fin q_l) (Fin q_r) ℝ)
    (R₀_r : Matrix n (Fin q_r) ℝ) (hR₀ : R₀_l * ρ₀ * R₀_rᵀ = matrixResidual A B C D X₀)
    (k : ℕ) :
    let st := untruncIterates useBeta A B X₀ R₀_l ρ₀ R₀_r k
    st.R_eval = matrixResidual A B C D st.X ∧
      (useBeta = false → st.P_eval = st.R_eval) := by
  induction k with
  | zero => exact ⟨hR₀, fun _ ↦ rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihR, _⟩
    set st := untruncIterates useBeta A B X₀ R₀_l ρ₀ R₀_r k
    have hX : (untruncStep useBeta A B st).X =
        lowRankUpdate st.X st.P_l (solveProjectedAlpha A B st.R_eval st.P_l st.P_r)
          st.P_r := by cases useBeta <;> rfl
    refine ⟨?_, fun hb ↦ ?_⟩
    · rw [untruncIterates, untruncStep_residual_eval, hX, matrixResidual_lowRankUpdate]
      dsimp only [st] at ihR ⊢
      rw [← ihR]
    · subst hb; rfl

private lemma colSpace_untruncStep_false {p : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ) (st : UntruncState m n) :
    LinearMap.range (untruncStep false A B st).R_l.mulVecLin =
        LinearMap.range st.R_l.mulVecLin ⊔ ⨆ i : Fin p,
          (LinearMap.range st.P_l.mulVecLin).map (A i).mulVecLin ∧
      LinearMap.range (untruncStep false A B st).P_l.mulVecLin =
        LinearMap.range st.R_l.mulVecLin ⊔ ⨆ i : Fin p,
          (LinearMap.range st.P_l.mulVecLin).map (A i).mulVecLin ∧
      LinearMap.range (untruncStep false A B st).R_r.mulVecLin =
        LinearMap.range st.R_r.mulVecLin ⊔ ⨆ i : Fin p,
          (LinearMap.range st.P_r.mulVecLin).map (B i)ᵀ.mulVecLin ∧
      LinearMap.range (untruncStep false A B st).P_r.mulVecLin =
        LinearMap.range st.R_r.mulVecLin ⊔ ⨆ i : Fin p,
          (LinearMap.range st.P_r.mulVecLin).map (B i)ᵀ.mulVecLin := by
  dsimp only [untruncStep]
  have hRl : LinearMap.range ((fromCols st.R_l (blockRowFin A st.P_l)).submatrix id
      finSumFinEquiv.symm).mulVecLin =
      LinearMap.range st.R_l.mulVecLin ⊔
        ⨆ i : Fin p, (LinearMap.range st.P_l.mulVecLin).map (A i).mulVecLin := by
    rw [colSpace_submatrix_equiv, colSpace_fromCols, colSpace_blockRowFin]
  have hRr : LinearMap.range ((fromCols st.R_r (blockRowFin (fun i ↦ (B i)ᵀ) st.P_r)).submatrix id
      finSumFinEquiv.symm).mulVecLin =
      LinearMap.range st.R_r.mulVecLin ⊔
        ⨆ i : Fin p, (LinearMap.range st.P_r.mulVecLin).map (B i)ᵀ.mulVecLin := by
    rw [colSpace_submatrix_equiv, colSpace_fromCols, colSpace_blockRowFin]
  exact ⟨hRl, hRl, hRr, hRr⟩

private lemma colSpace_untruncStep_true {p : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ) (st : UntruncState m n) :
    LinearMap.range (untruncStep true A B st).R_l.mulVecLin =
        LinearMap.range st.R_l.mulVecLin ⊔
          ⨆ i : Fin p, (LinearMap.range st.P_l.mulVecLin).map (A i).mulVecLin ∧
      LinearMap.range (untruncStep true A B st).P_l.mulVecLin =
        (LinearMap.range st.R_l.mulVecLin ⊔
            ⨆ i : Fin p, (LinearMap.range st.P_l.mulVecLin).map (A i).mulVecLin) ⊔
          LinearMap.range st.P_l.mulVecLin ∧
      LinearMap.range (untruncStep true A B st).R_r.mulVecLin =
        LinearMap.range st.R_r.mulVecLin ⊔
          ⨆ i : Fin p, (LinearMap.range st.P_r.mulVecLin).map (B i)ᵀ.mulVecLin ∧
      LinearMap.range (untruncStep true A B st).P_r.mulVecLin =
        (LinearMap.range st.R_r.mulVecLin ⊔
            ⨆ i : Fin p, (LinearMap.range st.P_r.mulVecLin).map (B i)ᵀ.mulVecLin) ⊔
          LinearMap.range st.P_r.mulVecLin := by
  dsimp only [untruncStep]
  have hRl : LinearMap.range ((fromCols st.R_l (blockRowFin A st.P_l)).submatrix id
      finSumFinEquiv.symm).mulVecLin =
      LinearMap.range st.R_l.mulVecLin ⊔
        ⨆ i : Fin p, (LinearMap.range st.P_l.mulVecLin).map (A i).mulVecLin := by
    rw [colSpace_submatrix_equiv, colSpace_fromCols, colSpace_blockRowFin]
  have hRr : LinearMap.range ((fromCols st.R_r (blockRowFin (fun i ↦ (B i)ᵀ) st.P_r)).submatrix id
      finSumFinEquiv.symm).mulVecLin =
      LinearMap.range st.R_r.mulVecLin ⊔
        ⨆ i : Fin p, (LinearMap.range st.P_r.mulVecLin).map (B i)ᵀ.mulVecLin := by
    rw [colSpace_submatrix_equiv, colSpace_fromCols, colSpace_blockRowFin]
  have hPl :
      LinearMap.range ((fromCols ((fromCols st.R_l (blockRowFin A st.P_l)).submatrix id
        finSumFinEquiv.symm) st.P_l).submatrix id finSumFinEquiv.symm).mulVecLin =
      (LinearMap.range st.R_l.mulVecLin ⊔
          ⨆ i : Fin p, (LinearMap.range st.P_l.mulVecLin).map (A i).mulVecLin) ⊔
        LinearMap.range st.P_l.mulVecLin := by
    rw [colSpace_submatrix_equiv, colSpace_fromCols, hRl]
  have hPr :
      LinearMap.range ((fromCols ((fromCols st.R_r
        (blockRowFin (fun i ↦ (B i)ᵀ) st.P_r)).submatrix id
        finSumFinEquiv.symm) st.P_r).submatrix id finSumFinEquiv.symm).mulVecLin =
      (LinearMap.range st.R_r.mulVecLin ⊔
          ⨆ i : Fin p, (LinearMap.range st.P_r.mulVecLin).map (B i)ᵀ.mulVecLin) ⊔
        LinearMap.range st.P_r.mulVecLin := by
    rw [colSpace_submatrix_equiv, colSpace_fromCols, hRr]
  exact ⟨hRl, hPl, hRr, hPr⟩

/-- Exact generalized multiterm Krylov span equality: for BOTH `SS-MR` and `SS-GCR(1)` at every
iteration index `k`, the left factors `R_k^{(l)}` and `P_k^{(l)}` span `𝒦_k(A_⋆, R₀^{(l)})`, and
the right factors `R_k^{(r)}` and `P_k^{(r)}` span `𝒦_k(B_⋆ᵀ, R₀^{(r)})`. -/
theorem colSpace_untruncFactors {p q_l q_r : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (useBeta : Bool) (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (X₀ : Matrix m n ℝ) (R₀_l : Matrix m (Fin q_l) ℝ)
    (ρ₀ : Matrix (Fin q_l) (Fin q_r) ℝ) (R₀_r : Matrix n (Fin q_r) ℝ) (k : ℕ) :
    let st := untruncIterates useBeta A B X₀ R₀_l ρ₀ R₀_r k
    LinearMap.range st.R_l.mulVecLin = multitermKrylovSubspace A R₀_l k ∧
      LinearMap.range st.P_l.mulVecLin = multitermKrylovSubspace A R₀_l k ∧
      LinearMap.range st.R_r.mulVecLin = multitermKrylovSubspace (fun i ↦ (B i)ᵀ) R₀_r k ∧
      LinearMap.range st.P_r.mulVecLin = multitermKrylovSubspace (fun i ↦ (B i)ᵀ) R₀_r k := by
  induction k with
  | zero =>
    dsimp only [untruncIterates]
    simp only [multitermKrylovSubspace_zero]
    exact ⟨rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    rcases ih with ⟨ihRl, ihPl, ihRr, ihPr⟩
    cases useBeta
    · obtain ⟨hRl, hPl, hRr, hPr⟩ :=
        colSpace_untruncStep_false A B (untruncIterates false A B X₀ R₀_l ρ₀ R₀_r k)
      change _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _
      rw [untruncIterates, hRl, hPl, hRr, hPr, ihRl, ihPl, ihRr, ihPr,
        ← multitermKrylovSubspace_succ, ← multitermKrylovSubspace_succ]
      exact ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨hRl, hPl, hRr, hPr⟩ :=
        colSpace_untruncStep_true A B (untruncIterates true A B X₀ R₀_l ρ₀ R₀_r k)
      change _ = _ ∧ _ = _ ∧ _ = _ ∧ _ = _
      rw [untruncIterates, hRl, hPl, hRr, hPr, ihRl, ihPl, ihRr, ihPr,
        ← multitermKrylovSubspace_succ, ← multitermKrylovSubspace_succ,
        sup_eq_left.mpr (multitermKrylovSubspace_mono A R₀_l (Nat.le_succ k)),
        sup_eq_left.mpr (multitermKrylovSubspace_mono (fun i ↦ (B i)ᵀ) R₀_r (Nat.le_succ k))]
      exact ⟨rfl, rfl, rfl, rfl⟩

/-- Left residual factor `untruncLeftFactor` at step `k` spans `𝒦_k(A_⋆, R₀^{(l)})`. -/
theorem colSpace_untruncLeftFactor {p q_l q_r : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (useBeta : Bool) (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (X₀ : Matrix m n ℝ) (R₀_l : Matrix m (Fin q_l) ℝ)
    (ρ₀ : Matrix (Fin q_l) (Fin q_r) ℝ) (R₀_r : Matrix n (Fin q_r) ℝ) (k : ℕ) :
    LinearMap.range (untruncLeftFactor useBeta A B X₀ R₀_l ρ₀ R₀_r k).mulVecLin =
      multitermKrylovSubspace A R₀_l k :=
  (colSpace_untruncFactors useBeta A B X₀ R₀_l ρ₀ R₀_r k).1

/-- Right residual factor `untruncRightFactor` at step `k` spans `𝒦_k(B_⋆ᵀ, R₀^{(r)})`. -/
theorem colSpace_untruncRightFactor {p q_l q_r : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (useBeta : Bool) (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (X₀ : Matrix m n ℝ) (R₀_l : Matrix m (Fin q_l) ℝ)
    (ρ₀ : Matrix (Fin q_l) (Fin q_r) ℝ) (R₀_r : Matrix n (Fin q_r) ℝ) (k : ℕ) :
    LinearMap.range (untruncRightFactor useBeta A B X₀ R₀_l ρ₀ R₀_r k).mulVecLin =
      multitermKrylovSubspace (fun i ↦ (B i)ᵀ) R₀_r k :=
  (colSpace_untruncFactors useBeta A B X₀ R₀_l ρ₀ R₀_r k).2.2.1

/-- Matrix Petrov-Galerkin characterization (`main_rev.tex` lines 962–963): whenever
`colSpace P_l = 𝒦_k(A_⋆, R₀_l)` and `colSpace P_r = 𝒦_k(B_⋆ᵀ, R₀_r)`, solving
`projectedNormalOp A B P_l P_r α_k = projectedAlphaRHS A B R_k P_l P_r` is equivalent to
minimizing `‖R_k - L(U)‖_F^2` and enforcing Frobenius orthogonality `⟪R_{k+1}, L(U)⟫_F = 0` over
ALL matrices `U` with `colSpace U ≤ 𝒦_k(A_⋆, R₀_l)` and `colSpace Uᵀ ≤ 𝒦_k(B_⋆ᵀ, R₀_r)`, as well
as rank-1 test orthogonality over `u ∈ 𝒦_k(A_⋆, R₀_l)` and `v ∈ 𝒦_k(B_⋆ᵀ, R₀_r)`. -/
theorem untrunc_petrovGalerkin_iff_projectedAlpha {ι m n q_l q_r s_l s_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r] [Fintype s_l] [Fintype s_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (R_k : Matrix m n ℝ)
    (R₀_l : Matrix m s_l ℝ) (R₀_r : Matrix n s_r ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) (α_k : Matrix q_l q_r ℝ) (k : ℕ)
    (hPl : LinearMap.range P_l.mulVecLin = multitermKrylovSubspace A R₀_l k)
    (hPr : LinearMap.range P_r.mulVecLin = multitermKrylovSubspace (fun i ↦ (B i)ᵀ) R₀_r k) :
    let R_next := R_k - multitermSylvesterMap A B (P_l * α_k * P_rᵀ)
    List.TFAE
      [projectedNormalOp A B P_l P_r α_k = projectedAlphaRHS A B R_k P_l P_r,
       ∀ U : Matrix m n ℝ,
         LinearMap.range U.mulVecLin ≤ multitermKrylovSubspace A R₀_l k →
         LinearMap.range Uᵀ.mulVecLin ≤ multitermKrylovSubspace (fun i ↦ (B i)ᵀ) R₀_r k →
         ‖R_next‖ ^ 2 ≤ ‖R_k - multitermSylvesterMap A B U‖ ^ 2,
       ∀ U : Matrix m n ℝ,
         LinearMap.range U.mulVecLin ≤ multitermKrylovSubspace A R₀_l k →
         LinearMap.range Uᵀ.mulVecLin ≤ multitermKrylovSubspace (fun i ↦ (B i)ᵀ) R₀_r k →
         ⟪R_next, multitermSylvesterMap A B U⟫_ℝ = 0,
       ∀ (u : m → ℝ) (v : n → ℝ),
         u ∈ multitermKrylovSubspace A R₀_l k →
         v ∈ multitermKrylovSubspace (fun i ↦ (B i)ᵀ) R₀_r k →
         ⟪R_next, multitermSylvesterMap A B (vecMulVec u v)⟫_ℝ = 0] := by
  set R_next := R_k - multitermSylvesterMap A B (P_l * α_k * P_rᵀ)
  have hL_le : ∀ β : Matrix q_l q_r ℝ,
      LinearMap.range (P_l * β * P_rᵀ).mulVecLin ≤ multitermKrylovSubspace A R₀_l k := fun β ↦ by
    rw [← hPl]
    exact (colSpace_mul_le (P_l * β) P_rᵀ).trans (colSpace_mul_le P_l β)
  have hR_le : ∀ β : Matrix q_l q_r ℝ,
      LinearMap.range (P_l * β * P_rᵀ)ᵀ.mulVecLin ≤
        multitermKrylovSubspace (fun i ↦ (B i)ᵀ) R₀_r k := fun β ↦ by
    rw [← hPr, transpose_mul, transpose_mul, transpose_transpose]
    exact colSpace_mul_le P_r (βᵀ * P_lᵀ)
  tfae_have 1 → 2 := fun hα U hU1 hU2 ↦ by
    obtain ⟨β, hβ⟩ := exists_twoSided_factor_of_colSpace_le (hPl ▸ hU1) (hPr ▸ hU2)
    rw [← hβ]
    exact (ssmr_min_iff_projectedAlpha A B R_k P_l P_r α_k).mpr hα β
  tfae_have 2 → 1 := fun hmin ↦
    (ssmr_min_iff_projectedAlpha A B R_k P_l P_r α_k).mp fun β ↦
      hmin (P_l * β * P_rᵀ) (hL_le β) (hR_le β)
  tfae_have 1 ↔ 3 := by
    rw [projectedAlpha_iff_orthog_frobenius]
    refine ⟨fun h U hU1 hU2 ↦ ?_, fun h β ↦ h (P_l * β * P_rᵀ) (hL_le β) (hR_le β)⟩
    obtain ⟨β, hβ⟩ := exists_twoSided_factor_of_colSpace_le (hPl ▸ hU1) (hPr ▸ hU2)
    rw [← hβ]; exact h β
  tfae_have 3 → 4 := fun h u v hu hv ↦ by
    refine h (vecMulVec u v) ?_ ?_
    · rintro y ⟨c, rfl⟩
      have hvec : vecMulVec u v *ᵥ c = (v ⬝ᵥ c) • u := by
        ext i; simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      change vecMulVec u v *ᵥ c ∈ _
      rw [hvec]; exact Submodule.smul_mem _ _ hu
    · rintro y ⟨c, rfl⟩
      have hvec : (vecMulVec u v)ᵀ *ᵥ c = (u ⬝ᵥ c) • v := by
        ext j; simp only [mulVec, dotProduct, transpose_apply, vecMulVec_apply, Pi.smul_apply,
          smul_eq_mul]
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      change (vecMulVec u v)ᵀ *ᵥ c ∈ _
      rw [hvec]; exact Submodule.smul_mem _ _ hv
  tfae_have 4 → 1 := fun h ↦ by
    classical
    rw [projectedAlpha_iff_orthog_frobenius]
    intro β
    have hsum : P_l * β * P_rᵀ =
        ∑ a : q_l, ∑ b : q_r, β a b • vecMulVec (fun i ↦ P_l i a) (fun j ↦ P_r j b) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        vecMulVec_apply, transpose_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
    rw [hsum, map_sum, inner_sum]
    refine Finset.sum_eq_zero fun a _ ↦ ?_
    rw [map_sum, inner_sum]
    refine Finset.sum_eq_zero fun b _ ↦ ?_
    have hu : (fun i ↦ P_l i a) ∈ multitermKrylovSubspace A R₀_l k :=
      hPl ▸ ⟨Pi.single a 1, by
        change P_l *ᵥ Pi.single a 1 = fun i ↦ P_l i a
        ext i
        rw [mulVec, dotProduct, Finset.sum_eq_single a]
        · simp
        · intro x _ hxa; simp [hxa]
        · intro ha; exact absurd (Finset.mem_univ a) ha⟩
    have hv : (fun j ↦ P_r j b) ∈ multitermKrylovSubspace (fun i ↦ (B i)ᵀ) R₀_r k :=
      hPr ▸ ⟨Pi.single b 1, by
        change P_r *ᵥ Pi.single b 1 = fun j ↦ P_r j b
        ext j
        rw [mulVec, dotProduct, Finset.sum_eq_single b]
        · simp
        · intro x _ hxb; simp [hxb]
        · intro hb; exact absurd (Finset.mem_univ b) hb⟩
    rw [map_smul, real_inner_comm, frobenius_inner_smul_left, conj_trivial, real_inner_comm,
      h _ _ hu hv, mul_zero]
  tfae_finish

private def shA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![2, 1], ![-1, 2]]
  | 1 => Matrix.of ![![10, 0], ![0, 10]]

private def shB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![1, 0], ![0, 0]]
  | 1 => Matrix.of ![![0, 0], ![0, 1]]

private def shC : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
private def shD : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]

private lemma sh𝒜_apply (i j : Fin 2 × Fin 2) :
    multitermSylvesterKronecker shA shB i j =
      if i = (0, 0) ∧ j = (0, 0) then 2
      else if i = (0, 0) ∧ j = (0, 1) then 1
      else if i = (0, 1) ∧ j = (0, 0) then -1
      else if i = (0, 1) ∧ j = (0, 1) then 2
      else if i = (1, 0) ∧ j = (1, 0) then 10
      else if i = (1, 1) ∧ j = (1, 1) then 10
      else 0 := by
  rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [multitermSylvesterKronecker_apply, Fin.sum_univ_two, shA, shB]

private lemma sh𝒜_mulVec (v : Fin 2 × Fin 2 → ℝ) (i : Fin 2 × Fin 2) :
    (multitermSylvesterKronecker shA shB *ᵥ v) i =
      if i = (0, 0) then 2 * v (0, 0) + v (0, 1)
      else if i = (0, 1) then -v (0, 0) + 2 * v (0, 1)
      else if i = (1, 0) then 10 * v (1, 0)
      else 10 * v (1, 1) := by
  rcases i with ⟨i₁, i₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sh𝒜_apply] <;>
    simp

private lemma sh_quadForm (v : Fin 2 × Fin 2 → ℝ) :
    v ⬝ᵥ (multitermSylvesterKronecker shA shB *ᵥ v) =
      2 * (v (0, 0) ^ 2 + v (0, 1) ^ 2) + 10 * (v (1, 0) ^ 2 + v (1, 1) ^ 2) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, sh𝒜_mulVec]
  simp only [Fin.isValue, ↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false,
    false_and, and_self]
  ring

private lemma sh𝒜_strictlyAccretive :
    (multitermSylvesterKronecker shA shB).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_real_iff_dotProduct]
  intro v hv
  have hne : v (0, 0) ≠ 0 ∨ v (0, 1) ≠ 0 ∨ v (1, 0) ≠ 0 ∨ v (1, 1) ≠ 0 := by
    by_contra h; push Not at h
    apply hv; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [h]
  rw [sh_quadForm]
  rcases hne with h0 | h1 | h2 | h3 <;>
    nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (0, 1)),
      sq_nonneg (v (1, 0)), sq_nonneg (v (1, 1)), sq_pos_iff.mpr (by assumption)]

/-- Explicit strictly accretive 2-term witness at `k = 0` confirming `colSpace R_1^{(l)} = 𝒦_1`
is strictly larger than `𝒦_0` (`main_rev.tex` line 959 index discrepancy). -/
theorem exists_untrunc_krylov_shift_witness :
    ∃ (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (C D : Matrix (Fin 2) (Fin 1) ℝ),
      (multitermSylvesterKronecker A B).IsStrictlyAccretive ∧
      LinearMap.range (untruncLeftFactor false A B 0 C 1 D 1).mulVecLin =
        multitermKrylovSubspace A C 1 ∧
      multitermKrylovSubspace A C 0 < multitermKrylovSubspace A C 1 := by
  refine ⟨shA, shB, shC, shD, sh𝒜_strictlyAccretive,
    colSpace_untruncLeftFactor false shA shB 0 shC 1 shD 1, ?_⟩
  refine lt_of_le_of_ne (multitermKrylovSubspace_mono shA shC (Nat.zero_le 1)) ?_
  intro heq
  have hmem : (fun r : Fin 2 ↦ (shA 0 * shC) r 0) ∈ multitermKrylovSubspace shA shC 1 := by
    rw [multitermKrylovSubspace_succ]
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem 0 ?_)
    refine ⟨fun i ↦ shC i 0, ?_, ?_⟩
    · rw [multitermKrylovSubspace_zero]
      exact ⟨Pi.single 0 1, by
        change shC *ᵥ Pi.single 0 1 = fun i ↦ shC i 0
        ext r; simp [mulVec, dotProduct, Pi.single_apply]⟩
    · change (shA 0) *ᵥ (fun i ↦ shC i 0) = fun r ↦ (shA 0 * shC) r 0
      ext r; simp [mulVec, dotProduct, Matrix.mul_apply]
  rw [← heq, multitermKrylovSubspace_zero] at hmem
  rcases hmem with ⟨c, hc⟩
  have h0 := congr_fun hc 0
  have h1 := congr_fun hc 1
  simp only [mulVecLin_apply, mulVec, dotProduct, Fin.sum_univ_one] at h0 h1
  norm_num [shA, shC, Matrix.mul_apply, Fin.sum_univ_two] at h0 h1

private def rtA : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![1, 0], ![0, 0]]
  | 1 => Matrix.of ![![0, 0], ![0, 1]]

private def rtB : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => Matrix.of ![![2, 1], ![0, 2]]
  | 1 => Matrix.of ![![10, 0], ![0, 10]]

private def rtC : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
private def rtD : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]

private lemma rt𝒜_apply (i j : Fin 2 × Fin 2) :
    multitermSylvesterKronecker rtA rtB i j =
      if i = (0, 0) ∧ j = (0, 0) then 2
      else if i = (1, 0) ∧ j = (0, 0) then 1
      else if i = (1, 0) ∧ j = (1, 0) then 2
      else if i = (0, 1) ∧ j = (0, 1) then 10
      else if i = (1, 1) ∧ j = (1, 1) then 10
      else 0 := by
  rcases i with ⟨i₁, i₂⟩; rcases j with ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    simp [multitermSylvesterKronecker_apply, Fin.sum_univ_two, rtA, rtB]

private lemma rt𝒜_mulVec (v : Fin 2 × Fin 2 → ℝ) (i : Fin 2 × Fin 2) :
    (multitermSylvesterKronecker rtA rtB *ᵥ v) i =
      if i = (0, 0) then 2 * v (0, 0)
      else if i = (1, 0) then v (0, 0) + 2 * v (1, 0)
      else if i = (0, 1) then 10 * v (0, 1)
      else 10 * v (1, 1) := by
  rcases i with ⟨i₁, i₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;>
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, rt𝒜_apply] <;>
    simp

private lemma rt_quadForm (v : Fin 2 × Fin 2 → ℝ) :
    v ⬝ᵥ (multitermSylvesterKronecker rtA rtB *ᵥ v) =
      3 / 2 * (v (0, 0) ^ 2 + v (1, 0) ^ 2) + 1 / 2 * (v (0, 0) + v (1, 0)) ^ 2 +
        10 * (v (0, 1) ^ 2 + v (1, 1) ^ 2) := by
  simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, rt𝒜_mulVec]
  simp only [Fin.isValue, ↓reduceIte, Prod.mk.injEq, zero_ne_one, one_ne_zero, and_false,
    false_and, and_self]
  ring

private lemma rt𝒜_strictlyAccretive :
    (multitermSylvesterKronecker rtA rtB).IsStrictlyAccretive := by
  rw [isStrictlyAccretive_real_iff_dotProduct]
  intro v hv
  have hne : v (0, 0) ≠ 0 ∨ v (1, 0) ≠ 0 ∨ v (0, 1) ≠ 0 ∨ v (1, 1) ≠ 0 := by
    by_contra h; push Not at h
    apply hv; ext ⟨a, b⟩; fin_cases a <;> fin_cases b <;> simp [h]
  rw [rt_quadForm]
  rcases hne with h0 | h1 | h2 | h3 <;>
    nlinarith [sq_nonneg (v (0, 0)), sq_nonneg (v (1, 0)), sq_nonneg (v (0, 0) + v (1, 0)),
      sq_nonneg (v (0, 1)), sq_nonneg (v (1, 1)), sq_pos_iff.mpr (by assumption)]

/-- Explicit strictly accretive 2-term witness at `k = 1` confirming that the right residual factor
`R_1^{(r)}` spans `𝒦_1(B_⋆ᵀ, D)` and is NOT contained in `𝒦_1(B_⋆, D)` (`main_rev.tex`
lines 966–969 omitted transpose on `B_⋆`). -/
theorem exists_untrunc_krylov_right_transpose_witness :
    ∃ (A B : Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) (C D : Matrix (Fin 2) (Fin 1) ℝ),
      (multitermSylvesterKronecker A B).IsStrictlyAccretive ∧
      LinearMap.range (untruncRightFactor false A B 0 C 1 D 1).mulVecLin =
        multitermKrylovSubspace (fun i ↦ (B i)ᵀ) D 1 ∧
      ¬ LinearMap.range (untruncRightFactor false A B 0 C 1 D 1).mulVecLin ≤
        multitermKrylovSubspace B D 1 := by
  have hEq := colSpace_untruncRightFactor false rtA rtB 0 rtC 1 rtD 1
  refine ⟨rtA, rtB, rtC, rtD, rt𝒜_strictlyAccretive, hEq, ?_⟩
  intro hle
  have hmem : (fun r : Fin 2 ↦ ((rtB 0)ᵀ * rtD) r 0) ∈
      multitermKrylovSubspace (fun i ↦ (rtB i)ᵀ) rtD 1 := by
    rw [multitermKrylovSubspace_succ]
    refine Submodule.mem_sup_right (Submodule.mem_iSup_of_mem 0 ?_)
    refine ⟨fun i ↦ rtD i 0, ?_, ?_⟩
    · rw [multitermKrylovSubspace_zero]
      exact ⟨Pi.single 0 1, by
        change rtD *ᵥ Pi.single 0 1 = fun i ↦ rtD i 0
        ext r; simp [mulVec, dotProduct, Pi.single_apply]⟩
    · change (rtB 0)ᵀ *ᵥ (fun i ↦ rtD i 0) = fun r ↦ ((rtB 0)ᵀ * rtD) r 0
      ext r; simp [mulVec, dotProduct, Matrix.mul_apply]
  have hmem_k : (fun r : Fin 2 ↦ ((rtB 0)ᵀ * rtD) r 0) ∈ multitermKrylovSubspace rtB rtD 1 :=
    hle (hEq.symm ▸ hmem)
  have hker : multitermKrylovSubspace rtB rtD 1 ≤
      LinearMap.ker (LinearMap.proj (1 : Fin 2) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ) := by
    rw [multitermKrylovSubspace_succ, multitermKrylovSubspace_zero]
    refine sup_le ?_ (iSup_le fun i ↦ ?_)
    · rintro _ ⟨c, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.proj_apply]
      change (rtD *ᵥ c) 1 = 0
      simp [rtD, mulVec, dotProduct]
    · rintro _ ⟨_, ⟨c, rfl⟩, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.proj_apply]
      change (rtB i *ᵥ (rtD *ᵥ c)) 1 = 0
      fin_cases i <;> simp [rtB, rtD, mulVec, dotProduct, Fin.sum_univ_two]
  have hzero : ((rtB 0)ᵀ * rtD) 1 0 = 0 := by
    simpa [LinearMap.mem_ker, LinearMap.proj_apply] using hker hmem_k
  norm_num [rtB, rtD, Matrix.mul_apply, Fin.sum_univ_two] at hzero

end UntruncatedIterates

/-! ### 3. Truncation, thick restarting, and subspace comparisons (`main_rev.tex` lines 928,
  963–988) -/

section ThickRestarting

/-- Post-truncation left factor `Q_l * M.truncatedSVD ι` stays inside `colSpace Q_l`. -/
theorem thickRestart_truncatedSVD_colSpace_le {m k_l k_r : Type*}
    [Fintype k_l] [Fintype k_r] [DecidableEq k_r]
    (Q_l : Matrix m k_l ℝ) (M : Matrix k_l k_r ℝ) (ι : ℕ) :
    LinearMap.range (Q_l * M.truncatedSVD ι).mulVecLin ≤ LinearMap.range Q_l.mulVecLin :=
  colSpace_mul_le Q_l (M.truncatedSVD ι)

/-- Thick restarting subspace inclusion (`main_rev.tex` lines 963–988): if the truncated factor
`R_l` satisfies `colSpace R_l ≤ 𝒦_k(A_⋆, R₀_l)`, then appending `A_⋆ • R_l` yields
`colSpace [R_l, A_⋆ • R_l] = 𝒦_1(A_⋆, R_l) ≤ 𝒦_{k+1}(A_⋆, R₀_l)`. -/
theorem thickRestart_residual_colSpace_le {ι m q_l s_l : Type*}
    [Fintype ι] [Fintype m] [Fintype q_l] [Fintype s_l]
    (A : ι → Matrix m m ℝ) (R₀_l : Matrix m s_l ℝ) (R_l : Matrix m q_l ℝ) (k : ℕ)
    (hTrunc : LinearMap.range R_l.mulVecLin ≤ multitermKrylovSubspace A R₀_l k) :
    LinearMap.range (fromCols R_l (blockRowAction A R_l)).mulVecLin =
      multitermKrylovSubspace A R_l 1 ∧
      multitermKrylovSubspace A R_l 1 ≤ multitermKrylovSubspace A R₀_l (k + 1) := by
  have h1 : multitermKrylovSubspace A R_l 1 =
      LinearMap.range R_l.mulVecLin ⊔ ⨆ i : ι,
        (LinearMap.range R_l.mulVecLin).map (A i).mulVecLin := by
    rw [multitermKrylovSubspace_succ, multitermKrylovSubspace_zero]
  have hfrom :
      LinearMap.range (fromCols R_l (blockRowAction A R_l)).mulVecLin =
        multitermKrylovSubspace A R_l 1 := by
    rw [colSpace_fromCols, colSpace_blockRowAction, h1]
  refine ⟨hfrom, ?_⟩
  rw [h1, multitermKrylovSubspace_succ]
  exact sup_le (hTrunc.trans le_sup_left)
    (le_sup_of_le_right (iSup_mono fun i ↦ Submodule.map_mono hTrunc))

/-- Expanding the factor basis `[P_l, W_l]` and `[P_r, W_r]` never increases the optimal squared
residual norm, and strictly decreases it whenever the current residual is not orthogonal to
`L(W_l * η * W_rᵀ)` (`main_rev.tex` lines 969–983). -/
theorem thickRestart_residual_strict_decrease {ι m n q_l q_r w_l w_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r] [Fintype w_l] [Fintype w_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (R_k : Matrix m n ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) (α : Matrix q_l q_r ℝ)
    (W_l : Matrix m w_l ℝ) (W_r : Matrix n w_r ℝ) (α_exp : Matrix (q_l ⊕ w_l) (q_r ⊕ w_r) ℝ)
    (hExp : projectedNormalOp A B (fromCols P_l W_l) (fromCols P_r W_r) α_exp =
      projectedAlphaRHS A B R_k (fromCols P_l W_l) (fromCols P_r W_r)) :
    let R_prev := R_k - multitermSylvesterMap A B (P_l * α * P_rᵀ)
    let R_exp := R_k - multitermSylvesterMap A B (fromCols P_l W_l * α_exp * (fromCols P_r W_r)ᵀ)
    ‖R_exp‖ ^ 2 ≤ ‖R_prev‖ ^ 2 ∧
      ((∃ η : Matrix w_l w_r ℝ, ⟪R_prev, multitermSylvesterMap A B (W_l * η * W_rᵀ)⟫_ℝ ≠ 0) →
        ‖R_exp‖ ^ 2 < ‖R_prev‖ ^ 2) := by
  dsimp only
  set R_prev := R_k - multitermSylvesterMap A B (P_l * α * P_rᵀ)
  set R_exp := R_k - multitermSylvesterMap A B (fromCols P_l W_l * α_exp * (fromCols P_r W_r)ᵀ)
  have hmin := (ssmr_min_iff_projectedAlpha A B R_k (fromCols P_l W_l) (fromCols P_r W_r) α_exp).mpr
    hExp
  have hprev_eq : fromCols P_l W_l * fromBlocks α 0 0 0 * (fromCols P_r W_r)ᵀ = P_l * α * P_rᵀ := by
    rw [factoredLowRankUpdate_eq, Matrix.mul_zero, Matrix.zero_mul, add_zero]
  refine ⟨by simpa only [hprev_eq] using hmin (fromBlocks α 0 0 0), fun ⟨η, hη⟩ ↦ ?_⟩
  have hle_exp := fun (γ : Matrix (q_l ⊕ w_l) (q_r ⊕ w_r) ℝ) ↦ hmin γ
  by_contra hnot
  have hge : ‖R_prev‖ ^ 2 ≤ ‖R_exp‖ ^ 2 := le_of_not_gt hnot
  have heq_norm : ‖R_exp‖ ^ 2 = ‖R_prev‖ ^ 2 :=
    le_antisymm (by simpa only [hprev_eq] using hmin (fromBlocks α 0 0 0)) hge
  have hmin_prev : ∀ γ : Matrix (q_l ⊕ w_l) (q_r ⊕ w_r) ℝ,
      ‖R_k - multitermSylvesterMap A B (fromCols P_l W_l * fromBlocks α 0 0 0 *
        (fromCols P_r W_r)ᵀ)‖ ^ 2 ≤
      ‖R_k - multitermSylvesterMap A B (fromCols P_l W_l * γ * (fromCols P_r W_r)ᵀ)‖ ^ 2 := by
    intro γ; rw [hprev_eq, ← heq_norm]; exact hle_exp γ
  have horth := (projectedAlpha_iff_orthog_frobenius A B R_k (fromCols P_l W_l) (fromCols P_r W_r)
    (fromBlocks α 0 0 0)).mp
    ((ssmr_min_iff_projectedAlpha A B R_k (fromCols P_l W_l) (fromCols P_r W_r)
      (fromBlocks α 0 0 0)).mp hmin_prev) (fromBlocks 0 0 0 η)
  have hη_eq : fromCols P_l W_l * fromBlocks 0 0 0 η * (fromCols P_r W_r)ᵀ = W_l * η * W_rᵀ := by
    rw [factoredLowRankUpdate_eq, Matrix.mul_zero, Matrix.zero_mul, zero_add]
  rw [hprev_eq, hη_eq] at horth
  exact hη horth

/-- Post-truncation stagnation (`main_rev.tex` lines 978–983): if `R_next` is orthogonal to
`L(R_k^{(l)} β R_k^{(r)T})` for all `β` (from the projected solve at step `k`), and truncation
adds no new directions (`colSpace R_next^{(l)} ≤ colSpace R_k^{(l)}` and
`colSpace R_next^{(r)} ≤ colSpace R_k^{(r)}`), then `α_{k+1} = 0` under injectivity and the next
projected residual norm cannot decrease. -/
theorem thickRestart_stagnation_of_colSpace_le {ι m n q_l q_r q_l' q_r' : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r] [Fintype q_l'] [Fintype q_r']
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_k R_next : Matrix m n ℝ) (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ)
    (α_k : Matrix q_l q_r ℝ) (hR_next : R_next = R_k - multitermSylvesterMap A B (R_l * α_k * R_rᵀ))
    (hα_k : projectedNormalOp A B R_l R_r α_k = projectedAlphaRHS A B R_k R_l R_r)
    (R_l' : Matrix m q_l' ℝ) (R_r' : Matrix n q_r' ℝ)
    (hSubL : LinearMap.range R_l'.mulVecLin ≤
      LinearMap.range R_l.mulVecLin) (hSubR : LinearMap.range R_r'.mulVecLin ≤
        LinearMap.range R_r.mulVecLin)
    {α_next : Matrix q_l' q_r' ℝ}
    (hα_next : projectedNormalOp A B R_l' R_r' α_next = projectedAlphaRHS A B R_next R_l' R_r') :
    ‖R_next - multitermSylvesterMap A B (R_l' * α_next * R_r'ᵀ)‖ = ‖R_next‖ ∧
      multitermSylvesterMap A B (R_l' * α_next * R_r'ᵀ) = 0 ∧
      (Function.Injective (multitermSylvesterMap A B) →
        Function.Injective R_l'.mulVec → Function.Injective R_r'.mulVec → α_next = 0) := by
  have horth_k := (projectedAlpha_iff_orthog_frobenius A B R_k R_l R_r α_k).mp hα_k
  have hcolL : LinearMap.range (R_l' * α_next * R_r'ᵀ).mulVecLin ≤ LinearMap.range R_l.mulVecLin :=
    ((colSpace_mul_le (R_l' * α_next) R_r'ᵀ).trans (colSpace_mul_le R_l' α_next)).trans hSubL
  have hcolR : LinearMap.range (R_l' * α_next * R_r'ᵀ)ᵀ.mulVecLin ≤
    LinearMap.range R_r.mulVecLin := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
    exact (colSpace_mul_le R_r' (α_nextᵀ * R_l'ᵀ)).trans hSubR
  obtain ⟨β, hβ⟩ := exists_twoSided_factor_of_colSpace_le hcolL hcolR
  have horth_next : ⟪R_next, multitermSylvesterMap A B (R_l' * α_next * R_r'ᵀ)⟫_ℝ = 0 := by
    rw [← hβ, hR_next]; exact horth_k β
  have hpyth := (norm_residual_lowRankUpdate_sq A B R_next R_l' R_r' hα_next).2
  rw [horth_next, sub_zero] at hpyth
  have hnorm_eq : ‖R_next - multitermSylvesterMap A B (R_l' * α_next * R_r'ᵀ)‖ = ‖R_next‖ := by
    nlinarith [norm_nonneg (R_next - multitermSylvesterMap A B (R_l' * α_next * R_r'ᵀ)),
      norm_nonneg R_next]
  have hL0 : multitermSylvesterMap A B (R_l' * α_next * R_r'ᵀ) = 0 := by
    have h1 := (norm_residual_lowRankUpdate_sq A B R_next R_l' R_r' hα_next).1
    rw [hnorm_eq] at h1
    have hsq : ‖multitermSylvesterMap A B (R_l' * α_next * R_r'ᵀ)‖ ^ 2 = 0 := by linarith
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  refine ⟨hnorm_eq, hL0, fun hL hRl' hRr' ↦ ?_⟩
  exact twoSidedMul_injective hRl' hRr' (by simpa using hL (hL0.trans (map_zero _).symm))

/-- Column-space formulation of `ssgcr_residual_le_ssmr_of_range_le` (`main_rev.tex`, line 928):
whenever `colSpace R_l ≤ colSpace P_l` and `colSpace R_r ≤ colSpace P_r`, the `SS-GCR(1)`
optimal residual norm on `(P_l, P_r)` is at most the `SS-MR` optimal residual norm on
`(R_l, R_r)`. -/
theorem ssgcr_residual_le_ssmr_of_colSpace_le {ι m n q_l q_r p_l p_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n]
    [Fintype q_l] [Fintype q_r] [Fintype p_l] [Fintype p_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (R_k : Matrix m n ℝ)
    (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ)
    (P_l : Matrix m p_l ℝ) (P_r : Matrix n p_r ℝ)
    {α_MR : Matrix q_l q_r ℝ} {α_GCR : Matrix p_l p_r ℝ}
    (hColL : LinearMap.range R_l.mulVecLin ≤
      LinearMap.range P_l.mulVecLin) (hColR : LinearMap.range R_r.mulVecLin ≤
        LinearMap.range P_r.mulVecLin)
    (hMR : projectedNormalOp A B R_l R_r α_MR = projectedAlphaRHS A B R_k R_l R_r)
    (hGCR : projectedNormalOp A B P_l P_r α_GCR = projectedAlphaRHS A B R_k P_l P_r) :
    ‖R_k - multitermSylvesterMap A B (P_l * α_GCR * P_rᵀ)‖ ≤
      ‖R_k - multitermSylvesterMap A B (R_l * α_MR * R_rᵀ)‖ := by
  have hcolL : LinearMap.range (R_l * α_MR * R_rᵀ).mulVecLin ≤ LinearMap.range P_l.mulVecLin :=
    ((colSpace_mul_le (R_l * α_MR) R_rᵀ).trans (colSpace_mul_le R_l α_MR)).trans hColL
  have hcolR : LinearMap.range (R_l * α_MR * R_rᵀ)ᵀ.mulVecLin ≤ LinearMap.range P_r.mulVecLin := by
    rw [transpose_mul, transpose_mul, transpose_transpose]
    exact (colSpace_mul_le R_r (α_MRᵀ * R_lᵀ)).trans hColR
  obtain ⟨γ, hfac⟩ := exists_twoSided_factor_of_colSpace_le hcolL hcolR
  set U_MR := multitermSylvesterMap A B (R_l * α_MR * R_rᵀ)
  set U_GCR := multitermSylvesterMap A B (P_l * α_GCR * P_rᵀ)
  have hpyth_MR := (norm_residual_lowRankUpdate_sq A B R_k R_l R_r hMR).1
  have hpyth_GCR := (norm_residual_lowRankUpdate_sq A B R_k P_l P_r hGCR).1
  have hinner_MR : ⟪R_k, U_MR⟫_ℝ = ‖U_MR‖ ^ 2 := by
    have h2 := (norm_residual_lowRankUpdate_sq A B R_k R_l R_r hMR).2
    linarith
  have horth_GCR : ⟪R_k - U_GCR, U_MR⟫_ℝ = 0 := by
    dsimp only [U_MR]
    rw [← hfac]
    exact (projectedAlpha_iff_orthog_frobenius A B R_k P_l P_r α_GCR).mp hGCR γ
  have hinner_eq : ‖U_MR‖ ^ 2 = ⟪U_GCR, U_MR⟫_ℝ := by
    rw [← hinner_MR]
    rw [inner_sub_left] at horth_GCR
    linarith
  have hcs : ‖U_MR‖ ^ 2 ≤ ‖U_GCR‖ * ‖U_MR‖ :=
    hinner_eq ▸ real_inner_le_norm U_GCR U_MR
  have hU_le : ‖U_MR‖ ^ 2 ≤ ‖U_GCR‖ ^ 2 := by
    by_cases h0 : ‖U_MR‖ = 0
    · simp [h0]
    · have hpos : 0 < ‖U_MR‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
      have hlin : ‖U_MR‖ ≤ ‖U_GCR‖ := by nlinarith
      exact pow_le_pow_left₀ (norm_nonneg _) hlin 2
  have hres_sq : ‖R_k - U_GCR‖ ^ 2 ≤ ‖R_k - U_MR‖ ^ 2 := by linarith
  nlinarith [norm_nonneg (R_k - U_GCR), norm_nonneg (R_k - U_MR)]

end ThickRestarting

end Papers.arxiv_2605_01276
