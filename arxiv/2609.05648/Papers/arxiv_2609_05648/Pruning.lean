module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Yang, "Maximal rank of $4\times
   4\times 4$ and $k\times 4\times 3$ tensors over $\mathbb{F}_2$", arXiv:2609.05648 (v1),
   https://arxiv.org/abs/2609.05648v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Finset.Powerset
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
public import Papers.arxiv_2609_05648.Defs

/-!
# Tensor Rank Threshold Characterization and Depth-First Search Pruning

Formalization of Section 3 and Section 3.1 of Jason Yang, "Maximal rank of $4\times 4\times 4$ and
$k\times 4\times 3$ tensors over $\mathbb{F}_2$" (`arXiv:2609.05648v1`).

## Main declarations

* `Papers.arxiv_2609_05648.hcat`, `Papers.arxiv_2609_05648.colPrefix`,
  `Papers.arxiv_2609_05648.colSuffix`: horizontal concatenation and column prefix/suffix slicing.
* `Papers.arxiv_2609_05648.hasRank3AtMost_iff_exists_invertible_split`,
  `Papers.arxiv_2609_05648.hasRank3AtMost_add_iff_exists_invertible_split`,
  `Papers.arxiv_2609_05648.hasRankAtMost_iff_exists_invertible_split`: factor-matrix splitting
  with an invertible leading $k \times k$ block $A_0 \in \mathrm{GL}(\mathrm{Fin}\, k, F)$ for
  axis-0 concise tensors.
* `Papers.arxiv_2609_05648.mulMode0_inv_eq_add_cpd3`,
  `Papers.arxiv_2609_05648.contractMode0_inv_sub_eq_vecMulVec`: axis-0 normalization and slice
  isolation equations $Q \times_0 T = [[I, A_1, A_2]] + [[X, B_1, B_2]]$ and
  $Q_{i,:} \times_0 T - [[X_{i,:}, B_1, B_2]] = (A_1)_{:,i} \otimes (A_2)_{:,i}$.
* `Papers.arxiv_2609_05648.cpdSolSet`,
  `Papers.arxiv_2609_05648.hasRank3AtMost_add_iff_exists_finrank_span_cpdSolSet`,
  `Papers.arxiv_2609_05648.hasRank3AtMost_iff_exists_finrank_span_cpdSolSet`: characterization of
  $\mathrm{rk}(T) \le R$ via the span dimension of the rank-1 difference solution set $S$.
* `Papers.arxiv_2609_05648.matrix_rank_le_iff_exists_mul_transpose`,
  `Papers.arxiv_2609_05648.matrix_rank_le_iff_exists_sum_vecMulVec`,
  `Papers.arxiv_2609_05648.exists_vecMulVec_iff_rank_le_one`,
  `Papers.arxiv_2609_05648.hasRank3AtMost_one_iff_axisRank_le_one`,
  `Papers.arxiv_2609_05648.rank3_le_one_iff_axisRank_le_one`: 2D CP-rank = matrix rank and rank
  $\le 1$ iff axis-$d$ rank $\le 1$ for all $d$.
* `Papers.arxiv_2609_05648.vecNNZ`, `Papers.arxiv_2609_05648.vecNZ`,
  `Papers.arxiv_2609_05648.pruneG`, `Papers.arxiv_2609_05648.pruneF`,
  `Papers.arxiv_2609_05648.pruneFD`: nonzero/zero entry counts and DFS pruning functions.
* `Papers.arxiv_2609_05648.rank_contractMode0_sub_le_pruneG`,
  `Papers.arxiv_2609_05648.pruneF_le_pruneG_of_sub_eq_cpd3`,
  `Papers.arxiv_2609_05648.exists_fullRowRank_pruneF_le_pruneG`,
  `Papers.arxiv_2609_05648.forall_pruneF_le_pruneG_iff_compressed`: fundamental DFS pruning
  inequality $f_{T; (B_1)_{:,:p}, (B_2)_{:,:p}} \le_{\mathrm{ptwise}} g_{C_0}$ and bit-array
  compression equivalence.
* `Papers.arxiv_2609_05648.finrank_span_le_sub_add_one_eq`,
  `Papers.arxiv_2609_05648.laskowski_sum_sub_ge`,
  `Papers.arxiv_2609_05648.finrank_span_le_sub_ge_pred_zmod2`,
  `Papers.arxiv_2609_05648.sum_choose_sub_ge`: the four fallback pruning criteria ("rref",
  "Laskowski", $\mathbb{F}_2$ codimension-1 span bound, and degree-$d$ generalized Laskowski bound).

## Source correspondence

* Section 3 (lines 344–356): `hcat`, `hasRank3AtMost_iff_exists_invertible_split`,
  `mulMode0_inv_eq_add_cpd3`, `contractMode0_inv_sub_eq_vecMulVec`, `cpdSolSet`,
  `hasRank3AtMost_iff_exists_finrank_span_cpdSolSet`, `rank3_le_one_iff_axisRank_le_one`.
* Section 3.1 (lines 365–437): `colPrefix`, `colSuffix`, `vecNNZ`, `vecNZ`, `pruneG`, `pruneF`,
  `pruneFD`, `matrix_rank_le_iff_exists_mul_transpose`, `rank_contractMode0_sub_le_pruneG`,
  `pruneF_le_pruneG_of_sub_eq_cpd3`, `exists_fullRowRank_pruneF_le_pruneG`,
  `forall_pruneF_le_pruneG_iff_compressed`, `finrank_span_le_sub_add_one_eq`,
  `laskowski_sum_sub_ge`, `finrank_span_le_sub_ge_pred_zmod2`, `sum_choose_sub_ge`.
-/

@[expose] public section
namespace Papers.arxiv_2609_05648

open Matrix BigOperators

variable {D k m n p q r₁ r₂ R R' : ℕ} {F : Type*}

/-! ### Horizontal matrix concatenation and column slicing -/

/-- Horizontal concatenation `[A | B]` of an `n × k` matrix `A` and an `n × p` matrix `B`. -/
def hcat (A : Matrix (Fin n) (Fin k) F) (B : Matrix (Fin n) (Fin p) F) :
    Matrix (Fin n) (Fin (k + p)) F :=
  fun i r ↦ Fin.addCases (A i) (B i) r

/-- Definitional expansion of `hcat`. -/
theorem hcat_def (A : Matrix (Fin n) (Fin k) F) (B : Matrix (Fin n) (Fin p) F) :
    hcat A B = fun i r ↦ Fin.addCases (A i) (B i) r := rfl

/-- Entrywise evaluation of `hcat`. -/
@[simp] theorem hcat_apply (A : Matrix (Fin n) (Fin k) F) (B : Matrix (Fin n) (Fin p) F)
    (i : Fin n) (r : Fin (k + p)) :
    hcat A B i r = Fin.addCases (A i) (B i) r := rfl

/-- Evaluating `hcat A B` on a left column index `Fin.castAdd p r` returns `A i r`. -/
theorem hcat_castAdd (A : Matrix (Fin n) (Fin k) F) (B : Matrix (Fin n) (Fin p) F)
    (i : Fin n) (r : Fin k) :
    hcat A B i (Fin.castAdd p r) = A i r := by simp [hcat]

/-- Evaluating `hcat A B` on a right column index `Fin.natAdd k r` returns `B i r`. -/
theorem hcat_natAdd (A : Matrix (Fin n) (Fin k) F) (B : Matrix (Fin n) (Fin p) F)
    (i : Fin n) (r : Fin p) :
    hcat A B i (Fin.natAdd k r) = B i r := by simp [hcat]

/-- Left matrix multiplication distributes over horizontal concatenation `hcat`. -/
theorem mul_hcat [CommSemiring F] (Q : Matrix (Fin m) (Fin n) F)
    (A : Matrix (Fin n) (Fin k) F) (B : Matrix (Fin n) (Fin p) F) :
    Q * hcat A B = hcat (Q * A) (Q * B) := by
  ext i r; refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r <;> simp [Matrix.mul_apply]

/-- A 3D decomposition `cpd3` of horizontally concatenated factor matrices splits as a sum. -/
theorem cpd3_hcat [CommSemiring F]
    (A₀ : Matrix (Fin k) (Fin r₁) F) (B₀ : Matrix (Fin k) (Fin r₂) F)
    (A₁ : Matrix (Fin m) (Fin r₁) F) (B₁ : Matrix (Fin m) (Fin r₂) F)
    (A₂ : Matrix (Fin n) (Fin r₁) F) (B₂ : Matrix (Fin n) (Fin r₂) F) :
    cpd3 (hcat A₀ B₀) (hcat A₁ B₁) (hcat A₂ B₂) = cpd3 A₀ A₁ A₂ + cpd3 B₀ B₁ B₂ := by
  ext i j l; simp [cpd3_apply, Fin.sum_univ_add]

/-- A `D`-dimensional decomposition `cpd` of horizontally concatenated factor matrices splits as a
sum. -/
theorem cpd_hcat [CommSemiring F] {sz : Fin D → ℕ}
    (A : (d : Fin D) → Matrix (Fin (sz d)) (Fin r₁) F)
    (B : (d : Fin D) → Matrix (Fin (sz d)) (Fin r₂) F) :
    cpd (fun d ↦ hcat (A d) (B d)) = cpd A + cpd B := by
  ext i; simp [cpd_apply, Fin.sum_univ_add]

/-- The leftmost `p` columns $B_{:, :p}$ of a matrix `B` (`p ≤ q`). -/
def colPrefix (p : ℕ) (hp : p ≤ q) (B : Matrix (Fin n) (Fin q) F) :
    Matrix (Fin n) (Fin p) F :=
  fun i r ↦ B i (r.castLE hp)

/-- The remaining `q - p` columns $B_{:, p:}$ of a matrix `B` after dropping the first `p`
columns (`p ≤ q`). -/
def colSuffix (p : ℕ) (hp : p ≤ q) (B : Matrix (Fin n) (Fin q) F) :
    Matrix (Fin n) (Fin (q - p)) F :=
  fun i r ↦ B i ⟨p + r.1, by omega⟩

/-- Entrywise evaluation of `colPrefix`. -/
@[simp] theorem colPrefix_apply (p : ℕ) (hp : p ≤ q) (B : Matrix (Fin n) (Fin q) F)
    (i : Fin n) (r : Fin p) :
    colPrefix p hp B i r = B i (r.castLE hp) := rfl

/-- Entrywise evaluation of `colSuffix`. -/
@[simp] theorem colSuffix_apply (p : ℕ) (hp : p ≤ q) (B : Matrix (Fin n) (Fin q) F)
    (i : Fin n) (r : Fin (q - p)) :
    colSuffix p hp B i r = B i ⟨p + r.1, by omega⟩ := rfl

/-- Reindexing the columns of factor matrices by an equivalence preserves `cpd3`. -/
theorem cpd3_submatrix_equiv [CommSemiring F] {r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂)
    (A₀ : Matrix (Fin k) (Fin r₂) F) (A₁ : Matrix (Fin m) (Fin r₂) F)
    (A₂ : Matrix (Fin n) (Fin r₂) F) :
    cpd3 (A₀.submatrix id e) (A₁.submatrix id e) (A₂.submatrix id e) = cpd3 A₀ A₁ A₂ := by
  ext i j l; simp only [cpd3_apply, submatrix_apply, id_eq]
  exact Equiv.sum_comp e (fun r ↦ A₀ i r * A₁ j r * A₂ l r)

/-- Reindexing the columns of factor matrices by an equivalence preserves `cpd`. -/
theorem cpd_submatrix_equiv [CommSemiring F] {sz : Fin D → ℕ} {r₁ r₂ : ℕ} (e : Fin r₁ ≃ Fin r₂)
    (A : (d : Fin D) → Matrix (Fin (sz d)) (Fin r₂) F) :
    cpd (fun d ↦ (A d).submatrix id e) = cpd A := by
  ext i; simp only [cpd_apply, submatrix_apply, id_eq]
  exact Equiv.sum_comp e (fun r ↦ ∏ d, A d (i d) r)

/-- Any matrix `B` of width `q` splits via `colPrefix p hp B` and `colSuffix p hp B` up to the
canonical column equivalence `Fin (p + (q - p)) ≃ Fin q`. -/
theorem cpd3_colPrefix_add_colSuffix [CommSemiring F] (p : ℕ) (hp : p ≤ q)
    (B₀ : Matrix (Fin k) (Fin q) F) (B₁ : Matrix (Fin m) (Fin q) F)
    (B₂ : Matrix (Fin n) (Fin q) F) :
    cpd3 (colPrefix p hp B₀) (colPrefix p hp B₁) (colPrefix p hp B₂) +
      cpd3 (colSuffix p hp B₀) (colSuffix p hp B₁) (colSuffix p hp B₂) =
      cpd3 B₀ B₁ B₂ := by
  rw [← cpd3_hcat]
  let e : Fin (p + (q - p)) ≃ Fin q := finCongr (Nat.add_sub_of_le hp)
  have hsub : ∀ {a : ℕ} (M : Matrix (Fin a) (Fin q) F),
      hcat (colPrefix p hp M) (colSuffix p hp M) = M.submatrix id e := by
    intro a M; ext i r
    refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r
    · simp only [hcat_castAdd, colPrefix_apply, submatrix_apply, id_eq]; congr 1
    · simp only [hcat_natAdd, colSuffix_apply, submatrix_apply, id_eq]; congr 1
  rw [hsub B₀, hsub B₁, hsub B₂, cpd3_submatrix_equiv]

/-! ### Basis and invertible column extraction helpers -/

private theorem exists_gl_rows_of_finrank_span_eq [Field F] {s : Set (Fin k → F)}
    (hs : Module.finrank F (Submodule.span F s) = k) :
    ∃ Q : GL (Fin k) F, ∀ i : Fin k, Q.1 i ∈ s := by
  classical
  have htop : Submodule.span F s = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hs, Module.finrank_fin_fun])
  let B := Module.Basis.ofSpan (K := F) (V := Fin k → F) htop.ge
  have : Finite ((linearIndepOn_empty F id).extend (Set.empty_subset s)) :=
    B.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 F (Fin k → F))
  have : Fintype ((linearIndepOn_empty F id).extend (Set.empty_subset s)) := Fintype.ofFinite _
  have hcard : Fintype.card ((linearIndepOn_empty F id).extend (Set.empty_subset s)) = k := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fin_fun]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let B' : Module.Basis (Fin k) F (Fin k → F) := B.reindex e.symm
  let M : Matrix (Fin k) (Fin k) F := fun i j ↦ B' i j
  have hsurj : Function.Surjective M.mulVec := B'.linearIndependent.mulVec_surjective
  obtain ⟨R_mat, hR⟩ : ∃ R_mat : Matrix (Fin k) (Fin k) F, M * R_mat = 1 := by
    choose f hf using fun j : Fin k ↦ hsurj (Pi.single j 1)
    refine ⟨Matrix.of fun l j ↦ f j l, ?_⟩; ext i j
    simpa [Matrix.mul_apply, mulVec, dotProduct, Matrix.one_apply, Pi.single_apply,
      eq_comm] using (congrFun (hf j) i).symm
  have hM : IsUnit M := by
    rw [isUnit_iff_isUnit_det]
    exact IsUnit.of_mul_eq_one R_mat.det (by rw [← det_mul, hR, det_one])
  refine ⟨hM.unit, fun i ↦ ?_⟩
  rw [IsUnit.unit_spec]
  exact Module.Basis.ofSpan_subset htop.ge ⟨e i, by simp [M, B', B]⟩

private theorem isUnit_transpose_of_gl [CommRing F] (Q : GL (Fin k) F) : IsUnit (Q.1ᵀ) := by
  rw [isUnit_iff_isUnit_det, det_transpose]
  exact (isUnit_iff_isUnit_det _).mp Q.isUnit

private theorem exists_col_equiv_gl_of_rank_eq [Field F] {C₀ : Matrix (Fin k) (Fin R') F}
    (hC₀ : C₀.rank = k) :
    ∃ (_ : k ≤ R') (σ : Fin (k + (R' - k)) ≃ Fin R') (A₀ : GL (Fin k) F)
      (B₀ : Matrix (Fin k) (Fin (R' - k)) F),
      C₀.submatrix id σ = hcat A₀.1 B₀ := by
  classical
  have hcol : Module.finrank F (Submodule.span F (Set.range C₀.col)) = k := by
    rwa [← C₀.rank_eq_finrank_span_cols]
  obtain ⟨Q, hQ⟩ := exists_gl_rows_of_finrank_span_eq hcol
  choose c hc using hQ
  have hli_Q : LinearIndependent F Q.1.row := by
    rw [← Matrix.vecMul_injective_iff]; intro u v huv
    have h1 := congrArg (fun w ↦ Matrix.vecMul w (Q⁻¹).1) huv
    simpa [Matrix.vecMul_vecMul, Units.mul_inv] using h1
  have hcinj : Function.Injective c := fun i j hij ↦
    hli_Q.injective (by change Q.1 i = Q.1 j; rw [← hc i, ← hc j, hij])
  let cEmb : Fin k ↪ Fin R' := ⟨c, hcinj⟩
  let s : Finset (Fin R') := Finset.univ.map cEmb
  have hscard : s.card = k := by simp [s]
  have hR : k ≤ R' := by
    simpa [hscard] using Finset.card_le_univ s
  have hcompl : Fintype.card {r : Fin R' // r ∉ s} = R' - k := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hscard]
  let eCompl : Fin (R' - k) ≃ {r : Fin R' // r ∉ s} := (Fintype.equivFinOfCardEq hcompl).symm
  let f : Fin (k + (R' - k)) → Fin R' := Fin.addCases c (fun j ↦ (eCompl j).1)
  have hfinj : Function.Injective f := by
    intro x y
    refine Fin.addCases (fun i₁ ↦ ?_) (fun j₁ ↦ ?_) x
    · refine Fin.addCases (fun i₂ hxy ↦ ?_) (fun j₂ hxy ↦ ?_) y
      · simp only [f, Fin.addCases_left] at hxy
        exact congrArg (Fin.castAdd (R' - k)) (hcinj hxy)
      · simp only [f, Fin.addCases_left, Fin.addCases_right] at hxy
        exact False.elim ((eCompl j₂).2 (Finset.mem_map.mpr ⟨i₁, Finset.mem_univ i₁, hxy⟩))
    · refine Fin.addCases (fun i₂ hxy ↦ ?_) (fun j₂ hxy ↦ ?_) y
      · simp only [f, Fin.addCases_left, Fin.addCases_right] at hxy
        exact False.elim ((eCompl j₁).2 (Finset.mem_map.mpr ⟨i₂, Finset.mem_univ i₂, hxy.symm⟩))
      · simp only [f, Fin.addCases_right] at hxy
        exact congrArg (Fin.natAdd k) (eCompl.injective (Subtype.ext hxy))
  have hfcard : Fintype.card (Fin (k + (R' - k))) = Fintype.card (Fin R') := by
    simp [Nat.add_sub_of_le hR]
  let σ : Fin (k + (R' - k)) ≃ Fin R' :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hfinj, hfcard⟩)
  let A₀ : GL (Fin k) F := (isUnit_transpose_of_gl Q).unit
  let B₀ : Matrix (Fin k) (Fin (R' - k)) F := fun i j ↦ C₀ i (eCompl j).1
  refine ⟨hR, σ, A₀, B₀, ?_⟩; ext i r
  refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) r
  · simp only [submatrix_apply, id_eq, hcat_castAdd]; dsimp [σ, f, A₀]
    rw [Fin.addCases_left]; exact congrFun (hc j) i
  · simp only [submatrix_apply, id_eq, hcat_natAdd]; dsimp [σ, f, B₀]; simp

/-! ### Section 3: Concise factor-matrix splitting and slice isolation -/

/-- If an axis-0 concise 3D tensor `T` equals `cpd3 M₀ M₁ M₂`, then the mode-0 factor matrix `M₀`
has full row-rank `k`. -/
theorem rank_left_eq_of_isAxis0Concise_cpd3 [Field F] {T : Tensor3 k m n F}
    (hT : IsAxis0Concise T) {M₀ : Matrix (Fin k) (Fin R) F}
    {M₁ : Matrix (Fin m) (Fin R) F} {M₂ : Matrix (Fin n) (Fin R) F}
    (hcpd : T = cpd3 M₀ M₁ M₂) :
    M₀.rank = k := by
  have hli : LinearIndependent F M₀.row := by
    rw [Fintype.linearIndependent_iff]; intro v hv
    refine Fintype.linearIndependent_iff.mp ((isAxis0Concise_iff_linearIndependent T).mp hT) v ?_
    change contractMode0 v T = 0; rw [hcpd, contractMode0_cpd3]; ext j l
    have hsum : ∀ r : Fin R, (∑ i : Fin k, v i * M₀ i r) = 0 := fun r ↦ by
      simpa [M₀.row_def] using congrFun hv r
    simp [hsum]
  simpa using hli.rank_matrix

/-- If an axis-0 concise `D`-dimensional tensor `T` equals `cpd M`, then the mode-0 factor matrix
`M 0` has full row-rank `sz 0`. -/
theorem rank_zero_eq_of_isAxisConcise_cpd [NeZero D] [Field F] {sz : Fin D → ℕ}
    {T : Tensor D sz F} (hT : IsAxisConcise 0 T)
    {M : (d : Fin D) → Matrix (Fin (sz d)) (Fin R) F} (hcpd : T = cpd M) :
    (M 0).rank = sz 0 := by
  have hli : LinearIndependent F (M 0).row := by
    rw [Fintype.linearIndependent_iff]; intro v hv
    have hliT := (isAxisConcise_iff_linearIndependent_axisSlice 0 T).mp hT
    refine Fintype.linearIndependent_iff.mp hliT v ?_; ext i
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, axisSlice_apply, hcpd, cpd_apply,
      Finset.mul_sum, Pi.zero_apply]
    rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun r _ ↦ ?_
    let P : F := ∏ d' : {x : Fin D // x ≠ 0}, M d'.1 (i d') r
    have hP : ∀ j : Fin (sz 0),
        (∏ d ∈ Finset.univ.erase (0 : Fin D),
          M d (if h : d = 0 then Fin.cast (congrArg sz h.symm) j else i ⟨d, h⟩) r) = P := fun j ↦ by
      symm
      refine Finset.prod_bij (fun (d' : {x : Fin D // x ≠ 0}) _ ↦ d'.1)
        (fun d' _ ↦ Finset.mem_erase.mpr ⟨d'.2, Finset.mem_univ _⟩)
        (fun _ _ _ _ h ↦ Subtype.ext h)
        (fun x hx ↦ ⟨⟨x, (Finset.mem_erase.mp hx).1⟩, Finset.mem_univ _, rfl⟩)
        (fun d' _ ↦ by simp [d'.2])
    have hprod : ∀ j : Fin (sz 0),
        v j * (∏ d : Fin D, M d (if h : d = 0 then Fin.cast (congrArg sz h.symm) j else i ⟨d, h⟩)
          r) = (v j * M 0 j r) * P := fun j ↦ by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (0 : Fin D)), hP j,
        dite_eq_left rfl, Fin.cast_refl, id_eq, mul_assoc]
    have hsum : (∑ j : Fin (sz 0), v j * M 0 j r) = 0 := by
      simpa [(M 0).row_def] using congrFun hv r
    simp_rw [hprod, ← Finset.sum_mul, hsum, zero_mul]
  simpa using hli.rank_matrix

/-- For an axis-0 concise 3D tensor `T` of shape `k × m × n`, `HasRank3AtMost T (k + p)` holds if
and only if `T` admits a width-`(k + p)` decomposition whose leading `k × k` block `A₀` on axis 0 is
invertible (`A₀ ∈ GL(Fin k, F)`). -/
theorem hasRank3AtMost_add_iff_exists_invertible_split [Field F] {T : Tensor3 k m n F}
    (hT : IsAxis0Concise T) (p : ℕ) :
    HasRank3AtMost T (k + p) ↔
      ∃ (A₀ : GL (Fin k) F) (B₀ : Matrix (Fin k) (Fin p) F)
        (A₁ : Matrix (Fin m) (Fin k) F) (B₁ : Matrix (Fin m) (Fin p) F)
        (A₂ : Matrix (Fin n) (Fin k) F) (B₂ : Matrix (Fin n) (Fin p) F),
        T = cpd3 (hcat A₀.1 B₀) (hcat A₁ B₁) (hcat A₂ B₂) := by
  constructor
  · rintro ⟨M₀, M₁, M₂, hcpd⟩
    obtain ⟨_, σ, A₀, B₀', hM₀⟩ :=
      exists_col_equiv_gl_of_rank_eq (rank_left_eq_of_isAxis0Concise_cpd3 hT hcpd)
    let e : Fin p ≃ Fin (k + p - k) := finCongr (Nat.add_sub_cancel_left k p).symm
    let A₁ : Matrix (Fin m) (Fin k) F := fun j r ↦ M₁ j (σ (Fin.castAdd (k + p - k) r))
    let B₁' : Matrix (Fin m) (Fin (k + p - k)) F := fun j r ↦ M₁ j (σ (Fin.natAdd k r))
    let A₂ : Matrix (Fin n) (Fin k) F := fun l r ↦ M₂ l (σ (Fin.castAdd (k + p - k) r))
    let B₂' : Matrix (Fin n) (Fin (k + p - k)) F := fun l r ↦ M₂ l (σ (Fin.natAdd k r))
    refine ⟨A₀, B₀'.submatrix id e, A₁, B₁'.submatrix id e, A₂, B₂'.submatrix id e, ?_⟩
    rw [hcpd, ← cpd3_submatrix_equiv σ M₀ M₁ M₂, hM₀, cpd3_hcat]
    have hsplit₁ : M₁.submatrix id σ = hcat A₁ B₁' := by
      ext j r; refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r <;> simp [hcat, A₁, B₁']
    have hsplit₂ : M₂.submatrix id σ = hcat A₂ B₂' := by
      ext l r; refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r <;> simp [hcat, A₂, B₂']
    rw [hsplit₁, hsplit₂, cpd3_hcat]
    exact congrArg (cpd3 A₀.1 A₁ A₂ + ·) (cpd3_submatrix_equiv e B₀' B₁' B₂').symm
  · rintro ⟨A₀, B₀, A₁, B₁, A₂, B₂, rfl⟩
    exact ⟨hcat A₀.1 B₀, hcat A₁ B₁, hcat A₂ B₂, rfl⟩

/-- For an axis-0 concise 3D tensor `T` of shape `k × m × n` and rank threshold `R ≥ k`,
`HasRank3AtMost T R` holds if and only if `T` admits a factor-matrix splitting
`[[[A₀ | B₀], [A₁ | B₁], [A₂ | B₂]]]` with `A₀ ∈ GL(Fin k, F)` and `B_d` of width `R - k`. -/
theorem hasRank3AtMost_iff_exists_invertible_split [Field F] {T : Tensor3 k m n F}
    (hT : IsAxis0Concise T) {R : ℕ} (hR : k ≤ R) :
    HasRank3AtMost T R ↔
      ∃ (A₀ : GL (Fin k) F) (B₀ : Matrix (Fin k) (Fin (R - k)) F)
        (A₁ : Matrix (Fin m) (Fin k) F) (B₁ : Matrix (Fin m) (Fin (R - k)) F)
        (A₂ : Matrix (Fin n) (Fin k) F) (B₂ : Matrix (Fin n) (Fin (R - k)) F),
        T = cpd3 (hcat A₀.1 B₀) (hcat A₁ B₁) (hcat A₂ B₂) := by
  simpa [Nat.add_sub_of_le hR] using hasRank3AtMost_add_iff_exists_invertible_split hT (R - k)

/-- General `D`-dimensional factor-matrix splitting for an axis-0 concise tensor `T` at rank
threshold `R ≥ sz 0`. -/
theorem hasRankAtMost_iff_exists_invertible_split [NeZero D] [Field F] {sz : Fin D → ℕ}
    {T : Tensor D sz F} (hT : IsAxisConcise 0 T) {R : ℕ} (hR : sz 0 ≤ R) :
    HasRankAtMost T R ↔
      ∃ (A : (d : Fin D) → Matrix (Fin (sz d)) (Fin (sz 0)) F)
        (B : (d : Fin D) → Matrix (Fin (sz d)) (Fin (R - sz 0)) F),
        IsUnit (A 0) ∧ T = cpd (fun d ↦ hcat (A d) (B d)) := by
  constructor
  · rintro ⟨M, hcpd⟩
    obtain ⟨_, σ, A₀, B₀, hM₀⟩ :=
      exists_col_equiv_gl_of_rank_eq (rank_zero_eq_of_isAxisConcise_cpd hT hcpd)
    let A : (d : Fin D) → Matrix (Fin (sz d)) (Fin (sz 0)) F :=
      fun d i r ↦ M d i (σ (Fin.castAdd (R - sz 0) r))
    let B : (d : Fin D) → Matrix (Fin (sz d)) (Fin (R - sz 0)) F :=
      fun d i r ↦ M d i (σ (Fin.natAdd (sz 0) r))
    have hA0 : A 0 = A₀.1 := by
      ext i r; simpa [A] using congrFun (congrFun hM₀ i) (Fin.castAdd (R - sz 0) r)
    refine ⟨A, B, hA0 ▸ A₀.isUnit, ?_⟩
    rw [hcpd, ← cpd_submatrix_equiv σ M]; congr 1; ext d i r
    refine Fin.addCases (fun r₁ ↦ ?_) (fun r₂ ↦ ?_) r <;> simp [hcat, A, B]
  · rintro ⟨A, B, -, rfl⟩
    let e : Fin R ≃ Fin (sz 0 + (R - sz 0)) := finCongr (Nat.add_sub_of_le hR).symm
    exact ⟨fun d ↦ (hcat (A d) (B d)).submatrix id e,
      (cpd_submatrix_equiv e (fun d ↦ hcat (A d) (B d))).symm⟩

/-- Mode-0 action of $Q = A_0^{-1}$ normalizes
$T = [[[A_0 \mid B_0], [A_1 \mid B_1], [A_2 \mid B_2]]]$ into
$[[I, A_1, A_2]] + [[Q B_0, B_1, B_2]]$. -/
theorem mulMode0_inv_eq_add_cpd3 [CommRing F]
    (A₀ : GL (Fin k) F) (B₀ : Matrix (Fin k) (Fin p) F)
    (A₁ : Matrix (Fin m) (Fin k) F) (B₁ : Matrix (Fin m) (Fin p) F)
    (A₂ : Matrix (Fin n) (Fin k) F) (B₂ : Matrix (Fin n) (Fin p) F) :
    mulMode0 (A₀⁻¹).1 (cpd3 (hcat A₀.1 B₀) (hcat A₁ B₁) (hcat A₂ B₂)) =
      cpd3 1 A₁ A₂ + cpd3 ((A₀⁻¹).1 * B₀) B₁ B₂ := by
  rw [cpd3_hcat, mulMode0_add, mulMode0_cpd3, mulMode0_cpd3, Units.inv_mul]

/-- The `i`-th axis-0 slice of `cpd3 1 A₁ A₂` is the outer product of the `i`-th columns of `A₁`
and `A₂`. -/
@[simp] theorem cpd3_one_apply_slice [CommSemiring F]
    (A₁ : Matrix (Fin m) (Fin k) F) (A₂ : Matrix (Fin n) (Fin k) F) (i : Fin k) :
    cpd3 (1 : Matrix (Fin k) (Fin k) F) A₁ A₂ i =
      Matrix.vecMulVec (fun j ↦ A₁ j i) (fun l ↦ A₂ l i) := by
  ext j l; simp [cpd3_apply, Matrix.one_apply, Matrix.vecMulVec_apply]

/-- Mode-0 contraction of `cpd3 1 B₁ B₂` with a vector `x : Fin p → F`. -/
theorem contractMode0_cpd3_one [CommSemiring F] (x : Fin p → F)
    (B₁ : Matrix (Fin m) (Fin p) F) (B₂ : Matrix (Fin n) (Fin p) F) :
    contractMode0 x (cpd3 (1 : Matrix (Fin p) (Fin p) F) B₁ B₂) =
      fun j l ↦ ∑ r : Fin p, x r * B₁ j r * B₂ l r := by
  ext j l; rw [contractMode0_cpd3]; simp [Matrix.one_apply]

/-- The `i`-th axis-0 slice of `cpd3 X B₁ B₂` equals `contractMode0 (X i) (cpd3 1 B₁ B₂)`. -/
theorem cpd3_apply_eq_contractMode0_cpd3_one [CommSemiring F]
    (X : Matrix (Fin k) (Fin p) F) (B₁ : Matrix (Fin m) (Fin p) F)
    (B₂ : Matrix (Fin n) (Fin p) F) (i : Fin k) :
    cpd3 X B₁ B₂ i = contractMode0 (X i) (cpd3 1 B₁ B₂) := by
  rw [contractMode0_cpd3_one]; rfl

/-- The `i`-th axis-0 slice of `mulMode0 M T` equals `contractMode0 (M i) T`. -/
theorem mulMode0_apply_eq_contractMode0 [CommSemiring F]
    (M : Matrix (Fin r₁) (Fin k) F) (T : Tensor3 k m n F) (i : Fin r₁) :
    mulMode0 M T i = contractMode0 (M i) T := by
  ext j l; simp [mulMode0_apply, contractMode0_apply]

/-- Axis-0 slice isolation equation: for $T = [[[A_0 \mid B_0], [A_1 \mid B_1], [A_2 \mid B_2]]]$,
$Q = A_0^{-1}$, and $X = Q B_0$, each row $i$ satisfies
$Q_{i,:} \times_0 T - [[X_{i,:}, B_1, B_2]] = (A_1)_{:,i} \otimes (A_2)_{:,i}$. -/
theorem contractMode0_inv_sub_eq_vecMulVec [CommRing F]
    (A₀ : GL (Fin k) F) (B₀ : Matrix (Fin k) (Fin p) F)
    (A₁ : Matrix (Fin m) (Fin k) F) (B₁ : Matrix (Fin m) (Fin p) F)
    (A₂ : Matrix (Fin n) (Fin k) F) (B₂ : Matrix (Fin n) (Fin p) F) (i : Fin k) :
    contractMode0 ((A₀⁻¹).1 i) (cpd3 (hcat A₀.1 B₀) (hcat A₁ B₁) (hcat A₂ B₂)) -
      contractMode0 (((A₀⁻¹).1 * B₀) i) (cpd3 1 B₁ B₂) =
      Matrix.vecMulVec (fun j ↦ A₁ j i) (fun l ↦ A₂ l i) := by
  rw [← mulMode0_apply_eq_contractMode0, mulMode0_inv_eq_add_cpd3, Pi.add_apply,
    cpd3_one_apply_slice, cpd3_apply_eq_contractMode0_cpd3_one, add_sub_cancel_right]

/-! ### Solution set $S$ and span dimension characterization -/

/-- The rank-1 slice-difference solution set
$S := \{(q, x) \in F^k \times F^p \mid \exists a_1 \in F^m,\, a_2 \in F^n,\;
q \times_0 T - [[x, B_1, B_2]] = a_1 \otimes a_2\}$ for fixed `B₁, B₂`. -/
def cpdSolSet [CommRing F] (T : Tensor3 k m n F)
    (B₁ : Matrix (Fin m) (Fin p) F) (B₂ : Matrix (Fin n) (Fin p) F) :
    Set ((Fin k → F) × (Fin p → F)) :=
  {qx | ∃ (a₁ : Fin m → F) (a₂ : Fin n → F),
    contractMode0 qx.1 T - contractMode0 qx.2 (cpd3 1 B₁ B₂) = Matrix.vecMulVec a₁ a₂}

/-- Definitional expansion of `cpdSolSet`. -/
theorem cpdSolSet_def [CommRing F] (T : Tensor3 k m n F)
    (B₁ : Matrix (Fin m) (Fin p) F) (B₂ : Matrix (Fin n) (Fin p) F) :
    cpdSolSet T B₁ B₂ =
      {qx | ∃ (a₁ : Fin m → F) (a₂ : Fin n → F),
        contractMode0 qx.1 T - contractMode0 qx.2 (cpd3 1 B₁ B₂) = Matrix.vecMulVec a₁ a₂} := rfl

/-- Membership characterization for `cpdSolSet`. -/
@[simp] theorem mem_cpdSolSet [CommRing F] (T : Tensor3 k m n F)
    (B₁ : Matrix (Fin m) (Fin p) F) (B₂ : Matrix (Fin n) (Fin p) F)
    (qx : (Fin k → F) × (Fin p → F)) :
    qx ∈ cpdSolSet T B₁ B₂ ↔
      ∃ (a₁ : Fin m → F) (a₂ : Fin n → F),
        contractMode0 qx.1 T - contractMode0 qx.2 (cpd3 1 B₁ B₂) = Matrix.vecMulVec a₁ a₂ :=
  Iff.rfl

/-- For an axis-0 concise 3D tensor `T`, `HasRank3AtMost T (k + p)` holds if and only if there
exist factor matrices `B₁ ∈ F^{m × p}` and `B₂ ∈ F^{n × p}` such that the first-coordinate
projection of `cpdSolSet T B₁ B₂` spans a `k`-dimensional subspace of `F^k`. -/
theorem hasRank3AtMost_add_iff_exists_finrank_span_cpdSolSet [Field F] {T : Tensor3 k m n F}
    (hT : IsAxis0Concise T) (p : ℕ) :
    HasRank3AtMost T (k + p) ↔
      ∃ (B₁ : Matrix (Fin m) (Fin p) F) (B₂ : Matrix (Fin n) (Fin p) F),
        Module.finrank F (Submodule.span F (Prod.fst '' cpdSolSet T B₁ B₂)) = k := by
  rw [hasRank3AtMost_add_iff_exists_invertible_split hT p]
  constructor
  · rintro ⟨A₀, B₀, A₁, B₁, A₂, B₂, rfl⟩
    refine ⟨B₁, B₂, ?_⟩
    let Q : GL (Fin k) F := A₀⁻¹
    have hsub : Set.range Q.1.row ⊆ Prod.fst '' cpdSolSet
        (cpd3 (hcat A₀.1 B₀) (hcat A₁ B₁) (hcat A₂ B₂)) B₁ B₂ := by
      rintro _ ⟨i, rfl⟩
      exact ⟨(Q.1 i, (Q.1 * B₀) i), ⟨fun j ↦ A₁ j i, fun l ↦ A₂ l i,
        contractMode0_inv_sub_eq_vecMulVec A₀ B₀ A₁ B₁ A₂ B₂ i⟩, rfl⟩
    have hQrank : Module.finrank F (Submodule.span F (Set.range Q.1.row)) = k := by
      rw [← Q.1.rank_eq_finrank_span_row, Matrix.rank_unit Q, Fintype.card_fin]
    exact le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F))
      (hQrank.symm.trans_le (Submodule.finrank_mono (Submodule.span_mono hsub)))
  · rintro ⟨B₁, B₂, hdim⟩
    obtain ⟨Q, hQ⟩ := exists_gl_rows_of_finrank_span_eq hdim
    choose qx hqx hqxfst using hQ
    choose a₁ a₂ ha using fun i : Fin k ↦ hqx i
    let A₀ : GL (Fin k) F := Q⁻¹
    let X : Matrix (Fin k) (Fin p) F := fun i ↦ (qx i).2
    let B₀ : Matrix (Fin k) (Fin p) F := A₀.1 * X
    let A₁ : Matrix (Fin m) (Fin k) F := fun j i ↦ a₁ i j
    let A₂ : Matrix (Fin n) (Fin k) F := fun l i ↦ a₂ i l
    refine ⟨A₀, B₀, A₁, B₁, A₂, B₂, ?_⟩
    have hQmul : mulMode0 Q.1 T =
        cpd3 (1 : Matrix (Fin k) (Fin k) F) A₁ A₂ + cpd3 X B₁ B₂ := by
      ext i j l
      have hslice : mulMode0 Q.1 T i =
          (cpd3 (1 : Matrix (Fin k) (Fin k) F) A₁ A₂ + cpd3 X B₁ B₂) i := by
        rw [mulMode0_apply_eq_contractMode0, Pi.add_apply, cpd3_one_apply_slice,
          cpd3_apply_eq_contractMode0_cpd3_one, ← hqxfst i]
        exact sub_eq_iff_eq_add.mp (ha i)
      exact congrFun (congrFun hslice j) l
    calc T = mulMode0 A₀.1 (mulMode0 Q.1 T) := by
          rw [mulMode0_mulMode0, Units.inv_mul, mulMode0_one]
      _ = mulMode0 A₀.1 (cpd3 1 A₁ A₂ + cpd3 X B₁ B₂) := by rw [hQmul]
      _ = cpd3 A₀.1 A₁ A₂ + cpd3 B₀ B₁ B₂ := by
          rw [mulMode0_add, mulMode0_cpd3, mulMode0_cpd3, Matrix.mul_one]
      _ = cpd3 (hcat A₀.1 B₀) (hcat A₁ B₁) (hcat A₂ B₂) := (cpd3_hcat A₀.1 B₀ A₁ B₁ A₂ B₂).symm

/-- For an axis-0 concise 3D tensor `T` and rank threshold `R ≥ k`, `HasRank3AtMost T R` holds if
and only if there exist `B₁ ∈ F^{m × (R - k)}` and `B₂ ∈ F^{n × (R - k)}` such that the
first-coordinate projection of `cpdSolSet T B₁ B₂` spans a `k`-dimensional subspace of `F^k`. -/
theorem hasRank3AtMost_iff_exists_finrank_span_cpdSolSet [Field F] {T : Tensor3 k m n F}
    (hT : IsAxis0Concise T) {R : ℕ} (hR : k ≤ R) :
    HasRank3AtMost T R ↔
      ∃ (B₁ : Matrix (Fin m) (Fin (R - k)) F) (B₂ : Matrix (Fin n) (Fin (R - k)) F),
        Module.finrank F (Submodule.span F (Prod.fst '' cpdSolSet T B₁ B₂)) = k := by
  simpa [Nat.add_sub_of_le hR] using hasRank3AtMost_add_iff_exists_finrank_span_cpdSolSet hT (R - k)

/-! ### Characterization of rank $\le 1$ by axis-$d$ rank $\le 1$ -/

private theorem exists_smul_of_finrank_span_range_le_one {V : Type*} [Field F]
    [AddCommGroup V] [Module F V] {a : ℕ} {f : Fin a → V}
    (h : Module.finrank F (Submodule.span F (Set.range f)) ≤ 1)
    {i₀ : Fin a} (hi₀ : f i₀ ≠ 0) :
    ∃ c : Fin a → F, ∀ i : Fin a, f i = c i • f i₀ := by
  have : Module.Finite F (Submodule.span F (Set.range f)) :=
    Module.Finite.span_of_finite F (Set.finite_range f)
  have hsub : Submodule.span F ({f i₀} : Set V) ≤ Submodule.span F (Set.range f) :=
    Submodule.span_mono (Set.singleton_subset_iff.mpr ⟨i₀, rfl⟩)
  have hdim1 := finrank_span_singleton (K := F) hi₀
  have hEq : Submodule.span F ({f i₀} : Set V) = Submodule.span F (Set.range f) :=
    Submodule.eq_of_le_of_finrank_le hsub (by omega)
  have hmem : ∀ i : Fin a, ∃ c : F, c • f i₀ = f i := fun i ↦ by
    rw [← Submodule.mem_span_singleton, hEq]; exact Submodule.subset_span ⟨i, rfl⟩
  choose c hc using hmem
  exact ⟨c, fun i ↦ (hc i).symm⟩

/-- A matrix `M ∈ F^{m × n}` over a field `F` has matrix rank at most `R` if and only if it
factors as `A₁ * A₂ᵀ` for width-`R` matrices `A₁ ∈ F^{m × R}` and `A₂ ∈ F^{n × R}`. -/
theorem matrix_rank_le_iff_exists_mul_transpose [Field F] (M : Matrix (Fin m) (Fin n) F) (R : ℕ) :
    M.rank ≤ R ↔
      ∃ (A₁ : Matrix (Fin m) (Fin R) F) (A₂ : Matrix (Fin n) (Fin R) F), M = A₁ * A₂ᵀ := by
  classical
  constructor
  · intro hrank
    let S : Submodule F (Fin n → F) := Submodule.span F (Set.range M.row)
    let B := Module.Basis.ofVectorSpace F S
    have : Finite (Module.Basis.ofVectorSpaceIndex F S) :=
      B.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 F S)
    have : Fintype (Module.Basis.ofVectorSpaceIndex F S) := Fintype.ofFinite _
    have hcard : Fintype.card (Module.Basis.ofVectorSpaceIndex F S) = M.rank := by
      rw [← Module.finrank_eq_card_basis B, ← M.rank_eq_finrank_span_row]
    let B' : Module.Basis (Fin M.rank) F S := B.reindex (Fintype.equivFinOfCardEq hcard)
    let rowMem (i : Fin m) : S := ⟨M i, Submodule.subset_span ⟨i, rfl⟩⟩
    let C₁ : Matrix (Fin m) (Fin M.rank) F := fun i r ↦ B'.repr (rowMem i) r
    let C₂ : Matrix (Fin n) (Fin M.rank) F := fun j r ↦ (B' r : Fin n → F) j
    let e : Fin R ≃ Fin (M.rank + (R - M.rank)) := finCongr (Nat.add_sub_of_le hrank).symm
    refine ⟨(hcat C₁ 0).submatrix id e, (hcat C₂ 0).submatrix id e, ?_⟩; ext i j
    have hrepr := congrArg Subtype.val (B'.sum_repr (rowMem i)).symm
    rw [Submodule.coe_sum] at hrepr
    have hij : M i j = ∑ r : Fin M.rank, C₁ i r * C₂ j r := by
      simpa [C₁, C₂, Finset.sum_apply] using congrFun hrepr j
    rw [hij, Matrix.mul_apply]; symm; simp only [submatrix_apply, transpose_apply, id_eq]
    rw [e.sum_comp (fun r : Fin (M.rank + (R - M.rank)) ↦ hcat C₁ 0 i r * hcat C₂ 0 j r),
      Fin.sum_univ_add]; simp [hcat]
  · rintro ⟨A₁, A₂, rfl⟩
    exact (Matrix.rank_mul_le_left A₁ A₂ᵀ).trans (Matrix.rank_le_width A₁)

/-- A matrix `M ∈ F^{m × n}` over a field `F` has matrix rank at most `R` if and only if it equals
a sum of `R` vector outer products (`vecMulVec`). -/
theorem matrix_rank_le_iff_exists_sum_vecMulVec [Field F] (M : Matrix (Fin m) (Fin n) F) (R : ℕ) :
    M.rank ≤ R ↔
      ∃ (a₁ : Fin R → Fin m → F) (a₂ : Fin R → Fin n → F),
        M = ∑ r : Fin R, Matrix.vecMulVec (a₁ r) (a₂ r) := by
  rw [matrix_rank_le_iff_exists_mul_transpose]
  constructor
  · rintro ⟨A₁, A₂, rfl⟩
    refine ⟨fun r i ↦ A₁ i r, fun r j ↦ A₂ j r, ?_⟩
    ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]
  · rintro ⟨a₁, a₂, rfl⟩
    refine ⟨Matrix.of fun i r ↦ a₁ r i, Matrix.of fun j r ↦ a₂ r j, ?_⟩
    ext i j; simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- A matrix `M ∈ F^{m × n}` over a field `F` is a single vector outer product `vecMulVec a₁ a₂`
if and only if `M.rank ≤ 1`. -/
theorem exists_vecMulVec_iff_rank_le_one [Field F] (M : Matrix (Fin m) (Fin n) F) :
    (∃ (a₁ : Fin m → F) (a₂ : Fin n → F), M = Matrix.vecMulVec a₁ a₂) ↔ M.rank ≤ 1 := by
  constructor
  · rintro ⟨a₁, a₂, rfl⟩; exact Matrix.rank_vecMulVec_le a₁ a₂
  · intro hrank
    by_cases hM : M = 0
    · refine ⟨0, 0, ?_⟩; ext i j; simp [hM, Matrix.vecMulVec_apply]
    · have hex : ∃ i₀ : Fin m, M i₀ ≠ 0 := by by_contra! h0; exact hM (funext h0)
      rcases hex with ⟨i₀, hi₀⟩; rw [M.rank_eq_finrank_span_row] at hrank
      obtain ⟨c, hc⟩ := exists_smul_of_finrank_span_range_le_one hrank hi₀
      refine ⟨c, M i₀, ?_⟩; ext i j; simpa [Matrix.vecMulVec_apply] using congrFun (hc i) j

/-- Over a field `F`, the solution set `cpdSolSet T B₁ B₂` coincides with the set of pairs `(q, x)`
for which `contractMode0 q T - contractMode0 x (cpd3 1 B₁ B₂)` has matrix rank at most `1`. -/
theorem cpdSolSet_eq_rank_le_one [Field F] (T : Tensor3 k m n F)
    (B₁ : Matrix (Fin m) (Fin p) F) (B₂ : Matrix (Fin n) (Fin p) F) :
    cpdSolSet T B₁ B₂ =
      {qx | (contractMode0 qx.1 T - contractMode0 qx.2 (cpd3 1 B₁ B₂)).rank ≤ 1} := by
  ext qx; simp [cpdSolSet, exists_vecMulVec_iff_rank_le_one]

/-- Over a field `F`, a 3D tensor `T` has rank at most `1` if and only if its axis-`d` rank is at
most `1` for all `d ∈ {0, 1, 2}`. -/
theorem hasRank3AtMost_one_iff_axisRank_le_one [Field F] (T : Tensor3 k m n F) :
    HasRank3AtMost T 1 ↔ axisRank0 T ≤ 1 ∧ axisRank1 T ≤ 1 ∧ axisRank2 T ≤ 1 := by
  constructor
  · intro h
    have hr : rank3 T ≤ 1 := (rank3_le_iff T 1).mpr h
    exact ⟨(axisRank0_le_rank3 T).trans hr, (axisRank1_le_rank3 T).trans hr,
      (axisRank2_le_rank3 T).trans hr⟩
  · rintro ⟨h0, h1, _⟩
    by_cases hT : T = 0
    · subst hT; exact HasRank3AtMost.zero.mono (Nat.zero_le 1)
    · have hex : ∃ (i₀ : Fin k) (j₀ : Fin m) (l₀ : Fin n), T i₀ j₀ l₀ ≠ 0 := by
        by_contra! hzero; apply hT; ext i j l; exact hzero i j l
      rcases hex with ⟨i₀, j₀, l₀, hne⟩
      have hi₀ : slice0 T i₀ ≠ 0 := fun h ↦ hne (congrFun (congrFun h j₀) l₀)
      have hj₀ : slice1 T j₀ ≠ 0 := fun h ↦ hne (congrFun (congrFun h i₀) l₀)
      obtain ⟨a, ha⟩ := exists_smul_of_finrank_span_range_le_one h0 hi₀
      obtain ⟨b, hb⟩ := exists_smul_of_finrank_span_range_le_one h1 hj₀
      have hTeq : T = outer3 a b (fun l ↦ T i₀ j₀ l) := by
        ext i j l
        have h1' : T i j l = a i * T i₀ j l := congrFun (congrFun (ha i) j) l
        have h2' : T i₀ j l = b j * T i₀ j₀ l := congrFun (congrFun (hb j) i₀) l
        rw [h1', h2', outer3_apply, mul_assoc]
      rw [hTeq]; exact HasRank3AtMost.outer3 a b (fun l ↦ T i₀ j₀ l)

/-- Over a field `F`, `rank3 T ≤ 1` if and only if `axisRank0 T ≤ 1`, `axisRank1 T ≤ 1`, and
`axisRank2 T ≤ 1`. -/
theorem rank3_le_one_iff_axisRank_le_one [Field F] (T : Tensor3 k m n F) :
    rank3 T ≤ 1 ↔ axisRank0 T ≤ 1 ∧ axisRank1 T ≤ 1 ∧ axisRank2 T ≤ 1 := by
  rw [rank3_le_iff, hasRank3AtMost_one_iff_axisRank_le_one]

/-! ### Section 3.1: Nonzero/zero entry counts and pruning functions `pruneG` and `pruneF` -/

/-- Number of nonzero entries $\mathrm{nnz}(u)$ of a vector `u : Fin R' → F`. -/
noncomputable def vecNNZ [Zero F] (u : Fin R' → F) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin R' ↦ u i ≠ 0)).card

/-- Number of zero entries $\mathrm{nz}(u)$ of a vector `u : Fin R' → F`. -/
noncomputable def vecNZ [Zero F] (u : Fin R' → F) : ℕ := by
  classical exact (Finset.univ.filter (fun i : Fin R' ↦ u i = 0)).card

/-- Definitional expansion of `vecNNZ`. -/
theorem vecNNZ_def [Zero F] [DecidableEq F] (u : Fin R' → F) :
    vecNNZ u = (Finset.univ.filter (fun i : Fin R' ↦ u i ≠ 0)).card := by
  unfold vecNNZ; congr 2

/-- Definitional expansion of `vecNZ`. -/
theorem vecNZ_def [Zero F] [DecidableEq F] (u : Fin R' → F) :
    vecNZ u = (Finset.univ.filter (fun i : Fin R' ↦ u i = 0)).card := by
  unfold vecNZ; congr 2

/-- The number of nonzero entries of `u : Fin R' → F` is at most `R'`. -/
theorem vecNNZ_le [Zero F] (u : Fin R' → F) : vecNNZ u ≤ R' := by
  classical simpa [vecNNZ_def] using
    Finset.card_le_univ (Finset.univ.filter (fun i : Fin R' ↦ u i ≠ 0))

/-- The number of zero entries of `u : Fin R' → F` is at most `R'`. -/
theorem vecNZ_le [Zero F] (u : Fin R' → F) : vecNZ u ≤ R' := by
  classical simpa [vecNZ_def] using
    Finset.card_le_univ (Finset.univ.filter (fun i : Fin R' ↦ u i = 0))

/-- For any `u : Fin R' → F`, `vecNNZ u + vecNZ u = R'`. -/
theorem vecNNZ_add_vecNZ [Zero F] (u : Fin R' → F) : vecNNZ u + vecNZ u = R' := by
  classical
  rw [vecNNZ_def, vecNZ_def, add_comm,
    Finset.card_filter_add_card_filter_not (fun i : Fin R' ↦ u i = 0), Finset.card_fin]

/-- The number of zero entries of `u : Fin R' → F` equals `R' - vecNNZ u`. -/
theorem vecNZ_eq_sub_vecNNZ [Zero F] (u : Fin R' → F) : vecNZ u = R' - vecNNZ u := by
  have h := vecNNZ_add_vecNZ u; omega

/-- The number of nonzero entries of `u : Fin R' → F` equals `R' - vecNZ u`. -/
theorem vecNNZ_eq_sub_vecNZ [Zero F] (u : Fin R' → F) : vecNNZ u = R' - vecNZ u := by
  have h := vecNNZ_add_vecNZ u; omega

/-- The zero vector has `0` nonzero entries. -/
@[simp] theorem vecNNZ_zero [Zero F] : vecNNZ (0 : Fin R' → F) = 0 := by
  classical simp [vecNNZ_def]

/-- The zero vector in `Fin R' → F` has `R'` zero entries. -/
@[simp] theorem vecNZ_zero [Zero F] : vecNZ (0 : Fin R' → F) = R' := by
  classical simp [vecNZ_def]

/-- A vector `u : Fin R' → F` has `vecNNZ u = 0` if and only if `u = 0`. -/
theorem vecNNZ_eq_zero_iff [Zero F] (u : Fin R' → F) : vecNNZ u = 0 ↔ u = 0 := by
  classical
  rw [vecNNZ_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  simp [funext_iff]

/-- A vector `u : Fin R' → F` has `0 < vecNNZ u` if and only if `u ≠ 0`. -/
theorem vecNNZ_pos_iff [Zero F] (u : Fin R' → F) : 0 < vecNNZ u ↔ u ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, vecNNZ_eq_zero_iff]

/-- A vector `u : Fin R' → F` has `1 ≤ vecNNZ u` if and only if `u ≠ 0`. -/
theorem one_le_vecNNZ_iff [Zero F] (u : Fin R' → F) : 1 ≤ vecNNZ u ↔ u ≠ 0 :=
  vecNNZ_pos_iff u

/-- Upper-bound pruning function $g_{C_0}(v) := \mathrm{nnz}(v C_0)$ counting the nonzero entries
of the vector-matrix product `v C₀`. -/
noncomputable def pruneG [CommSemiring F] (C₀ : Matrix (Fin k) (Fin R') F) (v : Fin k → F) : ℕ :=
  vecNNZ (Matrix.vecMul v C₀)

/-- Definitional expansion of `pruneG`. -/
theorem pruneG_def [CommSemiring F] (C₀ : Matrix (Fin k) (Fin R') F) (v : Fin k → F) :
    pruneG C₀ v = vecNNZ (Matrix.vecMul v C₀) := rfl

/-- Evaluating `pruneG C₀` at the zero vector gives `0`. -/
@[simp] theorem pruneG_zero [CommSemiring F] (C₀ : Matrix (Fin k) (Fin R') F) :
    pruneG C₀ 0 = 0 := by simp [pruneG]

/-- For every `v : Fin k → F`, `pruneG C₀ v ≤ R'`. -/
theorem pruneG_le [CommSemiring F] (C₀ : Matrix (Fin k) (Fin R') F) (v : Fin k → F) :
    pruneG C₀ v ≤ R' := vecNNZ_le (Matrix.vecMul v C₀)

/-- The complement `R' - pruneG C₀ v` equals the number of zero entries `vecNZ (v C₀)`. -/
theorem sub_pruneG_eq_vecNZ [CommSemiring F] (C₀ : Matrix (Fin k) (Fin R') F) (v : Fin k → F) :
    R' - pruneG C₀ v = vecNZ (Matrix.vecMul v C₀) :=
  (vecNZ_eq_sub_vecNNZ (Matrix.vecMul v C₀)).symm

/-- If `C₀ ∈ F^{k × R'}` has full row-rank `C₀.rank = k`, then `1 ≤ pruneG C₀ v` for `v ≠ 0`. -/
theorem one_le_pruneG_of_ne_zero [Field F] {C₀ : Matrix (Fin k) (Fin R') F}
    (hC₀ : C₀.rank = k) {v : Fin k → F} (hv : v ≠ 0) :
    1 ≤ pruneG C₀ v := by
  rw [pruneG, one_le_vecNNZ_iff]
  have hli : LinearIndependent F C₀.row := by
    rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank,
      ← C₀.rank_eq_finrank_span_row, hC₀, Fintype.card_fin]
  exact fun hzero ↦ hv (Matrix.vecMul_injective_iff.mpr hli (by simpa using hzero))

/-- Lower-bound pruning function
$f_{T; P_1, P_2}(v) := \min_{w \in F^p} \mathrm{rk}(v \times_0 T - [[w, P_1, P_2]])$
for a 3D tensor `T` and fixed prefix factor matrices `P₁ ∈ F^{m × p}` and `P₂ ∈ F^{n × p}`. -/
noncomputable def pruneF [CommRing F] (T : Tensor3 k m n F)
    (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F) (v : Fin k → F) : ℕ :=
  sInf ((fun w : Fin p → F ↦ (contractMode0 v T - contractMode0 w (cpd3 1 P₁ P₂)).rank) '' Set.univ)

/-- Definitional expansion of `pruneF`. -/
theorem pruneF_def [CommRing F] (T : Tensor3 k m n F)
    (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F) (v : Fin k → F) :
    pruneF T P₁ P₂ v =
      sInf ((fun w : Fin p → F ↦ (contractMode0 v T - contractMode0 w (cpd3 1 P₁ P₂)).rank) ''
        Set.univ) := rfl

/-- General `(D + 1)`-dimensional lower-bound pruning function
$f_{T; P}(v) := \min_{w \in F^p} \mathrm{rk}(v \times_0 T - [[w, P_1, \dots, P_D]])$. -/
noncomputable def pruneFD {sz : Fin (D + 1) → ℕ} [CommRing F]
    (T : Tensor (D + 1) sz F) (P : (d : Fin D) → Matrix (Fin (sz d.succ)) (Fin p) F)
    (v : Fin (sz 0) → F) : ℕ :=
  sInf ((fun w : Fin p → F ↦ tensorRank (modeVecContract 0 v T -
    (fun i ↦ ∑ r : Fin p, w r * ∏ d : Fin D, P d (i d) r))) '' Set.univ)

/-- Definitional expansion of `pruneFD`. -/
theorem pruneFD_def {sz : Fin (D + 1) → ℕ} [CommRing F]
    (T : Tensor (D + 1) sz F) (P : (d : Fin D) → Matrix (Fin (sz d.succ)) (Fin p) F)
    (v : Fin (sz 0) → F) :
    pruneFD T P v = sInf ((fun w : Fin p → F ↦ tensorRank (modeVecContract 0 v T -
      (fun i ↦ ∑ r : Fin p, w r * ∏ d : Fin D, P d (i d) r))) '' Set.univ) := rfl

/-- For every candidate vector `w : Fin p → F`, `pruneF T P₁ P₂ v` is bounded above by the matrix
rank of `contractMode0 v T - contractMode0 w (cpd3 1 P₁ P₂)`. -/
theorem pruneF_le_rank_sub [CommRing F] (T : Tensor3 k m n F)
    (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F)
    (v : Fin k → F) (w : Fin p → F) :
    pruneF T P₁ P₂ v ≤ (contractMode0 v T - contractMode0 w (cpd3 1 P₁ P₂)).rank :=
  Nat.sInf_le ⟨w, Set.mem_univ w, rfl⟩

/-- The minimum in `pruneF T P₁ P₂ v` is attained at some vector `w : Fin p → F`. -/
theorem exists_eq_pruneF [CommRing F] (T : Tensor3 k m n F)
    (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F) (v : Fin k → F) :
    ∃ w : Fin p → F,
      (contractMode0 v T - contractMode0 w (cpd3 1 P₁ P₂)).rank = pruneF T P₁ P₂ v := by
  obtain ⟨w, -, hw⟩ := Nat.sInf_mem (s := (fun w : Fin p → F ↦
    (contractMode0 v T - contractMode0 w (cpd3 1 P₁ P₂)).rank) '' Set.univ)
    ⟨(contractMode0 v T - contractMode0 0 (cpd3 1 P₁ P₂)).rank, 0, Set.mem_univ 0, rfl⟩
  exact ⟨w, hw⟩

/-- Evaluating `pruneF T P₁ P₂` at the zero vector `0` gives `0`. -/
@[simp] theorem pruneF_zero [CommRing F] [Nontrivial F] (T : Tensor3 k m n F)
    (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F) :
    pruneF T P₁ P₂ 0 = 0 := by
  apply Nat.eq_zero_of_le_zero; refine (pruneF_le_rank_sub T P₁ P₂ 0 0).trans ?_
  have h0 : contractMode0 (0 : Fin k → F) T -
      contractMode0 (0 : Fin p → F) (cpd3 1 P₁ P₂) = 0 := by ext j l; simp [contractMode0_apply]
  rw [h0, Matrix.rank_zero]

/-- For every `v : Fin k → F`, `pruneF T P₁ P₂ v ≤ n`. -/
theorem pruneF_le_right [CommRing F] [StrongRankCondition F] (T : Tensor3 k m n F)
    (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F) (v : Fin k → F) :
    pruneF T P₁ P₂ v ≤ n := (pruneF_le_rank_sub T P₁ P₂ v 0).trans (Matrix.rank_le_width _)

/-- For every `v : Fin k → F`, `pruneF T P₁ P₂ v ≤ m`. -/
theorem pruneF_le_middle [CommRing F] [StrongRankCondition F] (T : Tensor3 k m n F)
    (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F) (v : Fin k → F) :
    pruneF T P₁ P₂ v ≤ m := (pruneF_le_rank_sub T P₁ P₂ v 0).trans (Matrix.rank_le_height _)

/-! ### Fundamental DFS pruning inequality and compression equivalence -/

/-- The matrix rank of `contractMode0 v (cpd3 C₀ C₁ C₂)` is at most `pruneG C₀ v = nnz(v C₀)`. -/
theorem rank_contractMode0_cpd3_le_pruneG [CommRing F] [StrongRankCondition F]
    (C₀ : Matrix (Fin k) (Fin R') F) (C₁ : Matrix (Fin m) (Fin R') F)
    (C₂ : Matrix (Fin n) (Fin R') F) (v : Fin k → F) :
    (contractMode0 v (cpd3 C₀ C₁ C₂)).rank ≤ pruneG C₀ v := by
  classical
  let u : Fin R' → F := Matrix.vecMul v C₀
  let M : Matrix (Fin R') (Fin n) F := fun r l ↦ u r * C₂ l r
  have hfac : contractMode0 v (cpd3 C₀ C₁ C₂) = C₁ * M := by
    ext j l; rw [contractMode0_cpd3, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    change u r * C₁ j r * C₂ l r = C₁ j r * (u r * C₂ l r); ring
  have hsupp : Function.support M.row ⊆ Finset.univ.filter (fun r : Fin R' ↦ u r ≠ 0) := by
    intro r hr; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    intro hur; apply hr; ext l; change u r * C₂ l r = 0; rw [hur, zero_mul]
  rw [hfac]
  exact (Matrix.rank_mul_le_right C₁ M).trans
    ((Matrix.rank_le_card_of_support_subset M _ hsupp).trans_eq (vecNNZ_def u).symm)

/-- Mode-0 contraction distributes over tensor subtraction. -/
theorem contractMode0_sub [CommRing F] (v : Fin k → F) (T₁ T₂ : Tensor3 k m n F) :
    contractMode0 v (T₁ - T₂) = contractMode0 v T₁ - contractMode0 v T₂ := by
  ext j l; simp [contractMode0_apply, mul_sub, Finset.sum_sub_distrib]

/-- Mode-0 contraction of `cpd3 P₀ P₁ P₂` with `v` equals `contractMode0 (v P₀) (cpd3 1 P₁ P₂)`. -/
theorem contractMode0_cpd3_eq_contractMode0_vecMul [CommSemiring F]
    (v : Fin k → F) (P₀ : Matrix (Fin k) (Fin p) F)
    (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F) :
    contractMode0 v (cpd3 P₀ P₁ P₂) =
      contractMode0 (Matrix.vecMul v P₀) (cpd3 1 P₁ P₂) := by
  rw [contractMode0_cpd3_one, contractMode0_cpd3]; rfl

/-- If $T - [[P_0, P_1, P_2]] = [[C_0, C_1, C_2]]$, then for every $v \in F^k$,
$\mathrm{rk}(v \times_0 T - [[v P_0, P_1, P_2]]) \le g_{C_0}(v)$. -/
theorem rank_contractMode0_sub_le_pruneG [CommRing F] [StrongRankCondition F]
    {T : Tensor3 k m n F} {P₀ : Matrix (Fin k) (Fin p) F}
    {P₁ : Matrix (Fin m) (Fin p) F} {P₂ : Matrix (Fin n) (Fin p) F}
    {C₀ : Matrix (Fin k) (Fin R') F} {C₁ : Matrix (Fin m) (Fin R') F}
    {C₂ : Matrix (Fin n) (Fin R') F}
    (hsplit : T - cpd3 P₀ P₁ P₂ = cpd3 C₀ C₁ C₂) (v : Fin k → F) :
    (contractMode0 v T - contractMode0 (Matrix.vecMul v P₀) (cpd3 1 P₁ P₂)).rank ≤
      pruneG C₀ v := by
  rw [← contractMode0_cpd3_eq_contractMode0_vecMul, ← contractMode0_sub, hsplit]
  exact rank_contractMode0_cpd3_le_pruneG C₀ C₁ C₂ v

/-- If $T - [[P_0, P_1, P_2]] = [[C_0, C_1, C_2]]$, then $f_{T; P_1, P_2}(v) \le g_{C_0}(v)$
pointwise for all $v \in F^k$. -/
theorem pruneF_le_pruneG_of_sub_eq_cpd3 [CommRing F] [StrongRankCondition F]
    {T : Tensor3 k m n F} {P₀ : Matrix (Fin k) (Fin p) F}
    {P₁ : Matrix (Fin m) (Fin p) F} {P₂ : Matrix (Fin n) (Fin p) F}
    {C₀ : Matrix (Fin k) (Fin R') F} {C₁ : Matrix (Fin m) (Fin R') F}
    {C₂ : Matrix (Fin n) (Fin R') F}
    (hsplit : T - cpd3 P₀ P₁ P₂ = cpd3 C₀ C₁ C₂) (v : Fin k → F) :
    pruneF T P₁ P₂ v ≤ pruneG C₀ v :=
  (pruneF_le_rank_sub T P₁ P₂ v (Matrix.vecMul v P₀)).trans
    (rank_contractMode0_sub_le_pruneG hsplit v)

/-- Any horizontal concatenation `[A₀ | S₀]` whose left block `A₀ ∈ GL(Fin k, F)` is invertible
has full row-rank `k`. -/
theorem rank_hcat_gl_left [CommRing F] [StrongRankCondition F]
    (A₀ : GL (Fin k) F) (S₀ : Matrix (Fin k) (Fin q) F) :
    (hcat A₀.1 S₀).rank = k := by
  apply le_antisymm (Matrix.rank_le_height _)
  have hsub : (hcat A₀.1 S₀).submatrix id (Fin.castAdd q) = A₀.1 := by ext i j; simp
  calc k = A₀.1.rank := by rw [Matrix.rank_unit A₀, Fintype.card_fin]
    _ = ((hcat A₀.1 S₀).submatrix id (Fin.castAdd q)).rank := by rw [hsub]
    _ ≤ (hcat A₀.1 S₀).rank := Matrix.rank_submatrix_le _ id (Fin.castAdd q)

/-- Given a decomposition $T = [[[A_0 \mid B_0], [A_1 \mid B_1], [A_2 \mid B_2]]]$ with
$A_0 \in \mathrm{GL}(\mathrm{Fin}\, k, F)$ and $p \le q$, the remaining mode-0 factor matrix
$C_0 = [A_0 \mid (B_0)_{:, p:}]$ has full row-rank $k$ and satisfies
$f_{T; (B_1)_{:, :p}, (B_2)_{:, :p}}(v) \le g_{C_0}(v)$ for all $v \in F^k$. -/
theorem exists_fullRowRank_pruneF_le_pruneG [CommRing F] [StrongRankCondition F]
    (A₀ : GL (Fin k) F) (B₀ : Matrix (Fin k) (Fin q) F)
    (A₁ : Matrix (Fin m) (Fin k) F) (B₁ : Matrix (Fin m) (Fin q) F)
    (A₂ : Matrix (Fin n) (Fin k) F) (B₂ : Matrix (Fin n) (Fin q) F)
    (p : ℕ) (hp : p ≤ q) :
    let T := cpd3 (hcat A₀.1 B₀) (hcat A₁ B₁) (hcat A₂ B₂)
    let C₀ := hcat A₀.1 (colSuffix p hp B₀)
    C₀.rank = k ∧
      ∀ v : Fin k → F, pruneF T (colPrefix p hp B₁) (colPrefix p hp B₂) v ≤ pruneG C₀ v := by
  refine ⟨rank_hcat_gl_left A₀ (colSuffix p hp B₀), fun v ↦ ?_⟩
  refine pruneF_le_pruneG_of_sub_eq_cpd3 (P₀ := colPrefix p hp B₀)
    (C₁ := hcat A₁ (colSuffix p hp B₁)) (C₂ := hcat A₂ (colSuffix p hp B₂)) ?_ v
  rw [cpd3_hcat A₀.1 B₀ A₁ B₁ A₂ B₂, ← cpd3_colPrefix_add_colSuffix p hp B₀ B₁ B₂,
    cpd3_hcat A₀.1 (colSuffix p hp B₀) A₁ (colSuffix p hp B₁) A₂ (colSuffix p hp B₂)]
  abel

/-- Abstract bit-array compression equivalence: when `C₀.rank = k`, `f 0 = 0`, and `∀ v, f v ≤ M`,
the pointwise inequality `∀ v, f v ≤ pruneG C₀ v` is equivalent to the compressed inequality
`∀ v ≠ 0, f v - 1 ≤ min (pruneG C₀ v - 1) (M - 1)`. -/
theorem forall_le_pruneG_iff_compressed [Field F] {C₀ : Matrix (Fin k) (Fin R') F}
    (hC₀ : C₀.rank = k) {M : ℕ} {f : (Fin k → F) → ℕ}
    (hf0 : f 0 = 0) (hfM : ∀ v : Fin k → F, f v ≤ M) :
    (∀ v : Fin k → F, f v ≤ pruneG C₀ v) ↔
      (∀ v : Fin k → F, v ≠ 0 → f v - 1 ≤ min (pruneG C₀ v - 1) (M - 1)) := by
  constructor
  · intro h v _; have hfv := h v; have hM := hfM v; omega
  · intro h v
    by_cases hv : v = 0
    · subst hv; rw [hf0]; exact Nat.zero_le _
    · have h1 := one_le_pruneG_of_ne_zero hC₀ hv; have h2 := h v hv; omega

/-- Bit-array compression equivalence for `pruneF`: when `C₀ ∈ F^{k × R'}` has full row-rank
`C₀.rank = k`, the pointwise pruning bound `∀ v, pruneF T P₁ P₂ v ≤ pruneG C₀ v` is equivalent to
the compressed bound `∀ v ≠ 0, pruneF T P₁ P₂ v - 1 ≤ min (pruneG C₀ v - 1) (n - 1)`. -/
theorem forall_pruneF_le_pruneG_iff_compressed [Field F]
    (T : Tensor3 k m n F) (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F)
    {C₀ : Matrix (Fin k) (Fin R') F} (hC₀ : C₀.rank = k) :
    (∀ v : Fin k → F, pruneF T P₁ P₂ v ≤ pruneG C₀ v) ↔
      (∀ v : Fin k → F, v ≠ 0 → pruneF T P₁ P₂ v - 1 ≤ min (pruneG C₀ v - 1) (n - 1)) :=
  forall_le_pruneG_iff_compressed hC₀ (pruneF_zero T P₁ P₂) (pruneF_le_right T P₁ P₂)

/-! ### Fallback pruning criteria -/

/-- Fallback Criterion 1 ("rref"): if `C₀ ∈ F^{k × R'}` has full row-rank `C₀.rank = k` and
`∀ v, f v ≤ pruneG C₀ v`, then `{v ∈ F^k | f v ≤ R' - k + 1}` spans a `k`-dimensional subspace of
`F^k`. -/
theorem finrank_span_le_sub_add_one_eq [Field F] {C₀ : Matrix (Fin k) (Fin R') F}
    (hC₀ : C₀.rank = k) {f : (Fin k → F) → ℕ}
    (hf : ∀ v : Fin k → F, f v ≤ pruneG C₀ v) :
    Module.finrank F (Submodule.span F {v : Fin k → F | f v ≤ R' - k + 1}) = k := by
  classical
  obtain ⟨hR, σ, A₀, B₀, hsub⟩ := exists_col_equiv_gl_of_rank_eq hC₀
  let Q : GL (Fin k) F := A₀⁻¹
  have hQsub : Set.range Q.1.row ⊆ {v : Fin k → F | f v ≤ R' - k + 1} := by
    rintro _ ⟨i, rfl⟩; rw [Set.mem_ofPred_eq]; refine (hf (Q.1 i)).trans ?_
    have hId : ∀ j : Fin k,
        Matrix.vecMul (Q.1 i) C₀ (σ (Fin.castAdd (R' - k) j)) = if i = j then 1 else 0 := by
      intro j
      have hcol : ∀ l : Fin k, C₀ l (σ (Fin.castAdd (R' - k) j)) = A₀.1 l j := fun l ↦ by
        simpa using congrFun (congrFun hsub l) (Fin.castAdd (R' - k) j)
      change ∑ l : Fin k, Q.1 i l * C₀ l (σ (Fin.castAdd (R' - k) j)) = if i = j then 1 else 0
      simp_rw [hcol]
      have hmul : (Q.1 * A₀.1) i j = (1 : Matrix (Fin k) (Fin k) F) i j :=
        congrFun (congrFun (Units.inv_mul A₀) i) j
      simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
    let cEmb : Fin k ↪ Fin R' :=
      ⟨fun j ↦ σ (Fin.castAdd (R' - k) j),
        fun j₁ j₂ h ↦ Fin.castAdd_injective k (R' - k) (σ.injective h)⟩
    have hfilter : (Finset.univ.erase i).map cEmb ⊆
        Finset.univ.filter (fun r : Fin R' ↦ Matrix.vecMul (Q.1 i) C₀ r = 0) := by
      intro r hr; rcases Finset.mem_map.mp hr with ⟨j, hj, rfl⟩
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      change Matrix.vecMul (Q.1 i) C₀ (σ (Fin.castAdd (R' - k) j)) = 0
      rw [hId j, ite_eq_right hne]
    have hcard : k - 1 ≤ vecNZ (Matrix.vecMul (Q.1 i) C₀) := by
      have hc1 : ((Finset.univ.erase i).map cEmb).card = k - 1 := by simp
      rw [← hc1, vecNZ_def]; exact Finset.card_le_card hfilter
    have hsum := vecNNZ_add_vecNZ (Matrix.vecMul (Q.1 i) C₀)
    change vecNNZ (Matrix.vecMul (Q.1 i) C₀) ≤ R' - k + 1; omega
  have hQrank : Module.finrank F (Submodule.span F (Set.range Q.1.row)) = k := by
    rw [← Q.1.rank_eq_finrank_span_row, Matrix.rank_unit Q, Fintype.card_fin]
  exact le_antisymm ((Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun F))
    (hQrank.symm.trans_le (Submodule.finrank_mono (Submodule.span_mono hQsub)))

/-- Fallback Criterion 1 ("rref") specialized to `pruneF T P₁ P₂`. -/
theorem finrank_span_pruneF_le_sub_add_one_eq [Field F]
    (T : Tensor3 k m n F) (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F)
    {C₀ : Matrix (Fin k) (Fin R') F} (hC₀ : C₀.rank = k)
    (hf : ∀ v : Fin k → F, pruneF T P₁ P₂ v ≤ pruneG C₀ v) :
    Module.finrank F (Submodule.span F {v : Fin k → F | pruneF T P₁ P₂ v ≤ R' - k + 1}) = k :=
  finrank_span_le_sub_add_one_eq hC₀ hf

private theorem card_submodule_eq_pow_finrank [Field F] [Fintype F]
    (K : Submodule F (Fin k → F)) [Fintype K] :
    Fintype.card K = Fintype.card F ^ Module.finrank F K := by
  classical
  let B := Module.Basis.ofVectorSpace F K
  have : Finite (Module.Basis.ofVectorSpaceIndex F K) :=
    B.finite_index_of_rank_lt_aleph0 (Module.rank_lt_aleph0 F K)
  have : Fintype (Module.Basis.ofVectorSpaceIndex F K) := Fintype.ofFinite _
  rw [Fintype.card_congr B.equivFun.toEquiv, Fintype.card_fun, Module.finrank_eq_card_basis B]

/-- Fallback Criterion 4 (Degree-`d` generalized Laskowski bound): over a finite field `F`, for any
`d ≤ k`, `C₀ ∈ F^{k × R'}`, and `f : (Fin k → F) → ℕ` with `∀ v, f v ≤ pruneG C₀ v`,
$\binom{R'}{d} |F|^{k - d} \le \sum_{v \in F^k} \binom{R' - f(v)}{d}$. -/
theorem sum_choose_sub_ge [Field F] [Fintype F]
    {C₀ : Matrix (Fin k) (Fin R') F} {d : ℕ} (_hd : d ≤ k)
    {f : (Fin k → F) → ℕ} (hf : ∀ v : Fin k → F, f v ≤ pruneG C₀ v) :
    Nat.choose R' d * Fintype.card F ^ (k - d) ≤
      ∑ v : Fin k → F, Nat.choose (R' - f v) d := by
  classical
  have hpoint : ∀ v : Fin k → F,
      Nat.choose (vecNZ (Matrix.vecMul v C₀)) d ≤ Nat.choose (R' - f v) d := fun v ↦ by
    rw [← sub_pruneG_eq_vecNZ]; exact Nat.choose_le_choose d (Nat.sub_le_sub_left (hf v) R')
  refine le_trans ?_ (Finset.sum_le_sum fun v _ ↦ hpoint v)
  let P : Finset (Finset (Fin R')) := (Finset.univ : Finset (Fin R')).powersetCard d
  have hchoose_eq : ∀ v : Fin k → F,
      Nat.choose (vecNZ (Matrix.vecMul v C₀)) d =
        ∑ I ∈ P, if (∀ i ∈ I, Matrix.vecMul v C₀ i = 0) then 1 else 0 := by
    intro v
    let Z : Finset (Fin R') := Finset.univ.filter (fun i : Fin R' ↦ Matrix.vecMul v C₀ i = 0)
    have hsub : Z.powersetCard d =
        P.filter (fun I : Finset (Fin R') ↦ ∀ i ∈ I, Matrix.vecMul v C₀ i = 0) := by
      ext I; simp [P, Z, Finset.mem_powersetCard, Finset.subset_iff, and_comm]
    rw [vecNZ_def (Matrix.vecMul v C₀), ← Finset.card_powersetCard d Z, hsub, Finset.card_filter]
  simp_rw [hchoose_eq]; rw [Finset.sum_comm]
  have hconst : Nat.choose R' d * Fintype.card F ^ (k - d) =
      ∑ _I ∈ P, Fintype.card F ^ (k - d) := by simp [P]
  rw [hconst]; refine Finset.sum_le_sum fun I hI ↦ ?_
  have hId : I.card = d := (Finset.mem_powersetCard.mp hI).2
  let L : (Fin k → F) →ₗ[F] (I → F) :=
    (LinearMap.funLeft F F (Subtype.val : I → Fin R')).comp C₀.vecMulLinear
  have hker : ∀ v : Fin k → F,
      (∀ i ∈ I, Matrix.vecMul v C₀ i = 0) ↔ v ∈ LinearMap.ker L := fun v ↦ by
    simp [L, LinearMap.mem_ker, funext_iff]
  simp_rw [hker]
  have hsum_ker : (∑ v : Fin k → F, if v ∈ LinearMap.ker L then 1 else 0) =
      Fintype.card (LinearMap.ker L) := by
    rw [← Finset.card_filter, Fintype.card_of_subtype
      (Finset.univ.filter (fun v : Fin k → F ↦ v ∈ LinearMap.ker L)) (by simp)]
  rw [hsum_ker, card_submodule_eq_pow_finrank (LinearMap.ker L)]
  apply Nat.pow_le_pow_right Fintype.card_pos
  have hrn := LinearMap.finrank_range_add_finrank_ker L
  have hrange : Module.finrank F (LinearMap.range L) ≤ d := by
    calc Module.finrank F (LinearMap.range L)
        ≤ Module.finrank F (I → F) := Submodule.finrank_le _
      _ = d := by rw [Module.finrank_fintype_fun_eq_card F, Fintype.card_coe I, hId]
  rw [Module.finrank_fin_fun] at hrn; omega

/-- Fallback Criterion 4 (Degree-`d` generalized Laskowski bound) specialized to
`pruneF T P₁ P₂`. -/
theorem sum_choose_sub_pruneF_ge [Field F] [Fintype F]
    (T : Tensor3 k m n F) (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F)
    {C₀ : Matrix (Fin k) (Fin R') F} {d : ℕ} (hd : d ≤ k)
    (hf : ∀ v : Fin k → F, pruneF T P₁ P₂ v ≤ pruneG C₀ v) :
    Nat.choose R' d * Fintype.card F ^ (k - d) ≤
      ∑ v : Fin k → F, Nat.choose (R' - pruneF T P₁ P₂ v) d :=
  sum_choose_sub_ge hd hf

/-- Fallback Criterion 2 ("Laskowski"): over a finite field `F`, for `C₀ ∈ F^{k × R'}` and
`f : (Fin k → F) → ℕ` with `∀ v, f v ≤ pruneG C₀ v`,
$R' |F|^{k - 1} \le \sum_{v \in F^k} (R' - f(v))$. -/
theorem laskowski_sum_sub_ge [Field F] [Fintype F]
    {C₀ : Matrix (Fin k) (Fin R') F} (hk : 1 ≤ k)
    {f : (Fin k → F) → ℕ} (hf : ∀ v : Fin k → F, f v ≤ pruneG C₀ v) :
    R' * Fintype.card F ^ (k - 1) ≤ ∑ v : Fin k → F, (R' - f v) := by
  simpa using sum_choose_sub_ge hk hf

/-- Fallback Criterion 2 ("Laskowski") specialized to `pruneF T P₁ P₂`. -/
theorem laskowski_sum_sub_pruneF_ge [Field F] [Fintype F]
    (T : Tensor3 k m n F) (P₁ : Matrix (Fin m) (Fin p) F) (P₂ : Matrix (Fin n) (Fin p) F)
    {C₀ : Matrix (Fin k) (Fin R') F} (hk : 1 ≤ k)
    (hf : ∀ v : Fin k → F, pruneF T P₁ P₂ v ≤ pruneG C₀ v) :
    R' * Fintype.card F ^ (k - 1) ≤ ∑ v : Fin k → F, (R' - pruneF T P₁ P₂ v) :=
  laskowski_sum_sub_ge hk hf

private theorem zmod2_add_eq_zero_of_ne_zero {a b : ZMod 2} (ha : a ≠ 0) (hb : b ≠ 0) :
    a + b = 0 := by revert a b; decide

/-- Fallback Criterion 3 ($\mathbb{F}_2$ codimension-1 span bound): over `ZMod 2`, if
`C₀ ∈ (ZMod 2)^{k × R'}` has full row-rank `C₀.rank = k`, `k + 2 ≤ R'`, and
`∀ v, f v ≤ pruneG C₀ v`, then `{v ∈ (ZMod 2)^k | f v ≤ R' - k}` spans a subspace of dimension at
least `k - 1`. -/
theorem finrank_span_le_sub_ge_pred_zmod2
    {C₀ : Matrix (Fin k) (Fin R') (ZMod 2)} (hC₀ : C₀.rank = k) (hR' : k + 2 ≤ R')
    {f : (Fin k → ZMod 2) → ℕ} (hf : ∀ v : Fin k → ZMod 2, f v ≤ pruneG C₀ v) :
    k - 1 ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {v : Fin k → ZMod 2 | f v ≤ R' - k}) := by
  classical
  obtain ⟨_, σ, A₀, B₀, hsub⟩ := exists_col_equiv_gl_of_rank_eq hC₀
  let Q : GL (Fin k) (ZMod 2) := A₀⁻¹
  let S : Submodule (ZMod 2) (Fin k → ZMod 2) :=
    Submodule.span (ZMod 2) {v : Fin k → ZMod 2 | f v ≤ R' - k}
  change k - 1 ≤ Module.finrank (ZMod 2) S
  have hmemS_of_vecNZ : ∀ v : Fin k → ZMod 2,
      k ≤ vecNZ (Matrix.vecMul v C₀) → v ∈ S := by
    intro v hnz; apply Submodule.subset_span; rw [Set.mem_ofPred_eq]
    have h1 := hf v; have h2 := vecNNZ_add_vecNZ (Matrix.vecMul v C₀)
    unfold pruneG at h1; omega
  let cEmb : Fin k ↪ Fin R' :=
    ⟨fun j ↦ σ (Fin.castAdd (R' - k) j),
      fun j₁ j₂ h ↦ Fin.castAdd_injective k (R' - k) (σ.injective h)⟩
  have hr_not_mem : ∀ (a : Fin (R' - k)) (s : Finset (Fin k)),
      σ (Fin.natAdd k a) ∉ s.map cEmb := by
    intro a s hr; rcases Finset.mem_map.mp hr with ⟨j, -, hj⟩
    have hval := congrArg Fin.val (σ.injective hj)
    simp only [Fin.val_castAdd, Fin.val_natAdd] at hval; have := j.2; omega
  let r₀ : Fin R' := σ (Fin.natAdd k ⟨0, by omega⟩)
  let r₁ : Fin R' := σ (Fin.natAdd k ⟨1, by omega⟩)
  have hr₀_ne_r₁ : r₀ ≠ r₁ := by
    intro h; have hval := congrArg Fin.val (σ.injective h); simp at hval
  have hId : ∀ i j : Fin k,
      Matrix.vecMul (Q.1 i) C₀ (cEmb j) = if i = j then 1 else 0 := by
    intro i j
    have hcol : ∀ l : Fin k, C₀ l (cEmb j) = A₀.1 l j := fun l ↦ by
      change C₀ l (σ (Fin.castAdd (R' - k) j)) = A₀.1 l j
      simpa using congrFun (congrFun hsub l) (Fin.castAdd (R' - k) j)
    change ∑ l : Fin k, Q.1 i l * C₀ l (cEmb j) = if i = j then 1 else 0
    simp_rw [hcol]
    have hmul : (Q.1 * A₀.1) i j = (1 : Matrix (Fin k) (Fin k) (ZMod 2)) i j :=
      congrFun (congrFun (Units.inv_mul A₀) i) j
    simpa [Matrix.mul_apply, Matrix.one_apply] using hmul
  let H : Finset (Fin k) :=
    Finset.univ.filter (fun i : Fin k ↦
      Matrix.vecMul (Q.1 i) C₀ r₀ ≠ 0 ∧ Matrix.vecMul (Q.1 i) C₀ r₁ ≠ 0)
  have hzero_ext : ∀ (i : Fin k) (a : Fin (R' - k)),
      Matrix.vecMul (Q.1 i) C₀ (σ (Fin.natAdd k a)) = 0 → Q.1 i ∈ S := by
    intro i a hra; apply hmemS_of_vecNZ
    let Z : Finset (Fin R') := insert (σ (Fin.natAdd k a)) ((Finset.univ.erase i).map cEmb)
    have hZsub : Z ⊆ Finset.univ.filter (fun r : Fin R' ↦ Matrix.vecMul (Q.1 i) C₀ r = 0) := by
      intro r hr; rcases Finset.mem_insert.mp hr with rfl | hr'
      · simp [hra]
      · rcases Finset.mem_map.mp hr' with ⟨j, hj, rfl⟩
        simp [hId i j, (Finset.mem_erase.mp hj).1.symm]
    have hZcard : Z.card = k := by
      rw [Finset.card_insert_of_notMem (hr_not_mem a _), Finset.card_map,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin]
      have : 1 ≤ k := Fin.pos i; omega
    refine hZcard.symm.trans_le ?_; rw [vecNZ_def]; exact Finset.card_le_card hZsub
  have hnotH : ∀ i : Fin k, i ∉ H → Q.1 i ∈ S := by
    intro i hiH
    have hzero01 : Matrix.vecMul (Q.1 i) C₀ r₀ = 0 ∨ Matrix.vecMul (Q.1 i) C₀ r₁ = 0 := by
      simpa only [H, Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_not] using hiH
    rcases hzero01 with hr0 | hr1
    · exact hzero_ext i ⟨0, by omega⟩ hr0
    · exact hzero_ext i ⟨1, by omega⟩ hr1
  have hpairH : ∀ i₀ i : Fin k, i₀ ∈ H → i ∈ H → i ≠ i₀ → Q.1 i₀ + Q.1 i ∈ S := by
    intro i₀ i hi₀ hi hne; apply hmemS_of_vecNZ
    have hi₀' := (Finset.mem_filter.mp hi₀).2; have hi' := (Finset.mem_filter.mp hi).2
    let E : Finset (Fin k) := (Finset.univ.erase i₀).erase i
    let Z : Finset (Fin R') := insert r₀ (insert r₁ (E.map cEmb))
    have hZsub : Z ⊆ Finset.univ.filter
        (fun r : Fin R' ↦ Matrix.vecMul (Q.1 i₀ + Q.1 i) C₀ r = 0) := by
      intro r hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Matrix.add_vecMul, Pi.add_apply]
      rcases Finset.mem_insert.mp hr with rfl | hr'
      · exact zmod2_add_eq_zero_of_ne_zero hi₀'.1 hi'.1
      · rcases Finset.mem_insert.mp hr' with rfl | hr''
        · exact zmod2_add_eq_zero_of_ne_zero hi₀'.2 hi'.2
        · rcases Finset.mem_map.mp hr'' with ⟨j, hj, rfl⟩
          have hne_i : j ≠ i := (Finset.mem_erase.mp hj).1
          have hne_i₀ : j ≠ i₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
          rw [hId i₀ j, hId i j, ite_eq_right hne_i₀.symm, ite_eq_right hne_i.symm, add_zero]
    have hr₀_not_in : r₀ ∉ insert r₁ (E.map cEmb) := by
      rw [Finset.mem_insert, not_or]; exact ⟨hr₀_ne_r₁, hr_not_mem ⟨0, by omega⟩ E⟩
    have h2le : 2 ≤ k := by
      by_contra! hlt
      have : Subsingleton (Fin k) := Fin.subsingleton_iff_le_one.mpr (by omega)
      exact hne (Subsingleton.elim i i₀)
    have hEcard : E.card = k - 2 := by
      have hi_mem : i ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hne, Finset.mem_univ i⟩
      rw [Finset.card_erase_of_mem hi_mem, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_fin]; omega
    have hZcard : Z.card = k := by
      rw [Finset.card_insert_of_notMem hr₀_not_in,
        Finset.card_insert_of_notMem (hr_not_mem ⟨1, by omega⟩ E), Finset.card_map, hEcard]; omega
    refine hZcard.symm.trans_le ?_; rw [vecNZ_def]; exact Finset.card_le_card hZsub
  have hQrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range Q.1.row)) = k := by
    rw [← Q.1.rank_eq_finrank_span_row, Matrix.rank_unit Q, Fintype.card_fin]
  by_cases hH : H.Nonempty
  · rcases hH with ⟨i₀, hi₀⟩
    let L : Submodule (ZMod 2) (Fin k → ZMod 2) := Submodule.span (ZMod 2) {Q.1 i₀}
    have hsubLS : Set.range Q.1.row ⊆ ((L ⊔ S : Submodule (ZMod 2) (Fin k → ZMod 2)) :
        Set (Fin k → ZMod 2)) := by
      rintro _ ⟨i, rfl⟩
      by_cases hi : i = i₀
      · subst hi; exact Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton (Q.1 i)))
      · by_cases hiH : i ∈ H
        · have hsum_mem : Q.1 i₀ + Q.1 i ∈ L ⊔ S :=
            Submodule.mem_sup_right (hpairH i₀ i hi₀ hiH hi)
          have hi₀_mem : Q.1 i₀ ∈ L ⊔ S :=
            Submodule.mem_sup_left (Submodule.subset_span (Set.mem_singleton (Q.1 i₀)))
          have hsub_mem := (L ⊔ S).sub_mem hsum_mem hi₀_mem
          rwa [add_sub_cancel_left] at hsub_mem
        · exact Submodule.mem_sup_right (hnotH i hiH)
    have hq0 : Q.1 i₀ ≠ 0 := fun h0 ↦ (Finset.mem_filter.mp hi₀).2.1 (by simp [h0])
    have hL : Module.finrank (ZMod 2) L = 1 := finrank_span_singleton hq0
    have hsup := Submodule.finrank_sup_add_finrank_inf_eq L S
    have hle : k ≤ Module.finrank (ZMod 2) ↥(L ⊔ S) :=
      hQrank.symm.trans_le (Submodule.finrank_mono (Submodule.span_le.mpr hsubLS))
    omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hH
    have hsubS : Set.range Q.1.row ⊆ (S : Set (Fin k → ZMod 2)) := by
      rintro _ ⟨i, rfl⟩; apply hnotH i; simp [hH]
    have hle : k ≤ Module.finrank (ZMod 2) S :=
      hQrank.symm.trans_le (Submodule.finrank_mono (Submodule.span_le.mpr hsubS))
    omega

/-- Fallback Criterion 3 ($\mathbb{F}_2$ codimension-1 span bound) specialized to
`pruneF T P₁ P₂`. -/
theorem finrank_span_pruneF_le_sub_ge_pred_zmod2
    (T : Tensor3 k m n (ZMod 2)) (P₁ : Matrix (Fin m) (Fin p) (ZMod 2))
    (P₂ : Matrix (Fin n) (Fin p) (ZMod 2))
    {C₀ : Matrix (Fin k) (Fin R') (ZMod 2)} (hC₀ : C₀.rank = k) (hR' : k + 2 ≤ R')
    (hf : ∀ v : Fin k → ZMod 2, pruneF T P₁ P₂ v ≤ pruneG C₀ v) :
    k - 1 ≤ Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2) {v : Fin k → ZMod 2 | pruneF T P₁ P₂ v ≤ R' - k}) :=
  finrank_span_le_sub_ge_pred_zmod2 hC₀ hR' hf

end Papers.arxiv_2609_05648
