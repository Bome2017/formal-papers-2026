module

/- Source paper attribution (adapted work):
Title: Online TT-ALS for Streaming Tensor Decomposition with Incremental Orthogonalization
Authors: Hiroki Takeda, Yuto Miyatake, Daisuke Furihata
Source: arXiv:2606.31061 (2026-06-30), https://arxiv.org/abs/2606.31061
Copyright: Copyright (c) 2026 Hiroki Takeda, Yuto Miyatake, Daisuke Furihata
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2606_31061.Preliminaries

/-!
# Online TT-ALS: Orthogonality Constraints, Local Least-Squares Solve, and Monotonicity

Formalization of Section 3.2 (`\label{eq:proposed-objective}`, lines 363--384), Section 3.3
(`\label{eq:proposed-objective-matrix}` and `\label{eq:proposed-core-update}`, lines 385--423),
and Proposition 4.1 (`\label{prop:monotonic_convergence}`, lines 570--604) of Hiroki Takeda,
Yuto Miyatake, and Daisuke Furihata, *Online TT-ALS for Streaming Tensor Decomposition with
Incremental Orthogonalization* (`arXiv:2606.31061`).

## Main declarations

* **Prefix and suffix contraction matricizations (`A_k[t]` and `B_k[t-1]`)**:
  `Papers.«arxiv-2606.31061».PrefixIdxNat`, `Papers.«arxiv-2606.31061».prefixUnfoldMat`,
  `Papers.«arxiv-2606.31061».suffixUnfoldMatWithLast`,
  `Papers.«arxiv-2606.31061».reshape3At_spatialWithLast`,
  `Papers.«arxiv-2606.31061».frobeniusNorm_sq_sub_spatialWithLast_eq_core3Norm_sq`.
* **Inductive orthogonality propagation**:
  `Papers.«arxiv-2606.31061».isOrthonormalCols_prefixUnfoldMat`,
  `Papers.«arxiv-2606.31061».isOrthonormalCols_transpose_suffixUnfoldMatWithLast_of_last_one`,
  `Papers.«arxiv-2606.31061».not_isOrthonormalCols_transpose_suffixUnfoldMatWithLast_fin_two`.
* **Local objective, exact optimal core update, and Proposition 4.1 (Monotonicity)**:
  `Papers.«arxiv-2606.31061».localCoreObj`, `Papers.«arxiv-2606.31061».localCoreOptUpdate`,
  `Papers.«arxiv-2606.31061».localCoreGrad`, `Papers.«arxiv-2606.31061».localCoreGrad_opt_eq_zero`,
  `Papers.«arxiv-2606.31061».localCoreObj_eq_opt_add_sq`,
  `Papers.«arxiv-2606.31061».localCoreObj_opt_le`,
  `Papers.«arxiv-2606.31061».lastWeightOptUpdate`,
  `Papers.«arxiv-2606.31061».frobeniusNorm_sub_spatialWithLast_opt_le`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2606.31061`):
- Section 3.2 (`L368–379`): `localCoreObj`, `prefixUnfoldMat`, `suffixUnfoldMatWithLast`.
- Section 3.3 (`L386–421`): `reshape3At_spatialWithLast`,
  `frobeniusNorm_sq_sub_spatialWithLast_eq_core3Norm_sq`, `isOrthonormalCols_prefixUnfoldMat`,
  `isOrthonormalCols_transpose_suffixUnfoldMatWithLast_of_last_one`, `localCoreGrad`,
  `localCoreOptUpdate`.
- Section 3.4.2 (`L490`, `L538`): `lastWeightOptUpdate`,
  `frobeniusNorm_sub_spatialWithLast_opt_le`.
- Section 4.1 Proposition 4.1 (`\label{prop:monotonic_convergence}`, `L576–604`):
  `localCoreObj_eq_opt_add_sq`, `localCoreObj_opt_le`.
-/

public section

namespace Papers.arxiv_2606_31061

open scoped Kronecker Matrix

/-! ### 1. Prefix and suffix contraction matricizations (`A_k[t]` and `B_k[t-1]`) -/

section PrefixSuffixMatrices

/-- Prefix multi-index over modes strictly preceding `k : ℕ`. -/
abbrev PrefixIdxNat {d : ℕ} (I : Fin d → ℕ) (k : ℕ) : Type :=
  (p : {p : Fin d // p.1 < k}) → Fin (I p.1)

/-- Zero-padded extension of a prefix multi-index `u : PrefixIdxNat I k` to `Fin d`. -/
def extendPrefix {d : ℕ} {I : Fin d → ℕ} (hI : ∀ p, 0 < I p) (k : ℕ)
    (u : PrefixIdxNat I k) (p : Fin d) : Fin (I p) :=
  if h : p.1 < k then u ⟨p, h⟩ else ⟨0, hI p⟩

private lemma extendPrefix_lt {d : ℕ} {I : Fin d → ℕ} (hI : ∀ p, 0 < I p) (k : ℕ)
    (u : PrefixIdxNat I k) {p : Fin d} (hp : p.1 < k) :
    extendPrefix hI k u p = u ⟨p, hp⟩ := by
  simp [extendPrefix, hp]

/-- Matricization `A_k ∈ ℝ^{(I_0 ⋯ I_{k-1}) × r_k}` of the left prefix contraction
`G_0 × ⋯ × G_{k-1}`. At `k = 0`, this is `1`; at `k = d`, it is `A_n`. -/
noncomputable def prefixUnfoldMat {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {S : Type*}
    [Semiring S] [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (k : ℕ) (hk : k ≤ d) :
    Matrix (PrefixIdxNat I k) (Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) S :=
  Matrix.of fun u β ↦
    T.prefixMat k hk (extendPrefix hI k u) ⟨0, NeZero.pos (r 0)⟩ β

/-- Definitional expansion of `prefixUnfoldMat`. -/
theorem prefixUnfoldMat_def {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {S : Type*}
    [Semiring S] [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (k : ℕ) (hk : k ≤ d) :
    prefixUnfoldMat hI T k hk =
      Matrix.of fun u β ↦ T.prefixMat k hk (extendPrefix hI k u) ⟨0, NeZero.pos (r 0)⟩ β := by
  unfold prefixUnfoldMat
  rfl

/-- Entrywise evaluation of `prefixUnfoldMat`. -/
@[simp, grind =] theorem prefixUnfoldMat_apply {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {S : Type*} [Semiring S] [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (k : ℕ) (hk : k ≤ d)
    (u : PrefixIdxNat I k) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    prefixUnfoldMat hI T k hk u β =
      T.prefixMat k hk (extendPrefix hI k u) ⟨0, NeZero.pos (r 0)⟩ β := by
  unfold prefixUnfoldMat
  rfl

/-- Evaluating `prefixUnfoldMat` on the prefix restriction of a full multi-index `i` recovers the
`(0, β)` entry of `T.prefixMat k hk i`. -/
theorem prefixUnfoldMat_apply_restrict {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {S : Type*}
    [Semiring S] [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (k : ℕ) (hk : k ≤ d)
    (i : (p : Fin d) → Fin (I p)) (β : Fin (r ⟨k, Nat.lt_succ_of_le hk⟩)) :
    prefixUnfoldMat hI T k hk (fun p ↦ i p.1) β =
      T.prefixMat k hk i ⟨0, NeZero.pos (r 0)⟩ β := by
  rw [prefixUnfoldMat_apply, T.prefixMat_eq_of_eq_lt k hk]
  intro q hq
  exact extendPrefix_lt hI k (fun p ↦ i p.1) hq

/-- Canonical equivalence identifying `PrefixIdxNat I d` with full spatial multi-indices. -/
def prefixIdxNatLastEquiv {d : ℕ} (I : Fin d → ℕ) :
    PrefixIdxNat I d ≃ ((p : Fin d) → Fin (I p)) where
  toFun u p := u ⟨p, p.2⟩
  invFun i p := i p.1
  left_inv _ := rfl
  right_inv _ := rfl

/-- Step bijection decomposing `PrefixIdxNat I (k + 1)` into
`PrefixIdxNat I k × Fin (I ⟨k, hk⟩)`. -/
def prefixIdxNatSuccEquiv {d : ℕ} (I : Fin d → ℕ) (k : ℕ) (hk : k + 1 ≤ d) :
    PrefixIdxNat I (k + 1) ≃ PrefixIdxNat I k × Fin (I ⟨k, hk⟩) where
  toFun u :=
    (fun p ↦ u ⟨p.1, Nat.lt_succ_of_lt p.2⟩, u ⟨⟨k, hk⟩, Nat.lt_succ_self k⟩)
  invFun pm p :=
    if h : p.1.1 < k then pm.1 ⟨p.1, h⟩
    else Fin.cast (congr_arg I (Fin.ext (by have hp := p.2; dsimp; omega))) pm.2
  left_inv u := funext fun ⟨p, hp⟩ ↦ by
    dsimp only
    split_ifs with h
    · rfl
    · have heq : p = ⟨k, hk⟩ := Fin.ext (by dsimp; omega)
      subst heq
      rfl
  right_inv pm := by
    rcases pm with ⟨u, m⟩
    refine Prod.ext (funext fun ⟨p, hp⟩ ↦ ?_) ?_
    · simp [hp]
    · simp

private lemma prefixUnfoldMat_succ_submatrix {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {S : Type*} [Semiring S] [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (k : ℕ) (hk : k + 1 ≤ d) :
    let p : Fin d := ⟨k, hk⟩
    (prefixUnfoldMat hI T (k + 1) hk).submatrix (prefixIdxNatSuccEquiv I k hk).symm id =
      ((prefixUnfoldMat hI T k (Nat.le_of_succ_le hk)) ⊗ₖ
        (1 : Matrix (Fin (I p)) (Fin (I p)) S)) *
          (TensorTrain.coreLeftMat (T.cores p) :
            Matrix (Fin (r ⟨k, Nat.lt_succ_of_le (Nat.le_of_succ_le hk)⟩) × Fin (I p))
              (Fin (r p.succ)) S) := by
  intro p
  ext ⟨u, m⟩ β
  simp only [Matrix.submatrix_apply, id_eq, prefixUnfoldMat_apply,
    TensorTrain.TTDecomposition.prefixMat_succ, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, TensorTrain.coreLeftMat_apply,
    TensorTrain.TTDecomposition.slice_apply]
  have hpref :
      T.prefixMat k (Nat.le_of_succ_le hk)
          (extendPrefix hI (k + 1) ((prefixIdxNatSuccEquiv I k hk).symm (u, m))) =
        T.prefixMat k (Nat.le_of_succ_le hk) (extendPrefix hI k u) := by
    refine T.prefixMat_eq_of_eq_lt k (Nat.le_of_succ_le hk) fun q hq ↦ ?_
    simp [extendPrefix, prefixIdxNatSuccEquiv, hq, Nat.lt_succ_of_lt hq]
  have hcur :
      extendPrefix hI (k + 1) ((prefixIdxNatSuccEquiv I k hk).symm (u, m)) p = m := by
    simp [extendPrefix, prefixIdxNatSuccEquiv, p]
  rw [hpref, hcur]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  symm
  rw [Finset.sum_eq_single m]
  · simp [p]
  · intro m' _ hm'
    simp [Matrix.one_apply_ne hm'.symm]
  · intro hm
    exact False.elim (hm (Finset.mem_univ _))

private lemma isOrthonormalCols_submatrix_iff_local {m m' n : Type*} [Fintype m] [Fintype m']
    [DecidableEq n] (e : m' ≃ m) (M : Matrix m n ℝ) :
    (M.submatrix e id).IsOrthonormalCols ↔ M.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.isOrthonormalCols_iff]
  constructor <;> intro h <;> ext i j <;> have hij := congr_fun (congr_fun h i) j <;>
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq] at hij ⊢
  · rwa [e.sum_comp (fun x ↦ M x i * M x j)] at hij
  · rwa [← e.sum_comp (fun x ↦ M x i * M x j)] at hij

/-- **Left-orthogonality propagation (`A_k[t]ᵀ A_k[t] = I`, Section 3.3, L403–407)**:
when `r 0 = 1` and every preceding core `j < k` is left-orthogonal (`IsLeftOrthCore`), the prefix
contraction matricization `prefixUnfoldMat hI T k hk` has orthonormal columns. -/
theorem isOrthonormalCols_prefixUnfoldMat {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hr0 : r 0 = 1) (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r ℝ) (k : ℕ) (hk : k ≤ d)
    (hleft : ∀ j : Fin d, j.1 < k → IsLeftOrthCore (T.cores j)) :
    (prefixUnfoldMat hI T k hk).IsOrthonormalCols := by
  induction k with
  | zero =>
    rw [Matrix.isOrthonormalCols_iff]
    ext β₁ β₂
    have hsub : Subsingleton (Fin (r ⟨0, Nat.lt_succ_of_le hk⟩)) := by
      have hr0' : r ⟨0, Nat.lt_succ_of_le hk⟩ = 1 := hr0
      rw [hr0']
      infer_instance
    obtain rfl := Subsingleton.elim β₁ ⟨0, NeZero.pos (r 0)⟩
    obtain rfl := Subsingleton.elim β₂ ⟨0, NeZero.pos (r 0)⟩
    let u0 : PrefixIdxNat I 0 := fun p ↦ False.elim (Nat.not_lt_zero p.1.1 p.2)
    have huniv : (Finset.univ : Finset (PrefixIdxNat I 0)) = {u0} := by
      ext u
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext p
      exact False.elim (Nat.not_lt_zero p.1.1 p.2)
    rw [Matrix.mul_apply, huniv, Finset.sum_singleton]
    dsimp only [Matrix.transpose_apply]
    rw [prefixUnfoldMat_apply, TensorTrain.TTDecomposition.prefixMat_zero]
    simp
  | succ k ih =>
    rw [← isOrthonormalCols_submatrix_iff_local (prefixIdxNatSuccEquiv I k hk).symm,
      prefixUnfoldMat_succ_submatrix]
    have hprev := ih (Nat.le_of_succ_le hk) fun j hj ↦ hleft j (Nat.lt_succ_of_lt hj)
    have hK : ((prefixUnfoldMat hI T k (Nat.le_of_succ_le hk)) ⊗ₖ
        (1 : Matrix (Fin (I ⟨k, hk⟩)) (Fin (I ⟨k, hk⟩)) ℝ)).IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_kronecker, Matrix.transpose_one,
        ← Matrix.mul_kronecker_mul, Matrix.isOrthonormalCols_iff.mp hprev, Matrix.mul_one,
        Matrix.one_kronecker_one]
    exact hK.mul (isLeftOrthCore_iff.mp (hleft ⟨k, hk⟩ (Nat.lt_succ_self k)))

/-- Zero-padded extension of a suffix multi-index `v : SuffixIdx I k` to `Fin d`. -/
def extendSuffix {d : ℕ} {I : Fin d → ℕ} (hI : ∀ p, 0 < I p) (k : Fin d)
    (v : SuffixIdx I k) (p : Fin d) : Fin (I p) :=
  if h : k.1 < p.1 then v ⟨p, h⟩ else ⟨0, hI p⟩

private lemma extendSuffix_gt {d : ℕ} {I : Fin d → ℕ} (hI : ∀ p, 0 < I p) (k : Fin d)
    (v : SuffixIdx I k) {p : Fin d} (hp : k.1 < p.1) :
    extendSuffix hI k v p = v ⟨p, hp⟩ := by
  simp [extendSuffix, hp]

/-- Matricization `B_k ∈ ℝ^{r_{k+1} × (I_{k+1} ⋯ I_{d-1})}` of the right suffix contraction
`G_{k+1} × ⋯ × G_{d-1} × g_n`. At `k = Fin.last d'`, `B_{n-1}` is the single-column matrix `g_n`. -/
noncomputable def suffixUnfoldMatWithLast {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {S : Type*} [Semiring S] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (gLast : Fin (r (Fin.last d)) → S)
    (k : Fin d) : Matrix (Fin (r k.succ)) (SuffixIdx I k) S :=
  Matrix.of fun β v ↦
    ∑ γ : Fin (r (Fin.last d)),
      T.suffixMat (k.1 + 1) k.2 (extendSuffix hI k v) β γ * gLast γ

/-- Definitional expansion of `suffixUnfoldMatWithLast`. -/
theorem suffixUnfoldMatWithLast_def {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {S : Type*} [Semiring S] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (gLast : Fin (r (Fin.last d)) → S)
    (k : Fin d) :
    suffixUnfoldMatWithLast hI T gLast k =
      Matrix.of fun β v ↦
        ∑ γ : Fin (r (Fin.last d)),
          T.suffixMat (k.1 + 1) k.2 (extendSuffix hI k v) β γ * gLast γ := by
  unfold suffixUnfoldMatWithLast
  rfl

/-- Entrywise evaluation of `suffixUnfoldMatWithLast`. -/
@[simp, grind =] theorem suffixUnfoldMatWithLast_apply {d : ℕ} {I : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {S : Type*} [Semiring S] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (gLast : Fin (r (Fin.last d)) → S)
    (k : Fin d) (β : Fin (r k.succ)) (v : SuffixIdx I k) :
    suffixUnfoldMatWithLast hI T gLast k β v =
      ∑ γ : Fin (r (Fin.last d)),
        T.suffixMat (k.1 + 1) k.2 (extendSuffix hI k v) β γ * gLast γ := by
  unfold suffixUnfoldMatWithLast
  rfl

/-- Evaluating `suffixUnfoldMatWithLast` on the suffix restriction of a full multi-index `i`
recovers the suffix contraction `∑ γ, T.suffixMat (k + 1) _ i β γ * gLast γ`. -/
theorem suffixUnfoldMatWithLast_apply_restrict {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    {S : Type*} [Semiring S] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (gLast : Fin (r (Fin.last d)) → S)
    (k : Fin d) (i : (p : Fin d) → Fin (I p)) (β : Fin (r k.succ)) :
    suffixUnfoldMatWithLast hI T gLast k β (fun p ↦ i p.1) =
      ∑ γ : Fin (r (Fin.last d)), T.suffixMat (k.1 + 1) k.2 i β γ * gLast γ := by
  rw [suffixUnfoldMatWithLast_apply]
  refine Finset.sum_congr rfl fun γ _ ↦ congrArg (· * gLast γ) ?_
  have hsuf :
      T.suffixMat (k.1 + 1) k.2 (extendSuffix hI k (fun p ↦ i p.1)) =
        T.suffixMat (k.1 + 1) k.2 i :=
    T.suffixMat_eq_of_eq_ge (k.1 + 1) k.2 fun q hq ↦
      extendSuffix_gt hI k (fun p ↦ i p.1) (Nat.lt_of_succ_le hq)
  rw [hsuf]

/-- At the last spatial mode `Fin.last d'`, `suffixUnfoldMatWithLast` reduces to `gLast`
(`B_{n-1} = g_n`, Algorithm 1 line 12). -/
theorem suffixUnfoldMatWithLast_last {d' : ℕ} {I : Fin (d' + 1) → ℕ} {r : Fin (d' + 2) → ℕ}
    {S : Type*} [Semiring S] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition (d' + 1) I r S)
    (gLast : Fin (r (Fin.last (d' + 1))) → S)
    (β : Fin (r (Fin.last d').succ)) (v : SuffixIdx I (Fin.last d')) :
    suffixUnfoldMatWithLast hI T gLast (Fin.last d') β v = gLast β := by
  rw [suffixUnfoldMatWithLast_apply]
  have hsuf :
      T.suffixMat ((Fin.last d').1 + 1) (Fin.last d').2 (extendSuffix hI (Fin.last d') v) =
        T.suffixMat (d' + 1) le_rfl (extendSuffix hI (Fin.last d') v) := rfl
  rw [hsuf, T.suffixMat_last]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

/-- Step bijection decomposing `SuffixIdx I k` into
`Fin (I ⟨k + 1, hk⟩) × SuffixIdx I ⟨k + 1, hk⟩`. -/
def suffixIdxSuccEquiv {d : ℕ} (I : Fin d → ℕ) (k : Fin d) (hk : k.1 + 1 < d) :
    SuffixIdx I k ≃ Fin (I ⟨k.1 + 1, hk⟩) × SuffixIdx I ⟨k.1 + 1, hk⟩ where
  toFun v :=
    (v ⟨⟨k.1 + 1, hk⟩, Nat.lt_succ_self k.1⟩,
     fun p ↦ v ⟨p.1, Nat.lt_trans (Nat.lt_succ_self k.1) p.2⟩)
  invFun mv p :=
    if h : k.1 + 1 < p.1.1 then mv.2 ⟨p.1, h⟩
    else Fin.cast (congr_arg I (Fin.ext (by have hp := p.2; dsimp; omega))) mv.1
  left_inv v := funext fun ⟨p, hp⟩ ↦ by
    dsimp only
    split_ifs with h
    · rfl
    · have heq : p = ⟨k.1 + 1, hk⟩ := Fin.ext (by dsimp; omega)
      subst heq
      rfl
  right_inv mv := by
    rcases mv with ⟨m, v⟩
    refine Prod.ext ?_ (funext fun ⟨p, hp⟩ ↦ ?_)
    · simp
    · simp [hp]

private lemma suffixUnfoldMatWithLast_step_submatrix {d : ℕ} {I : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} {S : Type*} [Semiring S] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (gLast : Fin (r (Fin.last d)) → S)
    (k : Fin d) (hk : k.1 + 1 < d) :
    let k' : Fin d := ⟨k.1 + 1, hk⟩
    (suffixUnfoldMatWithLast hI T gLast k).submatrix id (suffixIdxSuccEquiv I k hk).symm =
      (TensorTrain.coreRightMat (T.cores k') :
          Matrix (Fin (r k.succ)) (Fin (I k') × Fin (r k'.succ)) S) *
        ((1 : Matrix (Fin (I k')) (Fin (I k')) S) ⊗ₖ
          suffixUnfoldMatWithLast hI T gLast k') := by
  intro k'
  ext β ⟨m, v⟩
  simp only [Matrix.submatrix_apply, id_eq, suffixUnfoldMatWithLast_apply,
    T.suffixMat_eq_slice_mul (k.1 + 1) hk, Matrix.mul_apply, Fintype.sum_prod_type,
    TensorTrain.coreRightMat_apply, Matrix.kroneckerMap_apply,
    TensorTrain.TTDecomposition.slice_apply]
  have hcur :
      extendSuffix hI k ((suffixIdxSuccEquiv I k hk).symm (m, v)) k' = m := by
    simp [extendSuffix, suffixIdxSuccEquiv, k']
  have hsuf :
      T.suffixMat (k'.1 + 1) k'.2
          (extendSuffix hI k ((suffixIdxSuccEquiv I k hk).symm (m, v))) =
        T.suffixMat (k'.1 + 1) k'.2 (extendSuffix hI k' v) := by
    refine T.suffixMat_eq_of_eq_ge (k'.1 + 1) k'.2 fun q hq ↦ ?_
    have hk'q : k'.1 < q.1 := Nat.lt_of_succ_le hq
    have hkq : k.1 < q.1 := Nat.lt_trans (Nat.lt_succ_self k.1) hk'q
    simp [extendSuffix, suffixIdxSuccEquiv, k', hk'q, hkq]
  rw [hcur]
  calc ∑ γ : Fin (r (Fin.last d)),
        (∑ α : Fin (r k'.succ),
          T.cores k' β m α *
            T.suffixMat (k'.1 + 1) k'.2
              (extendSuffix hI k ((suffixIdxSuccEquiv I k hk).symm (m, v))) α γ) * gLast γ
      = ∑ γ : Fin (r (Fin.last d)),
          ∑ α : Fin (r k'.succ),
            T.cores k' β m α *
              (T.suffixMat (k'.1 + 1) k'.2 (extendSuffix hI k' v) α γ * gLast γ) := by
        refine Finset.sum_congr rfl fun γ _ ↦ ?_
        rw [Finset.sum_mul, hsuf]
        exact Finset.sum_congr rfl fun α _ ↦ mul_assoc _ _ _
    _ = ∑ α : Fin (r k'.succ),
          T.cores k' β m α *
            ∑ γ : Fin (r (Fin.last d)),
              T.suffixMat (k'.1 + 1) k'.2 (extendSuffix hI k' v) α γ * gLast γ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ m' : Fin (I k'), ∑ α : Fin (r k'.succ),
          T.cores k' β m' α *
            ((1 : Matrix (Fin (I k')) (Fin (I k')) S) m' m *
              ∑ γ : Fin (r (Fin.last d)),
                T.suffixMat (k'.1 + 1) k'.2 (extendSuffix hI k' v) α γ * gLast γ) := by
        symm
        rw [Finset.sum_eq_single m]
        · simp
        · intro m' _ hm'
          simp [Matrix.one_apply_ne hm']
        · intro hm
          exact False.elim (hm (Finset.mem_univ _))

/-- **Right-orthogonality propagation when `r_{n-1} = 1` (`B_k[t-1] B_k[t-1]ᵀ = I`)**:
when `r (Fin.last d) = 1`, `‖gLast‖₂ = 1`, and every succeeding core `j > k` is right-orthogonal,
the suffix contraction matricization `suffixUnfoldMatWithLast hI T gLast k` has orthonormal rows. -/
theorem isOrthonormalCols_transpose_suffixUnfoldMatWithLast_of_last_one {d : ℕ}
    {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} (hI : ∀ p, 0 < I p)
    (hrd : r (Fin.last d) = 1) (T : TensorTrain.TTDecomposition d I r ℝ)
    {gLast : Fin (r (Fin.last d)) → ℝ}
    (hg : ∑ γ : Fin (r (Fin.last d)), gLast γ ^ 2 = 1) (k : Fin d)
    (hright : ∀ j : Fin d, k.1 < j.1 → IsRightOrthCore (T.cores j)) :
    (suffixUnfoldMatWithLast hI T gLast k)ᵀ.IsOrthonormalCols := by
  generalize hm : d - (k.1 + 1) = m
  induction m generalizing k with
  | zero =>
    obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by have := k.2; omega⟩
    have hk_eq : k = Fin.last d' := Fin.ext (by have hk := k.2; simp; omega)
    subst hk_eq
    rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
    ext β₁ β₂
    have hsub : Subsingleton (Fin (r (Fin.last (d' + 1)))) := by
      rw [hrd]
      infer_instance
    obtain rfl := hsub.elim β₁ β₂
    let v0 : SuffixIdx I (Fin.last d') := fun p ↦
      False.elim (by have := p.1.2; have := p.2; simp at this; omega)
    have huniv : (Finset.univ : Finset (SuffixIdx I (Fin.last d'))) = {v0} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      funext p
      exact False.elim (by have := p.1.2; have := p.2; simp at this; omega)
    rw [Matrix.mul_apply, huniv, Finset.sum_singleton]
    simp only [Matrix.transpose_apply, suffixUnfoldMatWithLast_last, Matrix.one_apply, ↓reduceIte]
    have huniv_r : (Finset.univ : Finset (Fin (r (Fin.last (d' + 1))))) = {β₁} := by
      ext γ
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact hsub.elim γ β₁
    rw [huniv_r, Finset.sum_singleton] at hg
    linarith [sq (gLast β₁)]
  | succ m ih =>
    have hk1 : k.1 + 1 < d := by have := k.2; omega
    let k' : Fin d := ⟨k.1 + 1, hk1⟩
    have hsub_eq :
        ((suffixUnfoldMatWithLast hI T gLast k)ᵀ).submatrix (suffixIdxSuccEquiv I k hk1).symm id =
          ((suffixUnfoldMatWithLast hI T gLast k).submatrix
            id (suffixIdxSuccEquiv I k hk1).symm)ᵀ :=
      rfl
    rw [← isOrthonormalCols_submatrix_iff_local (suffixIdxSuccEquiv I k hk1).symm, hsub_eq,
      suffixUnfoldMatWithLast_step_submatrix hI T gLast k hk1,
      Matrix.transpose_mul, Matrix.transpose_kronecker, Matrix.transpose_one]
    have hnext := ih k' (fun j hj ↦ hright j (Nat.lt_trans (Nat.lt_succ_self k.1) hj))
      (by dsimp [k']; omega)
    have hK : ((1 : Matrix (Fin (I k')) (Fin (I k')) ℝ) ⊗ₖ
        (suffixUnfoldMatWithLast hI T gLast k')ᵀ).IsOrthonormalCols := by
      rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_kronecker, Matrix.transpose_one,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.isOrthonormalCols_iff.mp hnext,
        Matrix.one_kronecker_one]
    exact hK.mul (isRightOrthCore_iff.mp (hright k' (Nat.lt_succ_self k.1)))

/-- **Rank-`≥ 2` counterexample for single-slice `B_{n-1} = g_n`**: when `r_{n-1} = 2` (here
`d = 2`, `r = fun _ ↦ 2`), `B_{n-1} ∈ ℝ^{2 × 1}` has rank at most `1`, so
`B_{n-1} B_{n-1}ᵀ ≠ I_2` for every vector `gLast : Fin 2 → ℝ`. -/
theorem not_isOrthonormalCols_transpose_suffixUnfoldMatWithLast_fin_two
    {I : Fin 2 → ℕ} (hI : ∀ p : Fin 2, 0 < I p)
    (T : TensorTrain.TTDecomposition 2 I (fun _ ↦ 2) ℝ) (gLast : Fin 2 → ℝ) :
    ¬ (suffixUnfoldMatWithLast hI T gLast (Fin.last 1))ᵀ.IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff, Matrix.transpose_transpose]
  intro h
  have h00 := congr_fun (congr_fun h 0) 0
  have h11 := congr_fun (congr_fun h 1) 1
  have h01 := congr_fun (congr_fun h 0) 1
  let v0 : SuffixIdx I (Fin.last 1) := fun p ↦
    False.elim (by have := p.1.2; have := p.2; simp at this; omega)
  have huniv : (Finset.univ : Finset (SuffixIdx I (Fin.last 1))) = {v0} := by
    ext v
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext p
    exact False.elim (by have := p.1.2; have := p.2; simp at this; omega)
  rw [Matrix.mul_apply, huniv, Finset.sum_singleton] at h00 h11 h01
  simp only [Matrix.transpose_apply, suffixUnfoldMatWithLast_last, Matrix.one_apply, ↓reduceIte,
    zero_ne_one] at h00 h11 h01
  nlinarith [sq_nonneg (gLast 0 * gLast 1)]

end PrefixSuffixMatrices

/-! ### 2. Three-way factorization of the local slice objective -/

section ObjectiveFactorization

/-- **Matrix-form factorization of `spatialWithLast` at mode `k` (Section 3.3, L386–394)**:
reshaping `spatialWithLast T gLast` at mode `k` equals `A_k × G_k × B_k`. -/
theorem reshape3At_spatialWithLast {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ} {S : Type*}
    [Semiring S] [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (T : TensorTrain.TTDecomposition d I r S) (gLast : Fin (r (Fin.last d)) → S)
    (k : Fin d) :
    reshape3At k (spatialWithLast T gLast) =
      leftCoreContractRight
        (prefixUnfoldMat hI T k.1 k.2.le)
        (T.cores k)
        (suffixUnfoldMatWithLast hI T gLast k) := by
  funext u m v
  let i := joinAtMode k u m v
  have hu : (fun p : {p : Fin d // p.1 < k.1} ↦ i p.1) = u :=
    funext fun ⟨p, hp⟩ ↦ joinAtMode_lt k u m v hp
  have hv : (fun p : {p : Fin d // k.1 < p.1} ↦ i p.1) = v :=
    funext fun ⟨p, hp⟩ ↦ joinAtMode_gt k u m v hp
  have hm : i k = m := joinAtMode_self k u m v
  rw [reshape3At_apply, spatialWithLast_apply, leftCoreContractRight_apply]
  change ∑ γ : Fin (r (Fin.last d)),
      T.prefixMat d le_rfl i ⟨0, NeZero.pos (r 0)⟩ γ * gLast γ =
    ∑ β : Fin (r k.succ),
      (∑ α : Fin (r k.castSucc),
        prefixUnfoldMat hI T k.1 k.2.le u α * T.cores k α m β) *
      suffixUnfoldMatWithLast hI T gLast k β v
  rw [← hu, ← hv, ← hm]
  simp_rw [prefixUnfoldMat_apply_restrict, suffixUnfoldMatWithLast_apply_restrict]
  calc ∑ γ : Fin (r (Fin.last d)),
        T.prefixMat d le_rfl i ⟨0, NeZero.pos (r 0)⟩ γ * gLast γ
      = ∑ γ : Fin (r (Fin.last d)),
          (T.prefixMat k.1 k.2.le i * T.slice k (i k) * T.suffixMat (k.1 + 1) k.2 i)
            ⟨0, NeZero.pos (r 0)⟩ γ * gLast γ := by
        simp_rw [T.prefixMat_mul_slice_mul_suffixMat k i]
    _ = ∑ γ : Fin (r (Fin.last d)),
          (∑ β : Fin (r k.succ),
            (∑ α : Fin (r k.castSucc),
              T.prefixMat k.1 k.2.le i ⟨0, NeZero.pos (r 0)⟩ α * T.cores k α (i k) β) *
            T.suffixMat (k.1 + 1) k.2 i β γ) * gLast γ := by
        refine Finset.sum_congr rfl fun γ _ ↦ congrArg (· * gLast γ) ?_
        simp only [Matrix.mul_apply, TensorTrain.TTDecomposition.slice_apply]
        rfl
    _ = ∑ β : Fin (r k.succ),
          (∑ α : Fin (r k.castSucc),
            T.prefixMat k.1 k.2.le i ⟨0, NeZero.pos (r 0)⟩ α * T.cores k α (i k) β) *
          ∑ γ : Fin (r (Fin.last d)), T.suffixMat (k.1 + 1) k.2 i β γ * gLast γ := by
        simp_rw [Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun γ _ ↦ mul_assoc _ _ _

/-- **Equivalence of tensor and matrix local objectives (`\eqref{eq:proposed-objective}` =
`\eqref{eq:proposed-objective-matrix}`, L368 & L393)**:
`‖X̄_t - spatialWithLast T gLast‖_F² = ‖reshape3At k X̄_t - A_k × G_k × B_k‖_F²`. -/
theorem frobeniusNorm_sq_sub_spatialWithLast_eq_core3Norm_sq {d : ℕ} {I : Fin d → ℕ}
    {r : Fin (d + 1) → ℕ} [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ)
    (T : TensorTrain.TTDecomposition d I r ℝ) (gLast : Fin (r (Fin.last d)) → ℝ)
    (k : Fin d) :
    Matrix.frobeniusNorm (Xbar - spatialWithLast T gLast) ^ 2 =
      core3Norm (reshape3At k Xbar -
        leftCoreContractRight
          (prefixUnfoldMat hI T k.1 k.2.le)
          (T.cores k)
          (suffixUnfoldMatWithLast hI T gLast k)) ^ 2 := by
  rw [← core3Norm_reshape3At k, reshape3At_sub, reshape3At_spatialWithLast hI]

end ObjectiveFactorization

/-! ### 3. Local objective, exact optimal core update, and Proposition 4.1 (Monotonicity) -/

section LocalCoreOptimization

/-- Local least-squares objective `f(G_k) = (1/2) ‖X̂_t - A_k × G_k × B_k‖_F²`
(`\eqref{eq:proposed-objective-matrix}`, L393). -/
noncomputable def localCoreObj {P L M R Q : Type*} [Fintype P] [Fintype L] [Fintype M]
    [Fintype R] [Fintype Q]
    (A : Matrix P L ℝ) (Xhat : P → M → Q → ℝ) (B : Matrix R Q ℝ)
    (G : L → M → R → ℝ) : ℝ :=
  (1 / 2 : ℝ) * core3Norm (Xhat - leftCoreContractRight A G B) ^ 2

/-- Definitional expansion of `localCoreObj`. -/
theorem localCoreObj_def {P L M R Q : Type*} [Fintype P] [Fintype L] [Fintype M]
    [Fintype R] [Fintype Q]
    (A : Matrix P L ℝ) (Xhat : P → M → Q → ℝ) (B : Matrix R Q ℝ)
    (G : L → M → R → ℝ) :
    localCoreObj A Xhat B G =
      (1 / 2 : ℝ) * core3Norm (Xhat - leftCoreContractRight A G B) ^ 2 := by
  unfold localCoreObj
  rfl

/-- Exact optimal core update `G_k⋆ = A_kᵀ × X̂_t × B_kᵀ`
(`\eqref{eq:proposed-core-update}`, L420). -/
def localCoreOptUpdate {P L M R Q : Type*} [Fintype P] [Fintype Q]
    (A : Matrix P L ℝ) (Xhat : P → M → Q → ℝ) (B : Matrix R Q ℝ) :
    L → M → R → ℝ :=
  leftCoreContractRight Aᵀ Xhat Bᵀ

/-- Definitional expansion of `localCoreOptUpdate`. -/
theorem localCoreOptUpdate_def {P L M R Q : Type*} [Fintype P] [Fintype Q]
    (A : Matrix P L ℝ) (Xhat : P → M → Q → ℝ) (B : Matrix R Q ℝ) :
    localCoreOptUpdate A Xhat B = leftCoreContractRight Aᵀ Xhat Bᵀ := by
  unfold localCoreOptUpdate
  rfl

/-- Gradient `∂f/∂G_k = A_kᵀ A_k × G_k × B_k B_kᵀ - A_kᵀ × X̂_t × B_kᵀ` of `localCoreObj`
(L410–416). -/
def localCoreGrad {P L M R Q : Type*} [Fintype P] [Fintype L] [Fintype R] [Fintype Q]
    (A : Matrix P L ℝ) (Xhat : P → M → Q → ℝ) (B : Matrix R Q ℝ)
    (G : L → M → R → ℝ) : L → M → R → ℝ :=
  leftCoreContractRight (Aᵀ * A) G (B * Bᵀ) - localCoreOptUpdate A Xhat B

/-- Under `Aᵀ A = I` and `B Bᵀ = I`, the gradient simplifies to `G_k - G_k⋆` (L416). -/
theorem localCoreGrad_eq_sub_of_orth {P L M R Q : Type*}
    [Fintype P] [Fintype L] [Fintype R] [Fintype Q] [DecidableEq L] [DecidableEq R]
    {A : Matrix P L ℝ} {B : Matrix R Q ℝ} (hA : A.IsOrthonormalCols) (hB : Bᵀ.IsOrthonormalCols)
    (Xhat : P → M → Q → ℝ) (G : L → M → R → ℝ) :
    localCoreGrad A Xhat B G = G - localCoreOptUpdate A Xhat B := by
  have hBB : B * Bᵀ = 1 := by
    have h := Matrix.isOrthonormalCols_iff.mp hB
    rwa [Matrix.transpose_transpose] at h
  rw [localCoreGrad, Matrix.isOrthonormalCols_iff.mp hA, hBB, leftCoreContractRight_one_one]

/-- Stationarity at the optimal core `G_k⋆` (`∂f/∂G_k |_{G_k = G_k⋆} = 0`, L581 & L599). -/
theorem localCoreGrad_opt_eq_zero {P L M R Q : Type*}
    [Fintype P] [Fintype L] [Fintype R] [Fintype Q] [DecidableEq L] [DecidableEq R]
    {A : Matrix P L ℝ} {B : Matrix R Q ℝ} (hA : A.IsOrthonormalCols) (hB : Bᵀ.IsOrthonormalCols)
    (Xhat : P → M → Q → ℝ) :
    localCoreGrad A Xhat B (localCoreOptUpdate A Xhat B) = 0 := by
  rw [localCoreGrad_eq_sub_of_orth hA hB, sub_self]

/-- Normal equation `A_kᵀ × (X̂_t - A_k × G_k⋆ × B_k) × B_kᵀ = 0` satisfied by `G_k⋆` (L597–600). -/
theorem localCoreOptUpdate_normal_eq {P L M R Q : Type*}
    [Fintype P] [Fintype L] [Fintype R] [Fintype Q] [DecidableEq L] [DecidableEq R]
    {A : Matrix P L ℝ} {B : Matrix R Q ℝ} (hA : A.IsOrthonormalCols) (hB : Bᵀ.IsOrthonormalCols)
    (Xhat : P → M → Q → ℝ) :
    leftCoreContractRight Aᵀ
      (Xhat - leftCoreContractRight A (localCoreOptUpdate A Xhat B) B) Bᵀ = 0 := by
  have hBB : B * Bᵀ = 1 := by
    have h := Matrix.isOrthonormalCols_iff.mp hB
    rwa [Matrix.transpose_transpose] at h
  rw [leftCoreContractRight_sub, localCoreOptUpdate_def, leftCoreContractRight_assoc,
    Matrix.isOrthonormalCols_iff.mp hA, hBB, leftCoreContractRight_one_one, sub_self]

/-- **Proposition 4.1 exact quadratic identity (`\label{prop:monotonic_convergence}`, L603)**:
under `A_kᵀ A_k = I` and `B_k B_kᵀ = I`,
`f(G_k) = f(G_k⋆) + (1/2) ‖G_k - G_k⋆‖_F²`. -/
theorem localCoreObj_eq_opt_add_sq {P L M R Q : Type*}
    [Fintype P] [Fintype L] [Fintype M] [Fintype R] [Fintype Q] [DecidableEq L] [DecidableEq R]
    {A : Matrix P L ℝ} {B : Matrix R Q ℝ} (hA : A.IsOrthonormalCols) (hB : Bᵀ.IsOrthonormalCols)
    (Xhat : P → M → Q → ℝ) (G : L → M → R → ℝ) :
    localCoreObj A Xhat B G =
      localCoreObj A Xhat B (localCoreOptUpdate A Xhat B) +
        (1 / 2 : ℝ) * core3Norm (G - localCoreOptUpdate A Xhat B) ^ 2 := by
  let Gstar := localCoreOptUpdate A Xhat B
  let ΔG := G - Gstar
  let Rres := Xhat - leftCoreContractRight A Gstar B
  let Dprop := leftCoreContractRight A ΔG B
  have hsplit : Xhat - leftCoreContractRight A G B = Rres - Dprop := by
    funext p m q
    simp only [Rres, Dprop, ΔG, leftCoreContractRight_sub, Pi.sub_apply]
    ring
  have horth : core3Inner Rres Dprop = 0 := by
    rw [core3Inner_leftCoreContractRight_right, localCoreOptUpdate_normal_eq hA hB Xhat]
    simp [core3Inner_def]
  have hDnorm : core3Norm Dprop ^ 2 = core3Norm ΔG ^ 2 := by
    rw [core3Norm_leftCoreContractRight_of_isOrthonormalCols hA hB]
  rw [localCoreObj_def, localCoreObj_def, hsplit, core3Norm_sub_sq, horth, hDnorm]
  ring

/-- **Proposition 4.1 (Monotonicity, `\label{prop:monotonic_convergence}`, L576–579)**:
under `A_k[t]ᵀ A_k[t] = I_{r_{k-1}}` and `B_k[t-1] B_k[t-1]ᵀ = I_{r_k}`, the update from
`G_k^{(old)}` to `G_k⋆` satisfies `f(G_k⋆) ≤ f(G_k^{(old)})`. -/
theorem localCoreObj_opt_le {P L M R Q : Type*}
    [Fintype P] [Fintype L] [Fintype M] [Fintype R] [Fintype Q] [DecidableEq L] [DecidableEq R]
    {A : Matrix P L ℝ} {B : Matrix R Q ℝ} (hA : A.IsOrthonormalCols) (hB : Bᵀ.IsOrthonormalCols)
    (Xhat : P → M → Q → ℝ) (Gold : L → M → R → ℝ) :
    localCoreObj A Xhat B (localCoreOptUpdate A Xhat B) ≤ localCoreObj A Xhat B Gold := by
  rw [localCoreObj_eq_opt_add_sq hA hB Xhat Gold]
  have hsq : 0 ≤ (1 / 2 : ℝ) * core3Norm (Gold - localCoreOptUpdate A Xhat B) ^ 2 := by
    positivity
  linarith

/-- Strict decrease in Proposition 4.1 whenever `G_k^{(old)} ≠ G_k⋆`. -/
theorem localCoreObj_opt_lt_of_ne {P L M R Q : Type*}
    [Fintype P] [Fintype L] [Fintype M] [Fintype R] [Fintype Q] [DecidableEq L] [DecidableEq R]
    {A : Matrix P L ℝ} {B : Matrix R Q ℝ} (hA : A.IsOrthonormalCols) (hB : Bᵀ.IsOrthonormalCols)
    (Xhat : P → M → Q → ℝ) {Gold : L → M → R → ℝ}
    (hne : Gold ≠ localCoreOptUpdate A Xhat B) :
    localCoreObj A Xhat B (localCoreOptUpdate A Xhat B) < localCoreObj A Xhat B Gold := by
  rw [localCoreObj_eq_opt_add_sq hA hB Xhat Gold]
  have hdiff : Gold - localCoreOptUpdate A Xhat B ≠ 0 := sub_ne_zero.mpr hne
  have hpos : 0 < core3Norm (Gold - localCoreOptUpdate A Xhat B) := by
    by_contra hle
    have h0 : core3Norm (Gold - localCoreOptUpdate A Xhat B) = 0 :=
      le_antisymm (not_lt.mp hle) (core3Norm_nonneg _)
    exact hdiff ((core3Norm_eq_zero_iff _).mp h0)
  have hsq : 0 < (1 / 2 : ℝ) * core3Norm (Gold - localCoreOptUpdate A Xhat B) ^ 2 := by
    positivity
  linarith

/-- Final weight vector update `g_n[t] ← A_n[t]ᵀ vec(X̄_t)` (Algorithm 1 line 27, L490 & L538). -/
def lastWeightOptUpdate {N R : Type*} [Fintype N] (An : Matrix N R ℝ) (x : N → ℝ) : R → ℝ :=
  Anᵀ.mulVec x

/-- Definitional expansion of `lastWeightOptUpdate`. -/
theorem lastWeightOptUpdate_def {N R : Type*} [Fintype N] (An : Matrix N R ℝ) (x : N → ℝ) :
    lastWeightOptUpdate An x = Anᵀ.mulVec x := by
  unfold lastWeightOptUpdate
  rfl

/-- Pythagorean identity for the final weight vector update under `Anᵀ An = I`:
`‖x - An g‖₂² = ‖x - An g⋆‖₂² + ‖g - g⋆‖₂²`. -/
theorem sum_sq_sub_mulVec_eq_opt_add_sq {N R : Type*} [Fintype N] [Fintype R] [DecidableEq R]
    {An : Matrix N R ℝ} (hA : An.IsOrthonormalCols) (x : N → ℝ) (g : R → ℝ) :
    ∑ i : N, (x i - An.mulVec g i) ^ 2 =
      ∑ i : N, (x i - An.mulVec (lastWeightOptUpdate An x) i) ^ 2 +
        ∑ α : R, (g α - lastWeightOptUpdate An x α) ^ 2 := by
  let gstar := lastWeightOptUpdate An x
  have hAtA : Anᵀ * An = 1 := Matrix.isOrthonormalCols_iff.mp hA
  have hAtAg : Anᵀ.mulVec (An.mulVec gstar) = gstar := by
    rw [Matrix.mulVec_mulVec, hAtA, Matrix.one_mulVec]
  have horth : ∑ i : N, (x i - An.mulVec gstar i) * An.mulVec (g - gstar) i = 0 := by
    calc ∑ i : N, (x i - An.mulVec gstar i) * ∑ α : R, An i α * (g α - gstar α)
        = ∑ α : R, (g α - gstar α) *
            (Anᵀ.mulVec x α - Anᵀ.mulVec (An.mulVec gstar) α) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          rw [← Finset.sum_sub_distrib, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by
          rw [hAtAg]
          refine Finset.sum_eq_zero fun α _ ↦ ?_
          have hgs : Anᵀ.mulVec x α = gstar α := rfl
          rw [hgs, sub_self, mul_zero]
  have hisom : ∑ i : N, An.mulVec (g - gstar) i ^ 2 = ∑ α : R, (g α - gstar α) ^ 2 := by
    calc ∑ i : N, (∑ α : R, An i α * (g α - gstar α)) ^ 2
        = ∑ α : R, ∑ β : R, (g α - gstar α) * ((Anᵀ * An) α β * (g β - gstar β)) := by
          simp_rw [sq, Finset.sum_mul, Finset.mul_sum, Matrix.mul_apply, Matrix.transpose_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun β _ ↦ ?_
          simp only [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ = ∑ α : R, (g α - gstar α) ^ 2 := by
          rw [hAtA]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          rw [Finset.sum_eq_single α]
          · simp [sq]
          · intro β _ hβα
            simp [Matrix.one_apply_ne hβα.symm]
          · intro hm
            exact False.elim (hm (Finset.mem_univ _))
  have hsplit : ∀ i : N,
      (x i - An.mulVec g i) ^ 2 =
        (x i - An.mulVec gstar i) ^ 2 -
          2 * ((x i - An.mulVec gstar i) * An.mulVec (g - gstar) i) +
          An.mulVec (g - gstar) i ^ 2 := fun i ↦ by
    have hlin : An.mulVec g i = An.mulVec gstar i + An.mulVec (g - gstar) i := by
      simp [Matrix.mulVec, dotProduct, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
    rw [hlin]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [horth, hisom]
  ring

/-- Monotonicity of the final weight vector update `g_n ← A_nᵀ vec(X̄_t)` (L490 & L538) under
left-orthogonality of `A_n`:
`‖X̄_t - spatialWithLast T gstar‖_F ≤ ‖X̄_t - spatialWithLast T gold‖_F`. -/
theorem frobeniusNorm_sub_spatialWithLast_opt_le {d : ℕ} {I : Fin d → ℕ} {r : Fin (d + 1) → ℕ}
    [NeZero (r 0)] (hI : ∀ p, 0 < I p)
    (Xbar : ((p : Fin d) → Fin (I p)) → ℝ)
    (T : TensorTrain.TTDecomposition d I r ℝ)
    (gold : Fin (r (Fin.last d)) → ℝ) :
    let An : Matrix ((p : Fin d) → Fin (I p)) (Fin (r (Fin.last d))) ℝ :=
      (prefixUnfoldMat hI T d le_rfl).submatrix (prefixIdxNatLastEquiv I).symm id
    An.IsOrthonormalCols →
    Matrix.frobeniusNorm (Xbar - spatialWithLast T (lastWeightOptUpdate An Xbar)) ≤
      Matrix.frobeniusNorm (Xbar - spatialWithLast T gold) := by
  intro An hAn
  have hmul : ∀ (g : Fin (r (Fin.last d)) → ℝ) (i : (p : Fin d) → Fin (I p)),
      An.mulVec g i = spatialWithLast T g i := by
    intro g i
    simp only [An, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
      prefixIdxNatLastEquiv, Equiv.coe_fn_symm_mk, prefixUnfoldMat_apply_restrict,
      spatialWithLast_apply]
  rw [Matrix.frobeniusNorm_def, Matrix.frobeniusNorm_def]
  refine Real.sqrt_le_sqrt ?_
  simp only [Matrix.frobeniusInner_def, Pi.sub_apply, ← sq, ← hmul]
  rw [sum_sq_sub_mulVec_eq_opt_add_sq hAn Xbar gold]
  have hnonneg : 0 ≤ ∑ α : Fin (r (Fin.last d)), (gold α - lastWeightOptUpdate An Xbar α) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

end LocalCoreOptimization

end Papers.arxiv_2606_31061
