module

public import Papers.arxiv_2609_37197.Preliminaries

/-!
# The $Q_0$-Property of Symmetric Rank-One Multiplicative Maps

This module formalizes the positive half of the rank-one multiplicative-map characterization on the
space of real symmetric matrices (`Matrix.SymmFrobenius n`), showing that whenever `A` is a
symmetric real matrix of rank `1`, the multiplicative congruence operator
$M_A(X) = A X A^\top$ (`Papers.arxiv_2609_37197.multiplicativeMap A`) possesses the $Q_0$-property
(`Papers.arxiv_2609_37197.HasQ0Property`):

1. **Rank-one feasible ray $\Gamma_{Q, u}$**: the scalar pencil feasibility set
   `Papers.arxiv_2609_37197.rankOneFeasibleRay Q u`
   ($\{\lambda \in \mathbb{R} : \lambda u u^\top + Q \succeq 0\}$), its upward monotonicity
   `Papers.arxiv_2609_37197.rankOneFeasibleRay_mono`, automatic symmetry of `Q` when nonempty, and
   nonvanishing of `u` when `Q` is not positive semidefinite and the ray is nonempty.
2. **Positivity, range membership, and spectral inertia of feasible pencils**: strict positivity of
   every element of `Papers.arxiv_2609_37197.rankOneFeasibleRay Q u` when `¬ Q.PosSemidef`
   (`Papers.arxiv_2609_37197.pos_of_mem_rankOneFeasibleRay`), column-space membership
   $u \in \mathcal{R}(Q)$
   (`Papers.arxiv_2609_37197.mem_range_mulVecLin_of_rankOneFeasibleRay_nonempty`), and existence
   of a unique negative eigenvalue of `Q` of algebraic and geometric multiplicity `1`
   (`Papers.arxiv_2609_37197.existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty`,
   `Papers.arxiv_2609_37197.card_neg_eigenvalues_eq_one_of_rankOneFeasibleRay_nonempty`,
   `Papers.arxiv_2609_37197.existsUnique_neg_eigenvalue_and_simple`,
   `Papers.arxiv_2609_37197.rankOneFeasibleRay_qprop`).
3. **Closed-form Moore–Penrose minimum of $\Gamma_{Q, u}$**: negativity of the Moore–Penrose
   quadratic form $u^\top Q^\dagger u < 0$
   (`Papers.arxiv_2609_37197.dotProduct_pinv_mulVec_neg`), closed-ray identification
   $\Gamma_{Q, u} = [-1 / (u^\top Q^\dagger u), \infty)$ and minimum formula
   $\min \Gamma_{Q, u} = -1 / (u^\top Q^\dagger u)$
   (`Papers.arxiv_2609_37197.isLeast_rankOneFeasibleRay`,
   `Papers.arxiv_2609_37197.rankOneFeasibleRay_eq_Ici`,
   `Papers.arxiv_2609_37197.sInf_rankOneFeasibleRay`), and singularity of the optimal pencil
   matrix $Q + \lambda_0 u u^\top$ witnessed by $x^0 = Q^\dagger u \neq 0$
   (`Papers.arxiv_2609_37197.pinv_mulVec_ne_zero`,
   `Papers.arxiv_2609_37197.add_min_rankOneFeasibleRay_mulVec_pinv_eq_zero`,
   `Papers.arxiv_2609_37197.not_isUnit_add_min_rankOneFeasibleRay`,
   `Papers.arxiv_2609_37197.det_add_min_rankOneFeasibleRay_eq_zero`,
   `Papers.arxiv_2609_37197.rankOneFeasibleRay_min_and_singular`).
4. **Explicit complementary solution and the $Q_0$-property for symmetric rank-one $A$**: symmetric
   rank-one outer-product factorization $A = \pm u u^\top$
   (`Papers.arxiv_2609_37197.IsSymm.exists_eq_vecMulVec_or_neg_of_rank_eq_one`), the explicit
   Moore–Penrose solution $X_0 = \lambda_0^3 x^0 (x^0)^\top$ to $\mathrm{SDLCP}(M_{u u^\top}, Q)$
   (`Papers.arxiv_2609_37197.isSDLCPSolution_multiplicativeMap_vecMulVec_self_pinv`), and the
   $Q_0$-property for $M_{u u^\top}$ and for every symmetric rank-one matrix $A$
   (`Papers.arxiv_2609_37197.hasQ0Property_multiplicativeMap_vecMulVec_self`,
   `Papers.arxiv_2609_37197.hasQ0Property_multiplicativeMap_of_isSymm_of_rank_eq_one`).

## Main declarations

All declarations are placed in `namespace Papers.arxiv_2609_37197`:

- **Feasible ray $\Gamma_{Q, u}$**:
  `rankOneFeasibleRay`, `rankOneFeasibleRay_def`, `mem_rankOneFeasibleRay_iff`,
  `rankOneFeasibleRay_mono`, `isSymm_of_mem_rankOneFeasibleRay`,
  `isSymm_of_rankOneFeasibleRay_nonempty`, `ne_zero_of_mem_rankOneFeasibleRay`,
  `ne_zero_of_rankOneFeasibleRay_nonempty`.
- **Spectral and range properties under feasibility**:
  `pos_of_mem_rankOneFeasibleRay`, `bddBelow_rankOneFeasibleRay`,
  `mem_range_mulVecLin_of_rankOneFeasibleRay_nonempty`,
  `existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty`,
  `card_neg_eigenvalues_eq_one_of_rankOneFeasibleRay_nonempty`,
  `existsUnique_neg_eigenvalue_and_simple`, `rankOneFeasibleRay_qprop`.
- **Moore–Penrose minimum of $\Gamma_{Q, u}$ and optimal pencil singularity**:
  `dotProduct_pinv_mulVec_neg`, `isLeast_rankOneFeasibleRay`, `rankOneFeasibleRay_eq_Ici`,
  `sInf_rankOneFeasibleRay`, `pinv_mulVec_ne_zero`,
  `add_min_rankOneFeasibleRay_mulVec_pinv_eq_zero`, `not_isUnit_add_min_rankOneFeasibleRay`,
  `det_add_min_rankOneFeasibleRay_eq_zero`, `rankOneFeasibleRay_min_and_singular`.
- **$Q_0$-property of symmetric rank-one multiplicative maps**:
  `IsSymm.exists_eq_vecMulVec_or_neg_of_rank_eq_one`,
  `isSDLCPSolution_multiplicativeMap_vecMulVec_self_pinv`,
  `hasQ0Property_multiplicativeMap_vecMulVec_self`,
  `hasQ0Property_multiplicativeMap_of_isSymm_of_rank_eq_one`.

## Source correspondence

- `arXiv:2609.37197v1`, Section 4 ("$M_A$ has $Q_0$-property, when $A$ is symmetric rank-one."):
  - Feasible ray $\Gamma_{Q, u}$ and upward closedness:
    `rankOneFeasibleRay`, `rankOneFeasibleRay_def`, `mem_rankOneFeasibleRay_iff`,
    `rankOneFeasibleRay_mono`, `isSymm_of_mem_rankOneFeasibleRay`,
    `isSymm_of_rankOneFeasibleRay_nonempty`, `ne_zero_of_mem_rankOneFeasibleRay`,
    `ne_zero_of_rankOneFeasibleRay_nonempty`, `bddBelow_rankOneFeasibleRay`,
    `rankOneFeasibleRay_eq_Ici`.
  - Theorem 4.1 (`\label{qprop1}`):
    `pos_of_mem_rankOneFeasibleRay`, `mem_range_mulVecLin_of_rankOneFeasibleRay_nonempty`,
    `existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty`,
    `card_neg_eigenvalues_eq_one_of_rankOneFeasibleRay_nonempty`,
    `existsUnique_neg_eigenvalue_and_simple`, `rankOneFeasibleRay_qprop`.
  - Theorem 4.2 (`\label{mugamma}`):
    `dotProduct_pinv_mulVec_neg`, `isLeast_rankOneFeasibleRay`, `sInf_rankOneFeasibleRay`,
    `pinv_mulVec_ne_zero`, `add_min_rankOneFeasibleRay_mulVec_pinv_eq_zero`,
    `not_isUnit_add_min_rankOneFeasibleRay`, `det_add_min_rankOneFeasibleRay_eq_zero`,
    `rankOneFeasibleRay_min_and_singular`.
  - Theorem 4.3 (`\label{symmetric}`):
    `IsSymm.exists_eq_vecMulVec_or_neg_of_rank_eq_one`,
    `isSDLCPSolution_multiplicativeMap_vecMulVec_self_pinv`,
    `hasQ0Property_multiplicativeMap_vecMulVec_self`,
    `hasQ0Property_multiplicativeMap_of_isSymm_of_rank_eq_one`.
-/

@[expose] public section

namespace Papers.arxiv_2609_37197

open Matrix Complementarity

/-! ### Rank-one feasible ray $\Gamma_{Q, u}$ and elementary cone consequences -/

section FeasibleRay

variable {n : Type*}

private lemma isSymm_vecMulVec_self (u : n → ℝ) : (vecMulVec u u).IsSymm := by
  ext i j
  simp [vecMulVec_apply, mul_comm]

private lemma posSemidef_vecMulVec_self (u : n → ℝ) : (vecMulVec u u).PosSemidef := by
  refine ⟨isHermitian_iff_isSymm.mpr (isSymm_vecMulVec_self u), fun x ↦ ?_⟩
  have hsum : (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * vecMulVec u u i j * xj) =
      (∑ i ∈ x.support, x i * u i) ^ 2 := by
    simp only [Finsupp.sum, star_trivial, vecMulVec_apply, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum]
  exact sq_nonneg _

/-- The **rank-one feasible ray** $\Gamma_{Q, u} = \{r \in \mathbb{R} : r u u^\top + Q \succeq 0\}$
associated with a real matrix `Q : Matrix n n ℝ` and vector `u : n → ℝ`. -/
def rankOneFeasibleRay (Q : Matrix n n ℝ) (u : n → ℝ) : Set ℝ :=
  {r : ℝ | (r • vecMulVec u u + Q).PosSemidef}

/-- Definitional expansion of `rankOneFeasibleRay`. -/
theorem rankOneFeasibleRay_def (Q : Matrix n n ℝ) (u : n → ℝ) :
    rankOneFeasibleRay Q u = {r : ℝ | (r • vecMulVec u u + Q).PosSemidef} := rfl

/-- Membership in `rankOneFeasibleRay Q u` holds if and only if
`r • Matrix.vecMulVec u u + Q` is positive semidefinite. -/
@[simp, grind =] theorem mem_rankOneFeasibleRay_iff {Q : Matrix n n ℝ} {u : n → ℝ} {r : ℝ} :
    r ∈ rankOneFeasibleRay Q u ↔ (r • vecMulVec u u + Q).PosSemidef := Iff.rfl

/-- Upward closedness of `rankOneFeasibleRay Q u`: if `r ≤ r'` and
`r ∈ rankOneFeasibleRay Q u`, then `r' ∈ rankOneFeasibleRay Q u`. -/
theorem rankOneFeasibleRay_mono {Q : Matrix n n ℝ} {u : n → ℝ} {r r' : ℝ}
    (hrr' : r ≤ r') (hr : r ∈ rankOneFeasibleRay Q u) :
    r' ∈ rankOneFeasibleRay Q u := by
  rw [mem_rankOneFeasibleRay_iff] at hr ⊢
  have hdecomp : r' • vecMulVec u u + Q =
      (r' - r) • vecMulVec u u + (r • vecMulVec u u + Q) := by
    module
  rw [hdecomp]
  exact ((posSemidef_vecMulVec_self u).smul (sub_nonneg.mpr hrr')).add hr

/-- If `r ∈ rankOneFeasibleRay Q u`, then `Q` is symmetric. -/
theorem isSymm_of_mem_rankOneFeasibleRay {Q : Matrix n n ℝ} {u : n → ℝ} {r : ℝ}
    (hr : r ∈ rankOneFeasibleRay Q u) :
    Q.IsSymm := by
  have hW : (r • vecMulVec u u + Q).IsSymm := isHermitian_iff_isSymm.mp hr.isHermitian
  have hsub : Q = (r • vecMulVec u u + Q) - r • vecMulVec u u := (add_sub_cancel_left _ _).symm
  rw [hsub]
  exact hW.sub ((isSymm_vecMulVec_self u).smul r)

/-- Nonemptiness of `rankOneFeasibleRay Q u` forces `Q` to be symmetric. -/
theorem isSymm_of_rankOneFeasibleRay_nonempty {Q : Matrix n n ℝ} {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    Q.IsSymm :=
  let ⟨_, hr⟩ := hne
  isSymm_of_mem_rankOneFeasibleRay hr

/-- If `Q` is not positive semidefinite and `r ∈ rankOneFeasibleRay Q u`, then `u ≠ 0`. -/
theorem ne_zero_of_mem_rankOneFeasibleRay {Q : Matrix n n ℝ} (hQ_not_psd : ¬ Q.PosSemidef)
    {u : n → ℝ} {r : ℝ} (hr : r ∈ rankOneFeasibleRay Q u) :
    u ≠ 0 := by
  rintro rfl
  apply hQ_not_psd
  rw [mem_rankOneFeasibleRay_iff] at hr
  have hzero : vecMulVec (0 : n → ℝ) (0 : n → ℝ) = 0 := by
    ext i j
    simp
  rwa [hzero, smul_zero, zero_add] at hr

/-- If `Q` is not positive semidefinite and `rankOneFeasibleRay Q u` is nonempty, then `u ≠ 0`. -/
theorem ne_zero_of_rankOneFeasibleRay_nonempty {Q : Matrix n n ℝ} (hQ_not_psd : ¬ Q.PosSemidef)
    {u : n → ℝ} (hne : (rankOneFeasibleRay Q u).Nonempty) :
    u ≠ 0 :=
  let ⟨_, hr⟩ := hne
  ne_zero_of_mem_rankOneFeasibleRay hQ_not_psd hr

/-- Whenever `Q` is not positive semidefinite, every scalar `r ∈ rankOneFeasibleRay Q u` is
strictly positive. -/
theorem pos_of_mem_rankOneFeasibleRay {Q : Matrix n n ℝ} (hQ_not_psd : ¬ Q.PosSemidef)
    {u : n → ℝ} {r : ℝ} (hr : r ∈ rankOneFeasibleRay Q u) :
    0 < r := by
  by_contra! hr_le
  apply hQ_not_psd
  rw [mem_rankOneFeasibleRay_iff] at hr
  have hsum : (-r) • vecMulVec u u + (r • vecMulVec u u + Q) = Q := by
    rw [neg_smul, neg_add_cancel_left]
  rw [← hsum]
  exact ((posSemidef_vecMulVec_self u).smul (neg_nonneg.mpr hr_le)).add hr

/-- Whenever `Q` is not positive semidefinite, `rankOneFeasibleRay Q u` is bounded below (for
instance by `0`). -/
theorem bddBelow_rankOneFeasibleRay {Q : Matrix n n ℝ} (hQ_not_psd : ¬ Q.PosSemidef)
    (u : n → ℝ) :
    BddBelow (rankOneFeasibleRay Q u) :=
  ⟨0, fun _ hr ↦ (pos_of_mem_rankOneFeasibleRay hQ_not_psd hr).le⟩

end FeasibleRay

/-! ### Range membership and unique simple negative eigenvalue under feasibility -/

section SpectralHelpers

variable {n : Type*} [Fintype n]

private lemma vecMulVec_mulVec_real (x y z : n → ℝ) :
    vecMulVec x y *ᵥ z = (y ⬝ᵥ z) • x := by
  ext i
  simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma dotProduct_vecMulVec_self_mulVec (u x y : n → ℝ) :
    x ⬝ᵥ (vecMulVec u u *ᵥ y) = (u ⬝ᵥ x) * (u ⬝ᵥ y) := by
  rw [vecMulVec_mulVec_real, dotProduct_smul, smul_eq_mul, dotProduct_comm x u]
  ring

private lemma mulVec_dotProduct_symm {Q : Matrix n n ℝ} (hQ : Q.IsSymm) (x y : n → ℝ) :
    (Q *ᵥ x) ⬝ᵥ y = x ⬝ᵥ (Q *ᵥ y) := by
  calc (Q *ᵥ x) ⬝ᵥ y
    _ = y ⬝ᵥ (Q *ᵥ x) := dotProduct_comm _ _
    _ = (y ᵥ* Q) ⬝ᵥ x := dotProduct_mulVec y Q x
    _ = (Qᵀ *ᵥ y) ⬝ᵥ x := by rw [mulVec_transpose]
    _ = (Q *ᵥ y) ⬝ᵥ x := by rw [hQ.eq]
    _ = x ⬝ᵥ (Q *ᵥ y) := dotProduct_comm _ _

private lemma eigenvectorBasis_dotProduct [DecidableEq n] {Q : Matrix n n ℝ}
    (hH : Q.IsHermitian) (i j : n) :
    (⇑(hH.eigenvectorBasis i) : n → ℝ) ⬝ᵥ ⇑(hH.eigenvectorBasis j) =
      if i = j then 1 else 0 := by
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  have hvi : U *ᵥ Pi.single i (1 : ℝ) = ⇑(hH.eigenvectorBasis i) :=
    hH.eigenvectorUnitary_mulVec i
  have hvj : Uᵀ *ᵥ ⇑(hH.eigenvectorBasis j) = Pi.single j (1 : ℝ) := by
    simpa only [U, star_eq_conjTranspose, conjTranspose_eq_transpose_of_trivial] using
      hH.star_eigenvectorUnitary_mulVec j
  calc (⇑(hH.eigenvectorBasis i) : n → ℝ) ⬝ᵥ ⇑(hH.eigenvectorBasis j)
    _ = ⇑(hH.eigenvectorBasis j) ⬝ᵥ (U *ᵥ Pi.single i (1 : ℝ)) := by
        rw [hvi, dotProduct_comm]
    _ = (Uᵀ *ᵥ ⇑(hH.eigenvectorBasis j)) ⬝ᵥ Pi.single i (1 : ℝ) := by
        rw [dotProduct_mulVec, mulVec_transpose]
    _ = Pi.single j (1 : ℝ) ⬝ᵥ Pi.single i (1 : ℝ) := by rw [hvj]
    _ = if i = j then 1 else 0 := by
        simp only [dotProduct, Pi.single_apply]
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]

private lemma exists_neg_eigenvalue_index [DecidableEq n] {Q : Matrix n n ℝ}
    (hH : Q.IsHermitian) (hQ_not_psd : ¬ Q.PosSemidef) :
    ∃ i : n, hH.eigenvalues i < 0 := by
  rw [hH.posSemidef_iff_eigenvalues_nonneg, Pi.le_def] at hQ_not_psd
  push Not at hQ_not_psd
  exact hQ_not_psd

/-- If the symmetric matrix `Q` is not positive semidefinite and `rankOneFeasibleRay Q u` is
nonempty, then `u` belongs to the column space $\mathcal{R}(Q)$
(`LinearMap.range Q.mulVecLin`). -/
theorem mem_range_mulVecLin_of_rankOneFeasibleRay_nonempty {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    u ∈ LinearMap.range Q.mulVecLin := by
  classical
  rw [IsSymm.mem_range_mulVecLin_iff_forall_ker hQ]
  intro z hz
  obtain ⟨r, hr⟩ := hne
  have hr_pos : 0 < r := pos_of_mem_rankOneFeasibleRay hQ_not_psd hr
  let hH : Q.IsHermitian := isHermitian_iff_isSymm.mpr hQ
  obtain ⟨i₀, hi₀⟩ := exists_neg_eigenvalue_index hH hQ_not_psd
  let v : n → ℝ := ⇑(hH.eigenvectorBasis i₀)
  let μ : ℝ := -hH.eigenvalues i₀
  have hμ_pos : 0 < μ := neg_pos.mpr hi₀
  have hQv : Q *ᵥ v = (-μ) • v := by
    simpa only [v, μ, neg_neg] using hH.mulVec_eigenvectorBasis i₀
  have hvv : v ⬝ᵥ v = 1 := by
    simpa only [v, ↓reduceIte] using eigenvectorBasis_dotProduct hH i₀ i₀
  let W : Matrix n n ℝ := r • vecMulVec u u + Q
  have hW : W.PosSemidef := mem_rankOneFeasibleRay_iff.mp hr
  have hvvW : v ⬝ᵥ (W *ᵥ v) = r * (u ⬝ᵥ v) ^ 2 - μ := by
    simp only [W, add_mulVec, smul_mulVec, hQv, dotProduct_add, dotProduct_smul,
      dotProduct_vecMulVec_self_mulVec, smul_eq_mul, hvv, sq]
    ring
  have hzzW : z ⬝ᵥ (W *ᵥ z) = r * (u ⬝ᵥ z) ^ 2 := by
    simp only [W, add_mulVec, smul_mulVec, hz, add_zero, dotProduct_smul,
      dotProduct_vecMulVec_self_mulVec, smul_eq_mul, sq]
  have hvzW : v ⬝ᵥ (W *ᵥ z) = r * (u ⬝ᵥ v) * (u ⬝ᵥ z) := by
    simp only [W, add_mulVec, smul_mulVec, hz, add_zero, dotProduct_smul,
      dotProduct_vecMulVec_self_mulVec, smul_eq_mul]
    ring
  have hdet := PosSemidef.det_gram_two_nonneg hW v z
  rw [hvvW, hzzW, hvzW] at hdet
  have hsimp : (r * (u ⬝ᵥ v) ^ 2 - μ) * (r * (u ⬝ᵥ z) ^ 2) - (r * (u ⬝ᵥ v) * (u ⬝ᵥ z)) ^ 2 =
      -(μ * r) * (u ⬝ᵥ z) ^ 2 := by ring
  rw [hsimp] at hdet
  have hsq_le : (u ⬝ᵥ z) ^ 2 ≤ 0 := by nlinarith [mul_pos hμ_pos hr_pos]
  exact sq_eq_zero_iff.mp (le_antisymm hsq_le (sq_nonneg _))

end SpectralHelpers

section SpectralInertia

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- If the symmetric matrix `Q` is not positive semidefinite and `rankOneFeasibleRay Q u` is
nonempty, then `Q` has a unique negative eigenvalue in its indexed spectral family
`(isHermitian_iff_isSymm.mpr hQ).eigenvalues`. -/
theorem existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    ∃! i : n, (isHermitian_iff_isSymm.mpr hQ).eigenvalues i < 0 := by
  let hH : Q.IsHermitian := isHermitian_iff_isSymm.mpr hQ
  obtain ⟨i₁, hi₁⟩ := exists_neg_eigenvalue_index hH hQ_not_psd
  refine ⟨i₁, hi₁, fun i₂ hi₂ ↦ ?_⟩
  by_contra hne_idx
  obtain ⟨r, hr⟩ := hne
  have hr_pos : 0 < r := pos_of_mem_rankOneFeasibleRay hQ_not_psd hr
  let W : Matrix n n ℝ := r • vecMulVec u u + Q
  have hW : W.PosSemidef := mem_rankOneFeasibleRay_iff.mp hr
  let v : n → ℝ := ⇑(hH.eigenvectorBasis i₂)
  let w : n → ℝ := ⇑(hH.eigenvectorBasis i₁)
  let μ₁ : ℝ := -hH.eigenvalues i₂
  let μ₂ : ℝ := -hH.eigenvalues i₁
  have hμ₁_pos : 0 < μ₁ := neg_pos.mpr hi₂
  have hμ₂_pos : 0 < μ₂ := neg_pos.mpr hi₁
  have hQv : Q *ᵥ v = (-μ₁) • v := by
    simpa only [v, μ₁, neg_neg] using hH.mulVec_eigenvectorBasis i₂
  have hQw : Q *ᵥ w = (-μ₂) • w := by
    simpa only [w, μ₂, neg_neg] using hH.mulVec_eigenvectorBasis i₁
  have hvv : v ⬝ᵥ v = 1 := by
    simpa only [v, ↓reduceIte] using eigenvectorBasis_dotProduct hH i₂ i₂
  have hww : w ⬝ᵥ w = 1 := by
    simpa only [w, ↓reduceIte] using eigenvectorBasis_dotProduct hH i₁ i₁
  have hvw : v ⬝ᵥ w = 0 := by
    simpa only [v, w, hne_idx, ↓reduceIte] using eigenvectorBasis_dotProduct hH i₂ i₁
  let ε₁ : ℝ := u ⬝ᵥ v
  let ε₂ : ℝ := u ⬝ᵥ w
  have hvvW : v ⬝ᵥ (W *ᵥ v) = -μ₁ + r * ε₁ ^ 2 := by
    simp only [W, ε₁, add_mulVec, smul_mulVec, hQv, dotProduct_add, dotProduct_smul,
      dotProduct_vecMulVec_self_mulVec, smul_eq_mul, hvv, sq]
    ring
  have hwwW : w ⬝ᵥ (W *ᵥ w) = -μ₂ + r * ε₂ ^ 2 := by
    simp only [W, ε₂, add_mulVec, smul_mulVec, hQw, dotProduct_add, dotProduct_smul,
      dotProduct_vecMulVec_self_mulVec, smul_eq_mul, hww, sq]
    ring
  have hvwW : v ⬝ᵥ (W *ᵥ w) = r * ε₁ * ε₂ := by
    simp only [W, ε₁, ε₂, add_mulVec, smul_mulVec, hQw, dotProduct_add, dotProduct_smul,
      dotProduct_vecMulVec_self_mulVec, smul_eq_mul, hvw, mul_zero, add_zero]
    ring
  have hdiag₁ : 0 ≤ -μ₁ + r * ε₁ ^ 2 := by
    have hv_nn := hW.dotProduct_mulVec_nonneg v
    rwa [star_trivial, hvvW] at hv_nn
  have hdiag₂ : 0 ≤ -μ₂ + r * ε₂ ^ 2 := by
    have hw_nn := hW.dotProduct_mulVec_nonneg w
    rwa [star_trivial, hwwW] at hw_nn
  have hε₂_pos : 0 < ε₂ ^ 2 := by
    by_contra! hε₂_le
    have hε₂_zero : ε₂ ^ 2 = 0 := le_antisymm hε₂_le (sq_nonneg _)
    rw [hε₂_zero, mul_zero] at hdiag₂
    linarith
  have hdet := PosSemidef.det_gram_two_nonneg hW v w
  rw [hvvW, hwwW, hvwW] at hdet
  have hdet_eq : (-μ₁ + r * ε₁ ^ 2) * (-μ₂ + r * ε₂ ^ 2) - (r * ε₁ * ε₂) ^ 2 =
      μ₁ * μ₂ - r * (μ₁ * ε₂ ^ 2 + μ₂ * ε₁ ^ 2) := by ring
  rw [hdet_eq] at hdet
  have hmul : μ₁ * μ₂ ≤ r * μ₂ * ε₁ ^ 2 := by nlinarith
  have hpos_term : 0 < r * μ₁ * ε₂ ^ 2 := mul_pos (mul_pos hr_pos hμ₁_pos) hε₂_pos
  nlinarith

/-- Under the hypotheses of
`existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty`, the number of negative
eigenvalues of `Q` counted with multiplicity equals `1`. -/
theorem card_neg_eigenvalues_eq_one_of_rankOneFeasibleRay_nonempty {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    Fintype.card {i : n // (isHermitian_iff_isSymm.mpr hQ).eigenvalues i < 0} = 1 := by
  obtain ⟨i₀, hi₀, huniq⟩ :=
    existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty hQ hQ_not_psd hne
  exact Fintype.card_eq_one_iff.mpr ⟨⟨i₀, hi₀⟩, fun ⟨j, hj⟩ ↦ Subtype.ext (huniq j hj)⟩

/-- If the symmetric matrix `Q` is not positive semidefinite and `rankOneFeasibleRay Q u` is
nonempty, then `Q` has a unique negative real spectral value `μ`, and `μ` is simple both as a root
of `Q.charpoly` (`Q.charpoly.rootMultiplicity μ = 1`) and as an eigenvalue of `Q.mulVecLin`
(`Module.finrank ℝ (Module.End.eigenspace Q.mulVecLin μ) = 1`). -/
theorem existsUnique_neg_eigenvalue_and_simple {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    (∃! μ : ℝ, μ < 0 ∧ μ ∈ spectrum ℝ Q) ∧
      ∀ μ : ℝ, μ < 0 → μ ∈ spectrum ℝ Q →
        Q.charpoly.rootMultiplicity μ = 1 ∧
          Module.finrank ℝ (Module.End.eigenspace Q.mulVecLin μ) = 1 := by
  let hH : Q.IsHermitian := isHermitian_iff_isSymm.mpr hQ
  obtain ⟨i₀, hi₀, huniq⟩ :=
    existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty hQ hQ_not_psd hne
  have hidx_iff : ∀ j : n, hH.eigenvalues j = hH.eigenvalues i₀ ↔ j = i₀ := fun j ↦
    ⟨fun hj ↦ huniq j (by change hH.eigenvalues j < 0; rw [hj]; exact hi₀),
      fun hj ↦ congrArg hH.eigenvalues hj⟩
  refine ⟨⟨hH.eigenvalues i₀, ⟨hi₀, hH.eigenvalues_mem_spectrum_real i₀⟩, ?_⟩, ?_⟩
  · rintro μ ⟨hμ_neg, hμ_spec⟩
    rw [hH.spectrum_real_eq_range_eigenvalues] at hμ_spec
    obtain ⟨j, rfl⟩ := hμ_spec
    exact congrArg hH.eigenvalues (huniq j hμ_neg)
  · intro μ hμ_neg hμ_spec
    rw [hH.spectrum_real_eq_range_eigenvalues] at hμ_spec
    obtain ⟨j₀, rfl⟩ := hμ_spec
    have hj₀ : j₀ = i₀ := huniq j₀ hμ_neg
    rw [hj₀]
    refine ⟨?_, ?_⟩
    · rw [← Polynomial.count_roots, hH.roots_charpoly_eq_eigenvalues]
      have hcomp : (RCLike.ofReal ∘ hH.eigenvalues : n → ℝ) = hH.eigenvalues := rfl
      rw [hcomp, Multiset.count_map]
      have hflt : Finset.univ.filter (fun j : n ↦ hH.eigenvalues i₀ = hH.eigenvalues j) = {i₀} := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ (hidx_iff j).mp h.symm, fun h ↦ ((hidx_iff j).mpr h).symm⟩
      rw [← Finset.filter_val, ← Finset.card_def, hflt, Finset.card_singleton]
    · let v₀ : n → ℝ := ⇑(hH.eigenvectorBasis i₀)
      have hv₀_one : v₀ ⬝ᵥ v₀ = 1 := by
        simpa only [v₀, ↓reduceIte] using eigenvectorBasis_dotProduct hH i₀ i₀
      have hv₀_ne : v₀ ≠ 0 := fun h0 ↦ by simp [h0] at hv₀_one
      have heig_eq : Module.End.eigenspace Q.mulVecLin (hH.eigenvalues i₀) =
          Submodule.span ℝ {v₀} := by
        refine le_antisymm ?_ ?_
        · intro x hx
          rw [Module.End.mem_eigenspace_iff, mulVecLin_apply] at hx
          let U : Matrix n n ℝ := hH.eigenvectorUnitary
          have hU : U * Uᵀ = 1 := by
            simpa only [U, Unitary.coe_star, star_eq_conjTranspose,
              conjTranspose_eq_transpose_of_trivial] using
              Unitary.coe_mul_star_self hH.eigenvectorUnitary
          have hx_expand : x = U *ᵥ (Uᵀ *ᵥ x) := by
            rw [mulVec_mulVec, hU, one_mulVec]
          have hcoord : Uᵀ *ᵥ x = ((Uᵀ *ᵥ x) i₀) • Pi.single i₀ (1 : ℝ) := by
            ext j
            by_cases hj : j = i₀
            · subst hj
              simp
            · simp only [Pi.smul_apply, Pi.single_apply, hj, ↓reduceIte, smul_eq_mul, mul_zero]
              let vj : n → ℝ := ⇑(hH.eigenvectorBasis j)
              have hvj_x : (Uᵀ *ᵥ x) j = vj ⬝ᵥ x := by
                change (Uᵀ j) ⬝ᵥ x = vj ⬝ᵥ x
                rw [hH.eigenvectorUnitary_transpose_apply j]
              have h1 : vj ⬝ᵥ (Q *ᵥ x) = hH.eigenvalues i₀ * (vj ⬝ᵥ x) := by
                rw [hx, dotProduct_smul, smul_eq_mul]
              have h2 : vj ⬝ᵥ (Q *ᵥ x) = hH.eigenvalues j * (vj ⬝ᵥ x) := by
                rw [← mulVec_dotProduct_symm hQ vj x, hH.mulVec_eigenvectorBasis j,
                  smul_dotProduct, smul_eq_mul]
              have hdiff : (hH.eigenvalues j - hH.eigenvalues i₀) * (vj ⬝ᵥ x) = 0 := by linarith
              have hne_eig : hH.eigenvalues j - hH.eigenvalues i₀ ≠ 0 :=
                sub_ne_zero.mpr fun heq ↦ hj ((hidx_iff j).mp heq)
              rw [hvj_x]
              exact (mul_eq_zero.mp hdiff).resolve_left hne_eig
          rw [hx_expand, hcoord, mulVec_smul, hH.eigenvectorUnitary_mulVec i₀]
          exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
        · refine Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ?_)
          rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, mulVecLin_apply]
          exact hH.mulVec_eigenvectorBasis i₀
      rw [heig_eq, finrank_span_singleton hv₀_ne]

/-- Combined spectral and range properties of a symmetric non-positive-semidefinite matrix `Q`
with nonempty feasible ray `rankOneFeasibleRay Q u`:
1. every `r ∈ rankOneFeasibleRay Q u` satisfies `0 < r`;
2. `u` lies in the column space `LinearMap.range Q.mulVecLin`;
3. `Q` has a unique negative eigenvalue, which is simple. -/
theorem rankOneFeasibleRay_qprop {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    (∀ r ∈ rankOneFeasibleRay Q u, 0 < r) ∧
      u ∈ LinearMap.range Q.mulVecLin ∧
      (∃! i : n, (isHermitian_iff_isSymm.mpr hQ).eigenvalues i < 0) ∧
      (∃! μ : ℝ, μ < 0 ∧ μ ∈ spectrum ℝ Q) ∧
      ∀ μ : ℝ, μ < 0 → μ ∈ spectrum ℝ Q →
        Q.charpoly.rootMultiplicity μ = 1 ∧
          Module.finrank ℝ (Module.End.eigenspace Q.mulVecLin μ) = 1 :=
  let hspec := existsUnique_neg_eigenvalue_and_simple hQ hQ_not_psd hne
  ⟨fun _ hr ↦ pos_of_mem_rankOneFeasibleRay hQ_not_psd hr,
    mem_range_mulVecLin_of_rankOneFeasibleRay_nonempty hQ hQ_not_psd hne,
    existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty hQ hQ_not_psd hne,
    hspec.1, hspec.2⟩

end SpectralInertia

/-! ### Closed-form Moore–Penrose minimum of $\Gamma_{Q, u}$ and optimal pencil singularity -/

section MinFeasibleRay

variable {n : Type*} [Fintype n]

private lemma dotProduct_pinv_mulVec_eq_sum_eigenvalues [DecidableEq n] {Q : Matrix n n ℝ}
    (hH : Q.IsHermitian) (u : n → ℝ) :
    u ⬝ᵥ (Q.pinv *ᵥ u) =
      ∑ j : n, (hH.eigenvalues j)⁻¹ * (u ⬝ᵥ ⇑(hH.eigenvectorBasis j)) ^ 2 := by
  let U : Matrix n n ℝ := hH.eigenvectorUnitary
  let d : n → ℝ := hH.eigenvalues
  have hUtu : ∀ j : n, (Uᵀ *ᵥ u) j = u ⬝ᵥ ⇑(hH.eigenvectorBasis j) := fun j ↦ by
    calc (Uᵀ *ᵥ u) j
      _ = (Uᵀ j) ⬝ᵥ u := rfl
      _ = ⇑(hH.eigenvectorBasis j) ⬝ᵥ u := by rw [hH.eigenvectorUnitary_transpose_apply j]
      _ = u ⬝ᵥ ⇑(hH.eigenvectorBasis j) := dotProduct_comm _ _
  rw [IsHermitian.pinv_eq hH, ← mulVec_mulVec, ← mulVec_mulVec]
  calc u ⬝ᵥ (U *ᵥ (diagonal (fun j ↦ (d j)⁻¹) *ᵥ (Uᵀ *ᵥ u)))
    _ = (Uᵀ *ᵥ u) ⬝ᵥ (diagonal (fun j ↦ (d j)⁻¹) *ᵥ (Uᵀ *ᵥ u)) := by
        rw [dotProduct_mulVec, mulVec_transpose]
    _ = ∑ j : n, (Uᵀ *ᵥ u) j * ((d j)⁻¹ * (Uᵀ *ᵥ u) j) := by
        simp only [dotProduct, mulVec_diagonal]
    _ = ∑ j : n, (d j)⁻¹ * (u ⬝ᵥ ⇑(hH.eigenvectorBasis j)) ^ 2 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hUtu j]
        ring

private lemma dotProduct_pinv_mulVec_neg_and_le {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    u ⬝ᵥ (Q.pinv *ᵥ u) < 0 ∧
      ∀ r ∈ rankOneFeasibleRay Q u, -1 / (u ⬝ᵥ (Q.pinv *ᵥ u)) ≤ r := by
  classical
  let hH : Q.IsHermitian := isHermitian_iff_isSymm.mpr hQ
  obtain ⟨i₀, hi₀, huniq⟩ :=
    existsUnique_neg_eigenvalue_index_of_rankOneFeasibleRay_nonempty hQ hQ_not_psd hne
  let v : n → ℝ := ⇑(hH.eigenvectorBasis i₀)
  let μ : ℝ := -hH.eigenvalues i₀
  have hμ_pos : 0 < μ := neg_pos.mpr hi₀
  have hQv : Q *ᵥ v = (-μ) • v := by
    simpa only [v, μ, neg_neg] using hH.mulVec_eigenvectorBasis i₀
  have hvv : v ⬝ᵥ v = 1 := by
    simpa only [v, ↓reduceIte] using eigenvectorBasis_dotProduct hH i₀ i₀
  let η₀ : ℝ := u ⬝ᵥ v
  let x₀ : n → ℝ := Q.pinv *ᵥ u
  let μs : ℝ := u ⬝ᵥ x₀
  let S : ℝ := ∑ j ∈ Finset.univ.erase i₀,
    (hH.eigenvalues j)⁻¹ * (u ⬝ᵥ ⇑(hH.eigenvectorBasis j)) ^ 2
  have hμs_eq : μs = -(η₀ ^ 2) / μ + S := by
    have hsum := dotProduct_pinv_mulVec_eq_sum_eigenvalues hH u
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)] at hsum
    have hi₀_term : (hH.eigenvalues i₀)⁻¹ * (u ⬝ᵥ ⇑(hH.eigenvectorBasis i₀)) ^ 2 =
        -(η₀ ^ 2) / μ := by
      have hdi₀ : hH.eigenvalues i₀ = -μ := by simp [μ]
      rw [hdi₀]
      change (-μ)⁻¹ * η₀ ^ 2 = -(η₀ ^ 2) / μ
      field_simp [hμ_pos.ne']
    simpa only [μs, x₀, S, hi₀_term] using hsum
  have hS_nonneg : 0 ≤ S := by
    refine Finset.sum_nonneg fun j hj ↦ ?_
    have hj_ne : j ≠ i₀ := Finset.ne_of_mem_erase hj
    have hdj_nn : 0 ≤ hH.eigenvalues j := by
      by_contra! hdj_neg
      exact hj_ne (huniq j hdj_neg)
    exact mul_nonneg (inv_nonneg.mpr hdj_nn) (sq_nonneg _)
  have hv_quad : ∀ r ∈ rankOneFeasibleRay Q u, μ ≤ r * η₀ ^ 2 := fun r hr ↦ by
    have hv_nn := (mem_rankOneFeasibleRay_iff.mp hr).dotProduct_mulVec_nonneg v
    simp only [star_trivial, add_mulVec, smul_mulVec, hQv, dotProduct_add, dotProduct_smul,
      dotProduct_vecMulVec_self_mulVec, smul_eq_mul, hvv] at hv_nn
    have hsq_η₀ : u ⬝ᵥ v * (u ⬝ᵥ v) = η₀ ^ 2 := (sq η₀).symm
    linarith
  have ⟨r₀, hr₀⟩ := hne
  have hr₀_pos : 0 < r₀ := pos_of_mem_rankOneFeasibleRay hQ_not_psd hr₀
  have hη₀_sq_pos : 0 < η₀ ^ 2 := by
    by_contra! hle
    have hzero : η₀ ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
    have hle_μ := hv_quad r₀ hr₀
    rw [hzero, mul_zero] at hle_μ
    linarith
  rcases hS_nonneg.eq_or_lt with hS0 | hS_pos
  · have hμs_val : μs = -(η₀ ^ 2) / μ := by rw [hμs_eq, ← hS0, add_zero]
    have hμs_neg : μs < 0 := by
      rw [hμs_val]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos hη₀_sq_pos) hμ_pos
    have hinv_val : -1 / μs = μ / η₀ ^ 2 := by
      rw [hμs_val]
      field_simp [hμ_pos.ne', hη₀_sq_pos.ne']
    refine ⟨hμs_neg, fun r hr ↦ ?_⟩
    rw [hinv_val, div_le_iff₀ hη₀_sq_pos]
    exact hv_quad r hr
  · have hu_range : u ∈ LinearMap.range Q.mulVecLin :=
      mem_range_mulVecLin_of_rankOneFeasibleRay_nonempty hQ hQ_not_psd hne
    have hQx₀ : Q *ᵥ x₀ = u := mulVec_pinv_mulVec_of_mem_range hu_range
    have hδ_eq : μ * μs + η₀ ^ 2 = μ * S := by
      rw [hμs_eq]
      field_simp [hμ_pos.ne']
      ring
    have hδ_pos : 0 < μ * μs + η₀ ^ 2 := by
      rw [hδ_eq]
      exact mul_pos hμ_pos hS_pos
    have hone_add_le : ∀ r ∈ rankOneFeasibleRay Q u, 1 + r * μs ≤ 0 := fun r hr ↦ by
      let W : Matrix n n ℝ := r • vecMulVec u u + Q
      have hW : W.PosSemidef := mem_rankOneFeasibleRay_iff.mp hr
      have hWx₀ : W *ᵥ x₀ = (1 + r * μs) • u := by
        simp only [W, add_mulVec, smul_mulVec, vecMulVec_mulVec_real, hQx₀, μs]
        ext i
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have hvvW : v ⬝ᵥ (W *ᵥ v) = -μ + r * η₀ ^ 2 := by
        simp only [W, η₀, add_mulVec, smul_mulVec, hQv, dotProduct_add, dotProduct_smul,
          dotProduct_vecMulVec_self_mulVec, smul_eq_mul, hvv, sq]
        ring
      have hxxW : x₀ ⬝ᵥ (W *ᵥ x₀) = μs * (1 + r * μs) := by
        rw [hWx₀, dotProduct_smul, smul_eq_mul, dotProduct_comm x₀ u]
        change (1 + r * μs) * μs = μs * (1 + r * μs)
        ring
      have hvxW : v ⬝ᵥ (W *ᵥ x₀) = η₀ * (1 + r * μs) := by
        rw [hWx₀, dotProduct_smul, smul_eq_mul, dotProduct_comm v u]
        change (1 + r * μs) * η₀ = η₀ * (1 + r * μs)
        ring
      have hdet := PosSemidef.det_gram_two_nonneg hW v x₀
      rw [hvvW, hxxW, hvxW] at hdet
      have hfac : (-μ + r * η₀ ^ 2) * (μs * (1 + r * μs)) - (η₀ * (1 + r * μs)) ^ 2 =
          -(1 + r * μs) * (μ * μs + η₀ ^ 2) := by ring
      rw [hfac] at hdet
      nlinarith
    have hr₀_le : 1 + r₀ * μs ≤ 0 := hone_add_le r₀ hr₀
    have hμs_neg : μs < 0 := by nlinarith
    refine ⟨hμs_neg, fun r hr ↦ ?_⟩
    have hr_le : 1 + r * μs ≤ 0 := hone_add_le r hr
    have hpos_neg : 0 < -μs := neg_pos.mpr hμs_neg
    have hrew : -1 / μs = 1 / (-μs) := by ring
    rw [hrew, div_le_iff₀ hpos_neg]
    linarith

/-- Under `Q.IsSymm`, `¬ Q.PosSemidef`, and `(rankOneFeasibleRay Q u).Nonempty`, the Moore–Penrose
quadratic form `u ⬝ᵥ (Q.pinv *ᵥ u)` is strictly negative. -/
theorem dotProduct_pinv_mulVec_neg {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    u ⬝ᵥ (Q.pinv *ᵥ u) < 0 :=
  (dotProduct_pinv_mulVec_neg_and_le hQ hQ_not_psd hne).1

/-- Under `Q.IsSymm`, `¬ Q.PosSemidef`, and `(rankOneFeasibleRay Q u).Nonempty`, the scalar
`-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))` is the minimum element of `rankOneFeasibleRay Q u`. -/
theorem isLeast_rankOneFeasibleRay {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    IsLeast (rankOneFeasibleRay Q u) (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) := by
  obtain ⟨hμs_neg, hlow⟩ := dotProduct_pinv_mulVec_neg_and_le hQ hQ_not_psd hne
  refine ⟨?_, hlow⟩
  rw [mem_rankOneFeasibleRay_iff]
  let x₀ : n → ℝ := Q.pinv *ᵥ u
  let μs : ℝ := u ⬝ᵥ x₀
  have hμs_ne : μs ≠ 0 := hμs_neg.ne
  have hu_range : u ∈ LinearMap.range Q.mulVecLin :=
    mem_range_mulVecLin_of_rankOneFeasibleRay_nonempty hQ hQ_not_psd hne
  have hQx₀ : Q *ᵥ x₀ = u := mulVec_pinv_mulVec_of_mem_range hu_range
  obtain ⟨r₀, hr₀⟩ := hne
  have hr₀_psd : (r₀ • vecMulVec u u + Q).PosSemidef := mem_rankOneFeasibleRay_iff.mp hr₀
  have horth_nonneg : ∀ y : n → ℝ, u ⬝ᵥ y = 0 → 0 ≤ y ⬝ᵥ (Q *ᵥ y) := fun y huy ↦ by
    have hy := hr₀_psd.dotProduct_mulVec_nonneg y
    simp only [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
      dotProduct_vecMulVec_self_mulVec, huy, mul_zero, smul_eq_mul, zero_add] at hy
    exact hy
  have hsymm_opt : ((-1 / μs) • vecMulVec u u + Q).IsSymm :=
    ((isSymm_vecMulVec_self u).smul (-1 / μs)).add hQ
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (isHermitian_iff_isSymm.mpr hsymm_opt) fun x ↦ ?_
  let α : ℝ := (u ⬝ᵥ x) / μs
  let y : n → ℝ := x - α • x₀
  have huy : u ⬝ᵥ y = 0 := by
    simp only [y, α, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    change u ⬝ᵥ x - (u ⬝ᵥ x) / μs * μs = 0
    field_simp [hμs_ne]
    ring
  have hyQ : 0 ≤ y ⬝ᵥ (Q *ᵥ y) := horth_nonneg y huy
  have hx₀Qx : x₀ ⬝ᵥ (Q *ᵥ x) = u ⬝ᵥ x := by
    rw [← mulVec_dotProduct_symm hQ x₀ x, hQx₀]
  have hyQ_eq : y ⬝ᵥ (Q *ᵥ y) = star x ⬝ᵥ (((-1 / μs) • vecMulVec u u + Q) *ᵥ x) := by
    have hLHS : y ⬝ᵥ (Q *ᵥ y) = x ⬝ᵥ (Q *ᵥ x) - 2 * α * (u ⬝ᵥ x) + α ^ 2 * μs := by
      simp only [y, mulVec_sub, mulVec_smul, hQx₀, sub_dotProduct, dotProduct_sub,
        smul_dotProduct, dotProduct_smul, hx₀Qx, dotProduct_comm x u, dotProduct_comm x₀ u,
        smul_eq_mul]
      change x ⬝ᵥ (Q *ᵥ x) - α * (u ⬝ᵥ x) - α * (u ⬝ᵥ x - α * μs) = _
      ring
    have hRHS : star x ⬝ᵥ (((-1 / μs) • vecMulVec u u + Q) *ᵥ x) =
        (-1 / μs) * (u ⬝ᵥ x) ^ 2 + x ⬝ᵥ (Q *ᵥ x) := by
      rw [star_trivial, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_smul,
        dotProduct_vecMulVec_self_mulVec, smul_eq_mul, sq]
    rw [hLHS, hRHS]
    simp only [α]
    field_simp [hμs_ne]
    ring
  rwa [← hyQ_eq]

/-- Closed-ray formula $\Gamma_{Q, u} = [-1 / (u^\top Q^\dagger u), \infty)$ under `Q.IsSymm`,
`¬ Q.PosSemidef`, and `(rankOneFeasibleRay Q u).Nonempty`. -/
theorem rankOneFeasibleRay_eq_Ici {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    rankOneFeasibleRay Q u = Set.Ici (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) := by
  obtain ⟨hmem, hlow⟩ := isLeast_rankOneFeasibleRay hQ hQ_not_psd hne
  exact Set.Subset.antisymm (fun _ hr ↦ hlow hr) (fun _ hr ↦ rankOneFeasibleRay_mono hr hmem)

/-- Infimum formula $\inf \Gamma_{Q, u} = -1 / (u^\top Q^\dagger u)$ under `Q.IsSymm`,
`¬ Q.PosSemidef`, and `(rankOneFeasibleRay Q u).Nonempty`. -/
theorem sInf_rankOneFeasibleRay {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    sInf (rankOneFeasibleRay Q u) = -1 / (u ⬝ᵥ (Q.pinv *ᵥ u)) :=
  (isLeast_rankOneFeasibleRay hQ hQ_not_psd hne).csInf_eq

/-- Under `Q.IsSymm`, `¬ Q.PosSemidef`, and `(rankOneFeasibleRay Q u).Nonempty`, the Moore–Penrose
vector `Q.pinv *ᵥ u` is nonzero. -/
theorem pinv_mulVec_ne_zero {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    Q.pinv *ᵥ u ≠ 0 := by
  intro h0
  have hneg := dotProduct_pinv_mulVec_neg hQ hQ_not_psd hne
  rw [h0, dotProduct_zero] at hneg
  exact lt_irrefl 0 hneg

/-- At the optimal scalar $\lambda_0 = -1 / (u^\top Q^\dagger u)$, the nonzero vector
$x^0 = Q^\dagger u$ lies in the null space of $Q + \lambda_0 u u^\top$. -/
theorem add_min_rankOneFeasibleRay_mulVec_pinv_eq_zero {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    (Q + (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) • vecMulVec u u) *ᵥ (Q.pinv *ᵥ u) = 0 := by
  have hμs_ne : u ⬝ᵥ (Q.pinv *ᵥ u) ≠ 0 := (dotProduct_pinv_mulVec_neg hQ hQ_not_psd hne).ne
  have hu_range : u ∈ LinearMap.range Q.mulVecLin :=
    mem_range_mulVecLin_of_rankOneFeasibleRay_nonempty hQ hQ_not_psd hne
  have hQx₀ : Q *ᵥ (Q.pinv *ᵥ u) = u := mulVec_pinv_mulVec_of_mem_range hu_range
  rw [add_mulVec, smul_mulVec, vecMulVec_mulVec_real, hQx₀, smul_smul]
  have hcancel : -1 / (u ⬝ᵥ (Q.pinv *ᵥ u)) * (u ⬝ᵥ (Q.pinv *ᵥ u)) = -1 := by
    field_simp [hμs_ne]
  rw [hcancel, neg_one_smul, add_neg_cancel]

end MinFeasibleRay

section MinFeasibleRaySingular

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- At the optimal scalar $\lambda_0 = -1 / (u^\top Q^\dagger u)$, the pencil matrix
$Q + \lambda_0 u u^\top$ is singular (`¬ IsUnit`). -/
theorem not_isUnit_add_min_rankOneFeasibleRay {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    ¬ IsUnit (Q + (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) • vecMulVec u u) := by
  intro hunit
  have hinj :=
    (Q + (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) • vecMulVec u u).mulVec_injective_iff_isUnit.mpr hunit
  have hker := add_min_rankOneFeasibleRay_mulVec_pinv_eq_zero hQ hQ_not_psd hne
  rw [← mulVec_zero (Q + (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) • vecMulVec u u)] at hker
  exact pinv_mulVec_ne_zero hQ hQ_not_psd hne (hinj hker)

/-- At the optimal scalar $\lambda_0 = -1 / (u^\top Q^\dagger u)$, the determinant of
$Q + \lambda_0 u u^\top$ vanishes. -/
theorem det_add_min_rankOneFeasibleRay_eq_zero {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    (Q + (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) • vecMulVec u u).det = 0 := by
  by_contra hdet
  exact not_isUnit_add_min_rankOneFeasibleRay hQ hQ_not_psd hne
    ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet))

/-- Combined Moore–Penrose minimization and singularity theorem for `rankOneFeasibleRay Q u`
under `Q.IsSymm`, `¬ Q.PosSemidef`, and `(rankOneFeasibleRay Q u).Nonempty`:
$u^\top Q^\dagger u < 0$, $\lambda_0 = -1 / (u^\top Q^\dagger u)$ is the minimum of
$\Gamma_{Q, u}$, $x^0 = Q^\dagger u \neq 0$ satisfies $(Q + \lambda_0 u u^\top) x^0 = 0$, and
$Q + \lambda_0 u u^\top$ is singular. -/
theorem rankOneFeasibleRay_min_and_singular {Q : Matrix n n ℝ}
    (hQ : Q.IsSymm) (hQ_not_psd : ¬ Q.PosSemidef) {u : n → ℝ}
    (hne : (rankOneFeasibleRay Q u).Nonempty) :
    u ⬝ᵥ (Q.pinv *ᵥ u) < 0 ∧
      IsLeast (rankOneFeasibleRay Q u) (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) ∧
      Q.pinv *ᵥ u ≠ 0 ∧
      (Q + (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) • vecMulVec u u) *ᵥ (Q.pinv *ᵥ u) = 0 ∧
      ¬ IsUnit (Q + (-1 / (u ⬝ᵥ (Q.pinv *ᵥ u))) • vecMulVec u u) :=
  ⟨dotProduct_pinv_mulVec_neg hQ hQ_not_psd hne,
    isLeast_rankOneFeasibleRay hQ hQ_not_psd hne,
    pinv_mulVec_ne_zero hQ hQ_not_psd hne,
    add_min_rankOneFeasibleRay_mulVec_pinv_eq_zero hQ hQ_not_psd hne,
    not_isUnit_add_min_rankOneFeasibleRay hQ hQ_not_psd hne⟩

end MinFeasibleRaySingular

/-! ### Outer-product factorization of symmetric rank-one matrices -/

section SymmRankOneFactorization

variable {n : Type*} [Fintype n]

/-- Every symmetric real matrix `A : Matrix n n ℝ` of rank `1` factors as `vecMulVec u u` or
`-vecMulVec u u` for some nonzero vector `u : n → ℝ`. -/
theorem IsSymm.exists_eq_vecMulVec_or_neg_of_rank_eq_one {A : Matrix n n ℝ}
    (hA_symm : A.IsSymm) (hA_rank : A.rank = 1) :
    ∃ u : n → ℝ, u ≠ 0 ∧ (A = vecMulVec u u ∨ A = -vecMulVec u u) := by
  obtain ⟨x, y, hx, hy, rfl⟩ := exists_vecMulVec_of_rank_eq_one hA_rank
  have hyy_ne : y ⬝ᵥ y ≠ 0 := fun h0 ↦ hy (dotProduct_self_eq_zero.mp h0)
  have htr : vecMulVec y x = vecMulVec x y := by
    calc vecMulVec y x
      _ = (vecMulVec x y)ᵀ := by ext i j; simp [vecMulVec_apply, mul_comm]
      _ = vecMulVec x y := hA_symm.eq
  have hcol : (x ⬝ᵥ y) • y = (y ⬝ᵥ y) • x := by
    have hmul := congrArg (fun M : Matrix n n ℝ ↦ M *ᵥ y) htr
    simpa only [vecMulVec_mulVec_real] using hmul
  have hxy_ne : x ⬝ᵥ y ≠ 0 := fun h0 ↦ by
    rw [h0, zero_smul] at hcol
    exact hx ((smul_eq_zero.mp hcol.symm).resolve_left hyy_ne)
  let c : ℝ := (y ⬝ᵥ y) / (x ⬝ᵥ y)
  have hc_ne : c ≠ 0 := div_ne_zero hyy_ne hxy_ne
  have hy_eq : y = c • x := by
    ext i
    have hi := congrFun hcol i
    simp only [Pi.smul_apply, smul_eq_mul, c] at hi ⊢
    field_simp [hxy_ne]
    linarith
  have hA_eq : vecMulVec x y = c • vecMulVec x x := by
    rw [hy_eq]
    ext i j
    simp only [vecMulVec_apply, Pi.smul_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rcases lt_trichotomy c 0 with hc_neg | hc_zero | hc_pos
  · have hnc_pos : 0 < -c := neg_pos.mpr hc_neg
    have hsqrt_ne : √(-c) ≠ 0 := (Real.sqrt_pos.mpr hnc_pos).ne'
    refine ⟨√(-c) • x, smul_ne_zero hsqrt_ne hx, Or.inr ?_⟩
    rw [hA_eq]
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : √(-c) * √(-c) = -c := Real.mul_self_sqrt hnc_pos.le
    calc c * (x i * x j)
      _ = -( -c * (x i * x j)) := by ring
      _ = -((√(-c) * √(-c)) * (x i * x j)) := by rw [hsq]
      _ = -(√(-c) * x i * (√(-c) * x j)) := by ring
  · exact False.elim (hc_ne hc_zero)
  · have hsqrt_ne : √c ≠ 0 := (Real.sqrt_pos.mpr hc_pos).ne'
    refine ⟨√c • x, smul_ne_zero hsqrt_ne hx, Or.inl ?_⟩
    rw [hA_eq]
    ext i j
    simp only [Matrix.smul_apply, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
    have hsq : √c * √c = c := Real.mul_self_sqrt hc_pos.le
    calc c * (x i * x j)
      _ = (√c * √c) * (x i * x j) := by rw [hsq]
      _ = √c * x i * (√c * x j) := by ring

end SymmRankOneFactorization

/-! ### The $Q_0$-property of symmetric rank-one multiplicative maps -/

section SymmetricRankOneQ0

variable {n : Type*} [Fintype n]

/-- When `Q` is not positive semidefinite and $\mathrm{SDLCP}(M_{u u^\top}, Q)$ is feasible, the
rank-one symmetric matrix $X_0 = \lambda_0^3 x^0 (x^0)^\top$ with
$\lambda_0 = -1 / (u^\top Q^\dagger u)$ and $x^0 = Q^\dagger u$ is an explicit complementary
solution to $\mathrm{SDLCP}(M_{u u^\top}, Q)$. -/
theorem isSDLCPSolution_multiplicativeMap_vecMulVec_self_pinv {u : n → ℝ}
    {Q : Matrix.SymmFrobenius n} (hQ : ¬ Q.toMatrix.PosSemidef)
    (hfeas : IsSDLCPFeasible (multiplicativeMap (Matrix.vecMulVec u u)) Q) :
    let lam0 := -1 / (u ⬝ᵥ (Q.toMatrix.pinv *ᵥ u))
    let x0 := Q.toMatrix.pinv *ᵥ u
    IsSDLCPSolution (multiplicativeMap (Matrix.vecMulVec u u)) Q
      ((lam0 ^ 3) • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x0)) := by
  intro lam0 x0
  rw [isSDLCPFeasible_iff] at hfeas
  obtain ⟨X, hX⟩ := hfeas
  rw [isSDLCPFeasiblePt_iff] at hX
  have hne : (rankOneFeasibleRay Q.toMatrix u).Nonempty := by
    refine ⟨u ⬝ᵥ (X.toMatrix *ᵥ u), mem_rankOneFeasibleRay_iff.mpr ?_⟩
    have hadd := hX.2
    rwa [map_add, toMatrix_multiplicativeMap_vecMulVec] at hadd
  have hQs : Q.toMatrix.IsSymm := Q.isSymm_toMatrix
  have hμs_neg : u ⬝ᵥ x0 < 0 := dotProduct_pinv_mulVec_neg hQs hQ hne
  have hlam0_mem : lam0 ∈ rankOneFeasibleRay Q.toMatrix u :=
    (isLeast_rankOneFeasibleRay hQs hQ hne).1
  have hlam0_pos : 0 < lam0 := pos_of_mem_rankOneFeasibleRay hQ hlam0_mem
  have hW0_ker : (Q.toMatrix + lam0 • vecMulVec u u) *ᵥ x0 = 0 :=
    add_min_rankOneFeasibleRay_mulVec_pinv_eq_zero hQs hQ hne
  let X0 : Matrix.SymmFrobenius n :=
    (lam0 ^ 3) • Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x0)
  have hX0_mat : X0.toMatrix = (lam0 ^ 3) • vecMulVec x0 x0 := by
    rw [map_smul, Matrix.SymmFrobenius.toMatrix_outerSelf, WithLp.ofLp_toLp]
  have hquad : u ⬝ᵥ (X0.toMatrix *ᵥ u) = lam0 := by
    rw [hX0_mat, smul_mulVec, dotProduct_smul, smul_eq_mul]
    have hx0_mul : vecMulVec x0 x0 *ᵥ u = (x0 ⬝ᵥ u) • x0 := by
      ext i
      simp only [mulVec, dotProduct, vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hx0_mul, dotProduct_smul, smul_eq_mul, dotProduct_comm x0 u]
    change lam0 ^ 3 * ((u ⬝ᵥ x0) * (u ⬝ᵥ x0)) = lam0
    have hμs_ne : u ⬝ᵥ x0 ≠ 0 := hμs_neg.ne
    have hlam0_eq : lam0 = -1 / (u ⬝ᵥ x0) := rfl
    rw [hlam0_eq]
    field_simp [hμs_ne]
  have hW0_mat :
      (multiplicativeMap (vecMulVec u u) X0 + Q).toMatrix =
        lam0 • vecMulVec u u + Q.toMatrix := by
    rw [map_add, toMatrix_multiplicativeMap_vecMulVec, hquad]
  rw [isSDLCPSolution_iff_comm_mul_eq_zero]
  refine ⟨?_, ?_, ?_⟩
  · change X0.toMatrix.PosSemidef
    rw [map_smul]
    exact (Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _).smul (pow_nonneg hlam0_pos.le 3)
  · change (multiplicativeMap (vecMulVec u u) X0 + Q).toMatrix.PosSemidef
    rw [hW0_mat]
    exact mem_rankOneFeasibleRay_iff.mp hlam0_mem
  · change (multiplicativeMap (vecMulVec u u) X0 + Q).toMatrix *
        X0.toMatrix = 0
    rw [hW0_mat, hX0_mat, add_comm (lam0 • vecMulVec u u) Q.toMatrix, Matrix.mul_smul]
    have hmul_outer : (Q.toMatrix + lam0 • vecMulVec u u) * vecMulVec x0 x0 =
        vecMulVec ((Q.toMatrix + lam0 • vecMulVec u u) *ᵥ x0) x0 := by
      ext i j
      simp only [Matrix.mul_apply, vecMulVec_apply, mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hmul_outer, hW0_ker]
    ext i j
    simp

/-- For every vector `u : n → ℝ`, the symmetric rank-one multiplicative map $M_{u u^\top}$ has the
$Q_0$-property on `Matrix.SymmFrobenius n`. -/
theorem hasQ0Property_multiplicativeMap_vecMulVec_self (u : n → ℝ) :
    HasQ0Property (multiplicativeMap (Matrix.vecMulVec u u)) := by
  rw [hasQ0Property_iff_of_not_posSemidef]
  intro Q hQ hfeas
  rw [isSDLCPSolvable_iff]
  exact ⟨_, isSDLCPSolution_multiplicativeMap_vecMulVec_self_pinv hQ hfeas⟩

/-- For every symmetric real matrix `A : Matrix n n ℝ` of rank `1`, the multiplicative map
$M_A(X) = A X A^\top$ has the $Q_0$-property on `Matrix.SymmFrobenius n`. -/
theorem hasQ0Property_multiplicativeMap_of_isSymm_of_rank_eq_one {A : Matrix n n ℝ}
    (hA_symm : A.IsSymm) (hA_rank : A.rank = 1) :
    HasQ0Property (multiplicativeMap A) := by
  obtain ⟨u, _, rfl | rfl⟩ :=
    IsSymm.exists_eq_vecMulVec_or_neg_of_rank_eq_one hA_symm hA_rank
  · exact hasQ0Property_multiplicativeMap_vecMulVec_self u
  · rw [multiplicativeMap_neg]
    exact hasQ0Property_multiplicativeMap_vecMulVec_self u

end SymmetricRankOneQ0

end Papers.arxiv_2609_37197
