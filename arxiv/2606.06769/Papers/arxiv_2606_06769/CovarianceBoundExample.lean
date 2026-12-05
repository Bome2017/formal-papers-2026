module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Clerico, "Sequential testing of
   conditionally constrained hypotheses", arXiv:2606.06769 (v2),
   https://arxiv.org/abs/2606.06769v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_06769.MinimalCompleteDefs
public import Papers.arxiv_2606_06769.SymmetricMatrixHelpers

import Papers.arxiv_2606_06769.MinimalCompleteClass

/-!
# Zero-Mean Covariance-Bound Example (`sec:examples`)

Formalization of Section 6, Example 3 (*Zero-mean under a covariance bound*,
`main.tex:354-368`) of `arXiv:2606.06769v2` for every dimension `d : ℕ`:
`X = ℝ^d`, `Φ(x) = (x, x x^⊤)`, and `S = {0} × {M ⪰ 0 | M ⪯ I_d}` under the trace inner
product on `d × d` symmetric matrices.

## Main declarations

- `Papers.arxiv_2606_06769.covPhi`, `Papers.arxiv_2606_06769.covConstraintSet`:
  feature map `Φ(x) = (x, x x^⊤)` and constraint set `{0} × {M ⪰ 0 | M ⪯ I_d}`.
- `Papers.arxiv_2606_06769.covConstraintSet_convex`,
  `Papers.arxiv_2606_06769.cov_singleHyp_nonempty`,
  `Papers.arxiv_2606_06769.cov_condHyp_nonempty`,
  `Papers.arxiv_2606_06769.cov_effDomain_eq_univ`,
  `Papers.arxiv_2606_06769.cov_affineSpan_eq_top`: convexity, nonemptiness, full effective
  domain `𝒳_{Φ, S} = ℝ^d`, and full affine span.
- `Papers.arxiv_2606_06769.cov_supportFun`,
  `Papers.arxiv_2606_06769.cov_mem_affineParamSet_iff`,
  `Papers.arxiv_2606_06769.cov_singleAffineEVar`: closed-form support function
  `σ(a, A) = ∑ i, max (λ_i(A)) 0`, block-PSD characterization of `Λ_{Φ, S}`, and quadratic
  affine e-variables `e_{a, A}(x) = 1 + a · x + x^⊤ A x - Tr(A)`.
- `Papers.arxiv_2606_06769.cov_maxAffineParamSet_eq`,
  `Papers.arxiv_2606_06769.cov_maxSingleAffineEVarClass_eq`,
  `Papers.arxiv_2606_06769.cov_maxSeqAffineEProcessClass_eq`,
  `Papers.arxiv_2606_06769.cov_isMinimalCompleteEVarClass`,
  `Papers.arxiv_2606_06769.cov_isMinimalCompleteEProcClass`: equality `Λ_{Φ, S}^⋆ = Λ_{Φ, S}`
  and minimal completeness of `ℰ_{Λ_{Φ, S}}` and `ℰ_{Λ_{Φ, S}}^∞`.
-/

public section

open Filter Matrix MeasureTheory Set
open scoped ENNReal

namespace Papers.arxiv_2606_06769

/-! ### Feature Map and Covariance Constraint Set -/

section Definitions

/-- Feature map `Φ(x) = (x, x x^⊤)` embedding `ℝ^d` into `ℝ^{d + d(d+1)/2}`. -/
noncomputable def covPhi (d : ℕ) (x : Fin d → ℝ) : Fin (d + symDim d) → ℝ :=
  Fin.append x (symPack (Matrix.vecMulVec x x))

theorem covPhi_apply (d : ℕ) (x : Fin d → ℝ) :
    covPhi d x = Fin.append x (symPack (Matrix.vecMulVec x x)) := by
  rfl

@[simp]
theorem covPhi_castAdd (d : ℕ) (x : Fin d → ℝ) (i : Fin d) :
    covPhi d x (Fin.castAdd (symDim d) i) = x i := by
  simp [covPhi]

@[simp]
theorem covPhi_natAdd (d : ℕ) (x : Fin d → ℝ) (j : Fin (symDim d)) :
    covPhi d x (Fin.natAdd d j) = symPack (Matrix.vecMulVec x x) j := by
  simp [covPhi]

@[fun_prop]
theorem measurable_covPhi (d : ℕ) : Measurable (covPhi d) := by
  refine Measurable.of_eval fun k ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [covPhi_castAdd]
    exact measurable_pi_apply i
  · have hmeas : Measurable fun x : Fin d → ℝ ↦ symPack (Matrix.vecMulVec x x) j :=
      (measurable_pi_apply j).comp (measurable_symPack_vecMulVec d)
    simpa only [covPhi_natAdd] using hmeas

/-- Constraint set `S = {0} × {M ⪰ 0 | M ⪯ I_d}` in `ℝ^{d + d(d+1)/2}`. -/
noncomputable def covConstraintSet (d : ℕ) : Set (Fin (d + symDim d) → ℝ) :=
  {y | (∀ i : Fin d, y (Fin.castAdd (symDim d) i) = 0) ∧
    (symUnpack fun j ↦ y (Fin.natAdd d j)).PosSemidef ∧
    (1 - symUnpack fun j ↦ y (Fin.natAdd d j)).PosSemidef}

theorem mem_covConstraintSet_iff {d : ℕ} {y : Fin (d + symDim d) → ℝ} :
    y ∈ covConstraintSet d ↔
      (∀ i : Fin d, y (Fin.castAdd (symDim d) i) = 0) ∧
        (symUnpack fun j ↦ y (Fin.natAdd d j)).PosSemidef ∧
        (1 - symUnpack fun j ↦ y (Fin.natAdd d j)).PosSemidef := by
  exact Iff.rfl

theorem append_zero_symPack_mem_covConstraintSet_iff {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.IsSymm) :
    Fin.append (0 : Fin d → ℝ) (symPack M) ∈ covConstraintSet d ↔
      M.PosSemidef ∧ (1 - M).PosSemidef := by
  rw [mem_covConstraintSet_iff]
  have hfst : ∀ i : Fin d, Fin.append (0 : Fin d → ℝ) (symPack M) (Fin.castAdd (symDim d) i) = 0 :=
    fun i ↦ by simp
  have hsnd : symUnpack (fun j : Fin (symDim d) ↦
      Fin.append (0 : Fin d → ℝ) (symPack M) (Fin.natAdd d j)) = M := by
    have hfun : (fun j : Fin (symDim d) ↦
        Fin.append (0 : Fin d → ℝ) (symPack M) (Fin.natAdd d j)) = symPack M := by
      ext j; simp
    rw [hfun, symUnpack_symPack hM]
  rw [hsnd]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hfst, h⟩⟩

end Definitions

/-! ### Private Algebraic, Matrix, and Spectral Helpers -/

section Helpers

private lemma dotProduct_self_nonneg {d : ℕ} (u : Fin d → ℝ) : 0 ≤ u ⬝ᵥ u :=
  Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

private lemma sq_dotProduct_le {d : ℕ} (u v : Fin d → ℝ) :
    (u ⬝ᵥ v) ^ 2 ≤ (u ⬝ᵥ u) * (v ⬝ᵥ v) := by
  simpa only [dotProduct, sq] using
    Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin d)) u v

private lemma dotProduct_append {m n : ℕ} (a₁ a₂ : Fin m → ℝ) (b₁ b₂ : Fin n → ℝ) :
    Fin.append a₁ b₁ ⬝ᵥ Fin.append a₂ b₂ = a₁ ⬝ᵥ a₂ + b₁ ⬝ᵥ b₂ := by
  simp only [dotProduct, Fin.sum_univ_add, Fin.append_left, Fin.append_right]

private lemma smul_append {m n : ℕ} (c : ℝ) (a : Fin m → ℝ) (b : Fin n → ℝ) :
    c • Fin.append a b = Fin.append (c • a) (c • b) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private lemma append_add_append {m n : ℕ} (a₁ a₂ : Fin m → ℝ) (b₁ b₂ : Fin n → ℝ) :
    Fin.append a₁ b₁ + Fin.append a₂ b₂ = Fin.append (a₁ + a₂) (b₁ + b₂) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private lemma append_sub_append {m n : ℕ} (a₁ a₂ : Fin m → ℝ) (b₁ b₂ : Fin n → ℝ) :
    Fin.append a₁ b₁ - Fin.append a₂ b₂ = Fin.append (a₁ - a₂) (b₁ - b₂) := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private lemma append_zero_zero {m n : ℕ} :
    Fin.append (0 : Fin m → ℝ) (0 : Fin n → ℝ) = 0 := by
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private lemma sum_append_zero {m n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin n → ℝ) :
    ∑ i ∈ s, Fin.append (0 : Fin m → ℝ) (f i) = Fin.append 0 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [append_zero_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, append_add_append, zero_add]

private lemma symPack_sub {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    symPack (A - B) = symPack A - symPack B := by
  rw [sub_eq_add_neg, symPack_add, ← neg_one_smul ℝ B, symPack_smul, neg_one_smul, ← sub_eq_add_neg]

private lemma symPack_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) :
    ∑ i ∈ s, symPack (M i) = symPack (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [symPack_zero]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ih, symPack_add]

private lemma eq_append_symPack {d : ℕ} (y : Fin (d + symDim d) → ℝ) :
    y = Fin.append (fun i : Fin d ↦ y (Fin.castAdd (symDim d) i))
      (symPack (symUnpack fun j : Fin (symDim d) ↦ y (Fin.natAdd d j))) := by
  rw [symPack_symUnpack]
  ext k
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp

private lemma vecMulVec_neg_self {d : ℕ} (x : Fin d → ℝ) :
    Matrix.vecMulVec (-x) (-x) = Matrix.vecMulVec x x := by
  ext i j
  simp [Matrix.vecMulVec_apply]

private lemma vecMulVec_smul_self {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    Matrix.vecMulVec (c • x) (c • x) = (c ^ 2) • Matrix.vecMulVec x x := by
  ext i j
  simp only [Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Matrix.smul_apply]
  ring

private lemma vecMulVec_zero_self {d : ℕ} :
    Matrix.vecMulVec (0 : Fin d → ℝ) (0 : Fin d → ℝ) = 0 := by
  ext i j
  simp [Matrix.vecMulVec_apply]

private lemma covPhi_zero (d : ℕ) : covPhi d 0 = 0 := by
  rw [covPhi_apply, vecMulVec_zero_self, symPack_zero, append_zero_zero]

private lemma covPhi_neg (d : ℕ) (x : Fin d → ℝ) :
    covPhi d (-x) = Fin.append (-x) (symPack (Matrix.vecMulVec x x)) := by
  rw [covPhi_apply, vecMulVec_neg_self]

private lemma smul_covPhi_add_smul_covPhi_neg {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    c • covPhi d x + c • covPhi d (-x) =
      Fin.append 0 (symPack ((2 * c) • Matrix.vecMulVec x x)) := by
  rw [covPhi_apply, covPhi_neg, smul_append, smul_append, append_add_append,
    smul_neg, add_neg_cancel, ← add_smul, ← two_mul, ← symPack_smul]

private lemma dotProduct_covPhi_append_symPack {d : ℕ} (a x : Fin d → ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    Fin.append a (symPack A) ⬝ᵥ covPhi d x = a ⬝ᵥ x + x ⬝ᵥ (A *ᵥ x) := by
  rw [covPhi_apply, dotProduct_append, symPack_vecMulVec_dotProduct_symPack hA x]

private lemma dotProduct_append_zero_symPack {d : ℕ} (a : Fin d → ℝ)
    {A M : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) (hM : M.IsSymm) :
    Fin.append a (symPack A) ⬝ᵥ Fin.append 0 (symPack M) = (A * M).trace := by
  rw [dotProduct_append, dotProduct_zero, zero_add, symPack_dotProduct_symPack hA hM]

private lemma dotProduct_vecMulVec_self_mulVec {d : ℕ} (x y : Fin d → ℝ) :
    y ⬝ᵥ (Matrix.vecMulVec x x *ᵥ y) = (x ⬝ᵥ y) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Finset.mul_sum,
    Finset.sum_mul, sq]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma posSemidef_finset_sum {d : ℕ} {ι : Type*} (s : Finset ι)
    (M : ι → Matrix (Fin d) (Fin d) ℝ) (hM : ∀ i ∈ s, (M i).PosSemidef) :
    (∑ i ∈ s, M i).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Matrix.PosSemidef.zero
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (hM i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hM j (Finset.mem_insert_of_mem hj))

private lemma eigenvectorBasis_dotProduct_mulVec_self {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (i : Fin d) :
    ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) ⬝ᵥ
        (A *ᵥ ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i)) =
      (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let u : Fin d → Fin d → ℝ := fun j ↦ ⇑(hAh.eigenvectorBasis j)
  change u i ⬝ᵥ (A *ᵥ u i) = hAh.eigenvalues i
  conv_lhs => rw [eq_sum_eigenvalues_vecMulVec hA]
  rw [Matrix.sum_mulVec, dotProduct_sum]
  have hterm : ∀ j : Fin d,
      u i ⬝ᵥ ((hAh.eigenvalues j • Matrix.vecMulVec (u j) (u j)) *ᵥ u i) =
        if j = i then hAh.eigenvalues i else 0 := fun j ↦ by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec]
    by_cases hji : j = i
    · subst hji
      rw [dotProduct_eigenvectorBasis_self hA j, one_pow, mul_one,
        ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    · rw [dotProduct_eigenvectorBasis_eq_zero_of_ne hA hji,
        sq, mul_zero, mul_zero, ite_eq_right_iff.mpr fun h ↦ absurd h hji]
  rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
  simp

private lemma sum_eigenvalues_eq_trace {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    ∑ i : Fin d, (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i = A.trace := by
  have htr := trace_mul_eq_sum_eigenvalues (M := (1 : Matrix (Fin d) (Fin d) ℝ)) hA
  rw [Matrix.mul_one] at htr
  rw [htr]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.one_mulVec, dotProduct_eigenvectorBasis_self hA i, mul_one]

private lemma posSemidef_fromBlocks_iff {d : ℕ} (a : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) :
    (Matrix.fromBlocks A (fun i (_ : Fin 1) ↦ a i / 2)
      (fun (_ : Fin 1) j ↦ a j / 2)
      (Matrix.of fun _ _ : Fin 1 ↦ 1 - A.trace)).PosSemidef ↔
      ∀ (v : Fin d → ℝ) (s : ℝ),
        0 ≤ v ⬝ᵥ (A *ᵥ v) + s * (a ⬝ᵥ v) + s ^ 2 * (1 - A.trace) := by
  let C12 : Matrix (Fin d) (Fin 1) ℝ := fun i _ ↦ a i / 2
  let C21 : Matrix (Fin 1) (Fin d) ℝ := fun _ j ↦ a j / 2
  let D : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 - A.trace
  let B := Matrix.fromBlocks A C12 C21 D
  have hB_symm : B.IsSymm :=
    Matrix.IsSymm.fromBlocks hA rfl (by ext i j; simp [D])
  have hB_herm : B.IsHermitian := Matrix.isHermitian_iff_isSymm.mpr hB_symm
  have hquad : ∀ (v : Fin d → ℝ) (s : ℝ),
      Sum.elim v (fun _ : Fin 1 ↦ s) ⬝ᵥ (B *ᵥ Sum.elim v (fun _ : Fin 1 ↦ s)) =
        v ⬝ᵥ (A *ᵥ v) + s * (a ⬝ᵥ v) + s ^ 2 * (1 - A.trace) := fun v s ↦ by
    have hmul : B *ᵥ Sum.elim v (fun _ : Fin 1 ↦ s) =
        Sum.elim (A *ᵥ v + C12 *ᵥ fun _ ↦ s) (C21 *ᵥ v + D *ᵥ fun _ ↦ s) := by
      simpa [B] using Matrix.fromBlocks_mulVec A C12 C21 D (Sum.elim v (fun _ : Fin 1 ↦ s))
    rw [hmul]
    simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Fin.sum_univ_one, Pi.add_apply, Matrix.mulVec, C12, C21, D, Matrix.of_apply,
      mul_add, Finset.sum_add_distrib]
    have hsum1 : ∑ x : Fin d, v x * (a x / 2 * s) + s * ∑ x : Fin d, a x / 2 * v x =
        s * ∑ x : Fin d, a x * v x := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    linarith [hsum1, show s * ((1 - A.trace) * s) = s ^ 2 * (1 - A.trace) by ring]
  change B.PosSemidef ↔ _
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨fun ⟨_, h⟩ v s ↦ ?_, fun h ↦ ⟨hB_herm, fun w ↦ ?_⟩⟩
  · have hw := h (Sum.elim v (fun _ : Fin 1 ↦ s))
    simpa only [star_trivial, hquad v s] using hw
  · let v : Fin d → ℝ := fun i ↦ w (Sum.inl i)
    let s : ℝ := w (Sum.inr 0)
    have hw_eq : w = Sum.elim v (fun _ : Fin 1 ↦ s) := by
      ext x
      rcases x with i | j
      · rfl
      · fin_cases j; rfl
    rw [star_trivial, hw_eq, hquad v s]
    exact h v s

private lemma cov_supportFun_nonneg_eigenvalues {d : ℕ} (a : Fin d → ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (h : ∀ x : Fin d → ℝ,
      ∑ i : Fin d, max ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) 0 ≤
        1 + (a ⬝ᵥ x + x ⬝ᵥ (A *ᵥ x))) :
    ∀ i : Fin d, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let μ : Fin d → ℝ := hAh.eigenvalues
  let u : Fin d → Fin d → ℝ := fun i ↦ ⇑(hAh.eigenvectorBasis i)
  change ∀ i : Fin d, 0 ≤ μ i
  intro i
  by_contra! hneg
  let t : ℝ := max 1 ((1 + |a ⬝ᵥ u i|) / (-μ i) + 1)
  have ht_ge1 : 1 ≤ t := le_max_left _ _
  have ht_pos : 0 < t := lt_of_lt_of_le zero_lt_one ht_ge1
  have ht_gt : (1 + |a ⬝ᵥ u i|) / (-μ i) < t :=
    lt_of_lt_of_le (lt_add_one _) (le_max_right _ _)
  have hsum_nn : 0 ≤ ∑ j : Fin d, max (μ j) 0 :=
    Finset.sum_nonneg fun j _ ↦ le_max_right _ _
  have hx := hsum_nn.trans (h (t • u i))
  rw [dotProduct_smul, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    smul_dotProduct, smul_eq_mul, ← mul_assoc, ← sq,
    eigenvectorBasis_dotProduct_mulVec_self hA i] at hx
  have hmul_neg : 1 + |a ⬝ᵥ u i| < t * (-μ i) := (div_lt_iff₀ (neg_pos.mpr hneg)).mp ht_gt
  have hbound : 1 + t * (a ⬝ᵥ u i) ≤ t * (1 + |a ⬝ᵥ u i|) := by
    have h1 : 1 + t * (a ⬝ᵥ u i) ≤ t + t * |a ⬝ᵥ u i| :=
      add_le_add ht_ge1 (mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le)
    linarith
  have hquad_neg : 1 + t * (a ⬝ᵥ u i) + t ^ 2 * μ i < 0 := by
    have h2 : t * (1 + |a ⬝ᵥ u i|) < t * (t * (-μ i)) :=
      mul_lt_mul_of_pos_left hmul_neg ht_pos
    linarith [show t * (t * (-μ i)) = -(t ^ 2 * μ i) by ring]
  linarith

end Helpers

/-! ### Convexity, Nonemptiness, Effective Domain, and Affine Span -/

section DomainAndSupport

/-- The covariance constraint set `covConstraintSet d` is convex for every `d : ℕ`. -/
theorem covConstraintSet_convex (d : ℕ) : Convex ℝ (covConstraintSet d) := by
  intro y₁ hy₁ y₂ hy₂ c₁ c₂ hc₁ hc₂ hc
  rw [mem_covConstraintSet_iff] at hy₁ hy₂ ⊢
  refine ⟨fun i ↦ by simp [hy₁.1 i, hy₂.1 i], ?_, ?_⟩
  · have hM : (symUnpack fun j : Fin (symDim d) ↦ (c₁ • y₁ + c₂ • y₂) (Fin.natAdd d j)) =
        c₁ • (symUnpack fun j ↦ y₁ (Fin.natAdd d j)) +
          c₂ • (symUnpack fun j ↦ y₂ (Fin.natAdd d j)) := by
      have hvec : (fun j : Fin (symDim d) ↦ (c₁ • y₁ + c₂ • y₂) (Fin.natAdd d j)) =
          c₁ • (fun j ↦ y₁ (Fin.natAdd d j)) + c₂ • (fun j ↦ y₂ (Fin.natAdd d j)) := rfl
      rw [hvec, symUnpack_add, symUnpack_smul, symUnpack_smul]
    rw [hM]
    exact (hy₁.2.1.smul hc₁).add (hy₂.2.1.smul hc₂)
  · have h1 : (1 : Matrix (Fin d) (Fin d) ℝ) = c₁ • 1 + c₂ • 1 := by
      rw [← add_smul, hc, one_smul]
    have h1M : 1 - (symUnpack fun j : Fin (symDim d) ↦
        (c₁ • y₁ + c₂ • y₂) (Fin.natAdd d j)) =
        c₁ • (1 - symUnpack fun j ↦ y₁ (Fin.natAdd d j)) +
          c₂ • (1 - symUnpack fun j ↦ y₂ (Fin.natAdd d j)) := by
      have hvec : (fun j : Fin (symDim d) ↦ (c₁ • y₁ + c₂ • y₂) (Fin.natAdd d j)) =
          c₁ • (fun j ↦ y₁ (Fin.natAdd d j)) + c₂ • (fun j ↦ y₂ (Fin.natAdd d j)) := rfl
      rw [hvec, symUnpack_add, symUnpack_smul, symUnpack_smul, smul_sub, smul_sub]
      conv_lhs => rw [h1]
      abel
    rw [h1M]
    exact (hy₁.2.2.smul hc₁).add (hy₂.2.2.smul hc₂)

/-- Nonemptiness of the single-step zero-mean covariance-bounded hypothesis `ℋ_{Φ, S}`. -/
theorem cov_singleHyp_nonempty (d : ℕ) :
    (singleHyp (covPhi d) (covConstraintSet d)).Nonempty := by
  refine ⟨Measure.dirac 0, mem_singleHyp_iff.mpr
    ⟨inferInstance, integrable_dirac' (measurable_covPhi d).stronglyMeasurable (by simp), ?_⟩⟩
  rw [integral_dirac' _ _ (measurable_covPhi d).stronglyMeasurable, covPhi_zero, ← append_zero_zero,
    ← symPack_zero (d := d),
    append_zero_symPack_mem_covConstraintSet_iff Matrix.isSymm_zero]
  exact ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩

/-- Nonemptiness of the conditional zero-mean covariance-bounded hypothesis `ℋ_{Φ, S}^∞`. -/
theorem cov_condHyp_nonempty (d : ℕ) :
    (condHyp (covPhi d) (covConstraintSet d)).Nonempty :=
  condHyp_nonempty_of_singleHyp (measurable_covPhi d) (cov_singleHyp_nonempty d)

/-- The effective domain `𝒳_{Φ, S}` of the covariance-bound example equals all of `ℝ^d`. -/
theorem cov_effDomain_eq_univ (d : ℕ) :
    effDomain (covPhi d) (covConstraintSet d) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ mem_effDomain_iff.mpr ?_
  let p : ℝ := (2 * (x ⬝ᵥ x) + 4)⁻¹
  have hden_pos : 0 < 2 * (x ⬝ᵥ x) + 4 := by linarith [dotProduct_self_nonneg x]
  have hp_pos : 0 < p := inv_pos.mpr hden_pos
  have hp_le : p ≤ 1 / 4 := by
    rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
    exact inv_anti₀ (by norm_num) (by linarith [dotProduct_self_nonneg x])
  have hw_nn : ∀ i : Fin 3, 0 ≤ (![p, p, 1 - 2 * p] : Fin 3 → ℝ) i := fun i ↦ by
    fin_cases i <;> dsimp <;> linarith
  have hw_sum : ∑ i : Fin 3, (![p, p, 1 - 2 * p] : Fin 3 → ℝ) i = 1 := by
    rw [Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  let pts : Fin 3 → Fin d → ℝ := ![x, -x, 0]
  let w : Fin 3 → ℝ := ![p, p, 1 - 2 * p]
  let P : Measure (Fin d → ℝ) := ∑ i : Fin 3, ENNReal.ofReal (w i) • Measure.dirac (pts i)
  have hP_prob : IsProbabilityMeasure P :=
    isProbabilityMeasure_sum_dirac Finset.univ w (fun i _ ↦ hw_nn i) hw_sum pts
  have hP_int : Integrable (covPhi d) P :=
    integrable_sum_dirac (measurable_covPhi d) Finset.univ w pts
  have hP_mean : ∫ z, covPhi d z ∂P =
      Fin.append 0 (symPack ((2 * p) • Matrix.vecMulVec x x)) := by
    rw [integral_sum_dirac (measurable_covPhi d) Finset.univ w (fun i _ ↦ hw_nn i) pts,
      Fin.sum_univ_three]
    dsimp [w, pts]
    rw [covPhi_zero, smul_zero, add_zero, smul_covPhi_add_smul_covPhi_neg]
  have hP_mem : ∫ z, covPhi d z ∂P ∈ covConstraintSet d := by
    rw [hP_mean,
      append_zero_symPack_mem_covConstraintSet_iff ((isSymm_vecMulVec_self x).smul _)]
    refine ⟨(posSemidef_vecMulVec_self x).smul (by linarith), ?_⟩
    rw [show (1 : Matrix (Fin d) (Fin d) ℝ) = (1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) from
      (one_smul ℝ 1).symm,
      posSemidef_le_smul_one_iff ((isSymm_vecMulVec_self x).smul _)]
    intro y
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec,
      one_mul]
    have hcs : (x ⬝ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (y ⬝ᵥ y) := sq_dotProduct_le x y
    have h2pxx : (2 * p) * (x ⬝ᵥ x) ≤ 1 := by
      have hdiv : 2 * (x ⬝ᵥ x) ≤ 2 * (x ⬝ᵥ x) + 4 := by linarith
      calc (2 * p) * (x ⬝ᵥ x) = (2 * (x ⬝ᵥ x)) / (2 * (x ⬝ᵥ x) + 4) := by
            simp only [p, div_eq_mul_inv]; ring
        _ ≤ 1 := (div_le_one hden_pos).mpr hdiv
    calc (2 * p) * (x ⬝ᵥ y) ^ 2 ≤ (2 * p) * ((x ⬝ᵥ x) * (y ⬝ᵥ y)) :=
          mul_le_mul_of_nonneg_left hcs (by linarith)
      _ = ((2 * p) * (x ⬝ᵥ x)) * (y ⬝ᵥ y) := by ring
      _ ≤ 1 * (y ⬝ᵥ y) := mul_le_mul_of_nonneg_right h2pxx (dotProduct_self_nonneg y)
      _ = y ⬝ᵥ y := one_mul _
  have hP_pos : 0 < P {x} := by
    have hterm : ENNReal.ofReal p ≤ P {x} := by
      rw [show P {x} = ∑ i : Fin 3, ENNReal.ofReal (w i) * Measure.dirac (pts i) {x} from
        sum_measure_apply Finset.univ (fun i ↦ ENNReal.ofReal (w i))
          (fun i ↦ Measure.dirac (pts i)) {x}]
      calc ENNReal.ofReal p = ENNReal.ofReal (w 0) * Measure.dirac (pts 0) {x} := by
            simp [w, pts]
        _ ≤ ∑ i : Fin 3, ENNReal.ofReal (w i) * Measure.dirac (pts i) {x} :=
            Finset.single_le_sum (f := fun i ↦ ENNReal.ofReal (w i) *
              Measure.dirac (pts i) {x}) (fun _ _ ↦ bot_le) (Finset.mem_univ (0 : Fin 3))
    exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp_pos) hterm
  exact ⟨P, mem_singleHyp_iff.mpr ⟨hP_prob, hP_int, hP_mem⟩, hP_pos⟩

/-- The affine span of `covPhi d '' effDomain (covPhi d) (covConstraintSet d)` is all of
`ℝ^{d + d(d+1)/2}`. -/
theorem cov_affineSpan_eq_top (d : ℕ) :
    (affineSpan ℝ (covPhi d '' effDomain (covPhi d) (covConstraintSet d)) :
      Set (Fin (d + symDim d) → ℝ)) = Set.univ := by
  rw [cov_effDomain_eq_univ d, Set.image_univ]
  let S₀ : Set (Fin (d + symDim d) → ℝ) := Set.range (covPhi d)
  let V : Submodule ℝ (Fin (d + symDim d) → ℝ) := vectorSpan ℝ S₀
  have h0_mem : (0 : Fin (d + symDim d) → ℝ) ∈ affineSpan ℝ S₀ :=
    subset_affineSpan ℝ S₀ ⟨0, covPhi_zero d⟩
  have hcov : ∀ x : Fin d → ℝ, covPhi d x ∈ V := fun x ↦ by
    simpa only [vsub_eq_sub, sub_zero] using
      vsub_mem_vectorSpan ℝ (s := S₀) ⟨x, rfl⟩ ⟨0, covPhi_zero d⟩
  have hfst : ∀ x : Fin d → ℝ, Fin.append x (0 : Fin (symDim d) → ℝ) ∈ V := fun x ↦ by
    have heq : (1 / 2 : ℝ) • covPhi d x - (1 / 2 : ℝ) • covPhi d (-x) =
        Fin.append x (0 : Fin (symDim d) → ℝ) := by
      rw [covPhi_apply, covPhi_neg, smul_append, smul_append, append_sub_append,
        smul_neg, sub_neg_eq_add, ← add_smul, show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num,
        one_smul, sub_self]
    rw [← heq]
    exact V.sub_mem (V.smul_mem _ (hcov x)) (V.smul_mem _ (hcov (-x)))
  have hmat : ∀ x : Fin d → ℝ,
      Fin.append (0 : Fin d → ℝ) (symPack (Matrix.vecMulVec x x)) ∈ V := fun x ↦ by
    have heq := smul_covPhi_add_smul_covPhi_neg (1 / 2 : ℝ) x
    rw [show 2 * (1 / 2 : ℝ) = 1 by norm_num, one_smul] at heq
    rw [← heq]
    exact V.add_mem (V.smul_mem _ (hcov x)) (V.smul_mem _ (hcov (-x)))
  have hbasis : ∀ k : Fin (symDim d), Fin.append (0 : Fin d → ℝ) (Pi.single k 1) ∈ V := by
    intro k
    rcases hpk : (symIdxEquiv d).symm k with ⟨⟨i, j⟩, hij⟩
    have hk_eq : symIdxEquiv d ⟨(i, j), hij⟩ = k := by
      rw [← hpk, (symIdxEquiv d).apply_symm_apply]
    let ei : Fin d → ℝ := Pi.single i 1
    let ej : Fin d → ℝ := Pi.single j 1
    by_cases heq : i = j
    · subst heq
      have hsingle : symPack (Matrix.vecMulVec ei ei) = Pi.single k 1 := by
        ext k'
        rw [symPack_apply]
        set q := (symIdxEquiv d).symm k'
        by_cases hk' : k' = k
        · subst hk'
          have hq : q = ⟨(i, i), hij⟩ := (symIdxEquiv d).symm_apply_eq.mpr hk_eq.symm
          simp [hq, ei, Matrix.vecMulVec_apply]
        · have hq_ne : q.1 ≠ (i, i) := by
            intro hq1
            apply hk'
            have hq : q = ⟨(i, i), hij⟩ := Subtype.ext hq1
            rw [← (symIdxEquiv d).apply_symm_apply k', show (symIdxEquiv d).symm k' = q from rfl,
              hq, hk_eq]
          rw [Pi.single_eq_of_ne hk']
          dsimp only
          split_ifs with hq_diag
          · have hne_i : q.1.1 ≠ i := fun h ↦ hq_ne (Prod.ext h (hq_diag.symm.trans h))
            simp [ei, Matrix.vecMulVec_apply, Pi.single_eq_of_ne hne_i]
          · simp only [Matrix.vecMulVec_apply, mul_eq_zero]
            by_cases h1 : q.1.1 = i
            · exact Or.inr (Or.inr (Pi.single_eq_of_ne (fun h2 ↦ hq_diag (h1.trans h2.symm)) _))
            · exact Or.inr (Or.inl (Pi.single_eq_of_ne h1 _))
      rw [← hsingle]
      exact hmat ei
    · have hij_lt : i < j := lt_of_le_of_ne hij heq
      have hM_eq : Matrix.vecMulVec (ei + ej) (ei + ej) - Matrix.vecMulVec ei ei -
          Matrix.vecMulVec ej ej = Matrix.of fun r s ↦ ei r * ej s + ej r * ei s := by
        ext r s
        simp only [Matrix.sub_apply, Matrix.vecMulVec_apply, Pi.add_apply, Matrix.of_apply]
        ring
      have hsingle : (Real.sqrt 2)⁻¹ •
          (symPack (Matrix.vecMulVec (ei + ej) (ei + ej)) -
            symPack (Matrix.vecMulVec ei ei) - symPack (Matrix.vecMulVec ej ej)) =
          Pi.single k 1 := by
        rw [← symPack_sub, ← symPack_sub, hM_eq]
        ext k'
        simp only [Pi.smul_apply, smul_eq_mul, symPack_apply, Matrix.of_apply]
        set q := (symIdxEquiv d).symm k'
        by_cases hk' : k' = k
        · subst hk'
          have hq : q = ⟨(i, j), hij⟩ := (symIdxEquiv d).symm_apply_eq.mpr hk_eq.symm
          have hq1 : q.1.1 = i := by rw [hq]
          have hq2 : q.1.2 = j := by rw [hq]
          have hsqrt : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          rw [Pi.single_eq_same,
            ite_eq_right_iff.mpr fun h ↦ absurd (hq1.symm.trans (h.trans hq2)) heq,
            hq1, hq2]
          simp [ei, ej, Pi.single_eq_of_ne hij_lt.ne, Pi.single_eq_of_ne hij_lt.ne']
        · rw [Pi.single_eq_of_ne hk']
          have hq_ne : q.1 ≠ (i, j) := by
            intro hq1
            apply hk'
            have hq : q = ⟨(i, j), hij⟩ := Subtype.ext hq1
            rw [← (symIdxEquiv d).apply_symm_apply k', show (symIdxEquiv d).symm k' = q from rfl,
              hq, hk_eq]
          split_ifs with hq_diag
          · have hz : ei q.1.1 * ej q.1.1 = 0 := by
              by_cases h1 : q.1.1 = i
              · simp [ei, ej, h1, Pi.single_eq_of_ne hij_lt.ne]
              · simp [ei, Pi.single_eq_of_ne h1]
            have hz' : ej q.1.1 * ei q.1.1 = 0 := by rw [mul_comm, hz]
            rw [hz, hz', add_zero, mul_zero]
          · have hq_lt : q.1.1 < q.1.2 := lt_of_le_of_ne q.2 hq_diag
            have hcross1 : ei q.1.1 * ej q.1.2 = 0 := by
              by_cases h1 : q.1.1 = i
              · have h2 : q.1.2 ≠ j := fun h ↦ hq_ne (Prod.ext h1 h)
                simp [ej, Pi.single_eq_of_ne h2]
              · simp [ei, Pi.single_eq_of_ne h1]
            have hcross2 : ej q.1.1 * ei q.1.2 = 0 := by
              by_cases h1 : q.1.1 = j
              · have h2 : q.1.2 ≠ i := fun h ↦ lt_asymm hij_lt (h1 ▸ h ▸ hq_lt)
                simp [ei, Pi.single_eq_of_ne h2]
              · simp [ej, Pi.single_eq_of_ne h1]
            rw [hcross1, hcross2, add_zero, mul_zero, mul_zero]
      have hcomb : Fin.append (0 : Fin d → ℝ) (Pi.single k 1) =
          (Real.sqrt 2)⁻¹ •
            (Fin.append 0 (symPack (Matrix.vecMulVec (ei + ej) (ei + ej))) -
              Fin.append 0 (symPack (Matrix.vecMulVec ei ei)) -
              Fin.append 0 (symPack (Matrix.vecMulVec ej ej))) := by
        rw [← hsingle, append_sub_append, sub_zero, append_sub_append, sub_zero, smul_append,
          smul_zero]
      rw [hcomb]
      exact V.smul_mem _ (V.sub_mem (V.sub_mem (hmat (ei + ej)) (hmat ei)) (hmat ej))
  have hsnd : ∀ v : Fin (symDim d) → ℝ, Fin.append (0 : Fin d → ℝ) v ∈ V := fun v ↦ by
    have happ : Fin.append (0 : Fin d → ℝ) v =
        ∑ k : Fin (symDim d), v k • Fin.append (0 : Fin d → ℝ) (Pi.single k (1 : ℝ)) := by
      ext r
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simp [Finset.sum_apply]
      · simp [Finset.sum_apply, Pi.single_apply]
    rw [happ]
    exact V.sum_mem fun k _ ↦ V.smul_mem _ (hbasis k)
  refine Set.eq_univ_of_forall fun y ↦ ?_
  let a : Fin d → ℝ := fun i ↦ y (Fin.castAdd (symDim d) i)
  let v : Fin (symDim d) → ℝ := fun j ↦ y (Fin.natAdd d j)
  have hy_eq : y = Fin.append a 0 + Fin.append 0 v := by
    rw [append_add_append, add_zero, zero_add]
    ext k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp [a, v]
  have hy_V : y ∈ V := by
    rw [hy_eq]
    exact V.add_mem (hfst a) (hsnd v)
  have hy_dir : y ∈ (affineSpan ℝ S₀).direction := by
    rw [direction_affineSpan]
    exact hy_V
  exact SetLike.mem_coe.mpr (by
    simpa only [S₀, vadd_eq_add, add_zero] using
      AffineSubspace.vadd_mem_of_mem_direction hy_dir h0_mem)

/-- Closed-form support function `σ_{Φ, S}(a, A) = ∑ i, max (λ_i(A)) 0` for any symmetric
`A : Matrix (Fin d) (Fin d) ℝ`. -/
theorem cov_supportFun (d : ℕ) (a : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm) :
    supportFun (covPhi d) (covConstraintSet d) (Fin.append a (symPack A)) =
      ((∑ i : Fin d, max ((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i) 0 : ℝ) :
        EReal) := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let μ : Fin d → ℝ := hAh.eigenvalues
  let u : Fin d → Fin d → ℝ := fun i ↦ ⇑(hAh.eigenvectorBasis i)
  rw [supportFun_apply, cov_affineSpan_eq_top d, Set.inter_univ]
  refine le_antisymm (iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr ?_) ?_
  · rw [mem_covConstraintSet_iff] at hy
    let M : Matrix (Fin d) (Fin d) ℝ := symUnpack fun j ↦ y (Fin.natAdd d j)
    have hM_symm : M.IsSymm := isSymm_symUnpack _
    have hy_eq : y = Fin.append 0 (symPack M) := by
      have h0 : (fun i : Fin d ↦ y (Fin.castAdd (symDim d) i)) = 0 := funext hy.1
      conv_lhs => rw [eq_append_symPack y, h0]
    rw [hy_eq, dotProduct_append_zero_symPack a hA hM_symm, trace_mul_eq_sum_eigenvalues hA]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hq_nonneg : 0 ≤ u i ⬝ᵥ (M *ᵥ u i) := by
      have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hy.2.1).2 (u i)
      simpa only [star_trivial] using hpsd
    have hq_le_one : u i ⬝ᵥ (M *ᵥ u i) ≤ 1 := by
      have hy2 : ((1 : ℝ) • (1 : Matrix (Fin d) (Fin d) ℝ) - M).PosSemidef := by
        simpa only [one_smul] using hy.2.2
      have hle := (posSemidef_le_smul_one_iff hM_symm).mp hy2 (u i)
      rwa [one_mul, dotProduct_eigenvectorBasis_self hA i] at hle
    by_cases hμ : 0 ≤ μ i
    · rw [max_eq_left hμ]
      calc μ i * (u i ⬝ᵥ (M *ᵥ u i)) ≤ μ i * 1 := mul_le_mul_of_nonneg_left hq_le_one hμ
        _ = μ i := mul_one _
    · push Not at hμ
      rw [max_eq_right hμ.le]
      exact mul_nonpos_of_nonpos_of_nonneg hμ.le hq_nonneg
  · let Mstar : Matrix (Fin d) (Fin d) ℝ :=
      ∑ i : Fin d, (if 0 < μ i then (1 : ℝ) else 0) • Matrix.vecMulVec (u i) (u i)
    have hMstar_symm : Mstar.IsSymm := by
      refine Matrix.IsSymm.ext fun r s ↦ ?_
      simp only [Mstar, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have hMstar_psd : Mstar.PosSemidef := by
      refine posSemidef_finset_sum Finset.univ _ fun i _ ↦
        (posSemidef_vecMulVec_self (u i)).smul ?_
      split_ifs <;> norm_num
    have h1Mstar_psd : (1 - Mstar).PosSemidef := by
      have hdiff : 1 - Mstar =
          ∑ i : Fin d, (if 0 < μ i then (0 : ℝ) else 1) • Matrix.vecMulVec (u i) (u i) := by
        conv_lhs => rw [← sum_eigenvectorBasis_vecMulVec hA]
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hμ : 0 < μ i <;> simp [hμ, u]
      rw [hdiff]
      refine posSemidef_finset_sum Finset.univ _ fun i _ ↦
        (posSemidef_vecMulVec_self (u i)).smul ?_
      split_ifs <;> norm_num
    have hy_star : Fin.append (0 : Fin d → ℝ) (symPack Mstar) ∈ covConstraintSet d :=
      (append_zero_symPack_mem_covConstraintSet_iff hMstar_symm).mpr ⟨hMstar_psd, h1Mstar_psd⟩
    have hdot_star : Fin.append a (symPack A) ⬝ᵥ Fin.append 0 (symPack Mstar) =
        ∑ i : Fin d, max (μ i) 0 := by
      rw [dotProduct_append_zero_symPack a hA hMstar_symm, trace_mul_eq_sum_eigenvalues hA]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hquad_i : u i ⬝ᵥ (Mstar *ᵥ u i) = if 0 < μ i then 1 else 0 := by
        dsimp only [Mstar]
        rw [Matrix.sum_mulVec, dotProduct_sum]
        have hterm : ∀ j : Fin d,
            u i ⬝ᵥ (((if 0 < μ j then (1 : ℝ) else 0) •
              Matrix.vecMulVec (u j) (u j)) *ᵥ u i) =
              if j = i then (if 0 < μ i then 1 else 0) else 0 := fun j ↦ by
          rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec]
          by_cases hji : j = i
          · subst hji
            rw [dotProduct_eigenvectorBasis_self hA j, one_pow, mul_one,
              ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
          · rw [dotProduct_eigenvectorBasis_eq_zero_of_ne hA hji, sq, mul_zero, mul_zero,
              ite_eq_right_iff.mpr fun h ↦ absurd h hji]
        rw [Finset.sum_congr rfl fun j _ ↦ hterm j]
        simp
      rw [hquad_i]
      by_cases hμ : 0 < μ i
      · simp [hμ, max_eq_left hμ.le, μ]
      · simp [hμ, max_eq_right (not_lt.mp hμ), μ]
    have hle := le_biSup (fun z : Fin (d + symDim d) → ℝ ↦
      ((Fin.append a (symPack A) ⬝ᵥ z : ℝ) : EReal)) hy_star
    rwa [hdot_star] at hle

end DomainAndSupport

/-! ### Parameter Set, Affine E-Variables, and Minimal Completeness -/

section ParameterSetAndMaximality

/-- Characterization of `Λ_{Φ, S}` for the covariance-bound hypothesis by a `(d + 1) × (d + 1)`
block-PSD condition. -/
theorem cov_mem_affineParamSet_iff (d : ℕ) (a : Fin d → ℝ) {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) :
    Fin.append a (symPack A) ∈ affineParamSet (covPhi d) (covConstraintSet d) ↔
      (Matrix.fromBlocks A (fun i (_ : Fin 1) ↦ a i / 2)
        (fun (_ : Fin 1) j ↦ a j / 2)
        (Matrix.of fun _ _ : Fin 1 ↦ 1 - A.trace)).PosSemidef := by
  let hAh := Matrix.isHermitian_iff_isSymm.mpr hA
  let μ : Fin d → ℝ := hAh.eigenvalues
  let u : Fin d → Fin d → ℝ := fun i ↦ ⇑(hAh.eigenvectorBasis i)
  rw [mem_affineParamSet_iff, cov_effDomain_eq_univ d, posSemidef_fromBlocks_iff a hA]
  simp only [Set.mem_univ, forall_const]
  simp_rw [cov_supportFun d a hA, dotProduct_covPhi_append_symPack a _ hA, EReal.coe_le_coe_iff]
  constructor
  · intro h
    have hμ_nn : ∀ i : Fin d, 0 ≤ μ i := cov_supportFun_nonneg_eigenvalues a hA h
    have hsup_tr : ∑ i : Fin d, max (hAh.eigenvalues i) 0 = A.trace := by
      have hmax : ∀ i : Fin d, max (hAh.eigenvalues i) 0 = hAh.eigenvalues i :=
        fun i ↦ max_eq_left (hμ_nn i)
      rw [Finset.sum_congr rfl fun i _ ↦ hmax i]
      exact sum_eigenvalues_eq_trace hA
    simp_rw [hsup_tr] at h
    intro v s
    by_cases hs : s = 0
    · subst hs
      simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      conv_rhs => rw [eq_sum_eigenvalues_vecMulVec hA]
      rw [Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec]
      exact mul_nonneg (hμ_nn i) (sq_nonneg _)
    · have hx := h (s⁻¹ • v)
      rw [dotProduct_smul, smul_eq_mul, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
        smul_dotProduct, smul_eq_mul, ← mul_assoc, ← sq] at hx
      have hpos : 0 ≤ (s⁻¹) ^ 2 * (v ⬝ᵥ (A *ᵥ v)) + s⁻¹ * (a ⬝ᵥ v) + (1 - A.trace) := by
        linarith
      have hmul := mul_nonneg (sq_nonneg s) hpos
      have hcalc : s ^ 2 * ((s⁻¹) ^ 2 * (v ⬝ᵥ (A *ᵥ v)) + s⁻¹ * (a ⬝ᵥ v) + (1 - A.trace)) =
          v ⬝ᵥ (A *ᵥ v) + s * (a ⬝ᵥ v) + s ^ 2 * (1 - A.trace) := by
        field_simp [hs]
      rwa [hcalc] at hmul
  · intro h x
    have hμ_nn : ∀ i : Fin d, 0 ≤ μ i := fun i ↦ by
      have hi := h (u i) 0
      simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hi
      rwa [eigenvectorBasis_dotProduct_mulVec_self hA i] at hi
    have hsup_tr : ∑ i : Fin d, max (hAh.eigenvalues i) 0 = A.trace := by
      have hmax : ∀ i : Fin d, max (hAh.eigenvalues i) 0 = hAh.eigenvalues i :=
        fun i ↦ max_eq_left (hμ_nn i)
      rw [Finset.sum_congr rfl fun i _ ↦ hmax i]
      exact sum_eigenvalues_eq_trace hA
    rw [hsup_tr]
    have hx := h x 1
    linarith

private lemma cov_supportFun_eq_trace_of_mem {d : ℕ} (a : Fin d → ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsSymm)
    (hlam : Fin.append a (symPack A) ∈ affineParamSet (covPhi d) (covConstraintSet d)) :
    supportFun (covPhi d) (covConstraintSet d) (Fin.append a (symPack A)) =
      (A.trace : EReal) := by
  have hpsd := (cov_mem_affineParamSet_iff d a hA).mp hlam
  have hquad := (posSemidef_fromBlocks_iff a hA).mp hpsd
  have hμ_nn : ∀ i : Fin d, 0 ≤ (Matrix.isHermitian_iff_isSymm.mpr hA).eigenvalues i :=
    fun i ↦ by
      have hi := hquad ⇑((Matrix.isHermitian_iff_isSymm.mpr hA).eigenvectorBasis i) 0
      simp only [zero_mul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hi
      rwa [eigenvectorBasis_dotProduct_mulVec_self hA i] at hi
  rw [cov_supportFun d a hA]
  congr 1
  rw [Finset.sum_congr rfl fun i _ ↦ max_eq_left (hμ_nn i)]
  exact sum_eigenvalues_eq_trace hA

/-- Explicit formula `e_{a, A}(x) = 1 + a · x + x^⊤ A x - Tr(A)` for the affine e-variables
of the zero-mean covariance-bound hypothesis. -/
theorem cov_singleAffineEVar (d : ℕ) {a : Fin d → ℝ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm)
    (hlam : Fin.append a (symPack A) ∈ affineParamSet (covPhi d) (covConstraintSet d))
    (x : Fin d → ℝ) :
    singleAffineEVar (covPhi d) (covConstraintSet d) (Fin.append a (symPack A)) x =
      ENNReal.ofReal (1 + a ⬝ᵥ x + x ⬝ᵥ (A *ᵥ x) - A.trace) := by
  have hx : x ∈ effDomain (covPhi d) (covConstraintSet d) := by
    rw [cov_effDomain_eq_univ d]
    exact Set.mem_univ x
  have hsup := cov_supportFun_eq_trace_of_mem a hA hlam
  rw [singleAffineEVar_of_mem_of_ne hx (by rw [hsup]; exact EReal.coe_ne_bot _)
    (by rw [hsup]; exact EReal.coe_ne_top _), hsup, EReal.toReal_coe,
    dotProduct_covPhi_append_symPack a x hA, add_assoc]

private lemma cov_exists_singleHyp_cov_one (d : ℕ) (x₀ : Fin d → ℝ) :
    ∃ P ∈ singleHyp (covPhi d) (covConstraintSet d),
      (∫ z, covPhi d z ∂P) = Fin.append 0 (symPack (1 : Matrix (Fin d) (Fin d) ℝ)) ∧
      0 < P {x₀} := by
  cases d with
  | zero =>
    refine ⟨Measure.dirac x₀, mem_singleHyp_iff.mpr
      ⟨inferInstance, integrable_dirac' (measurable_covPhi 0).stronglyMeasurable eNorm_lt_top, ?_⟩,
      ?_, by simp⟩
    · rw [integral_dirac' _ _ (measurable_covPhi 0).stronglyMeasurable,
        show x₀ = 0 from Subsingleton.elim _ _, covPhi_zero, ← append_zero_zero,
        ← symPack_zero (d := 0), append_zero_symPack_mem_covConstraintSet_iff Matrix.isSymm_zero]
      exact ⟨Matrix.PosSemidef.zero, by simpa using Matrix.PosSemidef.one⟩
    · rw [integral_dirac' _ _ (measurable_covPhi 0).stronglyMeasurable,
        show x₀ = 0 from Subsingleton.elim _ _, covPhi_zero, ← append_zero_zero,
        ← symPack_zero (d := 0), show (0 : Matrix (Fin 0) (Fin 0) ℝ) = 1 from Subsingleton.elim _ _]
  | succ k =>
    let d := k + 1
    let p : ℝ := (4 * (x₀ ⬝ᵥ x₀ + 1))⁻¹
    have hden_pos : 0 < 4 * (x₀ ⬝ᵥ x₀ + 1) := by linarith [dotProduct_self_nonneg x₀]
    have hp_pos : 0 < p := inv_pos.mpr hden_pos
    have hp_le : p ≤ 1 / 4 := by
      rw [show (1 / 4 : ℝ) = (4 : ℝ)⁻¹ by norm_num]
      exact inv_anti₀ (by norm_num) (by linarith [dotProduct_self_nonneg x₀])
    let M₀ : Matrix (Fin d) (Fin d) ℝ := 1 - (2 * p) • Matrix.vecMulVec x₀ x₀
    have hM₀_symm : M₀.IsSymm :=
      Matrix.isSymm_one.sub ((isSymm_vecMulVec_self x₀).smul _)
    let hM₀_herm := Matrix.isHermitian_iff_isSymm.mpr hM₀_symm
    let μ₀ : Fin d → ℝ := hM₀_herm.eigenvalues
    let u₀ : Fin d → Fin d → ℝ := fun i ↦ ⇑(hM₀_herm.eigenvectorBasis i)
    have hM₀_lb : ∀ y : Fin d → ℝ, (1 / 2 : ℝ) * (y ⬝ᵥ y) ≤ y ⬝ᵥ (M₀ *ᵥ y) := fun y ↦ by
      simp only [M₀, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
        dotProduct_smul, smul_eq_mul, dotProduct_vecMulVec_self_mulVec]
      have hcs : (x₀ ⬝ᵥ y) ^ 2 ≤ (x₀ ⬝ᵥ x₀) * (y ⬝ᵥ y) := sq_dotProduct_le x₀ y
      have h2pxx : (2 * p) * (x₀ ⬝ᵥ x₀) ≤ 1 / 2 := by
        have hnum : 2 * (x₀ ⬝ᵥ x₀) ≤ (1 / 2) * (4 * (x₀ ⬝ᵥ x₀ + 1)) := by linarith
        calc (2 * p) * (x₀ ⬝ᵥ x₀) = (2 * (x₀ ⬝ᵥ x₀)) / (4 * (x₀ ⬝ᵥ x₀ + 1)) := by
              simp only [p, div_eq_mul_inv]; ring
          _ ≤ 1 / 2 := (div_le_iff₀ hden_pos).mpr hnum
      calc (1 / 2 : ℝ) * (y ⬝ᵥ y) = y ⬝ᵥ y - (1 / 2 : ℝ) * (y ⬝ᵥ y) := by ring
        _ ≤ y ⬝ᵥ y - ((2 * p) * (x₀ ⬝ᵥ x₀)) * (y ⬝ᵥ y) :=
          sub_le_sub_left (mul_le_mul_of_nonneg_right h2pxx (dotProduct_self_nonneg y)) _
        _ = y ⬝ᵥ y - (2 * p) * ((x₀ ⬝ᵥ x₀) * (y ⬝ᵥ y)) := by ring
        _ ≤ y ⬝ᵥ y - (2 * p) * (x₀ ⬝ᵥ y) ^ 2 :=
          sub_le_sub_left (mul_le_mul_of_nonneg_left hcs (by linarith)) _
    have hμ₀_pos : ∀ i : Fin d, 0 < μ₀ i := fun i ↦ by
      have hi := hM₀_lb (u₀ i)
      rw [dotProduct_eigenvectorBasis_self hM₀_symm i, mul_one,
        eigenvectorBasis_dotProduct_mulVec_self hM₀_symm i] at hi
      linarith
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.succ_pos k)
    let w₀ : ℝ := (1 - 2 * p) / d
    have hw₀_pos : 0 < w₀ := div_pos (by linarith) hd_pos
    let r : Fin d → ℝ := fun i ↦ Real.sqrt (μ₀ i / w₀)
    let ι := Bool ⊕ (Fin d × Bool)
    let w : ι → ℝ
      | Sum.inl _ => p
      | Sum.inr _ => w₀ / 2
    let pts : ι → Fin d → ℝ
      | Sum.inl true => x₀
      | Sum.inl false => -x₀
      | Sum.inr (i, true) => r i • u₀ i
      | Sum.inr (i, false) => -(r i • u₀ i)
    have hw_nn : ∀ idx ∈ (Finset.univ : Finset ι), 0 ≤ w idx := fun idx _ ↦ by
      rcases idx with b | ⟨i, b⟩
      · exact hp_pos.le
      · exact (half_pos hw₀_pos).le
    have hw_sum : ∑ idx : ι, w idx = 1 := by
      rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      dsimp only [w]
      have hpair : ∑ _ : Fin d, (w₀ / 2 + w₀ / 2) = 1 - 2 * p := by
        simp only [add_halves, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
        dsimp only [w₀]
        field_simp [hd_pos.ne']
      linarith
    let P : Measure (Fin d → ℝ) := ∑ idx : ι, ENNReal.ofReal (w idx) • Measure.dirac (pts idx)
    have hP_prob : IsProbabilityMeasure P :=
      isProbabilityMeasure_sum_dirac Finset.univ w hw_nn hw_sum pts
    have hP_int : Integrable (covPhi d) P :=
      integrable_sum_dirac (measurable_covPhi d) Finset.univ w pts
    have hP_mean : ∫ z, covPhi d z ∂P =
        Fin.append 0 (symPack (1 : Matrix (Fin d) (Fin d) ℝ)) := by
      rw [integral_sum_dirac (measurable_covPhi d) Finset.univ w hw_nn pts,
        Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_bool]
      dsimp only [w, pts]
      rw [smul_covPhi_add_smul_covPhi_neg]
      have hterm : ∀ i : Fin d,
          (w₀ / 2) • covPhi d (r i • u₀ i) + (w₀ / 2) • covPhi d (-(r i • u₀ i)) =
            Fin.append 0 (symPack (μ₀ i • Matrix.vecMulVec (u₀ i) (u₀ i))) := fun i ↦ by
        rw [smul_covPhi_add_smul_covPhi_neg, vecMulVec_smul_self, smul_smul]
        have hr2 : 2 * (w₀ / 2) * r i ^ 2 = μ₀ i := by
          rw [show r i ^ 2 = μ₀ i / w₀ from Real.sq_sqrt (div_pos (hμ₀_pos i) hw₀_pos).le]
          field_simp [hw₀_pos.ne']
        rw [hr2]
      rw [Finset.sum_congr rfl fun i _ ↦ hterm i, sum_append_zero, symPack_sum,
        ← eq_sum_eigenvalues_vecMulVec hM₀_symm, append_add_append, zero_add, ← symPack_add]
      have hM_sum : (2 * p) • Matrix.vecMulVec x₀ x₀ + M₀ = 1 := by
        simp [M₀]
      rw [hM_sum]
    have hP_mem : ∫ z, covPhi d z ∂P ∈ covConstraintSet d := by
      rw [hP_mean, append_zero_symPack_mem_covConstraintSet_iff Matrix.isSymm_one]
      exact ⟨Matrix.PosSemidef.one, by simpa using Matrix.PosSemidef.zero⟩
    have hP_pos : 0 < P {x₀} := by
      have hterm : ENNReal.ofReal p ≤ P {x₀} := by
        rw [show P {x₀} = ∑ idx : ι, ENNReal.ofReal (w idx) * Measure.dirac (pts idx) {x₀} from
          sum_measure_apply Finset.univ (fun idx ↦ ENNReal.ofReal (w idx))
            (fun idx ↦ Measure.dirac (pts idx)) {x₀}]
        calc ENNReal.ofReal p =
              ENNReal.ofReal (w (Sum.inl true)) * Measure.dirac (pts (Sum.inl true)) {x₀} := by
              simp [w, pts]
          _ ≤ ∑ idx : ι, ENNReal.ofReal (w idx) * Measure.dirac (pts idx) {x₀} :=
              Finset.single_le_sum (f := fun idx ↦ ENNReal.ofReal (w idx) *
                Measure.dirac (pts idx) {x₀}) (fun _ _ ↦ bot_le) (Finset.mem_univ (Sum.inl true))
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hp_pos) hterm
    exact ⟨P, mem_singleHyp_iff.mpr ⟨hP_prob, hP_int, hP_mem⟩, hP_mean, hP_pos⟩

/-- Every admissible affine e-variable for the zero-mean covariance-bound hypothesis is maximal:
`Λ_{Φ, S}^⋆ = Λ_{Φ, S}`. -/
theorem cov_maxAffineParamSet_eq (d : ℕ) :
    maxAffineParamSet (covPhi d) (covConstraintSet d) =
      affineParamSet (covPhi d) (covConstraintSet d) := by
  refine subset_antisymm (maxAffineParamSet_subset_affineParamSet _ _) fun lam hlam ↦ ?_
  have hPhi : Measurable (covPhi d) := measurable_covPhi d
  have hS_conv : Convex ℝ (covConstraintSet d) := covConstraintSet_convex d
  have hXP_meas : MeasurableSet (effDomain (covPhi d) (covConstraintSet d)) :=
    measurableSet_effDomain hPhi hS_conv
  have hl_evar := isSingleEVar_singleAffineEVar hPhi hS_conv hlam
  let a : Fin d → ℝ := fun i ↦ lam (Fin.castAdd (symDim d) i)
  let A : Matrix (Fin d) (Fin d) ℝ := symUnpack fun j ↦ lam (Fin.natAdd d j)
  have hA : A.IsSymm := isSymm_symUnpack _
  have hlam_eq : lam = Fin.append a (symPack A) := eq_append_symPack lam
  have hsup : supportFun (covPhi d) (covConstraintSet d) lam = (A.trace : EReal) := by
    rw [hlam_eq]
    exact cov_supportFun_eq_trace_of_mem a hA (hlam_eq ▸ hlam)
  have hbot : supportFun (covPhi d) (covConstraintSet d) lam ≠ ⊥ := hsup ▸ EReal.coe_ne_bot _
  have htop : supportFun (covPhi d) (covConstraintSet d) lam ≠ ⊤ := hsup ▸ EReal.coe_ne_top _
  have hint_one : ∀ P ∈ singleHyp (covPhi d) (covConstraintSet d),
      (∫ z, covPhi d z ∂P) = Fin.append 0 (symPack (1 : Matrix (Fin d) (Fin d) ℝ)) →
        ∫⁻ z, singleAffineEVar (covPhi d) (covConstraintSet d) lam z ∂P = 1 := by
    intro P hP hP_mean
    obtain ⟨hP_prob, hP_int, _⟩ := mem_singleHyp_iff.mp hP
    let dotCLM : (Fin (d + symDim d) → ℝ) →L[ℝ] ℝ :=
      { toFun := fun z ↦ lam ⬝ᵥ z
        map_add' := dotProduct_add lam
        map_smul' := fun c z ↦ by simp [dotProduct_smul]
        cont := by
          simp only [dotProduct]
          fun_prop }
    let g : (Fin d → ℝ) → ℝ := fun z ↦ 1 + lam ⬝ᵥ covPhi d z - A.trace
    have hg_int : Integrable g P :=
      ((integrable_const (1 : ℝ)).add (dotCLM.integrable_comp hP_int)).sub
        (integrable_const A.trace)
    have hg_nonneg : 0 ≤ᵐ[P] g := Eventually.of_forall fun z ↦ by
      have hz : z ∈ effDomain (covPhi d) (covConstraintSet d) := by
        rw [cov_effDomain_eq_univ d]
        exact Set.mem_univ z
      have hmem := mem_affineParamSet_iff.mp hlam z hz
      rw [hsup, EReal.coe_le_coe_iff] at hmem
      exact sub_nonneg.mpr hmem
    have hg_mean : ∫ z, g z ∂P = 1 := by
      change ∫ z, (1 + dotCLM (covPhi d z) - A.trace) ∂P = 1
      rw [integral_sub (f := fun z ↦ 1 + dotCLM (covPhi d z)) (g := fun _ ↦ A.trace)
          ((integrable_const (1 : ℝ)).add (dotCLM.integrable_comp hP_int))
          (integrable_const A.trace),
        integral_add (f := fun _ : Fin d → ℝ ↦ (1 : ℝ)) (g := fun z ↦ dotCLM (covPhi d z))
          (integrable_const (1 : ℝ)) (dotCLM.integrable_comp hP_int),
        dotCLM.integral_comp_comm hP_int, integral_const, integral_const,
        measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, one_smul]
      change 1 + lam ⬝ᵥ (∫ z, covPhi d z ∂P) - A.trace = 1
      rw [hP_mean, hlam_eq, dotProduct_append_zero_symPack a hA Matrix.isSymm_one,
        Matrix.mul_one]
      exact add_sub_cancel_right 1 A.trace
    have hcongr : ∀ z : Fin d → ℝ,
        singleAffineEVar (covPhi d) (covConstraintSet d) lam z = ENNReal.ofReal (g z) := fun z ↦ by
      have hz : z ∈ effDomain (covPhi d) (covConstraintSet d) := by
        rw [cov_effDomain_eq_univ d]
        exact Set.mem_univ z
      rw [singleAffineEVar_of_mem_of_ne hz hbot htop, hsup, EReal.toReal_coe]
    rw [lintegral_congr hcongr, ← ofReal_integral_eq_lintegral_ofReal hg_int hg_nonneg,
      hg_mean, ENNReal.ofReal_one]
  refine mem_maxAffineParamSet_iff.mpr ⟨hlam, isMaximalSingleEVar_iff.mpr
    ⟨hl_evar, fun E' hE' hle ↦ ?_⟩⟩
  ext x₀
  refine le_antisymm ?_ (hle x₀)
  by_contra! hlt
  obtain ⟨P, hP, hP_mean, hP_pos⟩ := cov_exists_singleHyp_cov_one d x₀
  have : IsProbabilityMeasure P := (mem_singleHyp_iff.mp hP).1
  have hs_sing (f : (Fin d → ℝ) → ℝ≥0∞) (hf : Measurable f) :
      ∫⁻ z in ({x₀} : Set (Fin d → ℝ)), f z ∂P = P {x₀} * f x₀ := by
    rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac' x₀ hf]
    rfl
  have hstrict_sing :
      ∫⁻ z in ({x₀} : Set (Fin d → ℝ)),
          singleAffineEVar (covPhi d) (covConstraintSet d) lam z ∂P <
        ∫⁻ z in ({x₀} : Set (Fin d → ℝ)), E' z ∂P := by
    rw [hs_sing _ (measurable_singleAffineEVar hPhi hXP_meas lam),
      hs_sing _ (isSingleEVar_iff.mp hE').1]
    exact ENNReal.mul_lt_mul_right hP_pos.ne' (measure_ne_top P {x₀}) hlt
  have hcompl_ne_top :
      ∫⁻ z in ({x₀} : Set (Fin d → ℝ))ᶜ,
          singleAffineEVar (covPhi d) (covConstraintSet d) lam z ∂P ≠ ⊤ :=
    ((setLIntegral_le_lintegral _ _).trans_eq (hint_one P hP hP_mean) |>.trans_lt
      ENNReal.one_lt_top).ne
  have hsum_lt :
      ∫⁻ z, singleAffineEVar (covPhi d) (covConstraintSet d) lam z ∂P < ∫⁻ z, E' z ∂P := by
    rw [← lintegral_add_compl (singleAffineEVar (covPhi d) (covConstraintSet d) lam)
        (measurableSet_singleton x₀),
      ← lintegral_add_compl E' (measurableSet_singleton x₀)]
    exact ENNReal.add_lt_add_of_lt_of_le hcompl_ne_top hstrict_sing
      (setLIntegral_mono_ae' (measurableSet_singleton x₀).compl
        (Eventually.of_forall fun z _ ↦ hle z))
  rw [hint_one P hP hP_mean] at hsum_lt
  exact not_lt_of_ge ((isSingleEVar_iff.mp hE').2 P hP) hsum_lt

/-- Equality `ℰ_{Λ_{Φ, S}^⋆} = ℰ_{Λ_{Φ, S}}` for the zero-mean covariance-bound hypothesis. -/
theorem cov_maxSingleAffineEVarClass_eq (d : ℕ) :
    maxSingleAffineEVarClass (covPhi d) (covConstraintSet d) =
      singleAffineEVarClass (covPhi d) (covConstraintSet d) := by
  ext E
  simp only [mem_maxSingleAffineEVarClass_iff, mem_singleAffineEVarClass_iff,
    cov_maxAffineParamSet_eq d]

/-- Equality `ℰ_{Λ_{Φ, S}^⋆}^∞ = ℰ_{Λ_{Φ, S}}^∞` for the zero-mean covariance-bound
hypothesis. -/
theorem cov_maxSeqAffineEProcessClass_eq (d : ℕ) :
    maxSeqAffineEProcessClass (covPhi d) (covConstraintSet d) =
      seqAffineEProcessClass (covPhi d) (covConstraintSet d) := by
  ext E
  simp only [mem_maxSeqAffineEProcessClass_iff, mem_seqAffineEProcessClass_iff,
    isMaxSeqAffineParam_iff, isSeqAffineParam_iff, cov_maxAffineParamSet_eq d]

/-- The affine e-variable class `ℰ_{Λ_{Φ, S}}` is minimal complete for the single-step
zero-mean covariance-bound hypothesis. -/
theorem cov_isMinimalCompleteEVarClass (d : ℕ) :
    IsMinimalCompleteEVarClass (singleHyp (covPhi d) (covConstraintSet d))
      (singleAffineEVarClass (covPhi d) (covConstraintSet d)) := by
  rw [← cov_maxSingleAffineEVarClass_eq d]
  exact isMinimalCompleteEVarClass_maxSingleAffineEVarClass (measurable_covPhi d)
    (covConstraintSet_convex d) (cov_singleHyp_nonempty d)

/-- The predictable quadratic affine product class `ℰ_{Λ_{Φ, S}}^∞` is minimal complete for
the conditional zero-mean covariance-bound hypothesis. -/
theorem cov_isMinimalCompleteEProcClass (d : ℕ) :
    IsMinimalCompleteEProcClass (condHyp (covPhi d) (covConstraintSet d))
      (seqAffineEProcessClass (covPhi d) (covConstraintSet d)) := by
  rw [← cov_maxSeqAffineEProcessClass_eq d]
  exact isMinimalCompleteEProcClass_maxSeqAffineEProcessClass (measurable_covPhi d)
    (covConstraintSet_convex d) (cov_singleHyp_nonempty d)

end ParameterSetAndMaximality

end Papers.arxiv_2606_06769
