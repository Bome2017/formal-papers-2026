module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Tinarrage, "Sharp approximate
   Carathéodory theorem and application to iterated Delaunay refinement", arXiv:2606.25854 (v1),
   https://arxiv.org/abs/2606.25854. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2606_25854.Defs
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# First-Order Variations of Spherical Gram Matrices

Gram matrices, vertex linear combinations, affine-dependence kernel vectors $\tau_G$, and the
characterization of first-order variations of spherical Gram matrices along smooth curves on
$(S^{d-1})^{d+1}$ for `arXiv:2606.25854v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2606_25854.gramMatrix`, `Papers.arxiv_2606_25854.vertexComb`,
  `Papers.arxiv_2606_25854.onesVec`, `Papers.arxiv_2606_25854.existsUnique_tauVec`,
  `Papers.arxiv_2606_25854.tauVec`, `Papers.arxiv_2606_25854.ker_gramMatrix_eq_span_tauVec`,
  `Papers.arxiv_2606_25854.exists_two_tauVec_ne_zero`:
  Gram matrix $G = V^\top V$, vertex linear combination $V \beta$, all-ones vector $e$, and the
  unique normalized kernel vector $\tau_G$ ($V \tau_G = 0$, $\langle e, \tau_G \rangle = 1$).
- `Papers.arxiv_2606_25854.gram_variations_iff`:
  first-order variations $H$ of $G$ along smooth spherical curves characterized by
  $\mathrm{diag}(H) = 0$ and $\tau_G^\top H \tau_G = 0$.

## Source correspondence

- `delaunay_refinement.tex` (`arXiv:2606.25854v1`):
  - `\label{subsec:optimality_conditions}`: `gramMatrix`, `vertexComb`, `onesVec`,
    `existsUnique_tauVec`, `tauVec`, `ker_gramMatrix_eq_span_tauVec`,
    `exists_two_tauVec_ne_zero`.
  - `\label{lem:gram_variations}`: `gram_variations_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_25854

open Set Finset Filter Topology
open scoped RealInnerProductSpace Matrix

/-! ### Gram Matrix, Vertex Linear Combinations, and Kernel Vector $\tau_G$ -/

/-- Gram matrix $G = V^\top V \in \mathbb{R}^{(d+1)\times(d+1)}$ of a $(d+1)$-tuple of vectors
$v : \mathrm{Fin}(d + 1) \to \mathbb{R}^d$, with entries $G_{i,j} = \langle v_i, v_j \rangle$. -/
noncomputable def gramMatrix {d : ℕ} (v : Fin (d + 1) → EucSpace d) :
    Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ :=
  Matrix.of fun i j ↦ ⟪v i, v j⟫

theorem gramMatrix_def {d : ℕ} (v : Fin (d + 1) → EucSpace d) :
    gramMatrix v = Matrix.of fun i j ↦ ⟪v i, v j⟫ := by
  rfl

@[simp]
theorem gramMatrix_apply {d : ℕ} (v : Fin (d + 1) → EucSpace d) (i j : Fin (d + 1)) :
    gramMatrix v i j = ⟪v i, v j⟫ := by
  rfl

/-- The Gram matrix $G = V^\top V$ is symmetric. -/
theorem isSymm_gramMatrix {d : ℕ} (v : Fin (d + 1) → EucSpace d) :
    (gramMatrix v).IsSymm := by
  ext i j
  simp [Matrix.transpose_apply, real_inner_comm]

/-- Linear combination $V \beta = \sum_{i=0}^{n-1} \beta_i v_i \in E$ of an $n$-tuple of vectors
$v : \mathrm{Fin}\, n \to E$ with weights $\beta \in \mathbb{R}^n$. -/
noncomputable def vertexComb {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin n → E) (β : Fin n → ℝ) : E :=
  ∑ i, β i • v i

theorem vertexComb_def {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ} (v : Fin n → E) :
    vertexComb v = fun β ↦ ∑ i, β i • v i := by
  rfl

@[simp]
theorem vertexComb_apply {E : Type*} [AddCommGroup E] [Module ℝ E] {n : ℕ}
    (v : Fin n → E) (β : Fin n → ℝ) :
    vertexComb v β = ∑ i, β i • v i := by
  rfl

/-- All-ones vector $e = (1, \dots, 1) \in \mathbb{R}^{d+1}$. -/
def onesVec (d : ℕ) : Fin (d + 1) → ℝ :=
  fun _ ↦ 1

theorem onesVec_def (d : ℕ) : onesVec d = fun _ ↦ 1 := by
  rfl

@[simp]
theorem onesVec_apply (d : ℕ) (i : Fin (d + 1)) : onesVec d i = 1 := by
  rfl

/-- Entrywise evaluation $(G \beta)_i = \langle v_i, V \beta \rangle$ of `gramMatrix v *ᵥ β`. -/
theorem gramMatrix_mulVec_apply {d : ℕ} (v : Fin (d + 1) → EucSpace d)
    (β : Fin (d + 1) → ℝ) (i : Fin (d + 1)) :
    (gramMatrix v *ᵥ β) i = ⟪v i, vertexComb v β⟫ := by
  simp only [Matrix.mulVec, dotProduct, gramMatrix_apply, vertexComb_apply, inner_sum,
    real_inner_smul_right, mul_comm]

/-- Quadratic identity $\lVert V \beta \rVert^2 = \beta^\top G \beta$. -/
theorem norm_vertexComb_sq {d : ℕ} (v : Fin (d + 1) → EucSpace d) (β : Fin (d + 1) → ℝ) :
    ‖vertexComb v β‖ ^ 2 = dotProduct β (gramMatrix v *ᵥ β) := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [dotProduct, gramMatrix_mulVec_apply]
  rw [vertexComb_apply, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_smul_left]

/-- For any affinely independent $(d+1)$-tuple $v$ in $\mathbb{R}^d$, there is a unique vector
$\tau \in \mathbb{R}^{d+1}$ satisfying $V \tau = 0$ and $\sum_i \tau_i = 1$. -/
theorem existsUnique_tauVec {d : ℕ} {v : Fin (d + 1) → EucSpace d}
    (hv : AffineIndependent ℝ v) :
    ∃! τ : Fin (d + 1) → ℝ, vertexComb v τ = 0 ∧ ∑ i, τ i = 1 := by
  have hnotlin : ¬ LinearIndependent ℝ v := by
    intro hlin
    have hcard := hlin.fintype_card_le_finrank
    simp only [Fintype.card_fin, finrank_euclideanSpace] at hcard
    omega
  rw [Fintype.not_linearIndependent_iff] at hnotlin
  obtain ⟨c, hcv, i₀, hci₀⟩ := hnotlin
  have hcsum : ∑ i, c i ≠ 0 := by
    intro h0
    exact hci₀ (hv.eq_zero_of_sum_eq_zero h0 hcv i₀ (Finset.mem_univ i₀))
  refine ⟨(∑ i, c i)⁻¹ • c, ⟨?_, ?_⟩, ?_⟩
  · simp only [vertexComb_apply, Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hcv,
      smul_zero]
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, inv_mul_cancel₀ hcsum]
  · rintro τ' ⟨hτ'v, hτ'sum⟩
    have hdiff_sum : ∑ i ∈ Finset.univ, (τ' - (∑ j, c j)⁻¹ • c) i = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, hτ'sum, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, inv_mul_cancel₀ hcsum, sub_self]
    have hdiff_v : ∑ i ∈ Finset.univ, (τ' - (∑ j, c j)⁻¹ • c) i • v i = 0 := by
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib]
      rw [← vertexComb_apply, hτ'v]
      simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hcv, smul_zero, sub_self]
    ext i
    have hi := hv.eq_zero_of_sum_eq_zero hdiff_sum hdiff_v i (Finset.mem_univ i)
    simpa [sub_eq_zero] using hi

/-- The unique affine-dependence vector $\tau_G \in \mathbb{R}^{d+1}$ satisfying $V \tau_G = 0$
and $\sum_{i=0}^d (\tau_G)_i = 1$ for an affinely independent $(d+1)$-tuple $v$ in
$\mathbb{R}^d$. -/
noncomputable def tauVec {d : ℕ} {v : Fin (d + 1) → EucSpace d}
    (hv : AffineIndependent ℝ v) : Fin (d + 1) → ℝ :=
  (existsUnique_tauVec hv).choose

/-- Defining linear-dependence relation $V \tau_G = 0$ for `tauVec`. -/
theorem tauVec_vertexComb {d : ℕ} {v : Fin (d + 1) → EucSpace d}
    (hv : AffineIndependent ℝ v) :
    vertexComb v (tauVec hv) = 0 :=
  ((existsUnique_tauVec hv).choose_spec.1).1

@[simp]
theorem sum_tauVec {d : ℕ} {v : Fin (d + 1) → EucSpace d}
    (hv : AffineIndependent ℝ v) :
    ∑ i, tauVec hv i = 1 :=
  ((existsUnique_tauVec hv).choose_spec.1).2

/-- Uniqueness characterization of `tauVec`: any $\tau$ with $V \tau = 0$ and $\sum_i \tau_i = 1$
equals `tauVec hv`. -/
theorem eq_tauVec_of {d : ℕ} {v : Fin (d + 1) → EucSpace d}
    (hv : AffineIndependent ℝ v) {τ : Fin (d + 1) → ℝ}
    (hcomb : vertexComb v τ = 0) (hsum : ∑ i, τ i = 1) :
    τ = tauVec hv :=
  (existsUnique_tauVec hv).choose_spec.2 τ ⟨hcomb, hsum⟩

@[simp]
theorem gramMatrix_mulVec_tauVec {d : ℕ} {v : Fin (d + 1) → EucSpace d}
    (hv : AffineIndependent ℝ v) :
    gramMatrix v *ᵥ tauVec hv = 0 := by
  ext i
  rw [Pi.zero_apply, gramMatrix_mulVec_apply, tauVec_vertexComb hv, inner_zero_right]

/-- The kernel of the Gram matrix $G = V^\top V$ of an affinely independent $(d+1)$-tuple in
$\mathbb{R}^d$ is the one-dimensional line spanned by $\tau_G$. -/
theorem ker_gramMatrix_eq_span_tauVec {d : ℕ} {v : Fin (d + 1) → EucSpace d}
    (hv : AffineIndependent ℝ v) (x : Fin (d + 1) → ℝ) :
    gramMatrix v *ᵥ x = 0 ↔ x ∈ Submodule.span ℝ {tauVec hv} := by
  rw [Submodule.mem_span_singleton]
  constructor
  · intro hx
    have hnorm : ‖vertexComb v x‖ ^ 2 = 0 := by
      rw [norm_vertexComb_sq, hx, dotProduct_zero]
    have hvx : vertexComb v x = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)
    refine ⟨∑ i, x i, ?_⟩
    have hdiff_sum : ∑ i ∈ Finset.univ, (x - (∑ j, x j) • tauVec hv) i = 0 := by
      simp only [Pi.sub_apply, Finset.sum_sub_distrib, Pi.smul_apply, smul_eq_mul,
        ← Finset.mul_sum, sum_tauVec hv, mul_one, sub_self]
    have hdiff_v : ∑ i ∈ Finset.univ, (x - (∑ j, x j) • tauVec hv) i • v i = 0 := by
      have hτ := tauVec_vertexComb hv
      rw [vertexComb_apply] at hvx hτ
      simp only [Pi.sub_apply, sub_smul, Finset.sum_sub_distrib, hvx, Pi.smul_apply, smul_eq_mul,
        mul_smul, ← Finset.smul_sum, hτ, smul_zero, sub_self]
    ext i
    have hi := hv.eq_zero_of_sum_eq_zero hdiff_sum hdiff_v i (Finset.mem_univ i)
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    linarith
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVec_smul, gramMatrix_mulVec_tauVec hv, smul_zero]

/-- For an affinely independent $(d+1)$-tuple of unit vectors in $\mathbb{R}^d$, the normalized
kernel vector $\tau_G$ has at least two nonzero coordinates. -/
theorem exists_two_tauVec_ne_zero {d : ℕ} {v : Fin (d + 1) → EucSpace d}
    (hunit : ∀ i, ‖v i‖ = 1) (hv : AffineIndependent ℝ v) :
    ∃ i j : Fin (d + 1), i ≠ j ∧ tauVec hv i ≠ 0 ∧ tauVec hv j ≠ 0 := by
  have hex : ∃ i, tauVec hv i ≠ 0 := by
    by_contra h
    push Not at h
    have hs := sum_tauVec hv
    simp [h] at hs
  obtain ⟨i, hi⟩ := hex
  have hex₂ : ∃ j, j ≠ i ∧ tauVec hv j ≠ 0 := by
    by_contra h
    push Not at h
    have hcomb := tauVec_vertexComb hv
    rw [vertexComb_apply, Finset.sum_eq_single i (fun j _ hj ↦ by simp [h j hj])
      (fun hi' ↦ (hi' (Finset.mem_univ i)).elim)] at hcomb
    have hvi : v i = 0 := (smul_eq_zero.mp hcomb).resolve_left hi
    have hn := hunit i
    simp [hvi] at hn
  obtain ⟨j, hji, hj⟩ := hex₂
  exact ⟨i, j, hji.symm, hi, hj⟩

/-! ### Characterization of First-Order Spherical Gram Variations -/

private abbrev UpperIdx (n : ℕ) : Type :=
  {p : Fin n × Fin n // p.1 < p.2}

private theorem card_upperIdx (n : ℕ) :
    Fintype.card (UpperIdx n) = n * (n - 1) / 2 := by
  let e : UpperIdx n ⊕ UpperIdx n ⊕ Fin n ≃ Fin n × Fin n :=
    { toFun := fun x ↦ match x with
        | Sum.inl p => p.1
        | Sum.inr (Sum.inl p) => (p.1.2, p.1.1)
        | Sum.inr (Sum.inr i) => (i, i)
      invFun := fun ij ↦
        if h₁ : ij.1 < ij.2 then Sum.inl ⟨ij, h₁⟩
        else if h₂ : ij.2 < ij.1 then Sum.inr (Sum.inl ⟨(ij.2, ij.1), h₂⟩)
        else Sum.inr (Sum.inr ij.1)
      left_inv := by
        rintro (⟨⟨i, j⟩, h⟩ | ⟨⟨i, j⟩, h⟩ | i)
        · simp [h]
        · have hnot : ¬ j < i := lt_asymm h
          simp [hnot, h]
        · simp
      right_inv := by
        rintro ⟨i, j⟩
        by_cases h₁ : i < j
        · simp [h₁]
        · by_cases h₂ : j < i
          · simp [h₁, h₂]
          · have hij : i = j := le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)
            simp [hij] }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at hcard
  cases n with
  | zero =>
    omega
  | succ m =>
    have h2 : 2 * Fintype.card (UpperIdx (m + 1)) = (m + 1) * m := by
      nlinarith
    simp only [Nat.add_sub_cancel]
    omega

private def symZeroDiagSubmodule (n : ℕ) : Submodule ℝ (Matrix (Fin n) (Fin n) ℝ) where
  carrier := {H | H.IsSymm ∧ ∀ i, H i i = 0}
  zero_mem' := ⟨Matrix.isSymm_zero, fun _ ↦ rfl⟩
  add_mem' := fun ⟨hs₁, hd₁⟩ ⟨hs₂, hd₂⟩ ↦ ⟨hs₁.add hs₂, fun i ↦ by simp [hd₁ i, hd₂ i]⟩
  smul_mem' := fun c _ ⟨hs, hd⟩ ↦ ⟨hs.smul c, fun i ↦ by simp [hd i]⟩

private noncomputable def symZeroDiagEquivUpper (n : ℕ) :
    symZeroDiagSubmodule n ≃ₗ[ℝ] (UpperIdx n → ℝ) where
  toFun H p := H.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun i j ↦
      if h₁ : i < j then f ⟨(i, j), h₁⟩
      else if h₂ : j < i then f ⟨(j, i), h₂⟩
      else 0, by
      refine ⟨?_, fun i ↦ by simp⟩
      ext i j
      simp only [Matrix.transpose_apply, Matrix.of_apply]
      by_cases h₁ : j < i
      · have h₂ : ¬ i < j := lt_asymm h₁
        simp [h₁, h₂]
      · by_cases h₂ : i < j
        · simp [h₁, h₂]
        · simp [h₁, h₂]⟩
  left_inv := by
    rintro ⟨H, hsymm, hdiag⟩
    ext i j
    simp only [Matrix.of_apply]
    by_cases h₁ : i < j
    · simp [h₁]
    · by_cases h₂ : j < i
      · have hji : H j i = H i j := by
          simpa [Matrix.transpose_apply] using congr_fun₂ hsymm i j
        simp [h₁, h₂, hji]
      · have hij : i = j := le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)
        subst hij
        simp [hdiag i]
  right_inv := by
    intro f
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

private theorem finrank_symZeroDiagSubmodule (n : ℕ) :
    Module.finrank ℝ (symZeroDiagSubmodule n) = n * (n - 1) / 2 := by
  rw [(symZeroDiagEquivUpper n).finrank_eq, Module.finrank_pi, card_upperIdx]

private def skewSymmSubmodule (d : ℕ) : Submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  carrier := {A | Aᵀ = -A}
  zero_mem' := by simp
  add_mem' {a b} h₁ h₂ := by
    change (a + b)ᵀ = -(a + b)
    rw [Matrix.transpose_add, h₁, h₂, neg_add]
  smul_mem' c {a} h := by
    change (c • a)ᵀ = -(c • a)
    rw [Matrix.transpose_smul, h, smul_neg]

private noncomputable def skewSymmEquivUpper (d : ℕ) :
    skewSymmSubmodule d ≃ₗ[ℝ] (UpperIdx d → ℝ) where
  toFun A p := A.1 p.1.1 p.1.2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun f :=
    ⟨Matrix.of fun i j ↦
      if h₁ : i < j then f ⟨(i, j), h₁⟩
      else if h₂ : j < i then -f ⟨(j, i), h₂⟩
      else 0, by
      ext i j
      simp only [Matrix.transpose_apply, Matrix.neg_apply, Matrix.of_apply]
      by_cases h₁ : j < i
      · have h₂ : ¬ i < j := lt_asymm h₁
        simp [h₁, h₂]
      · by_cases h₂ : i < j
        · simp [h₁, h₂]
        · simp [h₁, h₂]⟩
  left_inv := by
    rintro ⟨A, hskew⟩
    ext i j
    simp only [Matrix.of_apply]
    by_cases h₁ : i < j
    · simp [h₁]
    · by_cases h₂ : j < i
      · have hji : A j i = -A i j := by
          simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun₂ hskew i j
        simp [h₁, h₂, hji]
      · have hij : i = j := le_antisymm (not_lt.mp h₂) (not_lt.mp h₁)
        subst hij
        have hii : A i i = -A i i := by
          simpa [Matrix.transpose_apply, Matrix.neg_apply] using congr_fun₂ hskew i i
        have hii0 : A i i = 0 := by linarith
        simp [hii0]
  right_inv := by
    intro f
    ext ⟨⟨i, j⟩, hij⟩
    simp [hij]

private theorem finrank_skewSymmSubmodule (d : ℕ) :
    Module.finrank ℝ (skewSymmSubmodule d) = d * (d - 1) / 2 := by
  rw [(skewSymmEquivUpper d).finrank_eq, Module.finrank_pi, card_upperIdx]

private theorem span_range_eq_top_of_affineIndependent {d : ℕ} {v : Fin (d + 1) → EucSpace d}
    (hv : AffineIndependent ℝ v) :
    Submodule.span ℝ (Set.range v) = ⊤ := by
  have hle : vectorSpan ℝ (Set.range v) ≤ Submodule.span ℝ (Set.range v) := by
    rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
    exact Submodule.sub_mem _ (Submodule.subset_span ⟨i, rfl⟩) (Submodule.subset_span ⟨j, rfl⟩)
  have hfr : Module.finrank ℝ (vectorSpan ℝ (Set.range v)) = d :=
    hv.finrank_vectorSpan (Fintype.card_fin (d + 1))
  apply Submodule.eq_top_of_finrank_eq
  have htop : Module.finrank ℝ (EucSpace d) = d := by
    simp [finrank_euclideanSpace]
  have hmono :
      Module.finrank ℝ (vectorSpan ℝ (Set.range v)) ≤
        Module.finrank ℝ (Submodule.span ℝ (Set.range v)) :=
    Submodule.finrank_mono hle
  have hle_top :
      Module.finrank ℝ (Submodule.span ℝ (Set.range v)) ≤ Module.finrank ℝ (EucSpace d) :=
    Submodule.finrank_le _
  omega

private def offDiagSymm {n : ℕ} (i j : Fin n) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun p q ↦ if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then 1 else 0

private theorem offDiagSymm_mem_symZeroDiag {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    offDiagSymm i j ∈ symZeroDiagSubmodule n := by
  refine ⟨?_, fun k ↦ ?_⟩
  · ext p q
    simp only [Matrix.transpose_apply, offDiagSymm, Matrix.of_apply]
    by_cases h : (q = i ∧ p = j) ∨ (q = j ∧ p = i)
    · have h' : (p = i ∧ q = j) ∨ (p = j ∧ q = i) := by tauto
      simp [h, h']
    · have h' : ¬ ((p = i ∧ q = j) ∨ (p = j ∧ q = i)) := by tauto
      simp [h, h']
  · simp only [offDiagSymm, Matrix.of_apply, ite_eq_right_iff, one_ne_zero, imp_false]
    rintro (⟨rfl, hkj⟩ | ⟨rfl, hki⟩)
    · exact hij hkj
    · exact hij hki.symm

private theorem dotProduct_offDiagSymm_mulVec {n : ℕ} {i j : Fin n} (hij : i ≠ j)
    (x : Fin n → ℝ) :
    dotProduct x (offDiagSymm i j *ᵥ x) = 2 * x i * x j := by
  have hsum :
      dotProduct x (offDiagSymm i j *ᵥ x) =
        ∑ p : Fin n, ∑ q : Fin n,
          if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then x p * x q else 0 := by
    simp only [dotProduct, Matrix.mulVec, offDiagSymm, Matrix.of_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    split_ifs <;> ring
  rw [hsum]
  have hpair :
      ∀ p : Fin n,
        (∑ q : Fin n, if (p = i ∧ q = j) ∨ (p = j ∧ q = i) then x p * x q else 0) =
          (if p = i then x i * x j else 0) + (if p = j then x j * x i else 0) := by
    intro p
    by_cases hpi : p = i
    · subst hpi
      have hpj : p ≠ j := hij
      rw [Finset.sum_eq_single j]
      · simp [hpj]
      · intro q _ hqj
        simp [hpj, hqj]
      · intro hj'
        exact (hj' (Finset.mem_univ j)).elim
    · by_cases hpj : p = j
      · subst hpj
        rw [Finset.sum_eq_single i]
        · simp [hpi]
        · intro q _ hqi
          simp [hpi, hqi]
        · intro hi'
          exact (hi' (Finset.mem_univ i)).elim
      · rw [Finset.sum_eq_zero]
        · simp [hpi, hpj]
        · intro q _
          simp [hpi, hpj]
  simp_rw [hpair, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

private theorem sum_symm_inner_eq {d : ℕ} (v w : Fin (d + 1) → EucSpace d)
    (τ : Fin (d + 1) → ℝ) :
    (∑ i, τ i * ∑ j, (⟪v i, w j⟫ + ⟪w i, v j⟫) * τ j) =
      2 * ⟪vertexComb v τ, vertexComb w τ⟫ := by
  rw [vertexComb_apply, vertexComb_apply, sum_inner]
  simp only [real_inner_smul_left, inner_sum, real_inner_smul_right, Finset.mul_sum]
  simp_rw [add_mul, mul_add, Finset.sum_add_distrib]
  have hcomm :
      (∑ i, ∑ j, τ i * (⟪w i, v j⟫ * τ j)) = ∑ i, ∑ j, τ i * (τ j * ⟪v i, w j⟫) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [real_inner_comm (v i) (w j)]
    ring
  have h1 :
      (∑ i, ∑ j, τ i * (⟪v i, w j⟫ * τ j)) = ∑ i, ∑ j, τ i * (τ j * ⟪v i, w j⟫) :=
    Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, hcomm, ← two_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ by ring

private noncomputable def actMat {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x : EucSpace d) :
    EucSpace d :=
  WithLp.toLp 2 (A *ᵥ x.ofLp)

private theorem inner_actMat_left {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (x y : EucSpace d) :
    ⟪actMat A x, y⟫ = dotProduct (A *ᵥ x.ofLp) y.ofLp := by
  simp only [PiLp.inner_apply, actMat, RCLike.inner_apply, conj_trivial, dotProduct, mul_comm]

private theorem inner_actMat_skew {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ} (hA : Aᵀ = -A)
    (x y : EucSpace d) :
    ⟪actMat A x, y⟫ + ⟪x, actMat A y⟫ = 0 := by
  rw [inner_actMat_left, real_inner_comm (actMat A y) x, inner_actMat_left]
  have h1 : dotProduct (A *ᵥ x.ofLp) y.ofLp = dotProduct x.ofLp (Aᵀ *ᵥ y.ofLp) := by
    rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  rw [h1, hA, Matrix.neg_mulVec, dotProduct_neg, dotProduct_comm (A *ᵥ y.ofLp), neg_add_cancel]

private noncomputable def tangentSpaceTuple {d : ℕ} (v : Fin (d + 1) → EucSpace d) :
    Submodule ℝ (Fin (d + 1) → EucSpace d) where
  carrier := {w | ∀ i, ⟪v i, w i⟫ = 0}
  zero_mem' := fun i ↦ by simp
  add_mem' := fun hw₁ hw₂ i ↦ by simp [inner_add_right, hw₁ i, hw₂ i]
  smul_mem' := fun c w hw i ↦ by simp [inner_smul_right, hw i]

private theorem finrank_tangentSpaceTuple {d : ℕ} (hd : 1 ≤ d) {v : Fin (d + 1) → EucSpace d}
    (hunit : ∀ i, ‖v i‖ = 1) :
    Module.finrank ℝ (tangentSpaceTuple v) = (d + 1) * (d - 1) := by
  let e : tangentSpaceTuple v ≃ₗ[ℝ] ∀ i : Fin (d + 1), (ℝ ∙ v i)ᗮ :=
    { toFun := fun w i ↦ ⟨w.1 i, by
        rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact w.2 i⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun u ↦ ⟨fun i ↦ (u i).1, fun i ↦ by
        exact (Submodule.mem_orthogonal_singleton_iff_inner_right).mp (u i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [e.finrank_eq, Module.finrank_pi_fintype]
  have hdim : ∀ i : Fin (d + 1), Module.finrank ℝ (ℝ ∙ v i)ᗮ = d - 1 := by
    intro i
    have hvne : v i ≠ 0 := by
      intro h0
      have hn := hunit i
      simp [h0] at hn
    have hsp : Module.finrank ℝ (ℝ ∙ v i) = 1 := finrank_span_singleton hvne
    have horth := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v i)
    rw [hsp, finrank_euclideanSpace, Fintype.card_fin] at horth
    omega
  simp [hdim]

private theorem exists_tangent_variation {d : ℕ} (hd : 1 ≤ d)
    {v : Fin (d + 1) → EucSpace d} (hunit : ∀ i, ‖v i‖ = 1) (hv : AffineIndependent ℝ v)
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hH : H.IsSymm)
    (hdiag : ∀ i, H i i = 0) (htau : dotProduct (tauVec hv) (H *ᵥ tauVec hv) = 0) :
    ∃ w : Fin (d + 1) → EucSpace d,
      (∀ i, ⟪v i, w i⟫ = 0) ∧ ∀ i j, H i j = ⟪v i, w j⟫ + ⟪w i, v j⟫ := by
  let τ := tauVec hv
  let φ : symZeroDiagSubmodule (d + 1) →ₗ[ℝ] ℝ :=
    { toFun := fun M ↦ dotProduct τ (M.1 *ᵥ τ)
      map_add' := fun M₁ M₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun c M ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  let ℋ : Submodule ℝ (symZeroDiagSubmodule (d + 1)) := LinearMap.ker φ
  have hφ_surj : Function.Surjective φ := by
    obtain ⟨i₀, j₀, hij₀, hτi₀, hτj₀⟩ := exists_two_tauVec_ne_zero hunit hv
    let E₀ : symZeroDiagSubmodule (d + 1) :=
      ⟨offDiagSymm i₀ j₀, offDiagSymm_mem_symZeroDiag hij₀⟩
    have hE₀ : φ E₀ = 2 * τ i₀ * τ j₀ := dotProduct_offDiagSymm_mulVec hij₀ τ
    have hne : 2 * τ i₀ * τ j₀ ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero hτi₀) hτj₀
    intro r
    refine ⟨(r / (2 * τ i₀ * τ j₀)) • E₀, ?_⟩
    rw [map_smul, hE₀, smul_eq_mul, div_mul_cancel₀ _ hne]
  have hfinrank_ℋ : Module.finrank ℝ ℋ = d * (d + 1) / 2 - 1 := by
    have hrn := LinearMap.finrank_range_add_finrank_ker φ
    have hran : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.mpr hφ_surj
    rw [hran, finrank_top, Module.finrank_self, finrank_symZeroDiagSubmodule] at hrn
    simp only [Nat.add_sub_cancel] at hrn
    have hmul : (d + 1) * d = d * (d + 1) := Nat.mul_comm _ _
    rw [hmul] at hrn
    have hpos : 1 ≤ d * (d + 1) / 2 := by
      obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := Nat.exists_eq_add_of_le' hd
      have heven : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
      nlinarith
    change 1 + Module.finrank ℝ ℋ = d * (d + 1) / 2 at hrn
    omega
  let Ψ : tangentSpaceTuple v →ₗ[ℝ] ℋ :=
    { toFun := fun w ↦
        ⟨⟨Matrix.of fun i j ↦ ⟪v i, w.1 j⟫ + ⟪w.1 i, v j⟫, by
          refine ⟨?_, fun i ↦ by simp [w.2 i, real_inner_comm]⟩
          ext i j
          simp [Matrix.transpose_apply, real_inner_comm, add_comm]⟩, by
          change dotProduct τ ((Matrix.of fun i j ↦ ⟪v i, w.1 j⟫ + ⟪w.1 i, v j⟫) *ᵥ τ) = 0
          simp only [dotProduct, Matrix.mulVec, Matrix.of_apply]
          rw [sum_symm_inner_eq v w.1 τ, tauVec_vertexComb hv, inner_zero_left, mul_zero]⟩
      map_add' := fun w₁ w₂ ↦ by
        ext i j
        simp only [Submodule.coe_add, Matrix.add_apply, Matrix.of_apply, Pi.add_apply,
          inner_add_left, inner_add_right]
        ring
      map_smul' := fun c w ↦ by
        ext i j
        simp only [RingHom.id_apply, Submodule.coe_smul_of_tower, Matrix.smul_apply,
          Matrix.of_apply, Pi.smul_apply, real_inner_smul_left, real_inner_smul_right, smul_eq_mul]
        ring }
  let soMap : skewSymmSubmodule d →ₗ[ℝ] LinearMap.ker Ψ :=
    { toFun := fun A ↦
        ⟨⟨fun i ↦ actMat A.1 (v i), fun i ↦ by
          dsimp only
          have h := inner_actMat_skew A.2 (v i) (v i)
          rw [real_inner_comm (v i) (actMat A.1 (v i))] at h
          linarith⟩, by
          rw [LinearMap.mem_ker]
          ext i j
          simp only [Ψ, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, ZeroMemClass.coe_zero,
            Matrix.zero_apply]
          have h := inner_actMat_skew A.2 (v i) (v j)
          linarith⟩
      map_add' := fun A₁ A₂ ↦ by
        ext i k
        simp [actMat, Matrix.add_mulVec]
      map_smul' := fun c A ↦ by
        ext i k
        simp [actMat, Matrix.smul_mulVec] }
  have hspan_v : Submodule.span ℝ (Set.range v) = ⊤ := span_range_eq_top_of_affineIndependent hv
  have hso_surj : Function.Surjective soMap := by
    rintro ⟨⟨w, _⟩, hwker⟩
    rw [LinearMap.mem_ker] at hwker
    have hentry : ∀ i j, ⟪v i, w j⟫ + ⟪w i, v j⟫ = 0 := fun i j ↦ by
      have h := congr_fun₂ (congr_arg Subtype.val (congr_arg Subtype.val hwker)) i j
      simpa [Ψ] using h
    have hwτ : vertexComb w τ = 0 := by
      have horth : ∀ i, ⟪v i, vertexComb w τ⟫ = 0 := by
        intro i
        rw [vertexComb_apply, inner_sum]
        have h1 : (∑ j, ⟪v i, τ j • w j⟫) = -∑ j, ⟪w i, τ j • v j⟫ := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [real_inner_smul_right]
          rw [← mul_neg, show ⟪v i, w j⟫ = -⟪w i, v j⟫ by linarith [hentry i j]]
        rw [h1, ← inner_sum, ← vertexComb_apply, tauVec_vertexComb hv, inner_zero_right, neg_zero]
      have hall : ∀ x ∈ Submodule.span ℝ (Set.range v), ⟪x, vertexComb w τ⟫ = 0 := by
        intro x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          exact horth i
        · exact inner_zero_left _
        · intro a b _ _ ha hb
          rw [inner_add_left, ha, hb, add_zero]
        · intro c a _ ha
          rw [real_inner_smul_left, ha, mul_zero]
      have hself := hall (vertexComb w τ) (by rw [hspan_v]; trivial)
      exact inner_self_eq_zero.mp hself
    let evalV : (Fin (d + 1) → ℝ) →ₗ[ℝ] EucSpace d :=
      { toFun := vertexComb v
        map_add' := fun x y ↦ by simp [vertexComb_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [vertexComb_apply, mul_smul, Finset.smul_sum] }
    let evalW : (Fin (d + 1) → ℝ) →ₗ[ℝ] EucSpace d :=
      { toFun := vertexComb w
        map_add' := fun x y ↦ by simp [vertexComb_apply, add_smul, Finset.sum_add_distrib]
        map_smul' := fun c x ↦ by simp [vertexComb_apply, mul_smul, Finset.smul_sum] }
    have hevalV_surj : Function.Surjective evalV := by
      rw [← LinearMap.range_eq_top, ← top_le_iff, ← hspan_v, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      refine ⟨Pi.single i 1, ?_⟩
      simp [evalV, vertexComb_apply, Pi.single_apply]
    have hker_le : LinearMap.ker evalV ≤ LinearMap.ker evalW := by
      intro x hx
      rw [LinearMap.mem_ker] at hx ⊢
      have hgx : gramMatrix v *ᵥ x = 0 := by
        ext i
        rw [Pi.zero_apply, gramMatrix_mulVec_apply]
        simpa [evalV] using congr_arg (⟪v i, ·⟫) hx
      rw [ker_gramMatrix_eq_span_tauVec hv, Submodule.mem_span_singleton] at hgx
      obtain ⟨c, rfl⟩ := hgx
      rw [map_smul]
      change c • vertexComb w τ = 0
      rw [hwτ, smul_zero]
    let T : EucSpace d →ₗ[ℝ] EucSpace d :=
      ((LinearMap.ker evalV).liftQ evalW hker_le).comp
        (evalV.quotKerEquivOfSurjective hevalV_surj).symm.toLinearMap
    have hTv : ∀ i, T (v i) = w i := by
      intro i
      have hv_eq : v i = evalV (Pi.single i 1) := by
        simp [evalV, vertexComb_apply, Pi.single_apply]
      have hw_eq : w i = evalW (Pi.single i 1) := by
        simp [evalW, vertexComb_apply, Pi.single_apply]
      rw [hv_eq, hw_eq]
      simp [T, LinearMap.quotKerEquivOfSurjective_symm_apply]
    have hT_skew : ∀ x y : EucSpace d, ⟪T x, y⟫ + ⟪x, T y⟫ = 0 := by
      have hv_left :
          ∀ x ∈ Submodule.span ℝ (Set.range v), ∀ j, ⟪T x, v j⟫ + ⟪x, T (v j)⟫ = 0 := by
        intro x hx j
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨i, rfl⟩
          rw [hTv i, hTv j, add_comm]
          exact hentry i j
        · simp
        · intro a b _ _ ha hb
          rw [map_add, inner_add_left, inner_add_left]
          linarith
        · intro c a _ ha
          rw [map_smul, real_inner_smul_left, real_inner_smul_left, ← mul_add, ha, mul_zero]
      intro x y
      have hy : y ∈ Submodule.span ℝ (Set.range v) := by rw [hspan_v]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
      · rintro _ ⟨j, rfl⟩
        exact hv_left x (by rw [hspan_v]; trivial) j
      · simp
      · intro a b _ _ ha hb
        rw [map_add, inner_add_right, inner_add_right]
        linarith
      · intro c a _ ha
        rw [map_smul, real_inner_smul_right, real_inner_smul_right, ← mul_add, ha, mul_zero]
    let eStd : Fin d → EucSpace d := fun q ↦ WithLp.toLp 2 (Pi.single q 1)
    let A : Matrix (Fin d) (Fin d) ℝ :=
      Matrix.of fun p q ↦ (T (eStd q)).ofLp p
    have hactA : ∀ x : EucSpace d, actMat A x = T x := by
      intro x
      have hx_sum : x = ∑ q : Fin d, x.ofLp q • eStd q := by
        ext q
        rw [WithLp.ofLp_sum]
        simp [eStd, Pi.single_apply]
      conv_rhs => rw [hx_sum, map_sum]
      ext p
      rw [WithLp.ofLp_sum]
      simp only [actMat, WithLp.ofLp_toLp, Matrix.mulVec, dotProduct, A, Matrix.of_apply,
        map_smul, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    have hA_mem : A ∈ skewSymmSubmodule d := by
      ext p q
      simp only [Matrix.transpose_apply, Matrix.neg_apply, A, Matrix.of_apply]
      have hskew_pq := hT_skew (eStd p) (eStd q)
      have hp : ⟪T (eStd p), eStd q⟫ = (T (eStd p)).ofLp q := by
        simp [PiLp.inner_apply, eStd]
      have hq : ⟪eStd p, T (eStd q)⟫ = (T (eStd q)).ofLp p := by
        simp [PiLp.inner_apply, eStd]
      linarith
    refine ⟨⟨A, hA_mem⟩, ?_⟩
    ext i p
    change (actMat A (v i)).ofLp p = (w i).ofLp p
    rw [hactA (v i), hTv i]
  have hker_le_so : Module.finrank ℝ (LinearMap.ker Ψ) ≤ d * (d - 1) / 2 := by
    calc
      Module.finrank ℝ (LinearMap.ker Ψ) ≤ Module.finrank ℝ (skewSymmSubmodule d) :=
        LinearMap.finrank_le_finrank_of_surjective hso_surj
      _ = d * (d - 1) / 2 := finrank_skewSymmSubmodule d
  have hrange_eq_top : LinearMap.range Ψ = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have hrn := LinearMap.finrank_range_add_finrank_ker Ψ
    rw [finrank_tangentSpaceTuple hd hunit] at hrn
    have hle_ℋ : Module.finrank ℝ (LinearMap.range Ψ) ≤ Module.finrank ℝ ℋ :=
      Submodule.finrank_le _
    rw [hfinrank_ℋ] at hle_ℋ ⊢
    obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := Nat.exists_eq_add_of_le' hd
    simp only [Nat.add_sub_cancel] at hrn hker_le_so hle_ℋ ⊢
    have heven₁ : 2 * ((m + 1) * m / 2) = m * (m + 1) := by
      rw [Nat.mul_comm m (m + 1)]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (m + 1)).two_dvd
    have heven₂ : 2 * ((m + 1) * (m + 1 + 1) / 2) = m * (m + 1) + 2 * m + 2 := by
      have h := Nat.mul_div_cancel' (Nat.even_mul_succ_self (m + 1)).two_dvd
      linarith [show (m + 1) * (m + 1 + 1) = m * (m + 1) + 2 * m + 2 by ring]
    have h3 : (m + 1 + 1) * m = m * (m + 1) + m := by ring
    rw [h3] at hrn
    omega
  let H_el : ℋ := ⟨⟨H, hH, hdiag⟩, htau⟩
  have hH_mem : H_el ∈ LinearMap.range Ψ := by rw [hrange_eq_top]; trivial
  obtain ⟨w, hw⟩ := hH_mem
  refine ⟨w.1, w.2, fun i j ↦ ?_⟩
  have hij := congr_fun₂ (congr_arg Subtype.val (congr_arg Subtype.val hw)) i j
  simpa [Ψ, H_el] using hij.symm

/-- For an affinely independent $(d+1)$-tuple $v$ of unit vectors in $\mathbb{R}^d$ ($d \ge 1$), a
symmetric matrix $H \in \mathbb{R}^{(d+1)\times(d+1)}$ is the derivative at $t = 0$ of the Gram
matrix along a smooth curve $\gamma$ on $(S^{d-1})^{d+1}$ with $\gamma(0) = v$ if and only if
$\mathrm{diag}(H) = 0$ and $\tau_G^\top H \tau_G = 0$. -/
theorem gram_variations_iff {d : ℕ} (hd : 1 ≤ d) {v : Fin (d + 1) → EucSpace d}
    (hunit : ∀ i, ‖v i‖ = 1) (hv : AffineIndependent ℝ v)
    {H : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ} (hH : H.IsSymm) :
    (∃ γ : ℝ → Fin (d + 1) → EucSpace d,
      ContDiffAt ℝ (⊤ : ℕ∞) γ 0 ∧ γ 0 = v ∧ (∀ᶠ t in nhds 0, ∀ i, ‖γ t i‖ = 1) ∧
      HasDerivAt (fun t ↦ gramMatrix (γ t)) H 0) ↔
      (∀ i, H i i = 0) ∧ dotProduct (tauVec hv) (H *ᵥ tauVec hv) = 0 := by
  constructor
  · rintro ⟨γ, hsmooth, hγ0, hγunit, hderiv⟩
    have hderiv_entry : ∀ i j, HasDerivAt (fun t ↦ gramMatrix (γ t) i j) (H i j) 0 := by
      intro i j
      have hi := (hasDerivAt_pi.mp hderiv) i
      exact (hasDerivAt_pi.mp hi) j
    have hdiag : ∀ i, H i i = 0 := by
      intro i
      have heq : (fun t ↦ gramMatrix (γ t) i i) =ᶠ[nhds 0] fun _ ↦ (1 : ℝ) := by
        filter_upwards [hγunit] with t ht
        rw [gramMatrix_apply, real_inner_self_eq_norm_sq, ht i, one_pow]
      have hd1 : HasDerivAt (fun t ↦ gramMatrix (γ t) i i) 0 0 :=
        (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq heq
      exact (hderiv_entry i i).unique hd1
    have hγ_diff : DifferentiableAt ℝ γ 0 :=
      hsmooth.differentiableAt (by simp)
    let w : Fin (d + 1) → EucSpace d := fun i ↦ deriv (fun t ↦ γ t i) 0
    have hw_deriv : ∀ i, HasDerivAt (fun t ↦ γ t i) (w i) 0 := fun i ↦
      ((differentiableAt_pi.mp hγ_diff) i).hasDerivAt
    have hH_eq : ∀ i j, H i j = ⟪v i, w j⟫ + ⟪w i, v j⟫ := by
      intro i j
      have hd_in : HasDerivAt (fun t ↦ ⟪γ t i, γ t j⟫) (⟪γ 0 i, w j⟫ + ⟪w i, γ 0 j⟫) 0 :=
        (hw_deriv i).inner ℝ (hw_deriv j)
      rw [hγ0] at hd_in
      exact (hderiv_entry i j).unique hd_in
    refine ⟨hdiag, ?_⟩
    let τ := tauVec hv
    simp only [dotProduct, Matrix.mulVec, hH_eq]
    rw [sum_symm_inner_eq v w τ, tauVec_vertexComb hv, inner_zero_left, mul_zero]
  · rintro ⟨hdiag, htau⟩
    obtain ⟨w, hw_orth, hH_eq⟩ := exists_tangent_variation hd hunit hv hH hdiag htau
    let γ : ℝ → Fin (d + 1) → EucSpace d :=
      fun t i ↦ ‖v i + t • w i‖⁻¹ • (v i + t • w i)
    have hnorm_sq : ∀ t : ℝ, ∀ i, ‖v i + t • w i‖ ^ 2 = 1 + t ^ 2 * ‖w i‖ ^ 2 := by
      intro t i
      rw [norm_add_sq_real, hunit i, real_inner_smul_right, hw_orth i, norm_smul, Real.norm_eq_abs]
      ring_nf
      rw [sq_abs]
    have hnorm_eq : ∀ t : ℝ, ∀ i, ‖v i + t • w i‖ = Real.sqrt (1 + t ^ 2 * ‖w i‖ ^ 2) := by
      intro t i
      rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
    have hpos_rad : ∀ t : ℝ, ∀ i, 0 < 1 + t ^ 2 * ‖w i‖ ^ 2 := fun t i ↦ by positivity
    refine ⟨γ, ?_, ?_, ?_, ?_⟩
    · rw [contDiffAt_pi]
      intro i
      have hlin : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ v i + t • w i) 0 :=
        contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const)
      have hv0 : v i + (0 : ℝ) • w i ≠ 0 := by
        simp only [zero_smul, add_zero]
        intro h0
        have hn := hunit i
        simp [h0] at hn
      have hnm : ContDiffAt ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ ‖v i + t • w i‖) 0 :=
        hlin.norm ℝ hv0
      have hnm0 : ‖v i + (0 : ℝ) • w i‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
      exact (hnm.inv hnm0).smul hlin
    · ext i k
      simp [γ, hunit i]
    · refine Filter.Eventually.of_forall fun t i ↦ ?_
      have hne : ‖v i + t • w i‖ ≠ 0 := by
        rw [hnorm_eq]
        exact (Real.sqrt_pos.mpr (hpos_rad t i)).ne'
      dsimp only [γ]
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hne]
    · have hγ_deriv : ∀ i, HasDerivAt (fun t ↦ γ t i) (w i) 0 := by
        intro i
        have hq : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * ‖w i‖ ^ 2) 0 0 := by
          have h1 := ((hasDerivAt_pow 2 (0 : ℝ)).mul_const (‖w i‖ ^ 2)).const_add (1 : ℝ)
          convert h1 using 1
          ring
        have hsq : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * ‖w i‖ ^ 2)) 0 0 := by
          have h1 := hq.sqrt (by positivity)
          convert h1 using 1
          simp
        have hnm : HasDerivAt (fun t : ℝ ↦ ‖v i + t • w i‖) 0 0 := by
          convert hsq using 1
          ext t
          exact hnorm_eq t i
        have hnm0 : ‖v i + (0 : ℝ) • w i‖ ≠ 0 := by simp [hunit i]
        have hinv := hnm.inv hnm0
        have hlin := ((hasDerivAt_id (0 : ℝ)).smul_const (w i)).const_add (v i)
        have hsm := hinv.smul hlin
        convert hsm using 2
        · rfl
        · simp [hunit i]
      refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
      have hd := (hγ_deriv i).inner ℝ (hγ_deriv j)
      have hγ0i : γ 0 i = v i := by simp [γ, hunit i]
      have hγ0j : γ 0 j = v j := by simp [γ, hunit j]
      rw [hγ0i, hγ0j, ← hH_eq i j] at hd
      exact hd

end Papers.arxiv_2606_25854
