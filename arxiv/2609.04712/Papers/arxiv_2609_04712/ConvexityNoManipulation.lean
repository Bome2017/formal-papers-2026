module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vincent Yinjun-Wang, Madeleine Udell,
   "Convex Modeling of Price Cross-Impact over Time", arXiv:2609.04712,
   https://arxiv.org/abs/2609.04712. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2609_04712.SinglePeriod
public import Papers.arxiv_2609_04712.TransientKernel
public import TauCeti.Analysis.Matrix.Sqrt

/-!
# Convexity and Absence of Price Manipulation for Transient Cross-Impact

Formalizes the block-Kronecker factorization
$\mathbf{A} = \mathbf{B}(\mathbf{G}\otimes\mathbf{I}_n)\mathbf{B}$ (`\eqref{e-sandwich}`),
the equivalence with the causal transient cross-impact cost $\phi^{\mathrm{imp}}(\mathbf{u})$
(`\eqref{e-causal-cost}`), the Loewner lower bound
$\mathbf{A} \succeq \frac{1}{2}\mathrm{diag}(\mathbf{\Lambda}_1, \dots, \mathbf{\Lambda}_T)
\succeq 0$, convexity of $\phi^{\mathrm{imp}}$, and the absence of negative-cost round trips.

## Main declarations

* `blockDiagMatrix` and `blockSqrtMatrix`: time-indexed block-diagonal matrices
  $\mathrm{diag}(\mathbf{\Lambda}_1, \dots, \mathbf{\Lambda}_T)$ and
  $\mathbf{B} = \mathrm{diag}(\mathbf{\Lambda}_1^{1/2}, \dots, \mathbf{\Lambda}_T^{1/2})$.
* `transientImpactMatrix`: full cross-impact cost matrix
  $\mathbf{A} = \mathbf{B}(\mathbf{G} \otimes \mathbf{I}_n)\mathbf{B}$.
* `transientImpactCost`: causal transient cross-impact cost
  $\phi^{\mathrm{imp}}(\mathbf{u}) = \sum_{t=1}^T \sum_{s \le t} k(a_t - a_s)
  \mathbf{u}_t^\top \mathbf{\Lambda}_t^{1/2}\mathbf{\Lambda}_s^{1/2}\mathbf{u}_s$.
* `transientImpactCost_eq_quadForm`: identity $\phi^{\mathrm{imp}}(\mathbf{u}) =
  \mathbf{u}^\top \mathbf{A} \mathbf{u}$.
* `transientImpactMatrix_ge_half_blockDiag` and `transientImpactMatrix_posSemidef`:
  Loewner lower bound
  $\mathbf{A} \ge \frac{1}{2}\mathrm{diag}(\mathbf{\Lambda}_1,\dots,\mathbf{\Lambda}_T)$
  and positive semidefiniteness $\mathbf{A} \succeq 0$.
* `transientImpactCost_ge_half_sum`, `transientImpactCost_convex`, `no_price_manipulation`,
  and `no_price_manipulation_strict`: cost lower bound, convexity, and no price manipulation.

## Source correspondence

* `Introduction.tex`, Section 3.2 (`\eqref{e-causal-cost}`,
  `\eqref{e-sandwich}`, `\eqref{e-A}`) and Section 3.3.

## Formalization Notes

* None.
-/

public section

namespace Papers.arxiv_2609_04712

open Matrix BigOperators
open scoped MatrixOrder Kronecker

section MatrixSqrtHelpers

variable {n : ℕ}

lemma cfc_sqrt_transpose (S : Matrix (Fin n) (Fin n) ℝ) :
    (CFC.sqrt S)ᵀ = CFC.sqrt S := by
  have hh : (CFC.sqrt S).IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg S)).isHermitian
  simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hh.eq

lemma cfc_sqrt_mul_self {S : Matrix (Fin n) (Fin n) ℝ} (hS : S.PosSemidef) :
    CFC.sqrt S * CFC.sqrt S = S := by
  have h := hS.sqrt_mul_transpose_sqrt
  rwa [cfc_sqrt_transpose S] at h

end MatrixSqrtHelpers

section BlockFactorization

variable {T n : ℕ}

/-- Period-indexed block-diagonal matrix
$\mathrm{diag}(\mathbf{M}_1, \dots, \mathbf{M}_T) \in
\mathbb{R}^{(T \times n) \times (T \times n)}$. -/
@[expose]
def blockDiagMatrix (M : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.1 p.2 q.2 else 0

lemma blockDiagMatrix_def (M : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    blockDiagMatrix M = Matrix.of fun p q => if p.1 = q.1 then M p.1 p.2 q.2 else 0 :=
  rfl

@[simp]
lemma blockDiagMatrix_apply_same (M : Fin T → Matrix (Fin n) (Fin n) ℝ) (t : Fin T) (i j : Fin n) :
    blockDiagMatrix M (t, i) (t, j) = M t i j := by
  simp [blockDiagMatrix_def]

@[simp]
lemma blockDiagMatrix_apply_ne (M : Fin T → Matrix (Fin n) (Fin n) ℝ)
    {t s : Fin T} (hts : t ≠ s) (i j : Fin n) :
    blockDiagMatrix M (t, i) (s, j) = 0 := by
  simp [blockDiagMatrix_def, hts]

/-- Block-diagonal matrix of symmetric square roots
$\mathbf{B} = \mathrm{diag}(\mathbf{\Lambda}_1^{1/2}, \dots, \mathbf{\Lambda}_T^{1/2})$
(`\eqref{e-sandwich}`). -/
@[expose]
noncomputable def blockSqrtMatrix (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ :=
  blockDiagMatrix (fun t => CFC.sqrt (Λ t))

lemma blockSqrtMatrix_def (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    blockSqrtMatrix Λ = blockDiagMatrix (fun t => CFC.sqrt (Λ t)) :=
  rfl

@[simp]
lemma blockSqrtMatrix_apply_same (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) (t : Fin T) (i j : Fin n) :
    blockSqrtMatrix Λ (t, i) (t, j) = CFC.sqrt (Λ t) i j := by
  simp [blockSqrtMatrix_def]

@[simp]
lemma blockSqrtMatrix_apply_ne (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ)
    {t s : Fin T} (hts : t ≠ s) (i j : Fin n) :
    blockSqrtMatrix Λ (t, i) (s, j) = 0 := by
  simp [blockSqrtMatrix_def, hts]

lemma blockSqrtMatrix_transpose (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    (blockSqrtMatrix Λ)ᵀ = blockSqrtMatrix Λ := by
  ext ⟨t, i⟩ ⟨s, j⟩
  rw [Matrix.transpose_apply]
  by_cases hts : t = s
  · subst hts
    rw [blockSqrtMatrix_apply_same, blockSqrtMatrix_apply_same]
    exact (congrFun (congrFun (cfc_sqrt_transpose (Λ t)) j) i).symm
  · rw [blockSqrtMatrix_apply_ne Λ (Ne.symm hts), blockSqrtMatrix_apply_ne Λ hts]

lemma blockSqrtMatrix_mul_self {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ}
    (hΛ : ∀ t, (Λ t).PosSemidef) :
    blockSqrtMatrix Λ * blockSqrtMatrix Λ = blockDiagMatrix Λ := by
  ext ⟨t, i⟩ ⟨s, j⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  by_cases hts : t = s
  · subst hts
    rw [blockDiagMatrix_apply_same]
    have ht_only :
        (∑ r : Fin T, ∑ k : Fin n,
          blockSqrtMatrix Λ (t, i) (r, k) * blockSqrtMatrix Λ (r, k) (t, j)) =
        ∑ k : Fin n, blockSqrtMatrix Λ (t, i) (t, k) * blockSqrtMatrix Λ (t, k) (t, j) := by
      rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
      intro r _ hrt
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [blockSqrtMatrix_apply_ne Λ hrt.symm, zero_mul]
    rw [ht_only]
    simp_rw [blockSqrtMatrix_apply_same]
    rw [← Matrix.mul_apply, cfc_sqrt_mul_self (hΛ t)]
  · rw [blockDiagMatrix_apply_ne Λ hts]
    refine Finset.sum_eq_zero fun r _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases htr : t = r
    · subst htr
      rw [blockSqrtMatrix_apply_ne Λ hts, mul_zero]
    · rw [blockSqrtMatrix_apply_ne Λ htr, zero_mul]

/-- Full multi-period cross-impact matrix
$\mathbf{A} = \mathbf{B}(\mathbf{G} \otimes \mathbf{I}_n)\mathbf{B}$ (`\eqref{e-sandwich}`). -/
@[expose]
noncomputable def transientImpactMatrix (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin T × Fin n) (Fin T × Fin n) ℝ :=
  blockSqrtMatrix Λ * (symKernelMatrix τ β a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
    blockSqrtMatrix Λ

lemma transientImpactMatrix_def (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) :
    transientImpactMatrix τ β a Λ =
      blockSqrtMatrix Λ * (symKernelMatrix τ β a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) *
        blockSqrtMatrix Λ :=
  rfl

/-- Block-entry identity $\mathbf{A}_{ts} = G_{ts}\mathbf{\Lambda}_t^{1/2}\mathbf{\Lambda}_s^{1/2}$
(`\eqref{e-A}`). -/
@[simp]
theorem transientImpactMatrix_apply (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) (t s : Fin T) (i j : Fin n) :
    transientImpactMatrix τ β a Λ (t, i) (s, j) =
      symKernelMatrix τ β a t s * (CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) i j := by
  rw [transientImpactMatrix_def, Matrix.mul_apply]
  have houter :
      (∑ p : Fin T × Fin n,
        (blockSqrtMatrix Λ * (symKernelMatrix τ β a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)))
            (t, i) p * blockSqrtMatrix Λ p (s, j)) =
      ∑ k : Fin n,
        (blockSqrtMatrix Λ * (symKernelMatrix τ β a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)))
            (t, i) (s, k) * CFC.sqrt (Λ s) k j := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
    · simp_rw [blockSqrtMatrix_apply_same]
    · intro r _ hrs
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [blockSqrtMatrix_apply_ne Λ hrs, mul_zero]
  rw [houter, Matrix.mul_apply]
  have hinner : ∀ k : Fin n,
      (blockSqrtMatrix Λ * (symKernelMatrix τ β a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)))
          (t, i) (s, k) =
        symKernelMatrix τ β a t s * CFC.sqrt (Λ t) i k := by
    intro k
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have ht_only :
        (∑ r : Fin T, ∑ m : Fin n,
          blockSqrtMatrix Λ (t, i) (r, m) *
            (symKernelMatrix τ β a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (r, m) (s, k)) =
        ∑ m : Fin n,
          blockSqrtMatrix Λ (t, i) (t, m) *
            (symKernelMatrix τ β a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (t, m) (s, k) := by
      refine Finset.sum_eq_single (a := t) ?_ ?_
      · intro r _ hrt
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [blockSqrtMatrix_apply_ne Λ hrt.symm, zero_mul]
      · intro ht
        exact False.elim (ht (Finset.mem_univ t))
    rw [ht_only]
    have hm_only :
        (∑ m : Fin n,
          blockSqrtMatrix Λ (t, i) (t, m) *
            (symKernelMatrix τ β a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (t, m) (s, k)) =
        blockSqrtMatrix Λ (t, i) (t, k) *
          (symKernelMatrix τ β a ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℝ)) (t, k) (s, k) := by
      refine Finset.sum_eq_single (a := k) ?_ ?_
      · intro m _ hmk
        simp [Matrix.kroneckerMap_apply, hmk]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    rw [hm_only, blockSqrtMatrix_apply_same, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
      mul_one, mul_comm]
  simp_rw [hinner, mul_assoc]
  rw [← Finset.mul_sum]

/-- Diagonal blocks of $\mathbf{A}$ recover the single-period cross-impact matrices:
$\mathbf{A}_{tt} = \mathbf{\Lambda}_t$. -/
theorem transientImpactMatrix_diag_block (τ β : ℝ) (a : Fin T → ℝ)
    {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ} (hΛ : ∀ t, (Λ t).PosSemidef)
    (t : Fin T) (i j : Fin n) :
    transientImpactMatrix τ β a Λ (t, i) (t, j) = Λ t i j := by
  rw [transientImpactMatrix_apply, symKernelMatrix_apply]
  simp only [le_refl, ↓reduceIte, sub_self, powerLawKernel_zero, cfc_sqrt_mul_self (hΛ t)]
  ring

/-- Flatten a multi-period trade trajectory $\mathbf{u} = (\mathbf{u}_1, \dots, \mathbf{u}_T)$
into a vector in $\mathbb{R}^{T \times n}$. -/
@[expose]
def flattenTrades (u : Fin T → Fin n → ℝ) : Fin T × Fin n → ℝ :=
  fun p => u p.1 p.2

lemma flattenTrades_def (u : Fin T → Fin n → ℝ) :
    flattenTrades u = fun p => u p.1 p.2 :=
  rfl

@[simp]
lemma flattenTrades_apply (u : Fin T → Fin n → ℝ) (t : Fin T) (i : Fin n) :
    flattenTrades u (t, i) = u t i :=
  rfl

/-- Causal transient cross-impact cost (`\eqref{e-causal-cost}`):
$$\phi^{\mathrm{imp}}(\mathbf{u}) =
  \sum_{t=1}^T \sum_{s \le t} k(a_t - a_s)
  \mathbf{u}_t^\top \mathbf{\Lambda}_t^{1/2}\mathbf{\Lambda}_s^{1/2}\mathbf{u}_s.$$ -/
@[expose]
noncomputable def transientImpactCost (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) (u : Fin T → Fin n → ℝ) : ℝ :=
  ∑ t : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t),
    powerLawKernel τ β (a t - a s) *
      ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s))

lemma transientImpactCost_def (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) (u : Fin T → Fin n → ℝ) :
    transientImpactCost τ β a Λ u =
      ∑ t : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t),
        powerLawKernel τ β (a t - a s) *
          ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s)) :=
  rfl

private lemma sqrt_quad_symm (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ)
    (u : Fin T → Fin n → ℝ) (t s : Fin T) :
    (u s) ⬝ᵥ ((CFC.sqrt (Λ s) * CFC.sqrt (Λ t)) *ᵥ u t) =
      (u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s) := by
  have htrans : (CFC.sqrt (Λ s) * CFC.sqrt (Λ t))ᵀ = CFC.sqrt (Λ t) * CFC.sqrt (Λ s) := by
    rw [Matrix.transpose_mul, cfc_sqrt_transpose (Λ t), cfc_sqrt_transpose (Λ s)]
  calc
    (u s) ⬝ᵥ ((CFC.sqrt (Λ s) * CFC.sqrt (Λ t)) *ᵥ u t) =
        ((u s) ᵥ* (CFC.sqrt (Λ s) * CFC.sqrt (Λ t))) ⬝ᵥ u t :=
      Matrix.dotProduct_mulVec _ _ _
    _ = ((CFC.sqrt (Λ s) * CFC.sqrt (Λ t))ᵀ *ᵥ u s) ⬝ᵥ u t := by
      rw [Matrix.mulVec_transpose]
    _ = ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s) ⬝ᵥ u t := by
      rw [htrans]
    _ = (u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s) :=
      dotProduct_comm _ _

/-- **Quadratic form equivalence** (`\eqref{e-causal-cost}` = `\eqref{e-sandwich}`):
$$\phi^{\mathrm{imp}}(\mathbf{u}) = \mathbf{u}^\top \mathbf{A} \mathbf{u}.$$ -/
theorem transientImpactCost_eq_quadForm (τ β : ℝ) (a : Fin T → ℝ)
    (Λ : Fin T → Matrix (Fin n) (Fin n) ℝ) (u : Fin T → Fin n → ℝ) :
    transientImpactCost τ β a Λ u =
      flattenTrades u ⬝ᵥ (transientImpactMatrix τ β a Λ *ᵥ flattenTrades u) := by
  have hrhs :
      flattenTrades u ⬝ᵥ (transientImpactMatrix τ β a Λ *ᵥ flattenTrades u) =
        ∑ t : Fin T, ∑ s : Fin T,
          symKernelMatrix τ β a t s * ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s)) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, flattenTrades_apply,
      transientImpactMatrix_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hrhs, transientImpactCost_def]
  simp only [symKernelMatrix_apply]
  have hsplit :
      (∑ t : Fin T, ∑ s : Fin T,
        (1 / 2 : ℝ) *
          ((if s ≤ t then powerLawKernel τ β (a t - a s) else 0) +
           (if t ≤ s then powerLawKernel τ β (a s - a t) else 0)) *
          ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s))) =
      (1 / 2 : ℝ) *
        (∑ t : Fin T, ∑ s : Fin T,
          (if s ≤ t then powerLawKernel τ β (a t - a s) else 0) *
            ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s))) +
      (1 / 2 : ℝ) *
        (∑ t : Fin T, ∑ s : Fin T,
          (if t ≤ s then powerLawKernel τ β (a s - a t) else 0) *
            ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s))) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  rw [hsplit]
  have hswap :
      (∑ t : Fin T, ∑ s : Fin T,
        (if t ≤ s then powerLawKernel τ β (a s - a t) else 0) *
          ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s))) =
      ∑ t : Fin T, ∑ s : Fin T,
        (if s ≤ t then powerLawKernel τ β (a t - a s) else 0) *
          ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
    rw [sqrt_quad_symm Λ u t s]
  rw [hswap]
  have hfilter :
      (∑ t : Fin T, ∑ s : Fin T,
        (if s ≤ t then powerLawKernel τ β (a t - a s) else 0) *
          ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s))) =
      ∑ t : Fin T, ∑ s ∈ Finset.univ.filter (fun s : Fin T => s ≤ t),
        powerLawKernel τ β (a t - a s) *
          ((u t) ⬝ᵥ ((CFC.sqrt (Λ t) * CFC.sqrt (Λ s)) *ᵥ u s)) := by
    refine Finset.sum_congr rfl fun t _ => ?_
    simp_rw [ite_mul, zero_mul]
    rw [← Finset.sum_filter]
  rw [hfilter]
  ring

end BlockFactorization

section MainTheorems

variable {T n : ℕ}

/-- **Section 3.3 (Main Loewner lower bound)**:
$$\mathbf{A} \succeq \frac{1}{2}\mathrm{diag}(\mathbf{\Lambda}_1, \dots, \mathbf{\Lambda}_T).$$ -/
theorem transientImpactMatrix_ge_half_blockDiag {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ} (hΛ : ∀ t, (Λ t).PosSemidef) :
    (1 / 2 : ℝ) • blockDiagMatrix Λ ≤ transientImpactMatrix τ β a Λ := by
  rw [Matrix.le_iff]
  have hG : (symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)).PosSemidef :=
    Matrix.le_iff.mp (symKernelMatrix_ge_half_one hτ hβ ha)
  have hkron :
      ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
        (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    hG.kronecker Matrix.PosSemidef.one
  have hcongr :
      ((blockSqrtMatrix Λ)ᴴ *
        ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
          (1 : Matrix (Fin n) (Fin n) ℝ)) *
        blockSqrtMatrix Λ).PosSemidef :=
    hkron.conjTranspose_mul_mul_same (blockSqrtMatrix Λ)
  have hdiff :
      transientImpactMatrix τ β a Λ - (1 / 2 : ℝ) • blockDiagMatrix Λ =
        (blockSqrtMatrix Λ)ᴴ *
          ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ)) *
          blockSqrtMatrix Λ := by
    ext ⟨t, i⟩ ⟨s, j⟩
    simp only [Matrix.sub_apply, Matrix.smul_apply, transientImpactMatrix_apply,
      blockDiagMatrix_def, Matrix.of_apply, smul_eq_mul]
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, blockSqrtMatrix_transpose Λ]
    conv_rhs => rw [Matrix.mul_apply]
    have houter :
        (∑ p : Fin T × Fin n,
          (blockSqrtMatrix Λ *
            ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ))) (t, i) p *
            blockSqrtMatrix Λ p (s, j)) =
        ∑ k : Fin n,
          (blockSqrtMatrix Λ *
            ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ))) (t, i) (s, k) *
            CFC.sqrt (Λ s) k j := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem s (Finset.mem_univ s)]
      · simp_rw [blockSqrtMatrix_apply_same]
      · intro r _ hrs
        refine Finset.sum_eq_zero fun k _ => ?_
        rw [blockSqrtMatrix_apply_ne Λ hrs, mul_zero]
    rw [houter]
    have hinner : ∀ k : Fin n,
        (blockSqrtMatrix Λ *
          ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
            (1 : Matrix (Fin n) (Fin n) ℝ))) (t, i) (s, k) =
          (symKernelMatrix τ β a t s - (1 / 2 : ℝ) * (1 : Matrix (Fin T) (Fin T) ℝ) t s) *
            CFC.sqrt (Λ t) i k := by
      intro k
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      have ht_only :
          (∑ r : Fin T, ∑ m : Fin n,
            blockSqrtMatrix Λ (t, i) (r, m) *
              ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
                (1 : Matrix (Fin n) (Fin n) ℝ)) (r, m) (s, k)) =
          ∑ m : Fin n,
            blockSqrtMatrix Λ (t, i) (t, m) *
              ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
                (1 : Matrix (Fin n) (Fin n) ℝ)) (t, m) (s, k) := by
        rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
        intro r _ hrt
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [blockSqrtMatrix_apply_ne Λ hrt.symm, zero_mul]
      rw [ht_only]
      have hm_only :
          (∑ m : Fin n,
            blockSqrtMatrix Λ (t, i) (t, m) *
              ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
                (1 : Matrix (Fin n) (Fin n) ℝ)) (t, m) (s, k)) =
          blockSqrtMatrix Λ (t, i) (t, k) *
            ((symKernelMatrix τ β a - (1 / 2 : ℝ) • (1 : Matrix (Fin T) (Fin T) ℝ)) ⊗ₖ
              (1 : Matrix (Fin n) (Fin n) ℝ)) (t, k) (s, k) := by
        rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ k)]
        intro m _ hmk
        simp [Matrix.kroneckerMap_apply, hmk]
      rw [hm_only, blockSqrtMatrix_apply_same, Matrix.kroneckerMap_apply, Matrix.one_apply_eq,
        mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]
    simp_rw [hinner, mul_assoc]
    rw [← Finset.mul_sum, ← Matrix.mul_apply, sub_mul]
    congr 1
    by_cases hts : t = s
    · subst hts
      simp [cfc_sqrt_mul_self (hΛ t)]
    · simp [hts]
  rw [hdiff]
  exact hcongr

/-- **Section 3.3**: the multi-period transient cross-impact matrix $\mathbf{A}$ is positive
semidefinite whenever $\tau, \beta > 0$, $a_1 \le \dots \le a_T$, and each
$\mathbf{\Lambda}_t \succeq 0$. -/
theorem transientImpactMatrix_posSemidef {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ} (hΛ : ∀ t, (Λ t).PosSemidef) :
    (transientImpactMatrix τ β a Λ).PosSemidef := by
  have hhalf : ((1 / 2 : ℝ) • blockDiagMatrix Λ).PosSemidef := by
    refine Matrix.PosSemidef.smul ?_ (by norm_num)
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
    · ext ⟨t, i⟩ ⟨s, j⟩
      simp only [Matrix.conjTranspose_apply, blockDiagMatrix_def, Matrix.of_apply, star_trivial]
      by_cases hts : t = s
      · subst hts
        simp only [ite_true]
        exact (congrFun (congrFun (hΛ t).isHermitian.eq j) i).symm
      · simp [hts, Ne.symm hts]
    · simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, blockDiagMatrix_def,
        Matrix.of_apply, star_trivial, Finset.mul_sum]
      refine Finset.sum_nonneg fun t _ => ?_
      have hterm :
          (∑ i : Fin n, ∑ s : Fin T, ∑ j : Fin n,
            x (t, i) * ((if t = s then Λ t i j else 0) * x (s, j))) =
          (fun i => x (t, i)) ⬝ᵥ (Λ t *ᵥ fun i => x (t, i)) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
        · simp
        · intro s _ hst
          simp [hst.symm]
      rw [hterm]
      exact (hΛ t).dotProduct_mulVec_nonneg _
  have hdiff := transientImpactMatrix_ge_half_blockDiag hτ hβ ha hΛ
  have hsum := hhalf.add (Matrix.le_iff.mp hdiff)
  simpa using hsum

/-- **Section 3.3 (Half-cost lower bound)**: every trade schedule $\mathbf{u}$ costs at least
half the sum of its single-period cross-impact costs:
$$\phi^{\mathrm{imp}}(\mathbf{u}) \ge
\frac{1}{2}\sum_{t=1}^T \mathbf{u}_t^\top\mathbf{\Lambda}_t\mathbf{u}_t.$$ -/
theorem transientImpactCost_ge_half_sum {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ} (hΛ : ∀ t, (Λ t).PosSemidef)
    (u : Fin T → Fin n → ℝ) :
    (1 / 2 : ℝ) * ∑ t : Fin T, singlePeriodCost (Λ t) (u t) ≤
      transientImpactCost τ β a Λ u := by
  rw [transientImpactCost_eq_quadForm τ β a Λ u]
  have hdiff :
      (transientImpactMatrix τ β a Λ - (1 / 2 : ℝ) • blockDiagMatrix Λ).PosSemidef :=
    Matrix.le_iff.mp (transientImpactMatrix_ge_half_blockDiag hτ hβ ha hΛ)
  have hnonneg := hdiff.dotProduct_mulVec_nonneg (flattenTrades u)
  have hblock :
      flattenTrades u ⬝ᵥ (((1 / 2 : ℝ) • blockDiagMatrix Λ) *ᵥ flattenTrades u) =
        (1 / 2 : ℝ) * ∑ t : Fin T, singlePeriodCost (Λ t) (u t) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.smul_apply, blockDiagMatrix_def,
      Matrix.of_apply, smul_eq_mul, Fintype.sum_prod_type, flattenTrades_apply,
      singlePeriodCost_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem t (Finset.mem_univ t)]
    · simp only [ite_true]
      refine Finset.sum_congr rfl fun j _ => by ring
    · intro s _ hst
      simp [hst.symm]
  simp only [Matrix.sub_mulVec, dotProduct_sub, star_trivial] at hnonneg
  linarith

/-- Total transient cross-impact cost is nonnegative for every trade schedule $\mathbf{u}$. -/
theorem transientImpactCost_nonneg {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ} (hΛ : ∀ t, (Λ t).PosSemidef)
    (u : Fin T → Fin n → ℝ) :
    0 ≤ transientImpactCost τ β a Λ u := by
  have hhalf := transientImpactCost_ge_half_sum hτ hβ ha hΛ u
  have hsum : 0 ≤ ∑ t : Fin T, singlePeriodCost (Λ t) (u t) :=
    Finset.sum_nonneg fun t _ => singlePeriodCost_nonneg (hΛ t) (u t)
  linarith

private lemma quadForm_convex_of_posSemidef {ι : Type*} [Fintype ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ConvexOn ℝ Set.univ (fun x : ι → ℝ => x ⬝ᵥ (M *ᵥ x)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  have hsymm : Mᵀ = M := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hM.isHermitian.eq
  have hcross : u ⬝ᵥ (M *ᵥ v) = v ⬝ᵥ (M *ᵥ u) := by
    calc
      u ⬝ᵥ (M *ᵥ v) = (u ᵥ* M) ⬝ᵥ v := Matrix.dotProduct_mulVec u M v
      _ = (Mᵀ *ᵥ u) ⬝ᵥ v := by rw [Matrix.mulVec_transpose]
      _ = (M *ᵥ u) ⬝ᵥ v := by rw [hsymm]
      _ = v ⬝ᵥ (M *ᵥ u) := dotProduct_comm _ _
  have hdiff : 0 ≤ (u - v) ⬝ᵥ (M *ᵥ (u - v)) := hM.dotProduct_mulVec_nonneg (u - v)
  have hexp_combo :
      (a • u + b • v) ⬝ᵥ (M *ᵥ (a • u + b • v)) =
        a ^ 2 * (u ⬝ᵥ (M *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (M *ᵥ v)) +
          b ^ 2 * (v ⬝ᵥ (M *ᵥ v)) := by
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, dotProduct_add, add_dotProduct,
      dotProduct_smul, smul_dotProduct, smul_eq_mul, hcross]
    ring
  have hexp_diff :
      (u - v) ⬝ᵥ (M *ᵥ (u - v)) =
        u ⬝ᵥ (M *ᵥ u) - 2 * (u ⬝ᵥ (M *ᵥ v)) + v ⬝ᵥ (M *ᵥ v) := by
    simp only [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, hcross]
    ring
  have hid :
      a * (u ⬝ᵥ (M *ᵥ u)) + b * (v ⬝ᵥ (M *ᵥ v)) -
          (a • u + b • v) ⬝ᵥ (M *ᵥ (a • u + b • v)) =
        a * b * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) := by
    rw [hexp_combo, hexp_diff]
    calc
      a * (u ⬝ᵥ (M *ᵥ u)) + b * (v ⬝ᵥ (M *ᵥ v)) -
          (a ^ 2 * (u ⬝ᵥ (M *ᵥ u)) + 2 * a * b * (u ⬝ᵥ (M *ᵥ v)) +
            b ^ 2 * (v ⬝ᵥ (M *ᵥ v))) =
          a * (1 - a) * (u ⬝ᵥ (M *ᵥ u)) - 2 * a * b * (u ⬝ᵥ (M *ᵥ v)) +
            b * (1 - b) * (v ⬝ᵥ (M *ᵥ v)) := by ring
      _ = a * b * (u ⬝ᵥ (M *ᵥ u) - 2 * (u ⬝ᵥ (M *ᵥ v)) + v ⬝ᵥ (M *ᵥ v)) := by
          have hb1 : 1 - a = b := by linarith
          have ha1 : 1 - b = a := by linarith
          rw [hb1, ha1]
          ring
  simp only [smul_eq_mul]
  have hab_nonneg : 0 ≤ a * b * ((u - v) ⬝ᵥ (M *ᵥ (u - v))) :=
    mul_nonneg (mul_nonneg ha hb) hdiff
  linarith

/-- **Section 3.3 (Convexity)**: the transient cross-impact cost $\phi^{\mathrm{imp}}$ is a
convex function on $\mathbb{R}^{T \times n}$. -/
theorem transientImpactCost_convex {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ} (hΛ : ∀ t, (Λ t).PosSemidef) :
    ConvexOn ℝ Set.univ (transientImpactCost τ β a Λ) := by
  have hA : (transientImpactMatrix τ β a Λ).PosSemidef :=
    transientImpactMatrix_posSemidef hτ hβ ha hΛ
  have hquad := quadForm_convex_of_posSemidef hA
  refine ⟨convex_univ, fun u _ v _ c d hc hd hcd => ?_⟩
  have hlin : flattenTrades (c • u + d • v) = c • flattenTrades u + d • flattenTrades v := by
    ext ⟨t, i⟩
    simp [flattenTrades_apply]
  rw [transientImpactCost_eq_quadForm τ β a Λ, transientImpactCost_eq_quadForm τ β a Λ,
    transientImpactCost_eq_quadForm τ β a Λ, hlin]
  exact hquad.2 trivial trivial hc hd hcd

/-- **Section 3.3 (No price manipulation)**: no round trip $\mathbf{u}$ ($\sum_t \mathbf{u}_t = 0$)
can have negative transient cross-impact cost: $\phi^{\mathrm{imp}}(\mathbf{u}) \ge 0$. -/
theorem no_price_manipulation {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ} (hΛ : ∀ t, (Λ t).PosSemidef)
    {u : Fin T → Fin n → ℝ} (_hu : IsRoundTrip u) :
    0 ≤ transientImpactCost τ β a Λ u :=
  transientImpactCost_nonneg hτ hβ ha hΛ u

/-- When each single-period cross-impact matrix $\mathbf{\Lambda}_t$ is positive definite, every
nonzero round trip incurs strictly positive impact cost $\phi^{\mathrm{imp}}(\mathbf{u}) > 0$. -/
theorem no_price_manipulation_strict {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    {Λ : Fin T → Matrix (Fin n) (Fin n) ℝ} (hΛ : ∀ t, (Λ t).PosDef)
    {u : Fin T → Fin n → ℝ} (_hu : IsRoundTrip u) (hne : u ≠ 0) :
    0 < transientImpactCost τ β a Λ u := by
  have hhalf := transientImpactCost_ge_half_sum hτ hβ ha (fun t => (hΛ t).posSemidef) u
  have hne_exists : ∃ t : Fin T, u t ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  rcases hne_exists with ⟨t₀, ht₀⟩
  have hpos_t₀ : 0 < singlePeriodCost (Λ t₀) (u t₀) := by
    simpa [singlePeriodCost_apply] using (hΛ t₀).dotProduct_mulVec_pos ht₀
  have hsum_pos : 0 < ∑ t : Fin T, singlePeriodCost (Λ t) (u t) := by
    refine Finset.sum_pos' (fun t _ => singlePeriodCost_nonneg (hΛ t).posSemidef (u t))
      ⟨t₀, Finset.mem_univ t₀, hpos_t₀⟩
  linarith

/-- End-to-end convexity and diagonal self-impact preservation combining Section 3.1's
liquidity construction $\mathbf{\Lambda}_t = \mathbf{\Gamma}_t^{1/2}\mathbf{C}_t
\mathbf{\Gamma}_t^{1/2}$ with Section 3.3's power-law temporal decay kernel. -/
theorem transientImpactCost_convex_of_liquidity {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    {ℓ : Fin n → ℝ} (hℓ : ∀ i, 0 ≤ ℓ i)
    {v σ : Fin T → Fin n → ℝ} (hv : ∀ t i, 0 < v t i) (hσ : ∀ t i, 0 < σ t i)
    {C : Fin T → Matrix (Fin n) (Fin n) ℝ}
    (hC_psd : ∀ t, (C t).PosSemidef) (hC_diag : ∀ t i, C t i i = 1) :
    let Λ := fun t =>
      crossImpactMatrix (fun i => selfImpactCoeff (ℓ i) (v t i) (σ t i)) (C t)
    (∀ t i, Λ t i i = selfImpactCoeff (ℓ i) (v t i) (σ t i)) ∧
      ConvexOn ℝ Set.univ (transientImpactCost τ β a Λ) := by
  dsimp only
  refine ⟨fun t i => ?_, transientImpactCost_convex hτ hβ ha fun t =>
    crossImpactMatrix_posSemidef _ (hC_psd t)⟩
  exact crossImpactMatrix_diag
    (fun j => selfImpactCoeff_nonneg (hℓ j) (hv t j) (hσ t j)) (hC_diag t) i

/-- End-to-end absence of price manipulation for the full liquidity-parameterized cross-impact
model (`\label{s-inst}` + `\label{s-convexity}`). -/
theorem no_price_manipulation_of_liquidity {τ β : ℝ} (hτ : 0 < τ) (hβ : 0 < β)
    {a : Fin T → ℝ} (ha : Monotone a)
    (ℓ : Fin n → ℝ) (v σ : Fin T → Fin n → ℝ)
    {C : Fin T → Matrix (Fin n) (Fin n) ℝ} (hC : ∀ t, (C t).PosSemidef)
    {u : Fin T → Fin n → ℝ} (hu : IsRoundTrip u) :
    0 ≤ transientImpactCost τ β a
      (fun t => crossImpactMatrix (fun i => selfImpactCoeff (ℓ i) (v t i) (σ t i)) (C t)) u := by
  refine no_price_manipulation hτ hβ ha (fun t => ?_) hu
  exact crossImpactMatrix_posSemidef _ (hC t)

end MainTheorems

end Papers.arxiv_2609_04712
