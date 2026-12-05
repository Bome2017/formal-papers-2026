module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Håkon Noren Myhr, Sølve Eidnes, J. Nathan
   Kutz, "SIPHy: Sparse identification of port-Hamiltonian systems from noisy data",
   arXiv:2609.20399, https://arxiv.org/abs/2609.20399. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.UnitarySVD
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Data.Nat.Choose.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Hamiltonian Flow Splines: Restricted Multi-Index Basis and $C^3$ Knot Continuity

Formalizes Sections 4.1–4.2 of Håkon Noren Myhr, Sølve Eidnes, and J. Nathan Kutz,
*SIPHy: Sparse identification of port-Hamiltonian systems from noisy data* (`arXiv:2609.20399`):

1. **Restricted multi-index basis $\mathcal{R}_p$** (`\eqref{eq:index_set}`): stars-and-bars
   cardinality of simplex multi-indices $\sum_i \alpha_i \le m$, disjoint decomposition
   $\mathcal{R}_p = \mathcal{A}_{p-1} \sqcup \mathcal{E}_p$, and the basis count
   $N_\Lambda = \binom{n + p - 1}{p - 1} + n - 1$ for $n \ge 1$ and $p \ge 2$.
2. **$C^3$ regularity and linear continuity condition** (`\label{thm:C3}`, Theorem 4.1):
   within-segment $C^3$ smoothness and derivative identities for Hamiltonian flows, two-segment
   gluing across a knot $T_k$ via the $3n \times N_\Lambda$ sensitivity matrix $\mathbf{C}_k$,
   and global $C^3$ regularity across multi-knot grids.
3. **SVD parameterization of admissible updates** (Remark 4.2): parameterization of null-space
   coefficient increments $\mathbf{a}^{(k+1)} - \mathbf{a}^{(k)}$ via the trailing $N - 3n$
   right singular vectors of $\mathbf{C}_k$.

## Main declarations

- `Papers.arxiv_2609_20399.lowerMultiIndexSet`,
  `Papers.arxiv_2609_20399.pureEvenMultiIndexSet`,
  `Papers.arxiv_2609_20399.restrictedMultiIndexSet`,
  `Papers.arxiv_2609_20399.card_simplexMultiIndexSet`,
  `Papers.arxiv_2609_20399.card_restrictedMultiIndexSet`.
- `Papers.arxiv_2609_20399.symplecticJFin`,
  `Papers.arxiv_2609_20399.splineHamiltonian`, `Papers.arxiv_2609_20399.splineGradH`,
  `Papers.arxiv_2609_20399.splineVectorField`, `Papers.arxiv_2609_20399.basisJac1`,
  `Papers.arxiv_2609_20399.basisJac2`, `Papers.arxiv_2609_20399.basisJac3`,
  `Papers.arxiv_2609_20399.continuityMatrix`.
- `Papers.arxiv_2609_20399.segment_contDiffOn_and_derivs`,
  `Papers.arxiv_2609_20399.knot_gluing_contDiffOn`,
  `Papers.arxiv_2609_20399.hamiltonianFlowSpline_contDiffOn_Ioo`,
  `Papers.arxiv_2609_20399.hamiltonianFlowSpline_contDiffOn`.
- `Papers.arxiv_2609_20399.counterexample_shifted_knot_index_not_differentiableAt`.
- `Papers.arxiv_2609_20399.trailingColIdx`,
  `Papers.arxiv_2609_20399.trailingOrthogonalCols`,
  `Papers.arxiv_2609_20399.continuityMatrix_mulVec_update_eq_zero`,
  `Papers.arxiv_2609_20399.exists_svd_admissible_parameterization`.

## Source correspondence

- Section 4.1 (`\eqref{eq:index_set}`): `lowerMultiIndexSet`, `pureEvenMultiIndexSet`,
  `restrictedMultiIndexSet`, `card_restrictedMultiIndexSet`, `splineHamiltonian`.
- Section 4.2 (`\eqref{eq:C_k}`, Theorem 4.1 `\label{thm:C3}`): `basisJac1`, `basisJac2`,
  `basisJac3`, `continuityMatrix`, `segment_contDiffOn_and_derivs`, `knot_gluing_contDiffOn`,
  `hamiltonianFlowSpline_contDiffOn_Ioo`, `hamiltonianFlowSpline_contDiffOn`.
- Section 4.2 (Remark 4.2): `trailingColIdx`, `trailingOrthogonalCols`,
  `continuityMatrix_mulVec_update_eq_zero`, `exists_svd_admissible_parameterization`.

## Formalization Notes

- **Knot-index offset in Theorem 4.1 (`\eqref{eq:constraints_C}` vs.
  `\eqref{eq:optimal_control_k}`)**:
  In Section 4.1 (`\eqref{eq:hamiltonian_sys_at}`), segment $k$ is $[T_k, T_{k+1})$ with
  coefficient vector $\mathbf{a}^{(k)}$, so the jump at knot $T_{k+1}$ is
  $\mathbf{a}^{(k+1)} - \mathbf{a}^{(k)}$ (as written in `\eqref{eq:optimal_control_k}`,
  $\mathbf{C}_k(\mathbf{a}^{(k)} - \mathbf{a}^{(k-1)}) = 0$). Equation `\eqref{eq:constraints_C}`
  in Theorem 4.1 writes $\mathbf{C}_k(\mathbf{a}^{(k+1)} - \mathbf{a}^{(k)}) = 0$ with
  $\mathbf{C}_k$ evaluated at $\mathbf{z}(T_k)$ rather than $\mathbf{z}(T_{k+1})$. Theorem
  `hamiltonianFlowSpline_contDiffOn` enforces the condition at $T_{k+1}$, and
  `counterexample_shifted_knot_index_not_differentiableAt` exhibits a two-segment linear
  Hamiltonian system on $[0, 2]$ satisfying the unshifted index condition at $T_1 = 1$ while
  failing to be differentiable at $T_1 = 1$.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2609_20399

/-! ### Section 4.1: Restricted Multi-Index Basis Cardinality -/

section MultiIndex

/-- Multi-indices in `ℕ^n` of total degree at most `m`. -/
def simplexMultiIndexSet (n m : ℕ) : Finset (Fin n → ℕ) :=
  {α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range (m + 1)) | ∑ i, α i ≤ m}

/-- Lower-order multi-indices `𝒜_{p-1} = {α ∈ ℕ^n : 0 < |α| ≤ p - 1}`. -/
def lowerMultiIndexSet (n p : ℕ) : Finset (Fin n → ℕ) :=
  {α ∈ Fintype.piFinset (fun _ : Fin n ↦ Finset.range p) | 0 < ∑ i, α i ∧ ∑ i, α i ≤ p - 1}

/-- Pure degree-`p` multi-indices `ℰ_p = {p e_1, ..., p e_n}`. -/
def pureEvenMultiIndexSet (n p : ℕ) : Finset (Fin n → ℕ) :=
  Finset.univ.image (fun i : Fin n ↦ Pi.single i p)

/-- Restricted multi-index set `ℛ_p = 𝒜_{p-1} ∪ ℰ_p` (`\eqref{eq:index_set}`). -/
def restrictedMultiIndexSet (n p : ℕ) : Finset (Fin n → ℕ) :=
  lowerMultiIndexSet n p ∪ pureEvenMultiIndexSet n p

private lemma mem_simplexMultiIndexSet_iff {n m : ℕ} {α : Fin n → ℕ} :
    α ∈ simplexMultiIndexSet n m ↔ ∑ i, α i ≤ m := by
  simp only [simplexMultiIndexSet, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
    and_iff_right_iff_imp]
  intro hsum i
  exact Nat.lt_succ_of_le (le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_univ i)) hsum)

/-- Stars-and-bars cardinality: `|{α ∈ ℕ^n : ∑ i, α i ≤ m}| = Nat.choose (n + m) m`. -/
theorem card_simplexMultiIndexSet :
    ∀ n m : ℕ, (simplexMultiIndexSet n m).card = Nat.choose (n + m) m
  | 0, m => by
    have huniv : simplexMultiIndexSet 0 m = Finset.univ := by
      ext α
      rw [mem_simplexMultiIndexSet_iff]
      simp only [Finset.univ_eq_empty, Finset.sum_empty, zero_le]
      exact ⟨fun _ ↦ Finset.mem_univ α, fun _ ↦ trivial⟩
    rw [huniv, Finset.card_univ]
    simp
  | n + 1, 0 => by
    have hzero : simplexMultiIndexSet (n + 1) 0 = {0} := by
      ext α
      simp only [mem_simplexMultiIndexSet_iff, Nat.le_zero, Finset.sum_eq_zero_iff,
        Finset.mem_univ, forall_true_left, Finset.mem_singleton]
      exact ⟨fun h ↦ funext h, fun h i ↦ by simp [h]⟩
    rw [hzero, Finset.card_singleton]
    simp
  | n + 1, m + 1 => by
    let S := simplexMultiIndexSet (n + 1) (m + 1)
    have hsplit : {α ∈ S | α 0 = 0}.card + {α ∈ S | ¬ α 0 = 0}.card = S.card :=
      Finset.card_filter_add_card_filter_not (fun α : Fin (n + 1) → ℕ ↦ α 0 = 0)
    have hA : {α ∈ S | α 0 = 0}.card = (simplexMultiIndexSet n (m + 1)).card := by
      refine Finset.card_bij (fun α _ i ↦ α i.succ) ?_ ?_ ?_
      · intro α hα
        simp only [S, Finset.mem_filter, mem_simplexMultiIndexSet_iff] at hα ⊢
        rw [Fin.sum_univ_succ, hα.2, zero_add] at hα
        exact hα.1
      · intro α₁ hα₁ α₂ hα₂ heq
        simp only [Finset.mem_filter] at hα₁ hα₂
        ext i
        refine Fin.cases (hα₁.2.trans hα₂.2.symm) (fun j ↦ congrFun heq j) i
      · intro β hβ
        refine ⟨Fin.cons 0 β, ?_, by ext j; simp⟩
        simp only [S, Finset.mem_filter, mem_simplexMultiIndexSet_iff, Fin.cons_zero]
        rw [Fin.sum_univ_succ]
        simpa [mem_simplexMultiIndexSet_iff] using hβ
    have hB : {α ∈ S | ¬ α 0 = 0}.card = (simplexMultiIndexSet (n + 1) m).card := by
      refine Finset.card_bij (fun α _ ↦ Function.update α 0 (α 0 - 1)) ?_ ?_ ?_
      · intro α hα
        simp only [S, Finset.mem_filter, mem_simplexMultiIndexSet_iff] at hα ⊢
        have hpos : 1 ≤ α 0 := Nat.one_le_iff_ne_zero.mpr hα.2
        have hsum_upd : ∑ i : Fin (n + 1), Function.update α 0 (α 0 - 1) i + 1 = ∑ i, α i := by
          rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
          simp only [Function.update_self,
            Function.update_of_ne (Fin.succ_ne_zero _)]
          omega
        omega
      · intro α₁ hα₁ α₂ hα₂ heq
        simp only [Finset.mem_filter] at hα₁ hα₂
        have h1 : 1 ≤ α₁ 0 := Nat.one_le_iff_ne_zero.mpr hα₁.2
        have h2 : 1 ≤ α₂ 0 := Nat.one_le_iff_ne_zero.mpr hα₂.2
        ext i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · have h0 := congrFun heq 0; simp only [Function.update_self] at h0; omega
        · simpa [Function.update_of_ne (Fin.succ_ne_zero j)] using congrFun heq j.succ
      · intro β hβ
        refine ⟨Function.update β 0 (β 0 + 1), ?_, by
          ext i; refine Fin.cases ?_ ?_ i <;> simp⟩
        simp only [S, Finset.mem_filter, mem_simplexMultiIndexSet_iff, Function.update_self,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, and_true]
        rw [Fin.sum_univ_succ]
        simp only [Function.update_self, Function.update_of_ne (Fin.succ_ne_zero _)]
        rw [mem_simplexMultiIndexSet_iff, Fin.sum_univ_succ] at hβ
        omega
    rw [← hsplit, hA, hB, card_simplexMultiIndexSet n (m + 1),
      card_simplexMultiIndexSet (n + 1) m]
    have hchoose : Nat.choose ((n + 1) + (m + 1)) (m + 1) =
        Nat.choose (n + m + 1) m + Nat.choose (n + m + 1) (m + 1) := by
      have hidx : (n + 1) + (m + 1) = (n + m + 1) + 1 := by omega
      rw [hidx, Nat.choose_succ_succ]
    have h1 : n + (m + 1) = n + m + 1 := by omega
    have h2 : (n + 1) + m = n + m + 1 := by omega
    rw [h1, h2, hchoose, Nat.add_comm]

/-- For `p ≥ 2`, `lowerMultiIndexSet n p` and `pureEvenMultiIndexSet n p` are disjoint. -/
theorem disjoint_lower_pureEven_of_two_le (n : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    Disjoint (lowerMultiIndexSet n p) (pureEvenMultiIndexSet n p) := by
  rw [Finset.disjoint_left]
  intro α hlow hpure
  simp only [lowerMultiIndexSet, Finset.mem_filter] at hlow
  simp only [pureEvenMultiIndexSet, Finset.mem_image, Finset.mem_univ, true_and] at hpure
  obtain ⟨i, rfl⟩ := hpure
  have hsum : ∑ j : Fin n, (Pi.single i p : Fin n → ℕ) j = p :=
    (Finset.sum_pi_single' i p Finset.univ).trans
      (ite_eq_left_iff.mpr fun h ↦ absurd (Finset.mem_univ i) h)
  omega

/-- For `p ≥ 2`, `pureEvenMultiIndexSet n p` has cardinality `n`. -/
theorem card_pureEvenMultiIndexSet (n : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (pureEvenMultiIndexSet n p).card = n := by
  rw [pureEvenMultiIndexSet, Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro i j hij
  have h := congrFun hij i
  by_cases hne : i = j
  · exact hne
  · simp [Pi.single_eq_same, Pi.single_eq_of_ne hne] at h
    omega

/-- For `p ≥ 2`, `lowerMultiIndexSet n p` has cardinality `Nat.choose (n + p - 1) (p - 1) - 1`. -/
theorem card_lowerMultiIndexSet (n : ℕ) {p : ℕ} (hp : 2 ≤ p) :
    (lowerMultiIndexSet n p).card = Nat.choose (n + p - 1) (p - 1) - 1 := by
  have hins : simplexMultiIndexSet n (p - 1) = insert 0 (lowerMultiIndexSet n p) := by
    ext α
    simp only [mem_simplexMultiIndexSet_iff, Finset.mem_insert, lowerMultiIndexSet,
      Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    refine ⟨fun hle ↦ ?_, ?_⟩
    · by_cases h0 : α = 0
      · exact Or.inl h0
      · right
        refine ⟨fun i ↦ ?_, ?_, hle⟩
        · have hi := le_trans (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)) hle
          omega
        · by_contra hnotpos
          have hsum0 : ∑ i, α i = 0 := by omega
          apply h0; ext i; rw [Finset.sum_eq_zero_iff] at hsum0; exact hsum0 i (Finset.mem_univ i)
    · rintro (rfl | ⟨_, _, hle⟩)
      · simp
      · exact hle
  have hcard := congrArg Finset.card hins
  rw [card_simplexMultiIndexSet,
    Finset.card_insert_of_notMem (by simp [lowerMultiIndexSet])] at hcard
  have hidx : n + (p - 1) = n + p - 1 := by omega
  rw [hidx] at hcard
  omega

/-- Basis cardinality `N_Λ = Nat.choose (n + p - 1) (p - 1) + n - 1` (`\eqref{eq:index_set}`). -/
theorem card_restrictedMultiIndexSet {n p : ℕ} (hn : 1 ≤ n) (hp : 2 ≤ p) :
    (restrictedMultiIndexSet n p).card = Nat.choose (n + p - 1) (p - 1) + n - 1 := by
  rw [restrictedMultiIndexSet,
    Finset.card_union_of_disjoint (disjoint_lower_pureEven_of_two_le n hp),
    card_lowerMultiIndexSet n hp, card_pureEvenMultiIndexSet n hp]
  have hpos : 1 ≤ Nat.choose (n + p - 1) (p - 1) := Nat.choose_pos (by omega)
  omega

end MultiIndex

/-! ### Section 4.2: Parametrized Hamiltonian Systems and Sensitivity Matrices -/

section FlowSplineDefs

/-- Canonical skew-symmetric symplectic structure matrix `J ∈ ℝ^{(2d) × (2d)}`. -/
def symplecticJFin (d : ℕ) : Matrix (Fin (2 * d)) (Fin (2 * d)) ℝ :=
  Matrix.of fun i j ↦
    if i.val + d = j.val then 1 else if j.val + d = i.val then -1 else 0

/-- Parametrized Hamiltonian `H(z; a) = Λ(z)ᵀ a`. -/
def splineHamiltonian {n N : ℕ} (Λ : (Fin n → ℝ) → (Fin N → ℝ))
    (z : Fin n → ℝ) (a : Fin N → ℝ) : ℝ :=
  Λ z ⬝ᵥ a

/-- Coordinate gradient `∇_z H(z; a) ∈ ℝ^n`. -/
noncomputable def splineGradH {n N : ℕ} (Λ : (Fin n → ℝ) → (Fin N → ℝ))
    (z : Fin n → ℝ) (a : Fin N → ℝ) : Fin n → ℝ :=
  fun i ↦ fderiv ℝ (fun w ↦ Λ w ⬝ᵥ a) z (Pi.single i 1)

/-- Autonomous Hamiltonian vector field `J ∇_z H(z; a) ∈ ℝ^n`. -/
noncomputable def splineVectorField {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Λ : (Fin n → ℝ) → (Fin N → ℝ)) (z : Fin n → ℝ) (a : Fin N → ℝ) : Fin n → ℝ :=
  J *ᵥ splineGradH Λ z a

/-- First-derivative Jacobian matrix `Λ^1(z) = ∇_z Λ(z) ∈ ℝ^{n × N}`. -/
noncomputable def basisJac1 {n N : ℕ} (Λ : (Fin n → ℝ) → (Fin N → ℝ))
    (z : Fin n → ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i μ ↦ fderiv ℝ Λ z (Pi.single i 1) μ

/-- Second-derivative sensitivity matrix `Λ^2(z, v) = ∇_z^2 Λ(z)(v, ·) ∈ ℝ^{n × N}`. -/
noncomputable def basisJac2 {n N : ℕ} (Λ : (Fin n → ℝ) → (Fin N → ℝ))
    (z v : Fin n → ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i μ ↦ iteratedFDeriv ℝ 2 Λ z ![v, Pi.single i 1] μ

/-- Third-order sensitivity matrix `Λ^3(z, v, w) = ∇_z^3 Λ(z)(v, v, ·) + ∇_z^2 Λ(z)(w, ·)`. -/
noncomputable def basisJac3 {n N : ℕ} (Λ : (Fin n → ℝ) → (Fin N → ℝ))
    (z v w : Fin n → ℝ) : Matrix (Fin n) (Fin N) ℝ :=
  Matrix.of fun i μ ↦
    iteratedFDeriv ℝ 3 Λ z ![v, v, Pi.single i 1] μ +
      iteratedFDeriv ℝ 2 Λ z ![w, Pi.single i 1] μ

/-- Stacked `(3n) × N` continuity-constraint matrix `C_k = [Λ^1; Λ^2; Λ^3]` (`\eqref{eq:C_k}`). -/
noncomputable def continuityMatrix {n N : ℕ} (Λ : (Fin n → ℝ) → (Fin N → ℝ))
    (z v w : Fin n → ℝ) : Matrix (Fin 3 × Fin n) (Fin N) ℝ :=
  (Matrix.fromRows (basisJac1 Λ z)
    (Matrix.fromRows (basisJac2 Λ z v) (basisJac3 Λ z v w))).submatrix
    (fun p : Fin 3 × Fin n ↦
      match p.1 with
      | 0 => Sum.inl p.2
      | 1 => Sum.inr (Sum.inl p.2)
      | 2 => Sum.inr (Sum.inr p.2))
    id

lemma splineGradH_eq_basisJac1_mulVec {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    {z : Fin n → ℝ} (hΛ : DifferentiableAt ℝ Λ z) (a : Fin N → ℝ) :
    splineGradH Λ z a = basisJac1 Λ z *ᵥ a := by
  ext i
  have hdot : HasFDerivAt (fun w ↦ Λ w ⬝ᵥ a)
      (∑ μ : Fin N, a μ • (ContinuousLinearMap.proj μ).comp (fderiv ℝ Λ z)) z := by
    have heq : (fun w ↦ Λ w ⬝ᵥ a) = fun w ↦ ∑ μ : Fin N, a μ * Λ w μ := by
      ext w; simp [dotProduct, mul_comm]
    rw [heq]
    refine HasFDerivAt.fun_sum fun μ _ ↦ ?_
    have hproj : HasFDerivAt (fun y : Fin N → ℝ ↦ y μ)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) μ) (Λ z) :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) μ).hasFDerivAt
    have hcomp : HasFDerivAt (fun w ↦ Λ w μ)
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ) μ).comp (fderiv ℝ Λ z)) z :=
      hproj.comp z hΛ.hasFDerivAt
    exact hcomp.const_mul (a μ)
  rw [splineGradH, hdot.fderiv, Matrix.mulVec, dotProduct, basisJac1]
  simp only [sum_apply, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
    Matrix.of_apply, smul_eq_mul, mul_comm]

lemma splineVectorField_eq_mulVec {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {Λ : (Fin n → ℝ) → (Fin N → ℝ)} {z : Fin n → ℝ} (hΛ : DifferentiableAt ℝ Λ z)
    (a : Fin N → ℝ) :
    splineVectorField J Λ z a = J *ᵥ (basisJac1 Λ z *ᵥ a) := by
  rw [splineVectorField, splineGradH_eq_basisJac1_mulVec hΛ a]

/-- `C *ᵥ Δa = 0` iff each of the three `n × N` blocks annihilates `Δa`. -/
theorem continuityMatrix_mulVec_eq_zero_iff {n N : ℕ} (Λ : (Fin n → ℝ) → (Fin N → ℝ))
    (z v w : Fin n → ℝ) (Δa : Fin N → ℝ) :
    continuityMatrix Λ z v w *ᵥ Δa = 0 ↔
      basisJac1 Λ z *ᵥ Δa = 0 ∧
      basisJac2 Λ z v *ᵥ Δa = 0 ∧
      basisJac3 Λ z v w *ᵥ Δa = 0 := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_⟩ <;> ext i
    · simpa [continuityMatrix, Matrix.mulVec, dotProduct] using congrFun h (0, i)
    · simpa [continuityMatrix, Matrix.mulVec, dotProduct] using congrFun h (1, i)
    · simpa [continuityMatrix, Matrix.mulVec, dotProduct] using congrFun h (2, i)
  · rintro ⟨h1, h2, h3⟩
    ext ⟨k, i⟩
    fin_cases k
    · simpa [continuityMatrix, Matrix.mulVec, dotProduct] using congrFun h1 i
    · simpa [continuityMatrix, Matrix.mulVec, dotProduct] using congrFun h2 i
    · simpa [continuityMatrix, Matrix.mulVec, dotProduct] using congrFun h3 i

end FlowSplineDefs

/-! ### Section 4.2: Within-Segment Smoothness and Knot Gluing -/

section ContinuityProofs

private noncomputable def flowVel {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Λ : (Fin n → ℝ) → (Fin N → ℝ)) (a : Fin N → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  J *ᵥ (basisJac1 Λ z *ᵥ a)

private noncomputable def flowAcc {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Λ : (Fin n → ℝ) → (Fin N → ℝ)) (a : Fin N → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  J *ᵥ (basisJac2 Λ z (flowVel J Λ a z) *ᵥ a)

private noncomputable def flowJerk {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Λ : (Fin n → ℝ) → (Fin N → ℝ)) (a : Fin N → ℝ) (z : Fin n → ℝ) : Fin n → ℝ :=
  J *ᵥ (basisJac3 Λ z (flowVel J Λ a z) (flowAcc J Λ a z) *ᵥ a)

private lemma flowVel_def {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Λ : (Fin n → ℝ) → (Fin N → ℝ)) (a : Fin N → ℝ) (z : Fin n → ℝ) :
    flowVel J Λ a z = J *ᵥ (basisJac1 Λ z *ᵥ a) := rfl

private lemma flowAcc_def {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Λ : (Fin n → ℝ) → (Fin N → ℝ)) (a : Fin N → ℝ) (z : Fin n → ℝ) :
    flowAcc J Λ a z = J *ᵥ (basisJac2 Λ z (flowVel J Λ a z) *ᵥ a) := rfl

private lemma flowJerk_def {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    (Λ : (Fin n → ℝ) → (Fin N → ℝ)) (a : Fin N → ℝ) (z : Fin n → ℝ) :
    flowJerk J Λ a z = J *ᵥ (basisJac3 Λ z (flowVel J Λ a z) (flowAcc J Λ a z) *ᵥ a) := rfl

private lemma continuous_sum_univ {α β : Type*} [TopologicalSpace α] [AddCommMonoid β]
    [TopologicalSpace β] [ContinuousAdd β] {ι : Type*} (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert i s hi ih =>
    have hadd := (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))
    convert hadd using 1
    ext a
    exact Finset.sum_insert hi

private lemma hasFDerivAt_comp_hasDerivAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {f' : E →L[ℝ] F}
    {z : ℝ → E} {z' : E} {t : ℝ}
    (hf : HasFDerivAt f f' (z t)) (hz : HasDerivAt z z' t) :
    HasDerivAt (fun s ↦ f (z s)) (f' z') t := by
  simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hf.comp t hz.hasFDerivAt).hasDerivAt

private lemma hasDerivAt_basisJac1_entry {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) {z z' : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hz : HasDerivAt z (z' t) t) (i : Fin n) (μ : Fin N) :
    HasDerivAt (fun s ↦ basisJac1 Λ (z s) i μ) (basisJac2 Λ (z t) (z' t) i μ) t := by
  have hdf1 : DifferentiableAt ℝ (iteratedFDeriv ℝ 1 Λ) (z t) :=
    ((hΛ.iteratedFDeriv_right (m := 2) (i := 1) (by norm_num)).differentiable
      (by norm_num)).differentiableAt
  have hcomp := hasFDerivAt_comp_hasDerivAt hdf1.hasFDerivAt hz
  let L : ContinuousMultilinearMap ℝ (fun _ : Fin 1 ↦ Fin n → ℝ) (Fin N → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj μ).comp
      (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 1 ↦ Fin n → ℝ) (Fin N → ℝ) ![Pi.single i 1])
  have heval := hasFDerivAt_comp_hasDerivAt L.hasFDerivAt hcomp
  have hfn : (fun s ↦ L (iteratedFDeriv ℝ 1 Λ (z s))) = fun s ↦ basisJac1 Λ (z s) i μ := by
    ext s
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousMultilinearMap.apply_apply, iteratedFDeriv_one_apply, Matrix.cons_val_zero,
      basisJac1, Matrix.of_apply]
  have hid : L (fderiv ℝ (iteratedFDeriv ℝ 1 Λ) (z t) (z' t)) =
      basisJac2 Λ (z t) (z' t) i μ := by
    have h1 := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := Λ) (n := 1) (x := z t)
      ![z' t, Pi.single i 1]
    have htail : Fin.tail ![z' t, Pi.single i 1] = ![Pi.single i 1] := by
      ext k; fin_cases k; rfl
    rw [Matrix.cons_val_zero, htail] at h1
    simp only [L, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
      ContinuousMultilinearMap.apply_apply, ← h1, basisJac2, Matrix.of_apply]
  rw [hfn, hid] at heval
  exact heval

private lemma hasDerivAt_basisJac2_entry {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) {z z' z'' : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hz : HasDerivAt z (z' t) t) (hz' : HasDerivAt z' (z'' t) t) (i : Fin n) (μ : Fin N) :
    HasDerivAt (fun s ↦ basisJac2 Λ (z s) (z' s) i μ)
      (basisJac3 Λ (z t) (z' t) (z'' t) i μ) t := by
  have hdf2 : DifferentiableAt ℝ (iteratedFDeriv ℝ 2 Λ) (z t) :=
    ((hΛ.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).differentiable
      (by norm_num)).differentiableAt
  have hcomp2 := hasFDerivAt_comp_hasDerivAt hdf2.hasFDerivAt hz
  have hbound : ∀ (M : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) (Fin N → ℝ))
      (u : Fin n → ℝ), ‖M ![u, Pi.single i 1] μ‖ ≤ ‖M‖ * ‖(Pi.single i 1 : Fin n → ℝ)‖ * ‖u‖ := by
    intro M u
    calc ‖M ![u, Pi.single i 1] μ‖
        ≤ ‖M ![u, Pi.single i 1]‖ := norm_le_pi_norm _ μ
      _ ≤ ‖M‖ * ∏ k : Fin 2, ‖![u, Pi.single i 1] k‖ := M.le_opNorm _
      _ = ‖M‖ * ‖(Pi.single i 1 : Fin n → ℝ)‖ * ‖u‖ := by simp [Fin.prod_univ_two]; ring
  let evalLin : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) (Fin N → ℝ) →ₗ[ℝ]
      ((Fin n → ℝ) →L[ℝ] ℝ) :=
    { toFun := fun M ↦
        LinearMap.mkContinuous
          { toFun := fun u ↦ M ![u, Pi.single i 1] μ
            map_add' := fun u₁ u₂ ↦ by
              have h := M.map_update_add ![u₁, Pi.single i 1] 0 u₁ u₂
              have h0 : Function.update ![u₁, Pi.single i 1] 0 (u₁ + u₂) =
                  ![u₁ + u₂, Pi.single i 1] := by ext k; fin_cases k <;> rfl
              have h1 : Function.update ![u₁, Pi.single i 1] 0 u₁ =
                  ![u₁, Pi.single i 1] := by ext k; fin_cases k <;> rfl
              have h2 : Function.update ![u₁, Pi.single i 1] 0 u₂ =
                  ![u₂, Pi.single i 1] := by ext k; fin_cases k <;> rfl
              rw [h0, h1, h2] at h; exact congrFun h μ
            map_smul' := fun c u ↦ by
              have h := M.map_update_smul ![u, Pi.single i 1] 0 c u
              have h0 : Function.update ![u, Pi.single i 1] 0 (c • u) =
                  ![c • u, Pi.single i 1] := by ext k; fin_cases k <;> rfl
              have h1 : Function.update ![u, Pi.single i 1] 0 u =
                  ![u, Pi.single i 1] := by ext k; fin_cases k <;> rfl
              rw [h0, h1] at h; exact congrFun h μ }
          (‖M‖ * ‖(Pi.single i 1 : Fin n → ℝ)‖) (hbound M)
      map_add' := fun M₁ M₂ ↦ by ext u; simp
      map_smul' := fun c M ↦ by ext u; simp }
  let evalBilin : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ) (Fin N → ℝ) →L[ℝ]
      ((Fin n → ℝ) →L[ℝ] ℝ) :=
    evalLin.mkContinuous ‖(Pi.single i 1 : Fin n → ℝ)‖ fun M ↦ by
      rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      intro u
      calc ‖evalLin M u‖
          ≤ ‖M‖ * ‖(Pi.single i 1 : Fin n → ℝ)‖ * ‖u‖ := hbound M u
        _ = ‖(Pi.single i 1 : Fin n → ℝ)‖ * ‖M‖ * ‖u‖ := by ring
  have hbilin := (hasFDerivAt_comp_hasDerivAt evalBilin.hasFDerivAt hcomp2).clm_apply hz'
  have hid : evalBilin (fderiv ℝ (iteratedFDeriv ℝ 2 Λ) (z t) (z' t)) (z' t) +
      evalBilin (iteratedFDeriv ℝ 2 Λ (z t)) (z'' t) =
      basisJac3 Λ (z t) (z' t) (z'' t) i μ := by
    have h1 := iteratedFDeriv_succ_apply_left (𝕜 := ℝ) (f := Λ) (n := 2) (x := z t)
      ![z' t, z' t, Pi.single i 1]
    have htail : Fin.tail ![z' t, z' t, Pi.single i 1] = ![z' t, Pi.single i 1] := by
      ext k; fin_cases k <;> rfl
    rw [Matrix.cons_val_zero, htail] at h1
    simp only [evalBilin, evalLin, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.mkContinuous_apply, basisJac3, Matrix.of_apply, ← h1]
  have hfn : (fun s ↦ evalBilin (iteratedFDeriv ℝ 2 Λ (z s)) (z' s)) =
      fun s ↦ basisJac2 Λ (z s) (z' s) i μ := by
    ext s; simp [evalBilin, evalLin, basisJac2]
  rw [hfn, hid] at hbilin
  exact hbilin

private lemma hasDerivAt_mulVec_const {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {M M' : ℝ → Matrix (Fin n) (Fin N) ℝ} (a : Fin N → ℝ) {t : ℝ}
    (hM : ∀ i μ, HasDerivAt (fun s ↦ M s i μ) (M' t i μ) t) :
    HasDerivAt (fun s ↦ J *ᵥ (M s *ᵥ a)) (J *ᵥ (M' t *ᵥ a)) t := by
  rw [hasDerivAt_pi]
  intro r
  have hrow : (fun s ↦ (J *ᵥ (M s *ᵥ a)) r) =
      fun s ↦ ∑ i : Fin n, ∑ μ : Fin N, (J r i * a μ) * M s i μ := by
    ext s; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hrow]
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
    HasDerivAt.fun_sum (u := Finset.univ) fun μ _ ↦ (hM i μ).const_mul (J r i * a μ)
  convert hsum using 1
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring

private lemma continuous_basisJac1 {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) : Continuous (basisJac1 Λ) := by
  refine continuous_pi fun i ↦ continuous_pi fun μ ↦ ?_
  simp only [basisJac1, Matrix.of_apply]
  have hf1 : Continuous (fderiv ℝ Λ) := (hΛ.fderiv_right (m := 2) (by norm_num)).continuous
  have heval : Continuous (fun w ↦ fderiv ℝ Λ w (Pi.single i 1)) :=
    (ContinuousLinearMap.apply ℝ (Fin N → ℝ) (Pi.single i 1)).continuous.comp hf1
  exact (continuous_apply μ).comp heval

private lemma continuous_multilinear2_entry {n N : ℕ} (i : Fin n) (μ : Fin N) :
    Continuous (fun q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ)
      (Fin N → ℝ) × (Fin n → ℝ) ↦ q.1 ![q.2, Pi.single i 1] μ) := by
  have hbilin : IsBoundedBilinearMap ℝ
      (fun q : ContinuousMultilinearMap ℝ (fun _ : Fin 2 ↦ Fin n → ℝ)
        (Fin N → ℝ) × (Fin n → ℝ) ↦ q.1 ![q.2, Pi.single i 1] μ) :=
    { add_left := fun M₁ M₂ u ↦ by simp
      smul_left := fun c M u ↦ by simp
      add_right := fun M u₁ u₂ ↦ by
        have h := M.map_update_add ![u₁, Pi.single i 1] 0 u₁ u₂
        have h0 : Function.update ![u₁, Pi.single i 1] 0 (u₁ + u₂) =
            ![u₁ + u₂, Pi.single i 1] := by ext k; fin_cases k <;> rfl
        have h1 : Function.update ![u₁, Pi.single i 1] 0 u₁ =
            ![u₁, Pi.single i 1] := by ext k; fin_cases k <;> rfl
        have h2 : Function.update ![u₁, Pi.single i 1] 0 u₂ =
            ![u₂, Pi.single i 1] := by ext k; fin_cases k <;> rfl
        rw [h0, h1, h2] at h; exact congrFun h μ
      smul_right := fun c M u ↦ by
        have h := M.map_update_smul ![u, Pi.single i 1] 0 c u
        have h0 : Function.update ![u, Pi.single i 1] 0 (c • u) =
            ![c • u, Pi.single i 1] := by ext k; fin_cases k <;> rfl
        have h1 : Function.update ![u, Pi.single i 1] 0 u =
            ![u, Pi.single i 1] := by ext k; fin_cases k <;> rfl
        rw [h0, h1] at h; exact congrFun h μ
      bound := ⟨‖(Pi.single i 1 : Fin n → ℝ)‖ + 1, by positivity, fun M u ↦ by
        calc ‖M ![u, Pi.single i 1] μ‖
            ≤ ‖M ![u, Pi.single i 1]‖ := norm_le_pi_norm _ μ
          _ ≤ ‖M‖ * ∏ k : Fin 2, ‖![u, Pi.single i 1] k‖ := M.le_opNorm _
          _ = ‖(Pi.single i 1 : Fin n → ℝ)‖ * ‖M‖ * ‖u‖ := by simp [Fin.prod_univ_two]; ring
          _ ≤ (‖(Pi.single i 1 : Fin n → ℝ)‖ + 1) * ‖M‖ * ‖u‖ := by
              nlinarith [norm_nonneg M, norm_nonneg u]⟩ }
  exact hbilin.continuous

private lemma continuous_basisJac2 {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦ basisJac2 Λ p.1 p.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun μ ↦ ?_
  simp only [basisJac2, Matrix.of_apply]
  have hf2 : Continuous (iteratedFDeriv ℝ 2 Λ) :=
    (hΛ.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).continuous
  exact (continuous_multilinear2_entry i μ).comp (hf2.prodMap continuous_id)

private lemma continuous_basisJac3 {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) :
    Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      basisJac3 Λ p.1 p.2.1 p.2.2) := by
  refine continuous_pi fun i ↦ continuous_pi fun μ ↦ ?_
  simp only [basisJac3, Matrix.of_apply]
  have hf3 : Continuous (iteratedFDeriv ℝ 3 Λ) :=
    (hΛ.iteratedFDeriv_right (m := 0) (i := 3) (by norm_num)).continuous
  have hf2 : Continuous (iteratedFDeriv ℝ 2 Λ) :=
    (hΛ.iteratedFDeriv_right (m := 1) (i := 2) (by norm_num)).continuous
  have h3 : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      iteratedFDeriv ℝ 3 Λ p.1 ![p.2.1, p.2.1, Pi.single i 1] μ) := by
    have h2m : Continuous (fun q : ContinuousMultilinearMap ℝ (fun _ : Fin 3 ↦ Fin n → ℝ)
        (Fin N → ℝ) × (Fin n → ℝ) ↦ q.1 ![q.2, q.2, Pi.single i 1] μ) := by
      rw [Metric.continuous_iff]
      rintro ⟨M₀, u₀⟩ ε hε
      let w : Fin n → ℝ := Pi.single i 1
      let C : ℝ := ‖w‖ * (‖u₀‖ + 1) ^ 2 + ‖M₀‖ * ‖w‖ * (2 * ‖u₀‖ + 1) + 1
      have hC : 0 < C := by positivity
      refine ⟨min 1 (ε / C), lt_min zero_lt_one (div_pos hε hC), ?_⟩
      rintro ⟨M, u⟩ hdist
      rw [Prod.dist_eq, max_lt_iff, dist_eq_norm, dist_eq_norm] at hdist
      have hu_le : ‖u‖ ≤ ‖u₀‖ + 1 := by
        have h1 : ‖u - u₀‖ < 1 := lt_of_lt_of_le hdist.2 (min_le_left _ _)
        have h2 := norm_sub_norm_le u u₀
        linarith
      have hsplit : M ![u, u, w] μ - M₀ ![u₀, u₀, w] μ =
          (M - M₀) ![u, u, w] μ + M₀ ![u - u₀, u, w] μ + M₀ ![u₀, u - u₀, w] μ := by
        have ha1 : M₀ ![u, u, w] = M₀ ![u - u₀, u, w] + M₀ ![u₀, u, w] := by
          have h := M₀.map_update_add ![u, u, w] 0 (u - u₀) u₀
          have h0 : Function.update ![u, u, w] 0 ((u - u₀) + u₀) = ![u, u, w] := by
            ext k; fin_cases k <;> simp
          have h1 : Function.update ![u, u, w] 0 (u - u₀) = ![u - u₀, u, w] := by
            ext k; fin_cases k <;> rfl
          have h2 : Function.update ![u, u, w] 0 u₀ = ![u₀, u, w] := by
            ext k; fin_cases k <;> rfl
          rw [h0, h1, h2] at h; exact h
        have ha2 : M₀ ![u₀, u, w] = M₀ ![u₀, u - u₀, w] + M₀ ![u₀, u₀, w] := by
          have h := M₀.map_update_add ![u₀, u, w] 1 (u - u₀) u₀
          have h0 : Function.update ![u₀, u, w] 1 ((u - u₀) + u₀) = ![u₀, u, w] := by
            ext k; fin_cases k <;> simp
          have h1 : Function.update ![u₀, u, w] 1 (u - u₀) = ![u₀, u - u₀, w] := by
            ext k; fin_cases k <;> rfl
          have h2 : Function.update ![u₀, u, w] 1 u₀ = ![u₀, u₀, w] := by
            ext k; fin_cases k <;> rfl
          rw [h0, h1, h2] at h; exact h
        have hsub : (M - M₀) ![u, u, w] μ = M ![u, u, w] μ - M₀ ![u, u, w] μ := rfl
        simp only [hsub, congrFun ha1 μ, congrFun ha2 μ, Pi.add_apply]; ring
      have hb1 : ‖(M - M₀) ![u, u, w] μ‖ ≤ ‖M - M₀‖ * (‖w‖ * (‖u₀‖ + 1) ^ 2) := by
        have hprod : ∏ k : Fin 3, ‖![u, u, w] k‖ ≤ ‖w‖ * (‖u₀‖ + 1) ^ 2 := by
          simp only [Fin.prod_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val_two]
          have h2 : Matrix.vecHead (Matrix.vecTail ![u, w]) = w := rfl
          rw [h2, ← sq, mul_comm (‖u‖ ^ 2) ‖w‖]
          gcongr
        calc ‖(M - M₀) ![u, u, w] μ‖
            ≤ ‖(M - M₀) ![u, u, w]‖ := norm_le_pi_norm _ μ
          _ ≤ ‖M - M₀‖ * ∏ k : Fin 3, ‖![u, u, w] k‖ := (M - M₀).le_opNorm _
          _ ≤ ‖M - M₀‖ * (‖w‖ * (‖u₀‖ + 1) ^ 2) :=
              mul_le_mul_of_nonneg_left hprod (norm_nonneg _)
      have hb2 : ‖M₀ ![u - u₀, u, w] μ‖ ≤ ‖u - u₀‖ * (‖M₀‖ * ‖w‖ * (‖u₀‖ + 1)) := by
        calc ‖M₀ ![u - u₀, u, w] μ‖
            ≤ ‖M₀ ![u - u₀, u, w]‖ := norm_le_pi_norm _ μ
          _ ≤ ‖M₀‖ * ∏ k : Fin 3, ‖![u - u₀, u, w] k‖ := M₀.le_opNorm _
          _ = ‖u - u₀‖ * (‖M₀‖ * ‖w‖ * ‖u‖) := by simp [Fin.prod_univ_three]; ring
          _ ≤ ‖u - u₀‖ * (‖M₀‖ * ‖w‖ * (‖u₀‖ + 1)) := by gcongr
      have hb3 : ‖M₀ ![u₀, u - u₀, w] μ‖ ≤ ‖u - u₀‖ * (‖M₀‖ * ‖w‖ * ‖u₀‖) := by
        calc ‖M₀ ![u₀, u - u₀, w] μ‖
            ≤ ‖M₀ ![u₀, u - u₀, w]‖ := norm_le_pi_norm _ μ
          _ ≤ ‖M₀‖ * ∏ k : Fin 3, ‖![u₀, u - u₀, w] k‖ := M₀.le_opNorm _
          _ = ‖u - u₀‖ * (‖M₀‖ * ‖w‖ * ‖u₀‖) := by simp [Fin.prod_univ_three]; ring
      rw [Real.dist_eq, hsplit]
      have htri : ‖(M - M₀) ![u, u, w] μ + M₀ ![u - u₀, u, w] μ + M₀ ![u₀, u - u₀, w] μ‖ ≤
          ‖(M - M₀) ![u, u, w] μ‖ + ‖M₀ ![u - u₀, u, w] μ‖ + ‖M₀ ![u₀, u - u₀, w] μ‖ := by
        linarith [norm_add_le ((M - M₀) ![u, u, w] μ + M₀ ![u - u₀, u, w] μ)
          (M₀ ![u₀, u - u₀, w] μ),
          norm_add_le ((M - M₀) ![u, u, w] μ) (M₀ ![u - u₀, u, w] μ)]
      have hδ : max ‖M - M₀‖ ‖u - u₀‖ < ε / C :=
        max_lt (lt_of_lt_of_le hdist.1 (min_le_right _ _))
          (lt_of_lt_of_le hdist.2 (min_le_right _ _))
      have hlin : ‖(M - M₀) ![u, u, w] μ‖ + ‖M₀ ![u - u₀, u, w] μ‖ +
          ‖M₀ ![u₀, u - u₀, w] μ‖ ≤ max ‖M - M₀‖ ‖u - u₀‖ * C := by
        have hm1 : ‖M - M₀‖ ≤ max ‖M - M₀‖ ‖u - u₀‖ := le_max_left _ _
        have hm2 : ‖u - u₀‖ ≤ max ‖M - M₀‖ ‖u - u₀‖ := le_max_right _ _
        have hpos1 : 0 ≤ ‖w‖ * (‖u₀‖ + 1) ^ 2 := by positivity
        have hpos2 : 0 ≤ ‖M₀‖ * ‖w‖ * (‖u₀‖ + 1) := by positivity
        have hpos3 : 0 ≤ ‖M₀‖ * ‖w‖ * ‖u₀‖ := by positivity
        have : max ‖M - M₀‖ ‖u - u₀‖ * C =
            max ‖M - M₀‖ ‖u - u₀‖ * (‖w‖ * (‖u₀‖ + 1) ^ 2) +
            max ‖M - M₀‖ ‖u - u₀‖ * (‖M₀‖ * ‖w‖ * (‖u₀‖ + 1)) +
            max ‖M - M₀‖ ‖u - u₀‖ * (‖M₀‖ * ‖w‖ * ‖u₀‖) +
            max ‖M - M₀‖ ‖u - u₀‖ * 1 := by simp only [C]; ring
        nlinarith [(norm_nonneg (M - M₀)).trans hm1]
      calc ‖(M - M₀) ![u, u, w] μ + M₀ ![u - u₀, u, w] μ + M₀ ![u₀, u - u₀, w] μ‖
          ≤ max ‖M - M₀‖ ‖u - u₀‖ * C := htri.trans hlin
        _ < (ε / C) * C := mul_lt_mul_of_pos_right hδ hC
        _ = ε := div_mul_cancel₀ ε (ne_of_gt hC)
    exact h2m.comp ((hf3.comp continuous_fst).prodMk (continuous_fst.comp continuous_snd))
  have h2 : Continuous (fun p : (Fin n → ℝ) × (Fin n → ℝ) × (Fin n → ℝ) ↦
      iteratedFDeriv ℝ 2 Λ p.1 ![p.2.2, Pi.single i 1] μ) :=
    (continuous_multilinear2_entry i μ).comp
      ((hf2.comp continuous_fst).prodMk (continuous_snd.comp continuous_snd))
  exact h3.add h2

private lemma continuous_mulVec_const {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ) (a : Fin N → ℝ) :
    Continuous (fun M : Matrix (Fin n) (Fin N) ℝ ↦ J *ᵥ (M *ᵥ a)) := by
  refine continuous_pi fun r ↦ ?_
  have hrow : (fun M : Matrix (Fin n) (Fin N) ℝ ↦ (J *ᵥ (M *ᵥ a)) r) =
      fun M ↦ ∑ i : Fin n, ∑ μ : Fin N, (J r i * a μ) * M i μ := by
    ext M; simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun μ _ ↦ by ring
  rw [hrow]
  exact continuous_sum_univ _ _ fun i _ ↦ continuous_sum_univ _ _ fun μ _ ↦
    continuous_const.mul ((continuous_apply μ).comp (continuous_apply i))

private lemma continuous_flowVel {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {Λ : (Fin n → ℝ) → (Fin N → ℝ)} (hΛ : ContDiff ℝ 3 Λ) (a : Fin N → ℝ) :
    Continuous (flowVel J Λ a) :=
  (continuous_mulVec_const J a).comp (continuous_basisJac1 hΛ)

private lemma continuous_flowAcc {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {Λ : (Fin n → ℝ) → (Fin N → ℝ)} (hΛ : ContDiff ℝ 3 Λ) (a : Fin N → ℝ) :
    Continuous (flowAcc J Λ a) :=
  (continuous_mulVec_const J a).comp
    ((continuous_basisJac2 hΛ).comp (continuous_id.prodMk (continuous_flowVel J hΛ a)))

private lemma continuous_flowJerk {n N : ℕ} (J : Matrix (Fin n) (Fin n) ℝ)
    {Λ : (Fin n → ℝ) → (Fin N → ℝ)} (hΛ : ContDiff ℝ 3 Λ) (a : Fin N → ℝ) :
    Continuous (flowJerk J Λ a) :=
  (continuous_mulVec_const J a).comp
    ((continuous_basisJac3 hΛ).comp
      (continuous_id.prodMk ((continuous_flowVel J hΛ a).prodMk (continuous_flowAcc J hΛ a))))

attribute [local irreducible] basisJac1 basisJac2 basisJac3 flowVel flowAcc flowJerk

private lemma contDiffOn_three_of_uniqueDiffOn {n : ℕ} {s : Set ℝ} (hs : UniqueDiffOn ℝ s)
    (z z₁ z₂ z₃ : ℝ → (Fin n → ℝ))
    (hz₁ : ∀ t ∈ s, HasDerivWithinAt z (z₁ t) s t)
    (hz₂ : ∀ t ∈ s, HasDerivWithinAt z₁ (z₂ t) s t)
    (hz₃ : ∀ t ∈ s, HasDerivWithinAt z₂ (z₃ t) s t)
    (hz₃_cont : ContinuousOn z₃ s) :
    ContDiffOn ℝ 3 z s := by
  have hc0 : ContDiffOn ℝ 0 z₃ s := contDiffOn_zero.mpr hz₃_cont
  have hc1 : ContDiffOn ℝ 1 z₂ s := by
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_derivWithin hs]
    exact ⟨fun t ht ↦ (hz₃ t ht).differentiableWithinAt, by simp,
      hc0.congr fun t ht ↦ (hz₃ t ht).derivWithin (hs t ht)⟩
  have hc2 : ContDiffOn ℝ 2 z₁ s := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_derivWithin hs]
    exact ⟨fun t ht ↦ (hz₂ t ht).differentiableWithinAt, by simp,
      hc1.congr fun t ht ↦ (hz₂ t ht).derivWithin (hs t ht)⟩
  rw [show (3 : WithTop ℕ∞) = 2 + 1 from rfl, contDiffOn_succ_iff_derivWithin hs]
  exact ⟨fun t ht ↦ (hz₁ t ht).differentiableWithinAt, by simp,
    hc2.congr fun t ht ↦ (hz₁ t ht).derivWithin (hs t ht)⟩

private lemma hasDerivAt_flowVel {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) (J : Matrix (Fin n) (Fin n) ℝ) (a : Fin N → ℝ)
    {z : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hz₁ : HasDerivAt z (flowVel J Λ a (z t)) t) :
    HasDerivAt (fun r ↦ flowVel J Λ a (z r)) (flowAcc J Λ a (z t)) t := by
  simp_rw [flowVel_def]
  rw [flowAcc_def]
  exact hasDerivAt_mulVec_const J
    (M := fun r ↦ basisJac1 Λ (z r))
    (M' := fun r ↦ basisJac2 Λ (z r) (flowVel J Λ a (z r))) a fun i μ ↦
    hasDerivAt_basisJac1_entry hΛ (z' := fun r ↦ flowVel J Λ a (z r)) hz₁ i μ

private lemma hasDerivAt_flowAcc {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) (J : Matrix (Fin n) (Fin n) ℝ) (a : Fin N → ℝ)
    {z : ℝ → (Fin n → ℝ)} {t : ℝ}
    (hz₁ : HasDerivAt z (flowVel J Λ a (z t)) t)
    (hz₂ : HasDerivAt (fun r ↦ flowVel J Λ a (z r)) (flowAcc J Λ a (z t)) t) :
    HasDerivAt (fun r ↦ flowAcc J Λ a (z r)) (flowJerk J Λ a (z t)) t := by
  simp_rw [flowAcc_def]
  rw [flowJerk_def]
  exact hasDerivAt_mulVec_const J
    (M := fun r ↦ basisJac2 Λ (z r) (flowVel J Λ a (z r)))
    (M' := fun r ↦ basisJac3 Λ (z r) (flowVel J Λ a (z r)) (flowAcc J Λ a (z r))) a fun i μ ↦
    hasDerivAt_basisJac2_entry hΛ
      (z' := fun r ↦ flowVel J Λ a (z r))
      (z'' := fun r ↦ flowAcc J Λ a (z r)) hz₁ hz₂ i μ

private lemma segment_flow_chain {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) (J : Matrix (Fin n) (Fin n) ℝ) (a : Fin N → ℝ)
    {s : Set ℝ} {z : ℝ → (Fin n → ℝ)}
    (hz : ∀ t ∈ s, HasDerivAt z (splineVectorField J Λ (z t) a) t) :
    (∀ t ∈ s, HasDerivAt z (flowVel J Λ a (z t)) t) ∧
    (∀ t ∈ s, HasDerivAt (fun r ↦ flowVel J Λ a (z r)) (flowAcc J Λ a (z t)) t) ∧
    (∀ t ∈ s, HasDerivAt (fun r ↦ flowAcc J Λ a (z r)) (flowJerk J Λ a (z t)) t) ∧
    ContinuousOn (fun r ↦ flowJerk J Λ a (z r)) s := by
  have hΛdiff : ∀ w, DifferentiableAt ℝ Λ w := fun w ↦
    (hΛ.differentiable (by norm_num)).differentiableAt
  have hz₁ : ∀ t ∈ s, HasDerivAt z (flowVel J Λ a (z t)) t := by
    intro t ht
    rw [flowVel_def, ← splineVectorField_eq_mulVec J (hΛdiff (z t)) a]
    exact hz t ht
  have hz₂ : ∀ t ∈ s, HasDerivAt (fun r ↦ flowVel J Λ a (z r)) (flowAcc J Λ a (z t)) t :=
    fun t ht ↦ hasDerivAt_flowVel hΛ J a (hz₁ t ht)
  have hz₃ : ∀ t ∈ s, HasDerivAt (fun r ↦ flowAcc J Λ a (z r)) (flowJerk J Λ a (z t)) t :=
    fun t ht ↦ hasDerivAt_flowAcc hΛ J a (hz₁ t ht) (hz₂ t ht)
  have hz_cont : ContinuousOn z s := fun t ht ↦ (hz₁ t ht).continuousAt.continuousWithinAt
  exact ⟨hz₁, hz₂, hz₃, (continuous_flowJerk J hΛ a).comp_continuousOn hz_cont⟩

/-- Within any open segment `(t₀, t₁)`, a solution of `ż = J ∇_z H(z; a)` is `C^3` with the
exact first, second, and third time derivatives from Theorem 4.1. -/
theorem segment_contDiffOn_and_derivs {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) (J : Matrix (Fin n) (Fin n) ℝ) (a : Fin N → ℝ)
    {t₀ t₁ : ℝ} {z : ℝ → (Fin n → ℝ)}
    (hz : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt z (splineVectorField J Λ (z t) a) t) :
    ContDiffOn ℝ 3 z (Set.Ioo t₀ t₁) ∧
    (∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt z (J *ᵥ (basisJac1 Λ (z t) *ᵥ a)) t) ∧
    (∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt (deriv z) (J *ᵥ (basisJac2 Λ (z t) (deriv z t) *ᵥ a)) t) ∧
    (∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt (deriv (deriv z))
        (J *ᵥ (basisJac3 Λ (z t) (deriv z t) (deriv (deriv z) t) *ᵥ a)) t) := by
  obtain ⟨hz₁, hz₂, hz₃, hz₃_cont⟩ := segment_flow_chain hΛ J a hz
  have hz₁' : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt z (J *ᵥ (basisJac1 Λ (z t) *ᵥ a)) t := fun t ht ↦ by
    simpa only [flowVel_def] using hz₁ t ht
  have hz₂_deriv : ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt (deriv z) (J *ᵥ (basisJac2 Λ (z t) (deriv z t) *ᵥ a)) t := by
    intro t ht
    have heq : Set.EqOn (deriv z) (fun s ↦ flowVel J Λ a (z s)) (Set.Ioo t₀ t₁) :=
      fun s hs ↦ (hz₁ s hs).deriv
    have h := (hz₂ t ht).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))
    rw [flowAcc_def, ← (hz₁ t ht).deriv] at h
    exact h
  have hz₃_deriv : ∀ t ∈ Set.Ioo t₀ t₁,
      HasDerivAt (deriv (deriv z))
        (J *ᵥ (basisJac3 Λ (z t) (deriv z t) (deriv (deriv z) t) *ᵥ a)) t := by
    intro t ht
    have heq : Set.EqOn (deriv (deriv z)) (fun s ↦ flowAcc J Λ a (z s)) (Set.Ioo t₀ t₁) := by
      intro s hs
      dsimp only
      rw [(hz₂_deriv s hs).deriv, flowAcc_def, ← (hz₁ s hs).deriv]
    have h := (hz₃ t ht).congr_of_eventuallyEq (heq.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht))
    rw [flowJerk_def, flowAcc_def, ← (hz₁ t ht).deriv] at h
    have hd2 : J *ᵥ (basisJac2 Λ (z t) (deriv z t) *ᵥ a) = deriv (deriv z) t :=
      (hz₂_deriv t ht).deriv.symm
    rwa [hd2] at h
  refine ⟨contDiffOn_three_of_uniqueDiffOn isOpen_Ioo.uniqueDiffOn _ _ _ _
    (fun t ht ↦ (hz₁ t ht).hasDerivWithinAt)
    (fun t ht ↦ (hz₂ t ht).hasDerivWithinAt)
    (fun t ht ↦ (hz₃ t ht).hasDerivWithinAt) hz₃_cont, hz₁', hz₂_deriv, hz₃_deriv⟩

/-- Right-hand Mean Value Theorem extension from `(c, b)` to `c`. -/
private lemma hasDerivWithinAt_Ici_of_Ioo {n : ℕ} {b c : ℝ} (hcb : c < b)
    {f g₂ : ℝ → (Fin n → ℝ)} {f' : Fin n → ℝ}
    (hfc : ContinuousWithinAt f (Set.Ici c) c)
    (hg₂ : ∀ t ∈ Set.Ioo c b, HasDerivAt f (g₂ t) t)
    (hlim₂ : Filter.Tendsto g₂ (nhdsWithin c (Set.Ioi c)) (nhds f')) :
    HasDerivWithinAt f f' (Set.Ici c) c := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Ici_sdiff_left, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim₂ ε hε
  refine ⟨min δ₂ (b - c), lt_min hδ₂ (sub_pos.mpr hcb), fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have hct : c < t := ht
  have htb : t < b := by linarith [hdist.2, min_le_right δ₂ (b - c)]
  rw [dist_pi_lt_iff hε]
  intro i
  have hcont_i : ContinuousOn (fun x ↦ f x i) (Set.Icc c t) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.1 with rfl | hcx
    · exact (continuous_apply i).continuousAt.comp_continuousWithinAt
        (hfc.mono Set.Icc_subset_Ici_self)
    · exact ((continuous_apply i).continuousAt.comp
        (hg₂ x ⟨hcx, lt_of_le_of_lt hx.2 htb⟩).continuousAt).continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ f x i) (fun x ↦ g₂ x i)
    hct hcont_i fun x hx ↦ (hasDerivAt_pi.mp (hg₂ x ⟨hx.1, lt_trans hx.2 htb⟩)) i
  have hsl_eq : slope f c t i = g₂ ξ i := by
    simp only [div_eq_inv_mul] at hslope ⊢
    exact hslope.symm
  rw [hsl_eq]
  have hdistξ : dist (g₂ ξ) f' < ε := by
    refine h₂ hξ.1 ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hξ.1], by linarith [hξ.2, hdist.2, min_le_left δ₂ (b - c)]⟩
  exact (dist_pi_lt_iff hε).mp hdistξ i

/-- Left-hand Mean Value Theorem extension from `(a, c)` to `c`. -/
private lemma hasDerivWithinAt_Iic_of_Ioo {n : ℕ} {a c : ℝ} (hac : a < c)
    {f g₁ : ℝ → (Fin n → ℝ)} {f' : Fin n → ℝ}
    (hfc : ContinuousWithinAt f (Set.Iic c) c)
    (hg₁ : ∀ t ∈ Set.Ioo a c, HasDerivAt f (g₁ t) t)
    (hlim₁ : Filter.Tendsto g₁ (nhdsWithin c (Set.Iio c)) (nhds f')) :
    HasDerivWithinAt f f' (Set.Iic c) c := by
  rw [hasDerivWithinAt_iff_tendsto_slope, Set.Iic_sdiff_right, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.tendsto_nhdsWithin_nhds.mp hlim₁ ε hε
  refine ⟨min δ₁ (c - a), lt_min hδ₁ (sub_pos.mpr hac), fun t ht hdist ↦ ?_⟩
  rw [Real.dist_eq, abs_lt] at hdist
  have htc : t < c := ht
  have hat : a < t := by linarith [hdist.1, min_le_right δ₁ (c - a)]
  rw [dist_pi_lt_iff hε]
  intro i
  have hcont_i : ContinuousOn (fun x ↦ f x i) (Set.Icc t c) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx.2 with rfl | hxc
    · exact (continuous_apply i).continuousAt.comp_continuousWithinAt
        (hfc.mono Set.Icc_subset_Iic_self)
    · exact ((continuous_apply i).continuousAt.comp
        (hg₁ x ⟨lt_of_lt_of_le hat hx.1, hxc⟩).continuousAt).continuousWithinAt
  obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (fun x ↦ f x i) (fun x ↦ g₁ x i)
    htc hcont_i fun x hx ↦ (hasDerivAt_pi.mp (hg₁ x ⟨lt_trans hat hx.1, hx.2⟩)) i
  have hsl_eq : slope f c t i = g₁ ξ i := by
    rw [slope_comm]
    simp only [div_eq_inv_mul] at hslope ⊢
    exact hslope.symm
  rw [hsl_eq]
  have hdistξ : dist (g₁ ξ) f' < ε := by
    refine h₁ hξ.2 ?_
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [hξ.1, hdist.1, min_le_left δ₁ (c - a)], by linarith [hξ.2]⟩
  exact (dist_pi_lt_iff hε).mp hdistξ i

/-- Two-sided Mean Value Theorem gluing across `c ∈ (a, b)`. -/
private lemma hasDerivAt_of_Ioo_left_right {n : ℕ} {a b c : ℝ} (hac : a < c) (hcb : c < b)
    {f g₁ g₂ : ℝ → (Fin n → ℝ)} {f' : Fin n → ℝ}
    (hfc : ContinuousAt f c)
    (hg₁ : ∀ t ∈ Set.Ioo a c, HasDerivAt f (g₁ t) t)
    (hg₂ : ∀ t ∈ Set.Ioo c b, HasDerivAt f (g₂ t) t)
    (hlim₁ : Filter.Tendsto g₁ (nhdsWithin c (Set.Iio c)) (nhds f'))
    (hlim₂ : Filter.Tendsto g₂ (nhdsWithin c (Set.Ioi c)) (nhds f')) :
    HasDerivAt f f' c := by
  have hl := hasDerivWithinAt_Iic_of_Ioo hac hfc.continuousWithinAt hg₁ hlim₁
  have hr := hasDerivWithinAt_Ici_of_Ioo hcb hfc.continuousWithinAt hg₂ hlim₂
  rw [← hasDerivWithinAt_univ, ← Set.Iic_union_Ici]
  exact hl.union hr

private lemma continuousOn_ite_le_of_eq {E : Type*} [TopologicalSpace E]
    {a b c : ℝ} {g₁ g₂ : ℝ → E}
    (hg₁ : ContinuousOn g₁ (Set.Ioo a b))
    (hg₂ : ContinuousOn g₂ (Set.Ioo a b))
    (hc : c ∈ Set.Ioo a b)
    (heq : g₁ c = g₂ c) :
    ContinuousOn (fun t ↦ if t ≤ c then g₁ t else g₂ t) (Set.Ioo a b) := by
  intro t ht
  rcases lt_trichotomy t c with hlt | htc | hgt
  · have hev : (fun s ↦ if s ≤ c then g₁ s else g₂ s) =ᶠ[nhdsWithin t (Set.Ioo a b)] g₁ :=
      Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Iio_mem_nhds hlt)) fun s hs ↦
        ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hs) h
    exact (hg₁ t ht).congr_of_eventuallyEq hev (ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hlt) h)
  · subst htc
    rw [ContinuousWithinAt, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hdecomp : Set.Ioo a b = (Set.Ioo a b ∩ Set.Iic t) ∪ (Set.Ioo a b ∩ Set.Ioi t) := by
      ext s; simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi]
      exact ⟨fun hs ↦ (le_or_gt s t).imp (fun h ↦ ⟨hs, h⟩) (fun h ↦ ⟨hs, h⟩),
        by rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs⟩
    rw [hdecomp, nhdsWithin_union]
    refine Filter.Tendsto.sup ?_ ?_
    · have hev : (fun s ↦ if s ≤ t then g₁ s else g₂ s) =ᶠ[nhdsWithin t (Set.Ioo a b ∩ Set.Iic t)]
          g₁ := Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
        ite_eq_left_iff.mpr fun h ↦ absurd hs.2 h
      exact Filter.Tendsto.congr' hev.symm ((hg₁ t hc).mono Set.inter_subset_left)
    · have hev : (fun s ↦ if s ≤ t then g₁ s else g₂ s) =ᶠ[nhdsWithin t (Set.Ioo a b ∩ Set.Ioi t)]
          g₂ := Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd hs.2 (not_lt.mpr h)
      rw [heq]
      exact Filter.Tendsto.congr' hev.symm ((hg₂ t hc).mono Set.inter_subset_left)
  · have hev : (fun s ↦ if s ≤ c then g₁ s else g₂ s) =ᶠ[nhdsWithin t (Set.Ioo a b)] g₂ :=
      Filter.eventuallyEq_of_mem (nhdsWithin_le_nhds (Ioi_mem_nhds hgt)) fun s hs ↦
        ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h)
    exact (hg₂ t ht).congr_of_eventuallyEq hev
      (ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h))

/-- Single-order gluing across `t₁ ∈ (t₀, t₂)` whenever left and right derivatives agree at `t₁`. -/
private lemma glue_deriv_across_knot {n : ℕ} {t₀ t₁ t₂ : ℝ} (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂)
    (f gL gR : ℝ → (Fin n → ℝ))
    (hf_cont : ContinuousOn f (Set.Ioo t₀ t₂))
    (hgL_cont : ContinuousOn gL (Set.Ioo t₀ t₂))
    (hgR_cont : ContinuousOn gR (Set.Ioo t₀ t₂))
    (hfL : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt f (gL t) t)
    (hfR : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt f (gR t) t)
    (heq : gL t₁ = gR t₁) :
    ContinuousOn (fun t ↦ if t ≤ t₁ then gL t else gR t) (Set.Ioo t₀ t₂) ∧
    (∀ t ∈ Set.Ioo t₀ t₂, HasDerivAt f (if t ≤ t₁ then gL t else gR t) t) := by
  have ht₁_mem : t₁ ∈ Set.Ioo t₀ t₂ := ⟨ht₀₁, ht₁₂⟩
  refine ⟨continuousOn_ite_le_of_eq hgL_cont hgR_cont ht₁_mem heq, fun t ht ↦ ?_⟩
  rcases lt_trichotomy t t₁ with hlt | hteq | hgt
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hlt) h]
    exact hfL t ⟨ht.1, hlt⟩
  · subst hteq
    rw [ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
    have hf_at : ContinuousAt f t := hf_cont.continuousAt (isOpen_Ioo.mem_nhds ht₁_mem)
    have hlimL : Filter.Tendsto gL (nhdsWithin t (Set.Iio t)) (nhds (gL t)) :=
      (hgL_cont.continuousAt (isOpen_Ioo.mem_nhds ht₁_mem)).tendsto.mono_left nhdsWithin_le_nhds
    have hlimR : Filter.Tendsto gR (nhdsWithin t (Set.Ioi t)) (nhds (gL t)) := by
      rw [heq]
      exact (hgR_cont.continuousAt (isOpen_Ioo.mem_nhds ht₁_mem)).tendsto.mono_left
        nhdsWithin_le_nhds
    exact hasDerivAt_of_Ioo_left_right ht₀₁ ht₁₂ hf_at hfL hfR hlimL hlimR
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h)]
    exact hfR t ⟨hgt, ht.2⟩

/-- Two-segment `C^3` gluing across an interior knot `t₁ ∈ (t₀, t₂)`. -/
theorem knot_gluing_contDiffOn {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) (J : Matrix (Fin n) (Fin n) ℝ)
    {t₀ t₁ t₂ : ℝ} (ht₀₁ : t₀ < t₁) (ht₁₂ : t₁ < t₂)
    {a_left a_right : Fin N → ℝ} {z : ℝ → (Fin n → ℝ)}
    (hz_cont : ContinuousOn z (Set.Ioo t₀ t₂))
    (hz_left : ∀ t ∈ Set.Ioo t₀ t₁, HasDerivAt z (splineVectorField J Λ (z t) a_left) t)
    (hz_right : ∀ t ∈ Set.Ioo t₁ t₂, HasDerivAt z (splineVectorField J Λ (z t) a_right) t)
    (hknot : continuityMatrix Λ (z t₁)
        (J *ᵥ (basisJac1 Λ (z t₁) *ᵥ a_left))
        (J *ᵥ (basisJac2 Λ (z t₁) (J *ᵥ (basisJac1 Λ (z t₁) *ᵥ a_left)) *ᵥ a_left)) *ᵥ
        (a_right - a_left) = 0) :
    ContDiffOn ℝ 3 z (Set.Ioo t₀ t₂) := by
  have hΛdiff : ∀ w, DifferentiableAt ℝ Λ w := fun w ↦
    (hΛ.differentiable (by norm_num)).differentiableAt
  obtain ⟨hk1, hk2, hk3⟩ :=
    (continuityMatrix_mulVec_eq_zero_iff Λ (z t₁) _ _ (a_right - a_left)).mp hknot
  have hv_eq : flowVel J Λ a_left (z t₁) = flowVel J Λ a_right (z t₁) := by
    rw [Matrix.mulVec_sub, sub_eq_zero] at hk1; simp only [flowVel_def, hk1]
  have hw_eq : flowAcc J Λ a_left (z t₁) = flowAcc J Λ a_right (z t₁) := by
    rw [Matrix.mulVec_sub, sub_eq_zero] at hk2; simp only [flowAcc_def]; rw [← hv_eq]
    simp only [flowVel_def, hk2]
  have hu_eq : flowJerk J Λ a_left (z t₁) = flowJerk J Λ a_right (z t₁) := by
    rw [Matrix.mulVec_sub, sub_eq_zero] at hk3; simp only [flowJerk_def]
    rw [← hv_eq, ← hw_eq]; simp only [flowVel_def, flowAcc_def, hk3]
  obtain ⟨hz₁_cont, hz₁_deriv⟩ := glue_deriv_across_knot ht₀₁ ht₁₂ z
    (fun t ↦ flowVel J Λ a_left (z t)) (fun t ↦ flowVel J Λ a_right (z t)) hz_cont
    ((continuous_flowVel J hΛ a_left).comp_continuousOn hz_cont)
    ((continuous_flowVel J hΛ a_right).comp_continuousOn hz_cont)
    (fun s hs ↦ by
      rw [flowVel_def, ← splineVectorField_eq_mulVec J (hΛdiff (z s)) a_left]; exact hz_left s hs)
    (fun s hs ↦ by
      rw [flowVel_def, ← splineVectorField_eq_mulVec J (hΛdiff (z s)) a_right]; exact hz_right s hs)
    hv_eq
  let z₁ : ℝ → (Fin n → ℝ) := fun t ↦
    if t ≤ t₁ then flowVel J Λ a_left (z t) else flowVel J Λ a_right (z t)
  have hz₁_left : Set.EqOn z₁ (fun t ↦ flowVel J Λ a_left (z t)) (Set.Ioo t₀ t₁) := fun t ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt ht.2) h
  have hz₁_right : Set.EqOn z₁ (fun t ↦ flowVel J Λ a_right (z t)) (Set.Ioo t₁ t₂) := fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ absurd ht.1 (not_lt.mpr h)
  obtain ⟨hz₂_cont, hz₂_deriv⟩ := glue_deriv_across_knot ht₀₁ ht₁₂ z₁
    (fun t ↦ flowAcc J Λ a_left (z t)) (fun t ↦ flowAcc J Λ a_right (z t)) hz₁_cont
    ((continuous_flowAcc J hΛ a_left).comp_continuousOn hz_cont)
    ((continuous_flowAcc J hΛ a_right).comp_continuousOn hz_cont)
    (fun t ht ↦ by
      have hd₁ : HasDerivAt z (flowVel J Λ a_left (z t)) t := by
        simpa only [z₁, hz₁_left ht] using hz₁_deriv t ⟨ht.1, lt_trans ht.2 ht₁₂⟩
      exact (hasDerivAt_flowVel hΛ J a_left hd₁).congr_of_eventuallyEq
        (hz₁_left.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)))
    (fun t ht ↦ by
      have hd₁ : HasDerivAt z (flowVel J Λ a_right (z t)) t := by
        simpa only [z₁, hz₁_right ht] using hz₁_deriv t ⟨lt_trans ht₀₁ ht.1, ht.2⟩
      exact (hasDerivAt_flowVel hΛ J a_right hd₁).congr_of_eventuallyEq
        (hz₁_right.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)))
    hw_eq
  let z₂ : ℝ → (Fin n → ℝ) := fun t ↦
    if t ≤ t₁ then flowAcc J Λ a_left (z t) else flowAcc J Λ a_right (z t)
  have hz₂_left : Set.EqOn z₂ (fun t ↦ flowAcc J Λ a_left (z t)) (Set.Ioo t₀ t₁) := fun t ht ↦
    ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt ht.2) h
  have hz₂_right : Set.EqOn z₂ (fun t ↦ flowAcc J Λ a_right (z t)) (Set.Ioo t₁ t₂) := fun t ht ↦
    ite_eq_right_iff.mpr fun h ↦ absurd ht.1 (not_lt.mpr h)
  obtain ⟨hz₃_cont, hz₃_deriv⟩ := glue_deriv_across_knot ht₀₁ ht₁₂ z₂
    (fun t ↦ flowJerk J Λ a_left (z t)) (fun t ↦ flowJerk J Λ a_right (z t)) hz₂_cont
    ((continuous_flowJerk J hΛ a_left).comp_continuousOn hz_cont)
    ((continuous_flowJerk J hΛ a_right).comp_continuousOn hz_cont)
    (fun t ht ↦ by
      have hd₁ : HasDerivAt z (flowVel J Λ a_left (z t)) t := by
        simpa only [z₁, hz₁_left ht] using hz₁_deriv t ⟨ht.1, lt_trans ht.2 ht₁₂⟩
      have hd₂ := hasDerivAt_flowVel hΛ J a_left hd₁
      exact (hasDerivAt_flowAcc hΛ J a_left hd₁ hd₂).congr_of_eventuallyEq
        (hz₂_left.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)))
    (fun t ht ↦ by
      have hd₁ : HasDerivAt z (flowVel J Λ a_right (z t)) t := by
        simpa only [z₁, hz₁_right ht] using hz₁_deriv t ⟨lt_trans ht₀₁ ht.1, ht.2⟩
      have hd₂ := hasDerivAt_flowVel hΛ J a_right hd₁
      exact (hasDerivAt_flowAcc hΛ J a_right hd₁ hd₂).congr_of_eventuallyEq
        (hz₂_right.eventuallyEq_of_mem (isOpen_Ioo.mem_nhds ht)))
    hu_eq
  exact contDiffOn_three_of_uniqueDiffOn isOpen_Ioo.uniqueDiffOn z z₁ z₂ _
    (fun t ht ↦ (hz₁_deriv t ht).hasDerivWithinAt)
    (fun t ht ↦ (hz₂_deriv t ht).hasDerivWithinAt)
    (fun t ht ↦ (hz₃_deriv t ht).hasDerivWithinAt) hz₃_cont

/-- Multi-knot `C^3` regularity on `(T_0, T_K)` (Theorem 4.1). -/
theorem hamiltonianFlowSpline_contDiffOn_Ioo {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) (J : Matrix (Fin n) (Fin n) ℝ) :
    ∀ {K : ℕ} {T : Fin (K + 1) → ℝ} {a : Fin K → (Fin N → ℝ)} {z : ℝ → (Fin n → ℝ)},
      StrictMono T →
      ContinuousOn z (Set.Ioo (T 0) (T (Fin.last K))) →
      (∀ k : Fin K, ∀ t ∈ Set.Ioo (T k.castSucc) (T k.succ),
        HasDerivAt z (splineVectorField J Λ (z t) (a k)) t) →
      (∀ (k : Fin K) (hk : k.val + 1 < K),
        let v_minus := J *ᵥ (basisJac1 Λ (z (T k.succ)) *ᵥ a k)
        let w_minus := J *ᵥ (basisJac2 Λ (z (T k.succ)) v_minus *ᵥ a k)
        continuityMatrix Λ (z (T k.succ)) v_minus w_minus *ᵥ
          (a ⟨k.val + 1, hk⟩ - a k) = 0) →
      ContDiffOn ℝ 3 z (Set.Ioo (T 0) (T (Fin.last K)))
  | 0, T, _, z, _, _, _, _ => by
    simp [contDiffOn_empty]
  | 1, T, a, z, _, _, hode, _ => by
    have h0 : (0 : Fin 2) = (0 : Fin 1).castSucc := rfl
    have h1 : Fin.last 1 = (0 : Fin 1).succ := rfl
    rw [h0, h1]
    exact (segment_contDiffOn_and_derivs hΛ J (a 0) (hode 0)).1
  | K + 2, T, a, z, hT, hz_cont, hode, hknot => by
    let T' : Fin (K + 2) → ℝ := fun i ↦ T i.castSucc
    let a' : Fin (K + 1) → (Fin N → ℝ) := fun k ↦ a k.castSucc
    have hT' : StrictMono T' := fun i j hij ↦ hT (Fin.castSucc_lt_castSucc_iff.mpr hij)
    have hsub₁ : Set.Ioo (T' 0) (T' (Fin.last (K + 1))) ⊆ Set.Ioo (T 0) (T (Fin.last (K + 2))) :=
      Set.Ioo_subset_Ioo le_rfl (hT (Fin.castSucc_lt_last _)).le
    have hleft_cd : ContDiffOn ℝ 3 z (Set.Ioo (T 0) (T (Fin.last (K + 1)).castSucc)) := by
      refine hamiltonianFlowSpline_contDiffOn_Ioo hΛ J (K := K + 1) (T := T') (a := a')
        hT' (hz_cont.mono hsub₁) (fun k t ht ↦ hode k.castSucc t ht) (fun k hk ↦ ?_)
      exact hknot k.castSucc (Nat.lt_succ_of_lt hk)
    let k₀ : Fin (K + 2) := Fin.last (K + 1)
    let km : Fin (K + 2) := ⟨K, by omega⟩
    have hkm_succ : km.succ = k₀.castSucc := by ext; rfl
    have hk₀_succ : k₀.succ = Fin.last (K + 2) := by ext; rfl
    have hsub₂ : Set.Ioo (T km.castSucc) (T (Fin.last (K + 2))) ⊆
        Set.Ioo (T 0) (T (Fin.last (K + 2))) :=
      Set.Ioo_subset_Ioo (hT.monotone (Fin.zero_le _)) le_rfl
    have hright_cd : ContDiffOn ℝ 3 z (Set.Ioo (T km.castSucc) (T (Fin.last (K + 2)))) := by
      refine knot_gluing_contDiffOn hΛ J
        (t₀ := T km.castSucc) (t₁ := T k₀.castSucc) (t₂ := T (Fin.last (K + 2)))
        (hT (by simp [Fin.lt_def, km, k₀]))
        (hT (Fin.castSucc_lt_last k₀))
        (hz_cont.mono hsub₂)
        (fun t ht ↦ hode km t (by simpa only [hkm_succ] using ht))
        (fun t ht ↦ hode k₀ t (by simpa only [hk₀_succ] using ht))
        ?_
      have hk := hknot km (by simp [km])
      have hkm_next : (⟨km.val + 1, by simp [km]⟩ : Fin (K + 2)) = k₀ := by ext; rfl
      simpa only [hkm_succ, hkm_next] using hk
    have hcov : Set.Ioo (T 0) (T (Fin.last (K + 2))) =
        Set.Ioo (T 0) (T (Fin.last (K + 1)).castSucc) ∪
        Set.Ioo (T km.castSucc) (T (Fin.last (K + 2))) := by
      ext t
      simp only [Set.mem_Ioo, Set.mem_union]
      have hle1 : T 0 ≤ T km.castSucc := hT.monotone (Fin.zero_le _)
      have hlt2 : T km.castSucc < T (Fin.last (K + 1)).castSucc :=
        hT (by simp [Fin.lt_def, km])
      have hlt3 : T (Fin.last (K + 1)).castSucc < T (Fin.last (K + 2)) :=
        hT (Fin.castSucc_lt_last _)
      constructor
      · intro ⟨h0t, htN⟩
        by_cases hmid : t < T (Fin.last (K + 1)).castSucc
        · exact Or.inl ⟨h0t, hmid⟩
        · exact Or.inr ⟨lt_of_lt_of_le hlt2 (not_lt.mp hmid), htN⟩
      · rintro (⟨h0t, htmid⟩ | ⟨hkmt, htN⟩)
        · exact ⟨h0t, lt_trans htmid hlt3⟩
        · exact ⟨lt_of_le_of_lt hle1 hkmt, htN⟩
    rw [hcov]
    intro t ht
    rcases ht with htl | htr
    · exact (hleft_cd.contDiffAt (isOpen_Ioo.mem_nhds htl)).contDiffWithinAt
    · exact (hright_cd.contDiffAt (isOpen_Ioo.mem_nhds htr)).contDiffWithinAt

/-- Multi-knot `C^3` regularity on `[T_0, T_K]` for `K ≥ 1` (Theorem 4.1). -/
theorem hamiltonianFlowSpline_contDiffOn {n N : ℕ} {Λ : (Fin n → ℝ) → (Fin N → ℝ)}
    (hΛ : ContDiff ℝ 3 Λ) (J : Matrix (Fin n) (Fin n) ℝ)
    {K : ℕ} (hK : 1 ≤ K) {T : Fin (K + 1) → ℝ} {a : Fin K → (Fin N → ℝ)}
    {z : ℝ → (Fin n → ℝ)}
    (hT : StrictMono T)
    (hz_cont : ContinuousOn z (Set.Icc (T 0) (T (Fin.last K))))
    (hode : ∀ k : Fin K, ∀ t ∈ Set.Ioo (T k.castSucc) (T k.succ),
      HasDerivAt z (splineVectorField J Λ (z t) (a k)) t)
    (hknot : ∀ (k : Fin K) (hk : k.val + 1 < K),
      let v_minus := J *ᵥ (basisJac1 Λ (z (T k.succ)) *ᵥ a k)
      let w_minus := J *ᵥ (basisJac2 Λ (z (T k.succ)) v_minus *ᵥ a k)
      continuityMatrix Λ (z (T k.succ)) v_minus w_minus *ᵥ
        (a ⟨k.val + 1, hk⟩ - a k) = 0) :
    ContDiffOn ℝ 3 z (Set.Icc (T 0) (T (Fin.last K))) := by
  have hioo := hamiltonianFlowSpline_contDiffOn_Ioo hΛ J hT (hz_cont.mono Set.Ioo_subset_Icc_self)
    hode hknot
  let k0 : Fin K := ⟨0, hK⟩
  let kL : Fin K := ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩
  have hk0_cs : k0.castSucc = 0 := by ext; rfl
  have hkL_sc : kL.succ = Fin.last K := by ext; simp [kL]; omega
  have hlt01 : T 0 < T k0.succ := hT (by rw [← hk0_cs]; exact Fin.castSucc_lt_succ)
  have hltLK : T kL.castSucc < T (Fin.last K) := hT (by rw [← hkL_sc]; exact Fin.castSucc_lt_succ)
  have hleft_ico : ContDiffOn ℝ 3 z (Set.Ico (T 0) (T k0.succ)) := by
    have hsub01 : Set.Ico (T 0) (T k0.succ) ⊆ Set.Icc (T 0) (T (Fin.last K)) :=
      Set.Ico_subset_Icc_self.trans (Set.Icc_subset_Icc le_rfl (hT.monotone (Fin.le_last _)))
    have hz_c := hz_cont.mono hsub01
    obtain ⟨h1, h2, h3, _⟩ := segment_flow_chain hΛ J (a k0) (by simpa only [hk0_cs] using hode k0)
    have hstep : ∀ (f g : ℝ → (Fin n → ℝ)), ContinuousOn f (Set.Ico (T 0) (T k0.succ)) →
        ContinuousOn g (Set.Ico (T 0) (T k0.succ)) →
        (∀ t ∈ Set.Ioo (T 0) (T k0.succ), HasDerivAt f (g t) t) →
        ∀ t ∈ Set.Ico (T 0) (T k0.succ),
          HasDerivWithinAt f (g t) (Set.Ico (T 0) (T k0.succ)) t := by
      intro f g hf hg hfg t ht
      rcases eq_or_lt_of_le ht.1 with rfl | hgt
      · exact (hasDerivWithinAt_Ici_of_Ioo hlt01
          ((hf (T 0) ⟨le_rfl, hlt01⟩).mono_of_mem_nhdsWithin (Ico_mem_nhdsGE hlt01)) hfg
          ((hg (T 0) ⟨le_rfl, hlt01⟩).tendsto.mono_left
            ((nhdsWithin_le_of_mem (Ioo_mem_nhdsGT hlt01)).trans
              (nhdsWithin_mono _ Set.Ioo_subset_Ico_self)))).mono Set.Ico_subset_Ici_self
      · exact (hfg t ⟨hgt, ht.2⟩).hasDerivWithinAt
    exact contDiffOn_three_of_uniqueDiffOn (uniqueDiffOn_Ico (T 0) (T k0.succ)) z _ _ _
      (hstep z _ hz_c ((continuous_flowVel J hΛ (a k0)).comp_continuousOn hz_c) h1)
      (hstep _ _ ((continuous_flowVel J hΛ (a k0)).comp_continuousOn hz_c)
        ((continuous_flowAcc J hΛ (a k0)).comp_continuousOn hz_c) h2)
      (hstep _ _ ((continuous_flowAcc J hΛ (a k0)).comp_continuousOn hz_c)
        ((continuous_flowJerk J hΛ (a k0)).comp_continuousOn hz_c) h3)
      ((continuous_flowJerk J hΛ (a k0)).comp_continuousOn hz_c)
  have hright_ioc : ContDiffOn ℝ 3 z (Set.Ioc (T kL.castSucc) (T (Fin.last K))) := by
    have hsubLK : Set.Ioc (T kL.castSucc) (T (Fin.last K)) ⊆ Set.Icc (T 0) (T (Fin.last K)) :=
      Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc (hT.monotone (Fin.zero_le _)) le_rfl)
    have hz_c := hz_cont.mono hsubLK
    obtain ⟨h1, h2, h3, _⟩ := segment_flow_chain hΛ J (a kL) (by simpa only [hkL_sc] using hode kL)
    have hstep : ∀ (f g : ℝ → (Fin n → ℝ)),
        ContinuousOn f (Set.Ioc (T kL.castSucc) (T (Fin.last K))) →
        ContinuousOn g (Set.Ioc (T kL.castSucc) (T (Fin.last K))) →
        (∀ t ∈ Set.Ioo (T kL.castSucc) (T (Fin.last K)), HasDerivAt f (g t) t) →
        ∀ t ∈ Set.Ioc (T kL.castSucc) (T (Fin.last K)),
          HasDerivWithinAt f (g t) (Set.Ioc (T kL.castSucc) (T (Fin.last K))) t := by
      intro f g hf hg hfg t ht
      rcases eq_or_lt_of_le ht.2 with rfl | hlt
      · exact (hasDerivWithinAt_Iic_of_Ioo hltLK
          ((hf (T (Fin.last K)) ⟨hltLK, le_rfl⟩).mono_of_mem_nhdsWithin (Ioc_mem_nhdsLE hltLK))
          hfg ((hg (T (Fin.last K)) ⟨hltLK, le_rfl⟩).tendsto.mono_left
            ((nhdsWithin_le_of_mem (Ioo_mem_nhdsLT hltLK)).trans
              (nhdsWithin_mono _ Set.Ioo_subset_Ioc_self)))).mono Set.Ioc_subset_Iic_self
      · exact (hfg t ⟨ht.1, hlt⟩).hasDerivWithinAt
    exact contDiffOn_three_of_uniqueDiffOn
      (uniqueDiffOn_Ioc (T kL.castSucc) (T (Fin.last K))) z _ _ _
      (hstep z _ hz_c ((continuous_flowVel J hΛ (a kL)).comp_continuousOn hz_c) h1)
      (hstep _ _ ((continuous_flowVel J hΛ (a kL)).comp_continuousOn hz_c)
        ((continuous_flowAcc J hΛ (a kL)).comp_continuousOn hz_c) h2)
      (hstep _ _ ((continuous_flowAcc J hΛ (a kL)).comp_continuousOn hz_c)
        ((continuous_flowJerk J hΛ (a kL)).comp_continuousOn hz_c) h3)
      ((continuous_flowJerk J hΛ (a kL)).comp_continuousOn hz_c)
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hgt0
  · have hinter : Set.Icc (T 0) (T (Fin.last K)) ∩ Set.Iio (T k0.succ) =
        Set.Ico (T 0) (T k0.succ) := by
      ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Iio, Set.mem_Ico]
      exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, le_of_lt (lt_of_lt_of_le h2
        (hT.monotone (Fin.le_last _)))⟩, h2⟩⟩
    exact (hleft_ico (T 0) ⟨le_rfl, hlt01⟩).mono_of_mem_nhdsWithin
      (hinter ▸ inter_mem_nhdsWithin _ (Iio_mem_nhds hlt01))
  · rcases eq_or_lt_of_le ht.2 with rfl | hltK
    · have hinter : Set.Icc (T 0) (T (Fin.last K)) ∩ Set.Ioi (T kL.castSucc) =
          Set.Ioc (T kL.castSucc) (T (Fin.last K)) := by
        ext s; simp only [Set.mem_inter_iff, Set.mem_Icc, Set.mem_Ioi, Set.mem_Ioc]
        exact ⟨fun ⟨⟨_, h2⟩, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨le_trans (hT.monotone
          (Fin.zero_le _)) (le_of_lt h1), h2⟩, h1⟩⟩
      exact (hright_ioc (T (Fin.last K)) ⟨hltLK, le_rfl⟩).mono_of_mem_nhdsWithin
        (hinter ▸ inter_mem_nhdsWithin _ (Ioi_mem_nhds hltLK))
    · exact (hioo.contDiffAt (isOpen_Ioo.mem_nhds ⟨hgt0, hltK⟩)).contDiffWithinAt

end ContinuityProofs

/-! ### Section 4.2 Erratum Witness: Unshifted Knot Index in `\eqref{eq:constraints_C}` -/

section Counterexample

/-- Two-segment counterexample (`d = 1`, `H(q, p; a) = a_0 q + a_1 p`) showing that imposing
`C_k (a^{(k+1)} - a^{(k)}) = 0` at `T_k` (as written in `\eqref{eq:constraints_C}`) rather than
`T_{k+1}` (as in `\eqref{eq:optimal_control_k}`) allows trajectories that fail to be
differentiable at the interior knot `T_1 = 1`. -/
theorem counterexample_shifted_knot_index_not_differentiableAt :
    let Λ : (Fin 2 → ℝ) → (Fin 2 → ℝ) := id
    let J : Matrix (Fin 2) (Fin 2) ℝ := symplecticJFin 1
    let a₀ : Fin 2 → ℝ := ![1, 0]
    let a₁ : Fin 2 → ℝ := ![0, 0]
    let a₂ : Fin 2 → ℝ := ![0, 0]
    let z : ℝ → (Fin 2 → ℝ) := fun t ↦ if t ≤ 1 then ![0, -t] else ![0, -1]
    let v₁ := J *ᵥ (basisJac1 Λ (z 1) *ᵥ a₁)
    let w₁ := J *ᵥ (basisJac2 Λ (z 1) v₁ *ᵥ a₁)
    Continuous z ∧
    (∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt z (splineVectorField J Λ (z t) a₀) t) ∧
    (∀ t ∈ Set.Ioo (1 : ℝ) 2, HasDerivAt z (splineVectorField J Λ (z t) a₁) t) ∧
    continuityMatrix Λ (z 1) v₁ w₁ *ᵥ (a₂ - a₁) = 0 ∧
    ¬ DifferentiableAt ℝ z 1 := by
  intro Λ J a₀ a₁ a₂ z v₁ w₁
  have hid_fderiv : ∀ w : Fin 2 → ℝ, fderiv ℝ id w = ContinuousLinearMap.id ℝ (Fin 2 → ℝ) :=
    fun _ ↦ fderiv_id
  have hvf0 : ∀ w : Fin 2 → ℝ, splineVectorField J Λ w a₀ = ![0, -1] := by
    intro w
    have h1 : basisJac1 Λ w = 1 := by
      ext i μ; fin_cases i <;> fin_cases μ <;> simp [Λ, basisJac1, hid_fderiv, Pi.single_apply]
    rw [splineVectorField_eq_mulVec J differentiableAt_id a₀, h1, Matrix.one_mulVec]
    ext i; fin_cases i <;> simp [J, symplecticJFin, a₀, Matrix.mulVec, dotProduct]
  have hvf1 : ∀ w : Fin 2 → ℝ, splineVectorField J Λ w a₁ = ![0, 0] := by
    intro w
    rw [splineVectorField_eq_mulVec J differentiableAt_id a₁]
    ext i; fin_cases i <;> simp [J, a₁, Matrix.mulVec, dotProduct]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [continuous_pi_iff]
    intro i; fin_cases i
    · have h0 : (fun t ↦ z t 0) = fun _ ↦ 0 := by ext t; dsimp only [z]; split_ifs <;> rfl
      change Continuous (fun t ↦ z t 0); rw [h0]; exact continuous_const
    · have h1 : (fun t ↦ z t 1) = fun t ↦ -(min t 1) := by
        ext t; dsimp only [z]; split_ifs with hle
        · simp [min_eq_left hle]
        · simp [min_eq_right (le_of_not_ge hle)]
      change Continuous (fun t ↦ z t 1); rw [h1]; exact (continuous_id.min continuous_const).neg
  · intro t ht
    rw [hvf0]
    have hev : z =ᶠ[nhds t] fun s ↦ ![0, -s] :=
      Filter.eventuallyEq_of_mem (Iio_mem_nhds ht.2) fun s hs ↦ by
        dsimp only [z]; rw [ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hs) h]
    have hd : HasDerivAt (fun s : ℝ ↦ (![0, -s] : Fin 2 → ℝ)) ![0, -1] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i
      · simpa using hasDerivAt_const t (0 : ℝ)
      · exact (hasDerivAt_id t).neg
    exact hd.congr_of_eventuallyEq hev
  · intro t ht
    rw [hvf1]
    have hev : z =ᶠ[nhds t] fun _ ↦ ![0, -1] :=
      Filter.eventuallyEq_of_mem (Ioi_mem_nhds ht.1) fun s hs ↦ by
        dsimp only [z]; rw [ite_eq_right_iff.mpr fun h ↦ absurd hs (not_lt.mpr h)]
    have hc : HasDerivAt (fun _ : ℝ ↦ (![0, -1] : Fin 2 → ℝ)) ![0, 0] t := by
      rw [hasDerivAt_pi]; intro i; fin_cases i <;> simpa using hasDerivAt_const t _
    exact hc.congr_of_eventuallyEq hev
  · have hdiff : a₂ - a₁ = 0 := by ext i; fin_cases i <;> simp [a₁, a₂]
    rw [hdiff, Matrix.mulVec_zero]
  · intro hdiff
    have hcoord : DifferentiableAt ℝ (fun t ↦ z t 1) 1 :=
      (ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ).differentiableAt.comp 1 hdiff
    have hL : HasDerivWithinAt (fun t ↦ z t 1) (-1) (Set.Iic 1) 1 := by
      have hev : (fun t ↦ z t 1) =ᶠ[nhdsWithin 1 (Set.Iic 1)] fun t ↦ -t := by
        refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ ?_
        have hs' : s ≤ 1 := hs
        dsimp only [z]; rw [ite_eq_left_iff.mpr fun h ↦ absurd hs' h]; rfl
      exact ((hasDerivAt_id (1 : ℝ)).neg.hasDerivWithinAt).congr_of_eventuallyEq hev (by simp [z])
    have hR : HasDerivWithinAt (fun t ↦ z t 1) 0 (Set.Ici 1) 1 := by
      have hev : (fun t ↦ z t 1) =ᶠ[nhdsWithin 1 (Set.Ici 1)] fun _ ↦ -1 := by
        refine Filter.eventuallyEq_of_mem self_mem_nhdsWithin fun s hs ↦ ?_
        rcases eq_or_lt_of_le hs with rfl | hgt
        · simp [z]
        · dsimp only [z]; rw [ite_eq_right_iff.mpr fun h ↦ absurd hgt (not_lt.mpr h)]; rfl
      exact ((hasDerivAt_const (1 : ℝ) (-1 : ℝ)).hasDerivWithinAt).congr_of_eventuallyEq hev
        (by simp [z])
    have hdL : deriv (fun t ↦ z t 1) 1 = -1 := by
      rw [← (hcoord.hasDerivAt.hasDerivWithinAt (s := Set.Iic 1)).derivWithin
        (uniqueDiffWithinAt_Iic 1), hL.derivWithin (uniqueDiffWithinAt_Iic 1)]
    have hdR : deriv (fun t ↦ z t 1) 1 = 0 := by
      rw [← (hcoord.hasDerivAt.hasDerivWithinAt (s := Set.Ici 1)).derivWithin
        (uniqueDiffWithinAt_Ici 1), hR.derivWithin (uniqueDiffWithinAt_Ici 1)]
    linarith

end Counterexample

/-! ### Section 4.2 Remark 4.2: SVD Parameterization of Admissible Updates -/

section SVDParameterization

/-- Column index embedding `j : Fin (N - r) ↦ ⟨r + j, _⟩ : Fin N` for `r ≤ N`. -/
def trailingColIdx {r N : ℕ} (hr : r ≤ N) (j : Fin (N - r)) : Fin N :=
  ⟨r + j.val, by omega⟩

/-- Trailing `N - r` columns `Ṽ ∈ ℝ^{N × (N - r)}` of an `N × N` matrix `V`. -/
def trailingOrthogonalCols {r N : ℕ} (hr : r ≤ N) (V : Matrix (Fin N) (Fin N) ℝ) :
    Matrix (Fin N) (Fin (N - r)) ℝ :=
  V.submatrix id (trailingColIdx hr)

/-- Any update `a_{k+1} = a_k + Ṽ ã` lies in `ker C` when the trailing `N - 3n` columns of `V`
annihilate `C` (Remark 4.2). -/
theorem continuityMatrix_mulVec_update_eq_zero {n N : ℕ} (hN : 3 * n ≤ N)
    (C : Matrix (Fin (3 * n)) (Fin N) ℝ) (V : Matrix (Fin N) (Fin N) ℝ)
    (hnull : ∀ j : Fin (N - 3 * n), C *ᵥ (V *ᵥ Pi.single (trailingColIdx hN j) 1) = 0)
    (a_prev : Fin N → ℝ) (a_tilde : Fin (N - 3 * n) → ℝ) :
    let a_next := a_prev + trailingOrthogonalCols hN V *ᵥ a_tilde
    C *ᵥ (a_next - a_prev) = 0 := by
  intro a_next
  have hdiff : a_next - a_prev = trailingOrthogonalCols hN V *ᵥ a_tilde :=
    add_sub_cancel_left a_prev _
  rw [hdiff]
  ext i
  have hcol : ∀ j : Fin (N - 3 * n),
      (∑ k : Fin N, C i k * V k (trailingColIdx hN j)) = 0 := by
    intro j
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using congrFun (hnull j) i
  simp only [trailingOrthogonalCols, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq,
    Finset.mul_sum, Pi.zero_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hfac : (∑ k : Fin N, C i k * (V k (trailingColIdx hN j) * a_tilde j)) =
      (∑ k : Fin N, C i k * V k (trailingColIdx hN j)) * a_tilde j := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hfac, hcol j, zero_mul]

/-- Existence of orthogonal SVD parameterization of `ker C` via
`Matrix.exists_orthogonal_tall_svd_sum_comm` (Remark 4.2): every `C ∈ ℝ^{(3n) × N}` with `3n ≤ N`
admits `U ∈ O(3n)`, `V ∈ O(N)`, and singular values `σ_i ≥ 0` such that the trailing `N - 3n`
columns of `V` lie in `ker C`, and when all `3n` singular values are nonzero (full row rank
`3n`), every `Δa ∈ ker C` has the form `Ṽ ã`. -/
theorem exists_svd_admissible_parameterization {n N : ℕ} (hN : 3 * n ≤ N)
    (C : Matrix (Fin (3 * n)) (Fin N) ℝ) :
    ∃ (U : Matrix.orthogonalGroup (Fin (3 * n)) ℝ)
      (V : Matrix.orthogonalGroup (Fin N) ℝ)
      (σ : Fin (3 * n) → ℝ),
      C = (U : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ) *
        Matrix.of (fun (i : Fin (3 * n)) (j : Fin N) ↦ if i.1 = j.1 then σ i else 0) *
        (V : Matrix (Fin N) (Fin N) ℝ)ᵀ ∧
      (∀ i, 0 ≤ σ i) ∧
      (∀ j : Fin (N - 3 * n),
        C *ᵥ ((V : Matrix (Fin N) (Fin N) ℝ) *ᵥ Pi.single (trailingColIdx hN j) 1) = 0) ∧
      ((∀ i : Fin (3 * n), σ i ≠ 0) →
        ∀ Δa : Fin N → ℝ, C *ᵥ Δa = 0 →
          ∃ a_tilde : Fin (N - 3 * n) → ℝ,
            Δa = trailingOrthogonalCols hN (V : Matrix (Fin N) (Fin N) ℝ) *ᵥ a_tilde) := by
  let m := N - 3 * n
  have hNm : 3 * n + m = N := Nat.add_sub_of_le hN
  let e_row : Fin m ⊕ Fin (3 * n) ≃ Fin N :=
    (Equiv.sumComm (Fin m) (Fin (3 * n))).trans (finSumFinEquiv.trans (finCongr hNm))
  let e_col : Fin (3 * n) ⊕ Fin m ≃ Fin N :=
    finSumFinEquiv.trans (finCongr hNm)
  obtain ⟨W, U, σ, hWl, hWr, hσ, hCT⟩ :=
    Matrix.exists_orthogonal_tall_svd_sum_comm (Cᵀ.submatrix e_row id)
  let V_mat : Matrix (Fin N) (Fin N) ℝ := W.submatrix e_row.symm e_col.symm
  have hV_right : V_mat * V_matᵀ = 1 := by
    ext a b
    have hmul : (W * Wᵀ) (e_row.symm a) (e_row.symm b) =
        (1 : Matrix (Fin m ⊕ Fin (3 * n)) (Fin m ⊕ Fin (3 * n)) ℝ)
          (e_row.symm a) (e_row.symm b) :=
      congrArg (fun M ↦ M (e_row.symm a) (e_row.symm b)) hWr
    simp only [Matrix.one_apply, Equiv.apply_eq_iff_eq] at hmul
    rw [Matrix.one_apply, ← hmul]
    simp only [V_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply]
    exact e_col.symm.sum_comp fun p ↦ W (e_row.symm a) p * W (e_row.symm b) p
  let V : Matrix.orthogonalGroup (Fin N) ℝ :=
    ⟨V_mat, (Matrix.mem_orthogonalGroup_iff _ _).mpr hV_right⟩
  have hCV : ∀ (i : Fin (3 * n)) (p : Fin (3 * n) ⊕ Fin m),
      (C * V_mat) i (e_col p) =
        (Matrix.fromRows (Matrix.diagonal σ) (0 : Matrix (Fin m) (Fin (3 * n)) ℝ) *
          (U : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ)ᵀ) p i := by
    intro i p
    have h1 : (C * V_mat) i (e_col p) = (Wᵀ * (Cᵀ.submatrix e_row id)) p i := by
      simp only [V_mat, Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
        Equiv.symm_apply_apply]
      rw [← e_row.sum_comp]
      refine Finset.sum_congr rfl fun q _ ↦ by simp [mul_comm]
    rw [h1, hCT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hWl, Matrix.one_mul]
  have h_ecol_inr : ∀ j : Fin m, e_col (Sum.inr j) = trailingColIdx hN j := fun j ↦ by
    ext; simp [e_col, trailingColIdx]
  have h_ecol_inl : ∀ r : Fin (3 * n), e_col (Sum.inl r) = Fin.castLE hN r := fun r ↦ by
    ext; simp [e_col]
  have hCV_eq : C * V_mat = (U : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ) *
      Matrix.of (fun (i : Fin (3 * n)) (j : Fin N) ↦ if i.1 = j.1 then σ i else 0) := by
    ext i q
    obtain ⟨p, rfl⟩ := e_col.surjective q
    rw [hCV i p]
    cases p with
    | inl r =>
      simp only [Matrix.fromRows_apply_inl, Matrix.transpose_apply, Matrix.mul_apply,
        Matrix.of_apply, e_col, Equiv.trans_apply, finSumFinEquiv_apply_left, finCongr_apply]
      simp only [Matrix.diagonal, Matrix.of_apply, ite_mul, zero_mul]
      symm
      rw [Finset.sum_eq_single r]
      · simp [mul_comm]
      · intro a _ hne; simp [Fin.ext_iff.ne.mp hne]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    | inr j =>
      simp only [Matrix.fromRows_apply_inr, Matrix.zero_apply, Matrix.mul_apply, Matrix.of_apply,
        e_col, Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply, zero_mul,
        Finset.sum_const_zero]
      symm
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      have hne : a.1 ≠ 3 * n + j.1 := by simp; omega
      simp [hne]
  have hSVD : C = (U : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ) *
      Matrix.of (fun (i : Fin (3 * n)) (j : Fin N) ↦ if i.1 = j.1 then σ i else 0) *
      (V : Matrix (Fin N) (Fin N) ℝ)ᵀ := by
    rw [← hCV_eq, Matrix.mul_assoc, hV_right, Matrix.mul_one]
  refine ⟨U, V, σ, hSVD, hσ, ?_, ?_⟩
  · intro j; ext i
    have hentry := hCV i (Sum.inr j)
    rw [h_ecol_inr j] at hentry
    simp only [Matrix.fromRows_mul, Matrix.zero_mul, Matrix.fromRows_apply_inr,
      Matrix.zero_apply] at hentry
    simpa [V, Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using hentry
  · intro hσ_nz Δa hΔa
    let y : Fin N → ℝ := V_matᵀ *ᵥ Δa
    have hVy : V_mat *ᵥ y = Δa := by
      simp only [y, Matrix.mulVec_mulVec, hV_right, Matrix.one_mulVec]
    have hUy : (U : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ) *ᵥ
        (fun r : Fin (3 * n) ↦ σ r * y (Fin.castLE hN r)) = 0 := by
      ext i
      have hi : ((C * V_mat) *ᵥ y) i = 0 := by
        rw [← Matrix.mulVec_mulVec, hVy, hΔa, Pi.zero_apply]
      change ((U : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ) *ᵥ
        (fun r : Fin (3 * n) ↦ σ r * y (Fin.castLE hN r))) i = 0
      rw [← hi]
      simp only [Matrix.mulVec, dotProduct]
      rw [← e_col.sum_comp, Fintype.sum_sum_type]
      have hsum_inr :
          ∑ j : Fin m, (C * V_mat) i (e_col (Sum.inr j)) * y (e_col (Sum.inr j)) = 0 := by
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        have h0 := hCV i (Sum.inr j)
        simp only [Matrix.fromRows_mul, Matrix.zero_mul, Matrix.fromRows_apply_inr,
          Matrix.zero_apply] at h0
        rw [h0, zero_mul]
      rw [hsum_inr, add_zero]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [hCV i (Sum.inl r), h_ecol_inl r]
      simp only [Matrix.fromRows_mul, Matrix.fromRows_apply_inl, Matrix.diagonal_mul,
        Matrix.transpose_apply]
      ring
    have hU_left : (U : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ)ᵀ *
        (U : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ) = 1 :=
      (Matrix.mem_orthogonalGroup_iff' _ _).mp U.property
    have hσy : ∀ r : Fin (3 * n), σ r * y (Fin.castLE hN r) = 0 := by
      have h0 := congrArg ((U : Matrix (Fin (3 * n)) (Fin (3 * n)) ℝ)ᵀ *ᵥ ·) hUy
      rw [Matrix.mulVec_mulVec, hU_left, Matrix.one_mulVec, Matrix.mulVec_zero] at h0
      exact congrFun h0
    have hy_inl : ∀ r : Fin (3 * n), y (Fin.castLE hN r) = 0 := fun r ↦
      (mul_eq_zero.mp (hσy r)).resolve_left (hσ_nz r)
    refine ⟨fun j : Fin m ↦ y (trailingColIdx hN j), ?_⟩
    rw [← hVy]
    ext k
    simp only [V, trailingOrthogonalCols, Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← e_col.sum_comp, Fintype.sum_sum_type]
    have hsum_inl :
        ∑ r : Fin (3 * n), V_mat k (e_col (Sum.inl r)) * y (e_col (Sum.inl r)) = 0 := by
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [h_ecol_inl r, hy_inl r, mul_zero]
    rw [hsum_inl, zero_add]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [h_ecol_inr j]

end SVDParameterization

end Papers.arxiv_2609_20399
