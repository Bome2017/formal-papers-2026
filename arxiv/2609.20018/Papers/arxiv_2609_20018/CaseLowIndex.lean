module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Cao, Bin Zhou, Guang-Ren Duan,
   "Determination of the output injection of invertible linear systems for guaranteeing a
   regular relative degree", arXiv:2609.20018, https://arxiv.org/abs/2609.20018. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.MimoRelativeDegree
public import PaperLib.Optimization.Control.MimoInvertibility
public import PaperLib.Optimization.Control.MimoOutputTransform
public import PaperLib.Optimization.Control.MorseNormalForm
public import Papers.arxiv_2609_20018.BlockSlice
public import Papers.arxiv_2609_20018.Operators

/-!
# Minimal Invertibility Index `n_i^*` and the Low-Index Cases (`n_i^* = 1, 2`)

This module formalizes the minimal invertibility index `nSharp` (`n_i^*`), Proposition 1
(regularizability via output injection and output transformation iff invertible), Remark 4
relating `n_oc^*` and `n_i^*` together with its Appendix proofs, Proposition 2 (`n_i^* = 1`),
Lemma 7 and Proposition 3 (`n_i^* = 2`), Theorem 1 (decoupling of `T_y` and `L` when
`n_i^* = 2`), and Proposition 4 from Cao, Zhou, and Duan (*Determination of the output injection
of invertible linear systems for guaranteeing a regular relative degree*).

## Source correspondence

- `\label{thm: invertible and Morse form}` (Proposition 1):
  `Papers.arxiv_2609_20018.exists_outputInjection_hasRegularRelativeDegree_iff`.
- Minimal invertibility index `n_i^*`: `Papers.arxiv_2609_20018.nSharp`,
  `Papers.arxiv_2609_20018.nSharp_def`, `Papers.arxiv_2609_20018.nSharp_zero`,
  `Papers.arxiv_2609_20018.one_le_nSharp`, `Papers.arxiv_2609_20018.nSharp_le`,
  `Papers.arxiv_2609_20018.nSharp_pos_of_pos`,
  `Papers.arxiv_2609_20018.invertibilityIndex_nSharp_eq`,
  `Papers.arxiv_2609_20018.invertibilityIndex_lt_of_lt_nSharp`,
  `Papers.arxiv_2609_20018.invertibilityIndex_eq_of_nSharp_pos`,
  `Papers.arxiv_2609_20018.nSharp_add_mul_right`, `Papers.arxiv_2609_20018.nSharp_mul_left`,
  `Papers.arxiv_2609_20018.nSharp_eq_min_of_isInvertibleMimoSystem`,
  `Papers.arxiv_2609_20018.nSharp_pos_of_isInvertibleMimoSystem`,
  `Papers.arxiv_2609_20018.isInvertibleMimoSystem_of_nSharp_pos`,
  `Papers.arxiv_2609_20018.nSharp_pos_iff_isInvertibleMimoSystem`.
- `\label{rmk: n* and nsharp}` (Remark 4, Items 1-4 and Appendix proofs):
  `Papers.arxiv_2609_20018.rmk4_item1_outputControllabilityIndex_eq_nSharp`,
  `Papers.arxiv_2609_20018.rmk4_item2_outputControllabilityIndex_add_mul_right_eq_nSharp`,
  `Papers.arxiv_2609_20018.rmk4_item3_outputControllabilityIndex_le_nSharp`,
  `Papers.arxiv_2609_20018.outputControllabilityIndex_eq_two_of_nSharp_eq_two`.
- Proposition 2 (`n_i^* = 1`):
  `Papers.arxiv_2609_20018.hasRegularRelativeDegree_of_nSharp_eq_one`,
  `Papers.arxiv_2609_20018.hasRegularRelativeDegreeWith_of_nSharp_eq_one`.
- `\label{thm: if nsharp=2 then n*=2}` (Lemma 7):
  `Papers.arxiv_2609_20018.outputControllabilityIndex_eq_two_of_nSharp_eq_two`.
- `\label{thm:ifnsharp=2}` (Proposition 3):
  `Papers.arxiv_2609_20018.rank_invertibilityMatrix_two_eq_of_nSharp_eq_two`,
  `Papers.arxiv_2609_20018.exists_hasRegularRelativeDegree_mul_left_of_nSharp_eq_two`.
- `\label{thm: (A,B,TyC) and (A+LC,B,TyC), Ty the same}` (Theorem 1):
  `Papers.arxiv_2609_20018.hasRegularRelativeDegree_mul_left_iff_add_mul_right_of_nSharp_eq_two`
  and `hasRegularRelativeDegreeWith_mul_left_iff_add_mul_right_of_nSharp_eq_two`.
- `\label{thm: nsharp=2 Ty L no}` (Proposition 4):
  `Papers.arxiv_2609_20018.hasRegularRelativeDegree_add_mul_right_iff_of_nSharp_eq_two`.

All declarations live in `namespace Papers.arxiv_2609_20018` and rely only on standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

namespace Papers.arxiv_2609_20018

open scoped Matrix BigOperators

public section

/-! ### 1. Minimal Invertibility Index `n_i^*` -/

/-- The minimal invertibility index `n_i^*(A, B, C)`, defined as the least `1 ≤ i ≤ n` such that
`Matrix.invertibilityIndex A B C i = m` (and `0` if no such `i` exists). -/
noncomputable def nSharp {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) : ℕ :=
  sInf { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m }

/-- Definitional unfolding of `nSharp`. -/
theorem nSharp_def {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    nSharp A B C =
      sInf { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m } := by
  unfold nSharp; rfl

/-- Every invertibility index of a square MIMO system is bounded above by `m`. -/
theorem invertibilityIndex_le {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (i : ℕ) :
    Matrix.invertibilityIndex A B C i ≤ m := by
  rcases i with _ | k
  · rw [Matrix.invertibilityIndex_zero]
    exact Nat.zero_le m
  · rw [Matrix.finrank_comap_weaklyUnobservableStep]
    exact Nat.sub_le m _

/-- When `0 < n` and `Matrix.invertibilityIndex A B C n = m`, the minimal invertibility index is
at least `1`. -/
theorem one_le_nSharp {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hn : 0 < n)
    (hidx : Matrix.invertibilityIndex A B C n = m) :
    1 ≤ nSharp A B C := by
  have hne :
      { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m }.Nonempty :=
    ⟨n, hn, le_rfl, hidx⟩
  rw [nSharp_def]
  exact (Nat.sInf_mem hne).1

/-- When `0 < n` and `Matrix.invertibilityIndex A B C n = m`, the minimal invertibility index is
strictly positive. -/
theorem nSharp_pos_of_pos {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hn : 0 < n)
    (hidx : Matrix.invertibilityIndex A B C n = m) :
    0 < nSharp A B C :=
  one_le_nSharp hn hidx

/-- Any `1 ≤ i ≤ n` at which `Matrix.invertibilityIndex A B C i = m` bounds `nSharp A B C` from
above. -/
theorem nSharp_le {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {i : ℕ} (hi1 : 1 ≤ i) (hin : i ≤ n)
    (hidx : Matrix.invertibilityIndex A B C i = m) :
    nSharp A B C ≤ i := by
  rw [nSharp_def]
  exact Nat.sInf_le ⟨hi1, hin, hidx⟩

/-- The minimal invertibility index is always at most `n`. -/
theorem nSharp_le_self {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    nSharp A B C ≤ n := by
  rw [nSharp_def]
  set S : Set ℕ := { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m }
  by_cases hS : S.Nonempty
  · exact (Nat.sInf_mem hS).2.1
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, Nat.sInf_empty]
    exact Nat.zero_le n

/-- When `n = 0`, `nSharp A B C = 0`. -/
@[simp]
theorem nSharp_zero {m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin 0) (Fin 0) K) (B : Matrix (Fin 0) (Fin m) K)
    (C : Matrix (Fin m) (Fin 0) K) :
    nSharp A B C = 0 :=
  Nat.eq_zero_of_le_zero (nSharp_le_self A B C)

/-- When `Matrix.invertibilityIndex A B C n = m`, the invertibility index evaluated at
`nSharp A B C` equals `m`. -/
theorem invertibilityIndex_nSharp_eq {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hidx : Matrix.invertibilityIndex A B C n = m) :
    Matrix.invertibilityIndex A B C (nSharp A B C) = m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Matrix.invertibilityIndex_zero] at hidx
    subst hidx
    rw [nSharp_zero, Matrix.invertibilityIndex_zero]
  · have hne :
        { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m }.Nonempty :=
      ⟨n, hn, le_rfl, hidx⟩
    rw [nSharp_def]
    exact (Nat.sInf_mem hne).2.2

/-- Every `k` with `1 ≤ k < nSharp A B C` satisfies `Matrix.invertibilityIndex A B C k < m`. -/
theorem invertibilityIndex_lt_of_lt_nSharp {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {k : ℕ} (hk1 : 1 ≤ k) (hk : k < nSharp A B C) :
    Matrix.invertibilityIndex A B C k < m := by
  have hkn : k ≤ n := hk.le.trans (nSharp_le_self A B C)
  have hne : Matrix.invertibilityIndex A B C k ≠ m := fun heq ↦ by
    have hle := nSharp_le hk1 hkn heq
    omega
  exact lt_of_le_of_ne (invertibilityIndex_le A B C k) hne

/-- Every `k ≥ nSharp A B C` reaches `Matrix.invertibilityIndex A B C k = m` when
`Matrix.invertibilityIndex A B C n = m`. -/
theorem invertibilityIndex_eq_of_nSharp_le {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hidx : Matrix.invertibilityIndex A B C n = m)
    {k : ℕ} (hk : nSharp A B C ≤ k) :
    Matrix.invertibilityIndex A B C k = m :=
  le_antisymm (invertibilityIndex_le A B C k)
    ((invertibilityIndex_nSharp_eq hidx).symm.trans_le
      (Matrix.invertibilityIndex_mono A B C hk))

/-- Minimality characterization: if `1 ≤ k ≤ n`, `invertibilityIndex A B C k = m`, and
`k ≤ nSharp A B C`, then `nSharp A B C = k`. -/
theorem nSharp_eq_of_le {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    (hidx : Matrix.invertibilityIndex A B C k = m) (hle : k ≤ nSharp A B C) :
    nSharp A B C = k :=
  le_antisymm (nSharp_le hk1 hkn hidx) hle

/-- Invertibility indices are invariant under output injection `A ↦ A + L * C`. -/
theorem invertibilityIndex_add_mul_right {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K) (i : ℕ) :
    Matrix.invertibilityIndex (A + L * C) B C i = Matrix.invertibilityIndex A B C i := by
  rcases i with _ | k
  · simp only [Matrix.invertibilityIndex_zero]
  · simp only [Matrix.invertibilityIndex_succ, Matrix.rank_invertibilityMatrix_add_mul_right]

/-- The minimal invertibility index `nSharp` is invariant under output injection `A ↦ A + L * C`.
-/
theorem nSharp_add_mul_right {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K) :
    nSharp (A + L * C) B C = nSharp A B C := by
  simp only [nSharp_def, invertibilityIndex_add_mul_right]

/-- Invertibility indices are invariant under left output multiplication `C ↦ Ty * C` with
`IsUnit Ty.det`. -/
theorem invertibilityIndex_mul_left {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det)
    (i : ℕ) :
    Matrix.invertibilityIndex A B (Ty * C) i = Matrix.invertibilityIndex A B C i := by
  have hrank : ∀ j : ℕ,
      (Matrix.invertibilityMatrix A B (Ty * C) j).rank =
        (Matrix.invertibilityMatrix A B C j).rank := fun j ↦ by
    have h1_n : (1 : Matrix (Fin n) (Fin n) K)⁻¹ = 1 :=
      Matrix.inv_eq_left_inv (Matrix.one_mul 1)
    have h1_m : (1 : Matrix (Fin m) (Fin m) K)⁻¹ = 1 :=
      Matrix.inv_eq_left_inv (Matrix.one_mul 1)
    have h := Matrix.rank_invertibilityMatrix_equiv A B C
      (1 : Matrix (Fin n) (Fin n) K) (1 : Matrix (Fin m) (Fin m) K) Ty
      (by simp) (by simp) hTy j
    simpa only [Matrix.one_mul, h1_n, h1_m, Matrix.mul_one] using h
  rcases i with _ | k
  · simp only [Matrix.invertibilityIndex_zero]
  · simp only [Matrix.invertibilityIndex_succ, hrank]

/-- The minimal invertibility index `nSharp` is invariant under invertible output transformation
`C ↦ Ty * C`. -/
theorem nSharp_mul_left {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) :
    nSharp A B (Ty * C) = nSharp A B C := by
  simp only [nSharp_def, invertibilityIndex_mul_left _ _ _ hTy]

/-- Over an infinite field, for any invertible system with `0 < n`, `nSharp A B C` is the least
element of `{ i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m }`. -/
theorem isLeast_nSharp_of_isInvertibleMimoSystem {n m : ℕ} {K : Type*} [Field K] [Infinite K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hn : 0 < n)
    (hinv : Matrix.IsInvertibleMimoSystem A B C) :
    IsLeast { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m }
      (nSharp A B C) := by
  have hidx : Matrix.invertibilityIndex A B C n = m :=
    (Matrix.isInvertibleMimoSystem_iff_invertibilityIndex_eq A B C).mp hinv
  refine ⟨⟨one_le_nSharp hn hidx, nSharp_le_self A B C, invertibilityIndex_nSharp_eq hidx⟩,
    fun i hi ↦ nSharp_le hi.1 hi.2.1 hi.2.2⟩

/-- Over an infinite field, for any invertible system with `0 < n`, `nSharp A B C` equals the
minimum of `{ i ∈ {1, ..., n} | Matrix.invertibilityIndex A B C i = m }`. -/
theorem nSharp_eq_min_of_isInvertibleMimoSystem {n m : ℕ} {K : Type*} [Field K] [Infinite K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hn : 0 < n)
    (hinv : Matrix.IsInvertibleMimoSystem A B C) :
    (nSharp A B C : WithTop ℕ) =
      ((Finset.Icc 1 n).filter (fun i ↦ Matrix.invertibilityIndex A B C i = m)).min := by
  have hleast := isLeast_nSharp_of_isInvertibleMimoSystem hn hinv
  set S : Finset ℕ :=
    (Finset.Icc 1 n).filter (fun i ↦ Matrix.invertibilityIndex A B C i = m)
  have hmem : nSharp A B C ∈ S := by
    simp only [S, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨⟨hleast.1.1, hleast.1.2.1⟩, hleast.1.2.2⟩
  symm
  refine le_antisymm (Finset.min_le hmem) (Finset.le_min fun i hi ↦ ?_)
  simp only [S, Finset.mem_filter, Finset.mem_Icc] at hi
  exact WithTop.coe_le_coe.mpr (hleast.2 ⟨hi.1.1, hi.1.2, hi.2⟩)

/-- Whenever `0 < nSharp A B C`, the order-`n` invertibility index equals `m`. -/
theorem invertibilityIndex_eq_of_nSharp_pos {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hpos : 0 < nSharp A B C) :
    Matrix.invertibilityIndex A B C n = m := by
  have hne :
      { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m }.Nonempty := by
    by_contra h
    rw [nSharp_def, Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at hpos
    omega
  have hmem := Nat.sInf_mem hne
  rw [← nSharp_def A B C] at hmem
  exact le_antisymm (invertibilityIndex_le A B C n)
    (hmem.2.2.symm.trans_le (Matrix.invertibilityIndex_mono A B C hmem.2.1))

/-- Over an infinite field, an invertible system with `0 < n` has `0 < nSharp A B C`. -/
theorem nSharp_pos_of_isInvertibleMimoSystem {n m : ℕ} {K : Type*} [Field K] [Infinite K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hn : 0 < n)
    (hinv : Matrix.IsInvertibleMimoSystem A B C) :
    0 < nSharp A B C :=
  nSharp_pos_of_pos hn
    ((Matrix.isInvertibleMimoSystem_iff_invertibilityIndex_eq A B C).mp hinv)

/-- Over an infinite field, `0 < nSharp A B C` implies `(A, B, C)` is invertible. -/
theorem isInvertibleMimoSystem_of_nSharp_pos {n m : ℕ} {K : Type*} [Field K] [Infinite K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hpos : 0 < nSharp A B C) :
    Matrix.IsInvertibleMimoSystem A B C :=
  (Matrix.isInvertibleMimoSystem_iff_invertibilityIndex_eq A B C).mpr
    (invertibilityIndex_eq_of_nSharp_pos hpos)

/-- Over an infinite field, when `0 < n`, `0 < nSharp A B C` characterizes invertibility. -/
theorem nSharp_pos_iff_isInvertibleMimoSystem {n m : ℕ} {K : Type*} [Field K] [Infinite K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hn : 0 < n) :
    0 < nSharp A B C ↔ Matrix.IsInvertibleMimoSystem A B C :=
  ⟨isInvertibleMimoSystem_of_nSharp_pos, nSharp_pos_of_isInvertibleMimoSystem hn⟩

/-! ### 2. Proposition 1: Invertibility and Regularizability by Output Injection -/

/-- A square MIMO system `(A, B, C)` over `ℝ` admits an output injection `L` and an invertible
output transformation `Ty` such that `(A + L * C, B, Ty * C)` has regular relative degree if and
only if `(A, B, C)` is invertible. -/
theorem exists_outputInjection_hasRegularRelativeDegree_iff {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin m) ℝ)
    (C : Matrix (Fin m) (Fin n) ℝ) :
    (∃ (L : Matrix (Fin n) (Fin m) ℝ) (Ty : Matrix (Fin m) (Fin m) ℝ),
      IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C)) ↔
      Matrix.IsInvertibleMimoSystem A B C :=
  Matrix.exists_outputInjection_hasRegularRelativeDegree_iff A B C

/-! ### 3. Remark 4 (`n_oc^*` and `n_i^*`) and Lemma 7 (`n_i^* = 2 ⟹ n_oc^* = 2`) -/

private theorem span_invertibilityMatrix_succ_eq_sup {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    let D1 := Matrix.invertibilityMatrix A B C (k + 1)
    let D0 := Matrix.invertibilityMatrix A B C k
    let O1 := Matrix.outputControllabilityMatrix A B C (k + 1)
    ∃ Φ : (Fin k × Fin m → K) →ₗ[K] (Fin (k + 1) × Fin m → K),
      Function.Injective Φ ∧
      Submodule.span K (Set.range D1.row) =
        (Submodule.span K (Set.range D0.row)).map Φ ⊔ Submodule.span K (Set.range O1.row) := by
  intro D1 D0 O1
  let Φ : (Fin k × Fin m → K) →ₗ[K] (Fin (k + 1) × Fin m → K) :=
    { toFun := fun v (q, c) ↦ Fin.cases 0 (fun q' ↦ v (q', c)) q
      map_add' := fun u v ↦ by
        ext ⟨q, c⟩
        refine Fin.cases (by simp) (fun q' ↦ by simp) q
      map_smul' := fun r v ↦ by
        ext ⟨q, c⟩
        refine Fin.cases (by simp) (fun q' ↦ by simp) q }
  have hΦ_inj : Function.Injective Φ := fun u v huv ↦ by
    ext ⟨q', c⟩
    have h := congr_fun huv (q'.succ, c)
    simpa [Φ] using h
  have hrow_top : ∀ (p : Fin k) (r : Fin m), D1.row (p.castSucc, r) = Φ (D0.row (p, r)) := by
    intro p r
    ext ⟨q, c⟩
    refine Fin.cases ?_ (fun q' ↦ ?_) q
    · simp only [Φ, D1, Matrix.row_apply, Matrix.invertibilityMatrix_def,
        Matrix.skewLowerBlockHankel_succ_castSucc_zero, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.cases_zero]
    · simp only [Φ, D1, D0, Matrix.row_apply, Matrix.invertibilityMatrix_def,
        Matrix.skewLowerBlockHankel_succ_castSucc_succ, LinearMap.coe_mk, AddHom.coe_mk,
        Fin.cases_succ]
  have hrow_bot : ∀ (a : Fin m), D1.row (Fin.last k, a) = O1.row a := by
    intro a
    ext ⟨q, c⟩
    simp only [D1, O1, Matrix.row_apply, Matrix.invertibilityMatrix_apply,
      Matrix.outputControllabilityMatrix_apply, Fin.val_last]
    have hnot : ¬ k + q.1 < k + 1 - 1 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot, show k + q.1 + 1 - (k + 1) = q.1 by omega]
  refine ⟨Φ, hΦ_inj, le_antisymm (Submodule.span_le.mpr ?_) (sup_le ?_ ?_)⟩
  · rintro _ ⟨⟨p, a⟩, rfl⟩
    refine Fin.lastCases ?_ (fun p' ↦ ?_) p
    · rw [hrow_bot a]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, rfl⟩)
    · rw [hrow_top p' a]
      exact Submodule.mem_sup_left
        (Submodule.mem_map_of_mem (Submodule.subset_span ⟨(p', a), rfl⟩))
  · rw [Submodule.map_span]
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨_, ⟨⟨p, a⟩, rfl⟩, rfl⟩
    rw [← hrow_top p a]
    exact Submodule.subset_span ⟨(p.castSucc, a), rfl⟩
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨a, rfl⟩
    rw [← hrow_bot a]
    exact Submodule.subset_span ⟨(Fin.last k, a), rfl⟩

/-- Monotonicity of `rank (Matrix.invertibilityMatrix A B C k)` in `k`. -/
theorem rank_invertibilityMatrix_mono {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    Monotone (fun k ↦ (Matrix.invertibilityMatrix A B C k).rank) := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  obtain ⟨Φ, hΦ_inj, hspan⟩ := span_invertibilityMatrix_succ_eq_sup A B C k
  have hmap :
      Module.finrank K
          ↥(Submodule.span K (Set.range (Matrix.invertibilityMatrix A B C k).row)) =
        Module.finrank K
          ↥((Submodule.span K (Set.range (Matrix.invertibilityMatrix A B C k).row)).map Φ) :=
    (Submodule.equivMapOfInjective Φ hΦ_inj _).finrank_eq
  rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row, hspan, hmap]
  exact Submodule.finrank_mono le_sup_left

/-- The `(k + 1)`-th invertibility index is bounded above by the rank of the `(k + 1)`-th output
controllability matrix. -/
theorem invertibilityIndex_succ_le_rank_outputControllabilityMatrix {n m : ℕ}
    {K : Type*} [Field K] (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    Matrix.invertibilityIndex A B C (k + 1) ≤
      (Matrix.outputControllabilityMatrix A B C (k + 1)).rank := by
  obtain ⟨Φ, hΦ_inj, hspan⟩ := span_invertibilityMatrix_succ_eq_sup A B C k
  have hmap :
      Module.finrank K
          ↥(Submodule.span K (Set.range (Matrix.invertibilityMatrix A B C k).row)) =
        Module.finrank K
          ↥((Submodule.span K (Set.range (Matrix.invertibilityMatrix A B C k).row)).map Φ) :=
    (Submodule.equivMapOfInjective Φ hΦ_inj _).finrank_eq
  have hle :
      (Matrix.invertibilityMatrix A B C (k + 1)).rank ≤
        (Matrix.invertibilityMatrix A B C k).rank +
          (Matrix.outputControllabilityMatrix A B C (k + 1)).rank := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq
      ((Submodule.span K (Set.range (Matrix.invertibilityMatrix A B C k).row)).map Φ)
      (Submodule.span K (Set.range (Matrix.outputControllabilityMatrix A B C (k + 1)).row))
    rw [Matrix.rank_eq_finrank_span_row, Matrix.rank_eq_finrank_span_row,
      Matrix.rank_eq_finrank_span_row, hspan, hmap]
    omega
  rw [Matrix.invertibilityIndex_succ]
  omega

/-- If `Matrix.invertibilityIndex A B C i = m`, then `Matrix.outputControllabilityMatrix A B C i`
has full row rank `m`. -/
theorem rank_outputControllabilityMatrix_eq_of_invertibilityIndex_eq {n m : ℕ}
    {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} {i : ℕ}
    (hidx : Matrix.invertibilityIndex A B C i = m) :
    (Matrix.outputControllabilityMatrix A B C i).rank = m := by
  rcases i with _ | k
  · simp only [Matrix.invertibilityIndex_zero] at hidx
    subst hidx
    simp only [Matrix.outputControllabilityMatrix_zero, Matrix.rank_zero]
  · refine le_antisymm (Matrix.rank_outputControllabilityMatrix_le A B C (k + 1)) ?_
    conv_lhs => rw [← hidx]
    exact invertibilityIndex_succ_le_rank_outputControllabilityMatrix A B C k

private theorem sum_invertibilityIndex_eq_rank {n m : ℕ} {K : Type*} [Field K]
    (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (k : ℕ) :
    ∑ j : Fin k, Matrix.invertibilityIndex A B C (j.1 + 1) =
      (Matrix.invertibilityMatrix A B C k).rank := by
  induction k with
  | zero => simp [Matrix.invertibilityMatrix_zero]
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, Matrix.invertibilityIndex_succ]
    have hle : (Matrix.invertibilityMatrix A B C k).rank ≤
        (Matrix.invertibilityMatrix A B C (k + 1)).rank :=
      rank_invertibilityMatrix_mono A B C (Nat.le_succ k)
    omega

/-- If `(A, B, C)` satisfies the order-`n` output-transformation rank criterion, then
`nSharp A B C = Matrix.outputControllabilityIndex A B C`. -/
theorem rmk4_item1_outputControllabilityIndex_eq_nSharp {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K}
    (hZhou :
      (Matrix.invertibilityMatrix A B C n).rank =
        ∑ j : Fin n, (Matrix.outputControllabilityMatrix A B C (j.1 + 1)).rank ∧
      (Matrix.outputControllabilityMatrix A B C n).rank = m) :
    nSharp A B C = Matrix.outputControllabilityIndex A B C := by
  have hsum_eq :
      ∑ j : Fin n, Matrix.invertibilityIndex A B C (j.1 + 1) =
        ∑ j : Fin n, (Matrix.outputControllabilityMatrix A B C (j.1 + 1)).rank := by
    rw [sum_invertibilityIndex_eq_rank, hZhou.1]
  have hidx_eq : ∀ j : Fin n,
      Matrix.invertibilityIndex A B C (j.1 + 1) =
        (Matrix.outputControllabilityMatrix A B C (j.1 + 1)).rank :=
    fun j ↦ (Finset.sum_eq_sum_iff_of_le fun j' _ ↦
      invertibilityIndex_succ_le_rank_outputControllabilityMatrix A B C j'.1).mp
      hsum_eq j (Finset.mem_univ j)
  rw [nSharp_def, Matrix.outputControllabilityIndex_def]
  congr 1
  ext i
  refine and_congr_right fun hi1 ↦ and_congr_right fun hin ↦ ?_
  have hlt : i - 1 < n := by omega
  have heq := hidx_eq ⟨i - 1, hlt⟩
  have hisucc : i - 1 + 1 = i := by omega
  rw [hisucc] at heq
  rw [heq]

/-- If an output injection `L` and invertible output transformation `Ty` give regular relative
degree to `(A + L * C, B, Ty * C)`, then
`Matrix.outputControllabilityIndex (A + L * C) B C = nSharp A B C`. -/
theorem rmk4_item2_outputControllabilityIndex_add_mul_right_eq_nSharp {n m : ℕ} {K : Type*}
    [Field K] (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) (L : Matrix (Fin n) (Fin m) K)
    (hreg : ∃ Ty : Matrix (Fin m) (Fin m) K,
      IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C)) :
    Matrix.outputControllabilityIndex (A + L * C) B C = nSharp A B C := by
  have hZhou := (Matrix.hasRegularRelativeDegree_mul_left_iff_rank (A + L * C) B C).mp hreg
  rw [← rmk4_item1_outputControllabilityIndex_eq_nSharp hZhou, nSharp_add_mul_right]

/-- If `Matrix.invertibilityIndex A B C n = m`, then
`Matrix.outputControllabilityIndex A B C ≤ nSharp A B C`. -/
theorem rmk4_item3_outputControllabilityIndex_le_nSharp {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (hidx : Matrix.invertibilityIndex A B C n = m) :
    Matrix.outputControllabilityIndex A B C ≤ nSharp A B C := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (Matrix.outputControllabilityIndex_le_self A B C).trans (Nat.zero_le _)
  · exact Matrix.outputControllabilityIndex_le (one_le_nSharp hn hidx) (nSharp_le_self A B C)
      (rank_outputControllabilityMatrix_eq_of_invertibilityIndex_eq
        (invertibilityIndex_nSharp_eq hidx))

/-- The rank of `Matrix.outputControllabilityMatrix A B C 1` equals
`Matrix.invertibilityIndex A B C 1`. -/
theorem rank_outputControllabilityMatrix_one_eq_invertibilityIndex_one {n m : ℕ} {K : Type*}
    [Field K] (A : Matrix (Fin n) (Fin n) K) (B : Matrix (Fin n) (Fin m) K)
    (C : Matrix (Fin m) (Fin n) K) :
    (Matrix.outputControllabilityMatrix A B C 1).rank = Matrix.invertibilityIndex A B C 1 := by
  have hre1 :
      (Matrix.outputControllabilityMatrix A B C 1).reindex (Equiv.refl (Fin m))
        (Equiv.uniqueProd (Fin m) (Fin 1)) = C * B := by
    ext i j
    simp [Matrix.outputControllabilityMatrix_apply]
  have hre2 :
      (Matrix.invertibilityMatrix A B C 1).reindex (Equiv.uniqueProd (Fin m) (Fin 1))
        (Equiv.uniqueProd (Fin m) (Fin 1)) = C * B := by
    ext i j
    simp [Matrix.invertibilityMatrix_apply]
  rw [Matrix.invertibilityIndex_succ, Matrix.invertibilityMatrix_zero, Matrix.rank_zero,
    Nat.sub_zero, ← Matrix.rank_reindex (Equiv.refl (Fin m))
      (Equiv.uniqueProd (Fin m) (Fin 1)) (Matrix.outputControllabilityMatrix A B C 1),
    ← Matrix.rank_reindex (Equiv.uniqueProd (Fin m) (Fin 1))
      (Equiv.uniqueProd (Fin m) (Fin 1)) (Matrix.invertibilityMatrix A B C 1),
    hre1, hre2]

private theorem two_le_n_and_invertibilityIndex_two_eq_of_nSharp_eq_two {n m : ℕ} {K : Type*}
    [Field K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h2 : nSharp A B C = 2) :
    2 ≤ n ∧ Matrix.invertibilityIndex A B C 2 = m ∧ Matrix.invertibilityIndex A B C 1 < m := by
  have hne :
      { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m }.Nonempty := by
    by_contra h
    rw [nSharp_def, Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at h2
    omega
  have hmem :
      nSharp A B C ∈ { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m } := by
    rw [nSharp_def]
    exact Nat.sInf_mem hne
  rw [h2] at hmem
  exact ⟨hmem.2.1, hmem.2.2, invertibilityIndex_lt_of_lt_nSharp le_rfl (by omega)⟩

/-- If `nSharp A B C = 2`, then `Matrix.outputControllabilityIndex A B C = 2`. -/
theorem outputControllabilityIndex_eq_two_of_nSharp_eq_two {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h2 : nSharp A B C = 2) :
    Matrix.outputControllabilityIndex A B C = 2 := by
  obtain ⟨hn2, hidx2, hidx1⟩ := two_le_n_and_invertibilityIndex_two_eq_of_nSharp_eq_two h2
  have hrank2 : (Matrix.outputControllabilityMatrix A B C 2).rank = m :=
    rank_outputControllabilityMatrix_eq_of_invertibilityIndex_eq hidx2
  have hrank_n : (Matrix.outputControllabilityMatrix A B C n).rank = m :=
    le_antisymm (Matrix.rank_outputControllabilityMatrix_le A B C n)
      (hrank2.symm.trans_le (Matrix.rank_outputControllabilityMatrix_mono A B C hn2))
  have h1_le : 1 ≤ Matrix.outputControllabilityIndex A B C :=
    Matrix.one_le_outputControllabilityIndex (by omega) hrank_n
  have h_le2 : Matrix.outputControllabilityIndex A B C ≤ 2 :=
    Matrix.outputControllabilityIndex_le (by omega) hn2 hrank2
  have hne1 : Matrix.outputControllabilityIndex A B C ≠ 1 := by
    intro h1
    have hrank1 := Matrix.rank_outputControllabilityMatrix_outputControllabilityIndex_eq hrank_n
    rw [h1, rank_outputControllabilityMatrix_one_eq_invertibilityIndex_one] at hrank1
    omega
  omega

/-! ### 4. Proposition 2 (`n_i^* = 1`) and Proposition 3 (`n_i^* = 2`) -/

/-- If `nSharp A B C = 1`, then `(A, B, C)` has regular relative degree `(1, ..., 1)`. -/
theorem hasRegularRelativeDegreeWith_of_nSharp_eq_one {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h1 : nSharp A B C = 1) :
    Matrix.HasRegularRelativeDegreeWith A B C (fun _ ↦ 1) := by
  have hne :
      { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m }.Nonempty := by
    by_contra h
    rw [nSharp_def, Set.not_nonempty_iff_eq_empty.mp h, Nat.sInf_empty] at h1
    omega
  have hmem :
      nSharp A B C ∈ { i : ℕ | 1 ≤ i ∧ i ≤ n ∧ Matrix.invertibilityIndex A B C i = m } := by
    rw [nSharp_def]
    exact Nat.sInf_mem hne
  rw [h1] at hmem
  exact Matrix.hasRegularRelativeDegree_of_invertibilityIndex_one
    (Nat.lt_of_lt_of_le Nat.zero_lt_one hmem.2.1) hmem.2.2

/-- If `nSharp A B C = 1`, then `(A, B, C)` has regular relative degree. -/
theorem hasRegularRelativeDegree_of_nSharp_eq_one {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h1 : nSharp A B C = 1) :
    Matrix.HasRegularRelativeDegree A B C :=
  (Matrix.hasRegularRelativeDegree_iff _ _ _).mpr
    ⟨fun _ ↦ 1, hasRegularRelativeDegreeWith_of_nSharp_eq_one h1⟩

/-- If `nSharp A B C = 2`, then `(A, B, C)` satisfies the rank criterion at order `2` and order
`n`. -/
theorem rank_invertibilityMatrix_two_eq_of_nSharp_eq_two {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h2 : nSharp A B C = 2) :
    (Matrix.invertibilityMatrix A B C 2).rank =
        (Matrix.outputControllabilityMatrix A B C 1).rank +
          (Matrix.outputControllabilityMatrix A B C 2).rank ∧
      (Matrix.outputControllabilityMatrix A B C n).rank = m := by
  obtain ⟨hn2, hidx2, -⟩ := two_le_n_and_invertibilityIndex_two_eq_of_nSharp_eq_two h2
  have hrank2 : (Matrix.outputControllabilityMatrix A B C 2).rank = m :=
    rank_outputControllabilityMatrix_eq_of_invertibilityIndex_eq hidx2
  have hrank_n : (Matrix.outputControllabilityMatrix A B C n).rank = m :=
    le_antisymm (Matrix.rank_outputControllabilityMatrix_le A B C n)
      (hrank2.symm.trans_le (Matrix.rank_outputControllabilityMatrix_mono A B C hn2))
  have hmono : (Matrix.invertibilityMatrix A B C 1).rank ≤
      (Matrix.invertibilityMatrix A B C 2).rank :=
    rank_invertibilityMatrix_mono A B C (by omega)
  have hidx2' :
      (Matrix.invertibilityMatrix A B C 2).rank -
        (Matrix.invertibilityMatrix A B C 1).rank = m := by
    simpa only [Matrix.invertibilityIndex_succ] using hidx2
  have h1_eq : (Matrix.invertibilityMatrix A B C 1).rank =
      (Matrix.outputControllabilityMatrix A B C 1).rank := by
    rw [rank_outputControllabilityMatrix_one_eq_invertibilityIndex_one,
      Matrix.invertibilityIndex_succ, Matrix.invertibilityMatrix_zero, Matrix.rank_zero,
      Nat.sub_zero]
  refine ⟨?_, hrank_n⟩
  omega

/-- Whenever `nSharp A B C = 2`, there exists an invertible output transformation `Ty` such that
`(A, B, Ty * C)` has regular relative degree (without any output injection). -/
theorem exists_hasRegularRelativeDegree_mul_left_of_nSharp_eq_two {n m : ℕ} {K : Type*} [Field K]
    {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h2 : nSharp A B C = 2) :
    ∃ Ty : Matrix (Fin m) (Fin m) K,
      IsUnit Ty.det ∧ Matrix.HasRegularRelativeDegree A B (Ty * C) := by
  obtain ⟨hrank_eq, hrank_n⟩ := rank_invertibilityMatrix_two_eq_of_nSharp_eq_two h2
  have hnoc : Matrix.outputControllabilityIndex A B C = 2 :=
    outputControllabilityIndex_eq_two_of_nSharp_eq_two h2
  refine (Matrix.hasRegularRelativeDegree_mul_left_iff_rank_outputControllabilityIndex
    A B C).mpr ⟨?_, hrank_n⟩
  rw [hnoc, Fin.sum_univ_two]
  exact hrank_eq

/-! ### 5. Theorem 1 and Proposition 4 (`n_i^* = 2`) -/

private theorem row_ne_zero_of_rank_eq_height {m : ℕ} {ρ : Type*} [Fintype ρ]
    {K : Type*} [Field K] (M : Matrix (Fin m) ρ K) (hrank : M.rank = m) (i : Fin m) :
    M.row i ≠ 0 := by
  intro hrow0
  have hsub : M.rank ≤ (Finset.univ.erase i : Finset (Fin m)).card := by
    apply Matrix.rank_le_card_of_support_subset
    intro j hj
    simp only [Finset.coe_erase, Set.mem_sdiff, Finset.mem_coe, Finset.mem_univ,
      Set.mem_singleton_iff, true_and]
    intro hji
    subst hji
    exact hj hrow0
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_fin] at hsub
  have hm : 0 < m := Fin.pos i
  omega

private theorem hasRegularRelativeDegreeWith_add_mul_right_of_nSharp_eq_two {n m : ℕ} {K : Type*}
    [Field K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h2 : nSharp A B C = 2)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) (L : Matrix (Fin n) (Fin m) K)
    {r : Fin m → ℕ} (hr : Matrix.HasRegularRelativeDegreeWith A B (Ty * C) r) :
    Matrix.HasRegularRelativeDegreeWith (A + L * C) B (Ty * C) r := by
  obtain ⟨hrdeg, hdet⟩ := (Matrix.hasRegularRelativeDegreeWith_iff _ _ _ _).mp hr
  rw [Matrix.hasMimoRelativeDegree_iff] at hrdeg
  obtain ⟨_, hidx2, _⟩ := two_le_n_and_invertibilityIndex_two_eq_of_nSharp_eq_two h2
  have hrank2 : (Matrix.outputControllabilityMatrix A B (Ty * C) 2).rank = m := by
    rw [Matrix.rank_outputControllabilityMatrix_mul_left A B C hTy 2]
    exact rank_outputControllabilityMatrix_eq_of_invertibilityIndex_eq hidx2
  have hr_one_two : ∀ i : Fin m, r i = 1 ∨ r i = 2 := fun i ↦ by
    have hri := (Matrix.hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hrdeg i)
    have hle2 : r i ≤ 2 := by
      by_contra hgt
      have hrow0 : (Matrix.outputControllabilityMatrix A B (Ty * C) 2).row i = 0 := by
        ext ⟨q, c⟩
        rw [Matrix.row_apply, Matrix.outputControllabilityMatrix_apply]
        exact congr_fun (hri.2.2.1 q.1 (by have := q.2; omega)) c
      exact row_ne_zero_of_rank_eq_height _ hrank2 i hrow0
    have h1 := hri.1
    omega
  let M : Matrix (Fin m) (Fin m) K := Ty * C * L * Ty⁻¹
  let N : Matrix (Fin m) (Fin m) K :=
    Matrix.of fun i k ↦ if r i = 2 ∧ r k = 1 then M i k else 0
  have hNN : N * N = 0 := by
    ext i j
    rw [Matrix.mul_apply, Matrix.zero_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp only [N, Matrix.of_apply]
    split_ifs with h1 h2'
    · exfalso; omega
    · simp only [mul_zero]
    · simp only [zero_mul]
    · simp only [zero_mul]
  have hunit_N : IsUnit (1 + N).det := by
    have hmul : (1 + N) * (1 - N) = 1 := by
      calc
        (1 + N) * (1 - N) = (1 : Matrix (Fin m) (Fin m) K) + N - (N + N * N) := by
          simp only [mul_sub, add_mul, Matrix.one_mul, Matrix.mul_one]
        _ = 1 := by rw [hNN, add_zero, add_sub_cancel_right]
    exact IsUnit.of_mul_eq_one (1 - N).det (by rw [← Matrix.det_mul, hmul, Matrix.det_one])
  have hCB_eq : (Ty * C) * (A + L * C) ^ 0 * B = (Ty * C) * B := by
    simp only [pow_zero, Matrix.mul_one]
  have hCAB_eq : (Ty * C) * (A + L * C) ^ 1 * B = (Ty * C) * A * B + M * ((Ty * C) * B) := by
    rw [pow_one, Matrix.mul_add, Matrix.add_mul]
    congr 1
    calc
      (Ty * C) * (L * C) * B = Ty * C * L * (1 : Matrix (Fin m) (Fin m) K) * C * B := by
        simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = Ty * C * L * (Ty⁻¹ * Ty) * C * B := by
        rw [Matrix.nonsing_inv_mul Ty hTy]
      _ = M * ((Ty * C) * B) := by
        simp only [M, Matrix.mul_assoc]
  have hcoupl_eq :
      Matrix.mimoCouplingMatrix (A + L * C) B (Ty * C) r =
        (1 + N) * Matrix.mimoCouplingMatrix A B (Ty * C) r := by
    ext i j
    rw [Matrix.mimoCouplingMatrix_apply]
    conv_rhs => rw [Matrix.mul_apply]
    rcases hr_one_two i with hri1 | hri2
    · have hrowN : ∀ k : Fin m, (1 + N) i k = (1 : Matrix (Fin m) (Fin m) K) i k := fun k ↦ by
        simp only [Matrix.add_apply, N, Matrix.of_apply, hri1]
        simp
      simp only [hrowN, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
      rw [hri1, Nat.sub_self, hCB_eq, Matrix.mimoCouplingMatrix_apply, hri1, Nat.sub_self,
        pow_zero, Matrix.mul_one]
    · have hsub1 : r i - 1 = 1 := by omega
      rw [hsub1, hCAB_eq, Matrix.add_apply]
      have hD_i : (Matrix.mimoCouplingMatrix A B (Ty * C) r) i j = ((Ty * C) * A * B) i j := by
        rw [Matrix.mimoCouplingMatrix_apply, hsub1, pow_one]
      have hmul_sum :
          (∑ k : Fin m, (1 + N) i k * Matrix.mimoCouplingMatrix A B (Ty * C) r k j) =
            Matrix.mimoCouplingMatrix A B (Ty * C) r i j +
              ∑ k : Fin m, N i k * Matrix.mimoCouplingMatrix A B (Ty * C) r k j := by
        simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib, Matrix.one_apply, ite_mul,
          one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
      rw [hmul_sum, hD_i]
      congr 1
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rcases hr_one_two k with hrk1 | hrk2
      · have hNik : N i k = M i k := by simp [N, hri2, hrk1]
        have hDk : Matrix.mimoCouplingMatrix A B (Ty * C) r k j = ((Ty * C) * B) k j := by
          rw [Matrix.mimoCouplingMatrix_apply, hrk1, Nat.sub_self, pow_zero, Matrix.mul_one]
        rw [hNik, hDk]
      · have hNik : N i k = 0 := by simp [N, hri2, hrk2]
        have hCBk0 : ((Ty * C) * B) k j = 0 := by
          have hrk := (Matrix.hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hrdeg k)
          have h0 := congr_fun (hrk.2.2.1 0 (by omega)) j
          simpa only [pow_zero, Matrix.mul_one, Pi.zero_apply] using h0
        rw [hNik, hCBk0, zero_mul, mul_zero]
  have hdet_cl : IsUnit (Matrix.mimoCouplingMatrix (A + L * C) B (Ty * C) r).det := by
    rw [hcoupl_eq, Matrix.det_mul]
    exact hunit_N.mul hdet
  rw [Matrix.hasRegularRelativeDegreeWith_iff, Matrix.hasMimoRelativeDegree_iff]
  refine ⟨fun i ↦ ?_, hdet_cl⟩
  have hri := (Matrix.hasMimoRowRelativeDegree_iff _ _ _ _ _).mp (hrdeg i)
  rw [Matrix.hasMimoRowRelativeDegree_iff]
  refine ⟨hri.1, hri.2.1, fun j hj ↦ ?_, fun hrow0 ↦ ?_⟩
  · rcases hr_one_two i with hri1 | hri2
    · omega
    · have hj0 : j = 0 := by omega
      subst hj0
      rw [hCB_eq]
      simpa only [pow_zero, Matrix.mul_one] using hri.2.2.1 0 (by omega)
  · have hdet0 : (Matrix.mimoCouplingMatrix (A + L * C) B (Ty * C) r).det = 0 :=
      Matrix.det_eq_zero_of_row_eq_zero i fun c ↦ by
        rw [Matrix.mimoCouplingMatrix_apply]
        exact congr_fun hrow0 c
    exact hdet_cl.ne_zero hdet0

/-- When `nSharp A B C = 2`, an invertible output transformation `Ty` makes `(A, B, Ty * C)`
have regular relative degree `r` if and only if it makes `(A + L * C, B, Ty * C)` have regular
relative degree `r`. -/
theorem hasRegularRelativeDegreeWith_mul_left_iff_add_mul_right_of_nSharp_eq_two {n m : ℕ}
    {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h2 : nSharp A B C = 2)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) (L : Matrix (Fin n) (Fin m) K)
    (r : Fin m → ℕ) :
    Matrix.HasRegularRelativeDegreeWith A B (Ty * C) r ↔
      Matrix.HasRegularRelativeDegreeWith (A + L * C) B (Ty * C) r := by
  refine ⟨hasRegularRelativeDegreeWith_add_mul_right_of_nSharp_eq_two h2 hTy L, fun hcl ↦ ?_⟩
  have h2' : nSharp (A + L * C) B C = 2 := (nSharp_add_mul_right A B C L).trans h2
  have hA : (A + L * C) + (-L) * C = A := by
    rw [Matrix.neg_mul, add_neg_cancel_right]
  simpa only [hA] using
    hasRegularRelativeDegreeWith_add_mul_right_of_nSharp_eq_two h2' hTy (-L) hcl

/-- When `nSharp A B C = 2`, for every invertible `Ty` and every Luenberger gain `L`,
`(A, B, Ty * C)` has a regular relative degree if and only if `(A + L * C, B, Ty * C)` has a
regular relative degree. -/
theorem hasRegularRelativeDegree_mul_left_iff_add_mul_right_of_nSharp_eq_two {n m : ℕ}
    {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h2 : nSharp A B C = 2)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) (L : Matrix (Fin n) (Fin m) K) :
    Matrix.HasRegularRelativeDegree A B (Ty * C) ↔
      Matrix.HasRegularRelativeDegree (A + L * C) B (Ty * C) := by
  simp only [Matrix.hasRegularRelativeDegree_iff]
  exact exists_congr fun r ↦
    hasRegularRelativeDegreeWith_mul_left_iff_add_mul_right_of_nSharp_eq_two h2 hTy L r

/-- When `nSharp A B C = 2`, the existence of a regular relative degree for
`(A + L * C, B, Ty * C)` with invertible `Ty` is independent of the Luenberger gain `L`. -/
theorem hasRegularRelativeDegree_add_mul_right_iff_of_nSharp_eq_two {n m : ℕ}
    {K : Type*} [Field K] {A : Matrix (Fin n) (Fin n) K} {B : Matrix (Fin n) (Fin m) K}
    {C : Matrix (Fin m) (Fin n) K} (h2 : nSharp A B C = 2)
    {Ty : Matrix (Fin m) (Fin m) K} (hTy : IsUnit Ty.det) (L₁ L₂ : Matrix (Fin n) (Fin m) K) :
    Matrix.HasRegularRelativeDegree (A + L₁ * C) B (Ty * C) ↔
      Matrix.HasRegularRelativeDegree (A + L₂ * C) B (Ty * C) :=
  (hasRegularRelativeDegree_mul_left_iff_add_mul_right_of_nSharp_eq_two h2 hTy L₁).symm.trans
    (hasRegularRelativeDegree_mul_left_iff_add_mul_right_of_nSharp_eq_two h2 hTy L₂)

end

end Papers.arxiv_2609_20018
