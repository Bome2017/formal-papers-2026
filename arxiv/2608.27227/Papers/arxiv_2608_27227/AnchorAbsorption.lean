module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jintao Fei, Jiangying Luo, "Rank-Three
   Projections and Minimal Multiplicity Bipartitions of Path Complements", arXiv:2608.27227
   (v1), https://arxiv.org/abs/2608.27227v1. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ScalableFrame.Basic
public import PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal
public import Papers.arxiv_2608_27227.BipartitionsAndProjections

/-!
# Symmetric Matrix Space and Anchor Absorption

This module formalizes the anchor-absorption mechanism and weighted Parseval frame bridges from
Section 2 of Jintao Fei and Jiangying Luo, *"Rank-Three Projections and Minimal Multiplicity
Bipartitions of Path Complements"* (`arXiv:2608.27227v1`):

1. **Symmetric matrix space $\mathbb{S}^d$**:
   - Reuses the canonical submodule `Matrix.symmMatrixSubmodule (Fin d) ℝ` and dimension formula
     `Matrix.finrank_symmMatrixSubmodule` (`d * (d + 1) / 2`) from
     `PaperLib.LinearAlgebra.ExteriorPower.Pfaffian.Principal`.
   - Proves symmetry and submodule closure of rank-one outer products `Matrix.vecMulVec x x` and
     their finite linear combinations.
2. **Lemma 2.2 (`\label{lem:absorption}`, equations `(2.1)`–`(2.3)`) and Remark 2.3**:
   - `exists_pos_interval_absorption`, `exists_pos_interval_absorption_of_span`: open-interval
     stability (`ε ∈ Set.Ioo 0 ε₀`) retaining strictly positive weights on every anchor while
     absorbing any finite tail `y : Fin s → Fin d → ℝ` into a Parseval identity.
   - `exists_pos_weights_sum_vecMulVec_eq_one`, `exists_pos_weights_sum_vecMulVec_eq_one_of_le`:
     generalized Lemma 2.2 (omitting the unused nonzero hypothesis on anchor vectors `xᵢ`, since
     spanning `Matrix.symmMatrixSubmodule (Fin d) ℝ` and strict positivity of `aᵢ` suffice).
   - `card_eq_of_linearIndependent_span_symmMatrixSubmodule`,
     `existsUnique_correction_sum_vecMulVec_eq_neg`: Remark 2.3 dimension count `r = d(d+1)/2` and
     uniqueness of correction coefficients when the anchor outer products form a basis.
3. **Weighted Parseval frames and `FiniteFrame.IsStrictlyScalable`**:
   - `weightedFrameMatrix` and Parseval/pattern criteria
     (`isParsevalFrameMatrix_weightedFrameMatrix`),
   - Direct bridges (`exists_pos_weights_sum_vecMulVec_eq_one_iff_isStrictlyScalable`,
     `isStrictlyScalable_sum_elim_of_span_symmMatrixSubmodule`) connecting equation `(2.3)` to
     `FiniteFrame.IsStrictlyScalable ℝ` from
     `PaperLib.Analysis.InnerProductSpace.ScalableFrame.Basic`.

## Source correspondence

- Section 2, Lemma 2.2 (`\label{lem:absorption}`, equations `(2.1)`–`(2.3)`):
  `exists_pos_weights_sum_vecMulVec_eq_one`, `exists_pos_weights_sum_vecMulVec_eq_one_of_le`,
  `isStrictlyScalable_sum_elim_of_span_symmMatrixSubmodule`.
- Section 2, Remark 2.3:
  `exists_pos_interval_absorption`, `exists_pos_interval_absorption_of_span`,
  `card_eq_of_linearIndependent_span_symmMatrixSubmodule`,
  `existsUnique_correction_sum_vecMulVec_eq_neg`.

## Formalization Notes

None.
-/

public section

open Matrix SimpleGraph
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_27227

/-! ### 1. Rank-One Outer Products in `Matrix.symmMatrixSubmodule` -/

section SymmMatrixSubmodule

/-- Every rank-one self outer product `Matrix.vecMulVec x x` over a commutative semiring is
symmetric. -/
theorem vecMulVec_isSymm {n R : Type*} [CommSemiring R] (x : n → R) :
    (Matrix.vecMulVec x x).IsSymm := by
  ext i j
  simp [Matrix.vecMulVec_apply, mul_comm]

/-- Every rank-one self outer product `Matrix.vecMulVec x x` belongs to
`Matrix.symmMatrixSubmodule n R`. -/
theorem vecMulVec_mem_symmMatrixSubmodule {n R : Type*} [CommSemiring R] (x : n → R) :
    Matrix.vecMulVec x x ∈ Matrix.symmMatrixSubmodule n R :=
  vecMulVec_isSymm x

/-- Any finite linear combination of rank-one self outer products is symmetric. -/
theorem sum_smul_vecMulVec_isSymm {ι n R : Type*} [CommSemiring R]
    (s : Finset ι) (c : ι → R) (x : ι → n → R) :
    (∑ i ∈ s, c i • Matrix.vecMulVec (x i) (x i)).IsSymm := by
  rw [← Matrix.mem_symmMatrixSubmodule_iff]
  exact Submodule.sum_mem _ fun i _ ↦
    Submodule.smul_mem _ (c i) (vecMulVec_mem_symmMatrixSubmodule (x i))

/-- Any finite linear combination of rank-one self outer products belongs to
`Matrix.symmMatrixSubmodule n R`. -/
theorem sum_smul_vecMulVec_mem_symmMatrixSubmodule {ι n R : Type*} [CommSemiring R]
    (s : Finset ι) (c : ι → R) (x : ι → n → R) :
    ∑ i ∈ s, c i • Matrix.vecMulVec (x i) (x i) ∈ Matrix.symmMatrixSubmodule n R :=
  sum_smul_vecMulVec_isSymm s c x

/-- Any finite sum of rank-one self outer products is symmetric. -/
theorem sum_vecMulVec_isSymm {ι n R : Type*} [CommSemiring R]
    (s : Finset ι) (x : ι → n → R) :
    (∑ i ∈ s, Matrix.vecMulVec (x i) (x i)).IsSymm := by
  rw [← Matrix.mem_symmMatrixSubmodule_iff]
  exact Submodule.sum_mem _ fun i _ ↦ vecMulVec_mem_symmMatrixSubmodule (x i)

/-- Any finite sum of rank-one self outer products belongs to `Matrix.symmMatrixSubmodule n R`. -/
theorem sum_vecMulVec_mem_symmMatrixSubmodule {ι n R : Type*} [CommSemiring R]
    (s : Finset ι) (x : ι → n → R) :
    ∑ i ∈ s, Matrix.vecMulVec (x i) (x i) ∈ Matrix.symmMatrixSubmodule n R :=
  sum_vecMulVec_isSymm s x

end SymmMatrixSubmodule

/-! ### 2. Anchor Absorption and Remark 2.3 Stability / Uniqueness -/

section AnchorAbsorption

/-- **Open-neighborhood absorption**: given positive anchor weights `a : Fin r → ℝ` with
`∑ i, a i • x_i x_iᵀ = 1` and any correction coefficients `c : Fin r → ℝ` solving
`∑ i, c_i x_i x_iᵀ = - ∑ j, y_j y_jᵀ`, there exists `ε₀ > 0` such that for every
`ε ∈ Set.Ioo 0 ε₀`, the perturbed anchor weights `a_i + ε c_i` remain strictly positive and
satisfy `∑ i, (a_i + ε c_i) x_i x_iᵀ + ∑ j, ε y_j y_jᵀ = 1`. -/
theorem exists_pos_interval_absorption {d r s : ℕ}
    (x : Fin r → Fin d → ℝ)
    {a : Fin r → ℝ} (ha : ∀ i, 0 < a i)
    (hparseval : ∑ i : Fin r, a i • Matrix.vecMulVec (x i) (x i) = 1)
    (y : Fin s → Fin d → ℝ)
    {c : Fin r → ℝ}
    (hc : ∑ i : Fin r, c i • Matrix.vecMulVec (x i) (x i) =
      -∑ j : Fin s, Matrix.vecMulVec (y j) (y j)) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        (∀ i : Fin r, 0 < a i + ε * c i) ∧
        (∑ i : Fin r, (a i + ε * c i) • Matrix.vecMulVec (x i) (x i) +
          ∑ j : Fin s, ε • Matrix.vecMulVec (y j) (y j) = 1) := by
  let S : ℝ := ∑ i : Fin r, |c i| / a i
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ div_nonneg (abs_nonneg (c i)) (ha i).le
  have hdenom_pos : 0 < 1 + S := by linarith
  let ε₀ : ℝ := (1 + S)⁻¹
  have hε₀_pos : 0 < ε₀ := inv_pos.mpr hdenom_pos
  refine ⟨ε₀, hε₀_pos, fun ε hε ↦ ⟨?_, ?_⟩⟩
  · intro i
    have hε_pos : 0 < ε := hε.1
    have hε_lt : ε < ε₀ := hε.2
    have hterm_nonneg : 0 ≤ |c i| / a i := div_nonneg (abs_nonneg (c i)) (ha i).le
    have hterm_le : |c i| / a i ≤ S :=
      Finset.single_le_sum (fun k _ ↦ div_nonneg (abs_nonneg (c k)) (ha k).le)
        (Finset.mem_univ i)
    have hterm_lt : |c i| / a i < 1 + S := by linarith
    have hmul1 : ε * (|c i| / a i) < 1 := by
      calc
        ε * (|c i| / a i) ≤ ε₀ * (|c i| / a i) :=
          mul_le_mul_of_nonneg_right hε_lt.le hterm_nonneg
        _ < ε₀ * (1 + S) := mul_lt_mul_of_pos_left hterm_lt hε₀_pos
        _ = 1 := inv_mul_cancel₀ hdenom_pos.ne'
    have hmul2 : ε * |c i| < a i := by
      have h := (mul_lt_mul_iff_left₀ (ha i)).mpr hmul1
      rwa [mul_assoc, div_mul_cancel₀ _ (ha i).ne', one_mul] at h
    have hneg_abs : -(ε * |c i|) ≤ ε * c i := by
      rw [← mul_neg]
      exact mul_le_mul_of_nonneg_left (neg_abs_le (c i)) hε_pos.le
    linarith
  · have hα_sum :
        ∑ i : Fin r, (a i + ε * c i) • Matrix.vecMulVec (x i) (x i) =
          (∑ i : Fin r, a i • Matrix.vecMulVec (x i) (x i)) +
            ε • ∑ i : Fin r, c i • Matrix.vecMulVec (x i) (x i) := by
      simp only [add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    have hβ_sum :
        ∑ j : Fin s, ε • Matrix.vecMulVec (y j) (y j) =
          ε • ∑ j : Fin s, Matrix.vecMulVec (y j) (y j) := by
      rw [← Finset.smul_sum]
    rw [hα_sum, hβ_sum, hparseval, hc, smul_neg, add_assoc, neg_add_cancel, add_zero]

/-- **Open-interval anchor absorption from span**: if the rank-one outer products
`Matrix.vecMulVec (x i) (x i)` span `Matrix.symmMatrixSubmodule (Fin d) ℝ` and admit strictly
positive Parseval weights `a : Fin r → ℝ` satisfying `∑ i, a i • x_i x_iᵀ = 1`, then there exist
correction coefficients `c : Fin r → ℝ` and an open interval `(0, ε₀)` (`ε₀ > 0`) such that every
`ε ∈ Set.Ioo 0 ε₀` gives strictly positive anchor weights `a i + ε * c i` and tail weights `ε`
satisfying `∑ i, (a_i + ε c_i) x_i x_iᵀ + ∑ j, ε y_j y_jᵀ = 1`. -/
theorem exists_pos_interval_absorption_of_span {d r s : ℕ}
    (x : Fin r → Fin d → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)) =
      Matrix.symmMatrixSubmodule (Fin d) ℝ)
    {a : Fin r → ℝ} (ha : ∀ i, 0 < a i)
    (hparseval : ∑ i : Fin r, a i • Matrix.vecMulVec (x i) (x i) = 1)
    (y : Fin s → Fin d → ℝ) :
    ∃ (c : Fin r → ℝ) (ε₀ : ℝ), 0 < ε₀ ∧
      ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
        (∀ i : Fin r, 0 < a i + ε * c i) ∧
        (∑ i : Fin r, (a i + ε * c i) • Matrix.vecMulVec (x i) (x i) +
          ∑ j : Fin s, ε • Matrix.vecMulVec (y j) (y j) = 1) := by
  let T : Matrix (Fin d) (Fin d) ℝ := ∑ j : Fin s, Matrix.vecMulVec (y j) (y j)
  have hnegT_mem : -T ∈ Submodule.span ℝ
      (Set.range fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)) := by
    rw [hspan]
    exact Submodule.neg_mem _ (sum_vecMulVec_mem_symmMatrixSubmodule Finset.univ y)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hnegT_mem
  obtain ⟨ε₀, hε₀, hstab⟩ := exists_pos_interval_absorption x ha hparseval y hc
  exact ⟨c, ε₀, hε₀, hstab⟩

/-- **Anchor absorption**: if the rank-one outer products `Matrix.vecMulVec (x i) (x i)` of
`x : Fin r → Fin d → ℝ` span `Matrix.symmMatrixSubmodule (Fin d) ℝ` and admit strictly positive
Parseval weights `a : Fin r → ℝ` satisfying
`∑ i : Fin r, a i • Matrix.vecMulVec (x i) (x i) = 1`, then for every finite collection
`y : Fin s → Fin d → ℝ` there exist strictly positive weights `α : Fin r → ℝ` and `β : Fin s → ℝ`
such that
`∑ i : Fin r, α i • Matrix.vecMulVec (x i) (x i) +
  ∑ j : Fin s, β j • Matrix.vecMulVec (y j) (y j) = 1`
(no nonvanishing assumption `∀ i, x i ≠ 0` is needed). -/
theorem exists_pos_weights_sum_vecMulVec_eq_one {d r s : ℕ}
    (x : Fin r → Fin d → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)) =
      Matrix.symmMatrixSubmodule (Fin d) ℝ)
    {a : Fin r → ℝ} (ha : ∀ i, 0 < a i)
    (hparseval : ∑ i : Fin r, a i • Matrix.vecMulVec (x i) (x i) = 1)
    (y : Fin s → Fin d → ℝ) :
    ∃ (α : Fin r → ℝ) (β : Fin s → ℝ),
      (∀ i, 0 < α i) ∧ (∀ j, 0 < β j) ∧
      (∑ i : Fin r, α i • Matrix.vecMulVec (x i) (x i) +
        ∑ j : Fin s, β j • Matrix.vecMulVec (y j) (y j) = 1) := by
  obtain ⟨c, ε₀, hε₀, hstab⟩ :=
    exists_pos_interval_absorption_of_span x hspan ha hparseval y
  have hmem : ε₀ / 2 ∈ Set.Ioo (0 : ℝ) ε₀ := ⟨half_pos hε₀, half_lt_self hε₀⟩
  obtain ⟨hα, hsum⟩ := hstab (ε₀ / 2) hmem
  exact ⟨fun i ↦ a i + (ε₀ / 2) * c i, fun _ ↦ ε₀ / 2, hα, fun _ ↦ half_pos hε₀, hsum⟩

/-- Single-indexed form of anchor absorption on `Fin n` (for `r ≤ n`): if the first `r` vectors of
`d_vec : Fin n → Fin d → ℝ` span `Matrix.symmMatrixSubmodule (Fin d) ℝ` via their rank-one outer
products and admit strictly positive Parseval weights `a : Fin r → ℝ`, then the entire family
`d_vec : Fin n → Fin d → ℝ` admits strictly positive Parseval weights `w : Fin n → ℝ` satisfying
`∑ i : Fin n, w i • Matrix.vecMulVec (d_vec i) (d_vec i) = 1`. -/
theorem exists_pos_weights_sum_vecMulVec_eq_one_of_le {d r n : ℕ} (hr : r ≤ n)
    (d_vec : Fin n → Fin d → ℝ)
    (hspan : Submodule.span ℝ
      (Set.range fun i : Fin r ↦
        Matrix.vecMulVec (d_vec (Fin.castLE hr i)) (d_vec (Fin.castLE hr i))) =
      Matrix.symmMatrixSubmodule (Fin d) ℝ)
    {a : Fin r → ℝ} (ha : ∀ i, 0 < a i)
    (hparseval : ∑ i : Fin r,
      a i • Matrix.vecMulVec (d_vec (Fin.castLE hr i)) (d_vec (Fin.castLE hr i)) = 1) :
    ∃ w : Fin n → ℝ,
      (∀ i : Fin n, 0 < w i) ∧
      ∑ i : Fin n, w i • Matrix.vecMulVec (d_vec i) (d_vec i) = 1 := by
  let e : Fin r ⊕ Fin (n - r) ≃ Fin n :=
    finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hr))
  have he_inl : ∀ i : Fin r, e (Sum.inl i) = Fin.castLE hr i := by
    intro i
    ext
    simp [e, finSumFinEquiv_apply_left]
  obtain ⟨α, β, hα, hβ, hsum⟩ :=
    exists_pos_weights_sum_vecMulVec_eq_one
      (fun i : Fin r ↦ d_vec (Fin.castLE hr i)) hspan ha hparseval
      (fun j : Fin (n - r) ↦ d_vec (e (Sum.inr j)))
  let w : Fin n → ℝ := Sum.elim α β ∘ e.symm
  refine ⟨w, ?_, ?_⟩
  · intro k
    dsimp [w]
    rcases h : e.symm k with i | j
    · exact hα i
    · exact hβ j
  · rw [← e.sum_comp]
    simp only [w, Function.comp_apply, Equiv.symm_apply_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, he_inl]
    exact hsum

/-- **Symmetric-matrix basis dimension count**: if `r` rank-one outer products
`Matrix.vecMulVec (x i) (x i)` are linearly independent and span
`Matrix.symmMatrixSubmodule (Fin d) ℝ`, then `r = d * (d + 1) / 2`. -/
theorem card_eq_of_linearIndependent_span_symmMatrixSubmodule {d r : ℕ}
    (x : Fin r → Fin d → ℝ)
    (hlind : LinearIndependent ℝ (fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)))
    (hspan : Submodule.span ℝ (Set.range fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)) =
      Matrix.symmMatrixSubmodule (Fin d) ℝ) :
    r = d * (d + 1) / 2 := by
  let S := Matrix.symmMatrixSubmodule (Fin d) ℝ
  let v : Fin r → S := fun i ↦ ⟨Matrix.vecMulVec (x i) (x i), vecMulVec_mem_symmMatrixSubmodule _⟩
  have hv_lind : LinearIndependent ℝ v := by
    have hcomp : S.subtype ∘ v = fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i) := rfl
    exact hlind.of_comp S.subtype
  have hv_span : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    intro M _
    have hM : (M : Matrix (Fin d) (Fin d) ℝ) ∈
        Submodule.span ℝ (Set.range fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)) := by
      rw [hspan]
      exact M.2
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hM
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, Subtype.ext ?_⟩
    simpa [v] using hc
  let b : Module.Basis (Fin r) ℝ S := Module.Basis.mk hv_lind hv_span
  have hfin := Module.finrank_eq_card_basis b
  rw [Fintype.card_fin, Matrix.finrank_symmMatrixSubmodule d ℝ] at hfin
  exact hfin.symm

/-- **Anchor correction uniqueness**: when the anchor outer products
`Matrix.vecMulVec (x i) (x i)` form a basis of `Matrix.symmMatrixSubmodule (Fin d) ℝ` (that is,
they are linearly independent and span `Matrix.symmMatrixSubmodule (Fin d) ℝ`), the correction
coefficients `c : Fin r → ℝ` absorbing any finite tail `y : Fin s → Fin d → ℝ` via
`∑ i : Fin r, c i • Matrix.vecMulVec (x i) (x i) = - ∑ j : Fin s, Matrix.vecMulVec (y j) (y j)`
are unique. -/
theorem existsUnique_correction_sum_vecMulVec_eq_neg {d r s : ℕ}
    (x : Fin r → Fin d → ℝ)
    (hlind : LinearIndependent ℝ (fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)))
    (hspan : Submodule.span ℝ (Set.range fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)) =
      Matrix.symmMatrixSubmodule (Fin d) ℝ)
    (y : Fin s → Fin d → ℝ) :
    ∃! c : Fin r → ℝ,
      ∑ i : Fin r, c i • Matrix.vecMulVec (x i) (x i) =
        -∑ j : Fin s, Matrix.vecMulVec (y j) (y j) := by
  let T : Matrix (Fin d) (Fin d) ℝ := ∑ j : Fin s, Matrix.vecMulVec (y j) (y j)
  have hnegT_mem : -T ∈ Submodule.span ℝ
      (Set.range fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)) := by
    rw [hspan]
    exact Submodule.neg_mem _ (sum_vecMulVec_mem_symmMatrixSubmodule Finset.univ y)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hnegT_mem
  refine ⟨c, hc, ?_⟩
  intro c' hc'
  ext i
  have hdiff : ∑ k : Fin r, (c' k - c k) • Matrix.vecMulVec (x k) (x k) = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    rw [hc', hc, sub_self]
  exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hlind (c' - c) hdiff i)

end AnchorAbsorption

/-! ### 3. Weighted Parseval Frames and `FiniteFrame.IsStrictlyScalable` Bridges -/

section WeightedFrameMatrix

/-- The `V × Fin r` frame matrix whose `i`-th row is `√(w i) • d_vec i`. -/
@[expose] noncomputable def weightedFrameMatrix {V : Type*} {r : ℕ}
    (w : V → ℝ) (d_vec : V → Fin r → ℝ) : Matrix V (Fin r) ℝ :=
  Matrix.of fun i k ↦ Real.sqrt (w i) * d_vec i k

/-- Entrywise evaluation of `weightedFrameMatrix`. -/
@[simp, grind =]
theorem weightedFrameMatrix_apply {V : Type*} {r : ℕ}
    (w : V → ℝ) (d_vec : V → Fin r → ℝ) (i : V) (k : Fin r) :
    weightedFrameMatrix w d_vec i k = Real.sqrt (w i) * d_vec i k :=
  rfl

/-- In `EuclideanSpace ℝ (Fin r)`, the `i`-th row of `weightedFrameMatrix w d_vec` equals
`Real.sqrt (w i) • WithLp.toLp 2 (d_vec i)`. -/
theorem frameCol_weightedFrameMatrix_transpose {V : Type*} {r : ℕ}
    (w : V → ℝ) (d_vec : V → Fin r → ℝ) (i : V) :
    Matrix.frameCol (weightedFrameMatrix w d_vec)ᵀ i =
      Real.sqrt (w i) • WithLp.toLp 2 (d_vec i) := by
  ext k
  rfl

/-- For nonnegative weights `w : V → ℝ`, the column Gram matrix
`(weightedFrameMatrix w d_vec)ᵀ * weightedFrameMatrix w d_vec` equals the weighted outer-product
sum `∑ i : V, w i • Matrix.vecMulVec (d_vec i) (d_vec i)`. -/
theorem transpose_weightedFrameMatrix_mul_self {V : Type*} [Fintype V] {r : ℕ}
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (d_vec : V → Fin r → ℝ) :
    (weightedFrameMatrix w d_vec)ᵀ * weightedFrameMatrix w d_vec =
      ∑ i : V, w i • Matrix.vecMulVec (d_vec i) (d_vec i) := by
  ext k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, weightedFrameMatrix_apply,
    Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc
    Real.sqrt (w i) * d_vec i k * (Real.sqrt (w i) * d_vec i l)
      = (Real.sqrt (w i) * Real.sqrt (w i)) * (d_vec i k * d_vec i l) := by ring
    _ = w i * (d_vec i k * d_vec i l) := by rw [Real.mul_self_sqrt (hw i)]

/-- If `∀ i, 0 ≤ w i` and `∑ i : V, w i • Matrix.vecMulVec (d_vec i) (d_vec i) = 1`, then
`(weightedFrameMatrix w d_vec)ᵀ * weightedFrameMatrix w d_vec = 1`. -/
theorem transpose_weightedFrameMatrix_mul_self_eq_one {V : Type*} [Fintype V] {r : ℕ}
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (d_vec : V → Fin r → ℝ)
    (hsum : ∑ i : V, w i • Matrix.vecMulVec (d_vec i) (d_vec i) = 1) :
    (weightedFrameMatrix w d_vec)ᵀ * weightedFrameMatrix w d_vec = 1 := by
  rw [transpose_weightedFrameMatrix_mul_self hw, hsum]

/-- The `(i, j)`-entry of the projection
`weightedFrameMatrix w d_vec * (weightedFrameMatrix w d_vec)ᵀ` is
`√(w i) * √(w j) * (d_vec i ⬝ᵥ d_vec j)`. -/
theorem weightedFrameMatrix_mul_transpose_apply {V : Type*} {r : ℕ}
    (w : V → ℝ) (d_vec : V → Fin r → ℝ) (i j : V) :
    (weightedFrameMatrix w d_vec * (weightedFrameMatrix w d_vec)ᵀ) i j =
      Real.sqrt (w i) * Real.sqrt (w j) * (d_vec i ⬝ᵥ d_vec j) := by
  simp only [Matrix.mul_apply, Matrix.transpose_apply, weightedFrameMatrix_apply,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- If `w : V → ℝ` consists of strictly positive weights satisfying
`∑ i : V, w i • Matrix.vecMulVec (d_vec i) (d_vec i) = 1` and the off-diagonal nonvanishing of
`d_vec i ⬝ᵥ d_vec j` matches `G.Adj i j`, then `weightedFrameMatrix w d_vec` is a Parseval frame
matrix for `G`. -/
theorem isParsevalFrameMatrix_weightedFrameMatrix {V : Type*} [Fintype V]
    {G : SimpleGraph V} {r : ℕ} {w : V → ℝ} (hw : ∀ i, 0 < w i)
    {d_vec : V → Fin r → ℝ}
    (hsum : ∑ i : V, w i • Matrix.vecMulVec (d_vec i) (d_vec i) = 1)
    (hpat : ∀ i j, i ≠ j → (d_vec i ⬝ᵥ d_vec j ≠ 0 ↔ G.Adj i j)) :
    IsParsevalFrameMatrix G r (weightedFrameMatrix w d_vec) := by
  refine ⟨transpose_weightedFrameMatrix_mul_self_eq_one (fun i ↦ (hw i).le) d_vec hsum, ?_⟩
  rw [SimpleGraph.mem_symmPattern_iff]
  refine ⟨mul_transpose_self_isSymm _, fun i j hij ↦ ?_⟩
  rw [weightedFrameMatrix_mul_transpose_apply]
  have hwi : Real.sqrt (w i) ≠ 0 := (Real.sqrt_pos.mpr (hw i)).ne'
  have hwj : Real.sqrt (w j) ≠ 0 := (Real.sqrt_pos.mpr (hw j)).ne'
  rw [mul_ne_zero_iff, and_iff_right (mul_ne_zero hwi hwj)]
  exact hpat i j hij

/-- Equivalence between `Uᵀ * U = 1` for `U = weightedFrameMatrix w d_vec` and
`FiniteFrame.IsParseval ℝ` for the scaled row family `fun i ↦ √(w i) • WithLp.toLp 2 (d_vec i)`. -/
theorem transpose_weightedFrameMatrix_mul_self_eq_one_iff_isParseval
    {V : Type*} [Fintype V] {r : ℕ} (w : V → ℝ) (d_vec : V → Fin r → ℝ) :
    (weightedFrameMatrix w d_vec)ᵀ * weightedFrameMatrix w d_vec = 1 ↔
      FiniteFrame.IsParseval ℝ (fun i : V ↦ Real.sqrt (w i) • WithLp.toLp 2 (d_vec i)) := by
  rw [transpose_mul_self_eq_one_iff_finiteFrame_isParseval]
  have hfun : Matrix.frameCol (weightedFrameMatrix w d_vec)ᵀ =
      fun i : V ↦ Real.sqrt (w i) • WithLp.toLp 2 (d_vec i) :=
    funext (frameCol_weightedFrameMatrix_transpose w d_vec)
  rw [hfun]

/-- For nonnegative weights `w : V → ℝ`, the weighted outer-product Parseval identity
`∑ i, w i • vecMulVec (d_vec i) (d_vec i) = 1` is equivalent to `FiniteFrame.IsParseval ℝ` for
the scaled row family `fun i ↦ √(w i) • WithLp.toLp 2 (d_vec i)`. -/
theorem sum_smul_vecMulVec_eq_one_iff_isParseval {V : Type*} [Fintype V] {r : ℕ}
    {w : V → ℝ} (hw : ∀ i, 0 ≤ w i) (d_vec : V → Fin r → ℝ) :
    ∑ i : V, w i • Matrix.vecMulVec (d_vec i) (d_vec i) = 1 ↔
      FiniteFrame.IsParseval ℝ (fun i : V ↦ Real.sqrt (w i) • WithLp.toLp 2 (d_vec i)) := by
  rw [← transpose_weightedFrameMatrix_mul_self hw d_vec,
    transpose_weightedFrameMatrix_mul_self_eq_one_iff_isParseval]

/-- Existence of strictly positive Parseval weights `w : V → ℝ` with
`∑ i, w i • vecMulVec (d_vec i) (d_vec i) = 1` is equivalent to canonical
`FiniteFrame.IsStrictlyScalable ℝ (fun i ↦ WithLp.toLp 2 (d_vec i))` in
`EuclideanSpace ℝ (Fin r)`. -/
theorem exists_pos_weights_sum_vecMulVec_eq_one_iff_isStrictlyScalable
    {V : Type*} [Fintype V] {r : ℕ} (d_vec : V → Fin r → ℝ) :
    (∃ w : V → ℝ, (∀ i, 0 < w i) ∧
      ∑ i : V, w i • Matrix.vecMulVec (d_vec i) (d_vec i) = 1) ↔
      FiniteFrame.IsStrictlyScalable ℝ (fun i : V ↦ WithLp.toLp 2 (d_vec i)) := by
  rw [FiniteFrame.isStrictlyScalable_iff]
  constructor
  · rintro ⟨w, hw, hsum⟩
    refine ⟨fun i ↦ Real.sqrt (w i), fun i ↦ Real.sqrt_pos.mpr (hw i), ?_⟩
    exact (sum_smul_vecMulVec_eq_one_iff_isParseval (fun i ↦ (hw i).le) d_vec).mp hsum
  · rintro ⟨c, hc, hp⟩
    refine ⟨fun i ↦ c i ^ 2, fun i ↦ sq_pos_of_pos (hc i), ?_⟩
    rw [sum_smul_vecMulVec_eq_one_iff_isParseval (fun i ↦ sq_nonneg (c i))]
    have hfun : (fun i : V ↦ Real.sqrt (c i ^ 2) • WithLp.toLp 2 (d_vec i)) =
        fun i : V ↦ (c i : ℝ) • WithLp.toLp 2 (d_vec i) := by
      funext i
      rw [Real.sqrt_sq (hc i).le]
    rwa [hfun]

/-- Finite-frame strict-scalability anchor absorption: if a strictly scalable anchor family
`x : Fin r → Fin d → ℝ` has outer products spanning `Matrix.symmMatrixSubmodule (Fin d) ℝ`,
then appending any finite tail `y : Fin s → Fin d → ℝ` yields a strictly scalable frame
`Sum.elim (fun i ↦ WithLp.toLp 2 (x i)) (fun j ↦ WithLp.toLp 2 (y j))` in
`EuclideanSpace ℝ (Fin d)`. -/
theorem isStrictlyScalable_sum_elim_of_span_symmMatrixSubmodule {d r s : ℕ}
    (x : Fin r → Fin d → ℝ)
    (hspan : Submodule.span ℝ (Set.range fun i : Fin r ↦ Matrix.vecMulVec (x i) (x i)) =
      Matrix.symmMatrixSubmodule (Fin d) ℝ)
    (hx : FiniteFrame.IsStrictlyScalable ℝ (fun i : Fin r ↦ WithLp.toLp 2 (x i)))
    (y : Fin s → Fin d → ℝ) :
    FiniteFrame.IsStrictlyScalable ℝ
      (Sum.elim (fun i : Fin r ↦ WithLp.toLp 2 (x i))
        (fun j : Fin s ↦ WithLp.toLp 2 (y j))) := by
  obtain ⟨a, ha, hparseval⟩ :=
    (exists_pos_weights_sum_vecMulVec_eq_one_iff_isStrictlyScalable x).mpr hx
  obtain ⟨α, β, hα, hβ, hsum⟩ :=
    exists_pos_weights_sum_vecMulVec_eq_one x hspan ha hparseval y
  have hfun :
      Sum.elim (fun i : Fin r ↦ WithLp.toLp 2 (x i))
        (fun j : Fin s ↦ WithLp.toLp 2 (y j)) =
      fun k : Fin r ⊕ Fin s ↦ WithLp.toLp 2 (Sum.elim x y k) := by
    funext k
    rcases k with i | j <;> rfl
  rw [hfun, ← exists_pos_weights_sum_vecMulVec_eq_one_iff_isStrictlyScalable]
  refine ⟨Sum.elim α β, fun k ↦ ?_, ?_⟩
  · rcases k with i | j
    · exact hα i
    · exact hβ j
  · simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact hsum

/-- Single-indexed finite-frame strict-scalability anchor absorption: if the first `r ≤ n`
vectors of `d_vec : Fin n → Fin d → ℝ` form a strictly scalable family whose outer products span
`Matrix.symmMatrixSubmodule (Fin d) ℝ`, then `fun i ↦ WithLp.toLp 2 (d_vec i)` is strictly
scalable. -/
theorem isStrictlyScalable_of_le_span_symmMatrixSubmodule {d r n : ℕ} (hr : r ≤ n)
    (d_vec : Fin n → Fin d → ℝ)
    (hspan : Submodule.span ℝ
      (Set.range fun i : Fin r ↦
        Matrix.vecMulVec (d_vec (Fin.castLE hr i)) (d_vec (Fin.castLE hr i))) =
      Matrix.symmMatrixSubmodule (Fin d) ℝ)
    (hx : FiniteFrame.IsStrictlyScalable ℝ
      (fun i : Fin r ↦ WithLp.toLp 2 (d_vec (Fin.castLE hr i)))) :
    FiniteFrame.IsStrictlyScalable ℝ (fun i : Fin n ↦ WithLp.toLp 2 (d_vec i)) := by
  obtain ⟨a, ha, hparseval⟩ :=
    (exists_pos_weights_sum_vecMulVec_eq_one_iff_isStrictlyScalable
      (fun i : Fin r ↦ d_vec (Fin.castLE hr i))).mpr hx
  rw [← exists_pos_weights_sum_vecMulVec_eq_one_iff_isStrictlyScalable]
  exact exists_pos_weights_sum_vecMulVec_eq_one_of_le hr d_vec hspan ha hparseval

end WeightedFrameMatrix

end Papers.arxiv_2608_27227
