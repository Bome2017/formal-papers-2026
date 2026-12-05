module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Grimmer, Sunghyeon Jo, Chanwoo
   Park, "On Minimax Optimality and Uniqueness of Fixed-Step First-Order Methods for Smooth
   Convex Optimization", arXiv:2609.07671, https://arxiv.org/abs/2609.07671. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_07671.Defs

import PaperLib.Optimization.Conic.Spectrahedron
import Mathlib.Tactic.Positivity
import Papers.arxiv_2609_07671.PartialSlater
import Papers.arxiv_2609_07671.PrimalPep

/-!
# Identity-Based and Compact Dual PEP Equivalences and Weak Duality

Identity-based dual Performance Estimation Program (PEP) formulations, exact equivalence to the
compact dual PEPs (Propositions 2.1, 4.1, and 5.1), dual rate nonnegativity, and weak duality for
fixed-step first-order methods (`arXiv:2609.07671`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2609_07671.IsDistIdentityDualPEPFeasible`,
  `Papers.arxiv_2609_07671.distIdentityDualPEPVal`,
  `Papers.arxiv_2609_07671.exists_isDistIdentityDualPEPFeasible_iff`,
  `Papers.arxiv_2609_07671.distIdentityDualPEPVal_eq_distDualPEPVal`: Proposition 2.1.
* `Papers.arxiv_2609_07671.IsGradIdentityDualPEPFeasible`,
  `Papers.arxiv_2609_07671.gradIdentityDualPEPVal`,
  `Papers.arxiv_2609_07671.exists_isGradIdentityDualPEPFeasible_iff`,
  `Papers.arxiv_2609_07671.gradIdentityDualPEPVal_eq_gradDualPEPVal`: Proposition 4.1.
* `Papers.arxiv_2609_07671.IsLemniIdentityDualPEPFeasible`,
  `Papers.arxiv_2609_07671.lemniIdentityDualPEPVal`,
  `Papers.arxiv_2609_07671.exists_isLemniIdentityDualPEPFeasible_iff`,
  `Papers.arxiv_2609_07671.lemniIdentityDualPEPVal_eq_lemniDualPEPVal`: Proposition 5.1.
* `Papers.arxiv_2609_07671.dist_pep_weak_duality`,
  `Papers.arxiv_2609_07671.distPrimalPEPVal_le_distDualPEPVal`,
  `Papers.arxiv_2609_07671.grad_pep_weak_duality`,
  `Papers.arxiv_2609_07671.gradPrimalPEPVal_le_gradDualPEPVal`,
  `Papers.arxiv_2609_07671.lemni_pep_weak_duality`,
  `Papers.arxiv_2609_07671.lemniPrimalPEPVal_le_lemniDualPEPVal`: weak duality for all three PEPs.

## Source correspondence

Formalizes results from `arXiv:2609.07671`:
* `contents/preliminaries.tex`,
* `contents/ogmg.tex`,
* `contents/lemniscate.tex`, and
* `appendix/dual_peps.tex`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_07671

open Matrix Set

/-! ### Identity-based dual PEPs, compact dual reductions, and weak duality -/

section DualPEPDerivations

/-- Feasibility of `(lam, σ, Z, r)` in the identity-based distance-to-suboptimality dual PEP
(`eq:main-identity`, `eq:PEP-SDP-dual-with-identity`). -/
def IsDistIdentityDualPEPFeasible {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ) (σ : ℝ)
    (Z : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) (r : ℝ) : Prop :=
  (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ lam i j) ∧
  0 ≤ σ ∧
  Z.PosSemidef ∧
  ∀ (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ),
    G.IsSymm →
    r - F (Fin.last N) =
      (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) +
        σ * pepDistNorm G + (Z * G).trace

theorem isDistIdentityDualPEPFeasible_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ) (σ : ℝ)
    (Z : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) (r : ℝ) :
    IsDistIdentityDualPEPFeasible W lam σ Z r ↔
      (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ lam i j) ∧
      0 ≤ σ ∧ Z.PosSemidef ∧
      ∀ (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ),
        G.IsSymm →
        r - F (Fin.last N) =
          (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) +
            σ * pepDistNorm G + (Z * G).trace := by rfl

/-- Optimal value of the identity-based distance-to-suboptimality dual PEP
(`eq:PEP-SDP-dual-with-identity`). -/
noncomputable def distIdentityDualPEPVal {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ lam σ Z, IsDistIdentityDualPEPFeasible W lam σ Z r}

theorem distIdentityDualPEPVal_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    distIdentityDualPEPVal W =
      sInf {r : ℝ | ∃ lam σ Z, IsDistIdentityDualPEPFeasible W lam σ Z r} := by rfl

/-- Feasibility of `(lam, σ, Z, r)` in the identity-based suboptimality-to-gradient dual PEP
(`eq:ogmg-main-identity`). -/
def IsGradIdentityDualPEPFeasible {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ) (σ : ℝ)
    (Z : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) (r : ℝ) : Prop :=
  (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ lam i j) ∧
  0 ≤ σ ∧
  Z.PosSemidef ∧
  ∀ (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ),
    G.IsSymm →
    r - (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) =
      (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) +
        σ * pepSuboptNorm F + (Z * G).trace

theorem isGradIdentityDualPEPFeasible_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ) (σ : ℝ)
    (Z : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) (r : ℝ) :
    IsGradIdentityDualPEPFeasible W lam σ Z r ↔
      (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ lam i j) ∧
      0 ≤ σ ∧ Z.PosSemidef ∧
      ∀ (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ),
        G.IsSymm →
        r - (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) =
          (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) +
            σ * pepSuboptNorm F + (Z * G).trace := by rfl

/-- Optimal value of the identity-based suboptimality-to-gradient dual PEP. -/
noncomputable def gradIdentityDualPEPVal {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ lam σ Z, IsGradIdentityDualPEPFeasible W lam σ Z r}

theorem gradIdentityDualPEPVal_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    gradIdentityDualPEPVal W =
      sInf {r : ℝ | ∃ lam σ Z, IsGradIdentityDualPEPFeasible W lam σ Z r} := by rfl

/-- Feasibility of `(lam, σ, Z, r)` in the identity-based distance-to-gradient dual PEP
(`eq:lemni-main-identity`). -/
def IsLemniIdentityDualPEPFeasible {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ) (σ : ℝ)
    (Z : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) (r : ℝ) : Prop :=
  (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ lam i j) ∧
  0 ≤ σ ∧
  Z.PosSemidef ∧
  ∀ (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ),
    G.IsSymm →
    r - (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) =
      (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) +
        σ * pepDistNorm G + (Z * G).trace

theorem isLemniIdentityDualPEPFeasible_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ) (σ : ℝ)
    (Z : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) (r : ℝ) :
    IsLemniIdentityDualPEPFeasible W lam σ Z r ↔
      (∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ lam i j) ∧
      0 ≤ σ ∧ Z.PosSemidef ∧
      ∀ (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ),
        G.IsSymm →
        r - (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) =
          (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) +
            σ * pepDistNorm G + (Z * G).trace := by rfl

/-- Optimal value of the identity-based distance-to-gradient dual PEP. -/
noncomputable def lemniIdentityDualPEPVal {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) : ℝ :=
  sInf {r : ℝ | ∃ lam σ Z, IsLemniIdentityDualPEPFeasible W lam σ Z r}

theorem lemniIdentityDualPEPVal_def {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    lemniIdentityDualPEPVal W =
      sInf {r : ℝ | ∃ lam σ Z, IsLemniIdentityDualPEPFeasible W lam σ Z r} := by rfl

private lemma mulVec_stdBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) :
    (A.mulVec (stdBasis i)) j = A j i := by
  rw [mulVec, dotProduct_stdBasis_right]

private lemma sum_erase_mul_pepSlack {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) :
    (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) =
      ∑ i : Option (Fin (N + 1)), ∑ j : Option (Fin (N + 1)), lam i j * pepSlack W F G i j := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pepSlack_self, mul_zero, zero_add]

/-- For unit lower triangular `W`, `(∑_{k < i} W i k * B k j) + B i j = (W * B) i j`. -/
theorem sum_Iio_add_diag_eq_mul {N : ℕ} {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    (hW : W.IsUnitLowerTriangular) (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (i j : Fin (N + 1)) :
    (∑ k ∈ Finset.Iio i, W i k * B k j) + B i j = (W * B) i j := by
  rw [Matrix.mul_apply]
  have hsplit : (Finset.univ : Finset (Fin (N + 1))) =
      Finset.Iio i ∪ insert i (Finset.Ioi i) := by
    ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_Iio, Finset.mem_insert,
      Finset.mem_Ioi, true_iff]; exact lt_trichotomy k i
  have hdisj : Disjoint (Finset.Iio i) (insert i (Finset.Ioi i)) := by
    rw [Finset.disjoint_left]; intro k hk₁ hk₂
    rcases Finset.mem_insert.mp hk₂ with rfl | hk₃
    · exact lt_irrefl _ (Finset.mem_Iio.mp hk₁)
    · exact lt_asymm (Finset.mem_Iio.mp hk₁) (Finset.mem_Ioi.mp hk₃)
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_insert (by simp), hW.apply_diag i, one_mul]
  have hgt : ∑ k ∈ Finset.Ioi i, W i k * B k j = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by rw [hW.apply_of_lt (Finset.mem_Ioi.mp hk), zero_mul]
  rw [hgt, add_zero]

private lemma dotProduct_pepGradCoord_mulVec_pepIterCoord {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ} (hG : G.IsSymm)
    (i j : Fin (N + 1)) :
    dotProduct (pepGradCoord (some j)) (G.mulVec (pepIterCoord W (some i))) =
      G (.inl ()) (.inr j) + G (.inr i) (.inr j) -
        (W * G.submatrix Sum.inr Sum.inr) i j := by
  rw [pepGradCoord_some, dotProduct_stdBasis_left, mulVec, dotProduct,
    Fintype.sum_sum_type, Fintype.sum_unique, PUnit.default_eq_unit, pepIterCoord_some_inl,
    mul_one, hG.apply (.inr j) (.inl ())]
  have hsum : ∑ k : Fin (N + 1), G (.inr j) (.inr k) * pepIterCoord W (some i) (.inr k) =
      -∑ k ∈ Finset.Iio i, W i k * (G.submatrix Sum.inr Sum.inr) k j := by
    simp only [pepIterCoord_some_inr, mul_ite, mul_neg, mul_zero]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_neg_distrib]
    congr 1; rw [show Finset.univ.filter (· < i) = Finset.Iio i by ext; simp]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [submatrix_apply, hG.apply (.inr j) (.inr k), mul_comm]
  rw [hsum, ← sum_Iio_add_diag_eq_mul hW (G.submatrix Sum.inr Sum.inr) i j, submatrix_apply]
  ring

/-- Explicit formula for `pepSlack W F G (some i) none`. -/
theorem pepSlack_some_none_of_isSymm {N : ℕ} (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (F : Fin (N + 1) → ℝ) (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ)
    (i : Fin (N + 1)) :
    pepSlack W F G (some i) none = F i - (1 / 2 : ℝ) * G (.inr i) (.inr i) := by
  rw [pepSlack_def, pepFunVal_some, pepFunVal_none, pepGradCoord_none, pepGradCoord_some,
    zero_dotProduct, sub_zero, sub_zero, sub_zero, dotProduct_stdBasis_left,
    mulVec_stdBasis_apply]

/-- Explicit formula for `pepSlack W F G none (some j)` when `W` is unit lower triangular and `G` is
symmetric. -/
theorem pepSlack_none_some_of_isSymm {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    (F : Fin (N + 1) → ℝ) {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ}
    (hG : G.IsSymm) (j : Fin (N + 1)) :
    pepSlack W F G none (some j) =
      -F j + G (.inl ()) (.inr j) - (W * G.submatrix Sum.inr Sum.inr) j j +
        (1 / 2 : ℝ) * G (.inr j) (.inr j) := by
  rw [pepSlack_def, pepFunVal_none, pepFunVal_some, pepIterCoord_none, zero_sub, zero_sub,
    mulVec_neg, dotProduct_neg, dotProduct_pepGradCoord_mulVec_pepIterCoord hW hG j j,
    pepGradCoord_none, pepGradCoord_some, zero_sub, mulVec_neg, dotProduct_neg, neg_dotProduct,
    neg_neg, dotProduct_stdBasis_left, mulVec_stdBasis_apply]
  ring

/-- Explicit formula for `pepSlack W F G (some i) (some j)` when `W` is unit lower triangular and
`G` is symmetric. -/
theorem pepSlack_some_some_of_isSymm {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    (F : Fin (N + 1) → ℝ) {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ}
    (hG : G.IsSymm) (i j : Fin (N + 1)) :
    pepSlack W F G (some i) (some j) =
      F i - F j + (W * G.submatrix Sum.inr Sum.inr) i j -
        (W * G.submatrix Sum.inr Sum.inr) j j -
        (1 / 2 : ℝ) * G (.inr i) (.inr i) + (1 / 2 : ℝ) * G (.inr j) (.inr j) := by
  rw [pepSlack_def, pepFunVal_some, pepFunVal_some, mulVec_sub, dotProduct_sub,
    dotProduct_pepGradCoord_mulVec_pepIterCoord hW hG i j,
    dotProduct_pepGradCoord_mulVec_pepIterCoord hW hG j j,
    pepGradCoord_some, pepGradCoord_some, mulVec_sub, dotProduct_sub, sub_dotProduct,
    sub_dotProduct, dotProduct_stdBasis_left, dotProduct_stdBasis_left,
    dotProduct_stdBasis_left, dotProduct_stdBasis_left, mulVec_stdBasis_apply,
    mulVec_stdBasis_apply, mulVec_stdBasis_apply, mulVec_stdBasis_apply,
    hG.apply (.inr j) (.inr i)]
  ring

/-- Bilinear trace identity `∑_{i, j} Λ i j * (W * B) i j = (symMatrix (Λᵀ * W) * B).trace` for
symmetric `B`. -/
theorem sum_mul_mul_eq_trace_symMatrix {N : ℕ}
    (Λ W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hB : B.IsSymm) :
    (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), Λ i j * (W * B) i j) =
      (symMatrix (Λᵀ * W) * B).trace := by
  have htr : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      (A * B).trace = ∑ k, ∑ j, A k j * B j k := fun A ↦ by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have htrT : ∀ A : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ,
      (Aᵀ * B).trace = (A * B).trace := fun A ↦ by
    rw [htr, htr, Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [transpose_apply, hB.apply j k]
  have hsym : (symMatrix (Λᵀ * W) * B).trace = ((Λᵀ * W) * B).trace := by
    rw [symMatrix_def, smul_mul_assoc, trace_smul, add_mul, trace_add, htrT, smul_eq_mul]
    ring
  rw [hsym, htr]
  calc
    (∑ i, ∑ j, Λ i j * (W * B) i j) =
        ∑ i, ∑ j, ∑ k, Λ i j * (W i k * B k j) :=
      Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
        rw [Matrix.mul_apply, Finset.mul_sum]
    _ = ∑ j, ∑ k, (∑ i, Λ i j * W i k) * B k j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    _ = ∑ j, ∑ k, (Λᵀ * W) j k * B k j :=
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by
        rw [Matrix.mul_apply]; rfl

private lemma sum_erase_mul_pepSlack_eq {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular)
    (lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ)
    (Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hΛ : ∀ i j : Fin (N + 1), lam (some i) (some j) = Λ i j)
    (cVal sVal : Fin (N + 1) → ℝ)
    (hs : ∀ j : Fin (N + 1), lam none (some j) + (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j = sVal j)
    (hc : ∀ i : Fin (N + 1),
      lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i - sVal i = cVal i)
    (F : Fin (N + 1) → ℝ) {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ}
    (hG : G.IsSymm) :
    (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) =
      (∑ i : Fin (N + 1), cVal i * (F i - (1 / 2 : ℝ) * G (.inr i) (.inr i))) +
        (∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) +
        (symMatrix (Λᵀ * W) * G.submatrix Sum.inr Sum.inr).trace -
        ∑ j : Fin (N + 1), sVal j * (W * G.submatrix Sum.inr Sum.inr) j j := by
  let B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := G.submatrix Sum.inr Sum.inr
  have hB : B.IsSymm := hG.submatrix Sum.inr
  rw [sum_erase_mul_pepSlack, Fintype.sum_option, Fintype.sum_option, pepSlack_self, mul_zero,
    zero_add]
  have hrow : ∀ i : Fin (N + 1),
      (∑ b : Option (Fin (N + 1)), lam (some i) b * pepSlack W F G (some i) b) =
        lam (some i) none * (F i - (1 / 2 : ℝ) * G (.inr i) (.inr i)) +
          ∑ j : Fin (N + 1), Λ i j *
            ((F i - (1 / 2 : ℝ) * G (.inr i) (.inr i)) -
              (F j - (1 / 2 : ℝ) * G (.inr j) (.inr j)) +
              (W * B) i j - (W * B) j j) := fun i ↦ by
    rw [Fintype.sum_option, pepSlack_some_none_of_isSymm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hΛ i j, pepSlack_some_some_of_isSymm hW F hG i j]; dsimp [B]; ring
  have hnone : (∑ j : Fin (N + 1), lam none (some j) * pepSlack W F G none (some j)) =
      -(∑ j : Fin (N + 1), lam none (some j) * (F j - (1 / 2 : ℝ) * G (.inr j) (.inr j))) +
        (∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) -
        ∑ j : Fin (N + 1), lam none (some j) * (W * B) j j := by
    simp_rw [pepSlack_none_some_of_isSymm hW F hG]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by dsimp [B]; ring
  simp_rw [hrow, Finset.sum_add_distrib]
  rw [hnone, ← sum_mul_mul_eq_trace_symMatrix Λ W hB]
  let φ : Fin (N + 1) → ℝ := fun i ↦ F i - (1 / 2 : ℝ) * G (.inr i) (.inr i)
  have hdbl : (∑ i : Fin (N + 1), ∑ j : Fin (N + 1),
        Λ i j * (φ i - φ j + (W * B) i j - (W * B) j j)) =
      (∑ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i * φ i) -
        (∑ j : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j * φ j) +
        (∑ i : Fin (N + 1), ∑ j : Fin (N + 1), Λ i j * (W * B) i j) -
        ∑ j : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j * (W * B) j j := by
    have hsplit : ∀ i j, Λ i j * (φ i - φ j + (W * B) i j - (W * B) j j) =
        Λ i j * φ i - Λ i j * φ j + Λ i j * (W * B) i j - Λ i j * (W * B) j j :=
      fun _ _ ↦ by ring
    simp only [hsplit, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i, ∑ j, Λ i j * φ i) = ∑ i, (Λ.mulVec (onesVec (Fin (N + 1)))) i * φ i :=
      Finset.sum_congr rfl fun i _ ↦ by rw [mulVec_onesVec, Finset.sum_mul]
    have h2 : (∑ i, ∑ j, Λ i j * φ j) = ∑ j, (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j * φ j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [transpose_mulVec_onesVec, Finset.sum_mul]
    have h3 : (∑ i, ∑ j, Λ i j * (W * B) j j) =
        ∑ j, (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j * (W * B) j j := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [transpose_mulVec_onesVec, Finset.sum_mul]
    rw [h1, h2, h3]
  change (-(∑ j, lam none (some j) * φ j) + (∑ j, lam none (some j) * G (.inl ()) (.inr j)) -
      ∑ j, lam none (some j) * (W * B) j j) +
    ((∑ i, lam (some i) none * φ i) +
      ∑ i, ∑ j, Λ i j * (φ i - φ j + (W * B) i j - (W * B) j j)) =
    (∑ i, cVal i * φ i) + (∑ j, lam none (some j) * G (.inl ()) (.inr j)) +
      (∑ i, ∑ j, Λ i j * (W * B) i j) - ∑ j, sVal j * (W * B) j j
  rw [hdbl]
  have hc_sum : (∑ i, cVal i * φ i) =
      (∑ i, lam (some i) none * φ i) + (∑ i, (Λ.mulVec (onesVec (Fin (N + 1)))) i * φ i) -
        (∑ i, lam none (some i) * φ i) - ∑ i, (Λᵀ.mulVec (onesVec (Fin (N + 1)))) i * φ i := by
    simp_rw [← hc, ← hs]
    simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    ring
  have hs_sum : (∑ j, sVal j * (W * B) j j) =
      (∑ j, lam none (some j) * (W * B) j j) +
        ∑ j, (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j * (W * B) j j := by
    simp_rw [← hs]
    simp only [add_mul, Finset.sum_add_distrib]
  linarith

/-- Trace decomposition of `scalarTopLeftBlock s₀ b D * G` for symmetric `G`. -/
theorem trace_scalarTopLeftBlock_mul {N : ℕ} (s₀ : ℝ) (b : Fin (N + 1) → ℝ)
    (D : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ} (hG : G.IsSymm) :
    (scalarTopLeftBlock s₀ b D * G).trace =
      s₀ * G (.inl ()) (.inl ()) + 2 * (∑ j : Fin (N + 1), b j * G (.inl ()) (.inr j)) +
        (D * G.submatrix Sum.inr Sum.inr).trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_sum_type, Fintype.sum_unique,
    PUnit.default_eq_unit, Matrix.mul_apply, scalarTopLeftBlock_inl_inl,
    scalarTopLeftBlock_inl_inr, scalarTopLeftBlock_inr_inl, scalarTopLeftBlock_inr_inr,
    submatrix_apply]
  have h1 : (∑ j : Fin (N + 1), b j * G (.inr j) (.inl ())) =
      ∑ j : Fin (N + 1), b j * G (.inl ()) (.inr j) :=
    Finset.sum_congr rfl fun j _ ↦ by rw [hG.apply (.inr j) (.inl ())]
  have h2 : (∑ i : Fin (N + 1), (b i * G (.inl ()) (.inr i) +
        ∑ j : Fin (N + 1), D i j * G (.inr j) (.inr i))) =
      (∑ i : Fin (N + 1), b i * G (.inl ()) (.inr i)) +
        ∑ i : Fin (N + 1), ∑ j : Fin (N + 1), D i j * G (.inr j) (.inr i) :=
    Finset.sum_add_distrib
  rw [h1, h2]; ring

/-- Trace identity `(vecMulVec (stdBasis k) (stdBasis k) * B).trace = B k k`. -/
theorem trace_vecMulVec_stdBasis_mul {N : ℕ} (k : Fin (N + 1))
    (B : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ) :
    (vecMulVec (stdBasis k) (stdBasis k) * B).trace = B k k := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecMulVec_apply]
  rw [Finset.sum_eq_single k]
  · rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hjk; rw [stdBasis_apply_ne hjk, mul_zero, zero_mul]
    · intro hk; exact (hk (Finset.mem_univ k)).elim
  · intro i _ hik
    exact Finset.sum_eq_zero fun j _ ↦ by rw [stdBasis_apply_ne hik, zero_mul, zero_mul]
  · intro hk; exact (hk (Finset.mem_univ k)).elim

private lemma eq_of_forall_isSymm_trace_mul_eq {m : Type*} [Fintype m]
    {Z₁ Z₂ : Matrix m m ℝ} (h₁ : Z₁.IsSymm) (h₂ : Z₂.IsSymm)
    (h : ∀ G : Matrix m m ℝ, G.IsSymm → (Z₁ * G).trace = (Z₂ * G).trace) :
    Z₁ = Z₂ := by
  let X : SymmFrobenius m := SymmFrobenius.ofIsSymm (Z₁ - Z₂) (h₁.sub h₂)
  have hsq : ‖X‖ ^ 2 = 0 := by
    rw [SymmFrobenius.norm_sq_eq_trace_sq, SymmFrobenius.toMatrix_ofIsSymm, sub_mul, trace_sub,
      h (Z₁ - Z₂) (h₁.sub h₂), sub_self]
  have hX0 : X = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  have hsub : Z₁ - Z₂ = 0 := by
    simpa [X, SymmFrobenius.toMatrix_ofIsSymm] using congrArg SymmFrobenius.toMatrix hX0
  exact sub_eq_zero.mp hsub

private lemma posSemidef_apply_eq_zero_of_diag_eq_zero {m : Type*} [Finite m]
    {Z : Matrix m m ℝ} (hZ : Z.PosSemidef) {i : m} (hii : Z i i = 0) (j : m) :
    Z i j = 0 := by
  cases nonempty_fintype m
  classical
  have hSymm : Z.IsSymm := isHermitian_iff_isSymm.mp hZ.isHermitian
  have hquad : ∀ t : ℝ, 0 ≤ 2 * t * Z i j + Z j j := fun t ↦ by
    have h := hZ.dotProduct_mulVec_nonneg (t • stdBasis i + stdBasis j)
    rw [star_trivial] at h
    simp only [mulVec_add, mulVec_smul, dotProduct_add, add_dotProduct, dotProduct_smul,
      smul_dotProduct, dotProduct_stdBasis_left, mulVec_stdBasis_apply, smul_eq_mul, hii] at h
    rw [hSymm.apply i j] at h
    linarith [show t * (t * 0 + Z i j) + (t * Z i j + Z j j) = 2 * t * Z i j + Z j j by ring]
  by_contra hne
  have h2 : 2 * Z i j ≠ 0 := mul_ne_zero two_ne_zero hne
  have hlt := hquad (-(Z j j + 1) / (2 * Z i j))
  have hcancel : 2 * (-(Z j j + 1) / (2 * Z i j)) * Z i j = -(Z j j + 1) :=
    calc
      2 * (-(Z j j + 1) / (2 * Z i j)) * Z i j =
          (-(Z j j + 1) / (2 * Z i j)) * (2 * Z i j) := by ring
      _ = -(Z j j + 1) := div_mul_cancel₀ _ h2
  linarith

private lemma isSymm_vecMulVec_self' {m : Type*} (u : m → ℝ) : (vecMulVec u u).IsSymm := by
  ext i j; simp [vecMulVec_apply, mul_comm]

private def normalizeDualDiag {N : ℕ}
    (lam₀ : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ)
    (sVal : Fin (N + 1) → ℝ) :
    Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ := fun a b ↦
  if a = b then
    match b with
    | none => 0
    | some j => sVal j - (lam₀ none (some j) +
        ∑ i ∈ Finset.univ.erase j, lam₀ (some i) (some j))
  else lam₀ a b

private lemma normalizeDualDiag_ne {N : ℕ}
    (lam₀ : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ)
    (sVal : Fin (N + 1) → ℝ) {a b : Option (Fin (N + 1))} (hab : a ≠ b) :
    normalizeDualDiag lam₀ sVal a b = lam₀ a b := by
  simp [normalizeDualDiag, hab]

private lemma normalizeDualDiag_none_some {N : ℕ}
    (lam₀ : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ)
    (sVal : Fin (N + 1) → ℝ) (j : Fin (N + 1)) :
    normalizeDualDiag lam₀ sVal none (some j) = lam₀ none (some j) :=
  normalizeDualDiag_ne lam₀ sVal (by simp)

private lemma normalizeDualDiag_some_none {N : ℕ}
    (lam₀ : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ)
    (sVal : Fin (N + 1) → ℝ) (i : Fin (N + 1)) :
    normalizeDualDiag lam₀ sVal (some i) none = lam₀ (some i) none :=
  normalizeDualDiag_ne lam₀ sVal (by simp)

private lemma sum_erase_normalizeDualDiag {N : ℕ}
    (W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (lam₀ : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ)
    (sVal : Fin (N + 1) → ℝ) (F : Fin (N + 1) → ℝ)
    (G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ) :
    (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i,
        normalizeDualDiag lam₀ sVal i j * pepSlack W F G i j) =
      ∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i,
        lam₀ i j * pepSlack W F G i j :=
  Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j hj ↦ by
    rw [normalizeDualDiag_ne lam₀ sVal (Finset.ne_of_mem_erase hj).symm]

private lemma colSum_normalizeDualDiag {N : ℕ}
    (lam₀ : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ)
    (sVal : Fin (N + 1) → ℝ) (Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ)
    (hΛ : ∀ i k : Fin (N + 1), Λ i k = normalizeDualDiag lam₀ sVal (some i) (some k))
    (j : Fin (N + 1)) :
    normalizeDualDiag lam₀ sVal none (some j) +
      (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j = sVal j := by
  rw [transpose_mulVec_onesVec, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
  have hne : ∀ i ∈ Finset.univ.erase j, Λ i j = lam₀ (some i) (some j) := fun i hi ↦ by
    rw [hΛ i j]
    exact normalizeDualDiag_ne lam₀ sVal fun h ↦ Finset.ne_of_mem_erase hi (Option.some.inj h)
  rw [Finset.sum_congr rfl hne, hΛ j j]
  dsimp [normalizeDualDiag]; simp; ring

/-- **Proposition 2.1 (`prop:distance-dual`)**: for any unit lower triangular `W` and scalar `r`,
the identity-based dual PEP (`eq:PEP-SDP-dual-with-identity`) is feasible at `r` if and only if
the compact dual PEP (`eq:PEP-SDP-dual-clean`) is feasible at `r`. -/
theorem exists_isDistIdentityDualPEPFeasible_iff {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) (r : ℝ) :
    (∃ lam σ Z, IsDistIdentityDualPEPFeasible W lam σ Z r) ↔
      ∃ Λ, IsDistDualPEPFeasible W Λ r := by
  constructor
  · rintro ⟨lam₀, σ, Z, hfeas⟩
    rw [isDistIdentityDualPEPFeasible_def] at hfeas
    rcases hfeas with ⟨hoff₀, _, hZ, hid₀⟩
    let lam := normalizeDualDiag lam₀ 0
    have hid : ∀ F G, G.IsSymm →
        r - F (Fin.last N) =
          (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) +
            σ * pepDistNorm G + (Z * G).trace := fun F G hG ↦ by
      rw [hid₀ F G hG, sum_erase_normalizeDualDiag]
    let Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i j ↦ lam (some i) (some j)
    have hs : ∀ j : Fin (N + 1),
        lam none (some j) + (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j = 0 :=
      colSum_normalizeDualDiag lam₀ 0 Λ (fun _ _ ↦ rfl)
    have hσ : σ = r := by
      have h0 := hid 0 0 isSymm_zero
      simp [pepSlack_def, pepDistNorm_apply] at h0; linarith
    have hc : ∀ k : Fin (N + 1),
        lam (some k) none + (Λ.mulVec (onesVec (Fin (N + 1)))) k - 0 =
          -stdBasis (Fin.last N) k := fun k ↦ by
      have hk := hid (stdBasis k) 0 isSymm_zero
      rw [sum_erase_mul_pepSlack_eq hW lam Λ (fun _ _ ↦ rfl)
        (fun i ↦ lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i - 0)
        0 hs (fun _ ↦ rfl) (stdBasis k) isSymm_zero] at hk
      simp only [Matrix.zero_apply, Pi.zero_apply, mul_zero, sub_zero, Finset.sum_const_zero,
        submatrix_zero, trace_zero, add_zero, pepDistNorm_apply, hσ, mul_one] at hk
      have hsum : (∑ i : Fin (N + 1),
            (lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i) * stdBasis k i) =
          lam (some k) none + (Λ.mulVec (onesVec (Fin (N + 1)))) k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; rw [stdBasis_apply_ne hik, mul_zero]
        · intro hk'; exact (hk' (Finset.mem_univ k)).elim
      rw [hsum] at hk
      by_cases hkl : k = Fin.last N
      · subst hkl; simp only [stdBasis_apply_same, sub_zero] at hk ⊢; linarith
      · simp only [stdBasis_apply_ne (Ne.symm hkl), stdBasis_apply_ne hkl, sub_zero, neg_zero]
          at hk ⊢
        linarith
    have hZ_eq : Z = scalarTopLeftBlock (r / 2)
        ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) := by
      refine eq_of_forall_isSymm_trace_mul_eq (isHermitian_iff_isSymm.mp hZ.isHermitian)
        (isSymm_scalarTopLeftBlock_iff.mpr
          ((symMatrix_isSymm _).neg.sub ((isSymm_vecMulVec_self' _).smul _))) fun G hG ↦ ?_
      have hG_id := hid 0 G hG
      rw [sum_erase_mul_pepSlack_eq hW lam Λ (fun _ _ ↦ rfl)
        (fun i ↦ -stdBasis (Fin.last N) i) 0 hs hc 0 hG] at hG_id
      simp only [Pi.zero_apply, zero_sub, zero_mul, Finset.sum_const_zero, sub_zero, hσ,
        pepDistNorm_apply] at hG_id
      have hc' : (∑ i : Fin (N + 1),
            -stdBasis (Fin.last N) i * -(1 / 2 * G (.inr i) (.inr i))) =
          (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) := by
        rw [Finset.sum_eq_single (Fin.last N)]
        · simp
        · intro i _ hi; rw [stdBasis_apply_ne hi, neg_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hu' : (∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) =
          -2 * ∑ j : Fin (N + 1),
            ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1))))) j * G (.inl ()) (.inr j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : lam none (some j) = -(Λᵀ.mulVec (onesVec (Fin (N + 1)))) j :=
          eq_neg_of_add_eq_zero_left (hs j)
        rw [hj]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hc', hu'] at hG_id
      have htr := trace_scalarTopLeftBlock_mul (r / 2)
        ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) hG
      rw [sub_mul, neg_mul, trace_sub, trace_neg, smul_mul_assoc, trace_smul,
        trace_vecMulVec_stdBasis_mul] at htr
      rw [htr]
      simp only [submatrix_apply, smul_eq_mul] at hG_id ⊢
      linarith
    refine ⟨Λ, ?_⟩
    rw [isDistDualPEPFeasible_def]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, hZ_eq ▸ hZ⟩
    · have hij' : (some i : Option (Fin (N + 1))) ≠ some j := fun h ↦ hij (Option.some.inj h)
      simpa only [Λ, lam, normalizeDualDiag_ne lam₀ 0 hij'] using hoff₀ (some i) (some j) hij'
    · have hj0 : 0 ≤ lam none (some j) := by
        simpa only [lam, normalizeDualDiag_none_some] using hoff₀ none (some j) (by simp)
      linarith [hs j]
    · have hi0 : 0 ≤ lam (some i) none := by
        simpa only [lam, normalizeDualDiag_some_none] using hoff₀ (some i) none (by simp)
      linarith [hc i]
  · rintro ⟨Λ, hΛ⟩
    rw [isDistDualPEPFeasible_def] at hΛ
    rcases hΛ with ⟨hoff, hcol, hrow, hZ⟩
    let lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ := fun a b ↦
      match a, b with
      | none, none => 0
      | none, some j => -(Λᵀ.mulVec (onesVec (Fin (N + 1)))) j
      | some i, none => -(Λ.mulVec (onesVec (Fin (N + 1)))) i - stdBasis (Fin.last N) i
      | some i, some j => Λ i j
    let Z := scalarTopLeftBlock (r / 2)
      ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
      (-symMatrix (Λᵀ * W) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))
    have hr_nn : 0 ≤ r := by
      have h := hZ.diag_nonneg (i := .inl ())
      rw [scalarTopLeftBlock_inl_inl] at h; linarith
    refine ⟨lam, r, Z, ?_⟩
    rw [isDistIdentityDualPEPFeasible_def]
    refine ⟨?_, hr_nn, hZ, fun F G hG ↦ ?_⟩
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · dsimp [lam]; linarith [hcol j]
      · dsimp [lam]; linarith [hrow i]
      · exact hoff i j (fun h ↦ hij (congrArg some h))
    · have hs : ∀ j : Fin (N + 1),
          lam none (some j) + (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j = 0 := fun j ↦ by
        dsimp [lam]; ring
      have hc : ∀ i : Fin (N + 1),
          lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i - 0 =
            -stdBasis (Fin.last N) i := fun i ↦ by
        dsimp [lam]; ring
      rw [sum_erase_mul_pepSlack_eq hW lam Λ (fun _ _ ↦ rfl)
        (fun i ↦ -stdBasis (Fin.last N) i) 0 hs hc F hG]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero]
      have hc_sum : (∑ i : Fin (N + 1),
            -stdBasis (Fin.last N) i * (F i - (1 / 2 : ℝ) * G (.inr i) (.inr i))) =
          -F (Fin.last N) + (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) := by
        rw [Finset.sum_eq_single (Fin.last N)]
        · simp; ring
        · intro i _ hi; rw [stdBasis_apply_ne hi, neg_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hc_sum, pepDistNorm_apply]
      have htr : (Z * G).trace =
          (r / 2) * G (.inl ()) (.inl ()) -
            (∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) +
            (-(symMatrix (Λᵀ * W) * G.submatrix Sum.inr Sum.inr).trace -
              (1 / 2 : ℝ) • (G.submatrix Sum.inr Sum.inr) (Fin.last N) (Fin.last N)) := by
        have htr0 := trace_scalarTopLeftBlock_mul (r / 2)
          ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
          (-symMatrix (Λᵀ * W) -
            (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) hG
        rw [sub_mul, neg_mul, trace_sub, trace_neg, smul_mul_assoc, trace_smul,
          trace_vecMulVec_stdBasis_mul] at htr0
        have hborder : 2 * (∑ j : Fin (N + 1),
              ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1))))) j * G (.inl ()) (.inr j)) =
            -(∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [lam]; ring
        rw [hborder] at htr0
        exact htr0.trans (by ring)
      rw [htr]; simp only [submatrix_apply, smul_eq_mul]; ring

/-- Equality of optimal values between the identity-based and compact distance-to-suboptimality
dual PEPs. -/
theorem distIdentityDualPEPVal_eq_distDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    distIdentityDualPEPVal W = distDualPEPVal W := by
  rw [distIdentityDualPEPVal_def, distDualPEPVal_def]
  congr 1; ext r; exact exists_isDistIdentityDualPEPFeasible_iff hW r

/-- Every feasible `(Λ, r)` in `IsDistDualPEPFeasible W Λ r` satisfies `0 ≤ r`. -/
theorem IsDistDualPEPFeasible.nonneg {N : ℕ} {W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (h : IsDistDualPEPFeasible W Λ r) : 0 ≤ r := by
  rw [isDistDualPEPFeasible_def] at h
  have hd := h.2.2.2.diag_nonneg (i := .inl ())
  rw [scalarTopLeftBlock_inl_inl] at hd; linarith

private lemma sum_erase_lam_mul_pepSlack_nonneg {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ}
    {F : Fin (N + 1) → ℝ} {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ}
    (hlam : ∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ lam i j)
    (hslack : ∀ i j : Option (Fin (N + 1)), i ≠ j → 0 ≤ pepSlack W F G i j) :
    0 ≤ ∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j :=
  Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j hj ↦
    have hij : i ≠ j := (Finset.ne_of_mem_erase hj).symm
    mul_nonneg (hlam i j hij) (hslack i j hij)

/-- **Weak duality for the distance-to-suboptimality PEP**: for unit lower triangular `W`, any
primal-feasible `(F, G)` and dual-feasible `(Λ, r)` satisfy `F (Fin.last N) ≤ r`. -/
theorem dist_pep_weak_duality {N : ℕ} {W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {F : Fin (N + 1) → ℝ} {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ} {r : ℝ}
    (hW : W.IsUnitLowerTriangular) (hp : IsDistPrimalPEPFeasible W F G)
    (hd : IsDistDualPEPFeasible W Λ r) :
    F (Fin.last N) ≤ r := by
  obtain ⟨lam, σ, Z, hId⟩ := (exists_isDistIdentityDualPEPFeasible_iff hW r).mpr ⟨Λ, hd⟩
  rw [isDistIdentityDualPEPFeasible_def] at hId
  rw [isDistPrimalPEPFeasible_def] at hp
  rcases hId with ⟨hlam, hσ, hZ, hid⟩
  rcases hp with ⟨hslack, hdist, hG⟩
  linarith [hid F G (isHermitian_iff_isSymm.mp hG.isHermitian),
    sum_erase_lam_mul_pepSlack_nonneg hlam hslack, mul_nonneg hσ hdist, hZ.trace_mul_nonneg hG]

/-- Weak duality inequality `distPrimalPEPVal W ≤ distDualPEPVal W` for unit lower triangular `W`.
-/
theorem distPrimalPEPVal_le_distDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    distPrimalPEPVal W ≤ distDualPEPVal W := by
  rw [distPrimalPEPVal_def, distDualPEPVal_def]
  obtain ⟨t, _, R, _, h1, h2, h3, hpd⟩ := exists_distance_dual_posDef_certificate hW
  have hne : {r : ℝ | ∃ Λ, IsDistDualPEPFeasible W Λ r}.Nonempty :=
    ⟨R, distanceDualMultiplier W t, isDistDualPEPFeasible_def _ _ _ |>.mpr
      ⟨h1, h2, h3, hpd.posSemidef⟩⟩
  refine csSup_le ⟨0, (0, 0), zero_isDistPrimalPEPFeasible W, rfl⟩ ?_
  rintro _ ⟨⟨F, G⟩, hp, rfl⟩
  exact le_csInf hne fun r ⟨Λ, hd⟩ ↦ dist_pep_weak_duality hW hp hd

/-- **Proposition 4.1 (`prop:gradient-dual`)**: for any unit lower triangular `W` and scalar `r`,
the identity-based gradient dual PEP (`eq:ogmg-main-identity`) is feasible at `r` if and only if
the compact gradient dual PEP (`eq:ogmg-PEP-SDP-dual-clean`) is feasible at `r`. -/
theorem exists_isGradIdentityDualPEPFeasible_iff {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) (r : ℝ) :
    (∃ lam σ Z, IsGradIdentityDualPEPFeasible W lam σ Z r) ↔
      ∃ Λ, IsGradDualPEPFeasible W Λ r := by
  constructor
  · rintro ⟨lam₀, σ, Z, hfeas⟩
    rw [isGradIdentityDualPEPFeasible_def] at hfeas
    rcases hfeas with ⟨hoff₀, _, hZ, hid₀⟩
    let sVal : Fin (N + 1) → ℝ := fun j ↦ -r * stdBasis 0 j
    let lam := normalizeDualDiag lam₀ sVal
    have hid : ∀ F G, G.IsSymm →
        r - (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) =
          (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) +
            σ * pepSuboptNorm F + (Z * G).trace := fun F G hG ↦ by
      rw [hid₀ F G hG, sum_erase_normalizeDualDiag]
    let Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i j ↦ lam (some i) (some j)
    have hs : ∀ j : Fin (N + 1),
        lam none (some j) + (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j = -r * stdBasis 0 j :=
      colSum_normalizeDualDiag lam₀ sVal Λ (fun _ _ ↦ rfl)
    have hσ : σ = r := by
      have h0 := hid 0 0 isSymm_zero
      simp [pepSlack_def, pepSuboptNorm_apply] at h0; linarith
    have hc : ∀ k : Fin (N + 1),
        lam (some k) none + (Λ.mulVec (onesVec (Fin (N + 1)))) k - (-r * stdBasis 0 k) =
          r * stdBasis 0 k := fun k ↦ by
      let G0 : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ := 0
      have hk := hid (stdBasis k) G0 isSymm_zero
      rw [sum_erase_mul_pepSlack_eq hW lam Λ (fun _ _ ↦ rfl)
        (fun i ↦ lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i - (-r * stdBasis 0 i))
        (fun j ↦ -r * stdBasis 0 j) hs (fun _ ↦ rfl) (stdBasis k) isSymm_zero] at hk
      have hB0 : G0.submatrix Sum.inr Sum.inr = 0 := by ext; rfl
      rw [hB0] at hk
      simp only [G0, trace_zero, Matrix.zero_apply, mul_zero, sub_zero,
        Finset.sum_const_zero, add_zero, pepSuboptNorm_apply, hσ] at hk
      have hsum : (∑ i : Fin (N + 1),
            (lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i - (-r * stdBasis 0 i)) *
              stdBasis k i) =
          lam (some k) none + (Λ.mulVec (onesVec (Fin (N + 1)))) k - (-r * stdBasis 0 k) := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; rw [stdBasis_apply_ne hik, mul_zero]
        · intro hk'; exact (hk' (Finset.mem_univ k)).elim
      rw [hsum] at hk
      by_cases hk0 : k = 0
      · subst hk0; simp only [stdBasis_apply_same] at hk ⊢; linarith
      · simp only [stdBasis_apply_ne (Ne.symm hk0), stdBasis_apply_ne hk0, mul_zero] at hk ⊢
        linarith
    let Z_g := -symMatrix (Λᵀ * W) - (r / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
      (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))
    let Z_target := scalarTopLeftBlock 0 (-(1 / 2 : ℝ) • fun j ↦ lam none (some j)) Z_g
    have hZ_eq : Z = Z_target := by
      refine eq_of_forall_isSymm_trace_mul_eq (isHermitian_iff_isSymm.mp hZ.isHermitian)
        (isSymm_scalarTopLeftBlock_iff.mpr
          (((symMatrix_isSymm _).neg.sub ((isSymm_vecMulVec_self' _).smul _)).sub
            ((isSymm_vecMulVec_self' _).smul _))) fun G hG ↦ ?_
      have hG_id := hid 0 G hG
      rw [sum_erase_mul_pepSlack_eq hW lam Λ (fun _ _ ↦ rfl)
        (fun i ↦ r * stdBasis 0 i) (fun j ↦ -r * stdBasis 0 j) hs hc 0 hG] at hG_id
      simp only [Pi.zero_apply, zero_sub, hσ, pepSuboptNorm_apply] at hG_id
      have hc' : (∑ i : Fin (N + 1),
            (r * stdBasis 0 i) * -(1 / 2 * G (.inr i) (.inr i))) =
          -(r / 2) * G (.inr 0) (.inr 0) := by
        rw [Finset.sum_eq_single 0]
        · simp; ring
        · intro i _ hi; rw [stdBasis_apply_ne hi, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs' : (∑ j : Fin (N + 1),
            (-r * stdBasis 0 j) * (W * G.submatrix Sum.inr Sum.inr) j j) =
          -r * G (.inr 0) (.inr 0) := by
        rw [Finset.sum_eq_single 0]
        · have hw0 := sum_Iio_add_diag_eq_mul hW (G.submatrix Sum.inr Sum.inr) 0 0
          have hI0 : (Finset.Iio (0 : Fin (N + 1))) = ∅ := by ext k; simp
          rw [hI0, Finset.sum_empty, zero_add] at hw0
          rw [← hw0, submatrix_apply, stdBasis_apply_same]; ring
        · intro j _ hj; rw [stdBasis_apply_ne hj, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hc', hs'] at hG_id
      have htr : (Z_target * G).trace =
          -(∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) +
            (-(symMatrix (Λᵀ * W) * G.submatrix Sum.inr Sum.inr).trace -
              (r / 2) • (G.submatrix Sum.inr Sum.inr) 0 0 -
              (1 / 2 : ℝ) • (G.submatrix Sum.inr Sum.inr) (Fin.last N) (Fin.last N)) := by
        have htr0 := trace_scalarTopLeftBlock_mul 0
          (-(1 / 2 : ℝ) • fun j ↦ lam none (some j)) Z_g hG
        have hborder : 2 * (∑ j : Fin (N + 1),
              ((-(1 / 2 : ℝ) • fun j ↦ lam none (some j)) j) * G (.inl ()) (.inr j)) =
            -(∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring
        rw [zero_mul, zero_add, hborder] at htr0
        dsimp only [Z_g] at htr0
        rw [sub_mul, sub_mul, neg_mul, trace_sub, trace_sub, trace_neg, smul_mul_assoc,
          smul_mul_assoc, trace_smul, trace_smul, trace_vecMulVec_stdBasis_mul,
          trace_vecMulVec_stdBasis_mul] at htr0
        exact htr0
      rw [htr]; simp only [submatrix_apply, smul_eq_mul] at hG_id ⊢
      linarith
    have hu0 : ∀ j : Fin (N + 1), lam none (some j) = 0 := fun j ↦ by
      have hz0 : Z_target (.inl ()) (.inl ()) = 0 := by simp [Z_target]
      have hzj := posSemidef_apply_eq_zero_of_diag_eq_zero (hZ_eq ▸ hZ) hz0 (.inr j)
      simp only [Z_target, scalarTopLeftBlock_inl_inr, Pi.smul_apply, smul_eq_mul] at hzj
      linarith
    have hZ_g_psd : Z_g.PosSemidef := by
      have hsub : Z_target.submatrix Sum.inr Sum.inr = Z_g := by ext i j; simp [Z_target]
      exact hsub ▸ (hZ_eq ▸ hZ).submatrix Sum.inr
    refine ⟨Λ, ?_⟩
    rw [isGradDualPEPFeasible_def]
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_, ?_, hZ_g_psd⟩
    · have hij' : (some i : Option (Fin (N + 1))) ≠ some j := fun h ↦ hij (Option.some.inj h)
      simpa only [Λ, lam, normalizeDualDiag_ne lam₀ sVal hij'] using hoff₀ (some i) (some j) hij'
    · have hi0 : 0 ≤ lam (some i) none := by
        simpa only [lam, normalizeDualDiag_some_none] using hoff₀ (some i) none (by simp)
      linarith [hc i]
    · ext j; have hsj := hs j; rw [hu0 j, zero_add] at hsj
      simpa [Pi.smul_apply, smul_eq_mul] using hsj
  · rintro ⟨Λ, hΛ⟩
    rw [isGradDualPEPFeasible_def] at hΛ
    rcases hΛ with ⟨hoff, hrow, hcol, hZg⟩
    have hr_nn : 0 ≤ r := by
      have h1 : ∑ j : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j = -r := by
        rw [hcol]; simp only [Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; rw [stdBasis_apply_ne hj, mul_zero]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have h2 : ∑ j : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j =
          ∑ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i := by
        simp_rw [transpose_mulVec_onesVec, mulVec_onesVec]; exact Finset.sum_comm
      have h3 : ∑ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ hrow i
      linarith
    let lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ := fun a b ↦
      match a, b with
      | none, _ => 0
      | some i, none => -(Λ.mulVec (onesVec (Fin (N + 1)))) i
      | some i, some j => Λ i j
    let Z_g := -symMatrix (Λᵀ * W) - (r / 2) • vecMulVec (stdBasis 0) (stdBasis 0) -
      (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))
    let Z : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ := scalarTopLeftBlock 0 0 Z_g
    have hZ_psd : Z.PosSemidef := by
      refine PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.mpr
          (isSymm_scalarTopLeftBlock_iff.mpr (isHermitian_iff_isSymm.mp hZg.isHermitian)))
        fun w ↦ ?_
      rw [star_trivial]
      have hquad : dotProduct w (Z.mulVec w) =
          dotProduct (fun i ↦ w (.inr i)) (Z_g.mulVec (fun i ↦ w (.inr i))) := by
        simp [Z, dotProduct, mulVec, Fintype.sum_sum_type]
      rw [hquad]
      simpa only [star_trivial] using hZg.dotProduct_mulVec_nonneg (fun i ↦ w (.inr i))
    refine ⟨lam, r, Z, ?_⟩
    rw [isGradIdentityDualPEPFeasible_def]
    refine ⟨?_, hr_nn, hZ_psd, fun F G hG ↦ ?_⟩
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · exact le_rfl
      · dsimp [lam]; linarith [hrow i]
      · exact hoff i j (fun h ↦ hij (congrArg some h))
    · have hs : ∀ j : Fin (N + 1),
          lam none (some j) + (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j =
            -r * stdBasis 0 j := fun j ↦ by
        dsimp [lam]; rw [zero_add, hcol]; simp [Pi.smul_apply]
      have hc : ∀ i : Fin (N + 1),
          lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i - (-r * stdBasis 0 i) =
            r * stdBasis 0 i := fun i ↦ by
        dsimp [lam]; ring
      rw [sum_erase_mul_pepSlack_eq hW lam Λ (fun _ _ ↦ rfl)
        (fun i ↦ r * stdBasis 0 i) (fun j ↦ -r * stdBasis 0 j) hs hc F hG]
      have hu_sum : (∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) = 0 := by
        simp [lam]
      have hc_sum : (∑ i : Fin (N + 1),
            (r * stdBasis 0 i) * (F i - (1 / 2 : ℝ) * G (.inr i) (.inr i))) =
          r * F 0 - (r / 2) * G (.inr 0) (.inr 0) := by
        rw [Finset.sum_eq_single 0]
        · simp; ring
        · intro i _ hi; rw [stdBasis_apply_ne hi, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      have hs_sum : (∑ j : Fin (N + 1),
            (-r * stdBasis 0 j) * (W * G.submatrix Sum.inr Sum.inr) j j) =
          -r * G (.inr 0) (.inr 0) := by
        rw [Finset.sum_eq_single 0]
        · have hw0 := sum_Iio_add_diag_eq_mul hW (G.submatrix Sum.inr Sum.inr) 0 0
          have hI0 : (Finset.Iio (0 : Fin (N + 1))) = ∅ := by ext k; simp
          rw [hI0, Finset.sum_empty, zero_add] at hw0
          rw [← hw0, submatrix_apply, stdBasis_apply_same]; ring
        · intro j _ hj; rw [stdBasis_apply_ne hj, mul_zero, zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hu_sum, hc_sum, hs_sum, pepSuboptNorm_apply]
      have htr : (Z * G).trace =
          -(symMatrix (Λᵀ * W) * G.submatrix Sum.inr Sum.inr).trace -
            (r / 2) • (G.submatrix Sum.inr Sum.inr) 0 0 -
            (1 / 2 : ℝ) • (G.submatrix Sum.inr Sum.inr) (Fin.last N) (Fin.last N) := by
        have htr0 := trace_scalarTopLeftBlock_mul 0 0 Z_g hG
        simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, zero_add] at htr0
        dsimp only [Z_g] at htr0
        rw [sub_mul, sub_mul, neg_mul, trace_sub, trace_sub, trace_neg, smul_mul_assoc,
          smul_mul_assoc, trace_smul, trace_smul, trace_vecMulVec_stdBasis_mul,
          trace_vecMulVec_stdBasis_mul] at htr0
        exact htr0
      rw [htr]; simp only [submatrix_apply, smul_eq_mul]; ring

/-- Equality of optimal values between the identity-based and compact suboptimality-to-gradient
dual PEPs. -/
theorem gradIdentityDualPEPVal_eq_gradDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    gradIdentityDualPEPVal W = gradDualPEPVal W := by
  rw [gradIdentityDualPEPVal_def, gradDualPEPVal_def]
  congr 1; ext r; exact exists_isGradIdentityDualPEPFeasible_iff hW r

/-- Every feasible `(Λ, r)` in `IsGradDualPEPFeasible W Λ r` satisfies `0 ≤ r`. -/
theorem IsGradDualPEPFeasible.nonneg {N : ℕ} {W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (h : IsGradDualPEPFeasible W Λ r) : 0 ≤ r := by
  rw [isGradDualPEPFeasible_def] at h
  rcases h with ⟨_, hrow, hcol, _⟩
  have h1 : ∑ j : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j = -r := by
    rw [hcol]; simp only [Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro j _ hj; rw [stdBasis_apply_ne hj, mul_zero]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have h2 : ∑ j : Fin (N + 1), (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j =
      ∑ i : Fin (N + 1), (Λ.mulVec (onesVec (Fin (N + 1)))) i := by
    simp_rw [transpose_mulVec_onesVec, mulVec_onesVec]; exact Finset.sum_comm
  linarith [Finset.sum_nonpos fun i (_ : i ∈ Finset.univ) ↦ hrow i]

/-- **Weak duality for the suboptimality-to-gradient PEP**: for unit lower triangular `W`, any
primal-feasible `(F, G)` and dual-feasible `(Λ, r)` satisfy
`(1 / 2) * G (.inr (Fin.last N)) (.inr (Fin.last N)) ≤ r`. -/
theorem grad_pep_weak_duality {N : ℕ} {W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {F : Fin (N + 1) → ℝ} {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ} {r : ℝ}
    (hW : W.IsUnitLowerTriangular) (hp : IsGradPrimalPEPFeasible W F G)
    (hd : IsGradDualPEPFeasible W Λ r) :
    (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) ≤ r := by
  obtain ⟨lam, σ, Z, hId⟩ := (exists_isGradIdentityDualPEPFeasible_iff hW r).mpr ⟨Λ, hd⟩
  rw [isGradIdentityDualPEPFeasible_def] at hId
  rw [isGradPrimalPEPFeasible_def] at hp
  rcases hId with ⟨hlam, hσ, hZ, hid⟩
  rcases hp with ⟨hslack, hsub, hG⟩
  linarith [hid F G (isHermitian_iff_isSymm.mp hG.isHermitian),
    sum_erase_lam_mul_pepSlack_nonneg hlam hslack, mul_nonneg hσ hsub, hZ.trace_mul_nonneg hG]

/-- Weak duality inequality `gradPrimalPEPVal W ≤ gradDualPEPVal W` for unit lower triangular `W`.
-/
theorem gradPrimalPEPVal_le_gradDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    gradPrimalPEPVal W ≤ gradDualPEPVal W := by
  rw [gradPrimalPEPVal_def, gradDualPEPVal_def]
  obtain ⟨t, _, _, h1, h2, h3, hpd⟩ := exists_gradient_dual_posDef_certificate hW
  have hne : {r : ℝ | ∃ Λ, IsGradDualPEPFeasible W Λ r}.Nonempty :=
    ⟨2 * t * coerciveHeadWeight W, gradientDualMultiplier W t,
      isGradDualPEPFeasible_def _ _ _ |>.mpr ⟨h1, h2, h3, hpd.posSemidef⟩⟩
  refine csSup_le ⟨0, (0, 0), zero_isGradPrimalPEPFeasible W, by simp⟩ ?_
  rintro _ ⟨⟨F, G⟩, hp, rfl⟩
  exact le_csInf hne fun r ⟨Λ, hd⟩ ↦ grad_pep_weak_duality hW hp hd

/-- **Proposition 5.1 (`prop:lemni-dual`)**: for any unit lower triangular `W` and scalar `r`,
the identity-based distance-to-gradient dual PEP (`eq:lemni-main-identity`) is feasible at `r` if
and only if the compact distance-to-gradient dual PEP (`eq:lemni-PEP-SDP-dual-clean`) is feasible
at `r`. -/
theorem exists_isLemniIdentityDualPEPFeasible_iff {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) (r : ℝ) :
    (∃ lam σ Z, IsLemniIdentityDualPEPFeasible W lam σ Z r) ↔
      ∃ Λ, IsLemniDualPEPFeasible W Λ r := by
  constructor
  · rintro ⟨lam₀, σ, Z, hfeas⟩
    rw [isLemniIdentityDualPEPFeasible_def] at hfeas
    rcases hfeas with ⟨hoff₀, _, hZ, hid₀⟩
    let lam := normalizeDualDiag lam₀ 0
    have hid : ∀ F G, G.IsSymm →
        r - (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) =
          (∑ i : Option (Fin (N + 1)), ∑ j ∈ Finset.univ.erase i, lam i j * pepSlack W F G i j) +
            σ * pepDistNorm G + (Z * G).trace := fun F G hG ↦ by
      rw [hid₀ F G hG, sum_erase_normalizeDualDiag]
    let Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ := fun i j ↦ lam (some i) (some j)
    have hs : ∀ j : Fin (N + 1),
        lam none (some j) + (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j = 0 :=
      colSum_normalizeDualDiag lam₀ 0 Λ (fun _ _ ↦ rfl)
    have hσ : σ = r := by
      have h0 := hid 0 0 isSymm_zero
      simp [pepSlack_def, pepDistNorm_apply] at h0; linarith
    have hc : ∀ k : Fin (N + 1),
        lam (some k) none + (Λ.mulVec (onesVec (Fin (N + 1)))) k - 0 = 0 := fun k ↦ by
      have hk := hid (stdBasis k) 0 isSymm_zero
      rw [sum_erase_mul_pepSlack_eq hW lam Λ (fun _ _ ↦ rfl)
        (fun i ↦ lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i - 0)
        0 hs (fun _ ↦ rfl) (stdBasis k) isSymm_zero] at hk
      simp only [Matrix.zero_apply, Pi.zero_apply, mul_zero, sub_zero, Finset.sum_const_zero,
        submatrix_zero, trace_zero, add_zero, pepDistNorm_apply, hσ, mul_one] at hk ⊢
      have hsum : (∑ i : Fin (N + 1),
            (lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i) * stdBasis k i) =
          lam (some k) none + (Λ.mulVec (onesVec (Fin (N + 1)))) k := by
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; rw [stdBasis_apply_ne hik, mul_zero]
        · intro hk'; exact (hk' (Finset.mem_univ k)).elim
      rw [hsum] at hk; linarith
    have hZ_eq : Z = scalarTopLeftBlock (r / 2)
        ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) := by
      refine eq_of_forall_isSymm_trace_mul_eq (isHermitian_iff_isSymm.mp hZ.isHermitian)
        (isSymm_scalarTopLeftBlock_iff.mpr
          ((symMatrix_isSymm _).neg.sub ((isSymm_vecMulVec_self' _).smul _))) fun G hG ↦ ?_
      have hG_id := hid 0 G hG
      rw [sum_erase_mul_pepSlack_eq hW lam Λ (fun _ _ ↦ rfl) 0 0 hs hc 0 hG] at hG_id
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, zero_add, hσ,
        pepDistNorm_apply] at hG_id
      have hu' : (∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) =
          -2 * ∑ j : Fin (N + 1),
            ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1))))) j * G (.inl ()) (.inr j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hj : lam none (some j) = -(Λᵀ.mulVec (onesVec (Fin (N + 1)))) j :=
          eq_neg_of_add_eq_zero_left (hs j)
        rw [hj]; simp only [Pi.smul_apply, smul_eq_mul]; ring
      rw [hu'] at hG_id
      have htr := trace_scalarTopLeftBlock_mul (r / 2)
        ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
        (-symMatrix (Λᵀ * W) -
          (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) hG
      rw [sub_mul, neg_mul, trace_sub, trace_neg, smul_mul_assoc, trace_smul,
        trace_vecMulVec_stdBasis_mul] at htr
      rw [htr]; simp only [submatrix_apply, smul_eq_mul] at hG_id ⊢
      linarith
    refine ⟨Λ, ?_⟩
    rw [isLemniDualPEPFeasible_def]
    refine ⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun i ↦ ?_, hZ_eq ▸ hZ⟩
    · have hij' : (some i : Option (Fin (N + 1))) ≠ some j := fun h ↦ hij (Option.some.inj h)
      simpa only [Λ, lam, normalizeDualDiag_ne lam₀ 0 hij'] using hoff₀ (some i) (some j) hij'
    · have hj0 : 0 ≤ lam none (some j) := by
        simpa only [lam, normalizeDualDiag_none_some] using hoff₀ none (some j) (by simp)
      linarith [hs j]
    · have hi0 : 0 ≤ lam (some i) none := by
        simpa only [lam, normalizeDualDiag_some_none] using hoff₀ (some i) none (by simp)
      linarith [hc i]
  · rintro ⟨Λ, hΛ⟩
    rw [isLemniDualPEPFeasible_def] at hΛ
    rcases hΛ with ⟨hoff, hcol, hrow, hZ⟩
    let lam : Matrix (Option (Fin (N + 1))) (Option (Fin (N + 1))) ℝ := fun a b ↦
      match a, b with
      | none, none => 0
      | none, some j => -(Λᵀ.mulVec (onesVec (Fin (N + 1)))) j
      | some i, none => -(Λ.mulVec (onesVec (Fin (N + 1)))) i
      | some i, some j => Λ i j
    let Z := scalarTopLeftBlock (r / 2)
      ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
      (-symMatrix (Λᵀ * W) -
        (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N)))
    have hr_nn : 0 ≤ r := by
      have h := hZ.diag_nonneg (i := .inl ())
      rw [scalarTopLeftBlock_inl_inl] at h; linarith
    refine ⟨lam, r, Z, ?_⟩
    rw [isLemniIdentityDualPEPFeasible_def]
    refine ⟨?_, hr_nn, hZ, fun F G hG ↦ ?_⟩
    · rintro (_ | i) (_ | j) hij
      · exact (hij rfl).elim
      · dsimp [lam]; linarith [hcol j]
      · dsimp [lam]; linarith [hrow i]
      · exact hoff i j (fun h ↦ hij (congrArg some h))
    · have hs : ∀ j : Fin (N + 1),
          lam none (some j) + (Λᵀ.mulVec (onesVec (Fin (N + 1)))) j = 0 := fun j ↦ by
        dsimp [lam]; ring
      have hc : ∀ i : Fin (N + 1),
          lam (some i) none + (Λ.mulVec (onesVec (Fin (N + 1)))) i - 0 = 0 := fun i ↦ by
        dsimp [lam]; ring
      rw [sum_erase_mul_pepSlack_eq hW lam Λ (fun _ _ ↦ rfl) 0 0 hs hc F hG]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, sub_zero, zero_add,
        pepDistNorm_apply]
      have htr : (Z * G).trace =
          (r / 2) * G (.inl ()) (.inl ()) -
            (∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) +
            (-(symMatrix (Λᵀ * W) * G.submatrix Sum.inr Sum.inr).trace -
              (1 / 2 : ℝ) • (G.submatrix Sum.inr Sum.inr) (Fin.last N) (Fin.last N)) := by
        have htr0 := trace_scalarTopLeftBlock_mul (r / 2)
          ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1)))))
          (-symMatrix (Λᵀ * W) -
            (1 / 2 : ℝ) • vecMulVec (stdBasis (Fin.last N)) (stdBasis (Fin.last N))) hG
        rw [sub_mul, neg_mul, trace_sub, trace_neg, smul_mul_assoc, trace_smul,
          trace_vecMulVec_stdBasis_mul] at htr0
        have hborder : 2 * (∑ j : Fin (N + 1),
              ((1 / 2 : ℝ) • (Λᵀ.mulVec (onesVec (Fin (N + 1))))) j * G (.inl ()) (.inr j)) =
            -(∑ j : Fin (N + 1), lam none (some j) * G (.inl ()) (.inr j)) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by dsimp [lam]; ring
        rw [hborder] at htr0
        exact htr0.trans (by ring)
      rw [htr]; simp only [submatrix_apply, smul_eq_mul]; ring

/-- Equality of optimal values between the identity-based and compact distance-to-gradient dual
PEPs. -/
theorem lemniIdentityDualPEPVal_eq_lemniDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    lemniIdentityDualPEPVal W = lemniDualPEPVal W := by
  rw [lemniIdentityDualPEPVal_def, lemniDualPEPVal_def]
  congr 1; ext r; exact exists_isLemniIdentityDualPEPFeasible_iff hW r

/-- Every feasible `(Λ, r)` in `IsLemniDualPEPFeasible W Λ r` satisfies `0 ≤ r`. -/
theorem IsLemniDualPEPFeasible.nonneg {N : ℕ} {W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} {r : ℝ}
    (h : IsLemniDualPEPFeasible W Λ r) : 0 ≤ r := by
  rw [isLemniDualPEPFeasible_def] at h
  have hd := h.2.2.2.diag_nonneg (i := .inl ())
  rw [scalarTopLeftBlock_inl_inl] at hd; linarith

/-- **Weak duality for the distance-to-gradient PEP**: for unit lower triangular `W`, any
primal-feasible `(F, G)` and dual-feasible `(Λ, r)` satisfy
`(1 / 2) * G (.inr (Fin.last N)) (.inr (Fin.last N)) ≤ r`. -/
theorem lemni_pep_weak_duality {N : ℕ} {W Λ : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ}
    {F : Fin (N + 1) → ℝ} {G : Matrix (Unit ⊕ Fin (N + 1)) (Unit ⊕ Fin (N + 1)) ℝ} {r : ℝ}
    (hW : W.IsUnitLowerTriangular) (hp : IsLemniPrimalPEPFeasible W F G)
    (hd : IsLemniDualPEPFeasible W Λ r) :
    (1 / 2 : ℝ) * G (.inr (Fin.last N)) (.inr (Fin.last N)) ≤ r := by
  obtain ⟨lam, σ, Z, hId⟩ := (exists_isLemniIdentityDualPEPFeasible_iff hW r).mpr ⟨Λ, hd⟩
  rw [isLemniIdentityDualPEPFeasible_def] at hId
  rw [isLemniPrimalPEPFeasible_def] at hp
  rcases hId with ⟨hlam, hσ, hZ, hid⟩
  rcases hp with ⟨hslack, hdist, hG⟩
  linarith [hid F G (isHermitian_iff_isSymm.mp hG.isHermitian),
    sum_erase_lam_mul_pepSlack_nonneg hlam hslack, mul_nonneg hσ hdist, hZ.trace_mul_nonneg hG]

/-- Weak duality inequality `lemniPrimalPEPVal W ≤ lemniDualPEPVal W` for unit lower triangular `W`.
-/
theorem lemniPrimalPEPVal_le_lemniDualPEPVal {N : ℕ}
    {W : Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ} (hW : W.IsUnitLowerTriangular) :
    lemniPrimalPEPVal W ≤ lemniDualPEPVal W := by
  rw [lemniPrimalPEPVal_def, lemniDualPEPVal_def]
  obtain ⟨t, _, R, _, h1, h2, h3, hpd⟩ := exists_lemni_dual_posDef_certificate hW
  have hne : {r : ℝ | ∃ Λ, IsLemniDualPEPFeasible W Λ r}.Nonempty :=
    ⟨R, lemniDualMultiplier W t, isLemniDualPEPFeasible_def _ _ _ |>.mpr
      ⟨h1, h2, h3, hpd.posSemidef⟩⟩
  refine csSup_le ⟨0, (0, 0), zero_isLemniPrimalPEPFeasible W, by simp⟩ ?_
  rintro _ ⟨⟨F, G⟩, hp, rfl⟩
  exact le_csInf hne fun r ⟨Λ, hd⟩ ↦ lemni_pep_weak_duality hW hp hd

end DualPEPDerivations

end Papers.arxiv_2609_07671
