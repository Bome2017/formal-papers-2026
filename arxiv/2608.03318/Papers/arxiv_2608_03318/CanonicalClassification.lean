module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liding Xu, Sebastian Pokutta, "Joint-Range
   Inequalities for Nonconvex QCQPs", arXiv:2608.03318, https://arxiv.org/abs/2608.03318.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Papers.arxiv_2608_03318.Defs
public import Papers.arxiv_2608_03318.ParabolicHull
public import Papers.arxiv_2608_03318.QuadraticRangeConvexity

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import all Papers.arxiv_2608_03318.Defs

/-!
# Canonical Reduction, Joint-Range Classification, and 4D Parabolic Example

Formalization of Appendix A.2–A.5 (`sec:app-canonical-transformation`, `prop:Q-cases`,
`prop:b1-active`, `prop:t2-nonzero`, `thm:classification`, `ex:parabolic`), the complete
bidirectional equivalences (`thm:fbop-fixed-direction`, `thm:fbop-ray-converse`,
`thm:fbop-global-convexity`, `char.nonconvexity`, `cor:LD-necessary`), and `alg:joint-range`
correctness from Liding Xu and Sebastian Pokutta, *Joint-Range Inequalities for Nonconvex QCQPs*
(`arXiv:2608.03318`).

## Source correspondence

- `main.tex`, Algorithm `alg:joint-range` (lines 721–759) and
  Appendix A.1–A.5 (lines 1704–2436).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2608_03318

open scoped InnerProductSpace RealInnerProductSpace Matrix Pointwise

noncomputable section

public section

private abbrev ltIdx (n m : ℕ) : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.1 < m
private lemma mem_commonKernel_iff' {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ commonKernel Θ₁ Θ₂ ↔
      Matrix.toEuclideanLin Θ₁.toMatrix x = 0 ∧ Matrix.toEuclideanLin Θ₂.toMatrix x = 0 := Iff.rfl
private lemma condB3_iff' {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ} :
    CondB3 Θ₁ Θ₂ d ↔ ∃ x, quadHomog Θ₁ Θ₂ x = (-d.1, -d.2) := Iff.rfl
private lemma quadHomogEval_smul_mat' {n : ℕ} (c : ℝ) (Q : Matrix.SymmFrobenius (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : quadHomogEval (c • Q) x = c * quadHomogEval Q x := by
  rw [quadHomogEval_def, quadHomogEval_def, show (c • Q).toMatrix = c • Q.toMatrix from rfl,
    Matrix.smul_mulVec, WithLp.toLp_smul, inner_smul_right]

/-! ### Step 1: Simultaneous Diagonalization and Inertia Analysis (`prop:Q-cases`) -/

/-- Under `(b2)` and $\|d\|_2 = 1$, $\Theta_1 = d_1 \bar{Q}_d$ (`prop:Q-cases`). -/
theorem eq_smul_aggQuad_left {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d) : Θ₁ = d.1 • aggQuad Θ₁ Θ₂ d := by
  rw [aggQuad_def, smul_add, smul_smul, smul_smul, mul_comm d.1 d.2, ← smul_smul d.2 d.1 Θ₂,
    ← show d.2 • Θ₁ = d.1 • Θ₂ from hB2, smul_smul, ← add_smul,
    show d.1 * d.1 + d.2 * d.2 = d.1 ^ 2 + d.2 ^ 2 by ring, hd, one_smul]
/-- Under `(b2)` and $\|d\|_2 = 1$, $\Theta_2 = d_2 \bar{Q}_d$ (`prop:Q-cases`). -/
theorem eq_smul_aggQuad_right {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d) : Θ₂ = d.2 • aggQuad Θ₁ Θ₂ d := by
  rw [aggQuad_def, smul_add, smul_smul, smul_smul, mul_comm d.2 d.1, ← smul_smul d.1 d.2 Θ₁,
    show d.2 • Θ₁ = d.1 • Θ₂ from hB2, smul_smul, ← add_smul,
    show d.1 * d.1 + d.2 * d.2 = d.1 ^ 2 + d.2 ^ 2 by ring, hd, one_smul]
/-- Under `(b2)` and $\|d\|_2 = 1$, $\ker \Theta_1 \cap \ker \Theta_2 = \ker \bar{Q}_d$. -/
theorem commonKernel_eq_ker_aggQuad {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d) :
    commonKernel Θ₁ Θ₂ = LinearMap.ker (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ d).toMatrix) := by
  ext x; simp only [mem_commonKernel_iff', LinearMap.mem_ker]
  refine ⟨fun ⟨h1, h2⟩ ↦ by rw [aggQuad_def]; simp [h1, h2], fun hx ↦ ⟨?_, ?_⟩⟩ <;>
    [rw [eq_smul_aggQuad_left hd hB2]; rw [eq_smul_aggQuad_right hd hB2]] <;> simp [hx]
/-- Under `(b2)` and $\|d\|_2 = 1$, $F_H(x) = q_d(x)\, d = (x^\top \bar{Q}_d x)\, d$
(`eq:app-FH-Q`). -/
theorem quadHomog_eq_aggQuad {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d) (x : EuclideanSpace ℝ (Fin n)) :
    quadHomog Θ₁ Θ₂ x =
      (quadHomogEval (aggQuad Θ₁ Θ₂ d) x * d.1, quadHomogEval (aggQuad Θ₁ Θ₂ d) x * d.2) := by
  ext <;> simp only [quadHomog_apply] <;>
    [(conv_lhs => rw [eq_smul_aggQuad_left hd hB2]);
      (conv_lhs => rw [eq_smul_aggQuad_right hd hB2])] <;> rw [quadHomogEval_smul_mat', mul_comm]

/-- Number of strictly positive eigenvalues of $Q \in \mathbb{S}^n$. -/
def quadPosCount {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin n ↦ 0 < Q.isHermitian_toMatrix.eigenvalues i).card
/-- Number of strictly negative eigenvalues of $Q \in \mathbb{S}^n$. -/
def quadNegCount {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin n ↦ Q.isHermitian_toMatrix.eigenvalues i < 0).card
/-- Number of zero eigenvalues of $Q \in \mathbb{S}^n$. -/
def quadZeroCount {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin n ↦ Q.isHermitian_toMatrix.eigenvalues i = 0).card
/-- Spectral partition $m_+ + m_- + m_0^{\mathrm{full}} = n$. -/
theorem quadPosCount_add_neg_add_zero {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) :
    quadPosCount Q + quadNegCount Q + quadZeroCount Q = n := by
  classical unfold quadPosCount quadNegCount quadZeroCount
  simp only [Finset.card_filter, ← Finset.sum_add_distrib]
  refine (Finset.sum_congr rfl (g := fun _ ↦ 1) fun i _ ↦ ?_).trans (by simp)
  rcases lt_trichotomy (Q.isHermitian_toMatrix.eigenvalues i) 0 with h | h | h
  exacts [by simp [h, h.ne, not_lt.mpr h.le], by simp [h], by simp [h, h.ne', not_lt.mpr h.le]]
theorem quadPosCount_le {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) : quadPosCount Q ≤ n :=
  by have := quadPosCount_add_neg_add_zero Q; omega
theorem quadPosCount_add_neg_le {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) :
    quadPosCount Q + quadNegCount Q ≤ n := by have := quadPosCount_add_neg_add_zero Q; omega

/-- Compression of $\bar{Q}_d$ onto $(\ker \Theta_1 \cap \ker \Theta_2)^\perp$. -/
def activeQuadOp {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) :
    (commonKernel Θ₁ Θ₂)ᗮ →ₗ[ℝ] (commonKernel Θ₁ Θ₂)ᗮ :=
  (commonKernel Θ₁ Θ₂)ᗮ.orthogonalProjectionOnto.toLinearMap.comp
    ((Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ d).toMatrix).comp (commonKernel Θ₁ Θ₂)ᗮ.subtype)
/-- Symmetry of `activeQuadOp`. -/
theorem activeQuadOp_isSymmetric {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) :
    (activeQuadOp Θ₁ Θ₂ d).IsSymmetric := fun u v ↦ by
  let K := commonKernel Θ₁ Θ₂; let T := Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ d).toMatrix
  have hp z (w : Kᗮ) : inner ℝ (Kᗮ.starProjection z) w.1 = inner ℝ z w.1 := by
    have := Submodule.starProjection_inner_eq_zero z w.1 w.2; rw [inner_sub_left] at this; linarith
  change inner ℝ (Kᗮ.starProjection (T u.1)) v.1 = inner ℝ u.1 (Kᗮ.starProjection (T v.1))
  rw [hp _ v, (Matrix.isSymmetric_toEuclideanLin_iff.mpr (aggQuad Θ₁ Θ₂ d).isHermitian_toMatrix)
    u.1 v.1, real_inner_comm, ← hp _ u, real_inner_comm]
/-- Zero-eigenvalue multiplicity $m_0$ of `activeQuadOp`. -/
def activeQuadZeroCount {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (d : ℝ × ℝ) : ℕ := by
  classical exact (Finset.univ.filter fun i : Fin (Module.finrank ℝ (commonKernel Θ₁ Θ₂)ᗮ) ↦
    (activeQuadOp_isSymmetric Θ₁ Θ₂ d).eigenvalues rfl i = 0).card
private lemma toEuclideanLin_eigenvectorBasis {n : ℕ} [DecidableEq (Fin n)]
    (Q : Matrix.SymmFrobenius (Fin n)) (j : Fin n) :
    Matrix.toEuclideanLin Q.toMatrix (Q.isHermitian_toMatrix.eigenvectorBasis j) =
      (Q.isHermitian_toMatrix.eigenvalues j) • Q.isHermitian_toMatrix.eigenvectorBasis j :=
  PiLp.ext fun i ↦ congrFun (Q.isHermitian_toMatrix.mulVec_eigenvectorBasis j) i
private lemma repr_toEuclideanLin {n : ℕ} [DecidableEq (Fin n)]
    (Q : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    Q.isHermitian_toMatrix.eigenvectorBasis.repr (Matrix.toEuclideanLin Q.toMatrix x) i =
      Q.isHermitian_toMatrix.eigenvalues i * Q.isHermitian_toMatrix.eigenvectorBasis.repr x i := by
  let b := Q.isHermitian_toMatrix.eigenvectorBasis
  rw [b.repr_apply_apply, ← (Matrix.isSymmetric_toEuclideanLin_iff.mpr Q.isHermitian_toMatrix)
    (b i) x, toEuclideanLin_eigenvectorBasis Q i, inner_smul_left, RCLike.conj_to_real,
    b.repr_apply_apply]
private lemma quadHomogEval_eq_sum_eigenvalues {n : ℕ} [DecidableEq (Fin n)]
    (Q : Matrix.SymmFrobenius (Fin n)) (x : EuclideanSpace ℝ (Fin n)) :
    quadHomogEval Q x = ∑ i : Fin n, Q.isHermitian_toMatrix.eigenvalues i *
      (Q.isHermitian_toMatrix.eigenvectorBasis.repr x i) ^ 2 := by
  let b := Q.isHermitian_toMatrix.eigenvectorBasis
  rw [quadHomogEval_def, show inner ℝ x (WithLp.toLp 2 (Q.toMatrix *ᵥ x.ofLp)) = inner ℝ
    (b.repr x) (b.repr (Matrix.toEuclideanLin Q.toMatrix x)) from (b.repr.inner_map_map x _).symm,
    PiLp.inner_apply]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [repr_toEuclideanLin, RCLike.inner_apply]; simp; ring
private lemma card_eigenvalues_eq_finrank_eigenspace {n : ℕ} [DecidableEq (Fin n)]
    (Q : Matrix.SymmFrobenius (Fin n)) (μ : ℝ) :
    (Finset.univ.filter fun i : Fin n ↦ Q.isHermitian_toMatrix.eigenvalues i = μ).card =
      Module.finrank ℝ (Module.End.eigenspace (Matrix.toEuclideanLin Q.toMatrix) μ) := by
  classical let b := Q.isHermitian_toMatrix.eigenvectorBasis
  let ev := Q.isHermitian_toMatrix.eigenvalues
  have hspan : Module.End.eigenspace (Matrix.toEuclideanLin Q.toMatrix) μ = Submodule.span ℝ
      (Set.range (b ∘ (Subtype.val : {i : Fin n // ev i = μ} → Fin n))) := by
    refine le_antisymm (fun x hx ↦ ?_) (Submodule.span_le.mpr fun _ ⟨⟨i, hi⟩, h⟩ ↦ h ▸ by
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, Function.comp_apply,
        toEuclideanLin_eigenvectorBasis Q i]; exact congrArg (· • b i) hi)
    rw [Module.End.mem_eigenspace_iff] at hx; rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun i _ ↦ if hi : ev i = μ then Submodule.smul_mem _ _
        (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩) else by
      have h0 := (mul_eq_zero.mp (by rw [sub_mul, ← repr_toEuclideanLin Q x i, hx, map_smul,
        PiLp.smul_apply, smul_eq_mul, sub_self])).resolve_left (sub_ne_zero.mpr hi)
      rw [show b.repr x i = (b.repr x).ofLp i from rfl, h0, zero_smul]; exact Submodule.zero_mem _
  rw [hspan, finrank_span_eq_card (b.orthonormal.comp _ Subtype.val_injective).linearIndependent,
    Fintype.card_subtype]
private lemma aggQuad_mem_ker_orth {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d) (u : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ d).toMatrix u ∈ (commonKernel Θ₁ Θ₂)ᗮ := fun w hw ↦ by
  rw [commonKernel_eq_ker_aggQuad hd hB2, LinearMap.mem_ker] at hw
  rw [← (Matrix.isSymmetric_toEuclideanLin_iff.mpr (aggQuad Θ₁ Θ₂ d).isHermitian_toMatrix) w u,
    hw, inner_zero_left]

/-- Step 1 (`prop:Q-cases`): under `(b2)` and $\|d\|_2 = 1$, $m_0 = 0$ on
$(\ker \Theta_1 \cap \ker \Theta_2)^\perp$. -/
theorem inertia_zero_count_on_active {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d) :
    activeQuadZeroCount Θ₁ Θ₂ d = 0 := by
  classical have hc := (activeQuadOp_isSymmetric Θ₁ Θ₂ d).card_filter_eigenvalues_eq rfl (0 : ℝ)
  suffices hker : LinearMap.ker (activeQuadOp Θ₁ Θ₂ d) = ⊥ by
    simp only [RCLike.ofReal_real_eq_id, id_eq] at hc
    rw [activeQuadZeroCount, hc, Module.End.eigenspace_zero, hker, finrank_bot]
  refine eq_bot_iff.mpr fun u hu ↦ Subtype.ext <| (Submodule.mem_bot ℝ).mp <| by
    rw [← Submodule.inf_orthogonal_eq_bot (commonKernel Θ₁ Θ₂)]
    have hu' : (commonKernel Θ₁ Θ₂)ᗮ.starProjection
        (Matrix.toEuclideanLin (aggQuad Θ₁ Θ₂ d).toMatrix u.1) = 0 := congrArg Subtype.val hu
    rw [Submodule.starProjection_eq_self_iff.mpr (aggQuad_mem_ker_orth hd hB2 u.1)] at hu'
    exact ⟨(SetLike.ext_iff.mp (commonKernel_eq_ker_aggQuad hd hB2) u.1).mpr hu', u.2⟩

/-- `activeQuadOp` preserves the positive and negative eigenvalue counts of $\bar{Q}_d$
(`prop:Q-cases`). -/
theorem activeQuad_inertia_eq {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d) :
    let hT := activeQuadOp_isSymmetric Θ₁ Θ₂ d
    (Finset.univ.filter fun i ↦ 0 < hT.eigenvalues rfl i).card =
        quadPosCount (aggQuad Θ₁ Θ₂ d) ∧
      (Finset.univ.filter fun i ↦ hT.eigenvalues rfl i < 0).card =
        quadNegCount (aggQuad Θ₁ Θ₂ d) ∧
      quadZeroCount (aggQuad Θ₁ Θ₂ d) = Module.finrank ℝ (commonKernel Θ₁ Θ₂) := by
  classical intro hT; let Q := aggQuad Θ₁ Θ₂ d; let T := Matrix.toEuclideanLin Q.toMatrix
  let ev := Q.isHermitian_toMatrix.eigenvalues; have heq_roots (μ : ℝ) (hμ : μ ≠ 0) :
      (Finset.univ.filter fun i ↦ hT.eigenvalues rfl i = μ).card =
        (Finset.univ.filter fun i : Fin n ↦ ev i = μ).card := by
    have hc := hT.card_filter_eigenvalues_eq rfl μ; simp only [RCLike.ofReal_real_eq_id,
      id_eq] at hc; rw [hc, card_eigenvalues_eq_finrank_eigenspace Q μ]
    have hsp : Module.End.eigenspace (activeQuadOp Θ₁ Θ₂ d) μ =
        (Module.End.eigenspace T μ).comap (commonKernel Θ₁ Θ₂)ᗮ.subtype := by
      ext u; simp only [Module.End.mem_eigenspace_iff, Submodule.mem_comap, Submodule.coe_subtype,
        Subtype.ext_iff]; change (commonKernel Θ₁ Θ₂)ᗮ.starProjection (T u.1) = μ • u.1 ↔ _
      rw [Submodule.starProjection_eq_self_iff.mpr (aggQuad_mem_ker_orth hd hB2 u.1)]
    have hle : Module.End.eigenspace T μ ≤ (commonKernel Θ₁ Θ₂)ᗮ := fun v hv w hw ↦ by
      rw [Module.End.mem_eigenspace_iff] at hv; rw [commonKernel_eq_ker_aggQuad hd hB2] at hw
      exact inner_eq_zero_symm.mp ((mul_eq_zero.mp (by rw [← real_inner_smul_left, ← hv,
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr Q.isHermitian_toMatrix) v w,
        LinearMap.mem_ker.mp hw, inner_zero_right])).resolve_left hμ)
    rw [(Submodule.equivMapOfInjective (commonKernel Θ₁ Θ₂)ᗮ.subtype Subtype.val_injective
        (Module.End.eigenspace (activeQuadOp Θ₁ Θ₂ d) μ)).finrank_eq, hsp,
      Submodule.map_comap_eq_self (by rw [Submodule.range_subtype]; exact hle)]
  have hfiber (P : ℝ → Prop) [DecidablePred P] (hP : ∀ μ, P μ → μ ≠ 0) :
      (Finset.univ.filter fun i ↦ P (hT.eigenvalues rfl i)).card =
        (Finset.univ.filter fun i : Fin n ↦ P (ev i)).card := by
    let S₀ := (Finset.univ.image (hT.eigenvalues rfl) ∪ Finset.univ.image ev).filter P
    have hs {m} (f : Fin m → ℝ) (hf : ∀ i, P (f i) → f i ∈ S₀) :
        (Finset.univ.filter fun i ↦ P (f i)).card =
          ∑ μ ∈ S₀, (Finset.univ.filter fun i ↦ f i = μ).card := by
      rw [Finset.card_eq_sum_card_fiberwise fun i hi ↦ hf i (Finset.mem_filter.mp hi).2]
      exact Finset.sum_congr rfl fun μ hμ ↦ congrArg Finset.card <| Finset.ext fun i ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact and_iff_right_of_imp fun h ↦ h ▸ (Finset.mem_filter.mp hμ).2
    rw [hs _ (by simp [S₀]), hs ev (by simp [S₀])]
    exact Finset.sum_congr rfl fun μ hμ ↦ heq_roots μ (hP μ (Finset.mem_filter.mp hμ).2)
  exact ⟨hfiber (0 < ·) (fun _ h ↦ h.ne'), hfiber (· < 0) (fun _ h ↦ h.ne), by
    rw [commonKernel_eq_ker_aggQuad hd hB2, ← Module.End.eigenspace_zero (f := T)]
    exact card_eigenvalues_eq_finrank_eigenspace Q 0⟩
private lemma spectralPerm_aux {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) :
    ∃ f : Fin n ≃ Fin n,
      (∀ i : Fin n, i.1 < quadPosCount Q → 0 < Q.isHermitian_toMatrix.eigenvalues (f i)) ∧
      (∀ i : Fin n, quadPosCount Q ≤ i.1 → i.1 < quadPosCount Q + quadNegCount Q →
        Q.isHermitian_toMatrix.eigenvalues (f i) < 0) ∧
      (∀ i : Fin n, quadPosCount Q + quadNegCount Q ≤ i.1 →
        Q.isHermitian_toMatrix.eigenvalues (f i) = 0) := by
  classical have htot := quadPosCount_add_neg_add_zero Q
  let ev := Q.isHermitian_toMatrix.eigenvalues; let mP := quadPosCount Q; let mN := quadNegCount Q
  let mkE {m} (P : ℝ → Prop) [DecidablePred P]
      (hm : (Finset.univ.filter fun i : Fin n ↦ P (ev i)).card = m) :=
    ((Finset.univ.filter fun i : Fin n ↦ P (ev i)).orderIsoOfFin hm).toEquiv
  let eP := mkE (0 < ·) (m := mP) (by dsimp [mP, ev]; unfold quadPosCount; convert rfl)
  let eN := mkE (· < 0) (m := mN) (by dsimp [mN, ev]; unfold quadNegCount; convert rfl)
  let eZ := mkE (· = 0) (m := quadZeroCount Q) (by dsimp [ev]; unfold quadZeroCount; convert rfl)
  let f (i : Fin n) : Fin n := if h1 : i.1 < mP then (eP ⟨i.1, h1⟩).1
    else if h2 : i.1 < mP + mN then (eN ⟨i.1 - mP, by omega⟩).1
    else (eZ ⟨i.1 - (mP + mN), by omega⟩).1
  have hP i (h : i.1 < mP) : 0 < ev (f i) := by
    simp only [f, h, ↓reduceDIte]; exact (Finset.mem_filter.mp (eP _).2).2
  have hN i (h1 : mP ≤ i.1) (h2 : i.1 < mP + mN) : ev (f i) < 0 := by
    simp only [f, not_lt.mpr h1, ↓reduceDIte, h2]; exact (Finset.mem_filter.mp (eN _).2).2
  have hZ i (h : mP + mN ≤ i.1) : ev (f i) = 0 := by
    simpa [f, show ¬ i.1 < mP by omega, show ¬ i.1 < mP + mN by omega] using
      (Finset.mem_filter.mp (eZ _).2).2
  have hle0 j (hj : mP ≤ j.1) : ev (f j) ≤ 0 :=
    if h : j.1 < mP + mN then (hN j hj h).le else (hZ j (not_lt.mp h)).le
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr
    ⟨fun i j hij ↦ Fin.ext ?_, rfl⟩), hP, hN, hZ⟩
  have hev := congrArg ev hij; by_cases hi1 : i.1 < mP <;> by_cases hj1 : j.1 < mP
  · simpa [f, hi1, hj1] using hij
  · linarith [hP i hi1, hle0 j (not_lt.mp hj1)]
  · linarith [hP j hj1, hle0 i (not_lt.mp hi1)]
  · by_cases hi2 : i.1 < mP + mN <;> by_cases hj2 : j.1 < mP + mN <;> simp only [f, hi1, hj1,
      hi2, hj2, ↓reduceDIte, Subtype.coe_inj, Equiv.apply_eq_iff_eq, Fin.mk.injEq] at hij <;>
      first | omega | linarith [hN i (not_lt.mp hi1) hi2, hZ j (not_lt.mp hj2)] |
        linarith [hZ i (not_lt.mp hi2), hN j (not_lt.mp hj1) hj2]

/-- Eigenvalue-ordering permutation grouping positive, negative, and zero eigenvalues of $Q$. -/
def spectralPerm {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) : Fin n ≃ Fin n :=
  (spectralPerm_aux Q).choose
/-- Reordered orthonormal eigenbasis of $Q$ (positive, negative, then zero eigenvalues). -/
def spectralBasis {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) :
    OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  Q.isHermitian_toMatrix.eigenvectorBasis.reindex (spectralPerm Q).symm
/-- Reordered eigenvalues $\mu_i$ corresponding to `spectralBasis Q`. -/
def spectralEigenvalue {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) (i : Fin n) : ℝ :=
  Q.isHermitian_toMatrix.eigenvalues (spectralPerm Q i)
private lemma spectralBasis_apply {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) (i : Fin n) :
    spectralBasis Q i = Q.isHermitian_toMatrix.eigenvectorBasis (spectralPerm Q i) := by
  rw [spectralBasis, OrthonormalBasis.reindex_apply, Equiv.symm_symm]
private lemma toEuclideanLin_spectralBasis_mulVec {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n))
    (i : Fin n) :
    Q.toMatrix *ᵥ (spectralBasis Q i).ofLp = spectralEigenvalue Q i • (spectralBasis Q i).ofLp := by
  rw [spectralBasis_apply]; exact Q.isHermitian_toMatrix.mulVec_eigenvectorBasis (spectralPerm Q i)
private lemma spectralEigenvalue_spec {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) (i : Fin n) :
    (i.1 < quadPosCount Q → 0 < spectralEigenvalue Q i) ∧
    (quadPosCount Q ≤ i.1 → i.1 < quadPosCount Q + quadNegCount Q →
      spectralEigenvalue Q i < 0) ∧
    (quadPosCount Q + quadNegCount Q ≤ i.1 → spectralEigenvalue Q i = 0) :=
  have h := (spectralPerm_aux Q).choose_spec; ⟨h.1 i, h.2.1 i, h.2.2 i⟩

/-- Diagonal scaling weights $|\mu_i|^{-1/2}$ on active coordinates and $1$ on kernel
coordinates. -/
def diagScaleFactor {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) (i : Fin n) : ℝ :=
  if spectralEigenvalue Q i = 0 then 1 else 1 / Real.sqrt |spectralEigenvalue Q i|
private lemma diagScaleFactor_pos {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) (i : Fin n) :
    0 < diagScaleFactor Q i := by
  unfold diagScaleFactor; split_ifs with h0
  exacts [zero_lt_one, div_pos zero_lt_one (Real.sqrt_pos.mpr (abs_pos.mpr h0))]
private lemma diagScaleFactor_sq_mul_eigenvalue {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n))
    (i : Fin n) : diagScaleFactor Q i ^ 2 * spectralEigenvalue Q i =
      if i.1 < quadPosCount Q then 1
      else if i.1 < quadPosCount Q + quadNegCount Q then -1 else 0 := by
  have hsq (h0 : spectralEigenvalue Q i ≠ 0) :
      diagScaleFactor Q i ^ 2 * |spectralEigenvalue Q i| = 1 := by
    unfold diagScaleFactor; simp [h0, Real.sq_sqrt (abs_nonneg _), abs_ne_zero.mpr h0]
  by_cases h1 : i.1 < quadPosCount Q
  · have hp := (spectralEigenvalue_spec Q i).1 h1; simpa [h1, abs_of_pos hp] using hsq hp.ne'
  · by_cases h2 : i.1 < quadPosCount Q + quadNegCount Q
    · have hn := (spectralEigenvalue_spec Q i).2.1 (not_lt.mp h1) h2; have h := hsq hn.ne
      rw [abs_of_neg hn] at h; simp only [h1, h2, ↓reduceIte]; linear_combination -h
    · simp [h1, h2, (spectralEigenvalue_spec Q i).2.2 (not_lt.mp h2)]

/-- Nonsingular diagonalizing congruence matrix $\Sigma \in \mathbb{R}^{n \times n}$ satisfying
$\Sigma^\top \bar{Q}_d \Sigma = \mathrm{diag}(I_{m_+}, -I_{m_-}, 0_l)$ (`prop:Q-cases`). -/
def diagCongruenceMatrix {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ diagScaleFactor Q j * (spectralBasis Q j).ofLp i
/-- Linear equivalence $w \mapsto \Sigma w$ associated with `diagCongruenceMatrix Q`. -/
def diagCongruenceEquiv {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) where
  toFun w := (spectralBasis Q).repr.symm (WithLp.toLp 2 fun i ↦ diagScaleFactor Q i * w.ofLp i)
  invFun x := WithLp.toLp 2 fun i ↦ ((spectralBasis Q).repr x).ofLp i / diagScaleFactor Q i
  map_add' _ _ := by rw [← map_add]; congr 1; ext i; simp [mul_add]
  map_smul' _ _ := by rw [← map_smul]; congr 1; ext i; simp [mul_left_comm]
  left_inv w := by ext i; simp [(diagScaleFactor_pos Q i).ne']
  right_inv x := (spectralBasis Q).repr.injective
    (by ext i; simp [mul_div_cancel₀ _ (diagScaleFactor_pos Q i).ne'])
private lemma diagCongruenceEquiv_single {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) (i : Fin n) :
    diagCongruenceEquiv Q (EuclideanSpace.single i 1) =
      diagScaleFactor Q i • spectralBasis Q i := by
  change (spectralBasis Q).repr.symm _ = _
  rw [← (spectralBasis Q).sum_repr_symm, Finset.sum_eq_single i (fun _ _ h ↦ by simp [h]) (by simp)]
  simp
private abbrev negIdx (n m₁ m₂ : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ m₁ ≤ i.1 ∧ i.1 < m₁ + m₂
private lemma quadHomogEval_diagCongruenceEquiv {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n))
    (w : EuclideanSpace ℝ (Fin n)) :
    quadHomogEval Q (diagCongruenceEquiv Q w) =
      (∑ i ∈ ltIdx n (quadPosCount Q), w.ofLp i ^ 2) -
        (∑ i ∈ negIdx n (quadPosCount Q) (quadNegCount Q), w.ofLp i ^ 2) := by classical
  have hev i : Q.isHermitian_toMatrix.eigenvectorBasis.repr (diagCongruenceEquiv Q w)
      (spectralPerm Q i) = diagScaleFactor Q i * w.ofLp i := by
    rw [OrthonormalBasis.repr_apply_apply, ← spectralBasis_apply Q i,
      ← (spectralBasis Q).repr_apply_apply]
    exact congrFun (congrArg WithLp.ofLp ((spectralBasis Q).repr.apply_symm_apply _)) i
  rw [quadHomogEval_eq_sum_eigenvalues, ← (spectralPerm Q).sum_comp]
  simp_rw [hev, show ∀ i, Q.isHermitian_toMatrix.eigenvalues (spectralPerm Q i) *
      (diagScaleFactor Q i * w.ofLp i) ^ 2 = (diagScaleFactor Q i ^ 2 * spectralEigenvalue Q i) *
      w.ofLp i ^ 2 from fun i ↦ by change spectralEigenvalue Q i * _ = _; ring,
    diagScaleFactor_sq_mul_eigenvalue, Finset.sum_filter, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> first | omega | ring

/-- Simultaneous congruence identity $\Sigma^\top \bar{Q}_d \Sigma =
\mathrm{diag}(I_{m_+}, -I_{m_-}, 0_l)$ (`prop:Q-cases`). -/
theorem diagCongruenceMatrix_transpose_mul_aggQuad {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) :
    (diagCongruenceMatrix Q)ᵀ * Q.toMatrix * diagCongruenceMatrix Q =
      Matrix.diagonal fun i : Fin n ↦
        if i.1 < quadPosCount Q then (1 : ℝ)
        else if i.1 < quadPosCount Q + quadNegCount Q then -1 else 0 := by
  classical let M := diagCongruenceMatrix Q; let b := spectralBasis Q
  let s := diagScaleFactor Q; let μ := spectralEigenvalue Q
  have hcol j : Q.toMatrix *ᵥ (fun k ↦ M k j) = (μ j * s j) • (b j).ofLp := by
    rw [show (fun k ↦ M k j) = s j • (b j).ofLp from rfl, Matrix.mulVec_smul,
      toEuclideanLin_spectralBasis_mulVec Q j, smul_smul, mul_comm]
  ext i j; rw [Matrix.mul_assoc, Matrix.mul_apply, Matrix.diagonal_apply,
    show ∑ x : Fin n, Mᵀ i x * (Q.toMatrix * M) x j =
        (s i * μ j * s j) * inner ℝ (b i) (b j) from by
      simp_rw [show ∀ x, (Q.toMatrix * M) x j = (Q.toMatrix *ᵥ (fun k ↦ M k j)) x from fun _ ↦ rfl,
        hcol j, Matrix.transpose_apply, Pi.smul_apply, smul_eq_mul, PiLp.inner_apply,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ ↦ by
        dsimp [M, diagCongruenceMatrix]; simp only [RCLike.conj_to_real]; ring]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, b.inner_eq_one, mul_one]
    rw [show s i * μ i * s i = s i ^ 2 * μ i by ring]; exact diagScaleFactor_sq_mul_eigenvalue Q i
  · simp [hij, b.inner_eq_zero hij]
private lemma quadHomog_diagNeg {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d) {v : EuclideanSpace ℝ (Fin n)}
    (hv_pos : ∀ i : Fin n, i.1 < quadPosCount (aggQuad Θ₁ Θ₂ d) → v.ofLp i = 0)
    (hv_neg : ∑ i ∈ negIdx n (quadPosCount (aggQuad Θ₁ Θ₂ d)) (quadNegCount (aggQuad Θ₁ Θ₂ d)),
      v.ofLp i ^ 2 = 1) :
    quadHomog Θ₁ Θ₂ (diagCongruenceEquiv (aggQuad Θ₁ Θ₂ d) v) = (-d.1, -d.2) := by
  set Q := aggQuad Θ₁ Θ₂ d; rw [quadHomog_eq_aggQuad hd hB2]
  change (quadHomogEval Q _ * d.1, quadHomogEval Q _ * d.2) = (-d.1, -d.2)
  rw [quadHomogEval_diagCongruenceEquiv, Finset.sum_eq_zero fun i hi ↦ by
    rw [hv_pos i (Finset.mem_filter.mp hi).2, zero_pow two_ne_zero], hv_neg]; ext <;> dsimp <;> ring

/-- Step 1(i) (`prop:Q-cases`): under `(b2)` and $\|d\|_2 = 1$, `(b3)` $\iff m_- \ge 1$. -/
theorem condB3_iff_one_le_mMinus {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d) :
    CondB3 Θ₁ Θ₂ d ↔ 1 ≤ quadNegCount (aggQuad Θ₁ Θ₂ d) := by classical
  set Q := aggQuad Θ₁ Θ₂ d; rw [condB3_iff']
  refine ⟨fun ⟨x, hx⟩ ↦ ?_, fun hm1 ↦ ?_⟩
  · have hq : quadHomogEval Q x = -1 := by
      have hfac := quadHomog_eq_aggQuad hd hB2 x; rw [hx] at hfac
      linear_combination (quadHomogEval Q x + 1) * hd.symm -
        d.1 * congrArg Prod.fst hfac - d.2 * congrArg Prod.snd hfac
    rw [quadHomogEval_eq_sum_eigenvalues] at hq; by_contra hm0
    have hnn i : 0 ≤ Q.isHermitian_toMatrix.eigenvalues i := by_contra fun hlt ↦ by
      have : 0 < quadNegCount Q := Finset.card_pos.mpr ⟨i, by simp [not_le.mp hlt]⟩; omega
    linarith [Finset.sum_nonneg (s := Finset.univ) fun i _ ↦
      mul_nonneg (hnn i) (sq_nonneg (Q.isHermitian_toMatrix.eigenvectorBasis.repr x i))]
  · let j₀ : Fin n := ⟨quadPosCount Q, by have := quadPosCount_add_neg_le Q; omega⟩
    refine ⟨diagCongruenceEquiv Q (EuclideanSpace.single j₀ 1), quadHomog_diagNeg hd hB2
      (fun i hi ↦ by simp [show i ≠ j₀ from fun h ↦ by subst h; exact lt_irrefl _ hi]) ?_⟩
    rw [Finset.sum_eq_single j₀ (fun _ _ hij ↦ by simp [hij]) (fun h ↦ False.elim (h <|
      Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, ⟨le_rfl, Nat.lt_add_of_pos_right hm1⟩⟩))]; simp
/-- Step 1(ii) (`prop:Q-cases`): under `(b2)` and `(b4)` with $\|d\|_2 = 1$, $m_- \le 1$. -/
theorem mMinus_le_one_of_condB4 {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d)
    (hB4 : CondB4 Θ₁ Θ₂ θ₁ θ₂ d) : quadNegCount (aggQuad Θ₁ Θ₂ d) ≤ 1 := by
  classical by_contra hm2; set Q := aggQuad Θ₁ Θ₂ d; have hle := quadPosCount_add_neg_le Q
  let j₁ : Fin n := ⟨quadPosCount Q, by omega⟩; let j₂ : Fin n := ⟨quadPosCount Q + 1, by omega⟩
  have hjne : j₁ ≠ j₂ := Fin.ne_of_val_ne (by dsimp [j₁, j₂]; omega)
  let g₁ := inner ℝ (d.1 • θ₂ - d.2 • θ₁) (diagCongruenceEquiv Q (EuclideanSpace.single j₁ 1))
  let g₂ := inner ℝ (d.1 • θ₂ - d.2 • θ₁) (diagCongruenceEquiv Q (EuclideanSpace.single j₂ 1))
  obtain ⟨c₁, c₂, hc_sq, hc_orth⟩ : ∃ c₁ c₂, c₁ ^ 2 + c₂ ^ 2 = 1 ∧ c₁ * g₁ + c₂ * g₂ = 0 :=
    if h0 : g₁ ^ 2 + g₂ ^ 2 = 0 then ⟨1, 0, by norm_num, by nlinarith [sq_nonneg g₁, sq_nonneg g₂]⟩
    else ⟨g₂ / Real.sqrt (g₁ ^ 2 + g₂ ^ 2), -g₁ / Real.sqrt (g₁ ^ 2 + g₂ ^ 2),
      by field_simp; rw [Real.sq_sqrt (by positivity)]; ring, by ring⟩
  let vhat := c₁ • EuclideanSpace.single j₁ (1 : ℝ) + c₂ • EuclideanSpace.single j₂ (1 : ℝ)
  refine hB4 (diagCongruenceEquiv Q vhat) (quadHomog_diagNeg hd hB2 (fun i hi ↦ by
    simp [vhat, show i ≠ j₁ from fun h ↦ by subst h; dsimp [j₁, Q] at hi; omega,
      show i ≠ j₂ from fun h ↦ by subst h; dsimp [j₂, Q] at hi; omega]) ?_) ?_
  · have hsub : {j₁, j₂} ⊆ negIdx n (quadPosCount Q) (quadNegCount Q) := by
      simp [Finset.insert_subset_iff, j₁, j₂]; omega
    rw [← Finset.sum_subset hsub fun i _ hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi; simp [vhat, hi.1, hi.2],
      Finset.sum_pair hjne]; simpa [vhat, hjne, hjne.symm] using hc_sq
  · have hγ : inner ℝ (d.1 • θ₂ - d.2 • θ₁) (diagCongruenceEquiv Q vhat) = 0 := by
      simp [vhat, map_add, map_smul, inner_add_right, inner_smul_right, g₁, g₂, hc_orth]
    simp only [inner_sub_left, inner_smul_left, RCLike.conj_to_real] at hγ; linarith
/-- Step 1 (`prop:Q-cases`): under `(b2)`–`(b4)` and $\|d\|_2 = 1$, $m_- = 1$
(already without requiring `(b1)`). -/
theorem mMinus_eq_one_of_condB2_B4 {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (hB2 : CondB2 Θ₁ Θ₂ d) (hB3 : CondB3 Θ₁ Θ₂ d) (hB4 : CondB4 Θ₁ Θ₂ θ₁ θ₂ d) :
    quadNegCount (aggQuad Θ₁ Θ₂ d) = 1 :=
  le_antisymm (mMinus_le_one_of_condB4 hd hB2 hB4) ((condB3_iff_one_le_mMinus hd hB2).mp hB3)

/-! ### Steps 2 & 3: Active Coordinates, Translation, Rotations (`prop:b1-active`,
`prop:t2-nonzero`) -/

/-- Canonical linear coefficients $\alpha_i = (d_1 \theta_1 + d_2 \theta_2)^\top U e_i$. -/
def canonAlpha {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) (i : Fin n) : ℝ :=
  inner ℝ (d.1 • θ₁ + d.2 • θ₂) (diagCongruenceEquiv (aggQuad Θ₁ Θ₂ d) (EuclideanSpace.single i 1))
/-- Canonical linear coefficients $\beta_i = (d_1 \theta_2 - d_2 \theta_1)^\top U e_i$. -/
def canonBeta {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) (i : Fin n) : ℝ :=
  inner ℝ (d.1 • θ₂ - d.2 • θ₁) (diagCongruenceEquiv (aggQuad Θ₁ Θ₂ d) (EuclideanSpace.single i 1))

/-- Step 2 (`prop:b1-active`): under `(b1)`, `(b2)`, and $\|d\|_2 = 1$, $\alpha_i = \beta_i = 0$
for all common-kernel coordinates $i \ge m_+ + m_-$. -/
theorem b1_active_coords {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (hB1 : CondB1 Θ₁ Θ₂ θ₁ θ₂) (hB2 : CondB2 Θ₁ Θ₂ d)
    {i : Fin n} (hi : quadPosCount (aggQuad Θ₁ Θ₂ d) + quadNegCount (aggQuad Θ₁ Θ₂ d) ≤ i.1) :
    canonAlpha Θ₁ Θ₂ θ₁ θ₂ d i = 0 ∧ canonBeta Θ₁ Θ₂ θ₁ θ₂ d i = 0 := by
  let Q := aggQuad Θ₁ Θ₂ d
  have h12 := hB1 (diagScaleFactor Q i • spectralBasis Q i) <| by
    rw [commonKernel_eq_ker_aggQuad hd hB2]; refine Submodule.smul_mem _ _ (PiLp.ext fun k ↦ ?_)
    change (Q.toMatrix *ᵥ (spectralBasis Q i).ofLp) k = 0
    rw [toEuclideanLin_spectralBasis_mulVec, (spectralEigenvalue_spec Q i).2.2 hi, zero_smul]; rfl
  dsimp only [Q] at h12; simp [canonAlpha, canonBeta, diagCongruenceEquiv_single,
    inner_add_left, inner_sub_left, inner_smul_left, h12.1, h12.2]
private def negCoord {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n)) (f : Fin n → ℝ) : ℝ :=
  if h : quadPosCount Q < n then f ⟨quadPosCount Q, h⟩ else 0

/-- Step 2 translation $\Psi : \mathbb{R}^n \to \mathbb{R}^n$ eliminating active linear terms in
the $d$-direction. -/
def canonTranslate {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n) :=
  let shift (sg : ℝ) (v : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
    WithLp.toLp 2 fun i : Fin n ↦
      let Q := aggQuad Θ₁ Θ₂ d; let s := sg * (canonAlpha Θ₁ Θ₂ θ₁ θ₂ d i / 2)
      if i.1 < quadPosCount Q then v.ofLp i - s
      else if i.1 = quadPosCount Q then v.ofLp i + s else v.ofLp i
  ⟨shift 1, shift (-1), fun v ↦ by ext i; dsimp only [shift]; split_ifs <;> ring,
    fun w ↦ by ext i; dsimp only [shift]; split_ifs <;> ring⟩
/-- Canonical coordinate offset $c = (c_d, c_{d_\perp})$ (`eq.coeff-c`). -/
def canonOffset {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) : ℝ × ℝ :=
  let Q := aggQuad Θ₁ Θ₂ d; let α := canonAlpha Θ₁ Θ₂ θ₁ θ₂ d; let β := canonBeta Θ₁ Θ₂ θ₁ θ₂ d
  ((negCoord Q α ^ 2 - ∑ i ∈ ltIdx n (quadPosCount Q), α i ^ 2) / 4,
   (negCoord Q β * negCoord Q α - ∑ i ∈ ltIdx n (quadPosCount Q), β i * α i) / 2)
/-- Step 2 centered affine equivalence $M_1 = U \circ \Psi$. -/
def canonM1 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n) :=
  (canonTranslate Θ₁ Θ₂ θ₁ θ₂ d).trans (diagCongruenceEquiv (aggQuad Θ₁ Θ₂ d)).toEquiv
/-- Positive-block linear coefficient vector $\beta_+ = (\beta_1, \dots, \beta_{m_+})^\top$. -/
def posLinearVec {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin (quadPosCount (aggQuad Θ₁ Θ₂ d))) :=
  WithLp.toLp 2 fun k ↦ canonBeta Θ₁ Θ₂ θ₁ θ₂ d ⟨k.1, lt_of_lt_of_le k.2 (quadPosCount_le _)⟩
/-- Orthogonal transformation $R \in O(m_+)$ rotating $\beta_+$ to $(\|\beta_+\|, 0, \dots, 0)^\top$
via Householder reflection. -/
def posOrthRot {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin (quadPosCount (aggQuad Θ₁ Θ₂ d))) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (quadPosCount (aggQuad Θ₁ Θ₂ d))) :=
  if hm : 0 < quadPosCount (aggQuad Θ₁ Θ₂ d) then
    let βp := posLinearVec Θ₁ Θ₂ θ₁ θ₂ d
    (ℝ ∙ (βp - ‖βp‖ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ)))ᗮ.reflection
  else LinearIsometryEquiv.refl ℝ _
private lemma posOrthRot_apply_posLinearVec {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) (hm : 0 < quadPosCount (aggQuad Θ₁ Θ₂ d)) :
    posOrthRot Θ₁ Θ₂ θ₁ θ₂ d (posLinearVec Θ₁ Θ₂ θ₁ θ₂ d) =
      ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖ • EuclideanSpace.single ⟨0, hm⟩ (1 : ℝ) := by
  unfold posOrthRot; simp only [hm, ↓reduceDIte]; refine Submodule.reflection_sub (Eq.symm ?_)
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
    Finset.sum_eq_single ⟨0, hm⟩ (fun i _ h ↦ by simp [PiLp.smul_apply, h]) (by simp)]; simp
private def headVec {n m : ℕ} (hm : m ≤ n) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 fun k ↦ x.ofLp ⟨k.1, lt_of_lt_of_le k.2 hm⟩

/-- Step 3.1 orthogonal block rotation $P : \mathbb{R}^n \to \mathbb{R}^n$ acting by
$R^\top$ on the first $m_+$ coordinates and the identity elsewhere. -/
def canonPosRot {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let Q := aggQuad Θ₁ Θ₂ d; let R := (posOrthRot Θ₁ Θ₂ θ₁ θ₂ d).symm
  let F (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 fun i ↦
    if hi : i.1 < quadPosCount Q then (R (headVec (quadPosCount_le Q) z)).ofLp ⟨i.1, hi⟩
    else z.ofLp i
  have hFF z : F (F z) = z := by
    ext i; dsimp only [F]; split_ifs with hi <;> [skip; rfl]
    have hs : R = posOrthRot Θ₁ Θ₂ θ₁ θ₂ d := by
      dsimp [R]; unfold posOrthRot; split_ifs; exacts [Submodule.reflection_symm, by ext; rfl]
    rw [show headVec (quadPosCount_le Q) (F z) = R (headVec (quadPosCount_le Q) z) from by
      ext k; simp [headVec, F]]
    nth_rw 1 [hs]; rw [(posOrthRot Θ₁ Θ₂ θ₁ θ₂ d).apply_symm_apply]; rfl
  ⟨⟨⟨F, fun x y ↦ by
      ext i; dsimp only [F, PiLp.add_apply]; split_ifs
      · rw [show headVec (quadPosCount_le Q) (x + y) = headVec _ x + headVec _ y from rfl,
          R.map_add]; rfl
      · rfl⟩, fun r x ↦ by
      ext i; dsimp only [F, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs
      · rw [show headVec (quadPosCount_le Q) (r • x) = r • headVec _ x from rfl,
          R.map_smul]; rfl
      · rfl⟩,
    F, hFF, hFF⟩
/-- Step 3.1 centered equivalence $M_2 = M_1 \circ P$. -/
def canonM2 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n) :=
  (canonPosRot Θ₁ Θ₂ θ₁ θ₂ d).toEquiv.trans (canonM1 Θ₁ Θ₂ θ₁ θ₂ d)
/-- Geometric invariant $\Delta = \|\beta_+\|^2 - \beta_{1+m_+}^2$ (`eq:app-invariant`). -/
def canonDelta {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) : ℝ :=
  ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖ ^ 2 - (negCoord (aggQuad Θ₁ Θ₂ d) (canonBeta Θ₁ Θ₂ θ₁ θ₂ d)) ^ 2
/-- Hyperbolic rotation angle $\psi$ eliminating $t_2$ ($\Delta > 0$) or $t_1$ ($\Delta < 0$). -/
def hyperbolicAngle {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) : ℝ :=
  let b₁ := ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖; let Δ := canonDelta Θ₁ Θ₂ θ₁ θ₂ d
  let b₂ := negCoord (aggQuad Θ₁ Θ₂ d) (canonBeta Θ₁ Θ₂ θ₁ θ₂ d)
  if 0 < quadPosCount (aggQuad Θ₁ Θ₂ d) then
    if 0 < Δ then (1 / 2 : ℝ) * Real.log ((b₁ - b₂) / (b₁ + b₂))
    else if Δ < 0 then (1 / 2 : ℝ) * Real.log ((b₂ - b₁) / (b₂ + b₁)) else 0
  else 0
/-- Canonical linear coefficient $t_1 = \|\beta_+\| \cosh\psi + \beta_{1+m_+} \sinh\psi$. -/
def canonT1 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) : ℝ :=
  ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖ * Real.cosh (hyperbolicAngle Θ₁ Θ₂ θ₁ θ₂ d) +
    negCoord (aggQuad Θ₁ Θ₂ d) (canonBeta Θ₁ Θ₂ θ₁ θ₂ d) *
      Real.sinh (hyperbolicAngle Θ₁ Θ₂ θ₁ θ₂ d)
/-- Canonical linear coefficient $t_2 = \|\beta_+\| \sinh\psi + \beta_{1+m_+} \cosh\psi$. -/
def canonT2 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) : ℝ :=
  ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖ * Real.sinh (hyperbolicAngle Θ₁ Θ₂ θ₁ θ₂ d) +
    negCoord (aggQuad Θ₁ Θ₂ d) (canonBeta Θ₁ Θ₂ θ₁ θ₂ d) *
      Real.cosh (hyperbolicAngle Θ₁ Θ₂ θ₁ θ₂ d)
/-- Hyperbolic rotation invariance: $\Delta = t_1^2 - t_2^2$ (`eq:app-invariant`). -/
theorem canonDelta_eq_t1_sq_sub_t2_sq {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    canonDelta Θ₁ Θ₂ θ₁ θ₂ d = canonT1 Θ₁ Θ₂ θ₁ θ₂ d ^ 2 - canonT2 Θ₁ Θ₂ θ₁ θ₂ d ^ 2 := by
  unfold canonDelta canonT1 canonT2; linear_combination (‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖ ^ 2 -
    negCoord (aggQuad Θ₁ Θ₂ d) (canonBeta Θ₁ Θ₂ θ₁ θ₂ d) ^ 2) *
    (Real.cosh_sq_sub_sinh_sq (hyperbolicAngle Θ₁ Θ₂ θ₁ θ₂ d)).symm
private lemma norm_posLinearVec_eq_zero_of_zero {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) (hm : quadPosCount (aggQuad Θ₁ Θ₂ d) = 0) :
    ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖ = 0 := by
  rw [← sq_eq_zero_iff, EuclideanSpace.real_norm_sq_eq]
  exact Finset.sum_eq_zero fun x _ ↦ Fin.elim0 (hm ▸ x)
private lemma hyp_elim_of_log {a b : ℝ} (hsum : a + b ≠ 0) (hpos : 0 < (a - b) / (a + b)) :
    a * Real.sinh ((1 / 2 : ℝ) * Real.log ((a - b) / (a + b))) +
      b * Real.cosh ((1 / 2 : ℝ) * Real.log ((a - b) / (a + b))) = 0 := by
  set ψ := (1 / 2 : ℝ) * Real.log ((a - b) / (a + b))
  have hmul : 2 * Real.exp ψ * (a * Real.sinh ψ + b * Real.cosh ψ) = 0 := by
    rw [Real.sinh_eq, Real.cosh_eq, Real.exp_neg, show 2 * Real.exp ψ *
      (a * ((Real.exp ψ - (Real.exp ψ)⁻¹) / 2) + b * ((Real.exp ψ + (Real.exp ψ)⁻¹) / 2)) =
      (a + b) * (Real.exp ψ * Real.exp ψ) - (a - b) * (Real.exp ψ * (Real.exp ψ)⁻¹) by ring,
      ← Real.exp_add, show ψ + ψ = Real.log ((a - b) / (a + b)) by dsimp [ψ]; ring,
      Real.exp_log hpos, mul_inv_cancel₀ (Real.exp_pos ψ).ne', mul_div_cancel₀ _ hsum]; ring
  exact (mul_eq_zero.mp hmul).resolve_left (mul_ne_zero two_ne_zero (Real.exp_pos ψ).ne')
/-- When $\Delta > 0$, the hyperbolic rotation eliminates $t_2$: $t_2 = 0$. -/
theorem canonT2_eq_zero_of_delta_pos {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ)
    (hΔ : 0 < canonDelta Θ₁ Θ₂ θ₁ θ₂ d) : canonT2 Θ₁ Θ₂ θ₁ θ₂ d = 0 := by
  set b₁ := ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖
  set b₂ := negCoord (aggQuad Θ₁ Θ₂ d) (canonBeta Θ₁ Θ₂ θ₁ θ₂ d)
  have hm : 0 < quadPosCount (aggQuad Θ₁ Θ₂ d) := by_contra fun hm0 ↦ by
    have := norm_posLinearVec_eq_zero_of_zero Θ₁ Θ₂ θ₁ θ₂ d (by omega)
    have : b₁ ^ 2 - b₂ ^ 2 = canonDelta Θ₁ Θ₂ θ₁ θ₂ d := rfl; nlinarith [sq_nonneg b₂]
  have hsum : 0 < b₁ + b₂ := by
    have : b₂ ^ 2 < b₁ ^ 2 := sub_pos.mp hΔ
    nlinarith [norm_nonneg (posLinearVec Θ₁ Θ₂ θ₁ θ₂ d), sq_nonneg (b₁ + b₂)]
  unfold canonT2; simp only [hyperbolicAngle, hm, hΔ, ↓reduceIte]; exact hyp_elim_of_log hsum.ne'
    (div_pos (by nlinarith [norm_nonneg (posLinearVec Θ₁ Θ₂ θ₁ θ₂ d), sub_pos.mp hΔ]) hsum)
/-- When $\Delta < 0$, the hyperbolic rotation eliminates $t_1$: $t_1 = 0$. -/
theorem canonT1_eq_zero_of_delta_neg {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ)
    (hΔ : canonDelta Θ₁ Θ₂ θ₁ θ₂ d < 0) : canonT1 Θ₁ Θ₂ θ₁ θ₂ d = 0 := by
  set b₁ := ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖
  set b₂ := negCoord (aggQuad Θ₁ Θ₂ d) (canonBeta Θ₁ Θ₂ θ₁ θ₂ d)
  by_cases hm : 0 < quadPosCount (aggQuad Θ₁ Θ₂ d)
  · have hprod : 0 < (b₂ - b₁) * (b₂ + b₁) := by have : b₁ ^ 2 - b₂ ^ 2 < 0 := hΔ; linarith
    have hsum : b₂ + b₁ ≠ 0 := fun h ↦ by rw [h, mul_zero] at hprod; exact lt_irrefl 0 hprod
    unfold canonT1; simp only [hyperbolicAngle, hm, not_lt.mpr hΔ.le, hΔ, ↓reduceIte]; rw [add_comm]
    exact hyp_elim_of_log hsum (div_pos_iff.mpr (mul_pos_iff.mp hprod))
  · unfold canonT1
    simp [hyperbolicAngle, hm, norm_posLinearVec_eq_zero_of_zero Θ₁ Θ₂ θ₁ θ₂ d (by omega)]
private def hypPairEquiv {n : ℕ} (j₀ j₁ : Fin n) (hj : j₀ ≠ j₁) (ψ : ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let step (φ : ℝ) (z : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2
    fun i ↦ if i = j₀ then Real.cosh φ * z.ofLp j₀ + Real.sinh φ * z.ofLp j₁
      else if i = j₁ then Real.sinh φ * z.ofLp j₀ + Real.cosh φ * z.ofLp j₁ else z.ofLp i
  have hinv φ z : step (-φ) (step φ z) = z := by
    ext i; simp only [step, hj.symm, ↓reduceIte, Real.cosh_neg, Real.sinh_neg]
    split_ifs with h0 h1 <;> [(rw [h0]; linear_combination z.ofLp j₀ * Real.cosh_sq_sub_sinh_sq φ);
      (rw [h1]; linear_combination z.ofLp j₁ * Real.cosh_sq_sub_sinh_sq φ); rfl]
  ⟨⟨⟨step ψ, fun _ _ ↦ by ext i; simp only [step, PiLp.add_apply]; split_ifs <;> ring⟩, fun _ _ ↦
    by ext i; simp only [step, RingHom.id_apply, PiLp.smul_apply, smul_eq_mul]; split_ifs <;> ring⟩,
    step (-ψ), hinv ψ, fun z ↦ by simpa using hinv (-ψ) z⟩

/-- Step 3.2 hyperbolic rotation $\hat{H}(\psi) : \mathbb{R}^n \to \mathbb{R}^n$ in the
$(z_1, z_{1+m_+})$-plane (and the identity when $m_+ = 0$). -/
def canonHypRot {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  let mPlus := quadPosCount (aggQuad Θ₁ Θ₂ d); if h : 0 < mPlus ∧ mPlus < n then hypPairEquiv
    ⟨0, by omega⟩ ⟨mPlus, h.2⟩ (Fin.ne_of_val_ne (by dsimp; omega)) (hyperbolicAngle Θ₁ Θ₂ θ₁ θ₂ d)
  else LinearEquiv.refl ℝ _
/-- Homogeneous canonical linear equivalence $r \mapsto U(P(\hat{H}(r)))$ without translation
(`prop:t2-nonzero`). -/
def canonHomogEquiv {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  (canonHypRot Θ₁ Θ₂ θ₁ θ₂ d).trans
    ((canonPosRot Θ₁ Θ₂ θ₁ θ₂ d).trans (diagCongruenceEquiv (aggQuad Θ₁ Θ₂ d)))
/-- Complete Step 3 centered equivalence $M_3 = U \circ \Psi \circ P \circ \hat{H}$. -/
def canonM3 {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ) :
    EuclideanSpace ℝ (Fin n) ≃ EuclideanSpace ℝ (Fin n) :=
  (canonHypRot Θ₁ Θ₂ θ₁ θ₂ d).toEquiv.trans (canonM2 Θ₁ Θ₂ θ₁ θ₂ d)
/-- Canonical quadratic form $\sum_{i=1}^{m_+} z_i^2 - z_{1+m_+}^2$ (`eq:app-u-canon`). -/
def canonQuadForm {n : ℕ} (mPlus : ℕ) (hn : mPlus < n) (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < mPlus), z.ofLp i ^ 2) - z.ofLp ⟨mPlus, hn⟩ ^ 2
/-- Canonical linear form in `eq:app-u-canon`: $t_2 z_1$ when $m_+ = 0$, and
$t_1 z_1 + t_2 z_{1+m_+}$ when $m_+ \ge 1$. -/
def canonLinForm {n : ℕ} (mPlus : ℕ) (hn : mPlus < n) (t₁ t₂ : ℝ)
    (z : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if hm : 0 < mPlus then t₁ * z.ofLp ⟨0, by omega⟩ + t₂ * z.ofLp ⟨mPlus, hn⟩
  else t₂ * z.ofLp ⟨mPlus, hn⟩
private lemma sum_filter_split_single {n m : ℕ} (hm : m < n) (f : Fin n → ℝ)
    (hf : ∀ i : Fin n, m + 1 ≤ i.1 → f i = 0) :
    ∑ i : Fin n, f i = (∑ i ∈ ltIdx n m, f i) + f ⟨m, hm⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ i.1 < m)]
  exact congrArg (_ + ·) <| Finset.sum_eq_single ⟨m, hm⟩ (fun i hi hne ↦
    hf i (Nat.lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hi).2)
      (fun e ↦ hne (Fin.ext e.symm))))
    (fun h ↦ False.elim (h <| Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl m⟩))
private lemma inner_diagCongruenceEquiv_split {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n))
    (hmNeg : quadNegCount Q = 1) (hn : quadPosCount Q < n) (v w : EuclideanSpace ℝ (Fin n))
    (hv0 : ∀ i : Fin n, quadPosCount Q + quadNegCount Q ≤ i.1 →
      inner ℝ v (diagCongruenceEquiv Q (EuclideanSpace.single i 1)) = 0) :
    inner ℝ v (diagCongruenceEquiv Q w) =
      (∑ i ∈ ltIdx n (quadPosCount Q),
        inner ℝ v (diagCongruenceEquiv Q (EuclideanSpace.single i 1)) * w.ofLp i) +
      inner ℝ v (diagCongruenceEquiv Q (EuclideanSpace.single ⟨quadPosCount Q, hn⟩ 1)) *
        w.ofLp ⟨quadPosCount Q, hn⟩ := by
  have hsum : diagCongruenceEquiv Q w =
      ∑ i : Fin n, w.ofLp i • diagCongruenceEquiv Q (EuclideanSpace.single i 1) := by
    change (spectralBasis Q).repr.symm _ = _; rw [← (spectralBasis Q).sum_repr_symm]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [diagCongruenceEquiv_single, smul_smul, mul_comm]
  rw [hsum, inner_sum]; simp_rw [inner_smul_right, mul_comm (w.ofLp _)]
  exact sum_filter_split_single hn _ fun i hi ↦ by rw [hv0 i (by rw [hmNeg]; exact hi), zero_mul]
private lemma quadHomogEval_diagCongruenceEquiv_one {n : ℕ} (Q : Matrix.SymmFrobenius (Fin n))
    (hmNeg : quadNegCount Q = 1) (hn : quadPosCount Q < n) (w : EuclideanSpace ℝ (Fin n)) :
    quadHomogEval Q (diagCongruenceEquiv Q w) = canonQuadForm (quadPosCount Q) hn w := by
  rw [quadHomogEval_diagCongruenceEquiv, show negIdx n (quadPosCount Q) (quadNegCount Q) =
    {⟨quadPosCount Q, hn⟩} from by ext i; simp [negIdx, Fin.ext_iff, hmNeg]; omega,
    Finset.sum_singleton]; rfl
private lemma sum_filter_lt_eq {n m : ℕ} (hm : m ≤ n) (f : Fin n → ℝ) :
    ∑ i ∈ ltIdx n m, f i = ∑ k : Fin m, f ⟨k.1, lt_of_lt_of_le k.2 hm⟩ :=
  Finset.sum_bij (fun i hi ↦ ⟨i.1, (Finset.mem_filter.mp hi).2⟩) (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h)) (fun k _ ↦ ⟨⟨k.1, lt_of_lt_of_le k.2 hm⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, Fin.ext rfl⟩) (fun _ _ ↦ rfl)
private lemma canonPosRot_eval {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ)
    (hn : quadPosCount (aggQuad Θ₁ Θ₂ d) < n) (z : EuclideanSpace ℝ (Fin n)) :
    let Q := aggQuad Θ₁ Θ₂ d; let P := canonPosRot Θ₁ Θ₂ θ₁ θ₂ d
    let β := canonBeta Θ₁ Θ₂ θ₁ θ₂ d
    canonQuadForm (quadPosCount Q) hn (P z) = canonQuadForm (quadPosCount Q) hn z ∧
      (∑ i ∈ ltIdx n (quadPosCount Q), β i * (P z).ofLp i) +
        β ⟨quadPosCount Q, hn⟩ * (P z).ofLp ⟨quadPosCount Q, hn⟩ =
        canonLinForm (quadPosCount Q) hn ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖ (negCoord Q β) z := by
  intro Q P β; let R := posOrthRot Θ₁ Θ₂ θ₁ θ₂ d
  have hnc : (P z).ofLp ⟨quadPosCount Q, hn⟩ = z.ofLp ⟨quadPosCount Q, hn⟩ := by
    simp [P, canonPosRot, Q]
  have hhd : headVec (quadPosCount_le Q) (P z) = R.symm (headVec (quadPosCount_le Q) z) := by
    ext k; simp [headVec, P, canonPosRot, R, Q]
  have hsq u : (∑ i ∈ ltIdx n (quadPosCount Q), u.ofLp i ^ 2) =
      ‖headVec (quadPosCount_le Q) u‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, sum_filter_lt_eq (quadPosCount_le Q)]; rfl
  have hnb : β ⟨quadPosCount Q, hn⟩ = negCoord Q β := by simp [negCoord, Q, hn]
  refine ⟨by unfold canonQuadForm; rw [hsq, hsq, hhd, R.symm.norm_map, hnc], ?_⟩
  unfold canonLinForm; split_ifs with hm
  · have hinner : ∑ i ∈ ltIdx n (quadPosCount Q), β i * (P z).ofLp i =
        inner ℝ (posLinearVec Θ₁ Θ₂ θ₁ θ₂ d) (headVec (quadPosCount_le Q) (P z)) := by
      rw [PiLp.inner_apply, sum_filter_lt_eq (quadPosCount_le Q)]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [posLinearVec, headVec, β, mul_comm]
    rw [hnc, hnb, hinner, hhd, ← R.inner_map_map _ (R.symm _), R.apply_symm_apply,
      posOrthRot_apply_posLinearVec Θ₁ Θ₂ θ₁ θ₂ d hm, inner_smul_left, RCLike.conj_to_real,
      PiLp.inner_apply, Finset.sum_eq_single ⟨0, hm⟩ (fun _ _ h ↦ by simp [h]) (by simp)]
    simp [headVec]
  · rw [hnc, hnb, show ltIdx n (quadPosCount Q) = ∅ by
      ext i; simp [ltIdx, Nat.eq_zero_of_not_pos hm], Finset.sum_empty, zero_add]
private lemma canonHypRot_eval {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n))
    (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) (d : ℝ × ℝ)
    (hn : quadPosCount (aggQuad Θ₁ Θ₂ d) < n) (z : EuclideanSpace ℝ (Fin n)) :
    let Q := aggQuad Θ₁ Θ₂ d; let H := canonHypRot Θ₁ Θ₂ θ₁ θ₂ d
    canonQuadForm (quadPosCount Q) hn (H z) = canonQuadForm (quadPosCount Q) hn z ∧
      canonLinForm (quadPosCount Q) hn ‖posLinearVec Θ₁ Θ₂ θ₁ θ₂ d‖
          (negCoord Q (canonBeta Θ₁ Θ₂ θ₁ θ₂ d)) (H z) =
        canonLinForm (quadPosCount Q) hn (canonT1 Θ₁ Θ₂ θ₁ θ₂ d) (canonT2 Θ₁ Θ₂ θ₁ θ₂ d) z := by
  intro Q H; by_cases hm : 0 < quadPosCount Q
  · let j₀ : Fin n := ⟨0, by omega⟩; let j₁ : Fin n := ⟨quadPosCount Q, hn⟩
    have hjne : j₀ ≠ j₁ := Fin.ne_of_val_ne hm.ne; let ψ := hyperbolicAngle Θ₁ Θ₂ θ₁ θ₂ d
    have hH : H z = hypPairEquiv j₀ j₁ hjne ψ z := by
      simp only [H, canonHypRot, Q, hm, hn, and_self, ↓reduceDIte]; rfl
    have h01 : (H z).ofLp j₀ = Real.cosh ψ * z.ofLp j₀ + Real.sinh ψ * z.ofLp j₁ ∧
        (H z).ofLp j₁ = Real.sinh ψ * z.ofLp j₀ + Real.cosh ψ * z.ofLp j₁ := by
      rw [hH]; exact ⟨by simp [hypPairEquiv], by simp [hypPairEquiv, hjne.symm]⟩
    refine ⟨?_, ?_⟩
    · unfold canonQuadForm
      rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hm⟩),
        ← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hm⟩), h01.1, h01.2,
        Finset.sum_congr rfl (g := fun i ↦ z.ofLp i ^ 2) fun i hi ↦ by
          rw [hH]; simp [hypPairEquiv, (Finset.mem_erase.mp hi).1, show i ≠ j₁ from fun h ↦
            lt_irrefl _ (h ▸ (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2)]]
      linear_combination (z.ofLp j₀ ^ 2 - z.ofLp j₁ ^ 2) * Real.cosh_sq_sub_sinh_sq ψ
    · unfold canonLinForm canonT1 canonT2; simp only [Q, hm, ↓reduceDIte]
      change _ * (H z).ofLp j₀ + _ * (H z).ofLp j₁ = _; rw [h01.1, h01.2]; ring
  · simp [H, canonHypRot, canonLinForm, canonT2, hyperbolicAngle, Q, hm]

/-- Homogeneous evaluation identities along `canonHomogEquiv` (`prop:t2-nonzero`). -/
theorem quadHomog_canonHomogEquiv {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (hB1 : CondB1 Θ₁ Θ₂ θ₁ θ₂) (hB2 : CondB2 Θ₁ Θ₂ d)
    (hmNeg : quadNegCount (aggQuad Θ₁ Θ₂ d) = 1) (r : EuclideanSpace ℝ (Fin n)) :
    have hn : quadPosCount (aggQuad Θ₁ Θ₂ d) < n := by
      have := quadPosCount_add_neg_le (aggQuad Θ₁ Θ₂ d); omega
    quadHomog Θ₁ Θ₂ (canonHomogEquiv Θ₁ Θ₂ θ₁ θ₂ d r) =
        (canonQuadForm (quadPosCount (aggQuad Θ₁ Θ₂ d)) hn r * d.1,
         canonQuadForm (quadPosCount (aggQuad Θ₁ Θ₂ d)) hn r * d.2) ∧
      d.1 * inner ℝ θ₂ (canonHomogEquiv Θ₁ Θ₂ θ₁ θ₂ d r) -
        d.2 * inner ℝ θ₁ (canonHomogEquiv Θ₁ Θ₂ θ₁ θ₂ d r) =
        canonLinForm (quadPosCount (aggQuad Θ₁ Θ₂ d)) hn
          (canonT1 Θ₁ Θ₂ θ₁ θ₂ d) (canonT2 Θ₁ Θ₂ θ₁ θ₂ d) r := by
  intro hn; have hHL := canonHypRot_eval Θ₁ Θ₂ θ₁ θ₂ d hn r
  have hP := canonPosRot_eval Θ₁ Θ₂ θ₁ θ₂ d hn (canonHypRot Θ₁ Θ₂ θ₁ θ₂ d r); refine ⟨?_, ?_⟩
  · change quadHomog Θ₁ Θ₂ (diagCongruenceEquiv (aggQuad Θ₁ Θ₂ d) _) = _
    rw [quadHomog_eq_aggQuad hd hB2, quadHomogEval_diagCongruenceEquiv_one _ hmNeg hn]
    erw [hP.1, hHL.1]
  · rw [show d.1 * inner ℝ θ₂ _ - d.2 * inner ℝ θ₁ _ = inner ℝ (d.1 • θ₂ - d.2 • θ₁)
        (canonHomogEquiv Θ₁ Θ₂ θ₁ θ₂ d r) by simp [inner_sub_left, inner_smul_left]]
    change inner ℝ (d.1 • θ₂ - d.2 • θ₁) (diagCongruenceEquiv (aggQuad Θ₁ Θ₂ d) _) = _
    rw [inner_diagCongruenceEquiv_split _ hmNeg hn _ _
      fun i hi ↦ (b1_active_coords hd hB1 hB2 hi).2]; exact hP.2.trans hHL.2

/-- Canonical reduction formula `eq:app-u-canon`: under `(b1)`, `(b2)`, $\|d\|_2 = 1$, and
$m_- = 1$, applying $F \circ M_3$ produces `canonTransform d c (ỹ₁, ỹ₂)`. -/
theorem canonM3_eval {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (hB1 : CondB1 Θ₁ Θ₂ θ₁ θ₂) (hB2 : CondB2 Θ₁ Θ₂ d)
    (hmNeg : quadNegCount (aggQuad Θ₁ Θ₂ d) = 1) (z : EuclideanSpace ℝ (Fin n)) :
    have hn : quadPosCount (aggQuad Θ₁ Θ₂ d) < n := by
      have := quadPosCount_add_neg_le (aggQuad Θ₁ Θ₂ d); omega
    quadMap Θ₁ Θ₂ θ₁ θ₂ (canonM3 Θ₁ Θ₂ θ₁ θ₂ d z) =
      canonTransform d (canonOffset Θ₁ Θ₂ θ₁ θ₂ d)
        (canonQuadForm (quadPosCount (aggQuad Θ₁ Θ₂ d)) hn z,
         canonLinForm (quadPosCount (aggQuad Θ₁ Θ₂ d)) hn
           (canonT1 Θ₁ Θ₂ θ₁ θ₂ d) (canonT2 Θ₁ Θ₂ θ₁ θ₂ d) z) := by
  intro hn; let Q := aggQuad Θ₁ Θ₂ d; let mPlus := quadPosCount Q
  let y := canonPosRot Θ₁ Θ₂ θ₁ θ₂ d (canonHypRot Θ₁ Θ₂ θ₁ θ₂ d z)
  let w := canonTranslate Θ₁ Θ₂ θ₁ θ₂ d y; let x := diagCongruenceEquiv Q w
  let α := canonAlpha Θ₁ Θ₂ θ₁ θ₂ d; let β := canonBeta Θ₁ Θ₂ θ₁ θ₂ d
  have hHL := canonHypRot_eval Θ₁ Θ₂ θ₁ θ₂ d hn z
  have hP := canonPosRot_eval Θ₁ Θ₂ θ₁ θ₂ d hn (canonHypRot Θ₁ Θ₂ θ₁ θ₂ d z)
  have hw_lt i (hi : i.1 < mPlus) : w.ofLp i = y.ofLp i - α i / 2 := by
    change (if i.1 < mPlus then _ else _) = _; simp [hi, α]
  have hw_neg : w.ofLp ⟨mPlus, hn⟩ = y.ofLp ⟨mPlus, hn⟩ + α ⟨mPlus, hn⟩ / 2 := by
    change (if mPlus < mPlus then _ else if mPlus = mPlus then _ else _) = _; simp [α]
  have hneg (f : Fin n → ℝ) : negCoord Q f = f ⟨mPlus, hn⟩ := by simp [negCoord, Q, mPlus, hn]
  have hfac := quadHomog_eq_aggQuad hd hB2 x; simp only [quadHomog_apply, Prod.mk.injEq] at hfac
  have hFd : d.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1 + d.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2 =
      canonQuadForm mPlus hn z + (canonOffset Θ₁ Θ₂ θ₁ θ₂ d).1 := by
    have hc : ∑ i ∈ ltIdx n mPlus, w.ofLp i ^ 2 + ∑ i ∈ ltIdx n mPlus, α i * w.ofLp i =
        (∑ i ∈ ltIdx n mPlus, y.ofLp i ^ 2) - (∑ i ∈ ltIdx n mPlus, α i ^ 2) / 4 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hw_lt i (Finset.mem_filter.mp hi).2]; ring
    rw [show d.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1 + d.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2 =
        quadHomogEval Q x + inner ℝ (d.1 • θ₁ + d.2 • θ₂) x from by
          simp only [quadMap_apply, quadEval_def, ← quadHomogEval_def, inner_add_left,
            inner_smul_left, RCLike.conj_to_real, hfac.1, hfac.2]
          linear_combination quadHomogEval Q x * hd,
      quadHomogEval_diagCongruenceEquiv_one Q hmNeg hn, inner_diagCongruenceEquiv_split Q
      hmNeg hn _ _ fun i hi ↦ (b1_active_coords hd hB1 hB2 hi).1]
    change (∑ i ∈ ltIdx n mPlus, w.ofLp i ^ 2) - w.ofLp ⟨mPlus, hn⟩ ^ 2 +
      ((∑ i ∈ ltIdx n mPlus, α i * w.ofLp i) + α ⟨mPlus, hn⟩ * w.ofLp ⟨mPlus, hn⟩) = _
    rw [← hP.1.trans hHL.1, show (canonOffset Θ₁ Θ₂ θ₁ θ₂ d).1 =
      (negCoord Q α ^ 2 - ∑ i ∈ ltIdx n mPlus, α i ^ 2) / 4 from rfl, hneg α, hw_neg]
    change _ = (∑ i ∈ ltIdx n mPlus, y.ofLp i ^ 2) - y.ofLp ⟨mPlus, hn⟩ ^ 2 + _; linarith [hc]
  have hFo : -d.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1 + d.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2 =
      canonLinForm mPlus hn (canonT1 Θ₁ Θ₂ θ₁ θ₂ d) (canonT2 Θ₁ Θ₂ θ₁ θ₂ d) z +
        (canonOffset Θ₁ Θ₂ θ₁ θ₂ d).2 := by
    have hc : ∑ i ∈ ltIdx n mPlus, β i * w.ofLp i =
        (∑ i ∈ ltIdx n mPlus, β i * y.ofLp i) - (∑ i ∈ ltIdx n mPlus, β i * α i) / 2 := by
      rw [Finset.sum_div, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i hi ↦ by rw [hw_lt i (Finset.mem_filter.mp hi).2]; ring
    rw [show -d.2 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).1 + d.1 * (quadMap Θ₁ Θ₂ θ₁ θ₂ x).2 =
        inner ℝ (d.1 • θ₂ - d.2 • θ₁) x from by
          simp only [quadMap_apply, quadEval_def, ← quadHomogEval_def, inner_sub_left,
            inner_smul_left, RCLike.conj_to_real, hfac.1, hfac.2]
          ring,
      inner_diagCongruenceEquiv_split Q hmNeg hn _ _ fun i hi ↦
        (b1_active_coords hd hB1 hB2 hi).2]
    change (∑ i ∈ ltIdx n mPlus, β i * w.ofLp i) + β ⟨mPlus, hn⟩ * w.ofLp ⟨mPlus, hn⟩ = _
    rw [hc, hw_neg, ← hP.2.trans hHL.2, show (canonOffset Θ₁ Θ₂ θ₁ θ₂ d).2 =
      (negCoord Q β * negCoord Q α - ∑ i ∈ ltIdx n mPlus, β i * α i) / 2 from rfl,
      hneg α, hneg β]; ring
  exact (orthFrame2_orthFrame2Transpose hd _).symm.trans <| congrArg _ (Prod.ext hFd hFo)
private abbrev pairVec {n : ℕ} [DecidableEq (Fin n)] (j₀ j₁ : Fin n) (a b : ℝ) :
    EuclideanSpace ℝ (Fin n) := a • EuclideanSpace.single j₀ 1 + b • EuclideanSpace.single j₁ 1
private lemma single_pair_filter_sum {n m : ℕ} [DecidableEq (Fin n)]
    (j₀ j₁ : Fin n) (hj0 : j₀.1 < m) (hj1 : m ≤ j₁.1) (a b : ℝ) :
    (∑ i ∈ ltIdx n m, (pairVec j₀ j₁ a b).ofLp i ^ 2 = a ^ 2) ∧
      (∑ i ∈ (ltIdx n m).erase j₀, (pairVec j₀ j₁ a b).ofLp i ^ 2 = 0) ∧
      (pairVec j₀ j₁ a b).ofLp j₀ = a ∧ (pairVec j₀ j₁ a b).ofLp j₁ = b := by
  have hjne : j₀ ≠ j₁ := fun h ↦ by subst h; omega
  have her : ∑ i ∈ (ltIdx n m).erase j₀, (pairVec j₀ j₁ a b).ofLp i ^ 2 = 0 :=
    Finset.sum_eq_zero fun i hi ↦ by simp [pairVec, (Finset.mem_erase.mp hi).1, show i ≠ j₁ from
      fun h ↦ by have := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2; subst h; omega]
  refine ⟨?_, her, by simp [pairVec, hjne], by simp [pairVec, hjne.symm]⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ j₀, hj0⟩), her, add_zero]
  simp [pairVec, hjne]

/-- Characterization of `(b4)` (`prop:t2-nonzero`): under `(b1)`, `(b2)`, $\|d\|_2 = 1$, and
$m_- = 1$ (which yields `(b3)`), `(b4)` holds iff $\Delta \le 0$ and $t_2 \ne 0$. -/
theorem b4_iff_delta_le_zero_and_t2_ne_zero {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (hB1 : CondB1 Θ₁ Θ₂ θ₁ θ₂) (hB2 : CondB2 Θ₁ Θ₂ d)
    (hmNeg : quadNegCount (aggQuad Θ₁ Θ₂ d) = 1) :
    CondB4 Θ₁ Θ₂ θ₁ θ₂ d ↔ canonDelta Θ₁ Θ₂ θ₁ θ₂ d ≤ 0 ∧ canonT2 Θ₁ Θ₂ θ₁ θ₂ d ≠ 0 := by
  set Q := aggQuad Θ₁ Θ₂ d; set mPlus := quadPosCount Q; set t₁ := canonT1 Θ₁ Θ₂ θ₁ θ₂ d
  set t₂ := canonT2 Θ₁ Θ₂ θ₁ θ₂ d; set Δ := canonDelta Θ₁ Θ₂ θ₁ θ₂ d
  have hn : mPlus < n := by have := quadPosCount_add_neg_le Q; omega
  have hΔ : Δ = t₁ ^ 2 - t₂ ^ 2 := canonDelta_eq_t1_sq_sub_t2_sq Θ₁ Θ₂ θ₁ θ₂ d
  let E := canonHomogEquiv Θ₁ Θ₂ θ₁ θ₂ d
  rw [show CondB4 Θ₁ Θ₂ θ₁ θ₂ d ↔ ∀ r : EuclideanSpace ℝ (Fin n),
      r.ofLp ⟨mPlus, hn⟩ ^ 2 = 1 + ∑ i ∈ ltIdx n mPlus, r.ofLp i ^ 2 →
      canonLinForm mPlus hn t₁ t₂ r ≠ 0 from ⟨fun h r hr h0 ↦ by
    have hu := quadHomog_canonHomogEquiv hd hB1 hB2 hmNeg r
    exact h _ (by rw [hu.1, show canonQuadForm mPlus hn r = -1 from by
      unfold canonQuadForm; linarith]; ext <;> dsimp only <;> ring) (by linarith [hu.2]),
    fun h u hu heq ↦ by
    have he := quadHomog_canonHomogEquiv hd hB1 hB2 hmNeg (E.symm u)
    rw [E.apply_symm_apply, hu] at he; have hq1 : canonQuadForm mPlus hn (E.symm u) = -1 := by
      linear_combination -d.1 * congrArg Prod.fst he.1 - d.2 * congrArg Prod.snd he.1 -
        (canonQuadForm mPlus hn (E.symm u) + 1) * hd
    unfold canonQuadForm at hq1; exact h (E.symm u) (by linarith) (by linarith [he.2])⟩]
  refine ⟨fun hb4 ↦ ?_, fun ⟨hΔ_le, ht2⟩ r hr hzero ↦ ?_⟩
  · let j₁ : Fin n := ⟨mPlus, hn⟩; have ht2 : t₂ ≠ 0 := by
      have h := hb4 (EuclideanSpace.single j₁ 1) (by rw [Finset.sum_eq_zero fun i hi ↦ by
        simp [show i ≠ j₁ from fun e ↦ lt_irrefl _ (e ▸ (Finset.mem_filter.mp hi).2)]]; simp [j₁])
      unfold canonLinForm at h; split_ifs at h with hm <;>
        [simpa [j₁, Fin.ext_iff, hm.ne] using h; simpa [j₁] using h]
    refine ⟨?_, ht2⟩; by_contra hpos; push Not at hpos
    have hm : 0 < mPlus := by_contra fun hm0 ↦ by
      have hb1 := norm_posLinearVec_eq_zero_of_zero Θ₁ Θ₂ θ₁ θ₂ d (by change mPlus = 0; omega)
      dsimp only [Δ, canonDelta] at hpos; rw [hb1] at hpos
      nlinarith [sq_nonneg (negCoord Q (canonBeta Θ₁ Θ₂ θ₁ θ₂ d))]
    set s := Real.sqrt Δ; have hs : 0 < s := Real.sqrt_pos.mpr hpos
    have hp := single_pair_filter_sum ⟨0, by omega⟩ j₁ hm le_rfl (t₂ / s) (-t₁ / s)
    exact hb4 (pairVec ⟨0, by omega⟩ j₁ (t₂ / s) (-t₁ / s)) (by
      change (pairVec _ j₁ _ _).ofLp j₁ ^ 2 = _; rw [hp.1, hp.2.2.2]; field_simp [hs.ne']
      linear_combination -(Real.sq_sqrt hpos.le) - hΔ)
      (by unfold canonLinForm; simp only [hm, ↓reduceDIte]; rw [hp.2.2.1, hp.2.2.2]; ring)
  · unfold canonLinForm at hzero; split_ifs at hzero with hm
    · have hle : r.ofLp ⟨0, by omega⟩ ^ 2 ≤ ∑ i ∈ ltIdx n mPlus, r.ofLp i ^ 2 :=
        Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      have hsq2 : t₂ ^ 2 * r.ofLp ⟨mPlus, hn⟩ ^ 2 = t₁ ^ 2 * r.ofLp ⟨0, by omega⟩ ^ 2 := by
        linear_combination (t₂ * r.ofLp ⟨mPlus, hn⟩ - t₁ * r.ofLp ⟨0, by omega⟩) * hzero
      nlinarith [sq_nonneg (r.ofLp ⟨0, by omega⟩), sq_pos_of_ne_zero ht2]
    · rw [show ltIdx n mPlus = ∅ by ext i; simp [ltIdx, show mPlus = 0 by omega],
        Finset.sum_empty, add_zero] at hr; rw [(mul_eq_zero.mp hzero).resolve_left ht2] at hr
      norm_num at hr

/-! ### Section 3: Shape Classification, Equivalences, and `alg:joint-range` -/

private lemma centeredCanonRange_eq_canonNonconvexShape {n : ℕ} (mPlus : ℕ) (hn : mPlus < n)
    {t₁ t₂ Δ : ℝ} (hΔ_sq : Δ = t₁ ^ 2 - t₂ ^ 2) (hm0_t1 : mPlus = 0 → t₁ = 0)
    (hneg_t1 : Δ < 0 → t₁ = 0) (hΔ_le : Δ ≤ 0) (ht2 : t₂ ≠ 0) :
    (Δ < 0 ∨ (Δ = 0 ∧ 1 ≤ mPlus)) ∧ Set.range (fun z : EuclideanSpace ℝ (Fin n) ↦
        (canonQuadForm mPlus hn z, canonLinForm mPlus hn t₁ t₂ z)) =
      canonNonconvexShape Δ mPlus := by
  let j₁ : Fin n := ⟨mPlus, hn⟩
  have hcase : Δ < 0 ∨ (Δ = 0 ∧ 1 ≤ mPlus) := (lt_or_eq_of_le hΔ_le).imp_right fun heq ↦
    ⟨heq, by_contra fun h ↦ by rw [heq, hm0_t1 (by omega)] at hΔ_sq; exact ht2 (by nlinarith)⟩
  refine ⟨hcase, ?_⟩; ext ⟨y₁, y₂⟩; simp only [Set.mem_range]; rcases hcase with hΔ | ⟨hΔ0, hm1⟩
  · have ht1 : t₁ = 0 := hneg_t1 hΔ; have hΔt2 : Δ = -(t₂ ^ 2) := by rw [hΔ_sq, ht1]; ring
    have hlin z : canonLinForm mPlus hn t₁ t₂ z = t₂ * z.ofLp j₁ := by
      unfold canonLinForm; split_ifs <;> [simp [ht1, j₁]; rfl]
    have hfwd {z} (hz : (canonQuadForm mPlus hn z, canonLinForm mPlus hn t₁ t₂ z) = (y₁, y₂)) :
        y₁ - y₂ ^ 2 / Δ = ∑ i ∈ ltIdx n mPlus, z.ofLp i ^ 2 := by
      rw [← show canonQuadForm mPlus hn z = y₁ from congrArg Prod.fst hz, ← (hlin z).symm.trans
        (show canonLinForm mPlus hn t₁ t₂ z = y₂ from congrArg Prod.snd hz), hΔt2, mul_pow,
        div_neg, sub_neg_eq_add, mul_div_cancel_left₀ _ (pow_ne_zero 2 ht2)]
      unfold canonQuadForm; ring
    by_cases hm0 : mPlus = 0
    · conv_rhs => rw [hm0, canonNonconvexShape_of_neg_zero hΔ]
      rw [mem_parabolicBoundary_iff, bowlFn_def]; dsimp only; refine ⟨fun ⟨z, hz⟩ ↦ by
          linarith [hfwd hz, show ∑ i ∈ ltIdx n mPlus, z.ofLp i ^ 2 = 0 by simp [ltIdx, hm0]],
        fun hy ↦ ⟨(y₂ / t₂) • EuclideanSpace.single j₁ 1, Prod.ext
          (by simp [canonQuadForm, hm0, j₁, div_pow]; rw [hΔt2, div_neg] at hy; linarith)
          (by rw [hlin]; simpa using mul_div_cancel₀ y₂ ht2)⟩⟩
    · have hm1 : 1 ≤ mPlus := Nat.one_le_iff_ne_zero.mpr hm0
      rw [canonNonconvexShape_of_neg_pos hΔ hm1, mem_parabolicExterior_iff, bowlFn_def]
      refine ⟨fun ⟨z, hz⟩ ↦ by
          linarith [hfwd hz,
            Finset.sum_nonneg (s := ltIdx n mPlus) fun i _ ↦ sq_nonneg (z.ofLp i)],
        fun hy ↦ ?_⟩
      have hp := single_pair_filter_sum ⟨0, by omega⟩ j₁ hm1 le_rfl
        (Real.sqrt (y₁ - y₂ ^ 2 / Δ)) (y₂ / t₂)
      exact ⟨_, Prod.ext (by unfold canonQuadForm; rw [hp.1, hp.2.2.2, Real.sq_sqrt hy,
        div_pow, hΔt2, div_neg]; ring) (by rw [hlin, hp.2.2.2, mul_div_cancel₀ _ ht2])⟩
  · obtain ⟨σ, hσ, ht1_eq⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ t₁ = σ * t₂ :=
      (sq_eq_sq_iff_eq_or_eq_neg.mp (by linarith : t₁ ^ 2 = t₂ ^ 2)).elim
        (fun _ ↦ ⟨1, Or.inl rfl, by linarith⟩) (fun _ ↦ ⟨-1, Or.inr rfl, by linarith⟩)
    let j₀ : Fin n := ⟨0, by omega⟩
    have hss x : σ * (σ * x) = x := by rcases hσ with rfl | rfl <;> ring
    have hσt2 : σ * t₂ ≠ 0 := mul_ne_zero (by rcases hσ with rfl | rfl <;> norm_num) ht2
    have hlin z : canonLinForm mPlus hn t₁ t₂ z = σ * t₂ * (z.ofLp j₀ + σ * z.ofLp j₁) := by
      unfold canonLinForm; simp only [show 0 < mPlus from hm1, ↓reduceDIte]
      change t₁ * z.ofLp j₀ + t₂ * z.ofLp j₁ = _; rw [ht1_eq]; rcases hσ with rfl | rfl <;> ring
    have hquad z : canonQuadForm mPlus hn z = (z.ofLp j₀ - σ * z.ofLp j₁) *
        (z.ofLp j₀ + σ * z.ofLp j₁) + ∑ i ∈ (ltIdx n mPlus).erase j₀, z.ofLp i ^ 2 := by
      unfold canonQuadForm; rw [← Finset.add_sum_erase _ _ (Finset.mem_filter.mpr
        ⟨Finset.mem_univ j₀, hm1⟩)]; change z.ofLp j₀ ^ 2 + _ - z.ofLp j₁ ^ 2 = _
      rcases hσ with rfl | rfl <;> ring
    have hfwd {z} (hz : (canonQuadForm mPlus hn z, canonLinForm mPlus hn t₁ t₂ z) = (y₁, y₂))
        (hy2 : y₂ = 0) : y₁ = ∑ i ∈ (ltIdx n mPlus).erase j₀, z.ofLp i ^ 2 := by
      have hz0 := (mul_eq_zero.mp ((hlin z).symm.trans ((congrArg Prod.snd hz).trans
        hy2))).resolve_left hσt2
      rw [← show canonQuadForm mPlus hn z = y₁ from congrArg Prod.fst hz, hquad, hz0]; ring
    have hex_nz (hy2 : y₂ ≠ 0) :
        ∃ z, (canonQuadForm mPlus hn z, canonLinForm mPlus hn t₁ t₂ z) = (y₁, y₂) := by
      let s := y₂ / (σ * t₂); let r := y₁ / s
      have hp := single_pair_filter_sum j₀ j₁ hm1 le_rfl ((r + s) / 2) (σ * (s - r) / 2)
      exact ⟨_, Prod.ext (by
          rw [hquad, hp.2.2.1, hp.2.2.2, hp.2.1, add_zero, mul_div_assoc', hss]
          linear_combination div_mul_cancel₀ y₁ (div_ne_zero hy2 hσt2))
        (by
          rw [hlin, hp.2.2.1, hp.2.2.2, mul_div_assoc', hss]
          linear_combination mul_div_cancel₀ y₂ hσt2)⟩
    by_cases hm_eq : mPlus = 1
    · conv_rhs => rw [hΔ0, hm_eq, canonNonconvexShape_of_zero_one]
      have her : (ltIdx n mPlus).erase j₀ = ∅ := by ext i; simp [ltIdx, j₀, Fin.ext_iff]; omega
      exact ⟨fun ⟨z, hz⟩ ⟨hy2, hy1⟩ ↦ hy1 (by simpa [her] using hfwd hz hy2), fun hy ↦
        (eq_or_ne y₂ 0).elim (fun hy2 ↦ ⟨0, by ext <;> simp [canonQuadForm, canonLinForm,
          show y₁ = 0 from by_contra fun h ↦ hy ⟨hy2, h⟩, hy2]⟩) hex_nz⟩
    · conv_rhs => rw [hΔ0, canonNonconvexShape_of_zero_ge_two (by omega : 2 ≤ mPlus)]
      refine ⟨fun ⟨z, hz⟩ ⟨hy2, hy1⟩ ↦ by
          linarith [hfwd hz hy2,
            Finset.sum_nonneg (s := (ltIdx n mPlus).erase j₀) fun i _ ↦ sq_nonneg (z.ofLp i)],
        fun hy ↦ (eq_or_ne y₂ 0).elim (fun hy2 ↦ ?_) hex_nz⟩
      have hy1 : 0 ≤ y₁ := by_contra fun h ↦ hy ⟨hy2, not_le.mp h⟩
      let j₂ : Fin n := ⟨1, by change mPlus < n at hn; omega⟩
      have hp := single_pair_filter_sum j₂ j₁ (by change 1 < mPlus; omega) le_rfl (Real.sqrt y₁) 0
      exact ⟨_, Prod.ext (by unfold canonQuadForm; rw [hp.1, hp.2.2.2, Real.sq_sqrt hy1]; ring)
        (by rw [hlin, show (pairVec j₂ j₁ (Real.sqrt y₁) 0).ofLp j₀ = 0 by simp [pairVec,
          Fin.ne_of_val_ne (by simp [j₀, j₂] : j₀.1 ≠ j₂.1)], hp.2.2.2, hy2]; ring)⟩

/-- Shape classification for `(b1)`–`(b4)` (`thm:classification`, Categories 1 and 2):
under `(b1)`–`(b4)` with $\|d\|_2 = 1$, either $\Delta < 0$ or ($\Delta = 0$ and $m_+ \ge 1$),
and $F(\mathbb{R}^n) = D_d(\tilde{S}_{\mathrm{JR}} + c)$. -/
theorem jointRange_eq_canonTransform_shape {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1)
    (hB1 : CondB1 Θ₁ Θ₂ θ₁ θ₂) (hB2 : CondB2 Θ₁ Θ₂ d)
    (hB3 : CondB3 Θ₁ Θ₂ d) (hB4 : CondB4 Θ₁ Θ₂ θ₁ θ₂ d) :
    (canonDelta Θ₁ Θ₂ θ₁ θ₂ d < 0 ∨
      (canonDelta Θ₁ Θ₂ θ₁ θ₂ d = 0 ∧ 1 ≤ quadPosCount (aggQuad Θ₁ Θ₂ d))) ∧
      jointRange Θ₁ Θ₂ θ₁ θ₂ =
        canonTransform d (canonOffset Θ₁ Θ₂ θ₁ θ₂ d) ''
          canonNonconvexShape (canonDelta Θ₁ Θ₂ θ₁ θ₂ d) (quadPosCount (aggQuad Θ₁ Θ₂ d)) := by
  have hmNeg := mMinus_eq_one_of_condB2_B4 hd hB2 hB3 hB4
  obtain ⟨hΔ, ht2⟩ := (b4_iff_delta_le_zero_and_t2_ne_zero hd hB1 hB2 hmNeg).mp hB4
  have hn : quadPosCount (aggQuad Θ₁ Θ₂ d) < n := by
    have := quadPosCount_add_neg_le (aggQuad Θ₁ Θ₂ d); omega
  obtain ⟨hcase, hrange⟩ := centeredCanonRange_eq_canonNonconvexShape _ hn
    (canonDelta_eq_t1_sq_sub_t2_sq Θ₁ Θ₂ θ₁ θ₂ d) (fun hm0 ↦ by simp [canonT1,
      norm_posLinearVec_eq_zero_of_zero _ _ _ _ _ hm0, hyperbolicAngle, hm0])
    (canonT1_eq_zero_of_delta_neg Θ₁ Θ₂ θ₁ θ₂ d) hΔ ht2
  refine ⟨hcase, ?_⟩; rw [← hrange]; ext y; simp only [mem_jointRange_iff, Set.mem_image]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨_, ⟨(canonM3 Θ₁ Θ₂ θ₁ θ₂ d).symm x, rfl⟩, by
      rw [← canonM3_eval hd hB1 hB2 hmNeg, (canonM3 Θ₁ Θ₂ θ₁ θ₂ d).apply_symm_apply, hx]⟩,
    fun ⟨_, ⟨z, rfl⟩, h⟩ ↦ ⟨canonM3 Θ₁ Θ₂ θ₁ θ₂ d z, (canonM3_eval hd hB1 hB2 hmNeg z).trans h⟩⟩
private lemma quadHomog_smul' {n : ℕ} (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : quadHomog Θ₁ Θ₂ (c • x) = (c ^ 2) • quadHomog Θ₁ Θ₂ x := by
  ext <;> simp [quadHomog_apply, quadHomogEval_def, show (c • x).ofLp = c • x.ofLp from rfl,
    Matrix.mulVec_smul, WithLp.toLp_smul, inner_smul_left, inner_smul_right] <;> ring
private lemma condB2_smul_iff {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    {r : ℝ} (hr : r ≠ 0) : CondB2 Θ₁ Θ₂ (r • d) ↔ CondB2 Θ₁ Θ₂ d := by
  change (r * d.2) • Θ₁ = (r * d.1) • Θ₂ ↔ d.2 • Θ₁ = d.1 • Θ₂; simp_rw [← smul_smul]
  exact ⟨fun h ↦ smul_right_injective _ hr h, fun h ↦ congrArg (r • ·) h⟩
private lemma condB3_pos_smul_iff {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {d : ℝ × ℝ}
    {r : ℝ} (hr : 0 < r) : CondB3 Θ₁ Θ₂ (r • d) ↔ CondB3 Θ₁ Θ₂ d := by
  simp_rw [condB3_iff', Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  refine ⟨fun ⟨x, hx⟩ ↦ ⟨(1 / Real.sqrt r) • x, ?_⟩, fun ⟨x, hx⟩ ↦ ⟨Real.sqrt r • x, ?_⟩⟩ <;>
    rw [quadHomog_smul', hx] <;> ext <;> simp [Real.sq_sqrt hr.le] <;> field_simp [hr.ne']
private lemma condB4_pos_smul_iff {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} {d : ℝ × ℝ} {r : ℝ} (hr : 0 < r) :
    CondB4 Θ₁ Θ₂ θ₁ θ₂ (r • d) ↔ CondB4 Θ₁ Θ₂ θ₁ θ₂ d := by
  have hfwd {d' : ℝ × ℝ} {r' : ℝ} (hr' : 0 < r') (h : CondB4 Θ₁ Θ₂ θ₁ θ₂ (r' • d')) :
      CondB4 Θ₁ Θ₂ θ₁ θ₂ d' := fun u hu heq ↦ h (Real.sqrt r' • u)
    (by rw [quadHomog_smul', hu]; ext <;> simp [Real.sq_sqrt hr'.le])
    (by simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, inner_smul_right]
        linear_combination r' * Real.sqrt r' * heq)
  exact ⟨hfwd hr, fun h ↦ hfwd (inv_pos.mpr hr) (by rwa [inv_smul_smul₀ hr.ne'])⟩
private lemma unit_dir_of_ne_zero {d : ℝ × ℝ} (hd : d ≠ 0) :
    let r := Real.sqrt (d.1 ^ 2 + d.2 ^ 2)
    0 < r ∧ ((1 / r) • d).1 ^ 2 + ((1 / r) • d).2 ^ 2 = 1 ∧ d = r • ((1 / r) • d) :=
  have hp : 0 < d.1 ^ 2 + d.2 ^ 2 := lt_of_le_of_ne (by positivity) fun h ↦ hd <| by
    ext <;> exact sq_eq_zero_iff.mp (by nlinarith [sq_nonneg d.1, sq_nonneg d.2])
  ⟨Real.sqrt_pos.mpr hp, by dsimp; field_simp [(Real.sqrt_pos.mpr hp).ne']; exact
    (Real.sq_sqrt hp.le).symm,
    by rw [smul_smul, mul_one_div_cancel (Real.sqrt_pos.mpr hp).ne', one_smul]⟩
private lemma condB_norm_params {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} {d : ℝ × ℝ}
    (hd : d ≠ 0) (hB1 : CondB1 Θ₁ Θ₂ θ₁ θ₂) (hB2 : CondB2 Θ₁ Θ₂ d) (hB3 : CondB3 Θ₁ Θ₂ d)
    (hB4 : CondB4 Θ₁ Θ₂ θ₁ θ₂ d) :
    ∃ (r : ℝ) (dhat : ℝ × ℝ), 0 < r ∧ dhat.1 ^ 2 + dhat.2 ^ 2 = 1 ∧ d = r • dhat ∧
      CondB2 Θ₁ Θ₂ dhat ∧ CondB3 Θ₁ Θ₂ dhat ∧ CondB4 Θ₁ Θ₂ θ₁ θ₂ dhat ∧
      quadNegCount (aggQuad Θ₁ Θ₂ dhat) = 1 ∧ canonDelta Θ₁ Θ₂ θ₁ θ₂ dhat ≤ 0 ∧
      canonT2 Θ₁ Θ₂ θ₁ θ₂ dhat ≠ 0 := by
  obtain ⟨hr, hdhat, hdeq⟩ := unit_dir_of_ne_zero hd; rw [hdeq] at hB2 hB3 hB4
  have h2 := (condB2_smul_iff hr.ne').mp hB2; have h3 := (condB3_pos_smul_iff hr).mp hB3
  have h4 := (condB4_pos_smul_iff hr).mp hB4
  have hm := mMinus_eq_one_of_condB2_B4 hdhat h2 h3 h4
  exact ⟨_, _, hr, hdhat, hdeq, h2, h3, h4, hm,
    (b4_iff_delta_le_zero_and_t2_ne_zero hdhat hB1 h2 hm).mp h4⟩
private lemma condB_of_not_condC {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} {d : ℝ × ℝ}
    (h : ¬ (CondC1 Θ₁ Θ₂ θ₁ θ₂ ∨ CondC2 Θ₁ Θ₂ d ∨ CondC3 Θ₁ Θ₂ d ∨ CondC4 Θ₁ Θ₂ θ₁ θ₂ d)) :
    CondB1 Θ₁ Θ₂ θ₁ θ₂ ∧ CondB2 Θ₁ Θ₂ d ∧ CondB3 Θ₁ Θ₂ d ∧ CondB4 Θ₁ Θ₂ θ₁ θ₂ d := by
  push Not at h; simpa only [not_condC1_iff_condB1, not_condC2_iff_condB2, not_condC3_iff_condB3,
    not_condC4_iff_condB4] using h

/-- Fixed-direction nonconvexity criterion (`thm:fbop-fixed-direction`): for $d \ne 0$,
$F(\mathbb{R}^n) + \mathbb{R}_+ d$ is nonconvex iff `(b1)`–`(b4)` hold. -/
theorem fixed_direction_nonconvexity_iff {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    {d : ℝ × ℝ} (hd : d ≠ 0) :
    (CondB1 Θ₁ Θ₂ θ₁ θ₂ ∧ CondB2 Θ₁ Θ₂ d ∧ CondB3 Θ₁ Θ₂ d ∧ CondB4 Θ₁ Θ₂ θ₁ θ₂ d) ↔
      ¬ Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂ + {t • d | t ∈ Set.Ici (0 : ℝ)}) := by
  refine ⟨fun ⟨hB1, hB2, hB3, hB4⟩ ↦ ?_, fun hnc ↦ by_contra fun hnot ↦ hnc
    (ray_convex_of_C1_C4 hd (by_contra fun hC ↦ hnot (condB_of_not_condC hC)))⟩
  obtain ⟨r, dhat, hr, hdhat, hdeq, h2, h3, h4, _⟩ := condB_norm_params hd hB1 hB2 hB3 hB4
  obtain ⟨hcase, hshape⟩ := jointRange_eq_canonTransform_shape hdhat hB1 h2 h3 h4
  have hray : {t • (r • dhat) | t ∈ Set.Ici (0 : ℝ)} = {t • dhat | t ∈ Set.Ici (0 : ℝ)} := by
    ext y; simp only [Set.mem_ofPred_eq, Set.mem_Ici]
    exact ⟨fun ⟨t, ht, h⟩ ↦ ⟨t * r, mul_nonneg ht hr.le, by rwa [smul_smul] at h⟩,
      fun ⟨t, ht, h⟩ ↦ ⟨t / r, div_nonneg ht hr.le, by rwa [smul_smul, div_mul_cancel₀ _ hr.ne']⟩⟩
  rw [hdeq, hshape, hray]; exact not_convex_canonTransform_image_add_ray hcase hdhat
/-- Converse ray criterion (`thm:fbop-ray-converse`): if $F(\mathbb{R}^n) + \mathbb{R}_+ d$ is
convex for every $d \ne 0$, then $F(\mathbb{R}^n)$ is convex. -/
theorem ray_converse_convexity {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)}
    (h : ∀ d : ℝ × ℝ, d ≠ 0 →
      Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂ + {t • d | t ∈ Set.Ici (0 : ℝ)})) :
    Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) := by
  classical exact jointRange_convex_of_forall_C1_C4 fun d hd ↦ by_contra fun hC ↦
    (fixed_direction_nonconvexity_iff hd).mp (condB_of_not_condC hC) (h d hd)
/-- Global convexity characterization (`thm:fbop-global-convexity`): $F(\mathbb{R}^n)$ is
convex iff for every $d \ne 0$, at least one of `(C1)`–`(C4)` holds. -/
theorem global_convexity_iff {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} :
    Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) ↔
      ∀ d : ℝ × ℝ, d ≠ 0 →
        CondC1 Θ₁ Θ₂ θ₁ θ₂ ∨ CondC2 Θ₁ Θ₂ d ∨ CondC3 Θ₁ Θ₂ d ∨ CondC4 Θ₁ Θ₂ θ₁ θ₂ d :=
  ⟨fun hconv d hd ↦ by_contra fun hC ↦ (fixed_direction_nonconvexity_iff hd).mp
    (condB_of_not_condC hC) (hconv.add fun _ ⟨t₁, h₁, e₁⟩ _ ⟨t₂, h₂, e₂⟩ a b ha hb _ ↦
      ⟨a * t₁ + b * t₂, Set.mem_Ici.mpr (by simp only [Set.mem_Ici] at h₁ h₂; positivity),
        by rw [← e₁, ← e₂]; simp only [smul_smul, add_smul]⟩), jointRange_convex_of_forall_C1_C4⟩
/-- Nonconvexity characterization (`char.nonconvexity`): $F(\mathbb{R}^n)$ is nonconvex iff
there exists $d \ne 0$ satisfying `(b1)`–`(b4)`. -/
theorem nonconvexity_iff_exists_condB {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} :
    ¬ Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) ↔
      ∃ d : ℝ × ℝ, d ≠ 0 ∧ CondB1 Θ₁ Θ₂ θ₁ θ₂ ∧ CondB2 Θ₁ Θ₂ d ∧
        CondB3 Θ₁ Θ₂ d ∧ CondB4 Θ₁ Θ₂ θ₁ θ₂ d := by
  rw [global_convexity_iff]; push Not; simp only [not_condC1_iff_condB1,
    not_condC2_iff_condB2, not_condC3_iff_condB3, not_condC4_iff_condB4]
/-- Linear independence sufficiency (`cor:LD-necessary`): if $\Theta_1$ and $\Theta_2$ are
linearly independent, then $F(\mathbb{R}^n)$ is convex. -/
theorem cor_LD_necessary {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} (θ₁ θ₂ : EuclideanSpace ℝ (Fin n))
    (hli : LinearIndependent ℝ ![Θ₁, Θ₂]) : Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) :=
  convex_jointRange_of_linearIndependent fun c hc h0 ↦ hc <| by
    have h := Fintype.linearIndependent_iff.mp hli ![c.1, c.2]
      (by simpa [Fin.sum_univ_two] using h0); exact Prod.ext (h 0) (h 1)

/-- When $(\Theta_1, \Theta_2) \ne (0, 0)$, any normalized direction satisfying `(b2)` is
unique up to sign (`sec:app-canonical-transformation`). -/
theorem norm_condB2_unique_up_to_sign {n : ℕ}
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} (hne : Θ₁ ≠ 0 ∨ Θ₂ ≠ 0)
    {d d' : ℝ × ℝ} (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d)
    (hd' : d'.1 ^ 2 + d'.2 ^ 2 = 1) (hB2' : CondB2 Θ₁ Θ₂ d') : d' = d ∨ d' = -d := by
  have hdet : d.1 * d'.2 - d.2 * d'.1 = 0 := by
    rcases hne with h | h <;> refine (smul_eq_zero.mp ?_).resolve_right h
    · rw [sub_smul, mul_smul, mul_smul, hB2', smul_comm, ← hB2, smul_comm, sub_self]
    · rw [sub_smul, mul_smul, mul_smul, smul_comm d.1, ← hB2, smul_comm d'.2, hB2', sub_self]
  have hdot_sq : (d.1 * d'.1 + d.2 * d'.2) ^ 2 = 1 := by
    linear_combination (d'.1 ^ 2 + d'.2 ^ 2) * hd + hd' - (d.1 * d'.2 - d.2 * d'.1) * hdet
  rcases sq_eq_one_iff.mp hdot_sq with hs | hs <;> [left; right] <;> ext <;>
    (try simp only [Prod.fst_neg, Prod.snd_neg]) <;>
    (first | linear_combination -d'.1 * hd + d.1 * hs - d.2 * hdet
           | linear_combination -d'.2 * hd + d.2 * hs + d.1 * hdet)

/-- Output type of Algorithm `alg:joint-range` (`classifyJointRange`). -/
inductive JointRangeClassResult : Type
  | convex
  | nonconvex (d c : ℝ × ℝ) (Δ : ℝ) (mPlus : ℕ)
private lemma exists_norm_condB2 {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    (hdep : ¬ LinearIndependent ℝ ![Θ₁, Θ₂]) :
    ∃ d : ℝ × ℝ, d.1 ^ 2 + d.2 ^ 2 = 1 ∧ CondB2 Θ₁ Θ₂ d := by
  rw [Fintype.linearIndependent_iff] at hdep; push Not at hdep; rcases hdep with ⟨g, hg, j, _⟩
  let d₀ : ℝ × ℝ := (-g 1, g 0); obtain ⟨_, hunit, _⟩ := unit_dir_of_ne_zero (show d₀ ≠ 0
    from fun h ↦ by have := congrArg Prod.fst h; have := congrArg Prod.snd h; fin_cases j <;>
      simp_all [d₀])
  refine ⟨_, hunit, (condB2_smul_iff (by positivity)).mpr ?_⟩
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] at hg
  change d₀.2 • Θ₁ = d₀.1 • Θ₂; dsimp [d₀]; rw [neg_smul]; exact eq_neg_of_add_eq_zero_left hg

/-- Constructive classification procedure (`alg:joint-range`) deciding convexity of
$F(\mathbb{R}^n)$ and returning `(d, c, Δ, m₊)` in the nonconvex case. -/
def classifyJointRange {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) :
    JointRangeClassResult := by
  classical exact if Θ₁ = 0 ∧ Θ₂ = 0 then .convex else if hli : LinearIndependent ℝ ![Θ₁, Θ₂]
    then .convex else if CondB1 Θ₁ Θ₂ θ₁ θ₂ then
      let d := Classical.choose (exists_norm_condB2 hli)
      let ok u := quadNegCount (aggQuad Θ₁ Θ₂ u) = 1 ∧
        canonDelta Θ₁ Θ₂ θ₁ θ₂ u ≤ 0 ∧ canonT2 Θ₁ Θ₂ θ₁ θ₂ u ≠ 0
      let mk u := JointRangeClassResult.nonconvex u (canonOffset Θ₁ Θ₂ θ₁ θ₂ u)
        (canonDelta Θ₁ Θ₂ θ₁ θ₂ u) (quadPosCount (aggQuad Θ₁ Θ₂ u))
      if (ok d) then mk d else if (ok (-d)) then mk (-d) else .convex else .convex
private lemma convex_jointRange_of_zero {n : ℕ} (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) :
    Convex ℝ (jointRange (0 : Matrix.SymmFrobenius (Fin n)) 0 θ₁ θ₂) :=
  let L : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] (ℝ × ℝ) := ⟨⟨fun x ↦ (inner ℝ θ₁ x, inner ℝ θ₂ x),
    fun _ _ ↦ by ext <;> simp [inner_add_right]⟩, fun _ _ ↦ by ext <;> simp [inner_smul_right]⟩
  (show jointRange (0 : Matrix.SymmFrobenius (Fin n)) 0 θ₁ θ₂ = L.range from by ext y; simp
    [mem_jointRange_iff, L, quadEval_def, Matrix.zero_mulVec]) ▸ L.range.convex
private lemma nonconvex_of_cand_params {n : ℕ} [DecidableEq (Fin n)]
    {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)} {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} {d : ℝ × ℝ}
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB1 : CondB1 Θ₁ Θ₂ θ₁ θ₂) (hB2 : CondB2 Θ₁ Θ₂ d)
    (hmNeg : quadNegCount (aggQuad Θ₁ Θ₂ d) = 1) (hΔ : canonDelta Θ₁ Θ₂ θ₁ θ₂ d ≤ 0)
    (ht2 : canonT2 Θ₁ Θ₂ θ₁ θ₂ d ≠ 0) :
    (canonDelta Θ₁ Θ₂ θ₁ θ₂ d < 0 ∨ (canonDelta Θ₁ Θ₂ θ₁ θ₂ d = 0 ∧
        1 ≤ quadPosCount (aggQuad Θ₁ Θ₂ d))) ∧ ¬ Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) ∧
      jointRange Θ₁ Θ₂ θ₁ θ₂ = canonTransform d (canonOffset Θ₁ Θ₂ θ₁ θ₂ d) ''
        canonNonconvexShape (canonDelta Θ₁ Θ₂ θ₁ θ₂ d) (quadPosCount (aggQuad Θ₁ Θ₂ d)) :=
  have hB3 := (condB3_iff_one_le_mMinus hd hB2).mpr (by omega)
  let ⟨hc, hs⟩ := jointRange_eq_canonTransform_shape hd hB1 hB2 hB3
    ((b4_iff_delta_le_zero_and_t2_ne_zero hd hB1 hB2 hmNeg).mpr ⟨hΔ, ht2⟩)
  ⟨hc, hs ▸ not_convex_canonTransform_image hc hd, hs⟩
private lemma convex_of_both_dirs_fail {n : ℕ} {Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)}
    {θ₁ θ₂ : EuclideanSpace ℝ (Fin n)} {d : ℝ × ℝ} (hne : Θ₁ ≠ 0 ∨ Θ₂ ≠ 0)
    (hd : d.1 ^ 2 + d.2 ^ 2 = 1) (hB2 : CondB2 Θ₁ Θ₂ d)
    (hf : ∀ u ∈ ({d, -d} : Set (ℝ × ℝ)), ¬ (quadNegCount (aggQuad Θ₁ Θ₂ u) = 1 ∧
      canonDelta Θ₁ Θ₂ θ₁ θ₂ u ≤ 0 ∧ canonT2 Θ₁ Θ₂ θ₁ θ₂ u ≠ 0)) :
    Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) := by
  classical by_contra hnc
  obtain ⟨d', hd', hB1', hB2', hB3', hB4'⟩ := nonconvexity_iff_exists_condB.mp hnc
  obtain ⟨_, dhat, _, hdhat, _, hB2h, _, _, hmNeg, hΔ, ht2⟩ :=
    condB_norm_params hd' hB1' hB2' hB3' hB4'
  exact hf dhat (norm_condB2_unique_up_to_sign hne hd hB2 hdhat hB2h) ⟨hmNeg, hΔ, ht2⟩

/-- Correctness of Algorithm `alg:joint-range` (`classifyJointRange`). -/
theorem classifyJointRange_correct {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) :
    match classifyJointRange Θ₁ Θ₂ θ₁ θ₂ with
    | .convex => Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂)
    | .nonconvex d c Δ mPlus =>
      d.1 ^ 2 + d.2 ^ 2 = 1 ∧ (Δ < 0 ∨ (Δ = 0 ∧ 1 ≤ mPlus)) ∧
        ¬ Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) ∧
        jointRange Θ₁ Θ₂ θ₁ θ₂ = canonTransform d c '' canonNonconvexShape Δ mPlus := by
  classical unfold classifyJointRange; dsimp only; split_ifs with h0 hli hB1 hc1 hc2
  · exact h0.1 ▸ h0.2 ▸ convex_jointRange_of_zero θ₁ θ₂
  · exact cor_LD_necessary θ₁ θ₂ hli
  · obtain ⟨hd, h2⟩ := Classical.choose_spec (exists_norm_condB2 hli)
    exact ⟨hd, nonconvex_of_cand_params hd hB1 h2 hc1.1 hc1.2.1 hc1.2.2⟩
  · obtain ⟨hd, h2⟩ := Classical.choose_spec (exists_norm_condB2 hli)
    exact ⟨by simpa using hd, nonconvex_of_cand_params (by simpa using hd) hB1
      (by simpa using (condB2_smul_iff (r := -1) (by norm_num)).mpr h2) hc2.1 hc2.2.1 hc2.2.2⟩
  · obtain ⟨hd, h2⟩ := Classical.choose_spec (exists_norm_condB2 hli)
    exact convex_of_both_dirs_fail (not_and_or.mp h0) hd h2 fun _ h ↦ by
      rcases h with rfl | rfl <;> assumption
  · exact global_convexity_iff.mpr fun _ _ ↦
      Or.inl (by by_contra hc; exact hB1 ((not_condC1_iff_condB1 _ _ _ _).mp hc))

/-- Complete classification of two-dimensional quadratic joint ranges (`thm:classification`). -/
theorem jointRange_classification {n : ℕ} [DecidableEq (Fin n)]
    (Θ₁ Θ₂ : Matrix.SymmFrobenius (Fin n)) (θ₁ θ₂ : EuclideanSpace ℝ (Fin n)) :
    (Θ₁ = 0 ∧ Θ₂ = 0 → Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂)) ∧
      (LinearIndependent ℝ ![Θ₁, Θ₂] → Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂)) ∧
      (¬ CondB1 Θ₁ Θ₂ θ₁ θ₂ → Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂)) ∧
      (∀ d : ℝ × ℝ, d.1 ^ 2 + d.2 ^ 2 = 1 → CondB1 Θ₁ Θ₂ θ₁ θ₂ → CondB2 Θ₁ Θ₂ d →
        let Q := aggQuad Θ₁ Θ₂ d; let mPlus := quadPosCount Q
        let Δ := canonDelta Θ₁ Θ₂ θ₁ θ₂ d; let t₂ := canonT2 Θ₁ Θ₂ θ₁ θ₂ d
        let c := canonOffset Θ₁ Θ₂ θ₁ θ₂ d
        (quadNegCount Q = 1 ∧ Δ ≤ 0 ∧ t₂ ≠ 0) →
          ¬ Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂) ∧
          ((Δ < 0 ∧ mPlus = 0 →
              jointRange Θ₁ Θ₂ θ₁ θ₂ = canonTransform d c '' parabolicBoundary Δ) ∧
           (Δ < 0 ∧ 1 ≤ mPlus →
              jointRange Θ₁ Θ₂ θ₁ θ₂ = canonTransform d c '' parabolicExterior Δ) ∧
           (Δ = 0 ∧ mPlus = 1 →
              jointRange Θ₁ Θ₂ θ₁ θ₂ =
                canonTransform d c '' {y : ℝ × ℝ | ¬ (y.2 = 0 ∧ y.1 ≠ 0)}) ∧
           (Δ = 0 ∧ 2 ≤ mPlus →
              jointRange Θ₁ Θ₂ θ₁ θ₂ =
                canonTransform d c '' {y : ℝ × ℝ | ¬ (y.2 = 0 ∧ y.1 < 0)}))) ∧
      (∀ d : ℝ × ℝ, d.1 ^ 2 + d.2 ^ 2 = 1 → CondB2 Θ₁ Θ₂ d →
        ((quadNegCount (aggQuad Θ₁ Θ₂ d) ≠ 1 ∨ 0 < canonDelta Θ₁ Θ₂ θ₁ θ₂ d ∨
            canonT2 Θ₁ Θ₂ θ₁ θ₂ d = 0) ∧
         (quadNegCount (aggQuad Θ₁ Θ₂ (-d)) ≠ 1 ∨ 0 < canonDelta Θ₁ Θ₂ θ₁ θ₂ (-d) ∨
            canonT2 Θ₁ Θ₂ θ₁ θ₂ (-d) = 0)) →
        Convex ℝ (jointRange Θ₁ Θ₂ θ₁ θ₂)) := by
  refine ⟨fun ⟨h1, h2⟩ ↦ h1 ▸ h2 ▸ convex_jointRange_of_zero θ₁ θ₂, cor_LD_necessary θ₁ θ₂,
    fun h ↦ global_convexity_iff.mpr fun _ _ ↦
      Or.inl (by by_contra hc; exact h ((not_condC1_iff_condB1 _ _ _ _).mp hc)), ?_, ?_⟩
  · intro d hd hB1 hB2 Q mPlus Δ t₂ c ⟨hmNeg, hΔ, ht2⟩; dsimp only [Q, mPlus, Δ, t₂, c] at *
    obtain ⟨_, hnc, hshape⟩ := nonconvex_of_cand_params hd hB1 hB2 hmNeg hΔ ht2
    refine ⟨hnc, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩ <;>
      [rw [hshape, h2, canonNonconvexShape_of_neg_zero h1];
       rw [hshape, canonNonconvexShape_of_neg_pos h1 h2];
       rw [hshape, h1, h2, canonNonconvexShape_of_zero_one];
       rw [hshape, h1, canonNonconvexShape_of_zero_ge_two h2]]
  · intro d hd hB2 ⟨hn1, hn2⟩; by_cases h0 : Θ₁ = 0 ∧ Θ₂ = 0
    · exact h0.1 ▸ h0.2 ▸ convex_jointRange_of_zero θ₁ θ₂
    · refine convex_of_both_dirs_fail (not_and_or.mp h0) hd hB2 fun u hu ⟨a, b, c⟩ ↦ ?_
      rcases hu with rfl | rfl <;> [rcases hn1 with h | h | h; rcases hn2 with h | h | h] <;>
        first | exact h a | linarith | exact c h

/-! ### Section 4: 4D Parabolic Example (`ex:parabolic`) -/

/-- Diagonal matrix $\mathrm{diag}(1, 1, 1, -1)$ for `ex:parabolic`. -/
def exampleParabolicDiag : Matrix.SymmFrobenius (Fin 4) := Matrix.SymmFrobenius.ofIsSymm
  (Matrix.diagonal fun i : Fin 4 ↦ if i.1 < 3 then (1 : ℝ) else -1) (Matrix.isSymm_diagonal _)
/-- Quadratic matrix $\Theta_1 = \frac{1}{\sqrt{2}} \mathrm{diag}(1, 1, 1, -1)$. -/
def exampleParabolicQuad₁ : Matrix.SymmFrobenius (Fin 4) := (1 / Real.sqrt 2) • exampleParabolicDiag
/-- Quadratic matrix $\Theta_2 = \frac{1}{\sqrt{2}} \mathrm{diag}(1, 1, 1, -1)$. -/
def exampleParabolicQuad₂ : Matrix.SymmFrobenius (Fin 4) := (1 / Real.sqrt 2) • exampleParabolicDiag
/-- Linear vector $\theta_1 = \frac{1}{\sqrt{2}} (0, 0, 0, -1)^\top$. -/
def exampleParabolicLin₁ : EuclideanSpace ℝ (Fin 4) :=
  (1 / Real.sqrt 2) • (-EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
/-- Linear vector $\theta_2 = \frac{1}{\sqrt{2}} (0, 0, 0, 1)^\top$. -/
def exampleParabolicLin₂ : EuclideanSpace ℝ (Fin 4) :=
  (1 / Real.sqrt 2) • (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
/-- Normalized candidate direction $d = (\frac{1}{\sqrt{2}}, \frac{1}{\sqrt{2}})$. -/
def exampleParabolicDir : ℝ × ℝ := (1 / Real.sqrt 2, 1 / Real.sqrt 2)

/-- Complete verification of Example `ex:parabolic` in $\mathbb{R}^4$: formulas, `(b1)`–`(b4)`
joint satisfaction, inertia $(m_+, m_-, m_0) = (3, 1, 0)$, canonical parameters $c = 0$,
$t_1 = 0$, $t_2^2 = 1$, $\Delta = -1$, and $F(\mathbb{R}^4) = D(\{y_1 \ge -y_2^2\})$. -/
theorem example_parabolic_4d :
    (∀ x : EuclideanSpace ℝ (Fin 4),
      quadEval exampleParabolicQuad₁ exampleParabolicLin₁ x =
        (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 - x.ofLp 3 ^ 2 - x.ofLp 3) / Real.sqrt 2 ∧
      quadEval exampleParabolicQuad₂ exampleParabolicLin₂ x =
        (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 - x.ofLp 3 ^ 2 + x.ofLp 3) / Real.sqrt 2) ∧
      exampleParabolicDir.1 ^ 2 + exampleParabolicDir.2 ^ 2 = 1 ∧
      commonKernel exampleParabolicQuad₁ exampleParabolicQuad₂ = ⊥ ∧
      CondB1 exampleParabolicQuad₁ exampleParabolicQuad₂ exampleParabolicLin₁ exampleParabolicLin₂ ∧
      CondB2 exampleParabolicQuad₁ exampleParabolicQuad₂ exampleParabolicDir ∧
      CondB3 exampleParabolicQuad₁ exampleParabolicQuad₂ exampleParabolicDir ∧
      CondB4 exampleParabolicQuad₁ exampleParabolicQuad₂
        exampleParabolicLin₁ exampleParabolicLin₂ exampleParabolicDir ∧
      aggQuad exampleParabolicQuad₁ exampleParabolicQuad₂ exampleParabolicDir =
        exampleParabolicDiag ∧
      (quadPosCount exampleParabolicDiag = 3 ∧ quadNegCount exampleParabolicDiag = 1 ∧
        quadZeroCount exampleParabolicDiag = 0) ∧
      canonOffset exampleParabolicQuad₁ exampleParabolicQuad₂
        exampleParabolicLin₁ exampleParabolicLin₂ exampleParabolicDir = (0, 0) ∧
      canonT1 exampleParabolicQuad₁ exampleParabolicQuad₂
        exampleParabolicLin₁ exampleParabolicLin₂ exampleParabolicDir = 0 ∧
      canonT2 exampleParabolicQuad₁ exampleParabolicQuad₂
        exampleParabolicLin₁ exampleParabolicLin₂ exampleParabolicDir ^ 2 = 1 ∧
      canonDelta exampleParabolicQuad₁ exampleParabolicQuad₂
        exampleParabolicLin₁ exampleParabolicLin₂ exampleParabolicDir = -1 ∧
      jointRange exampleParabolicQuad₁ exampleParabolicQuad₂
        exampleParabolicLin₁ exampleParabolicLin₂ =
        canonTransform exampleParabolicDir (0, 0) '' parabolicExterior (-1) ∧
      ¬ Convex ℝ (jointRange exampleParabolicQuad₁ exampleParabolicQuad₂
        exampleParabolicLin₁ exampleParabolicLin₂) := by
  let V := EuclideanSpace ℝ (Fin 4); let D := exampleParabolicDiag; let s := 1 / Real.sqrt 2
  let Q₁ := exampleParabolicQuad₁; let Q₂ := exampleParabolicQuad₂
  let θ₁ := exampleParabolicLin₁; let θ₂ := exampleParabolicLin₂; let d := exampleParabolicDir
  have hB2 : CondB2 Q₁ Q₂ d := rfl
  have hs2sq : (1 / Real.sqrt 2) ^ 2 + (1 / Real.sqrt 2) ^ 2 = 1 := by simp; norm_num
  have hT (x : V) i : (D.toMatrix *ᵥ x.ofLp) i = (if i.1 < 3 then (1 : ℝ) else -1) * x.ofLp i :=
    Matrix.mulVec_diagonal _ x.ofLp i
  have hquad (x : V) : quadHomogEval D x =
      x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 - x.ofLp 3 ^ 2 := by
    simp [quadHomogEval_def, PiLp.inner_apply, RCLike.inner_apply, hT, Fin.sum_univ_four]; ring
  have hs3 (u : V) : inner ℝ (EuclideanSpace.single (3 : Fin 4) 1) u = u.ofLp 3 := by
    simp [PiLp.inner_apply, RCLike.inner_apply]
  have hlin (u : V) : inner ℝ θ₁ u = -s * u.ofLp 3 ∧ inner ℝ θ₂ u = s * u.ofLp 3 := by
    simp [θ₁, θ₂, exampleParabolicLin₁, exampleParabolicLin₂, s, inner_smul_left, hs3]
  have hagg : aggQuad Q₁ Q₂ d = D := by simp only [aggQuad_def, D, Q₁, Q₂, exampleParabolicQuad₁,
    exampleParabolicQuad₂, d, exampleParabolicDir, smul_smul, ← add_smul, ← sq, hs2sq, one_smul]
  have hker : commonKernel Q₁ Q₂ = ⊥ := eq_bot_iff.mpr fun x hx ↦ by
    rw [commonKernel_eq_ker_aggQuad hs2sq hB2, hagg, LinearMap.mem_ker] at hx; ext i
    have hi : (D.toMatrix *ᵥ x.ofLp) i = 0 := congrFun (congrArg WithLp.ofLp hx) i
    rw [hT] at hi; fin_cases i <;> simp_all
  have hB1 : CondB1 Q₁ Q₂ θ₁ θ₂ := fun x hx ↦ by rw [hker, Submodule.mem_bot] at hx; simp [hx]
  have hB3 : CondB3 Q₁ Q₂ d := ⟨EuclideanSpace.single 3 1, by
    change (quadHomogEval (s • D) _, quadHomogEval (s • D) _) = _
    rw [quadHomogEval_smul_mat', hquad]; ext <;> simp [d, exampleParabolicDir, s]⟩
  have hB4 : CondB4 Q₁ Q₂ θ₁ θ₂ d := fun u hu heq ↦ by
    have hsq : quadHomogEval D u = -1 := mul_left_cancel₀ (by positivity : s ≠ 0) (by
      simpa [Q₁, exampleParabolicQuad₁, d, exampleParabolicDir, s, quadHomogEval_smul_mat']
        using congrArg Prod.fst hu)
    rw [(hlin u).1, (hlin u).2] at heq; dsimp [d, exampleParabolicDir, s] at heq
    nlinarith [hquad u, show u.ofLp 3 = 0 by nlinarith [hs2sq],
      sq_nonneg (u.ofLp 0), sq_nonneg (u.ofLp 1), sq_nonneg (u.ofLp 2)]
  have hzero_cnt : quadZeroCount D = 0 := by
    rw [← hagg, (activeQuad_inertia_eq hs2sq hB2).2.2, hker, finrank_bot]
  have hmNeg : quadNegCount D = 1 := hagg ▸ mMinus_eq_one_of_condB2_B4 hs2sq hB2 hB3 hB4
  have hmPos : quadPosCount D = 3 := by have := quadPosCount_add_neg_add_zero D; omega
  have hoffset : canonOffset Q₁ Q₂ θ₁ θ₂ d = (0, 0) := by simp [canonOffset, negCoord,
    canonAlpha, show d.1 • θ₁ + d.2 • θ₂ = 0 by
      ext j; simp [d, exampleParabolicDir, θ₁, θ₂, exampleParabolicLin₁, exampleParabolicLin₂]]
  have hβ_vec : d.1 • θ₂ - d.2 • θ₁ = EuclideanSpace.single (3 : Fin 4) (1 : ℝ) := by
    ext i; simp only [d, exampleParabolicDir, θ₁, θ₂, exampleParabolicLin₁, exampleParabolicLin₂,
      PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul]
    linear_combination (EuclideanSpace.single (3 : Fin 4) (1 : ℝ)).ofLp i * hs2sq
  have heig_z (i j : Fin 4) (h : (if j.1 < 3 then (1 : ℝ) else -1) ≠ spectralEigenvalue D i) :
      (spectralBasis D i).ofLp j = 0 := by_contra fun hx ↦ h <| mul_right_cancel₀ hx (by
    simpa [hT] using congrFun (toEuclideanLin_spectralBasis_mulVec D i) j)
  have hpos_vec : posLinearVec Q₁ Q₂ θ₁ θ₂ d = 0 := by
    ext k; have hk : k.1 < quadPosCount D := by simpa [hagg] using k.2
    simp [posLinearVec, canonBeta, hagg, hβ_vec, diagCongruenceEquiv_single, hs3, heig_z ⟨k.1,
      by omega⟩ 3 (by simp; linarith [(spectralEigenvalue_spec D ⟨k.1, by omega⟩).1 hk])]
  have hβ3_sq : (canonBeta Q₁ Q₂ θ₁ θ₂ d 3) ^ 2 = 1 := by
    have hz j (hj : j.1 < 3) : (diagCongruenceEquiv D (EuclideanSpace.single 3 1)).ofLp j = 0 := by
      simp [diagCongruenceEquiv_single, heig_z 3 j (by
        simp [hj]; linarith [(spectralEigenvalue_spec D 3).2.1 (by simp [hmPos]) (by omega)])]
    have hq := quadHomogEval_diagCongruenceEquiv_one D hmNeg (by omega) (EuclideanSpace.single 3 1)
    rw [hquad, hz 0 (by decide), hz 1 (by decide), hz 2 (by decide)] at hq
    simpa [canonBeta, hagg, hβ_vec, hs3, canonQuadForm, hmPos, ltIdx] using congrArg (-·) hq
  have hΔ : canonDelta Q₁ Q₂ θ₁ θ₂ d = -1 := by
    have hl : quadPosCount (aggQuad Q₁ Q₂ d) < 4 := by rw [hagg, hmPos]; decide
    simp [canonDelta, hpos_vec, negCoord, hl, hβ3_sq,
      show (⟨quadPosCount (aggQuad Q₁ Q₂ d), hl⟩ : Fin 4) = 3 from Fin.ext (by simp [hagg, hmPos])]
  have ht1 := canonT1_eq_zero_of_delta_neg Q₁ Q₂ θ₁ θ₂ d (by linarith)
  have ht2_sq : canonT2 Q₁ Q₂ θ₁ θ₂ d ^ 2 = 1 := by
    have h := canonDelta_eq_t1_sq_sub_t2_sq Q₁ Q₂ θ₁ θ₂ d; rw [hΔ, ht1] at h; linarith
  obtain ⟨_, hshape⟩ := jointRange_eq_canonTransform_shape hs2sq hB1 hB2 hB3 hB4
  rw [hoffset, hΔ, show quadPosCount (aggQuad Q₁ Q₂ d) = 3 by rw [hagg, hmPos]] at hshape
  have hnc := hshape ▸ @not_convex_canonTransform_image (-1) 3 (Or.inl (by norm_num)) _ _ hs2sq
  rw [canonNonconvexShape_of_neg_pos (by norm_num) (by decide)] at hshape
  refine ⟨fun x ↦ ⟨?_, ?_⟩, hs2sq, hker, hB1, hB2, hB3, hB4, hagg, ⟨hmPos, hmNeg, hzero_cnt⟩,
    hoffset, ht1, ht2_sq, hΔ, hshape, hnc⟩ <;> [change quadHomogEval (s • D) x + inner ℝ θ₁ x = _;
    change quadHomogEval (s • D) x + inner ℝ θ₂ x = _] <;>
    (simp only [quadHomogEval_smul_mat', hquad, (hlin x).1, (hlin x).2, s]; ring)

end
end
end Papers.arxiv_2608_03318
