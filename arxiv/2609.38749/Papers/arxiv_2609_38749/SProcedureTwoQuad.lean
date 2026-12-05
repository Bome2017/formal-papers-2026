module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Foucart, Jingchun Shao, "Worst-Case
   Completion of Tensors with Approximately Few ANOVA Terms", arXiv:2609.38749,
   https://arxiv.org/abs/2609.38749. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef

import PaperLib.Optimization.Conic.Duality
import PaperLib.Optimization.Conic.SemidefiniteCone
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Topology.Sequences

/-!
# Exact Two-Constraint Homogeneous PSD S-Procedure for Real Inner Product Spaces

This module proves the exact Polyak two-constraint homogeneous S-procedure for squared norms of
linear maps on **arbitrary** real inner product spaces (without `[FiniteDimensional]` or
`[CompleteSpace]` assumptions on the ambient spaces), entirely under standard Lean axioms.

The proof proceeds in three stages:
1. **Finite-dimensional PSD matrix S-procedure**: via a minimal-rank spectral perturbation
   argument (establishing the Pataki rank-one SDP relaxation bound) combined with Hahn–Banach
   separation in $\mathbb{R}^3$.
2. **Finite-dimensional inner product spaces**: quotienting out $\ker L_1 \cap \ker L_2$ via an
   orthonormal basis of its orthogonal complement so $Q_1 + Q_2 \succ 0$.
3. **Arbitrary real inner product spaces**: lifting from finite-dimensional spans via compactness
   of $\{(a, b) : a \ge 0, b \ge 0, a + b \le M\}$.

## Main declarations

- `Papers.«arxiv-2609.38749».exists_sProcedure_two_matrix`,
  `Papers.«arxiv-2609.38749».exists_sProcedure_two_matrix_loewner`: finite-dimensional PSD matrix
  two-constraint S-procedure when `(Q₁ + Q₂).PosDef`.
- `Papers.«arxiv-2609.38749».exists_sProcedure_two_sq_norm`: exact two-constraint S-procedure for
  linear maps `L₀, L₁, L₂` on an arbitrary real inner product space `E`.
- `Papers.«arxiv-2609.38749».isLeast_sProcedure_two_sq_norm`,
  `Papers.«arxiv-2609.38749».sSup_sq_norm_eq_sInf_sProcedure_two`,
  `Papers.«arxiv-2609.38749».bddAbove_sq_norm_iff_sProcedure_two_nonempty`: minimax attainment and
  strong duality equality `sSup = sInf`.
- `Papers.«arxiv-2609.38749».exists_sProcedure_two_sq_norm_prod`,
  `Papers.«arxiv-2609.38749».isLeast_sProcedure_two_sq_norm_prod`,
  `Papers.«arxiv-2609.38749».sSup_sq_norm_prod_eq_sInf_sProcedure_two`: product-space
  specialization for fixed linear recovery error `(GWCE-lin)`.
- `Papers.«arxiv-2609.38749».exists_sProcedure_two_sq_norm_comp`,
  `Papers.«arxiv-2609.38749».isLeast_sProcedure_two_sq_norm_comp`,
  `Papers.«arxiv-2609.38749».sSup_sq_norm_comp_eq_sInf_sProcedure_two`,
  `Papers.«arxiv-2609.38749».forall_sq_norm_comp_le_iff_adjoint`: single-space specialization for
  minimized global worst-case error `(NoisyMGWCEGamma)` / `(MinGWCEasSDP)`.

## Source correspondence

Corresponds to `OR_ANOVA.tex` (`arXiv:2609.38749`), Section 4.1:
- Equation `\eqref{GWCE-lin}` (L1353–1382): `sSup_sq_norm_prod_eq_sInf_sProcedure_two`.
- Equations `\eqref{NoisyMGWCEGamma}` and `\eqref{MinGWCEasSDP}` (L1415–1435):
  `isLeast_sProcedure_two_sq_norm_comp`, `sSup_sq_norm_comp_eq_sInf_sProcedure_two`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_38749

open Matrix Filter Topology
open scoped MatrixOrder InnerProductSpace

/-! ### Elementary 2x2 Quadratic Form Lemmas -/

private lemma quad2_nonneg_iff {a b d : ℝ} :
    (0 ≤ a ∧ 0 ≤ d ∧ b ^ 2 ≤ a * d) ↔ ∀ u v : ℝ, 0 ≤ a * u ^ 2 + 2 * b * u * v + d * v ^ 2 := by
  refine ⟨fun ⟨ha, hd, hbd⟩ u v ↦ ?_, fun h ↦ ?_⟩
  · by_cases ha0 : a = 0
    · have hb0 : b = 0 := by nlinarith [sq_nonneg b]
      rw [ha0, hb0]; nlinarith [sq_nonneg v]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hsq : 0 ≤ (a * u + b * v) ^ 2 + (a * d - b ^ 2) * v ^ 2 :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hbd) (sq_nonneg _))
      have hid : a * (a * u ^ 2 + 2 * b * u * v + d * v ^ 2) =
          (a * u + b * v) ^ 2 + (a * d - b ^ 2) * v ^ 2 := by ring
      nlinarith
  · have ha : 0 ≤ a := by simpa using h 1 0
    have hd : 0 ≤ d := by simpa using h 0 1
    refine ⟨ha, hd, ?_⟩
    by_cases ha0 : a = 0
    · have hb0 : b = 0 := by
        by_contra hb
        have h1 := h (-(d + 1) / (2 * b)) 1
        rw [ha0] at h1
        have h2 : 2 * b * (-(d + 1) / (2 * b)) * 1 = -(d + 1) := by field_simp
        linarith
      rw [hb0, ha0]; simp
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      have hba := h b (-a)
      have hid : a * b ^ 2 + 2 * b * b * (-a) + d * (-a) ^ 2 = a * (a * d - b ^ 2) := by ring
      rw [hid] at hba; nlinarith

private lemma quad2_convex {a₀ b₀ d₀ a₁ b₁ d₁ s : ℝ} (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1)
    (h₀ : 0 ≤ a₀ ∧ 0 ≤ d₀ ∧ b₀ ^ 2 ≤ a₀ * d₀)
    (h₁ : 0 ≤ a₁ ∧ 0 ≤ d₁ ∧ b₁ ^ 2 ≤ a₁ * d₁) :
    0 ≤ (1 - s) * a₀ + s * a₁ ∧ 0 ≤ (1 - s) * d₀ + s * d₁ ∧
      ((1 - s) * b₀ + s * b₁) ^ 2 ≤ ((1 - s) * a₀ + s * a₁) * ((1 - s) * d₀ + s * d₁) := by
  rw [quad2_nonneg_iff] at h₀ h₁ ⊢
  intro u v
  have hcomb :
      ((1 - s) * a₀ + s * a₁) * u ^ 2 + 2 * ((1 - s) * b₀ + s * b₁) * u * v +
          ((1 - s) * d₀ + s * d₁) * v ^ 2 =
        (1 - s) * (a₀ * u ^ 2 + 2 * b₀ * u * v + d₀ * v ^ 2) +
          s * (a₁ * u ^ 2 + 2 * b₁ * u * v + d₁ * v ^ 2) := by ring
  rw [hcomb]
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr hs₁) (h₀ u v)) (mul_nonneg hs₀ (h₁ u v))

/-! ### Spectral Trace Formula and Pataki Rank-1 SDP Relaxation Bound -/

section MatrixSProcedure

private lemma continuous_trace_mul {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) :
    Continuous fun Y : Matrix.SymmFrobenius (Fin d) ↦ (Q * Y.toMatrix).trace :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun Y : Matrix.SymmFrobenius (Fin d) ↦ (Q * Y.toMatrix).trace
       map_add' := fun X Y ↦ by
         rw [Matrix.SymmFrobenius.toMatrix.map_add, Matrix.mul_add, Matrix.trace_add]
       map_smul' := fun r X ↦ by
         simp [Matrix.trace_smul] } : Matrix.SymmFrobenius (Fin d) →ₗ[ℝ] ℝ)

private lemma vecMulVec_mulVec_real {d : ℕ} (u v w : Fin d → ℝ) :
    Matrix.vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]

private lemma trace_vecMulVec_self {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) :
    (Q * Matrix.vecMulVec v v).trace = v ⬝ᵥ Q *ᵥ v := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_mul_eq_sum_eigenvalues {d : ℕ} (Q : Matrix (Fin d) (Fin d) ℝ)
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.IsHermitian) :
    (Q * A).trace =
      ∑ i : Fin d, hA.eigenvalues i *
        ((hA.eigenvectorBasis i).ofLp ⬝ᵥ Q *ᵥ (hA.eigenvectorBasis i).ofLp) := by
  let U : Matrix (Fin d) (Fin d) ℝ := (hA.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  have hspec : A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
    simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial, Function.comp_def] using hA.spectral_theorem
  calc (Q * A).trace
    _ = (Q * (U * Matrix.diagonal hA.eigenvalues * Uᵀ)).trace := by conv_lhs => rw [hspec]
    _ = ((Uᵀ * Q * U) * Matrix.diagonal hA.eigenvalues).trace := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle,
          Matrix.mul_assoc Uᵀ Q U, Matrix.mul_assoc]
    _ = ∑ i : Fin d, (Uᵀ * Q * U) i i * hA.eigenvalues i := by
        simp [Matrix.trace, Matrix.mul_apply, Matrix.diagonal_apply]
    _ = ∑ i : Fin d, hA.eigenvalues i *
          ((hA.eigenvectorBasis i).ofLp ⬝ᵥ Q *ᵥ (hA.eigenvectorBasis i).ofLp) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [mul_comm]; congr 1
        simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← hA.eigenvectorUnitary_apply j i, ← hA.eigenvectorUnitary_apply k i]; ring

private lemma quad_eq_sum_eigenvalues {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (x : Fin d → ℝ) :
    x ⬝ᵥ A *ᵥ x =
      ∑ i : Fin d, hA.eigenvalues i * ((hA.eigenvectorBasis i).ofLp ⬝ᵥ x) ^ 2 := by
  calc x ⬝ᵥ A *ᵥ x
    _ = (A * Matrix.vecMulVec x x).trace := (trace_vecMulVec_self A x).symm
    _ = (Matrix.vecMulVec x x * A).trace := Matrix.trace_mul_comm A _
    _ = ∑ i : Fin d, hA.eigenvalues i * ((hA.eigenvectorBasis i).ofLp ⬝ᵥ x) ^ 2 := by
        rw [trace_mul_eq_sum_eigenvalues _ hA]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [vecMulVec_mulVec_real, dotProduct_smul, smul_eq_mul,
          dotProduct_comm x ((hA.eigenvectorBasis i).ofLp), sq]

private lemma symm_posSemidef_of_dotProduct_nonneg {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (h : ∀ x : Fin d → ℝ, 0 ≤ x ⬝ᵥ A *ᵥ x) : A.PosSemidef :=
  Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hA fun x ↦ by simpa [star_trivial] using h x

private lemma rank_add_finrank_ker_mulVecLin {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    A.rank + Module.finrank ℝ (LinearMap.ker A.mulVecLin) = d := by
  have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Matrix.range_mulVecLin, ← Matrix.rank_eq_finrank_span_cols,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h1
  exact h1

private lemma exists_coercive_psd_bound {d : ℕ} {Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hQ₁₂ : (Q₁ + Q₂).PosDef) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ X : Matrix.SymmFrobenius (Fin d), X ∈ ProperCone.psdCone (Fin d) →
        δ * ‖X‖ ≤ (Q₁ * X.toMatrix).trace + (Q₂ * X.toMatrix).trace := by
  let Q₁₂s : Matrix.SymmFrobenius (Fin d) :=
    Matrix.SymmFrobenius.ofIsSymm (Q₁ + Q₂) (Matrix.isHermitian_iff_isSymm.mp hQ₁₂.isHermitian)
  have hint :
      (ContinuousLinearMap.id ℝ (Matrix.SymmFrobenius (Fin d))).adjoint Q₁₂s ∈
        interior (ProperCone.innerDual (ProperCone.psdCone (Fin d) :
          Set (Matrix.SymmFrobenius (Fin d))) : Set (Matrix.SymmFrobenius (Fin d))) := by
    rw [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply,
      ProperCone.innerDual_psdCone, ProperCone.mem_interior_psdCone_iff]
    simpa [Q₁₂s] using hQ₁₂
  obtain ⟨δ, hδ, hbound⟩ :=
    ProperCone.exists_pos_mul_norm_le_inner_of_adjoint_mem_interior hint
  refine ⟨δ, hδ, fun X hX ↦ ?_⟩
  have hle := hbound X hX
  rwa [ContinuousLinearMap.id_apply, Matrix.SymmFrobenius.inner_eq_trace_mul,
    Matrix.SymmFrobenius.toMatrix_ofIsSymm, Matrix.trace_mul_comm, Matrix.add_mul,
    Matrix.trace_add] at hle

private lemma eq_zero_of_forall_add_sub_nonneg {a b : ℝ}
    (h : ∀ t : ℝ, 0 < t → 0 ≤ a + t * b ∧ 0 ≤ a - t * b) : b = 0 := by
  by_contra hb
  let t := (|a| + 1) / |b|
  obtain ⟨hp, hn⟩ := h t (by positivity)
  rcases lt_or_gt_of_ne hb with hlt | hgt
  · have heq : t * b = -(|a| + 1) := by dsimp [t]; rw [abs_of_neg hlt]; field_simp
    linarith [abs_nonneg a, le_abs_self a]
  · have heq : t * b = |a| + 1 := by dsimp [t]; rw [abs_of_pos hgt]; field_simp
    linarith [abs_nonneg a, le_abs_self a]

private lemma pataki_rank_drop {d : ℕ} {Q₀ Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    {S : Set (Matrix.SymmFrobenius (Fin d))}
    (hS_def : ∀ Y : Matrix.SymmFrobenius (Fin d), Y ∈ S ↔
      Y ∈ ProperCone.psdCone (Fin d) ∧
        (Q₁ * Y.toMatrix).trace ≤ 1 ∧ (Q₂ * Y.toMatrix).trace ≤ 1)
    {Xstar : Matrix.SymmFrobenius (Fin d)} (hXstar_S : Xstar ∈ S)
    (hXstar_max : ∀ Y ∈ S, (Q₀ * Y.toMatrix).trace ≤ (Q₀ * Xstar.toMatrix).trace)
    (hr_ge : 2 ≤ Xstar.toMatrix.rank) :
    ∃ X₁ ∈ S, (Q₀ * Xstar.toMatrix).trace ≤ (Q₀ * X₁.toMatrix).trace ∧
      X₁.toMatrix.rank < Xstar.toMatrix.rank := by
  let A := Xstar.toMatrix
  have hA_psd : A.PosSemidef := (hS_def Xstar).mp hXstar_S |>.1
  have hA : A.IsHermitian := Xstar.isHermitian_toMatrix
  let lam := hA.eigenvalues; let b := hA.eigenvectorBasis
  have hcard : 1 < Fintype.card {i : Fin d // lam i ≠ 0} := by
    rw [← hA.rank_eq_card_non_zero_eigs]; exact Nat.lt_of_lt_of_le Nat.one_lt_two hr_ge
  have : Nontrivial {i : Fin d // lam i ≠ 0} := Fintype.one_lt_card_iff_nontrivial.mp hcard
  obtain ⟨⟨i₀, hi₀_ne⟩, ⟨i₁, hi₁_ne⟩, hne_sub⟩ := exists_pair_ne {i : Fin d // lam i ≠ 0}
  have hi_ne : i₀ ≠ i₁ := fun h ↦ hne_sub (Subtype.ext h)
  have hlam₀_pos : 0 < lam i₀ := lt_of_le_of_ne (hA_psd.eigenvalues_nonneg i₀) hi₀_ne.symm
  have hlam₁_pos : 0 < lam i₁ := lt_of_le_of_ne (hA_psd.eigenvalues_nonneg i₁) hi₁_ne.symm
  let v₀ : Fin d → ℝ := (b i₀).ofLp; let v₁ : Fin d → ℝ := (b i₁).ofLp
  have hv₀₀ : v₀ ⬝ᵥ v₀ = 1 := by
    have h := b.inner_eq_one i₀
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hv₁₁ : v₁ ⬝ᵥ v₁ = 1 := by
    have h := b.inner_eq_one i₁
    rwa [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
  have hv₀₁ : v₀ ⬝ᵥ v₁ = 0 := by
    simpa [v₀, v₁, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm] using
      b.inner_eq_zero hi_ne
  have hv₁₀ : v₁ ⬝ᵥ v₀ = 0 := by rw [dotProduct_comm, hv₀₁]
  let Hmat : (Fin 3 → ℝ) → Matrix (Fin d) (Fin d) ℝ := fun c ↦
    c 0 • Matrix.vecMulVec v₀ v₀ + c 1 • Matrix.vecMulVec v₁ v₁ +
      c 2 • (Matrix.vecMulVec v₀ v₁ + Matrix.vecMulVec v₁ v₀)
  have hH_neg (c : Fin 3 → ℝ) : Hmat (-c) = -Hmat c := by ext i j; simp [Hmat]; ring
  have hH_symm (c : Fin 3 → ℝ) : (Hmat c).IsSymm := by
    have hs (u v : Fin d → ℝ) : (Matrix.vecMulVec u v + Matrix.vecMulVec v u).IsSymm := by
      ext i j; simp [Matrix.vecMulVec_apply, add_comm, mul_comm]
    have hs₀ (u : Fin d → ℝ) : (Matrix.vecMulVec u u).IsSymm := by
      ext i j; simp [Matrix.vecMulVec_apply, mul_comm]
    exact (((hs₀ v₀).smul _).add ((hs₀ v₁).smul _)).add ((hs v₀ v₁).smul _)
  let Hs (c : Fin 3 → ℝ) : Matrix.SymmFrobenius (Fin d) :=
    Matrix.SymmFrobenius.ofIsSymm (Hmat c) (hH_symm c)
  have hH_mulVec (c : Fin 3 → ℝ) (w : Fin d → ℝ) :
      Hmat c *ᵥ w =
        (c 0 * (v₀ ⬝ᵥ w) + c 2 * (v₁ ⬝ᵥ w)) • v₀ +
          (c 2 * (v₀ ⬝ᵥ w) + c 1 * (v₁ ⬝ᵥ w)) • v₁ := by
    dsimp [Hmat]; simp only [Matrix.add_mulVec, Matrix.smul_mulVec, vecMulVec_mulVec_real]; module
  let Φ : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun c ↦ ![(Q₁ * Hmat c).trace, (Q₂ * Hmat c).trace]
      map_add' := fun c c' ↦ by
        have hadd : Hmat (c + c') = Hmat c + Hmat c' := by ext i j; simp [Hmat]; ring
        ext k; fin_cases k <;> simp [hadd, Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun r c ↦ by
        have hsm : Hmat (r • c) = r • Hmat c := by ext i j; simp [Hmat]; ring
        ext k; fin_cases k <;> simp [hsm, Matrix.trace_smul] }
  have hnot_inj : ¬ Function.Injective Φ := fun hinj ↦ by
    have hle := LinearMap.finrank_le_finrank_of_injective hinj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega
  rw [injective_iff_map_eq_zero] at hnot_inj; push Not at hnot_inj
  obtain ⟨c₀, hc₀_ker, hc₀_ne⟩ := hnot_inj
  let P2 (c : Fin 3 → ℝ) (t : ℝ) : Prop :=
    0 ≤ lam i₀ + t * c 0 ∧ 0 ≤ lam i₁ + t * c 1 ∧
      (t * c 2) ^ 2 ≤ (lam i₀ + t * c 0) * (lam i₁ + t * c 1)
  have hpsd_of_P2 {c : Fin 3 → ℝ} {t : ℝ} (ht : P2 c t) : (A + t • Hmat c).PosSemidef := by
    refine symm_posSemidef_of_dotProduct_nonneg (hA.add ((hH_symm c).smul t)) fun x ↦ ?_
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      quad_eq_sum_eigenvalues hA x,
      ← Finset.add_sum_erase Finset.univ (fun i ↦ lam i * ((b i).ofLp ⬝ᵥ x) ^ 2)
        (Finset.mem_univ i₀),
      ← Finset.add_sum_erase (Finset.univ.erase i₀)
        (fun i ↦ lam i * ((b i).ofLp ⬝ᵥ x) ^ 2)
        (Finset.mem_erase.mpr ⟨hi_ne.symm, Finset.mem_univ i₁⟩)]
    have hxHx : x ⬝ᵥ Hmat c *ᵥ x =
        c 0 * (v₀ ⬝ᵥ x) ^ 2 + 2 * c 2 * (v₀ ⬝ᵥ x) * (v₁ ⬝ᵥ x) + c 1 * (v₁ ⬝ᵥ x) ^ 2 := by
      rw [hH_mulVec, dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
        dotProduct_comm x v₀, dotProduct_comm x v₁]; ring
    have heq : (lam i₀ * (v₀ ⬝ᵥ x) ^ 2 + (lam i₁ * (v₁ ⬝ᵥ x) ^ 2 +
        ∑ j ∈ (Finset.univ.erase i₀).erase i₁, lam j * ((b j).ofLp ⬝ᵥ x) ^ 2)) +
          t * (x ⬝ᵥ Hmat c *ᵥ x) =
        ((lam i₀ + t * c 0) * (v₀ ⬝ᵥ x) ^ 2 + 2 * (t * c 2) * (v₀ ⬝ᵥ x) * (v₁ ⬝ᵥ x) +
          (lam i₁ + t * c 1) * (v₁ ⬝ᵥ x) ^ 2) +
          ∑ j ∈ (Finset.univ.erase i₀).erase i₁, lam j * ((b j).ofLp ⬝ᵥ x) ^ 2 := by
      rw [hxHx]; ring
    change 0 ≤ (lam i₀ * (v₀ ⬝ᵥ x) ^ 2 + (lam i₁ * (v₁ ⬝ᵥ x) ^ 2 +
      ∑ j ∈ (Finset.univ.erase i₀).erase i₁, lam j * ((b j).ofLp ⬝ᵥ x) ^ 2)) +
      t * (x ⬝ᵥ Hmat c *ᵥ x)
    rw [heq]
    exact add_nonneg (quad2_nonneg_iff.mp ht (v₀ ⬝ᵥ x) (v₁ ⬝ᵥ x))
      (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hA_psd.eigenvalues_nonneg j) (sq_nonneg _))
  have hmem_of_P2 {c : Fin 3 → ℝ} {t : ℝ} (ht1 : (Q₁ * Hmat c).trace = 0)
      (ht2 : (Q₂ * Hmat c).trace = 0) (hp : P2 c t) : Xstar + t • Hs c ∈ S := by
    rw [hS_def]; have h12 := (hS_def Xstar).mp hXstar_S |>.2
    exact ⟨by simpa [Hs] using hpsd_of_P2 hp,
      by simp [Hs, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, ht1, h12.1],
      by simp [Hs, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul, ht2, h12.2]⟩
  have hfail_either (c : Fin 3 → ℝ) (hc : c ≠ 0) :
      (∃ T : ℝ, 0 < T ∧ ¬ P2 c T) ∨ (∃ T : ℝ, 0 < T ∧ ¬ P2 (-c) T) := by
    by_contra hboth; push Not at hboth
    have h0 : c 0 = 0 := eq_zero_of_forall_add_sub_nonneg fun t ht ↦
      ⟨(hboth.1 t ht).1, by simpa [P2, sub_eq_add_neg] using (hboth.2 t ht).1⟩
    have h1 : c 1 = 0 := eq_zero_of_forall_add_sub_nonneg fun t ht ↦
      ⟨(hboth.1 t ht).2.1, by simpa [P2, sub_eq_add_neg] using (hboth.2 t ht).2.1⟩
    have h2 : c 2 = 0 := by
      by_contra hc2
      let T := (√(lam i₀ * lam i₁) + 1) / |c 2|
      have hbd := (hboth.1 T (by positivity)).2.2
      simp only [h0, h1, mul_zero, add_zero] at hbd
      have hsq_eq : (T * c 2) ^ 2 = (√(lam i₀ * lam i₁) + 1) ^ 2 := by
        dsimp [T]; rw [mul_pow, div_pow, ← sq_abs (c 2)]; field_simp [abs_ne_zero.mpr hc2]
      have hsq_lt : lam i₀ * lam i₁ < (√(lam i₀ * lam i₁) + 1) ^ 2 := by
        have hnn := Real.sqrt_nonneg (lam i₀ * lam i₁)
        nlinarith [Real.mul_self_sqrt (mul_nonneg hlam₀_pos.le hlam₁_pos.le)]
      linarith
    exact hc (by ext k; fin_cases k <;> assumption)
  have hc₀_tr₁ : (Q₁ * Hmat c₀).trace = 0 := congrFun hc₀_ker 0
  have hc₀_tr₂ : (Q₂ * Hmat c₀).trace = 0 := congrFun hc₀_ker 1
  obtain ⟨c₁, htr₁', htr₂', hc₁_ne, htr₀'⟩ :
      ∃ c₁ : Fin 3 → ℝ, (Q₁ * Hmat c₁).trace = 0 ∧ (Q₂ * Hmat c₁).trace = 0 ∧
        c₁ ≠ 0 ∧ 0 ≤ (Q₀ * Hmat c₁).trace := by
    by_cases hneg_tr : 0 ≤ (Q₀ * Hmat c₀).trace
    · exact ⟨c₀, hc₀_tr₁, hc₀_tr₂, hc₀_ne, hneg_tr⟩
    · refine ⟨-c₀, ?_, ?_, neg_ne_zero.mpr hc₀_ne, ?_⟩
      · rw [hH_neg, Matrix.mul_neg, Matrix.trace_neg, hc₀_tr₁, neg_zero]
      · rw [hH_neg, Matrix.mul_neg, Matrix.trace_neg, hc₀_tr₂, neg_zero]
      · rw [hH_neg, Matrix.mul_neg, Matrix.trace_neg]; linarith
  obtain ⟨c, htr₁, htr₂, htr₀, T, hT_pos, hT_fail⟩ :
      ∃ c : Fin 3 → ℝ, (Q₁ * Hmat c).trace = 0 ∧ (Q₂ * Hmat c).trace = 0 ∧
        0 ≤ (Q₀ * Hmat c).trace ∧ ∃ T : ℝ, 0 < T ∧ ¬ P2 c T := by
    by_cases hall_P2 : ∀ T : ℝ, 0 < T → P2 c₁ T
    · have htr0_eq : (Q₀ * Hmat c₁).trace = 0 := by
        refine le_antisymm ?_ htr₀'
        have hmax := hXstar_max _ (hmem_of_P2 htr₁' htr₂' (hall_P2 1 zero_lt_one))
        have hobj : (Q₀ * (Xstar + (1 : ℝ) • Hs c₁).toMatrix).trace =
            (Q₀ * Xstar.toMatrix).trace + (Q₀ * Hmat c₁).trace := by
          simp [Hs, Matrix.mul_add, Matrix.trace_add]
        linarith
      rcases hfail_either c₁ hc₁_ne with hpos | hneg
      · exact ⟨c₁, htr₁', htr₂', htr₀', hpos⟩
      · refine ⟨-c₁, ?_, ?_, ?_, hneg⟩
        · rw [hH_neg, Matrix.mul_neg, Matrix.trace_neg, htr₁', neg_zero]
        · rw [hH_neg, Matrix.mul_neg, Matrix.trace_neg, htr₂', neg_zero]
        · rw [hH_neg, Matrix.mul_neg, Matrix.trace_neg, htr0_eq, neg_zero]
    · push Not at hall_P2; exact ⟨c₁, htr₁', htr₂', htr₀', hall_P2⟩
  let J : Set ℝ := {t : ℝ | 0 ≤ t ∧ P2 c t}
  have h0_J : (0 : ℝ) ∈ J :=
    ⟨le_rfl, by dsimp [P2]; simp [hlam₀_pos.le, hlam₁_pos.le, mul_nonneg]⟩
  have hJ_bdd : BddAbove J := ⟨T, fun t ⟨ht0, htP⟩ ↦ by
    by_contra hgtT; push Not at hgtT
    have hconv := quad2_convex (div_nonneg hT_pos.le ht0)
      ((div_le_one (hT_pos.trans hgtT)).mpr hgtT.le) h0_J.2 htP
    have hne : t ≠ 0 := (hT_pos.trans hgtT).ne'
    have h1 : (1 - T / t) * (lam i₀ + 0 * c 0) + (T / t) * (lam i₀ + t * c 0) =
        lam i₀ + T * c 0 := by field_simp; ring
    have h2 : (1 - T / t) * (lam i₁ + 0 * c 1) + (T / t) * (lam i₁ + t * c 1) =
        lam i₁ + T * c 1 := by field_simp; ring
    have h3 : (1 - T / t) * (0 * c 2) + (T / t) * (t * c 2) = T * c 2 := by
      rw [zero_mul, mul_zero, zero_add]; field_simp
    rw [h1, h2, h3] at hconv; exact hT_fail hconv⟩
  have ha_c : Continuous fun t : ℝ ↦ lam i₀ + t * c 0 :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hd_c : Continuous fun t : ℝ ↦ lam i₁ + t * c 1 :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hb_c : Continuous fun t : ℝ ↦ (t * c 2) ^ 2 :=
    (continuous_id.mul continuous_const).pow 2
  have hJ_closed : IsClosed J :=
    isClosed_Ici.inter ((isClosed_le continuous_const ha_c).inter
      ((isClosed_le continuous_const hd_c).inter (isClosed_le hb_c (ha_c.mul hd_c))))
  let t₀ := sSup J
  have ht₀_mem : t₀ ∈ J := hJ_closed.csSup_mem ⟨0, h0_J⟩ hJ_bdd
  have ht₀_eq : (t₀ * c 2) ^ 2 = (lam i₀ + t₀ * c 0) * (lam i₁ + t₀ * c 1) := by
    refine le_antisymm ht₀_mem.2.2.2 ?_
    by_contra hlt; push Not at hlt
    have ha_pos : 0 < lam i₀ + t₀ * c 0 := lt_of_le_of_ne ht₀_mem.2.1 fun h0 ↦ by
      rw [← h0, zero_mul] at hlt; linarith [sq_nonneg (t₀ * c 2)]
    have hd_pos : 0 < lam i₁ + t₀ * c 1 := lt_of_le_of_ne ht₀_mem.2.2.1 fun h0 ↦ by
      rw [← h0, mul_zero] at hlt; linarith [sq_nonneg (t₀ * c 2)]
    have hopen : IsOpen {t : ℝ | 0 < lam i₀ + t * c 0 ∧ 0 < lam i₁ + t * c 1 ∧
        0 < (lam i₀ + t * c 0) * (lam i₁ + t * c 1) - (t * c 2) ^ 2} :=
      (isOpen_lt continuous_const ha_c).inter ((isOpen_lt continuous_const hd_c).inter
        (isOpen_lt continuous_const ((ha_c.mul hd_c).sub hb_c)))
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen t₀ ⟨ha_pos, hd_pos, sub_pos.mpr hlt⟩
    have hmem := hball (by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hr)]; linarith)
    have ht_mem : t₀ + r / 2 ∈ J :=
      ⟨by linarith [ht₀_mem.1], hmem.1.le, hmem.2.1.le, sub_pos.mp hmem.2.2 |>.le⟩
    linarith [le_csSup hJ_bdd ht_mem]
  let a₀ := lam i₀ + t₀ * c 0; let d₀ := lam i₁ + t₀ * c 1; let b₀ := t₀ * c 2
  obtain ⟨α₀, α₁, hα_ne, hα_eq1, hα_eq2⟩ :
      ∃ α₀ α₁ : ℝ, (α₀ ≠ 0 ∨ α₁ ≠ 0) ∧ a₀ * α₀ + b₀ * α₁ = 0 ∧ b₀ * α₀ + d₀ * α₁ = 0 := by
    by_cases ha0 : a₀ = 0
    · have hb0 : b₀ = 0 := sq_eq_zero_iff.mp (by simpa [a₀, b₀, ha0] using ht₀_eq)
      exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha0, hb0], by simp [hb0]⟩
    · refine ⟨b₀, -a₀, Or.inr (neg_ne_zero.mpr ha0), by ring, ?_⟩
      have : b₀ * b₀ + d₀ * (-a₀) = b₀ ^ 2 - a₀ * d₀ := by ring
      rw [this]; dsimp [a₀, b₀, d₀]; linarith [ht₀_eq]
  let X₁ : Matrix.SymmFrobenius (Fin d) := Xstar + t₀ • Hs c
  have hX₁_S : X₁ ∈ S := hmem_of_P2 htr₁ htr₂ ht₀_mem.2
  have hX₁_obj : (Q₀ * Xstar.toMatrix).trace ≤ (Q₀ * X₁.toMatrix).trace := by
    have heq : (Q₀ * X₁.toMatrix).trace =
        (Q₀ * Xstar.toMatrix).trace + t₀ * (Q₀ * Hmat c).trace := by
      simp [X₁, Hs, Matrix.mul_add, Matrix.trace_add, Matrix.trace_smul]
    rw [heq]; linarith [mul_nonneg ht₀_mem.1 htr₀]
  have hker_le : LinearMap.ker A.mulVecLin ≤ LinearMap.ker X₁.toMatrix.mulVecLin := by
    intro w hw; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hw ⊢
    have hq0 : w ⬝ᵥ A *ᵥ w = 0 := by rw [hw, dotProduct_zero]
    rw [quad_eq_sum_eigenvalues hA w] at hq0
    have hterm (i : Fin d) : lam i * ((b i).ofLp ⬝ᵥ w) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (hA_psd.eigenvalues_nonneg j) (sq_nonneg _)).mp hq0 i (Finset.mem_univ i)
    have hv₀w : v₀ ⬝ᵥ w = 0 :=
      (mul_eq_zero.mp (hterm i₀)).elim (fun h ↦ by linarith) sq_eq_zero_iff.mp
    have hv₁w : v₁ ⬝ᵥ w = 0 :=
      (mul_eq_zero.mp (hterm i₁)).elim (fun h ↦ by linarith) sq_eq_zero_iff.mp
    have hHw : Hmat c *ᵥ w = 0 := by rw [hH_mulVec, hv₀w, hv₁w]; simp
    have hAw : Xstar.toMatrix *ᵥ w = 0 := hw
    simp [X₁, Hs, Matrix.add_mulVec, Matrix.smul_mulVec, hAw, hHw]
  let v : Fin d → ℝ := α₀ • v₀ + α₁ • v₁
  have hAv : A *ᵥ v = (lam i₀ * α₀) • v₀ + (lam i₁ * α₁) • v₁ := by
    have hbi₀ : A *ᵥ v₀ = lam i₀ • v₀ := by simpa [v₀] using hA.mulVec_eigenvectorBasis i₀
    have hbi₁ : A *ᵥ v₁ = lam i₁ • v₁ := by simpa [v₁] using hA.mulVec_eigenvectorBasis i₁
    dsimp [v]; rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hbi₀, hbi₁,
      smul_smul, smul_smul, mul_comm α₀ (lam i₀), mul_comm α₁ (lam i₁)]
  have hv_ker₁ : v ∈ LinearMap.ker X₁.toMatrix.mulVecLin := by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    change (A + t₀ • Hmat c) *ᵥ v = 0
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, hAv]
    have hHv : Hmat c *ᵥ v = (c 0 * α₀ + c 2 * α₁) • v₀ + (c 2 * α₀ + c 1 * α₁) • v₁ := by
      rw [hH_mulVec]
      have hv₀v : v₀ ⬝ᵥ v = α₀ := by
        dsimp [v]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hv₀₀, hv₀₁]; ring
      have hv₁v : v₁ ⬝ᵥ v = α₁ := by
        dsimp [v]; rw [dotProduct_add, dotProduct_smul, dotProduct_smul, hv₁₀, hv₁₁]; ring
      rw [hv₀v, hv₁v]
    rw [hHv]
    have hcomb :
        ((lam i₀ * α₀) • v₀ + (lam i₁ * α₁) • v₁) +
            t₀ • ((c 0 * α₀ + c 2 * α₁) • v₀ + (c 2 * α₀ + c 1 * α₁) • v₁) =
          (a₀ * α₀ + b₀ * α₁) • v₀ + (b₀ * α₀ + d₀ * α₁) • v₁ := by
      dsimp [a₀, b₀, d₀]; module
    rw [hcomb, hα_eq1, hα_eq2, zero_smul, zero_smul, add_zero]
  have hv_not_kerA : v ∉ LinearMap.ker A.mulVecLin := by
    intro hv_kerA; rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv_kerA
    have hquad : v ⬝ᵥ A *ᵥ v = lam i₀ * α₀ ^ 2 + lam i₁ * α₁ ^ 2 := by
      rw [hAv]; dsimp [v]
      simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul,
        hv₀₀, hv₀₁, hv₁₀, hv₁₁]; ring
    have hq_pos : 0 < v ⬝ᵥ A *ᵥ v := by
      rw [hquad]
      rcases hα_ne with hα₀ | hα₁
      · exact add_pos_of_pos_of_nonneg (mul_pos hlam₀_pos (sq_pos_of_ne_zero hα₀))
          (mul_nonneg hlam₁_pos.le (sq_nonneg _))
      · exact add_pos_of_nonneg_of_pos (mul_nonneg hlam₀_pos.le (sq_nonneg _))
          (mul_pos hlam₁_pos (sq_pos_of_ne_zero hα₁))
    rw [hv_kerA, dotProduct_zero] at hq_pos; exact lt_irrefl 0 hq_pos
  have hfin_lt := Submodule.finrank_lt_finrank_of_lt
    (lt_of_le_of_ne hker_le fun heq ↦ hv_not_kerA (heq ▸ hv_ker₁))
  have hr1 := rank_add_finrank_ker_mulVecLin A
  have hr2 := rank_add_finrank_ker_mulVecLin X₁.toMatrix
  exact ⟨X₁, hX₁_S, hX₁_obj, show X₁.toMatrix.rank < A.rank by omega⟩

private lemma pataki_rank_one_trace_bound {d : ℕ} {Q₀ Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hQ₁₂ : (Q₁ + Q₂).PosDef)
    {M : ℝ} (hM : ∀ x : Fin d → ℝ, x ⬝ᵥ Q₁ *ᵥ x ≤ 1 → x ⬝ᵥ Q₂ *ᵥ x ≤ 1 → x ⬝ᵥ Q₀ *ᵥ x ≤ M)
    {X : Matrix (Fin d) (Fin d) ℝ} (hX : X.PosSemidef)
    (hX₁ : (Q₁ * X).trace ≤ 1) (hX₂ : (Q₂ * X).trace ≤ 1) :
    (Q₀ * X).trace ≤ M := by
  have hM0 : 0 ≤ M := by simpa using hM 0 (by simp) (by simp)
  obtain ⟨δ, hδ, hcoerc⟩ := exists_coercive_psd_bound hQ₁₂
  let S : Set (Matrix.SymmFrobenius (Fin d)) :=
    {Y | Y ∈ ProperCone.psdCone (Fin d) ∧
      (Q₁ * Y.toMatrix).trace ≤ 1 ∧ (Q₂ * Y.toMatrix).trace ≤ 1}
  have hS_def (Y : Matrix.SymmFrobenius (Fin d)) : Y ∈ S ↔
      Y ∈ ProperCone.psdCone (Fin d) ∧
        (Q₁ * Y.toMatrix).trace ≤ 1 ∧ (Q₂ * Y.toMatrix).trace ≤ 1 := Iff.rfl
  let obj : Matrix.SymmFrobenius (Fin d) → ℝ := fun Y ↦ (Q₀ * Y.toMatrix).trace
  have hS_closed : IsClosed S :=
    (ProperCone.psdCone (Fin d)).isClosed.inter
      ((isClosed_le (continuous_trace_mul Q₁) continuous_const).inter
        (isClosed_le (continuous_trace_mul Q₂) continuous_const))
  have hS_bounded : Bornology.IsBounded S := by
    rw [Metric.isBounded_iff_subset_closedBall (0 : Matrix.SymmFrobenius (Fin d))]
    refine ⟨2 / δ, fun Y hY ↦ ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    exact (le_div_iff₀' hδ).mpr ((hcoerc Y hY.1).trans (by linarith [hY.2.1, hY.2.2]))
  have hS_compact : IsCompact S := Metric.isCompact_of_isClosed_isBounded hS_closed hS_bounded
  let Xs : Matrix.SymmFrobenius (Fin d) :=
    Matrix.SymmFrobenius.ofIsSymm X (Matrix.isHermitian_iff_isSymm.mp hX.isHermitian)
  have hXs_mem : Xs ∈ S := ⟨by simpa [Xs] using hX, by simpa [Xs] using hX₁,
    by simpa [Xs] using hX₂⟩
  obtain ⟨Y₀, hY₀_mem, hY₀_max⟩ :=
    hS_compact.exists_isMaxOn ⟨Xs, hXs_mem⟩ (continuous_trace_mul Q₀).continuousOn
  let Opt : Set (Matrix.SymmFrobenius (Fin d)) := {Y ∈ S | obj Y = obj Y₀}
  have hOpt_ne :
      (Set.image (fun Y : Matrix.SymmFrobenius (Fin d) ↦ Y.toMatrix.rank) Opt).Nonempty :=
    ⟨Y₀.toMatrix.rank, Y₀, ⟨hY₀_mem, rfl⟩, rfl⟩
  obtain ⟨Xstar, hXstar_opt, hXstar_rank⟩ := Nat.sInf_mem hOpt_ne
  dsimp only at hXstar_rank
  have hXstar_S : Xstar ∈ S := hXstar_opt.1
  have hXstar_max : ∀ Y ∈ S, obj Y ≤ obj Xstar := fun Y hY ↦
    (hY₀_max hY).trans_eq hXstar_opt.2.symm
  have hXstar_min : ∀ Y ∈ Opt, Xstar.toMatrix.rank ≤ Y.toMatrix.rank := fun Y hY ↦ by
    rw [hXstar_rank]; exact Nat.sInf_le ⟨Y, hY, rfl⟩
  have hrank_le : Xstar.toMatrix.rank ≤ 1 := by
    by_contra hr2
    obtain ⟨X₁, hX₁_S, hX₁_obj, hrank_lt⟩ :=
      pataki_rank_drop hS_def hXstar_S hXstar_max (by omega)
    have hmax : obj X₁ ≤ obj Y₀ := hY₀_max hX₁_S
    have hobj1 : obj Xstar ≤ obj X₁ := hX₁_obj
    have hX₁_opt : X₁ ∈ Opt := ⟨hX₁_S, le_antisymm hmax (hXstar_opt.2 ▸ hobj1)⟩
    exact absurd (hXstar_min X₁ hX₁_opt) (not_le_of_gt hrank_lt)
  have hX_le_Xstar : (Q₀ * Xs.toMatrix).trace ≤ (Q₀ * Xstar.toMatrix).trace :=
    hXstar_max Xs hXs_mem
  have hXstar_le_M : (Q₀ * Xstar.toMatrix).trace ≤ M := by
    let hA := Xstar.isHermitian_toMatrix
    let lam := hA.eigenvalues; let b := hA.eigenvectorBasis
    have hcard : Fintype.card {i : Fin d // lam i ≠ 0} ≤ 1 := by
      rw [← hA.rank_eq_card_non_zero_eigs]; exact hrank_le
    by_cases hne : ∃ i₀ : Fin d, lam i₀ ≠ 0
    · obtain ⟨i₀, hi₀⟩ := hne
      have huniq : ∀ j : Fin d, j ≠ i₀ → lam j = 0 := fun j hj ↦ by
        by_contra hj0
        have := Fintype.card_le_one_iff_subsingleton.mp hcard
        exact hj (congrArg Subtype.val (Subsingleton.elim (⟨j, hj0⟩ : {i // lam i ≠ 0})
          ⟨i₀, hi₀⟩))
      have hlam₀_pos : 0 < lam i₀ := lt_of_le_of_ne (hXstar_S.1.eigenvalues_nonneg i₀) hi₀.symm
      let v : Fin d → ℝ := √(lam i₀) • (b i₀).ofLp
      have htr (Q : Matrix (Fin d) (Fin d) ℝ) : (Q * Xstar.toMatrix).trace = v ⬝ᵥ Q *ᵥ v := by
        rw [trace_mul_eq_sum_eigenvalues Q hA, Finset.sum_eq_single i₀]
        · dsimp [v]
          rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
            ← mul_assoc, Real.mul_self_sqrt hlam₀_pos.le]
        · intro j _ hj; rw [show hA.eigenvalues j = lam j from rfl, huniq j hj, zero_mul]
        · simp
      rw [htr Q₀]
      exact hM v (by rw [← htr Q₁]; exact hXstar_S.2.1) (by rw [← htr Q₂]; exact hXstar_S.2.2)
    · push Not at hne
      have hzero : ∀ i, hA.eigenvalues i = 0 := hne
      rw [trace_mul_eq_sum_eigenvalues Q₀ hA]; simp [hzero, hM0]
  simpa [Xs] using hX_le_Xstar.trans hXstar_le_M

/-- **Finite-dimensional PSD matrix two-constraint S-procedure**: for matrices
`Q₀, Q₁, Q₂ : Matrix (Fin d) (Fin d) ℝ` with `(Q₁ + Q₂).PosDef`, if `x ⬝ᵥ Q₀ *ᵥ x ≤ M` whenever
`x ⬝ᵥ Q₁ *ᵥ x ≤ 1` and `x ⬝ᵥ Q₂ *ᵥ x ≤ 1`, then there exist `a, b ≥ 0` with `a + b ≤ M` such that
`x ⬝ᵥ Q₀ *ᵥ x ≤ a * (x ⬝ᵥ Q₁ *ᵥ x) + b * (x ⬝ᵥ Q₂ *ᵥ x)` for all `x : Fin d → ℝ`. -/
theorem exists_sProcedure_two_matrix {d : ℕ} {Q₀ Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hQ₁₂ : (Q₁ + Q₂).PosDef)
    {M : ℝ} (hM : ∀ x : Fin d → ℝ, x ⬝ᵥ Q₁ *ᵥ x ≤ 1 → x ⬝ᵥ Q₂ *ᵥ x ≤ 1 → x ⬝ᵥ Q₀ *ᵥ x ≤ M) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ M ∧
      ∀ x : Fin d → ℝ, x ⬝ᵥ Q₀ *ᵥ x ≤ a * (x ⬝ᵥ Q₁ *ᵥ x) + b * (x ⬝ᵥ Q₂ *ᵥ x) := by
  obtain ⟨δ, hδ, hcoerc⟩ := exists_coercive_psd_bound hQ₁₂
  let C : Set (ℝ × ℝ × ℝ) :=
    {p | ∃ (X : Matrix.SymmFrobenius (Fin d)) (s₁ s₂ s₀ : ℝ),
      X ∈ ProperCone.psdCone (Fin d) ∧ 0 ≤ s₁ ∧ 0 ≤ s₂ ∧ 0 ≤ s₀ ∧
        p = ((Q₁ * X.toMatrix).trace + s₁, (Q₂ * X.toMatrix).trace + s₂,
          (Q₀ * X.toMatrix).trace - s₀)}
  have hC_zero : (0 : ℝ × ℝ × ℝ) ∈ C :=
    ⟨0, 0, 0, 0, (ProperCone.psdCone (Fin d)).zero_mem, le_rfl, le_rfl, le_rfl, by ext <;> simp⟩
  have hC_conv : Convex ℝ C := by
    rintro _ ⟨X, s₁, s₂, s₀, hX, hs₁, hs₂, hs₀, rfl⟩
      _ ⟨Y, t₁, t₂, t₀, hY, ht₁, ht₂, ht₀, rfl⟩ u v hu hv _
    refine ⟨u • X + v • Y, u * s₁ + v * t₁, u * s₂ + v * t₂, u * s₀ + v * t₀,
      (ProperCone.psdCone (Fin d)).add_mem ((ProperCone.psdCone (Fin d)).smul_mem hX hu)
        ((ProperCone.psdCone (Fin d)).smul_mem hY hv),
      by nlinarith, by nlinarith, by nlinarith, ?_⟩
    ext <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Matrix.SymmFrobenius.toMatrix.map_add, Matrix.SymmFrobenius.toMatrix.map_smul,
      Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul] <;> ring
  have hC_smul : ∀ (r : ℝ), 0 ≤ r → ∀ p ∈ C, r • p ∈ C := by
    rintro r hr _ ⟨X, s₁, s₂, s₀, hX, hs₁, hs₂, hs₀, rfl⟩
    refine ⟨r • X, r * s₁, r * s₂, r * s₀, (ProperCone.psdCone (Fin d)).smul_mem hX hr,
      mul_nonneg hr hs₁, mul_nonneg hr hs₂, mul_nonneg hr hs₀, ?_⟩
    ext <;> simp [Matrix.trace_smul, mul_add, mul_sub]
  have hC_closed : IsClosed C := by
    refine IsSeqClosed.isClosed fun seq l hseq hlim ↦ ?_
    choose X s₁ s₂ s₀ hX hs₁ hs₂ hs₀ hseq_eq using hseq
    have hu_lim : Tendsto (fun n ↦ (seq n).1) atTop (𝓝 l.1) :=
      continuous_fst.continuousAt.tendsto.comp hlim
    have hv_lim : Tendsto (fun n ↦ (seq n).2.1) atTop (𝓝 l.2.1) :=
      (continuous_fst.comp continuous_snd).continuousAt.tendsto.comp hlim
    have hw_lim : Tendsto (fun n ↦ (seq n).2.2) atTop (𝓝 l.2.2) :=
      (continuous_snd.comp continuous_snd).continuousAt.tendsto.comp hlim
    obtain ⟨Cu, hCu⟩ := hu_lim.bddAbove_range
    obtain ⟨Cv, hCv⟩ := hv_lim.bddAbove_range
    let R := max 0 (Cu + Cv)
    have hX_compact :
        IsCompact ((ProperCone.psdCone (Fin d) : Set (Matrix.SymmFrobenius (Fin d))) ∩
          Metric.closedBall 0 (R / δ)) :=
      (isCompact_closedBall (0 : Matrix.SymmFrobenius (Fin d)) (R / δ)).inter_left
        (ProperCone.psdCone (Fin d)).isClosed
    have hX_ball : ∀ n, X n ∈ (ProperCone.psdCone (Fin d) : Set _) ∩
        Metric.closedBall 0 (R / δ) := fun n ↦ by
      refine ⟨hX n, ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have h1 : (seq n).1 ≤ Cu := hCu ⟨n, rfl⟩
      have h2 : (seq n).2.1 ≤ Cv := hCv ⟨n, rfl⟩
      rw [hseq_eq n] at h1 h2
      have hsum : (Q₁ * (X n).toMatrix).trace + (Q₂ * (X n).toMatrix).trace ≤ R :=
        le_max_of_le_right (by linarith [hs₁ n, hs₂ n])
      exact (le_div_iff₀' hδ).mpr ((hcoerc (X n) (hX n)).trans hsum)
    obtain ⟨Xlim, hXlim_mem, φ, hφ_mono, hφ_lim⟩ := hX_compact.tendsto_subseq hX_ball
    have htr1 := (continuous_trace_mul Q₁).continuousAt.tendsto.comp hφ_lim
    have htr2 := (continuous_trace_mul Q₂).continuousAt.tendsto.comp hφ_lim
    have htr0 := (continuous_trace_mul Q₀).continuousAt.tendsto.comp hφ_lim
    have hs1_eq (n : ℕ) : s₁ n = (seq n).1 - (Q₁ * (X n).toMatrix).trace := by
      rw [hseq_eq n]; ring
    have hs2_eq (n : ℕ) : s₂ n = (seq n).2.1 - (Q₂ * (X n).toMatrix).trace := by
      rw [hseq_eq n]; ring
    have hs0_eq (n : ℕ) : s₀ n = (Q₀ * (X n).toMatrix).trace - (seq n).2.2 := by
      rw [hseq_eq n]; ring
    have hs1_lim : Tendsto (s₁ ∘ φ) atTop (𝓝 (l.1 - (Q₁ * Xlim.toMatrix).trace)) := by
      simpa [Function.comp_def, hs1_eq] using (hu_lim.comp hφ_mono.tendsto_atTop).sub htr1
    have hs2_lim : Tendsto (s₂ ∘ φ) atTop (𝓝 (l.2.1 - (Q₂ * Xlim.toMatrix).trace)) := by
      simpa [Function.comp_def, hs2_eq] using (hv_lim.comp hφ_mono.tendsto_atTop).sub htr2
    have hs0_lim : Tendsto (s₀ ∘ φ) atTop (𝓝 ((Q₀ * Xlim.toMatrix).trace - l.2.2)) := by
      simpa [Function.comp_def, hs0_eq] using htr0.sub (hw_lim.comp hφ_mono.tendsto_atTop)
    refine ⟨Xlim, l.1 - (Q₁ * Xlim.toMatrix).trace, l.2.1 - (Q₂ * Xlim.toMatrix).trace,
      (Q₀ * Xlim.toMatrix).trace - l.2.2, hXlim_mem.1,
      ge_of_tendsto hs1_lim (Eventually.of_forall fun n ↦ hs₁ (φ n)),
      ge_of_tendsto hs2_lim (Eventually.of_forall fun n ↦ hs₂ (φ n)),
      ge_of_tendsto hs0_lim (Eventually.of_forall fun n ↦ hs₀ (φ n)), ?_⟩
    ext <;> ring
  have step_eps {ε : ℝ} (hε : 0 < ε) :
      ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b < M + ε ∧
        ∀ x : Fin d → ℝ, x ⬝ᵥ Q₀ *ᵥ x ≤ a * (x ⬝ᵥ Q₁ *ᵥ x) + b * (x ⬝ᵥ Q₂ *ᵥ x) := by
    have hnot_mem : (1, 1, M + ε) ∉ C := by
      rintro ⟨X, s₁, s₂, s₀, hX, hs₁, hs₂, hs₀, heq⟩
      have h1 : (Q₁ * X.toMatrix).trace + s₁ = 1 := (congrArg Prod.fst heq).symm
      have h2 : (Q₂ * X.toMatrix).trace + s₂ = 1 := (congrArg (fun p ↦ p.2.1) heq).symm
      have h0 : (Q₀ * X.toMatrix).trace - s₀ = M + ε := (congrArg (fun p ↦ p.2.2) heq).symm
      have hbound := pataki_rank_one_trace_bound hQ₁₂ hM hX (by linarith) (by linarith)
      linarith
    obtain ⟨f, u, hfu_lt, hfu_gt⟩ :=
      geometric_hahn_banach_closed_point hC_conv hC_closed hnot_mem
    have hu_pos : 0 < u := by simpa using hfu_lt 0 hC_zero
    have hf_nonpos : ∀ p ∈ C, f p ≤ 0 := fun p hp ↦ by
      by_contra hpos; push Not at hpos
      let t := u / f p + 1
      have hlt := hfu_lt (t • p) (hC_smul t (by positivity) p hp)
      rw [map_smul, smul_eq_mul] at hlt
      have heq : t * f p = u + f p := by dsimp [t]; field_simp [hpos.ne']
      linarith
    let α := f (1, 0, 0); let β := f (0, 1, 0); let γ := f (0, 0, 1)
    have hα : α ≤ 0 := hf_nonpos (1, 0, 0)
      ⟨0, 1, 0, 0, (ProperCone.psdCone (Fin d)).zero_mem, zero_le_one, le_rfl, le_rfl, by simp⟩
    have hβ : β ≤ 0 := hf_nonpos (0, 1, 0)
      ⟨0, 0, 1, 0, (ProperCone.psdCone (Fin d)).zero_mem, le_rfl, zero_le_one, le_rfl, by simp⟩
    have hγ : 0 ≤ γ := by
      have hneg := hf_nonpos (0, 0, -1)
        ⟨0, 0, 0, 1, (ProperCone.psdCone (Fin d)).zero_mem, le_rfl, le_rfl, zero_le_one, by simp⟩
      have heq : f (0, 0, -1) = -γ := by
        have h : (0, 0, (-1 : ℝ)) = (-1 : ℝ) • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
        rw [h, map_smul, smul_eq_mul]; ring
      linarith
    have hf_eval (x y z : ℝ) : f (x, y, z) = x * α + y * β + z * γ := by
      have hdecomp : (x, y, z) = x • ((1, 0, 0) : ℝ × ℝ × ℝ) +
          y • ((0, 1, 0) : ℝ × ℝ × ℝ) + z • ((0, 0, 1) : ℝ × ℝ × ℝ) := by ext <;> simp
      rw [hdecomp, map_add, map_add, map_smul, map_smul, map_smul, smul_eq_mul, smul_eq_mul,
        smul_eq_mul]
    have hstrict : 0 < α + β + (M + ε) * γ := by
      have h1 := hu_pos.trans hfu_gt; rwa [hf_eval, one_mul, one_mul] at h1
    have hγ_pos : 0 < γ := lt_of_le_of_ne hγ fun h0 ↦ by
      rw [← h0, mul_zero, add_zero] at hstrict; linarith
    refine ⟨-α / γ, -β / γ, div_nonneg (neg_nonneg.mpr hα) hγ_pos.le,
      div_nonneg (neg_nonneg.mpr hβ) hγ_pos.le, by rw [← add_div, div_lt_iff₀ hγ_pos]; linarith,
      fun x ↦ ?_⟩
    let Xx := Matrix.SymmFrobenius.outerSelf (WithLp.toLp 2 x)
    have hle := hf_nonpos
      ((Q₁ * Xx.toMatrix).trace, (Q₂ * Xx.toMatrix).trace, (Q₀ * Xx.toMatrix).trace)
      ⟨Xx, 0, 0, 0, Matrix.SymmFrobenius.posSemidef_toMatrix_outerSelf _,
        le_rfl, le_rfl, le_rfl, by simp only [add_zero, sub_zero]⟩
    have htr (Q : Matrix (Fin d) (Fin d) ℝ) : (Q * Xx.toMatrix).trace = x ⬝ᵥ Q *ᵥ x := by
      simpa [Xx, Matrix.SymmFrobenius.toMatrix_outerSelf] using trace_vecMulVec_self Q x
    rw [hf_eval, htr Q₁, htr Q₂, htr Q₀] at hle
    calc x ⬝ᵥ Q₀ *ᵥ x
      _ = ((x ⬝ᵥ Q₀ *ᵥ x) * γ) / γ := by field_simp [hγ_pos.ne']
      _ ≤ ((-α) * (x ⬝ᵥ Q₁ *ᵥ x) + (-β) * (x ⬝ᵥ Q₂ *ᵥ x)) / γ :=
          div_le_div_of_nonneg_right (by linarith) hγ_pos.le
      _ = (-α / γ) * (x ⬝ᵥ Q₁ *ᵥ x) + (-β / γ) * (x ⬝ᵥ Q₂ *ᵥ x) := by ring
  let K : Set (ℝ × ℝ) := Set.Icc 0 (M + 1) ×ˢ Set.Icc 0 (M + 1)
  let F : ℕ → Set (ℝ × ℝ) := fun k ↦
    {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ M + 1 / (k + 1 : ℝ) ∧
      ∀ x : Fin d → ℝ, x ⬝ᵥ Q₀ *ᵥ x ≤ p.1 * (x ⬝ᵥ Q₁ *ᵥ x) + p.2 * (x ⬝ᵥ Q₂ *ᵥ x)}
  have hF_sub (k : ℕ) : F k ⊆ K := fun p hp ↦ by
    have hk : (1 / (k + 1 : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
    exact ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2.1]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2.1]⟩⟩
  have hF_closed (k : ℕ) : IsClosed (F k) := by
    have hc4 : IsClosed {p : ℝ × ℝ |
        ∀ x : Fin d → ℝ, x ⬝ᵥ Q₀ *ᵥ x ≤ p.1 * (x ⬝ᵥ Q₁ *ᵥ x) + p.2 * (x ⬝ᵥ Q₂ *ᵥ x)} := by
      rw [show {p : ℝ × ℝ | ∀ x : Fin d → ℝ, _} =
          ⋂ x : Fin d → ℝ, {p : ℝ × ℝ |
            x ⬝ᵥ Q₀ *ᵥ x ≤ p.1 * (x ⬝ᵥ Q₁ *ᵥ x) + p.2 * (x ⬝ᵥ Q₂ *ᵥ x)} by ext; simp]
      exact isClosed_iInter fun x ↦ isClosed_le continuous_const
        ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const))
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le (continuous_fst.add continuous_snd) continuous_const).inter hc4))
  obtain ⟨⟨a, b⟩, hab_mem⟩ :=
    IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed F
      (fun k p hp ↦ ⟨hp.1, hp.2.1, by
        have hle : (1 / ((k + 1 : ℕ) + 1 : ℝ)) ≤ 1 / (k + 1 : ℝ) :=
          one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
        linarith [hp.2.2.1], hp.2.2.2⟩)
      (fun k ↦ let ⟨a, b, ha, hb, hab, hall⟩ :=
        step_eps (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ))
        ⟨(a, b), ha, hb, hab.le, hall⟩)
      ((isCompact_Icc.prod isCompact_Icc).of_isClosed_subset (hF_closed 0) (hF_sub 0))
      hF_closed
  rw [Set.mem_iInter] at hab_mem
  have hab_le : a + b ≤ M := le_of_forall_pos_le_add fun ε hε ↦ by
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
    linarith [(hab_mem k).2.2.1]
  exact ⟨a, b, (hab_mem 0).1, (hab_mem 0).2.1, hab_le, (hab_mem 0).2.2.2⟩

/-- Loewner-order version of `exists_sProcedure_two_matrix`: for PSD matrices `Q₀, Q₁, Q₂` with
`(Q₁ + Q₂).PosDef`, if `x ⬝ᵥ Q₀ *ᵥ x ≤ M` whenever `x ⬝ᵥ Q₁ *ᵥ x ≤ 1` and `x ⬝ᵥ Q₂ *ᵥ x ≤ 1`,
then there exist `a, b ≥ 0` with `a + b ≤ M` and `Q₀ ≤ a • Q₁ + b • Q₂`. -/
theorem exists_sProcedure_two_matrix_loewner {d : ℕ} {Q₀ Q₁ Q₂ : Matrix (Fin d) (Fin d) ℝ}
    (hQ₀ : Q₀.PosSemidef) (hQ₁ : Q₁.PosSemidef) (hQ₂ : Q₂.PosSemidef) (hQ₁₂ : (Q₁ + Q₂).PosDef)
    {M : ℝ} (hM : ∀ x : Fin d → ℝ, x ⬝ᵥ Q₁ *ᵥ x ≤ 1 → x ⬝ᵥ Q₂ *ᵥ x ≤ 1 → x ⬝ᵥ Q₀ *ᵥ x ≤ M) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ M ∧ Q₀ ≤ a • Q₁ + b • Q₂ := by
  obtain ⟨a, b, ha, hb, hab, hall⟩ := exists_sProcedure_two_matrix hQ₁₂ hM
  refine ⟨a, b, ha, hb, hab, ?_⟩
  rw [Matrix.le_iff]
  refine symm_posSemidef_of_dotProduct_nonneg ?_ fun x ↦ ?_
  · exact ((hQ₁.isHermitian.smul (star_trivial a)).add
      (hQ₂.isHermitian.smul (star_trivial b))).sub hQ₀.isHermitian
  · simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_add, dotProduct_smul, smul_eq_mul]
    linarith [hall x]

end MatrixSProcedure

/-! ### Arbitrary Real Inner Product Spaces -/

section InnerProductSProcedure

private def gramMat {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : ℕ} {S : Submodule ℝ E}
    (b : OrthonormalBasis (Fin d) ℝ ↥S) (L : E →ₗ[ℝ] H) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j ↦ ⟪L (b i : E), L (b j : E)⟫_ℝ

private lemma gramMat_isHermitian {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : ℕ} {S : Submodule ℝ E}
    (b : OrthonormalBasis (Fin d) ℝ ↥S) (L : E →ₗ[ℝ] H) : (gramMat b L).IsHermitian := by
  ext i j; simp [gramMat, real_inner_comm]

private lemma gramMat_quad {E H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {d : ℕ} {S : Submodule ℝ E}
    (b : OrthonormalBasis (Fin d) ℝ ↥S) (L : E →ₗ[ℝ] H) (x : Fin d → ℝ) :
    x ⬝ᵥ gramMat b L *ᵥ x = ‖L (∑ i : Fin d, x i • (b i : E))‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, map_sum]
  simp only [map_smul, inner_sum, sum_inner, inner_smul_left, inner_smul_right,
    conj_trivial, dotProduct, Matrix.mulVec, gramMat, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [real_inner_comm (L (b i : E)) (L (b j : E))]; ring

private lemma apply_eq_zero_of_ker {E H₀ H₁ H₂ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    {L₀ : E →ₗ[ℝ] H₀} {L₁ : E →ₗ[ℝ] H₁} {L₂ : E →ₗ[ℝ] H₂} {M : ℝ}
    (hM : ∀ z : E, ‖L₁ z‖ ^ 2 ≤ 1 → ‖L₂ z‖ ^ 2 ≤ 1 → ‖L₀ z‖ ^ 2 ≤ M)
    {z : E} (hz₁ : L₁ z = 0) (hz₂ : L₂ z = 0) : L₀ z = 0 := by
  by_contra hz₀
  have hM0 : 0 ≤ M := by simpa using hM 0 (by simp) (by simp)
  have hnorm : 0 < ‖L₀ z‖ := norm_pos_iff.mpr hz₀
  let t : ℝ := √(M + 1) / ‖L₀ z‖
  have hbound := hM (t • z) (by simp [map_smul, hz₁]) (by simp [map_smul, hz₂])
  have hsq : ‖L₀ (t • z)‖ ^ 2 = M + 1 := by
    rw [map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    dsimp [t]; rw [div_pow, Real.sq_sqrt (by linarith)]; field_simp [hnorm.ne']
  linarith

private lemma exists_sProcedure_two_finiteDimensional {E H₀ H₁ H₂ : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
    (L₀ : E →ₗ[ℝ] H₀) (L₁ : E →ₗ[ℝ] H₁) (L₂ : E →ₗ[ℝ] H₂)
    {M : ℝ} (hM : ∀ z : E, ‖L₁ z‖ ^ 2 ≤ 1 → ‖L₂ z‖ ^ 2 ≤ 1 → ‖L₀ z‖ ^ 2 ≤ M) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ M ∧
      ∀ z : E, ‖L₀ z‖ ^ 2 ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2 := by
  let K : Submodule ℝ E := LinearMap.ker L₁ ⊓ LinearMap.ker L₂
  let d : ℕ := Module.finrank ℝ ↥Kᗮ
  let b : OrthonormalBasis (Fin d) ℝ ↥Kᗮ := stdOrthonormalBasis ℝ ↥Kᗮ
  have hQ₁₂ : (gramMat b L₁ + gramMat b L₂).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      ((gramMat_isHermitian b L₁).add (gramMat_isHermitian b L₂)) fun x hx ↦ ?_
    rw [star_trivial, Matrix.add_mulVec, dotProduct_add, gramMat_quad b L₁ x, gramMat_quad b L₂ x]
    let w : ↥Kᗮ := ∑ i : Fin d, x i • b i
    have hw_ne : (w : E) ≠ 0 := fun hw0 ↦ hx <| by
      ext i
      have hw0' : w = 0 := Subtype.ext hw0
      have hrepr : b.repr w i = x i := by
        simp only [w, map_sum, map_smul, OrthonormalBasis.repr_self, WithLp.ofLp_sum,
          WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj.symm]) (by simp)]
        simp
      rw [hw0', map_zero] at hrepr
      simpa using hrepr.symm
    have hw_not_K : (w : E) ∉ K := fun hwK ↦ hw_ne <| by
      have h0 : inner ℝ (w : E) (w : E) = 0 := w.2 (w : E) hwK
      rwa [real_inner_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero] at h0
    have hnz : L₁ (w : E) ≠ 0 ∨ L₂ (w : E) ≠ 0 := by
      by_contra hall; push Not at hall; exact hw_not_K ⟨hall.1, hall.2⟩
    have hcoe : (w : E) = ∑ i : Fin d, x i • (b i : E) := by simp [w]
    rw [← hcoe]
    rcases hnz with h1 | h2
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h1)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h2))
  obtain ⟨a, c, ha, hc, hac, hall⟩ :=
    exists_sProcedure_two_matrix (Q₀ := gramMat b L₀) hQ₁₂ (M := M) fun x hx₁ hx₂ ↦ by
      rw [gramMat_quad b L₁ x] at hx₁
      rw [gramMat_quad b L₂ x] at hx₂
      rw [gramMat_quad b L₀ x]
      exact hM _ hx₁ hx₂
  refine ⟨a, c, ha, hc, hac, fun z ↦ ?_⟩
  obtain ⟨k, hk, w, hw, rfl⟩ := K.exists_add_mem_mem_orthogonal z
  have hk₁ : L₁ k = 0 := hk.1
  have hk₂ : L₂ k = 0 := hk.2
  have hk₀ : L₀ k = 0 := apply_eq_zero_of_ker hM hk₁ hk₂
  rw [map_add, hk₀, zero_add, map_add, hk₁, zero_add, map_add, hk₂, zero_add]
  let x : Fin d → ℝ := fun i ↦ b.repr ⟨w, hw⟩ i
  have hw_eq : w = ∑ i : Fin d, x i • (b i : E) := by
    have h := congrArg Subtype.val (b.sum_repr ⟨w, hw⟩); simpa [x] using h.symm
  have hbound := hall x
  rwa [gramMat_quad b L₀ x, gramMat_quad b L₁ x, gramMat_quad b L₂ x, ← hw_eq] at hbound

variable {E H₀ H₁ H₂ : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Two-constraint homogeneous PSD S-procedure on arbitrary real inner product spaces**:
for any real inner product spaces `E, H₀, H₁, H₂` (without `[FiniteDimensional]` or
`[CompleteSpace]` assumptions) and linear maps `L₀ : E →ₗ[ℝ] H₀`, `L₁ : E →ₗ[ℝ] H₁`,
`L₂ : E →ₗ[ℝ] H₂`, if `∀ z : E, ‖L₁ z‖ ^ 2 ≤ 1 → ‖L₂ z‖ ^ 2 ≤ 1 → ‖L₀ z‖ ^ 2 ≤ M`, then there
exist multipliers `a, b ≥ 0` with `a + b ≤ M` such that
`∀ z : E, ‖L₀ z‖ ^ 2 ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2`. -/
theorem exists_sProcedure_two_sq_norm
    (L₀ : E →ₗ[ℝ] H₀) (L₁ : E →ₗ[ℝ] H₁) (L₂ : E →ₗ[ℝ] H₂)
    {M : ℝ} (hM : ∀ z : E, ‖L₁ z‖ ^ 2 ≤ 1 → ‖L₂ z‖ ^ 2 ≤ 1 → ‖L₀ z‖ ^ 2 ≤ M) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ M ∧
      ∀ z : E, ‖L₀ z‖ ^ 2 ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2 := by
  let K : Set (ℝ × ℝ) := {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ M}
  have hK_sub : K ⊆ Set.Icc 0 M ×ˢ Set.Icc 0 M := fun p hp ↦
    ⟨⟨hp.1, by linarith [hp.2.1, hp.2.2]⟩, ⟨hp.2.1, by linarith [hp.1, hp.2.2]⟩⟩
  have hK_closed : IsClosed K :=
    (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))
  have hK_compact : IsCompact K :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hK_closed hK_sub
  let F : E → Set (ℝ × ℝ) := fun z ↦
    {p | p ∈ K ∧ ‖L₀ z‖ ^ 2 ≤ p.1 * ‖L₁ z‖ ^ 2 + p.2 * ‖L₂ z‖ ^ 2}
  have hF_closed (z : E) : IsClosed (F z) :=
    hK_closed.inter (isClosed_le continuous_const
      ((continuous_fst.mul continuous_const).add (continuous_snd.mul continuous_const)))
  by_contra hnone; push Not at hnone
  have hcover : K ⊆ ⋃ z : E, (F z)ᶜ := by
    intro ⟨a, b⟩ hab; rw [Set.mem_iUnion]; by_contra hmem; push Not at hmem
    obtain ⟨z, hz⟩ := hnone a b hab.1 hab.2.1 hab.2.2
    exact absurd ((Set.notMem_compl_iff.mp (hmem z)).2) (not_le_of_gt hz)
  obtain ⟨s, hs_cov⟩ := hK_compact.elim_finite_subcover (fun z ↦ (F z)ᶜ)
    (fun z ↦ (hF_closed z).isOpen_compl) hcover
  let S : Submodule ℝ E := Submodule.span ℝ (s : Set E)
  have : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ s.finite_toSet
  obtain ⟨a, b, ha, hb, hab, hall⟩ := exists_sProcedure_two_finiteDimensional
    (L₀.comp S.subtype) (L₁.comp S.subtype) (L₂.comp S.subtype) fun z hz₁ hz₂ ↦
      hM (z : E) hz₁ hz₂
  have hab_K : (a, b) ∈ K := ⟨ha, hb, hab⟩
  obtain ⟨z, hz_mem, hz_not⟩ := by simpa only [Set.mem_iUnion] using hs_cov hab_K
  exact hz_not ⟨hab_K, hall ⟨z, Submodule.subset_span hz_mem⟩⟩

/-- **Least dual S-procedure value attainment**: whenever the primal quadratic supremum
`sSup {r : ℝ | ∃ z : E, ‖L₁ z‖ ^ 2 ≤ 1 ∧ ‖L₂ z‖ ^ 2 ≤ 1 ∧ r = ‖L₀ z‖ ^ 2}` is bounded above, it
is attained as the least sum `a + b` over all nonnegative multipliers `(a, b)` satisfying
`∀ z : E, ‖L₀ z‖ ^ 2 ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2`. -/
theorem isLeast_sProcedure_two_sq_norm
    (L₀ : E →ₗ[ℝ] H₀) (L₁ : E →ₗ[ℝ] H₁) (L₂ : E →ₗ[ℝ] H₂)
    (hBdd : BddAbove {r : ℝ | ∃ z : E, ‖L₁ z‖ ^ 2 ≤ 1 ∧ ‖L₂ z‖ ^ 2 ≤ 1 ∧ r = ‖L₀ z‖ ^ 2}) :
    IsLeast
      {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ z : E, ‖L₀ z‖ ^ 2 ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2}
      (sSup {r : ℝ | ∃ z : E, ‖L₁ z‖ ^ 2 ≤ 1 ∧ ‖L₂ z‖ ^ 2 ≤ 1 ∧ r = ‖L₀ z‖ ^ 2}) := by
  let P := {r : ℝ | ∃ z : E, ‖L₁ z‖ ^ 2 ≤ 1 ∧ ‖L₂ z‖ ^ 2 ≤ 1 ∧ r = ‖L₀ z‖ ^ 2}
  have hP_ne : P.Nonempty := ⟨0, 0, by simp, by simp, by simp⟩
  have hlow : ∀ s ∈ {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
      ∀ z : E, ‖L₀ z‖ ^ 2 ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2}, sSup P ≤ s := by
    rintro s ⟨a, b, ha, hb, rfl, hall⟩
    refine csSup_le hP_ne ?_
    rintro r ⟨z, hz₁, hz₂, rfl⟩
    calc ‖L₀ z‖ ^ 2
      _ ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2 := hall z
      _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hz₁ ha)
          (mul_le_mul_of_nonneg_left hz₂ hb)
      _ = a + b := by ring
  obtain ⟨a, b, ha, hb, hab, hall⟩ := exists_sProcedure_two_sq_norm L₀ L₁ L₂ fun z hz₁ hz₂ ↦
    le_csSup hBdd ⟨z, hz₁, hz₂, rfl⟩
  have hmem : a + b ∈ {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
      ∀ z : E, ‖L₀ z‖ ^ 2 ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2} := ⟨a, b, ha, hb, rfl, hall⟩
  exact ⟨le_antisymm hab (hlow _ hmem) ▸ hmem, hlow⟩

/-- **Exact minimax equality for two-constraint homogeneous S-procedure**: when bounded above,
the primal quadratic supremum equals the dual infimum over nonnegative multipliers `(a, b)`. -/
theorem sSup_sq_norm_eq_sInf_sProcedure_two
    (L₀ : E →ₗ[ℝ] H₀) (L₁ : E →ₗ[ℝ] H₁) (L₂ : E →ₗ[ℝ] H₂)
    (hBdd : BddAbove {r : ℝ | ∃ z : E, ‖L₁ z‖ ^ 2 ≤ 1 ∧ ‖L₂ z‖ ^ 2 ≤ 1 ∧ r = ‖L₀ z‖ ^ 2}) :
    sSup {r : ℝ | ∃ z : E, ‖L₁ z‖ ^ 2 ≤ 1 ∧ ‖L₂ z‖ ^ 2 ≤ 1 ∧ r = ‖L₀ z‖ ^ 2} =
      sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ z : E, ‖L₀ z‖ ^ 2 ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2} :=
  (isLeast_sProcedure_two_sq_norm L₀ L₁ L₂ hBdd).csInf_eq.symm

/-- **Dual attainment equivalence**: the primal quadratic supremum is bounded above if and only
if the S-procedure multiplier feasible set is nonempty. -/
theorem bddAbove_sq_norm_iff_sProcedure_two_nonempty
    (L₀ : E →ₗ[ℝ] H₀) (L₁ : E →ₗ[ℝ] H₁) (L₂ : E →ₗ[ℝ] H₂) :
    BddAbove {r : ℝ | ∃ z : E, ‖L₁ z‖ ^ 2 ≤ 1 ∧ ‖L₂ z‖ ^ 2 ≤ 1 ∧ r = ‖L₀ z‖ ^ 2} ↔
      {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ z : E, ‖L₀ z‖ ^ 2 ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2}.Nonempty := by
  refine ⟨fun hBdd ↦ ⟨_, (isLeast_sProcedure_two_sq_norm L₀ L₁ L₂ hBdd).1⟩, ?_⟩
  rintro ⟨s, a, b, ha, hb, rfl, hall⟩
  refine ⟨a + b, ?_⟩
  rintro r ⟨z, hz₁, hz₂, rfl⟩
  calc ‖L₀ z‖ ^ 2
    _ ≤ a * ‖L₁ z‖ ^ 2 + b * ‖L₂ z‖ ^ 2 := hall z
    _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hz₁ ha)
        (mul_le_mul_of_nonneg_left hz₂ hb)
    _ = a + b := by ring

end InnerProductSProcedure

/-! ### Specializations for Global Worst-Case Recovery (`(GWCE-lin)` and `(MinGWCEasSDP)`) -/

section OptimalRecoverySpecializations

private def prodObjMap {F Y G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup G] [Module ℝ G]
    (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] G) (Δ : Y →ₗ[ℝ] G) :
    WithLp 2 (F × Y) →ₗ[ℝ] G where
  toFun z := Γ z.ofLp.1 - Δ (Λ z.ofLp.1 + z.ofLp.2)
  map_add' z w := by simp only [WithLp.ofLp_add, Prod.fst_add, Prod.snd_add, map_add]; abel
  map_smul' r z := by
    simp only [WithLp.ofLp_smul, Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, map_add,
      map_smul]
    module

private def prodLeftMap {F Y H₁ : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup H₁] [Module ℝ H₁]
    (T : F →ₗ[ℝ] H₁) : WithLp 2 (F × Y) →ₗ[ℝ] H₁ where
  toFun z := T z.ofLp.1
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private def prodRightMap {F Y H₂ : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup H₂] [Module ℝ H₂]
    (U : Y →ₗ[ℝ] H₂) : WithLp 2 (F × Y) →ₗ[ℝ] H₂ where
  toFun z := U z.ofLp.2
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private lemma sub_apply_add_eq_sub_comp {F Y G : Type*} [AddCommGroup F] [Module ℝ F]
    [AddCommGroup Y] [Module ℝ Y] [AddCommGroup G] [Module ℝ G]
    (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] G) (Δ : Y →ₗ[ℝ] G) (f : F) (e : Y) :
    Γ f - Δ (Λ f + e) = (Γ - Δ.comp Λ) f - Δ e := by
  simp only [map_add, LinearMap.sub_apply, LinearMap.comp_apply]; abel

section LinearSpecializations
variable {F Y G H₁ H₂ : Type*}
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]

/-- **Product-space `(GWCE-lin)` S-procedure**: if `‖Γ f - Δ (Λ f + e)‖ ^ 2 ≤ M` whenever
`‖T f‖ ^ 2 ≤ 1` and `‖U e‖ ^ 2 ≤ 1`, then there exist `a, b ≥ 0` with `a + b ≤ M` such that
`‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2` for all `f : F`, `e : Y`. -/
theorem exists_sProcedure_two_sq_norm_prod
    (T : F →ₗ[ℝ] H₁) (U : Y →ₗ[ℝ] H₂) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] G) (Δ : Y →ₗ[ℝ] G)
    {M : ℝ}
    (hM : ∀ (f : F) (e : Y), ‖T f‖ ^ 2 ≤ 1 → ‖U e‖ ^ 2 ≤ 1 → ‖Γ f - Δ (Λ f + e)‖ ^ 2 ≤ M) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ M ∧
      ∀ (f : F) (e : Y), ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2 := by
  obtain ⟨a, b, ha, hb, hab, hall⟩ := exists_sProcedure_two_sq_norm
    (prodObjMap Λ Γ Δ) (prodLeftMap T) (prodRightMap U) fun z hz₁ hz₂ ↦
      hM z.ofLp.1 z.ofLp.2 hz₁ hz₂
  refine ⟨a, b, ha, hb, hab, fun f e ↦ ?_⟩
  rw [← sub_apply_add_eq_sub_comp]
  exact hall (WithLp.toLp 2 (f, e))

/-- **Least dual value attainment for `(GWCE-lin)`**: when bounded above, the worst-case squared
error supremum is attained by nonnegative multipliers `(a, b)`. -/
theorem isLeast_sProcedure_two_sq_norm_prod
    (T : F →ₗ[ℝ] H₁) (U : Y →ₗ[ℝ] H₂) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] G) (Δ : Y →ₗ[ℝ] G)
    (hBdd : BddAbove {r : ℝ | ∃ (f : F) (e : Y),
      ‖T f‖ ^ 2 ≤ 1 ∧ ‖U e‖ ^ 2 ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖ ^ 2}) :
    IsLeast
      {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ (f : F) (e : Y), ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2}
      (sSup {r : ℝ | ∃ (f : F) (e : Y),
        ‖T f‖ ^ 2 ≤ 1 ∧ ‖U e‖ ^ 2 ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖ ^ 2}) := by
  have heqP :
      {r : ℝ | ∃ z : WithLp 2 (F × Y),
        ‖prodLeftMap T z‖ ^ 2 ≤ 1 ∧ ‖prodRightMap U z‖ ^ 2 ≤ 1 ∧ r = ‖prodObjMap Λ Γ Δ z‖ ^ 2} =
      {r : ℝ | ∃ (f : F) (e : Y),
        ‖T f‖ ^ 2 ≤ 1 ∧ ‖U e‖ ^ 2 ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖ ^ 2} := by
    ext r
    exact ⟨fun ⟨z, h1, h2, hr⟩ ↦ ⟨z.ofLp.1, z.ofLp.2, h1, h2, hr⟩,
      fun ⟨f, e, hf, he, hr⟩ ↦ ⟨WithLp.toLp 2 (f, e), hf, he, hr⟩⟩
  have heqD :
      {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ z : WithLp 2 (F × Y),
          ‖prodObjMap Λ Γ Δ z‖ ^ 2 ≤ a * ‖prodLeftMap T z‖ ^ 2 + b * ‖prodRightMap U z‖ ^ 2} =
      {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ (f : F) (e : Y), ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2} := by
    ext s
    refine exists₂_congr fun a b ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
      and_congr_right fun _ ↦ ⟨fun h f e ↦ ?_, fun h z ↦ ?_⟩
    · rw [← sub_apply_add_eq_sub_comp]; exact h (WithLp.toLp 2 (f, e))
    · change ‖Γ z.ofLp.1 - Δ (Λ z.ofLp.1 + z.ofLp.2)‖ ^ 2 ≤
        a * ‖T z.ofLp.1‖ ^ 2 + b * ‖U z.ofLp.2‖ ^ 2
      rw [sub_apply_add_eq_sub_comp]; exact h z.ofLp.1 z.ofLp.2
  rw [← heqP, ← heqD]
  exact isLeast_sProcedure_two_sq_norm (prodObjMap Λ Γ Δ) (prodLeftMap T) (prodRightMap U)
    (heqP.symm ▸ hBdd)

/-- **Exact `(GWCE-lin)` equality**: for any linear recovery map `Δ : Y →ₗ[ℝ] G`, the squared
global worst-case error equals the dual infimum over nonnegative multipliers `(a, b)`. -/
theorem sSup_sq_norm_prod_eq_sInf_sProcedure_two
    (T : F →ₗ[ℝ] H₁) (U : Y →ₗ[ℝ] H₂) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] G) (Δ : Y →ₗ[ℝ] G)
    (hBdd : BddAbove {r : ℝ | ∃ (f : F) (e : Y),
      ‖T f‖ ^ 2 ≤ 1 ∧ ‖U e‖ ^ 2 ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖ ^ 2}) :
    sSup {r : ℝ | ∃ (f : F) (e : Y),
      ‖T f‖ ^ 2 ≤ 1 ∧ ‖U e‖ ^ 2 ≤ 1 ∧ r = ‖Γ f - Δ (Λ f + e)‖ ^ 2} =
      sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ (f : F) (e : Y), ‖(Γ - Δ.comp Λ) f - Δ e‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U e‖ ^ 2} :=
  (isLeast_sProcedure_two_sq_norm_prod T U Λ Γ Δ hBdd).csInf_eq.symm

/-- **Single-space `(NoisyMGWCEGamma)` / `(MinGWCEasSDP)` S-procedure**: if `‖Γ f‖ ^ 2 ≤ M`
whenever `‖T f‖ ^ 2 ≤ 1` and `‖U (Λ f)‖ ^ 2 ≤ 1`, then there exist `a, b ≥ 0` with `a + b ≤ M`
such that `‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2` for all `f : F`. -/
theorem exists_sProcedure_two_sq_norm_comp
    (T : F →ₗ[ℝ] H₁) (U : Y →ₗ[ℝ] H₂) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] G)
    {M : ℝ} (hM : ∀ f : F, ‖T f‖ ^ 2 ≤ 1 → ‖U (Λ f)‖ ^ 2 ≤ 1 → ‖Γ f‖ ^ 2 ≤ M) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ a + b ≤ M ∧
      ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2 :=
  exists_sProcedure_two_sq_norm Γ T (U.comp Λ) hM

/-- **Least dual value attainment for `(NoisyMGWCEGamma)` / `(MinGWCEasSDP)`**: when bounded
above, the primal supremum is attained as the least sum `a + b` over nonnegative multipliers
`(a, b)`. -/
theorem isLeast_sProcedure_two_sq_norm_comp
    (T : F →ₗ[ℝ] H₁) (U : Y →ₗ[ℝ] H₂) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] G)
    (hBdd : BddAbove {r : ℝ | ∃ f : F, ‖T f‖ ^ 2 ≤ 1 ∧ ‖U (Λ f)‖ ^ 2 ≤ 1 ∧ r = ‖Γ f‖ ^ 2}) :
    IsLeast
      {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2}
      (sSup {r : ℝ | ∃ f : F, ‖T f‖ ^ 2 ≤ 1 ∧ ‖U (Λ f)‖ ^ 2 ≤ 1 ∧ r = ‖Γ f‖ ^ 2}) :=
  isLeast_sProcedure_two_sq_norm Γ T (U.comp Λ) hBdd

/-- **Exact `(NoisyMGWCEGamma)` / `(MinGWCEasSDP)` equality**: when bounded above, the primal
supremum over `‖T f‖ ^ 2 ≤ 1` and `‖U (Λ f)‖ ^ 2 ≤ 1` equals the dual infimum over nonnegative
multipliers `(a, b)`. -/
theorem sSup_sq_norm_comp_eq_sInf_sProcedure_two
    (T : F →ₗ[ℝ] H₁) (U : Y →ₗ[ℝ] H₂) (Λ : F →ₗ[ℝ] Y) (Γ : F →ₗ[ℝ] G)
    (hBdd : BddAbove {r : ℝ | ∃ f : F, ‖T f‖ ^ 2 ≤ 1 ∧ ‖U (Λ f)‖ ^ 2 ≤ 1 ∧ r = ‖Γ f‖ ^ 2}) :
    sSup {r : ℝ | ∃ f : F, ‖T f‖ ^ 2 ≤ 1 ∧ ‖U (Λ f)‖ ^ 2 ≤ 1 ∧ r = ‖Γ f‖ ^ 2} =
      sInf {s : ℝ | ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ s = a + b ∧
        ∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2} :=
  sSup_sq_norm_eq_sInf_sProcedure_two Γ T (U.comp Λ) hBdd

end LinearSpecializations

/-- **Adjoint quadratic-form equivalence for `(NoisyMGWCEGamma)` / `(MinGWCEasSDP)`**: on complete
Hilbert spaces, `‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2` holds for all `f : F` if and only
if `⟪(Γ.adjoint ∘L Γ) f, f⟫_ℝ ≤`
`⟪(a • (T.adjoint ∘L T) + b • (Λ.adjoint ∘L U.adjoint ∘L U ∘L Λ)) f, f⟫_ℝ`
for all `f : F`. -/
theorem forall_sq_norm_comp_le_iff_adjoint {F Y G H₁ H₂ : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [CompleteSpace H₂]
    (T : F →L[ℝ] H₁) (U : Y →L[ℝ] H₂) (Λ : F →L[ℝ] Y) (Γ : F →L[ℝ] G) (a b : ℝ) :
    (∀ f : F, ‖Γ f‖ ^ 2 ≤ a * ‖T f‖ ^ 2 + b * ‖U (Λ f)‖ ^ 2) ↔
      ∀ f : F,
        ⟪(Γ.adjoint ∘L Γ) f, f⟫_ℝ ≤
          ⟪(a • (T.adjoint ∘L T) + b • (Λ.adjoint ∘L U.adjoint ∘L U ∘L Λ)) f, f⟫_ℝ := by
  refine forall_congr' fun f ↦ ?_
  have hG : ⟪(Γ.adjoint ∘L Γ) f, f⟫_ℝ = ‖Γ f‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have hT : ⟪(T.adjoint ∘L T) f, f⟫_ℝ = ‖T f‖ ^ 2 := by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  have hU : ⟪(Λ.adjoint ∘L U.adjoint ∘L U ∘L Λ) f, f⟫_ℝ = ‖U (Λ f)‖ ^ 2 := by
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      real_inner_self_eq_norm_sq]
  rw [hG, add_apply, smul_apply, smul_apply, inner_add_left, inner_smul_left, inner_smul_left,
    conj_trivial, conj_trivial, hT, hU]

end OptimalRecoverySpecializations

end Papers.arxiv_2609_38749
