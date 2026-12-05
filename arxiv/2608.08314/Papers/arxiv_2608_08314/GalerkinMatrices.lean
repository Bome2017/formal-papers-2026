module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chien V. Le and Kristof Cools,
   "Suppressing Low-Frequency Cancellation Errors in Far-Field Computation with the MFIE,
   Müller, and Multitrace Müller Integral Equations", arXiv:2608.08314 (v1),
   https://arxiv.org/abs/2608.08314. Original paper copyright (c) 2026 Chien V. Le and Kristof
   Cools, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.BoundaryElement.BlockScaling
public import Papers.arxiv_2608_08314.IntegralOperators

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Tactic.FinCases

/-!
# Mixed Petrov--Galerkin Discretizations, Block Scaling, and Orthogonality

Formalization of the mixed Petrov--Galerkin and rotated-RWG Galerkin matrices, right-hand side
vectors, $\mathcal{O}(\omega^2)$ and $\mathcal{O}(\omega)$ static-extracted block scalings,
and weak surface-divergence orthogonality (`eq:loop_rhs`, line 694--699) in `arXiv:2608.08314v1`.

## Main declarations

* `Papers.arxiv_2608_08314.skewGalerkinMatrix`,
  `Papers.arxiv_2608_08314.skewRhsVector`,
  `Papers.arxiv_2608_08314.rotatedRwgTest`,
  `Papers.arxiv_2608_08314.skewSurfacePairing_rotatedRwgTest_left`,
  `Papers.arxiv_2608_08314.skewGalerkinMatrix_mul_right`,
  `Papers.arxiv_2608_08314.transpose_mul_skewGalerkinMatrix`,
  `Papers.arxiv_2608_08314.hasBlockScaling3_mfieMatrixExt`,
  `Papers.arxiv_2608_08314.hasBlockScaling3_singleLayerMatrixExt`.
* `Papers.arxiv_2608_08314.HasWeakSurfaceDiv`,
  `Papers.arxiv_2608_08314.skewSurfacePairing_cross_grad_eq_zero`,
  `Papers.arxiv_2608_08314.skewSurfacePairing_cross_planeWaveH_eq_extracted`,
  `Papers.arxiv_2608_08314.isBigO_skewSurfacePairing_cross_planeWaveH`.

## Source correspondence

* `arXiv_qHP_MFIE_Mueller.tex`:
  * Section II.A, lines 198–217:
    `skewGalerkinMatrix`, `skewRhsVector`, `rotatedRwgTest`,
    `skewSurfacePairing_rotatedRwgTest_left`.
  * Section II.B, lines 290–355: `skewGalerkinMatrix_mul_right`, `transpose_mul_skewGalerkinMatrix`.
  * Section V.A–B, lines 660–735: `hasBlockScaling3_mfieMatrixExt`,
    `hasBlockScaling3_singleLayerMatrixExt`, `HasWeakSurfaceDiv`,
    `skewSurfacePairing_cross_grad_eq_zero`, `skewSurfacePairing_cross_planeWaveH_eq_extracted`,
    `isBigO_skewSurfacePairing_cross_planeWaveH`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_08314

open Asymptotics BoundaryElement Filter MeasureTheory Set
open scoped Matrix Topology

/-! ### Mixed Petrov--Galerkin Discretizations -/

section GalerkinDiscretizations

/-- Skew-symmetric Galerkin matrix $M_{mk} = \langle g_m, f_k \rangle_{\times, \sigma}$. -/
noncomputable def skewGalerkinMatrix {α β : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) :
    Matrix α β ℂ :=
  Matrix.of fun m k ↦ skewSurfacePairing σ n (g m) (f k)

/-- Definitional expansion of `skewGalerkinMatrix`. -/
lemma skewGalerkinMatrix_def {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) :
    skewGalerkinMatrix σ n g f = Matrix.of fun m k ↦ skewSurfacePairing σ n (g m) (f k) := by rfl

/-- Entry evaluation of `skewGalerkinMatrix`. -/
@[simp, grind =]
theorem skewGalerkinMatrix_apply {α β : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (m : α) (k : β) :
    skewGalerkinMatrix σ n g f m k = skewSurfacePairing σ n (g m) (f k) := by rfl

/-- Skew-symmetric Galerkin right-hand side vector
$b_m = \langle g_m, r \rangle_{\times, \sigma}$. -/
noncomputable def skewRhsVector {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (rhs : Euclid3 → Vec3C) : α → ℂ :=
  fun m ↦ skewSurfacePairing σ n (g m) rhs

/-- Definitional expansion of `skewRhsVector`. -/
lemma skewRhsVector_def {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (rhs : Euclid3 → Vec3C) :
    skewRhsVector σ n g rhs = fun m ↦ skewSurfacePairing σ n (g m) rhs := by rfl

/-- Entry evaluation of `skewRhsVector`. -/
@[simp, grind =]
theorem skewRhsVector_apply {α : Type*} (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (rhs : Euclid3 → Vec3C) (m : α) :
    skewRhsVector σ n g rhs m = skewSurfacePairing σ n (g m) rhs := by rfl

/-- Classical rotated-RWG test function $n(x) \times f_m(x)$. -/
noncomputable def rotatedRwgTest {α : Type*} (n : Euclid3 → Euclid3)
    (f : α → Euclid3 → Vec3C) (m : α) (x : Euclid3) : Vec3C :=
  crossVec3C (realToVec3C (n x)) (f m x)

/-- Definitional expansion of `rotatedRwgTest`. -/
lemma rotatedRwgTest_def {α : Type*} (n : Euclid3 → Euclid3)
    (f : α → Euclid3 → Vec3C) (m : α) (x : Euclid3) :
    rotatedRwgTest n f m x = crossVec3C (realToVec3C (n x)) (f m x) := by rfl

/-- Pointwise evaluation of `rotatedRwgTest`. -/
@[simp, grind =]
theorem rotatedRwgTest_apply {α : Type*} (n : Euclid3 → Euclid3)
    (f : α → Euclid3 → Vec3C) (m : α) (x : Euclid3) :
    rotatedRwgTest n f m x = crossVec3C (realToVec3C (n x)) (f m x) := by rfl

/-- For unit normal $n$ and tangential $f_m$, testing with `rotatedRwgTest n f m` evaluates to
$-\int f_m(x) \cdot h(x)\,d\sigma(x)$. -/
theorem skewSurfacePairing_rotatedRwgTest_left {α : Type*} (σ : Measure Euclid3)
    (n : Euclid3 → Euclid3) (f : α → Euclid3 → Vec3C) (m : α) (h : Euclid3 → Vec3C)
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (f m x) = 0) :
    skewSurfacePairing σ n (rotatedRwgTest n f m) h = -∫ x, dotVec3C (f m x) (h x) ∂σ := by
  rw [skewSurfacePairing_def, ← integral_neg]
  refine integral_congr_ae (hn.and htan |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
  dsimp only
  rw [rotatedRwgTest_apply, crossVec3C_crossVec3C_of_orthogonal hnx htx, dotVec3C_neg_left]

private lemma dotVec3C_sum_right {γ : Type*} (s : Finset γ) (u : Vec3C) (v : γ → Vec3C) :
    dotVec3C u (∑ l ∈ s, v l) = ∑ l ∈ s, dotVec3C u (v l) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotVec3C_zero_right]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dotVec3C_add_right, ih]

private lemma dotVec3C_sum_left {γ : Type*} (s : Finset γ) (u : γ → Vec3C) (v : Vec3C) :
    dotVec3C (∑ l ∈ s, u l) v = ∑ l ∈ s, dotVec3C (u l) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [dotVec3C_zero_left]
  | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, dotVec3C_add_left, ih]

/-- Right basis-change action on Galerkin matrices: $G(g, f) D = G(g, D^\top f)$. -/
theorem skewGalerkinMatrix_mul_right {α β γ : Type*} [Fintype γ]
    (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : α → Euclid3 → Vec3C) (f : γ → Euclid3 → Vec3C) (D : Matrix γ β ℂ)
    (hint : ∀ m l,
      Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g m x)) (f l x)) σ) :
    skewGalerkinMatrix σ n g f * D =
      skewGalerkinMatrix σ n g (fun k x ↦ ∑ l : γ, D l k • f l x) := by
  ext m k
  simp only [Matrix.mul_apply, skewGalerkinMatrix_apply, skewSurfacePairing_def]
  have hdot : ∀ x : Euclid3,
      dotVec3C (crossVec3C (realToVec3C (n x)) (g m x)) (∑ l : γ, D l k • f l x) =
        ∑ l : γ, D l k * dotVec3C (crossVec3C (realToVec3C (n x)) (g m x)) (f l x) := by
    intro x
    rw [dotVec3C_sum_right]
    refine Finset.sum_congr rfl fun l _ ↦ dotVec3C_smul_right _ _ _
  simp_rw [hdot]
  rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ (hint m l).const_mul (D l k)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul, mul_comm]

/-- Left basis-change action on Galerkin matrices:
$\widetilde{D}^\top G(g, f) = G(\widetilde{D}^\top g, f)$. -/
theorem transpose_mul_skewGalerkinMatrix {α β γ : Type*} [Fintype γ]
    (σ : Measure Euclid3) (n : Euclid3 → Euclid3)
    (g : γ → Euclid3 → Vec3C) (f : β → Euclid3 → Vec3C) (Dtilde : Matrix γ α ℂ)
    (hint : ∀ l k,
      Integrable (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g l x)) (f k x)) σ) :
    Dtildeᵀ * skewGalerkinMatrix σ n g f =
      skewGalerkinMatrix σ n (fun m x ↦ ∑ l : γ, Dtilde l m • g l x) f := by
  classical
  ext m k
  simp only [Matrix.mul_apply, Matrix.transpose_apply, skewGalerkinMatrix_apply,
    skewSurfacePairing_def]
  have hdot : ∀ x : Euclid3,
      dotVec3C (crossVec3C (realToVec3C (n x)) (∑ l : γ, Dtilde l m • g l x)) (f k x) =
        ∑ l : γ, Dtilde l m * dotVec3C (crossVec3C (realToVec3C (n x)) (g l x)) (f k x) := by
    intro x
    have hsum : crossVec3C (realToVec3C (n x)) (∑ l : γ, Dtilde l m • g l x) =
        ∑ l : γ, Dtilde l m • crossVec3C (realToVec3C (n x)) (g l x) := by
      induction (Finset.univ : Finset γ) using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, crossVec3C_add_right, ih,
            crossVec3C_smul_right]
    rw [hsum, dotVec3C_sum_left]
    refine Finset.sum_congr rfl fun l _ ↦ dotVec3C_smul_left _ _ _
  simp_rw [hdot]
  rw [MeasureTheory.integral_finsetSum _ fun l _ ↦ (hint l k).const_mul (Dtilde l m)]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [integral_const_mul]

private lemma l2OpNorm_le_sum_norm {m n : Type*} [Fintype m] [Fintype n] (B : Matrix m n ℂ) :
    l2OpNorm B ≤ ∑ i : m, ∑ j : n, ‖B i j‖ := by
  classical
  open Matrix.Norms.L2Operator in
  rw [l2OpNorm_eq_norm, Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _) fun x ↦ ?_
  have hx : WithLp.toLp 2 (B *ᵥ x.ofLp) =
      ∑ i : m, ((B *ᵥ x.ofLp) i) • EuclideanSpace.single i (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  change ‖WithLp.toLp 2 (B *ᵥ x.ofLp)‖ ≤ (∑ i : m, ∑ j : n, ‖B i j‖) * ‖x‖
  rw [hx]
  calc ‖∑ i : m, ((B *ᵥ x.ofLp) i) • EuclideanSpace.single i (1 : ℂ)‖
      ≤ ∑ i : m, ‖((B *ᵥ x.ofLp) i) • EuclideanSpace.single i (1 : ℂ)‖ := norm_sum_le _ _
    _ = ∑ i : m, ‖∑ j : n, B i j * x j‖ := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Matrix.mulVec, dotProduct]
    _ ≤ ∑ i : m, (∑ j : n, ‖B i j‖) * ‖x‖ := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        calc ‖∑ j : n, B i j * x j‖
            ≤ ∑ j : n, ‖B i j * x j‖ := norm_sum_le _ _
          _ ≤ ∑ j : n, ‖B i j‖ * ‖x‖ := Finset.sum_le_sum fun j _ ↦ by
              rw [norm_mul]; gcongr; exact PiLp.norm_apply_le x j
          _ = (∑ j : n, ‖B i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm
    _ = (∑ i : m, ∑ j : n, ‖B i j‖) * ‖x‖ := (Finset.sum_mul _ _ _).symm

private lemma isBigO_finsetSum {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    {A : ι → ℝ → E} {g : ℝ → ℝ} {l : Filter ℝ}
    (hA : ∀ i ∈ s, A i =O[l] g) :
    (fun ω ↦ ∑ i ∈ s, A i ω) =O[l] g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Asymptotics.isBigO_zero]
  | insert a t ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hA a (Finset.mem_insert_self a t)).add
        (ih fun i hi ↦ hA i (Finset.mem_insert_of_mem hi))

private lemma l2OpNorm_submatrix_mul_isBigO {u v γ δ α β : Type*}
    [Fintype u] [Fintype v] [Fintype γ] [Fintype δ]
    (L : Matrix α γ ℂ) (R : Matrix δ β ℂ) {A : ℝ → Matrix γ δ ℂ} {p : ℤ}
    (hentry : ∀ a b, (fun ω ↦ (L * A ω * R) a b) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p)
    (r : u → α) (c : v → β) :
    (fun ω ↦ l2OpNorm ((L * A ω * R).submatrix r c)) =O[nhdsWithin 0 (Set.Ioi 0)]
      fun ω ↦ ω ^ p := by
  have hsum : (fun ω ↦ ∑ i : u, ∑ j : v, ‖(L * A ω * R) (r i) (c j)‖)
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p :=
    isBigO_finsetSum _ fun i _ ↦ isBigO_finsetSum _ fun j _ ↦ (hentry (r i) (c j)).norm_left
  exact (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun ω ↦ by
    rw [one_mul, Real.norm_of_nonneg (l2OpNorm_nonneg _),
      Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)]
    exact l2OpNorm_le_sum_norm _)).trans hsum

private lemma hasBlockScaling3_of_entry_isBigO {α₁ α₂ α₃ β₁ β₂ β₃ γ δ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype γ] [Fintype δ]
    (L : Matrix (α₁ ⊕ α₂ ⊕ α₃) γ ℂ) (R : Matrix δ (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    {A : ℝ → Matrix γ δ ℂ} {p : ℤ}
    (hA : ∀ m k, (fun ω ↦ A ω m k) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p) :
    HasBlockScaling3 (fun ω ↦ L * A ω * R) (fun _ _ ↦ p) := by
  have hentry : ∀ a b,
      (fun ω ↦ (L * A ω * R) a b) =O[nhdsWithin 0 (Set.Ioi 0)] fun ω ↦ ω ^ p := by
    intro a b
    simp only [Matrix.mul_apply, Finset.sum_mul]
    refine isBigO_finsetSum _ fun k _ ↦ isBigO_finsetSum _ fun m _ ↦ ?_
    have hmul := (hA m k).const_mul_left (L a m * R k b)
    refine hmul.congr' (Filter.Eventually.of_forall fun ω ↦ ?_) Filter.EventuallyEq.rfl
    dsimp only; ring
  have h300 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
      block300 M = M.submatrix Sum.inl Sum.inl := by ext; simp
  have h301 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
      block301 M = M.submatrix Sum.inl (Sum.inr ∘ Sum.inl) := by ext; simp
  have h302 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
      block302 M = M.submatrix Sum.inl (Sum.inr ∘ Sum.inr) := by ext; simp
  have h310 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
      block310 M = M.submatrix (Sum.inr ∘ Sum.inl) Sum.inl := by ext; simp
  have h311 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
      block311 M = M.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inl) := by ext; simp
  have h312 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
      block312 M = M.submatrix (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr) := by ext; simp
  have h320 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
      block320 M = M.submatrix (Sum.inr ∘ Sum.inr) Sum.inl := by ext; simp
  have h321 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
      block321 M = M.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inl) := by ext; simp
  have h322 (M : Matrix (α₁ ⊕ α₂ ⊕ α₃) (β₁ ⊕ β₂ ⊕ β₃) ℂ) :
      block322 M = M.submatrix (Sum.inr ∘ Sum.inr) (Sum.inr ∘ Sum.inr) := by ext; simp
  rw [hasBlockScaling3_iff]
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp only [block3Norm_def, h300, h301, h302, h310, h311, h312, h320, h321, h322] <;>
    exact l2OpNorm_submatrix_mul_isBigO L R hentry _ _

/-- Quadratic block scaling $\mathcal{O}(\omega^2)$ for the static-extracted MFIE Galerkin matrix
under arbitrary $\omega$-independent basis transformations $L, R$. -/
theorem hasBlockScaling3_mfieMatrixExt {α₁ α₂ α₃ β₁ β₂ β₃ γ δ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype γ] [Fintype δ]
    (σ : Measure Euclid3) (n : Euclid3 → Euclid3) {c : ℝ} (hc : 0 < c)
    (L : Matrix (α₁ ⊕ α₂ ⊕ α₃) γ ℂ) (R : Matrix δ (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    (g : γ → Euclid3 → Vec3C) (f : δ → Euclid3 → Vec3C)
    (hg : ∀ m, Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖) σ)
    (hf : ∀ k, Integrable (f k) σ) :
    HasBlockScaling3
      (fun ω ↦ L * skewGalerkinMatrix σ n g (fun k ↦ mfieOpExt σ n ((ω / c : ℝ) : ℂ) (f k)) * R)
      (fun _ _ ↦ 2) := by
  refine hasBlockScaling3_of_entry_isBigO L R fun m k ↦ ?_
  let C : ℝ := (2 / (8 * Real.pi * c ^ 2) * ∫ y, ‖f k y‖ ∂σ) * ∫ x, ‖n x‖ ^ 2 * ‖g m x‖ ∂σ
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [skewGalerkinMatrix_apply, skewSurfacePairing_def,
    Real.norm_of_nonneg (by positivity : 0 ≤ ω ^ (2 : ℤ)), zpow_two]
  calc ‖∫ x, dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
          (mfieOpExt σ n ((ω / c : ℝ) : ℂ) (f k) x) ∂σ‖
      ≤ ∫ x, ‖dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
          (mfieOpExt σ n ((ω / c : ℝ) : ℂ) (f k) x)‖ ∂σ := norm_integral_le_integral_norm _
    _ ≤ ∫ x, (2 * ((ω / c) ^ 2 / (8 * Real.pi)) * ∫ y, ‖f k y‖ ∂σ) *
          (‖n x‖ ^ 2 * ‖g m x‖) ∂σ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          ((hg m).const_mul _) (Filter.Eventually.of_forall fun x ↦ ?_)
        calc ‖dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
                (mfieOpExt σ n ((ω / c : ℝ) : ℂ) (f k) x)‖
            ≤ ‖crossVec3C (realToVec3C (n x)) (g m x)‖ *
                ‖mfieOpExt σ n ((ω / c : ℝ) : ℂ) (f k) x‖ := norm_dotVec3C_le _ _
          _ ≤ (‖n x‖ * ‖g m x‖) *
                (2 * ‖n x‖ * ((ω / c) ^ 2 / (8 * Real.pi)) * ∫ y, ‖f k y‖ ∂σ) := by
              gcongr
              · simpa [norm_realToVec3C] using MeasureTheory.norm_crossVec3C_le
                  (realToVec3C (n x)) (g m x)
              · exact norm_mfieOpExt_le σ n (ω / c) (hf k) x
          _ = (2 * ((ω / c) ^ 2 / (8 * Real.pi)) * ∫ y, ‖f k y‖ ∂σ) *
                (‖n x‖ ^ 2 * ‖g m x‖) := by ring
    _ = C * (ω * ω) := by
        rw [integral_const_mul]; dsimp only [C]; field_simp [hc.ne', Real.pi_ne_zero]

/-- Linear block scaling $\mathcal{O}(\omega)$ for the static-extracted single-layer Galerkin matrix
under arbitrary $\omega$-independent basis transformations $L, R$. -/
theorem hasBlockScaling3_singleLayerMatrixExt {α₁ α₂ α₃ β₁ β₂ β₃ γ δ : Type*}
    [Fintype α₁] [Fintype α₂] [Fintype α₃] [Fintype β₁] [Fintype β₂] [Fintype β₃]
    [Fintype γ] [Fintype δ]
    (σ : Measure Euclid3) (n : Euclid3 → Euclid3) {c : ℝ} (hc : 0 < c)
    (L : Matrix (α₁ ⊕ α₂ ⊕ α₃) γ ℂ) (R : Matrix δ (β₁ ⊕ β₂ ⊕ β₃) ℂ)
    (g : γ → Euclid3 → Vec3C) (f : δ → Euclid3 → Vec3C) (divF : δ → Euclid3 → ℂ)
    (hg : ∀ m, Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖) σ)
    (hf : ∀ k, AEStronglyMeasurable (f k) σ)
    (hdiv : ∀ k, Integrable (divF k) σ)
    (hvec : ∀ m k,
      Integrable (fun x ↦ ‖n x‖ ^ 2 * ‖g m x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ) σ) :
    HasBlockScaling3
      (fun ω ↦ L * skewGalerkinMatrix σ n g
        (fun k ↦ singleLayerOpExt σ n ((ω / c : ℝ) : ℂ) (f k) (divF k)) * R)
      (fun _ _ ↦ 1) := by
  refine hasBlockScaling3_of_entry_isBigO L R fun m k ↦ ?_
  let I₁ : ℝ := ∫ x, ‖n x‖ ^ 2 * ‖g m x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ ∂σ
  let I₂ : ℝ := ((∫ y, ‖divF k y‖ ∂σ) / (8 * Real.pi)) * ∫ x, ‖n x‖ ^ 2 * ‖g m x‖ ∂σ
  refine Asymptotics.IsBigO.of_bound ((I₁ + I₂) / c) (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [skewGalerkinMatrix_apply, skewSurfacePairing_def, Real.norm_eq_abs, zpow_one]
  calc ‖∫ x, dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
          (singleLayerOpExt σ n ((ω / c : ℝ) : ℂ) (f k) (divF k) x) ∂σ‖
      ≤ ∫ x, ‖dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
          (singleLayerOpExt σ n ((ω / c : ℝ) : ℂ) (f k) (divF k) x)‖ ∂σ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, (|ω| / c) * (‖n x‖ ^ 2 * ‖g m x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ +
          ((∫ y, ‖divF k y‖ ∂σ) / (8 * Real.pi)) * (‖n x‖ ^ 2 * ‖g m x‖)) ∂σ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (((hvec m k).add ((hg m).const_mul _)).const_mul _)
          (Filter.Eventually.of_forall fun x ↦ ?_)
        have hv := norm_singleLayerVecPot_le σ n (ω / c) (hf k) x
        have hs := norm_singleLayerScalarPotExt_le σ n (ω / c) (hdiv k) x
        have hcross : ‖crossVec3C (realToVec3C (n x)) (g m x)‖ ≤ ‖n x‖ * ‖g m x‖ := by
          simpa [norm_realToVec3C] using
            MeasureTheory.norm_crossVec3C_le (realToVec3C (n x)) (g m x)
        calc ‖dotVec3C (crossVec3C (realToVec3C (n x)) (g m x))
                (singleLayerOpExt σ n ((ω / c : ℝ) : ℂ) (f k) (divF k) x)‖
            ≤ ‖crossVec3C (realToVec3C (n x)) (g m x)‖ *
                ‖singleLayerOpExt σ n ((ω / c : ℝ) : ℂ) (f k) (divF k) x‖ := norm_dotVec3C_le _ _
          _ ≤ (‖n x‖ * ‖g m x‖) *
                (|ω / c| * ‖n x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ +
                  ‖n x‖ * (|ω / c| / (8 * Real.pi)) * ∫ y, ‖divF k y‖ ∂σ) := by
              gcongr
              rw [singleLayerOpExt_def]
              exact (norm_add_le _ _).trans (add_le_add hv hs)
          _ = (|ω| / c) * (‖n x‖ ^ 2 * ‖g m x‖ * ∫ y, ‖staticGreen x y • f k y‖ ∂σ +
                ((∫ y, ‖divF k y‖ ∂σ) / (8 * Real.pi)) * (‖n x‖ ^ 2 * ‖g m x‖)) := by
              rw [abs_div, abs_of_pos hc]; ring
    _ = ((I₁ + I₂) / c) * |ω| := by
        rw [integral_const_mul, integral_add (hvec m k) ((hg m).const_mul _), integral_const_mul]
        dsimp only [I₁, I₂]; ring

end GalerkinDiscretizations

/-! ### Weak Surface Divergence and Orthogonality (`eq:loop_rhs`) -/

section SurfaceDivOrthogonality

/-- Weak surface divergence on $(\mathbb{R}^3, \sigma)$: $\mathbf{g}$ has weak surface
divergence `divG` if
$\int \mathbf{g} \cdot \nabla\phi\,d\sigma = -\int \phi\,\mathrm{div}_\Gamma\mathbf{g}\,d\sigma$
for every $C^1$ scalar test function $\phi$. -/
def HasWeakSurfaceDiv (σ : Measure Euclid3) (g : Euclid3 → Vec3C) (divG : Euclid3 → ℂ) : Prop :=
  ∀ φ : Euclid3 → ℂ, ContDiff ℝ 1 φ →
    Integrable (fun x ↦ dotVec3C (g x) (classicalGradScalar3C φ x)) σ →
    Integrable (fun x ↦ φ x * divG x) σ →
    ∫ x, dotVec3C (g x) (classicalGradScalar3C φ x) ∂σ = -∫ x, φ x * divG x ∂σ

/-- Definitional characterization of `HasWeakSurfaceDiv`. -/
lemma hasWeakSurfaceDiv_def (σ : Measure Euclid3) (g : Euclid3 → Vec3C) (divG : Euclid3 → ℂ) :
    HasWeakSurfaceDiv σ g divG ↔
      ∀ φ : Euclid3 → ℂ, ContDiff ℝ 1 φ →
        Integrable (fun x ↦ dotVec3C (g x) (classicalGradScalar3C φ x)) σ →
        Integrable (fun x ↦ φ x * divG x) σ →
        ∫ x, dotVec3C (g x) (classicalGradScalar3C φ x) ∂σ = -∫ x, φ x * divG x ∂σ := by rfl

/-- Surface-divergence orthogonality (`arXiv:2608.08314v1` line 694):
$\langle \mathbf{g}, \mathbf{n} \times \nabla \phi \rangle_{\times, \sigma} = 0$
for any tangential weakly surface-divergence-free $\mathbf{g}$ and $C^1$ potential $\phi$. -/
theorem skewSurfacePairing_cross_grad_eq_zero {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g : Euclid3 → Vec3C} {φ : Euclid3 → ℂ}
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g x) = 0)
    (hdiv : HasWeakSurfaceDiv σ g 0)
    (hφ : ContDiff ℝ 1 φ)
    (hint : Integrable (fun x ↦ dotVec3C (g x) (classicalGradScalar3C φ x)) σ) :
    skewSurfacePairing σ n g
      (fun x ↦ crossVec3C (realToVec3C (n x)) (classicalGradScalar3C φ x)) = 0 := by
  have heq : skewSurfacePairing σ n g
      (fun x ↦ crossVec3C (realToVec3C (n x)) (classicalGradScalar3C φ x)) =
      ∫ x, dotVec3C (g x) (classicalGradScalar3C φ x) ∂σ := by
    rw [skewSurfacePairing_def]
    refine integral_congr_ae (hn.and htan |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
    exact dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx
  rw [heq, hdiv φ hφ hint (by simp)]
  simp

private noncomputable def realToVec3CLM_gal : Euclid3 →L[ℝ] Vec3C :=
  { toLinearMap :=
      { toFun := realToVec3C
        map_add' := fun a b ↦ by ext j; simp
        map_smul' := fun r a ↦ by ext j; simp }
    cont := (PiLp.continuous_toLp 2 fun _ : Fin 3 ↦ ℂ).comp (continuous_pi fun j ↦
      Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ j)) }

private noncomputable def dotVec3CLM_gal (w : Vec3C) : Vec3C →L[ℂ] ℂ :=
  ∑ j : Fin 3, ((EuclideanSpace.proj j : Vec3C →L[ℂ] ℂ).smulRight (w j))

private lemma dotVec3CLM_gal_apply (w v : Vec3C) : dotVec3CLM_gal w v = dotVec3C v w := by
  simp only [dotVec3CLM_gal, dotVec3C_def, FunLike.coe_sum, Finset.sum_apply,
    ContinuousLinearMap.smulRight_apply, EuclideanSpace.coe_proj, smul_eq_mul]

/-- Static-extraction identity for plane-wave magnetic excitation (`eq:loop_rhs`, line 694--699):
for tangential weakly solenoidal $\mathbf{g}$,
$\langle \mathbf{g}, \mathbf{n} \times \mathbf{h}^{\mathrm{inc}} \rangle_{\times, \sigma}$
matches
$\langle \mathbf{g}, \mathbf{n} \times
\mathbf{h}_{\mathrm{ext}}^{\mathrm{inc}} \rangle_{\times, \sigma}$. -/
theorem skewSurfacePairing_cross_planeWaveH_eq_extracted (μ₀ ε₀ ω : ℝ) (kHat : Euclid3)
    (p : Vec3C) {σ : Measure Euclid3} {n : Euclid3 → Euclid3} {g : Euclid3 → Vec3C}
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g x) = 0)
    (hdiv : HasWeakSurfaceDiv σ g 0)
    (hg : Integrable g σ) :
    skewSurfacePairing σ n g
        (fun x ↦ crossVec3C (realToVec3C (n x)) (planeWaveH μ₀ ε₀ ω kHat p x)) =
      skewSurfacePairing σ n g
        (fun x ↦ crossVec3C (realToVec3C (n x)) (extractedPlaneWaveH μ₀ ε₀ ω kHat p x)) := by
  let h0 : Vec3C := Real.sqrt (ε₀ / μ₀) • crossVec3C (realToVec3C kHat) p
  have hlin : ContDiff ℝ 1 (linearScalarPotential h0) := by
    let L : Euclid3 →L[ℝ] ℂ := (dotVec3CLM_gal h0).restrictScalars ℝ |>.comp realToVec3CLM_gal
    have hL : linearScalarPotential h0 = L := by
      ext x
      change linearScalarPotential h0 x = dotVec3CLM_gal h0 (realToVec3CLM_gal x)
      rw [linearScalarPotential_def, dotVec3CLM_gal_apply, dotVec3C_comm]
      rfl
    rw [hL]
    exact L.contDiff
  have hint0 : Integrable
      (fun x ↦ dotVec3C (g x) (classicalGradScalar3C (linearScalarPotential h0) x)) σ := by
    simp_rw [classicalGradScalar3C_linearScalarPotential]
    have hdot := (dotVec3CLM_gal h0).integrable_comp hg
    exact hdot.congr (Filter.Eventually.of_forall fun x ↦ dotVec3CLM_gal_apply h0 (g x))
  have hpair0 : skewSurfacePairing σ n g (fun x ↦ crossVec3C (realToVec3C (n x)) h0) = 0 := by
    simpa only [classicalGradScalar3C_linearScalarPotential] using
      skewSurfacePairing_cross_grad_eq_zero hn htan hdiv hlin hint0
  have hint_const : Integrable
      (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x))
        (crossVec3C (realToVec3C (n x)) h0)) σ := by
    refine hint0.congr (hn.and htan |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
    dsimp only
    rw [classicalGradScalar3C_linearScalarPotential,
      dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx]
  have hint_pw : Integrable
      (fun x ↦ dotVec3C (crossVec3C (realToVec3C (n x)) (g x))
        (crossVec3C (realToVec3C (n x)) (planeWaveH μ₀ ε₀ ω kHat p x))) σ := by
    have hdot_pw : Integrable (fun x ↦ dotVec3C (g x) (planeWaveH μ₀ ε₀ ω kHat p x)) σ := by
      let phase : Euclid3 → ℂ := fun x ↦
        Complex.exp (-Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ))
      have hphase_cont : Continuous phase := by fun_prop
      have hpw_eq (x : Euclid3) : planeWaveH μ₀ ε₀ ω kHat p x = phase x • h0 := by
        rw [planeWaveH_def]
        dsimp only [phase, h0]
        rw [← Complex.coe_smul, smul_smul, mul_comm]
      have hdot_eq : (fun x ↦ dotVec3C (g x) (planeWaveH μ₀ ε₀ ω kHat p x)) =
          fun x ↦ phase x * dotVec3C (g x) h0 := by
        ext x
        rw [hpw_eq x, dotVec3C_smul_right]
      have hmeas : AEStronglyMeasurable
          (fun x ↦ dotVec3C (g x) (planeWaveH μ₀ ε₀ ω kHat p x)) σ := by
        rw [hdot_eq]
        exact hphase_cont.aestronglyMeasurable.mul
          (((dotVec3CLM_gal h0).integrable_comp hg).aestronglyMeasurable.congr
            (Filter.Eventually.of_forall fun x ↦ dotVec3CLM_gal_apply h0 (g x)))
      refine (hg.norm.const_mul ‖h0‖).mono' hmeas (Filter.Eventually.of_forall fun x ↦ ?_)
      rw [congrFun hdot_eq x, norm_mul]
      have hph : ‖phase x‖ = 1 := by
        dsimp only [phase]
        rw [show -Complex.I * (wavenumber μ₀ ε₀ ω : ℂ) * (inner ℝ kHat x : ℂ) =
            ((-(wavenumber μ₀ ε₀ ω * inner ℝ kHat x) : ℝ) : ℂ) * Complex.I by push_cast; ring]
        exact Complex.norm_exp_ofReal_mul_I _
      rw [hph, one_mul, mul_comm ‖h0‖]
      exact norm_dotVec3C_le (g x) h0
    refine hdot_pw.congr (hn.and htan |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
    exact (dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx).symm
  have hsub : (fun x ↦ crossVec3C (realToVec3C (n x)) (extractedPlaneWaveH μ₀ ε₀ ω kHat p x)) =
      fun x ↦ crossVec3C (realToVec3C (n x)) (planeWaveH μ₀ ε₀ ω kHat p x) -
        crossVec3C (realToVec3C (n x)) h0 := by
    ext x
    rw [← crossVec3C_sub_right, planeWaveH_sub_static]
  rw [hsub, skewSurfacePairing_sub_right hint_pw hint_const, hpair0, sub_zero]

/-- Low-frequency $\mathcal{O}(\omega)$ scaling of the solenoidal right-hand side pairing
(`eq:loop_rhs`, line 699):
$\langle \mathbf{g}, \mathbf{n} \times \mathbf{h}^{\mathrm{inc}} \rangle_{\times, \sigma} =
\mathcal{O}(\omega)$. -/
theorem isBigO_skewSurfacePairing_cross_planeWaveH (μ₀ ε₀ : ℝ) {kHat : Euclid3}
    (hk : ‖kHat‖ = 1) (p : Vec3C) {σ : Measure Euclid3} {n : Euclid3 → Euclid3}
    {g : Euclid3 → Vec3C}
    (hn : ∀ᵐ x ∂σ, ‖n x‖ = 1)
    (htan : ∀ᵐ x ∂σ, dotVec3C (realToVec3C (n x)) (g x) = 0)
    (hdiv : HasWeakSurfaceDiv σ g 0)
    (hg : Integrable g σ)
    (hgm : Integrable (fun x ↦ ‖g x‖ * ‖x‖) σ) :
    (fun ω : ℝ ↦ skewSurfacePairing σ n g
        (fun x ↦ crossVec3C (realToVec3C (n x)) (planeWaveH μ₀ ε₀ ω kHat p x)))
      =O[nhdsWithin 0 (Set.Ioi 0)] fun ω : ℝ ↦ ω := by
  let C : ℝ := Real.sqrt (μ₀ * ε₀) * Real.sqrt (ε₀ / μ₀) * ‖p‖ * ∫ x, ‖g x‖ * ‖x‖ ∂σ
  refine Asymptotics.IsBigO.of_bound C (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [skewSurfacePairing_cross_planeWaveH_eq_extracted μ₀ ε₀ ω kHat p hn htan hdiv hg,
    skewSurfacePairing_def, Real.norm_eq_abs]
  have heq : skewSurfacePairing σ n g
      (fun x ↦ crossVec3C (realToVec3C (n x)) (extractedPlaneWaveH μ₀ ε₀ ω kHat p x)) =
      ∫ x, dotVec3C (g x) (extractedPlaneWaveH μ₀ ε₀ ω kHat p x) ∂σ := by
    rw [skewSurfacePairing_def]
    refine integral_congr_ae (hn.and htan |>.mono fun x ⟨hnx, htx⟩ ↦ ?_)
    exact dotVec3C_crossVec3C_crossVec3C_of_orthogonal hnx htx
  rw [← skewSurfacePairing_def, heq]
  calc ‖∫ x, dotVec3C (g x) (extractedPlaneWaveH μ₀ ε₀ ω kHat p x) ∂σ‖
      ≤ ∫ x, ‖dotVec3C (g x) (extractedPlaneWaveH μ₀ ε₀ ω kHat p x)‖ ∂σ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ x, (|wavenumber μ₀ ε₀ ω| * Real.sqrt (ε₀ / μ₀) * ‖p‖) * (‖g x‖ * ‖x‖) ∂σ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hgm.const_mul _) (Filter.Eventually.of_forall fun x ↦ ?_)
        calc ‖dotVec3C (g x) (extractedPlaneWaveH μ₀ ε₀ ω kHat p x)‖
            ≤ ‖g x‖ * ‖extractedPlaneWaveH μ₀ ε₀ ω kHat p x‖ := norm_dotVec3C_le _ _
          _ ≤ ‖g x‖ * (|wavenumber μ₀ ε₀ ω| * Real.sqrt (ε₀ / μ₀) * ‖p‖ * ‖x‖) := by
              gcongr; exact norm_extractedPlaneWaveH_le μ₀ ε₀ ω hk p x
          _ = (|wavenumber μ₀ ε₀ ω| * Real.sqrt (ε₀ / μ₀) * ‖p‖) * (‖g x‖ * ‖x‖) := by ring
    _ = C * |ω| := by
        rw [integral_const_mul, wavenumber_eq_mul_sqrt, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
        dsimp only [C]; ring

end SurfaceDivOrthogonality

end Papers.arxiv_2608_08314
