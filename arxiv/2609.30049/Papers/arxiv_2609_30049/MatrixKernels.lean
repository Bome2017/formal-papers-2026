module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ting Wang, Gideon Simpson, Jaroslaw Knap,
   "Optimal Recovery for Solving Variational Problems", arXiv:2609.30049 (v1),
   https://arxiv.org/abs/2609.30049. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import PaperLib.Analysis.PositiveDefinite.Aronszajn
public import PaperLib.NumericalAnalysis.Approximation.Kernel

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import TauCeti.Analysis.Calculus.FDeriv.ContinuousLinearMap

/-!
# Matrix-Valued Kernels and Vector-Valued Optimal Recovery

This module formalizes Appendix A (`\label{app:mkernel}`) of *Optimal Recovery for Solving
Variational Problems* (`arXiv:2609.30049v1`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Matrix-valued positive-semidefinite kernels**: Definition A.1 (`IsMatrixValuedKernel`) with
   transpose symmetry `K x y = (K y x)ᵀ` (agreeing with `K x y = K y x` when each matrix value
   `K x y` is symmetric) and nonnegative block quadratic forms.
2. **Vector-valued reproducing kernel Hilbert spaces (vRKHS)**: equivalence with scalar
   positive-semidefinite kernels on `X × Fin d` (`uncurryMatrixKernel`), construction of the
   complete vRKHS `vRKHS hK` via `Matrix.PosSemidef.KolmogorovSpace` and `Matrix.PosSemidef.rkhs`,
   the vector reproducing identity `⟪u, K(·, x) c⟫ = u(x)ᵀ c`, and norm-density of the
   pre-Hilbert span $\mathcal{U}_0$ (`dense_vRKHSPreSpan`).
3. **Vector-valued representer theorem**: minimal-norm optimal recovery `vectorOptimalRecovery`
   from scattered vector observations via the inverse block Gram matrix `(blockGramMatrix K x)⁻¹`
   and uniqueness of the minimizer when `blockGramMatrix K x` is positive definite.
4. **Special matrix-valued kernels**: block-diagonal decoupling of the fully decoupled kernel
   $K(x, y) I_{d \times d}$ (`decoupledMatrixKernel`), and symmetry and row-wise
   divergence-freeness of the divergence-free kernel
   $\nabla^2 \psi(x - y) - (\mathrm{tr}\,\nabla^2 \psi)(x - y) I_{d \times d}$
   (`divFreeMatrixKernel`, `divFreeMatrixKernel2D`) for $C^3$ even potentials $\psi$.
-/

public section

open InnerProductSpace Matrix

namespace Papers.arxiv_2609_30049

/-! ### Definition A.1: Matrix-valued positive-semidefinite kernels -/

section KernelDef

variable {X : Type*} {d : ℕ}

/-- A matrix-valued kernel `K : X → X → Matrix (Fin d) (Fin d) ℝ` is transpose-symmetric
(`K x y = (K y x)ᵀ`) and positive semi-definite on all finite point-vector families. -/
@[expose] def IsMatrixValuedKernel (K : X → X → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  (∀ x y, K x y = (K y x)ᵀ) ∧
    ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → Fin d → ℝ),
      0 ≤ ∑ i, ∑ j, ∑ a, ∑ b, c i a * K (x i) (x j) a b * c j b

/-- Definitional unfolding of `IsMatrixValuedKernel`. -/
theorem isMatrixValuedKernel_def (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    IsMatrixValuedKernel K ↔
      (∀ x y, K x y = (K y x)ᵀ) ∧
        ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → Fin d → ℝ),
          0 ≤ ∑ i, ∑ j, ∑ a, ∑ b, c i a * K (x i) (x j) a b * c j b :=
  Iff.rfl

/-- Transpose symmetry of a matrix-valued kernel. -/
theorem IsMatrixValuedKernel.symm_transpose {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x y : X) : K x y = (K y x)ᵀ :=
  hK.1 x y

/-- Nonnegativity of finite block quadratic forms of a matrix-valued kernel. -/
theorem IsMatrixValuedKernel.quadForm_nonneg {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (n : ℕ) (x : Fin n → X) (c : Fin n → Fin d → ℝ) :
    0 ≤ ∑ i, ∑ j, ∑ a, ∑ b, c i a * K (x i) (x j) a b * c j b :=
  hK.2 n x c

/-- When each matrix value `K x y` is symmetric, transpose symmetry `K x y = (K y x)ᵀ` is
equivalent to `K x y = K y x`. -/
theorem isMatrixValuedKernel_iff_of_isSymm {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hsymm : ∀ x y, (K x y).IsSymm) :
    IsMatrixValuedKernel K ↔
      (∀ x y, K x y = K y x) ∧
        ∀ (n : ℕ) (x : Fin n → X) (c : Fin n → Fin d → ℝ),
          0 ≤ ∑ i, ∑ j, ∑ a, ∑ b, c i a * K (x i) (x j) a b * c j b := by
  refine and_congr_left' (forall₂_congr fun x y ↦ ?_)
  rw [(hsymm y x).eq]

/-- Every diagonal block `K x x` of a matrix-valued kernel is symmetric. -/
theorem IsMatrixValuedKernel.isSymm_diag {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x : X) : (K x x).IsSymm :=
  (hK.1 x x).symm

/-- Every diagonal entry `K x x a a` of a matrix-valued kernel is nonnegative. -/
theorem IsMatrixValuedKernel.diag_nonneg {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x : X) (a : Fin d) : 0 ≤ K x x a a := by
  classical
  have hq := hK.2 1 (fun _ ↦ x) (fun _ ↦ Pi.single a 1)
  simpa [Pi.single_apply] using hq

end KernelDef

/-! ### Scalar uncurrying and vector-valued RKHS construction -/

section VRKHS

variable {X : Type*} {d : ℕ}

/-- Scalar kernel on `X × Fin d` obtained by uncurrying a `d × d` matrix-valued kernel `K`. -/
@[expose] def uncurryMatrixKernel (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    (X × Fin d) → (X × Fin d) → ℝ :=
  fun p q ↦ K p.1 q.1 p.2 q.2

/-- Definitional unfolding of `uncurryMatrixKernel`. -/
theorem uncurryMatrixKernel_def (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    uncurryMatrixKernel K = fun p q ↦ K p.1 q.1 p.2 q.2 :=
  rfl

/-- Evaluation of `uncurryMatrixKernel K` at pairs `(x, a)` and `(y, b)`. -/
@[simp]
theorem uncurryMatrixKernel_apply (K : X → X → Matrix (Fin d) (Fin d) ℝ)
    (p q : X × Fin d) :
    uncurryMatrixKernel K p q = K p.1 q.1 p.2 q.2 :=
  rfl

/-- A matrix-valued kernel `K` satisfies Definition A.1 if and only if its scalar uncurrying
`uncurryMatrixKernel K` on `X × Fin d` is positive semidefinite. -/
theorem isMatrixValuedKernel_iff_posSemidef_uncurry
    (K : X → X → Matrix (Fin d) (Fin d) ℝ) :
    IsMatrixValuedKernel K ↔ Matrix.PosSemidef (uncurryMatrixKernel K) := by
  classical
  constructor
  · rintro ⟨hsymm, hpsd⟩
    refine ⟨?_, fun f ↦ ?_⟩
    · ext ⟨x, a⟩ ⟨y, b⟩
      simp only [uncurryMatrixKernel_apply]
      exact (congrFun (congrFun (hsymm x y) a) b).symm
    · let S : Finset X := f.support.image Prod.fst
      let e : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
      let x : Fin S.card → X := fun i ↦ (e i).1
      let c : Fin S.card → Fin d → ℝ := fun i a ↦ f (x i, a)
      have hsum_single (g : (X × Fin d) → ℝ) (hg : ∀ p, p ∉ f.support → g p = 0) :
          (f.sum fun p _ ↦ g p) = ∑ i : Fin S.card, ∑ a : Fin d, g (x i, a) := by
        have hbi :
            (∑ p ∈ S.biUnion (fun y ↦ ({y} : Finset X) ×ˢ (Finset.univ : Finset (Fin d))), g p) =
              ∑ i : Fin S.card, ∑ a : Fin d, g (x i, a) := by
          rw [Finset.sum_biUnion]
          · rw [← Finset.sum_coe_sort S (fun y ↦ ∑ p ∈ {y} ×ˢ Finset.univ, g p),
              ← Fintype.sum_equiv e _
                (fun s : S ↦ ∑ p ∈ {s.1} ×ˢ Finset.univ, g p) (fun _ ↦ rfl)]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp; rfl
          · intro y₁ _ y₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro p hp₁ hp₂
            simp only [Finset.mem_product, Finset.mem_singleton] at hp₁ hp₂
            exact hne (hp₁.1.symm.trans hp₂.1)
        rw [Finsupp.sum, ← hbi]
        refine Finset.sum_subset ?_ ?_
        · intro p hp
          rw [Finset.mem_biUnion]
          exact ⟨p.1, Finset.mem_image_of_mem _ hp, by simp⟩
        · intro p _ hp
          exact hg p hp
      have houter :
          (f.sum fun p wp ↦ f.sum fun q wq ↦ star wp * uncurryMatrixKernel K p q * wq) =
            ∑ i, ∑ j, ∑ a, ∑ b, c i a * K (x i) (x j) a b * c j b := by
        let G : (X × Fin d) → ℝ :=
          fun p ↦ f.sum fun q wq ↦ star (f p) * uncurryMatrixKernel K p q * wq
        change (f.sum fun p _ ↦ G p) = _
        rw [hsum_single G (fun p hp ↦ by simp [G, Finsupp.notMem_support_iff.mp hp])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        let H : (X × Fin d) → ℝ :=
          fun q ↦ star (c i a) * uncurryMatrixKernel K (x i, a) q * f q
        change (f.sum fun q _ ↦ H q) = _
        rw [hsum_single H (fun q hq ↦ by simp [H, Finsupp.notMem_support_iff.mp hq])]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp [H, c]
      rw [houter]
      exact hpsd S.card x c
  · rintro ⟨hherm, hpsd⟩
    refine ⟨fun x y ↦ ?_, fun n x c ↦ ?_⟩
    · ext a b
      have h : (uncurryMatrixKernel K)ᴴ (x, a) (y, b) = uncurryMatrixKernel K (x, a) (y, b) :=
        congrFun (congrFun hherm (x, a)) (y, b)
      simp only [uncurryMatrixKernel_apply] at h
      exact h.symm
    · let f : (X × Fin d) →₀ ℝ :=
        ∑ i : Fin n, ∑ a : Fin d, Finsupp.single (x i, a) (c i a)
      have hquad := hpsd f
      have hexp :
          (f.sum fun p wp ↦ f.sum fun q wq ↦ star wp * uncurryMatrixKernel K p q * wq) =
            ∑ i, ∑ j, ∑ a, ∑ b, c i a * K (x i) (x j) a b * c j b := by
        have h1 (g : (X × Fin d) → ℝ → ℝ) (hg : ∀ p, g p 0 = 0)
            (hadd : ∀ p u v, g p (u + v) = g p u + g p v) :
            f.sum g = ∑ i : Fin n, ∑ a : Fin d, g (x i, a) (c i a) := by
          simp only [f]
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finsupp.sum_add_index' hg hadd, Finset.sum_insert hi, ih]
            congr 1
            induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
            | empty => simp
            | @insert a t ha iht =>
              rw [Finset.sum_insert ha, Finsupp.sum_add_index' hg hadd,
                Finsupp.sum_single_index (hg _), Finset.sum_insert ha, iht]
        rw [h1 _ (fun _ ↦ by simp) (fun _ u v ↦ by simp [add_mul])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [h1 (fun q wq ↦ star (c i a) * uncurryMatrixKernel K (x i, a) q * wq)
          (fun _ ↦ by simp) (fun _ u v ↦ by simp [mul_add])]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
        simp
      rwa [hexp] at hquad

/-- Any matrix-valued kernel induces a positive-semidefinite scalar kernel on `X × Fin d`. -/
theorem IsMatrixValuedKernel.toPosSemidef {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) : Matrix.PosSemidef (uncurryMatrixKernel K) :=
  (isMatrixValuedKernel_iff_posSemidef_uncurry K).mp hK

/-- Conversely, a matrix-valued kernel whose scalar uncurrying is positive semidefinite
satisfies Definition A.1. -/
theorem isMatrixValuedKernel_of_posSemidef_uncurry {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (h : Matrix.PosSemidef (uncurryMatrixKernel K)) : IsMatrixValuedKernel K :=
  (isMatrixValuedKernel_iff_posSemidef_uncurry K).mpr h

/-- The vector-valued reproducing kernel Hilbert space (vRKHS) associated with a matrix-valued
kernel `K`, constructed as the Kolmogorov space of `uncurryMatrixKernel K`. -/
abbrev vRKHS {K : X → X → Matrix (Fin d) (Fin d) ℝ} (hK : IsMatrixValuedKernel K) :=
  (hK.toPosSemidef).KolmogorovSpace

/-- Scoped `RKHS` instance on `vRKHS hK` over `X × Fin d`. -/
noncomputable scoped instance instRKHSVRKHS {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ :=
  (hK.toPosSemidef).rkhs

/-- Pointwise component evaluation `u(x)_a` of an element `u : vRKHS hK`. -/
@[expose] noncomputable def vRKHSEval {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (u : vRKHS hK) (x : X) (a : Fin d) : ℝ :=
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  u (x, a)

/-- Definitional unfolding of `vRKHSEval`. -/
theorem vRKHSEval_def {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (u : vRKHS hK) (x : X) (a : Fin d) :
    vRKHSEval hK u x a =
      let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
      u (x, a) :=
  rfl

/-- Two elements of `vRKHS hK` with equal pointwise evaluations coincide. -/
theorem vRKHS_ext {K : X → X → Matrix (Fin d) (Fin d) ℝ} {hK : IsMatrixValuedKernel K}
    {u v : vRKHS hK} (h : ∀ x a, vRKHSEval hK u x a = vRKHSEval hK v x a) : u = v := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  exact RKHS.ext fun p ↦ h p.1 p.2

@[simp]
theorem vRKHSEval_zero {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x : X) (a : Fin d) :
    vRKHSEval hK 0 x a = 0 := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  simp [vRKHSEval_def]

@[simp]
theorem vRKHSEval_add {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (u v : vRKHS hK) (x : X) (a : Fin d) :
    vRKHSEval hK (u + v) x a = vRKHSEval hK u x a + vRKHSEval hK v x a := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  simp only [vRKHSEval_def, Matrix.PosSemidef.rkhs_apply, inner_add_right]

@[simp]
theorem vRKHSEval_sub {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (u v : vRKHS hK) (x : X) (a : Fin d) :
    vRKHSEval hK (u - v) x a = vRKHSEval hK u x a - vRKHSEval hK v x a := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  simp only [vRKHSEval_def, Matrix.PosSemidef.rkhs_apply, inner_sub_right]

@[simp]
theorem vRKHSEval_smul {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (r : ℝ) (u : vRKHS hK) (x : X) (a : Fin d) :
    vRKHSEval hK (r • u) x a = r * vRKHSEval hK u x a := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  simp only [vRKHSEval_def, Matrix.PosSemidef.rkhs_apply, real_inner_smul_right]

/-- The column feature `K(·, x) c` in `vRKHS hK` associated with a point `x : X` and direction
vector `c : Fin d → ℝ`. -/
@[expose] noncomputable def vRKHSFeature {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x : X) (c : Fin d → ℝ) : vRKHS hK :=
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  ∑ a, c a • RKHS.kerFun (vRKHS hK) (x, a) 1

/-- Definitional unfolding of `vRKHSFeature`. -/
theorem vRKHSFeature_def {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x : X) (c : Fin d → ℝ) :
    vRKHSFeature hK x c =
      let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
      ∑ a, c a • RKHS.kerFun (vRKHS hK) (x, a) 1 :=
  rfl

/-- **Vector reproducing property**: `⟪u, K(·, x) c⟫_ℝ = u(x)ᵀ c` for all `u : vRKHS hK`,
`x : X`, and `c : Fin d → ℝ`. -/
theorem inner_vRKHSFeature {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (u : vRKHS hK) (x : X) (c : Fin d → ℝ) :
    ⟪u, vRKHSFeature hK x c⟫_ℝ = ∑ a, vRKHSEval hK u x a * c a := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  rw [vRKHSFeature_def, inner_sum]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [real_inner_smul_right, RKHS.inner_kerFun, RCLike.inner_apply', conj_trivial,
    mul_one, vRKHSEval_def, mul_comm]

/-- Componentwise evaluation `(K(·, y) c)(x)_a = ∑ b, K x y a b * c b`. -/
@[simp]
theorem vRKHSEval_vRKHSFeature_apply {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (y : X) (c : Fin d → ℝ) (x : X) (a : Fin d) :
    vRKHSEval hK (vRKHSFeature hK y c) x a = ∑ b, K x y a b * c b := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  rw [vRKHSEval_def, vRKHSFeature_def, Matrix.PosSemidef.rkhs_apply, inner_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [real_inner_smul_right, Matrix.PosSemidef.rkhs_kerFun_one,
    Matrix.PosSemidef.inner_kolmogorovFeature, uncurryMatrixKernel_apply, mul_comm]

/-- Vector evaluation `(K(·, y) c)(x) = K(x, y) c`. -/
theorem vRKHSEval_vRKHSFeature {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (y : X) (c : Fin d → ℝ) (x : X) :
    (fun a ↦ vRKHSEval hK (vRKHSFeature hK y c) x a) = (K x y).mulVec c := by
  ext a
  simp [Matrix.mulVec, dotProduct]

/-- Inner product of two column features `⟪K(·, x) c, K(·, y) c'⟫_ℝ = cᵀ K(x, y) c'`. -/
theorem inner_vRKHSFeature_vRKHSFeature {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x y : X) (c c' : Fin d → ℝ) :
    ⟪vRKHSFeature hK x c, vRKHSFeature hK y c'⟫_ℝ = ∑ a, ∑ b, c a * K x y a b * c' b := by
  rw [inner_vRKHSFeature]
  simp_rw [vRKHSEval_vRKHSFeature_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
  have hxy : K y x b a = K x y a b := (congrFun (congrFun (hK.symm_transpose x y) a) b).symm
  rw [hxy]
  ring

/-- Pre-Hilbert inner product of finite feature combinations
`⟪∑ i, K(·, x_i) c_i, ∑ j, K(·, y_j) c'_j⟫_ℝ = ∑ i, ∑ j, c_iᵀ K(x_i, y_j) c'_j`. -/
theorem inner_sum_vRKHSFeature {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) {m n : ℕ}
    (x : Fin m → X) (c : Fin m → Fin d → ℝ)
    (y : Fin n → X) (c' : Fin n → Fin d → ℝ) :
    ⟪∑ i, vRKHSFeature hK (x i) (c i), ∑ j, vRKHSFeature hK (y j) (c' j)⟫_ℝ =
      ∑ i, ∑ j, ∑ a, ∑ b, c i a * K (x i) (y j) a b * c' j b := by
  rw [sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact inner_vRKHSFeature_vRKHSFeature hK (x i) (y j) (c i) (c' j)

/-- The pre-Hilbert span
$\mathcal{U}_0 = \mathrm{span}\{K(\cdot, x) c : x \in X, c \in \mathbb{R}^d\}$ inside `vRKHS hK`. -/
@[expose] noncomputable def vRKHSPreSpan {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) : Submodule ℝ (vRKHS hK) :=
  Submodule.span ℝ {vRKHSFeature hK x c | (x : X) (c : Fin d → ℝ)}

/-- Definitional unfolding of `vRKHSPreSpan`. -/
theorem vRKHSPreSpan_def {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) :
    vRKHSPreSpan hK = Submodule.span ℝ {vRKHSFeature hK x c | (x : X) (c : Fin d → ℝ)} :=
  rfl

/-- Every column feature `vRKHSFeature hK x c` lies in `vRKHSPreSpan hK`. -/
theorem vRKHSFeature_mem_vRKHSPreSpan {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x : X) (c : Fin d → ℝ) :
    vRKHSFeature hK x c ∈ vRKHSPreSpan hK :=
  Submodule.subset_span ⟨x, c, rfl⟩

/-- **Density of the pre-Hilbert space**: $\mathcal{U} = \mathrm{cl}(\mathcal{U}_0)$, i.e.
`(vRKHSPreSpan hK).topologicalClosure = ⊤`. -/
theorem dense_vRKHSPreSpan {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) :
    (vRKHSPreSpan hK).topologicalClosure = ⊤ := by
  classical
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  refine top_unique ((RKHS.kerFun_dense (vRKHS hK)).symm ▸ Submodule.topologicalClosure_mono ?_)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨⟨x, a⟩, v, rfl⟩
  have hker : RKHS.kerFun (vRKHS hK) (x, a) v = v • vRKHSFeature hK x (Pi.single a 1) := by
    have hv : (v : ℝ) = v • (1 : ℝ) := by simp
    rw [hv, map_smul, vRKHSFeature_def]
    simp [Pi.single_apply]
  rw [hker]
  exact (vRKHSPreSpan hK).smul_mem v (vRKHSFeature_mem_vRKHSPreSpan hK x (Pi.single a 1))

end VRKHS

/-! ### Vector-valued Representer Theorem -/

section Representer

variable {X : Type*} {d M : ℕ}

/-- The `Md × Md` block Gram matrix `K(x, x)` indexed by `(Fin M × Fin d) × (Fin M × Fin d)` with
entries `K (x_nodes i) (x_nodes j) a b`. -/
@[expose] def blockGramMatrix (K : X → X → Matrix (Fin d) (Fin d) ℝ) (x_nodes : Fin M → X) :
    Matrix (Fin M × Fin d) (Fin M × Fin d) ℝ :=
  fun p q ↦ K (x_nodes p.1) (x_nodes q.1) p.2 q.2

/-- Definitional unfolding of `blockGramMatrix`. -/
theorem blockGramMatrix_def (K : X → X → Matrix (Fin d) (Fin d) ℝ) (x_nodes : Fin M → X) :
    blockGramMatrix K x_nodes = fun p q ↦ K (x_nodes p.1) (x_nodes q.1) p.2 q.2 :=
  rfl

/-- Entrywise evaluation of `blockGramMatrix`. -/
@[simp]
theorem blockGramMatrix_apply (K : X → X → Matrix (Fin d) (Fin d) ℝ) (x_nodes : Fin M → X)
    (p q : Fin M × Fin d) :
    blockGramMatrix K x_nodes p q = K (x_nodes p.1) (x_nodes q.1) p.2 q.2 :=
  rfl

/-- The block Gram matrix of a matrix-valued kernel on any finite node configuration is
positive semidefinite. -/
theorem IsMatrixValuedKernel.posSemidef_blockGramMatrix
    {K : X → X → Matrix (Fin d) (Fin d) ℝ} (hK : IsMatrixValuedKernel K)
    (x_nodes : Fin M → X) :
    (blockGramMatrix K x_nodes).PosSemidef :=
  (hK.toPosSemidef).submatrix fun p : Fin M × Fin d ↦ (x_nodes p.1, p.2)

/-- The vector-valued optimal recovery interpolant
`u(·) = K(·, x) K(x, x)⁻¹ z` in `vRKHS hK`. -/
@[expose] noncomputable def vectorOptimalRecovery {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x_nodes : Fin M → X) (z : Fin M → Fin d → ℝ) :
    vRKHS hK :=
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  ∑ j, ∑ b, ((blockGramMatrix K x_nodes)⁻¹.mulVec (Function.uncurry z) (j, b)) •
    RKHS.kerFun (vRKHS hK) (x_nodes j, b) 1

/-- Definitional unfolding of `vectorOptimalRecovery`. -/
theorem vectorOptimalRecovery_def {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x_nodes : Fin M → X) (z : Fin M → Fin d → ℝ) :
    vectorOptimalRecovery hK x_nodes z =
      let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
      ∑ j, ∑ b, ((blockGramMatrix K x_nodes)⁻¹.mulVec (Function.uncurry z) (j, b)) •
        RKHS.kerFun (vRKHS hK) (x_nodes j, b) 1 :=
  rfl

/-- `vectorOptimalRecovery` is a finite sum of column features `vRKHSFeature`. -/
theorem vectorOptimalRecovery_eq_sum_vRKHSFeature {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x_nodes : Fin M → X) (z : Fin M → Fin d → ℝ) :
    vectorOptimalRecovery hK x_nodes z =
      ∑ j, vRKHSFeature hK (x_nodes j)
        (fun b ↦ (blockGramMatrix K x_nodes)⁻¹.mulVec (Function.uncurry z) (j, b)) :=
  rfl

/-- `vectorOptimalRecovery` belongs to the pre-Hilbert span `vRKHSPreSpan hK`. -/
theorem vectorOptimalRecovery_mem_vRKHSPreSpan {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x_nodes : Fin M → X) (z : Fin M → Fin d → ℝ) :
    vectorOptimalRecovery hK x_nodes z ∈ vRKHSPreSpan hK := by
  rw [vectorOptimalRecovery_eq_sum_vRKHSFeature]
  exact sum_mem fun j _ ↦ vRKHSFeature_mem_vRKHSPreSpan hK _ _

/-- `vectorOptimalRecovery` belongs to the scalar nodal subspace on `(x_nodes j, b)`. -/
theorem vectorOptimalRecovery_mem_nodalSubspace {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x_nodes : Fin M → X) (z : Fin M → Fin d → ℝ) :
    let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
    vectorOptimalRecovery hK x_nodes z ∈
      RKHS.nodalSubspace (vRKHS hK) (fun p : Fin M × Fin d ↦ (x_nodes p.1, p.2)) := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  rw [vectorOptimalRecovery_def]
  refine sum_mem fun j _ ↦ sum_mem fun b _ ↦ ?_
  exact Submodule.smul_mem _ _ (RKHS.kerFun_mem_nodalSubspace _ (j, b))

/-- Pointwise evaluation formula for `vectorOptimalRecovery`:
`u(x)_a = ∑ j, ∑ b, K x (x_nodes j) a b *
  ((blockGramMatrix K x_nodes)⁻¹.mulVec (uncurry z) (j, b))`. -/
theorem vRKHSEval_vectorOptimalRecovery {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) (x_nodes : Fin M → X) (z : Fin M → Fin d → ℝ)
    (x : X) (a : Fin d) :
    vRKHSEval hK (vectorOptimalRecovery hK x_nodes z) x a =
      ∑ j, ∑ b, K x (x_nodes j) a b *
        ((blockGramMatrix K x_nodes)⁻¹.mulVec (Function.uncurry z) (j, b)) := by
  rw [vectorOptimalRecovery_eq_sum_vRKHSFeature]
  induction (Finset.univ : Finset (Fin M)) using Finset.cons_induction with
  | empty => simp
  | cons j s hj ih =>
    rw [Finset.sum_cons, vRKHSEval_add, vRKHSEval_vRKHSFeature_apply, ih, Finset.sum_cons]

/-- When `blockGramMatrix K x_nodes` is positive definite, `vectorOptimalRecovery` interpolates
the target vectors `z i` at every node `x_nodes i`. -/
theorem vRKHSEval_vectorOptimalRecovery_node {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) {x_nodes : Fin M → X}
    (hG : (blockGramMatrix K x_nodes).PosDef) (z : Fin M → Fin d → ℝ)
    (i : Fin M) (a : Fin d) :
    vRKHSEval hK (vectorOptimalRecovery hK x_nodes z) (x_nodes i) a = z i a := by
  rw [vRKHSEval_vectorOptimalRecovery]
  have hmul :
      (∑ j, ∑ b, K (x_nodes i) (x_nodes j) a b *
        ((blockGramMatrix K x_nodes)⁻¹.mulVec (Function.uncurry z) (j, b))) =
        ((blockGramMatrix K x_nodes) *ᵥ
          ((blockGramMatrix K x_nodes)⁻¹ *ᵥ Function.uncurry z)) (i, a) := by
    simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hdet : IsUnit (blockGramMatrix K x_nodes).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hG.isUnit
  rw [hmul, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec,
    Function.uncurry_apply_pair]

/-- **Vector-valued Representer Theorem (minimal norm)**: when `blockGramMatrix K x_nodes` is
positive definite, `vectorOptimalRecovery hK x_nodes z` has minimal `vRKHS` norm among all
`u : vRKHS hK` interpolating `z` at `x_nodes`. -/
theorem norm_vectorOptimalRecovery_le {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) {x_nodes : Fin M → X}
    (hG : (blockGramMatrix K x_nodes).PosDef) {z : Fin M → Fin d → ℝ}
    {u : vRKHS hK} (hu : ∀ i a, vRKHSEval hK u (x_nodes i) a = z i a) :
    ‖vectorOptimalRecovery hK x_nodes z‖ ≤ ‖u‖ := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  refine RKHS.norm_le_of_interpolates
    (vectorOptimalRecovery_mem_nodalSubspace hK x_nodes z)
    (fun p ↦ ?_) (fun _ ↦ rfl)
  change vRKHSEval hK (vectorOptimalRecovery hK x_nodes z) (x_nodes p.1) p.2 =
    vRKHSEval hK u (x_nodes p.1) p.2
  rw [vRKHSEval_vectorOptimalRecovery_node hK hG z p.1 p.2, hu p.1 p.2]

/-- **Vector-valued Representer Theorem (squared norm)**: squared-norm optimality of
`vectorOptimalRecovery hK x_nodes z`. -/
theorem norm_sq_vectorOptimalRecovery_le {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) {x_nodes : Fin M → X}
    (hG : (blockGramMatrix K x_nodes).PosDef) {z : Fin M → Fin d → ℝ}
    {u : vRKHS hK} (hu : ∀ i a, vRKHSEval hK u (x_nodes i) a = z i a) :
    ‖vectorOptimalRecovery hK x_nodes z‖ ^ 2 ≤ ‖u‖ ^ 2 :=
  pow_le_pow_left₀ (norm_nonneg _) (norm_vectorOptimalRecovery_le hK hG hu) 2

/-- **Vector-valued Representer Theorem (uniqueness)**: `vectorOptimalRecovery hK x_nodes z` is the
unique minimizer of `‖u‖ ^ 2` subject to `∀ i a, vRKHSEval hK u (x_nodes i) a = z i a`. -/
theorem vectorOptimalRecovery_isMinOn_and_unique {K : X → X → Matrix (Fin d) (Fin d) ℝ}
    (hK : IsMatrixValuedKernel K) {x_nodes : Fin M → X}
    (hG : (blockGramMatrix K x_nodes).PosDef) (z : Fin M → Fin d → ℝ) :
    (∀ i a, vRKHSEval hK (vectorOptimalRecovery hK x_nodes z) (x_nodes i) a = z i a) ∧
      ∀ u : vRKHS hK, (∀ i a, vRKHSEval hK u (x_nodes i) a = z i a) →
        ‖vectorOptimalRecovery hK x_nodes z‖ ^ 2 ≤ ‖u‖ ^ 2 ∧
          (‖u‖ ^ 2 = ‖vectorOptimalRecovery hK x_nodes z‖ ^ 2 →
            u = vectorOptimalRecovery hK x_nodes z) := by
  let : RKHS ℝ (vRKHS hK) (X × Fin d) ℝ := (hK.toPosSemidef).rkhs
  refine ⟨vRKHSEval_vectorOptimalRecovery_node hK hG z, fun u hu ↦
    ⟨norm_sq_vectorOptimalRecovery_le hK hG hu, fun hsq ↦ ?_⟩⟩
  have hnorm : ‖vectorOptimalRecovery hK x_nodes z‖ = ‖u‖ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm
  refine (RKHS.norm_eq_iff_of_interpolates
    (vectorOptimalRecovery_mem_nodalSubspace hK x_nodes z)
    (fun p ↦ ?_) (fun _ ↦ rfl)).mp hnorm
  change vRKHSEval hK (vectorOptimalRecovery hK x_nodes z) (x_nodes p.1) p.2 =
    vRKHSEval hK u (x_nodes p.1) p.2
  rw [vRKHSEval_vectorOptimalRecovery_node hK hG z p.1 p.2, hu p.1 p.2]

end Representer

/-! ### Two special matrix-valued kernels -/

section DecoupledKernel

variable {X : Type*} {d M : ℕ}

/-- The fully decoupled matrix-valued kernel `K(x, y) I_{d × d}` induced by a scalar kernel `k`. -/
@[expose] def decoupledMatrixKernel (k : X → X → ℝ) (x y : X) : Matrix (Fin d) (Fin d) ℝ :=
  k x y • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `decoupledMatrixKernel`. -/
theorem decoupledMatrixKernel_def (k : X → X → ℝ) (x y : X) :
    decoupledMatrixKernel (d := d) k x y = k x y • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

/-- Componentwise evaluation of `decoupledMatrixKernel`. -/
@[simp]
theorem decoupledMatrixKernel_apply (k : X → X → ℝ) (x y : X) (a b : Fin d) :
    decoupledMatrixKernel (d := d) k x y a b = if a = b then k x y else 0 := by
  simp [decoupledMatrixKernel, Matrix.one_apply]

/-- If `k` is a positive-semidefinite scalar kernel, then `decoupledMatrixKernel k` is a
matrix-valued kernel in the sense of Definition A.1. -/
theorem isMatrixValuedKernel_decoupledMatrixKernel {k : X → X → ℝ} (hk : Matrix.PosSemidef k) :
    IsMatrixValuedKernel (decoupledMatrixKernel (d := d) k) := by
  classical
  refine ⟨fun x y ↦ ?_, fun n x c ↦ ?_⟩
  · refine Matrix.ext fun a b ↦ ?_
    have h : kᴴ x y = k x y := congrFun (congrFun hk.isHermitian x) y
    change k y x = k x y at h
    simp [decoupledMatrixKernel_apply, h, eq_comm]
  · have hcoord (a : Fin d) :
        0 ≤ ∑ i : Fin n, ∑ j : Fin n, c i a * k (x i) (x j) * c j a := by
      let f : X →₀ ℝ := ∑ i : Fin n, Finsupp.single (x i) (c i a)
      have hqf := hk.2 f
      have hexp :
          (f.sum fun u wu ↦ f.sum fun v wv ↦ star wu * k u v * wv) =
            ∑ i : Fin n, ∑ j : Fin n, c i a * k (x i) (x j) * c j a := by
        have h1 (g : X → ℝ → ℝ) (hg : ∀ u, g u 0 = 0)
            (hadd : ∀ u r s, g u (r + s) = g u r + g u s) :
            f.sum g = ∑ i : Fin n, g (x i) (c i a) := by
          simp only [f]
          induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
          | empty => simp
          | @insert i s hi ih =>
            rw [Finset.sum_insert hi, Finsupp.sum_add_index' hg hadd,
              Finsupp.sum_single_index (hg _), Finset.sum_insert hi, ih]
        rw [h1 _ (fun _ ↦ by simp) (fun _ r s ↦ by simp [add_mul])]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [h1 _ (fun _ ↦ by simp) (fun _ r s ↦ by simp [mul_add])]
        simp
      rwa [hexp] at hqf
    have hsplit :
        (∑ i : Fin n, ∑ j : Fin n, ∑ a : Fin d, ∑ b : Fin d,
          c i a * decoupledMatrixKernel k (x i) (x j) a b * c j b) =
          ∑ a : Fin d, ∑ i : Fin n, ∑ j : Fin n, c i a * k (x i) (x j) * c j a := by
      have hinner (i j : Fin n) :
          (∑ a : Fin d, ∑ b : Fin d,
            c i a * decoupledMatrixKernel k (x i) (x j) a b * c j b) =
            ∑ a : Fin d, c i a * k (x i) (x j) * c j a := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp
      simp_rw [hinner]
      rw [Finset.sum_comm]
      have hswap :
          (∑ y, ∑ i, ∑ a, c i a * k (x i) (x y) * c y a) =
            ∑ y, ∑ a, ∑ i, c i a * k (x i) (x y) * c y a :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      rw [hswap, Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
    rw [hsplit]
    exact Finset.sum_nonneg fun a _ ↦ hcoord a

/-- The block Gram matrix of `decoupledMatrixKernel k` equals the block-diagonal matrix
with `d` identical `M × M` scalar Gram blocks `Matrix.of fun i j ↦ k (x_nodes i) (x_nodes j)`. -/
theorem blockGramMatrix_decoupledMatrixKernel_eq_blockDiagonal
    (k : X → X → ℝ) (x_nodes : Fin M → X) :
    blockGramMatrix (decoupledMatrixKernel (d := d) k) x_nodes =
      Matrix.blockDiagonal
        (fun _ : Fin d ↦ Matrix.of fun i j : Fin M ↦ k (x_nodes i) (x_nodes j)) := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [blockGramMatrix_apply, decoupledMatrixKernel_apply, Matrix.blockDiagonal_apply,
    Matrix.of_apply]

/-- When the `M × M` scalar Gram matrix `Matrix.of fun i j ↦ k (x_nodes i) (x_nodes j)` is positive
definite, the `Md × Md` block Gram matrix of `decoupledMatrixKernel k` is positive definite. -/
theorem posDef_blockGramMatrix_decoupledMatrixKernel {k : X → X → ℝ} {x_nodes : Fin M → X}
    (hG : Matrix.PosDef (Matrix.of fun i j : Fin M ↦ k (x_nodes i) (x_nodes j))) :
    (blockGramMatrix (decoupledMatrixKernel (d := d) k) x_nodes).PosDef := by
  let Kmat : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j : Fin M ↦ k (x_nodes i) (x_nodes j)
  rw [blockGramMatrix_decoupledMatrixKernel_eq_blockDiagonal]
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun (v : Fin M × Fin d → ℝ) hv ↦ ?_
  · rw [Matrix.IsHermitian, Matrix.blockDiagonal_conjTranspose]
    exact congrArg (Matrix.blockDiagonal (o := Fin d)) (funext fun _ ↦ hG.isHermitian.eq)
  · obtain ⟨⟨i₀, a₀⟩, hv₀⟩ := Function.ne_iff.mp hv
    have hva₀ : (fun i : Fin M ↦ v (i, a₀)) ≠ 0 :=
      fun h ↦ hv₀ (congrFun h i₀)
    have hsum :
        star v ⬝ᵥ (Matrix.blockDiagonal (fun _ : Fin d ↦ Kmat) *ᵥ v) =
          ∑ a : Fin d,
            star (fun i : Fin M ↦ v (i, a)) ⬝ᵥ (Kmat *ᵥ (fun i : Fin M ↦ v (i, a))) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Matrix.blockDiagonal_apply]
    rw [hsum]
    refine Finset.sum_pos' (fun a _ ↦ ?_) ⟨a₀, Finset.mem_univ a₀, hG.dotProduct_mulVec_pos hva₀⟩
    exact hG.posSemidef.dotProduct_mulVec_nonneg _

end DecoupledKernel

section DivFreeKernel

/-- Coordinate Hessian matrix `(∇² ψ)(r)` on `EuclideanSpace ℝ (Fin d)` in the standard
orthonormal basis. -/
@[expose] noncomputable def hessianMatrix {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j ↦ fderiv ℝ (fderiv ℝ ψ) r (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)

/-- Definitional unfolding of `hessianMatrix`. -/
theorem hessianMatrix_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix ψ r =
      fun i j ↦ fderiv ℝ (fderiv ℝ ψ) r (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- Componentwise evaluation of `hessianMatrix`. -/
@[simp]
theorem hessianMatrix_apply {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (r : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    hessianMatrix ψ r i j =
      fderiv ℝ (fderiv ℝ ψ) r (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) :=
  rfl

/-- Symmetry of `hessianMatrix ψ r` when `ψ` is `C^2` at `r` (Schwarz's theorem). -/
theorem hessianMatrix_isSymm {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    {r : EuclideanSpace ℝ (Fin d)} (hψ : ContDiffAt ℝ 2 ψ r) :
    (hessianMatrix ψ r).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, hessianMatrix_apply]
  exact (hψ.isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)

private lemma fderiv_comp_neg_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {r : E} (hf : DifferentiableAt ℝ f (-r)) (v : E) :
    fderiv ℝ (fun s ↦ f (-s)) r v = -fderiv ℝ f (-r) v := by
  have hcomp : (fun s ↦ f (-s)) = f ∘ (fun s : E ↦ -s) := rfl
  have hneg : HasFDerivAt (fun s : E ↦ -s) (-ContinuousLinearMap.id ℝ E) r :=
    (hasFDerivAt_id r).neg
  rw [hcomp, fderiv_comp r hf hneg.differentiableAt, hneg.fderiv]
  simp

/-- The Hessian matrix of an even `C^2` function satisfies
`hessianMatrix ψ (-r) = hessianMatrix ψ r`. -/
theorem hessianMatrix_neg_of_even {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (heven : ∀ r, ψ (-r) = ψ r) (r : EuclideanSpace ℝ (Fin d)) :
    hessianMatrix ψ (-r) = hessianMatrix ψ r := by
  ext i j
  let ei := EuclideanSpace.single i (1 : ℝ)
  let ej := EuclideanSpace.single j (1 : ℝ)
  have h1 : (fun s ↦ fderiv ℝ ψ s ei) = -(fun s ↦ fderiv ℝ ψ (-s) ei) := by
    ext s
    simp only [Pi.neg_apply]
    have hψeq : ψ = fun t ↦ ψ (-t) := funext fun t ↦ (heven t).symm
    conv_lhs => rw [hψeq]
    exact fderiv_comp_neg_apply (hψ.contDiffAt.differentiableAt (by decide)) ei
  have hdiff_d1 : Differentiable ℝ (fderiv ℝ ψ) :=
    fun s ↦ (hψ.contDiffAt (x := s)).fderiv_right (m := 1) le_rfl |>.differentiableAt one_ne_zero
  have hdiff_d1_ei : Differentiable ℝ (fun s ↦ fderiv ℝ ψ s ei) :=
    fun s ↦ (hdiff_d1 s).clm_apply (differentiableAt_const ei)
  have h2 :
      fderiv ℝ (fun s ↦ fderiv ℝ ψ s ei) r ej =
        fderiv ℝ (fun s ↦ fderiv ℝ ψ s ei) (-r) ej := by
    conv_lhs => rw [h1]
    rw [fderiv_neg, neg_apply, fderiv_comp_neg_apply (hdiff_d1_ei (-r)) ej, neg_neg]
  rw [hessianMatrix_apply, hessianMatrix_apply]
  change fderiv ℝ (fderiv ℝ ψ) (-r) ei ej = fderiv ℝ (fderiv ℝ ψ) r ei ej
  rw [((hψ.contDiffAt (x := -r)).isSymmSndFDerivAt (by simp)).eq ei ej,
    ((hψ.contDiffAt (x := r)).isSymmSndFDerivAt (by simp)).eq ei ej,
    ← TauCeti.fderiv_clm_apply_const_apply (hdiff_d1 (-r)) ei ej,
    ← TauCeti.fderiv_clm_apply_const_apply (hdiff_d1 r) ei ej, h2]

/-- The `d`-dimensional divergence-free matrix-valued kernel
`K_df(x, y) = (∇² ψ)(x - y) - (tr ∇² ψ)(x - y) I_{d × d}`. -/
@[expose] noncomputable def divFreeMatrixKernel {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  hessianMatrix ψ (x - y) - (hessianMatrix ψ (x - y)).trace • (1 : Matrix (Fin d) (Fin d) ℝ)

/-- Definitional unfolding of `divFreeMatrixKernel`. -/
theorem divFreeMatrixKernel_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    divFreeMatrixKernel ψ x y =
      hessianMatrix ψ (x - y) - (hessianMatrix ψ (x - y)).trace • (1 : Matrix (Fin d) (Fin d) ℝ) :=
  rfl

/-- Componentwise evaluation of `divFreeMatrixKernel`. -/
@[simp]
theorem divFreeMatrixKernel_apply {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) (a b : Fin d) :
    divFreeMatrixKernel ψ x y a b =
      hessianMatrix ψ (x - y) a b - if a = b then (hessianMatrix ψ (x - y)).trace else 0 := by
  simp [divFreeMatrixKernel_def, Matrix.one_apply]

/-- The explicit 2D divergence-free matrix-valued kernel
`[[-∂₂² ψ(x - y), ∂₁∂₂ ψ(x - y)], [∂₁∂₂ ψ(x - y), -∂₁² ψ(x - y)]]`. -/
@[expose] noncomputable def divFreeMatrixKernel2D (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-hessianMatrix ψ (x - y) 1 1, hessianMatrix ψ (x - y) 0 1;
      hessianMatrix ψ (x - y) 0 1, -hessianMatrix ψ (x - y) 0 0]

/-- Definitional unfolding of `divFreeMatrixKernel2D`. -/
theorem divFreeMatrixKernel2D_def (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    divFreeMatrixKernel2D ψ x y =
      !![-hessianMatrix ψ (x - y) 1 1, hessianMatrix ψ (x - y) 0 1;
          hessianMatrix ψ (x - y) 0 1, -hessianMatrix ψ (x - y) 0 0] :=
  rfl

@[simp]
theorem divFreeMatrixKernel2D_apply_zero_zero (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    divFreeMatrixKernel2D ψ x y 0 0 = -hessianMatrix ψ (x - y) 1 1 :=
  rfl

@[simp]
theorem divFreeMatrixKernel2D_apply_zero_one (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    divFreeMatrixKernel2D ψ x y 0 1 = hessianMatrix ψ (x - y) 0 1 :=
  rfl

@[simp]
theorem divFreeMatrixKernel2D_apply_one_zero (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    divFreeMatrixKernel2D ψ x y 1 0 = hessianMatrix ψ (x - y) 0 1 :=
  rfl

@[simp]
theorem divFreeMatrixKernel2D_apply_one_one (ψ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    divFreeMatrixKernel2D ψ x y 1 1 = -hessianMatrix ψ (x - y) 0 0 :=
  rfl

/-- In dimension `d = 2`, `divFreeMatrixKernel ψ x y` coincides with `divFreeMatrixKernel2D ψ x y`
whenever `ψ` is `C^2` at `x - y`. -/
theorem divFreeMatrixKernel_finTwo_eq_divFreeMatrixKernel2D {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x y : EuclideanSpace ℝ (Fin 2)} (hψ : ContDiffAt ℝ 2 ψ (x - y)) :
    divFreeMatrixKernel ψ x y = divFreeMatrixKernel2D ψ x y := by
  ext a b
  have h10 : hessianMatrix ψ (x - y) 1 0 = hessianMatrix ψ (x - y) 0 1 :=
    congrFun (congrFun (hessianMatrix_isSymm hψ) 0) 1
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, divFreeMatrixKernel_apply,
      divFreeMatrixKernel2D_apply_zero_zero, divFreeMatrixKernel2D_apply_zero_one,
      divFreeMatrixKernel2D_apply_one_zero, divFreeMatrixKernel2D_apply_one_one, Matrix.trace,
      Matrix.diag, Fin.sum_univ_two, Fin.isValue, one_ne_zero, zero_ne_one, ↓reduceIte,
      sub_zero, sub_add_cancel_left, sub_add_cancel_right, h10]

/-- Symmetry `K_df(x, y) = (K_df(y, x))ᵀ` (and `K_df(x, y) = K_df(y, x)`) of `divFreeMatrixKernel`
when `ψ` is `C^2` and even (`ψ (-r) = ψ r`). -/
theorem divFreeMatrixKernel_symm {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (heven : ∀ r, ψ (-r) = ψ r)
    (x y : EuclideanSpace ℝ (Fin d)) :
    divFreeMatrixKernel ψ x y = (divFreeMatrixKernel ψ y x)ᵀ := by
  have hneg : hessianMatrix ψ (y - x) = hessianMatrix ψ (x - y) := by
    rw [← neg_sub x y]
    exact hessianMatrix_neg_of_even hψ heven (x - y)
  have hsymm : (hessianMatrix ψ (x - y))ᵀ = hessianMatrix ψ (x - y) :=
    (hessianMatrix_isSymm hψ.contDiffAt).eq
  rw [divFreeMatrixKernel_def, divFreeMatrixKernel_def, hneg, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_one, hsymm]

/-- Symmetry `K_df2D(x, y) = (K_df2D(y, x))ᵀ` of `divFreeMatrixKernel2D` when `ψ` is `C^2` and
even (`ψ (-r) = ψ r`). -/
theorem divFreeMatrixKernel2D_symm {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) (heven : ∀ r, ψ (-r) = ψ r)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    divFreeMatrixKernel2D ψ x y = (divFreeMatrixKernel2D ψ y x)ᵀ := by
  rw [← divFreeMatrixKernel_finTwo_eq_divFreeMatrixKernel2D hψ.contDiffAt,
    ← divFreeMatrixKernel_finTwo_eq_divFreeMatrixKernel2D hψ.contDiffAt]
  exact divFreeMatrixKernel_symm hψ heven x y

private lemma fderiv_hessianMatrix_apply {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (r : EuclideanSpace ℝ (Fin d)) (i j k : Fin d) :
    fderiv ℝ (fun s ↦ hessianMatrix ψ s i j) r (EuclideanSpace.single k 1) =
      fderiv ℝ (fun s ↦ hessianMatrix ψ s k j) r (EuclideanSpace.single i 1) := by
  let ej := EuclideanSpace.single j (1 : ℝ)
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun s ↦ fderiv ℝ ψ s ej
  have hg : ContDiff ℝ 2 g :=
    (hψ.fderiv_right (m := 2) le_rfl).clm_apply contDiff_const
  have hdiff_d1 : Differentiable ℝ (fderiv ℝ ψ) :=
    fun s ↦ (hψ.contDiffAt (x := s)).fderiv_right (m := 1) (by decide) |>.differentiableAt
      one_ne_zero
  have hdiff_dg : Differentiable ℝ (fderiv ℝ g) :=
    fun s ↦ (hg.contDiffAt (x := s)).fderiv_right (m := 1) le_rfl |>.differentiableAt one_ne_zero
  have hfg_eq (m : Fin d) :
      (fun s ↦ hessianMatrix ψ s m j) = fun s ↦ fderiv ℝ g s (EuclideanSpace.single m 1) := by
    ext s
    rw [hessianMatrix_apply,
      ← TauCeti.fderiv_clm_apply_const_apply (hdiff_d1 s) ej (EuclideanSpace.single m 1)]
  rw [hfg_eq i, hfg_eq k,
    TauCeti.fderiv_clm_apply_const_apply (hdiff_dg r) (EuclideanSpace.single i 1)
      (EuclideanSpace.single k 1),
    TauCeti.fderiv_clm_apply_const_apply (hdiff_dg r) (EuclideanSpace.single k 1)
      (EuclideanSpace.single i 1)]
  exact ((hg.contDiffAt (x := r)).isSymmSndFDerivAt (by simp)).eq
    (EuclideanSpace.single k 1) (EuclideanSpace.single i 1)

/-- **Row-wise divergence-freeness in `d` dimensions**: for any `C^3` potential `ψ`, fixed source
point `y`, and row index `a : Fin d`, the divergence with respect to `x` of the `a`-th row of
`divFreeMatrixKernel ψ x y` vanishes identically. -/
theorem div_row_divFreeMatrixKernel_eq_zero {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (y x : EuclideanSpace ℝ (Fin d)) (a : Fin d) :
    ∑ b : Fin d,
      fderiv ℝ (fun z ↦ divFreeMatrixKernel ψ z y a b) x (EuclideanSpace.single b 1) = 0 := by
  classical
  have hdiff_h (i j : Fin d) : Differentiable ℝ (fun s ↦ hessianMatrix ψ s i j) := by
    have hcd : ContDiff ℝ 1 (fun s ↦ hessianMatrix ψ s i j) := by
      simpa only [hessianMatrix_apply] using
        ((hψ.fderiv_right (m := 2) le_rfl).fderiv_right (m := 1) le_rfl).clm_apply
          contDiff_const |>.clm_apply contDiff_const
    exact fun s ↦ (hcd.contDiffAt (x := s)).differentiableAt one_ne_zero
  have hterm (b : Fin d) :
      fderiv ℝ (fun z ↦ divFreeMatrixKernel ψ z y a b) x (EuclideanSpace.single b 1) =
        fderiv ℝ (fun s ↦ hessianMatrix ψ s a b) (x - y) (EuclideanSpace.single b 1) -
          if a = b then
            ∑ k : Fin d,
              fderiv ℝ (fun s ↦ hessianMatrix ψ s k k) (x - y) (EuclideanSpace.single b 1)
          else 0 := by
    have hcomp :
        (fun z ↦ divFreeMatrixKernel ψ z y a b) =
          fun z ↦ hessianMatrix ψ (z - y) a b -
            if a = b then ∑ k : Fin d, hessianMatrix ψ (z - y) k k else 0 := by
      ext z
      simp [Matrix.trace]
    rw [hcomp, fderiv_comp_sub y (f := fun s ↦ hessianMatrix ψ s a b -
      if a = b then ∑ k : Fin d, hessianMatrix ψ s k k else 0)]
    by_cases hab : a = b
    · subst hab
      simp only [↓reduceIte]
      rw [fderiv_fun_sub (hdiff_h a a (x - y))
        (DifferentiableAt.fun_sum fun k _ ↦ hdiff_h k k (x - y)),
        fderiv_fun_sum fun k _ ↦ hdiff_h k k (x - y)]
      simp
    · simp [hab]
  simp only [hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  exact fderiv_hessianMatrix_apply hψ (x - y) a b b

/-- **Row-wise divergence-freeness in 2D**: for any `C^3` potential
`ψ : EuclideanSpace ℝ (Fin 2) → ℝ`, fixed source point `y`, and row index `a : Fin 2`,
`∂₁ (K_df2D(x, y) a 0) + ∂₂ (K_df2D(x, y) a 1) = 0`. -/
theorem div_row_divFreeMatrixKernel2D_eq_zero {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : ContDiff ℝ 3 ψ) (y x : EuclideanSpace ℝ (Fin 2)) (a : Fin 2) :
    fderiv ℝ (fun z ↦ divFreeMatrixKernel2D ψ z y a 0) x (EuclideanSpace.single 0 1) +
      fderiv ℝ (fun z ↦ divFreeMatrixKernel2D ψ z y a 1) x (EuclideanSpace.single 1 1) = 0 := by
  have h2 : ContDiff ℝ 2 ψ := hψ.of_le (by decide)
  have hfun (b : Fin 2) :
      (fun z ↦ divFreeMatrixKernel2D ψ z y a b) = (fun z ↦ divFreeMatrixKernel ψ z y a b) := by
    ext z
    rw [divFreeMatrixKernel_finTwo_eq_divFreeMatrixKernel2D h2.contDiffAt]
  have h0 :
      fderiv ℝ (fun z ↦ divFreeMatrixKernel2D ψ z y a 0) x (EuclideanSpace.single 0 1) =
        fderiv ℝ (fun z ↦ divFreeMatrixKernel ψ z y a 0) x (EuclideanSpace.single 0 1) :=
    congrArg (fun f : EuclideanSpace ℝ (Fin 2) → ℝ ↦ fderiv ℝ f x (EuclideanSpace.single 0 1))
      (hfun 0)
  have h1 :
      fderiv ℝ (fun z ↦ divFreeMatrixKernel2D ψ z y a 1) x (EuclideanSpace.single 1 1) =
        fderiv ℝ (fun z ↦ divFreeMatrixKernel ψ z y a 1) x (EuclideanSpace.single 1 1) :=
    congrArg (fun f : EuclideanSpace ℝ (Fin 2) → ℝ ↦ fderiv ℝ f x (EuclideanSpace.single 1 1))
      (hfun 1)
  rw [h0, h1]
  exact (Fin.sum_univ_two fun b ↦
    fderiv ℝ (fun z ↦ divFreeMatrixKernel ψ z y a b) x (EuclideanSpace.single b 1)).symm.trans
    (div_row_divFreeMatrixKernel_eq_zero hψ y x a)

end DivFreeKernel

end Papers.arxiv_2609_30049
