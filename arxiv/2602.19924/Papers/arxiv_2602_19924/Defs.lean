module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: C. Muñoz-Cabello, T. Nishimura, R. Oset
   Sinha, "Recovery problem of parametrizations from Legendre data", arXiv:2602.19924v1,
   https://arxiv.org/abs/2602.19924v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import TauCeti.Geometry.Manifold.ContMDiffMap.WeakWhitney.Open
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Core Definitions for Recovery of Parametrizations from Legendre Data

This module defines the fundamental geometric objects from Section 2 of
C. Muñoz-Cabello, T. Nishimura, and R. Oset Sinha, *Recovery problem of parametrizations from
Legendre data* (`arXiv:2602.19924`):

* Gauss mappings, height functions, hyperplane families, frontals (Definition 1), and envelopes
  created by hyperplane families (Definition 2), together with their equivalence and partial
  differential equation characterization;
* Regular points, regular frontals (Definition 3), pseudo regular frontals (Definition 4), and
  Legendre data (Definition 5);
* Jacobian matrices, `n × n` minors, cofactor normal fields, the sum-of-squares regularity
  function `Φ_f`, and the Gauss-regularity determinant `D_f`;
* The canonical coordinate-free recovery operator `recoverFromLegendreData`;
* The function spaces `A(U_n, ℝ^{n+1})`, `RM(U_n, ℝ^{n+1})`, and `PRF(U_n, ℝ^{n+1})` as subsets
  of `C^∞(U_n, ℝ^{n+1})` endowed with the weak Whitney `C^∞` topology.
-/

public section

noncomputable section

open Set Topology TopologicalSpace Filter
open scoped Matrix Manifold ContDiff TauCeti.ManifoldWeakWhitney

namespace Papers.arxiv_2602_19924

section GeometricDefs

variable {n m : ℕ}

/-- The unit `n`-sphere `S^n ⊂ ℝ^{n+1}` as a metric sphere in `EuclideanSpace ℝ (Fin (n + 1))`. -/
def unitSphere (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- Membership in `unitSphere n` is equivalent to having Euclidean norm `1`. -/
@[simp]
theorem mem_unitSphere_iff (v : EuclideanSpace ℝ (Fin (n + 1))) :
    v ∈ unitSphere n ↔ ‖v‖ = 1 := by
  simp [unitSphere]

/-- A real-analytic map `ν : U → S^n` is a *Gauss mapping* of `f : U → ℝ^{n+1}` on `U` if
`df_x(v) · ν(x) = 0` for every `x ∈ U` and every `v ∈ ℝ^n` (Definition 1). -/
def IsGaussMap (U : Set (EuclideanSpace ℝ (Fin n)))
    (f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  AnalyticOnNhd ℝ ν U ∧
    (∀ x ∈ U, ν x ∈ unitSphere n) ∧
    (∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (fderiv ℝ f x v) (ν x) = 0)

/-- Characterization of `IsGaussMap`. -/
theorem isGaussMap_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} :
    IsGaussMap U f ν ↔
      AnalyticOnNhd ℝ ν U ∧
        (∀ x ∈ U, ‖ν x‖ = 1) ∧
        (∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (fderiv ℝ f x v) (ν x) = 0) := by
  simp [IsGaussMap]

/-- The *height function* `a(x) = f(x) · ν(x)` associated to `f` and its Gauss map `ν`. -/
def heightFunction (f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  inner ℝ (f x) (ν x)

/-- Evaluation of `heightFunction`. -/
@[simp]
theorem heightFunction_apply (f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    heightFunction f ν x = inner ℝ (f x) (ν x) := by rfl

/-- The affine hyperplane `H_{(v, c)} = { X ∈ ℝ^{n+1} | X · v = c }`. -/
def hyperplane (v : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ) :
    Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  { X | inner ℝ X v = c }

/-- Membership in `hyperplane v c`. -/
@[simp]
theorem mem_hyperplane_iff (v : EuclideanSpace ℝ (Fin (n + 1))) (c : ℝ)
    (X : EuclideanSpace ℝ (Fin (n + 1))) :
    X ∈ hyperplane v c ↔ inner ℝ X v = c := by rfl

/-- The hyperplane family `ℋ_{(ν, a)} = { H_{(ν(x), a(x))} }_{x ∈ U}`. -/
def hyperplaneFamily (U : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    U → Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  fun x => hyperplane (ν x.1) (a x.1)

/-- Evaluation of `hyperplaneFamily`. -/
@[simp]
theorem hyperplaneFamily_apply (U : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (x : U) :
    hyperplaneFamily U ν a x = hyperplane (ν x.1) (a x.1) := by rfl

/-- **Definition 1** (`_23022026_recovery.tex:354`): A real-analytic mapping `f : U → ℝ^{n+1}` is a
*frontal* if it admits a real-analytic Gauss mapping `ν : U → S^n`. -/
def IsFrontal (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  AnalyticOnNhd ℝ f U ∧ ∃ ν, IsGaussMap U f ν

/-- Characterization of `IsFrontal`. -/
theorem isFrontal_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} :
    IsFrontal U f ↔ AnalyticOnNhd ℝ f U ∧ ∃ ν, IsGaussMap U f ν := by rfl

/-- **Definition 2** (`_23022026_recovery.tex:414`): A real-analytic mapping `f : U → ℝ^{n+1}` is
an *envelope created by* the hyperplane family `ℋ_{(ν, a)}` if `f(x) ∈ H_{(ν(x), a(x))}` and
`df_x(v) · ν(x) = 0` for all `x ∈ U` and `v ∈ ℝ^n`. -/
def IsEnvelope (U : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  AnalyticOnNhd ℝ f U ∧
    (∀ x ∈ U, f x ∈ hyperplane (ν x) (a x)) ∧
    (∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (fderiv ℝ f x v) (ν x) = 0)

/-- Characterization of `IsEnvelope`. -/
theorem isEnvelope_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} :
    IsEnvelope U ν a f ↔
      AnalyticOnNhd ℝ f U ∧
        (∀ x ∈ U, inner ℝ (f x) (ν x) = a x) ∧
        (∀ x ∈ U, ∀ v : EuclideanSpace ℝ (Fin n), inner ℝ (fderiv ℝ f x v) (ν x) = 0) := by
  rfl

/-- Equivalence between envelopes of `ℋ_{(ν, a)}` and frontals with Gauss map `ν` and height
function `a` (`_23022026_recovery.tex:456-467`). -/
theorem isEnvelope_iff_isGaussMap_and_height {U : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    (hν_an : AnalyticOnNhd ℝ ν U) (hν_unit : ∀ x ∈ U, ν x ∈ unitSphere n) :
    IsEnvelope U ν a f ↔
      AnalyticOnNhd ℝ f U ∧ IsGaussMap U f ν ∧ ∀ x ∈ U, heightFunction f ν x = a x := by
  constructor
  · rintro ⟨hf, hha, horth⟩
    exact ⟨hf, ⟨hν_an, hν_unit, horth⟩, hha⟩
  · rintro ⟨hf, ⟨_, _, horth⟩, hha⟩
    exact ⟨hf, hha, horth⟩

/-- Coordinate PDE characterization of envelopes (`_23022026_recovery.tex:431-449`):
`∂f/∂x_i(x) · ν(x) = 0` for `i = 1, ..., n` and `f(x) · ν(x) = a(x)`. -/
theorem isEnvelope_iff_partial_derivs {U : Set (EuclideanSpace ℝ (Fin n))}
    {ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))}
    {a : EuclideanSpace ℝ (Fin n) → ℝ}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} :
    IsEnvelope U ν a f ↔
      AnalyticOnNhd ℝ f U ∧
        (∀ x ∈ U, inner ℝ (f x) (ν x) = a x) ∧
        (∀ x ∈ U, ∀ i : Fin n,
          inner ℝ (fderiv ℝ f x (EuclideanSpace.single i 1)) (ν x) = 0) := by
  constructor
  · rintro ⟨hf, hha, horth⟩
    exact ⟨hf, hha, fun x hx i => horth x hx (EuclideanSpace.single i 1)⟩
  · rintro ⟨hf, hha, hpart⟩
    refine ⟨hf, hha, fun x hx v => ?_⟩
    have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
      ext j
      simp [Pi.single_apply]
    rw [hv, map_sum, sum_inner]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, real_inner_smul_left, hpart x hx i, mul_zero]

/-- A point `x ∈ U` is a *regular point* of `g : U → ℝ^m` if `dg_x : ℝ^n → ℝ^m` is injective. -/
def IsRegularPoint (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  x ∈ U ∧ Function.Injective (fderiv ℝ g x)

/-- Characterization of `IsRegularPoint`. -/
@[simp]
theorem isRegularPoint_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    IsRegularPoint U g x ↔ x ∈ U ∧ Function.Injective (fderiv ℝ g x) := by rfl

/-- The regular locus `Reg(g) = { x ∈ U | x is a regular point of g }`. -/
def regularSet (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  { x | IsRegularPoint U g x }

/-- Membership in `regularSet U g`. -/
@[simp]
theorem mem_regularSet_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ regularSet U g ↔ x ∈ U ∧ Function.Injective (fderiv ℝ g x) := by rfl

/-- `regularSet U g` is a subset of `U`. -/
theorem regularSet_subset {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)} :
    regularSet U g ⊆ U :=
  fun _ hx => hx.1

/-- The Jacobian matrix `Jg(x) ∈ Mat_{m × n}(ℝ)` with `(j, i)`-entry `∂g_j/∂x_i(x)`. -/
def jacobianMatrix (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) : Matrix (Fin m) (Fin n) ℝ :=
  Matrix.of fun j i => fderiv ℝ g x (EuclideanSpace.single i 1) j

/-- Entry formula for `jacobianMatrix`. -/
@[simp]
theorem jacobianMatrix_apply (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) (i : Fin n) :
    jacobianMatrix g x j i = fderiv ℝ g x (EuclideanSpace.single i 1) j := by rfl

/-- Applying `fderiv ℝ g x` in coordinates equals matrix-vector multiplication by
`jacobianMatrix g x`. -/
theorem fderiv_apply_eq_jacobianMatrix_mulVec
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x v : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    fderiv ℝ g x v j = (jacobianMatrix g x).mulVec (fun i => v i) j := by
  have hv : v = ∑ i : Fin n, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext k
    simp [Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- A point `x ∈ U` is regular for `g` iff the Gram matrix `(Jg(x))ᵀ (Jg(x))` has nonzero
determinant. -/
theorem injective_fderiv_iff_gram_det_ne_zero
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m))
    (x : EuclideanSpace ℝ (Fin n)) :
    Function.Injective (fderiv ℝ g x) ↔
      ((jacobianMatrix g x)ᵀ * jacobianMatrix g x).det ≠ 0 := by
  set J := jacobianMatrix g x
  have hker : ∀ v : EuclideanSpace ℝ (Fin n),
      fderiv ℝ g x v = 0 ↔ J.mulVec (fun i => v i) = 0 := by
    intro v
    constructor
    · intro h
      ext j
      rw [← fderiv_apply_eq_jacobianMatrix_mulVec, h]
      rfl
    · intro h
      ext j
      rw [fderiv_apply_eq_jacobianMatrix_mulVec, h]
      rfl
  have hgram : ∀ w : Fin n → ℝ, (Jᵀ * J).mulVec w = 0 ↔ J.mulVec w = 0 := by
    intro w
    constructor
    · intro h
      have hdot : dotProduct (J.mulVec w) (J.mulVec w) = 0 := by
        calc dotProduct (J.mulVec w) (J.mulVec w)
            = dotProduct w (Jᵀ.mulVec (J.mulVec w)) := by
              simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Finset.mul_sum,
                Finset.sum_mul]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
              refine Finset.sum_congr rfl fun k _ => by ring
          _ = dotProduct w ((Jᵀ * J).mulVec w) := by rw [Matrix.mulVec_mulVec]
          _ = 0 := by rw [h, dotProduct_zero]
      ext j
      have hsum : ∑ k : Fin m, (J.mulVec w k) ^ 2 = 0 := by
        simpa [dotProduct, sq] using hdot
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (J.mulVec w k))).mp
        hsum j (Finset.mem_univ j)
      exact sq_eq_zero_iff.mp hsq
    · intro h
      rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_zero]
  have hinj_iff : Function.Injective (fderiv ℝ g x) ↔
      ∀ v : EuclideanSpace ℝ (Fin n), fderiv ℝ g x v = 0 → v = 0 := by
    constructor
    · intro h v hv
      exact h (by rw [hv, map_zero])
    · intro h v₁ v₂ hEq
      have hsub : fderiv ℝ g x (v₁ - v₂) = 0 := by rw [map_sub, hEq, sub_self]
      exact sub_eq_zero.mp (h (v₁ - v₂) hsub)
  rw [hinj_iff]
  constructor
  · intro hinj
    rw [ne_eq, ← Matrix.exists_mulVec_eq_zero_iff]
    rintro ⟨w, hw_ne, hw0⟩
    have hJw := (hgram w).mp hw0
    set v : EuclideanSpace ℝ (Fin n) := (EuclideanSpace.equiv (Fin n) ℝ).symm w
    have hv0 : v = 0 := hinj v ((hker v).mpr hJw)
    apply hw_ne
    ext i
    exact congr_fun (congr_arg WithLp.ofLp hv0) i
  · intro hdet v hv
    have hJw : J.mulVec (fun i => v i) = 0 := (hker v).mp hv
    have hGw : (Jᵀ * J).mulVec (fun i => v i) = 0 := (hgram _).mpr hJw
    have hw0 : (fun i => v i) = 0 := Matrix.eq_zero_of_mulVec_eq_zero hdet hGw
    ext i
    exact congr_fun hw0 i

/-- The regular locus `Reg(g)` is open whenever `U` is open and `fderiv ℝ g` is continuous on `U`
(`_23022026_recovery.tex:624-627, 654`). -/
theorem isOpen_regularSet {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    (hU : IsOpen U) (hg : ContinuousOn (fderiv ℝ g) U) :
    IsOpen (regularSet U g) := by
  have hcont_entry : ∀ (j : Fin m) (i : Fin n),
      ContinuousOn (fun x => jacobianMatrix g x j i) U := by
    intro j i
    have hev : Continuous (fun L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin m) =>
        L (EuclideanSpace.single i 1) j) :=
      (EuclideanSpace.proj j).continuous.comp
        (ContinuousLinearMap.apply ℝ (EuclideanSpace ℝ (Fin m))
          (EuclideanSpace.single i 1)).continuous
    exact hev.comp_continuousOn hg
  have hsum : ∀ {ι : Type} (s : Finset ι) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i ∈ s, ContinuousOn (F i) U) → ContinuousOn (fun x => ∑ i ∈ s, F i x) U := by
    intro ι s F
    classical
    refine Finset.induction_on s (fun _ => by simpa using continuousOn_const) ?_
    intro a s ha ih hF
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hprod : ∀ {ι : Type} (s : Finset ι) (F : ι → EuclideanSpace ℝ (Fin n) → ℝ),
      (∀ i ∈ s, ContinuousOn (F i) U) → ContinuousOn (fun x => ∏ i ∈ s, F i x) U := by
    intro ι s F
    classical
    refine Finset.induction_on s (fun _ => by simpa using continuousOn_const) ?_
    intro a s ha ih hF
    simp only [Finset.prod_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).mul
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))
  have hcont_gram_entry : ∀ (i k : Fin n),
      ContinuousOn (fun x => ((jacobianMatrix g x)ᵀ * jacobianMatrix g x) i k) U := by
    intro i k
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact hsum Finset.univ (fun j x => jacobianMatrix g x j i * jacobianMatrix g x j k)
      fun j _ => (hcont_entry j i).mul (hcont_entry j k)
  have hcont_det : ContinuousOn (fun x => ((jacobianMatrix g x)ᵀ * jacobianMatrix g x).det) U := by
    simp only [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
    exact hsum Finset.univ
      (fun σ x => ((Equiv.Perm.sign σ : ℤ) : ℝ) *
        ∏ i : Fin n, ((jacobianMatrix g x)ᵀ * jacobianMatrix g x) (σ i) i)
      fun σ _ => continuousOn_const.mul <|
        hprod Finset.univ
          (fun i x => ((jacobianMatrix g x)ᵀ * jacobianMatrix g x) (σ i) i)
          fun i _ => hcont_gram_entry (σ i) i
  have heq : regularSet U g =
      U ∩ (fun x => ((jacobianMatrix g x)ᵀ * jacobianMatrix g x).det) ⁻¹' {0}ᶜ := by
    ext x
    simp [regularSet, injective_fderiv_iff_gram_det_ne_zero]
  rw [heq]
  exact hcont_det.isOpen_inter_preimage hU isClosed_singleton.isOpen_compl

/-- A frontal `(f, ν)` on `U` is *regular* with respect to its Gauss map `ν` if `Reg(ν)` is dense
in `U` (Definition 3, `_23022026_recovery.tex:612`). -/
def IsRegularFrontalWith (U : Set (EuclideanSpace ℝ (Fin n)))
    (f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  AnalyticOnNhd ℝ f U ∧ IsGaussMap U f ν ∧ U ⊆ closure (regularSet U ν)

/-- Characterization of `IsRegularFrontalWith`. -/
theorem isRegularFrontalWith_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} :
    IsRegularFrontalWith U f ν ↔
      AnalyticOnNhd ℝ f U ∧ IsGaussMap U f ν ∧ U ⊆ closure (regularSet U ν) := by rfl

/-- **Definition 3** (`_23022026_recovery.tex:612`): A frontal `f : U → ℝ^{n+1}` is a *regular
frontal* if it admits a Gauss mapping `ν : U → S^n` whose regular locus `Reg(ν)` is dense in `U`. -/
def IsRegularFrontal (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∃ ν, IsRegularFrontalWith U f ν

/-- Characterization of `IsRegularFrontal`. -/
theorem isRegularFrontal_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} :
    IsRegularFrontal U f ↔ ∃ ν, IsRegularFrontalWith U f ν := by rfl

/-- A real-analytic map `f : U → ℝ^{n+1}` is a *pseudo regular frontal* with Gauss map `ν` on
`Reg(f)` if `Reg(f)` is dense in `U`, `ν` is a Gauss map of `f|_{Reg(f)}`, and `Reg(ν)` is dense
in `Reg(f)` (Definition 4, `_23022026_recovery.tex:630`). -/
def IsPseudoRegularFrontalWith (U : Set (EuclideanSpace ℝ (Fin n)))
    (f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  AnalyticOnNhd ℝ f U ∧
    U ⊆ closure (regularSet U f) ∧
    IsGaussMap (regularSet U f) f ν ∧
    regularSet U f ⊆ closure (regularSet (regularSet U f) ν)

/-- Characterization of `IsPseudoRegularFrontalWith`. -/
theorem isPseudoRegularFrontalWith_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {f ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} :
    IsPseudoRegularFrontalWith U f ν ↔
      AnalyticOnNhd ℝ f U ∧
        U ⊆ closure (regularSet U f) ∧
        IsGaussMap (regularSet U f) f ν ∧
        regularSet U f ⊆ closure (regularSet (regularSet U f) ν) := by rfl

/-- **Definition 4** (`_23022026_recovery.tex:630`): A real-analytic mapping `f : U → ℝ^{n+1}` is a
*pseudo regular frontal* if `Reg(f)` is dense in `U` and there exists a Gauss mapping
`ν : Reg(f) → S^n` of `f|_{Reg(f)}` with `Reg(ν)` dense in `Reg(f)`. -/
def IsPseudoRegularFrontal (U : Set (EuclideanSpace ℝ (Fin n)))
    (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))) : Prop :=
  ∃ ν, IsPseudoRegularFrontalWith U f ν

/-- Characterization of `IsPseudoRegularFrontal`. -/
theorem isPseudoRegularFrontal_iff {U : Set (EuclideanSpace ℝ (Fin n))}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1))} :
    IsPseudoRegularFrontal U f ↔ ∃ ν, IsPseudoRegularFrontalWith U f ν := by rfl

/-- **Definition 5** (`_23022026_recovery.tex:729`): The *Legendre data* of a pseudo regular
frontal (or regular frontal) on `S = Reg(ν)` is the family `{ (ν(x), a(x)) }_{x ∈ S}`. -/
def legendreData (S : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) :
    S → EuclideanSpace ℝ (Fin (n + 1)) × ℝ :=
  fun x => (ν x.1, a x.1)

/-- Evaluation of `legendreData`. -/
@[simp]
theorem legendreData_apply (S : Set (EuclideanSpace ℝ (Fin n)))
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (x : S) :
    legendreData S ν a x = (ν x.1, a x.1) := by rfl

/-- The `k`-th `n × n` Jacobian minor `M_{f, k}(x)` obtained by deleting row `k` from `Jf(x)`
(`_23022026_recovery.tex:1239-1258`). -/
def jacobianMinor (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ((jacobianMatrix f x).submatrix k.succAbove id).det

/-- Evaluation of `jacobianMinor`. -/
@[simp]
theorem jacobianMinor_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (k : Fin (n + 1)) (x : EuclideanSpace ℝ (Fin n)) :
    jacobianMinor f k x = ((jacobianMatrix f x).submatrix k.succAbove id).det := by rfl

/-- The cofactor normal vector `N_f(x) = ((-1)^k M_{f, k}(x))_{k}` in `ℝ^{n+1}`. -/
def cofactorNormal (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm fun k => (-1 : ℝ) ^ (k : ℕ) * jacobianMinor f k x

/-- Coordinate formula for `cofactorNormal`. -/
@[simp]
theorem cofactorNormal_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (k : Fin (n + 1)) :
    cofactorNormal f x k = (-1 : ℝ) ^ (k : ℕ) * jacobianMinor f k x := by rfl

/-- The sum-of-squares regularity function `Φ_f(x) = ∑_{k=1}^{n+1} (M_{f, k}(x))^2`
(`_23022026_recovery.tex:1259-1263`). -/
def phiMap (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ k : Fin (n + 1), (jacobianMinor f k x) ^ 2

/-- Evaluation of `phiMap`. -/
@[simp]
theorem phiMap_apply (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    phiMap f x = ∑ k : Fin (n + 1), (jacobianMinor f k x) ^ 2 := by rfl

/-- The real-analytic Gauss-regularity determinant
`D_f(x) = det(N_f(x), ∂N_f/∂x_1(x), ..., ∂N_f/∂x_n(x))` on `U_n`. -/
def gaussRegDet (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (Matrix.of fun (r c : Fin (n + 1)) =>
    c.cases (cofactorNormal f x r)
      (fun i => fderiv ℝ (cofactorNormal f) x (EuclideanSpace.single i 1) r)).det

/-- Evaluation of `gaussRegDet`. -/
theorem gaussRegDet_def (f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) :
    gaussRegDet f x =
      (Matrix.of fun (r c : Fin (n + 1)) =>
        c.cases (cofactorNormal f x r)
          (fun i => fderiv ℝ (cofactorNormal f) x (EuclideanSpace.single i 1) r)).det := by rfl

/-- Canonical coordinate-free recovery operator expressing `f(x)` at `x ∈ Reg(ν)` solely in terms
of the Legendre data `(ν, a)` and their first derivatives at `x`:
`R(ν, a)(x) = a(x) ν(x) + dν_x(((dν_x)ᵀ dν_x)⁻¹ ∇a(x))`. -/
def recoverFromLegendreData
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin (n + 1)) :=
  let J := jacobianMatrix ν x
  let g : Fin n → ℝ := fun i => fderiv ℝ a x (EuclideanSpace.single i 1)
  let c : Fin n → ℝ := (Jᵀ * J)⁻¹.mulVec g
  a x • ν x + ∑ i : Fin n, c i • fderiv ℝ ν x (EuclideanSpace.single i 1)

/-- Definition lemma for `recoverFromLegendreData`. -/
theorem recoverFromLegendreData_def
    (ν : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (a : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    recoverFromLegendreData ν a x =
      a x • ν x +
        ∑ i : Fin n,
          (((jacobianMatrix ν x)ᵀ * jacobianMatrix ν x)⁻¹.mulVec
              (fun j => fderiv ℝ a x (EuclideanSpace.single j 1)) i) •
            fderiv ℝ ν x (EuclideanSpace.single i 1) := by rfl

end GeometricDefs

section FunctionSpaces

variable {n : ℕ}

/-- The smooth mapping space `C^∞(U_n, ℝ^{n+1})` for an open subset `U_n ⊆ ℝ^n`. -/
abbrev SmoothMapSpace (U : Opens (EuclideanSpace ℝ (Fin n))) : Type :=
  C^∞⟮𝓘(ℝ, EuclideanSpace ℝ (Fin n)), U;
    𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))), EuclideanSpace ℝ (Fin (n + 1))⟯

/-- Zero extension of a map on an open subset `U ⊆ ℝ^n` to all of `ℝ^n`. -/
def extZero (U : Opens (EuclideanSpace ℝ (Fin n))) (f : SmoothMapSpace U) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)) :=
  Function.extend Subtype.val f (fun _ => 0)

/-- Definition lemma for `extZero`. -/
theorem extZero_def (U : Opens (EuclideanSpace ℝ (Fin n))) (f : SmoothMapSpace U) :
    extZero U f = Function.extend Subtype.val f (fun _ => 0) := by rfl

/-- Evaluating `extZero U f` at a point of `U` recovers `f`. -/
@[simp]
theorem extZero_apply (U : Opens (EuclideanSpace ℝ (Fin n))) (f : SmoothMapSpace U) (x : U) :
    extZero U f x.1 = f x :=
  Subtype.val_injective.extend_apply f (fun _ => 0) x

/-- The subset `A(U_n, ℝ^{n+1}) ⊆ C^∞(U_n, ℝ^{n+1})` of real-analytic mappings
(`_23022026_recovery.tex:762, 1101`). -/
def analyticMapSet (U : Opens (EuclideanSpace ℝ (Fin n))) : Set (SmoothMapSpace U) :=
  { f | AnalyticOnNhd ℝ (extZero U f) (U : Set _) }

/-- Membership in `analyticMapSet U`. -/
@[simp]
theorem mem_analyticMapSet_iff {U : Opens (EuclideanSpace ℝ (Fin n))} {f : SmoothMapSpace U} :
    f ∈ analyticMapSet U ↔ AnalyticOnNhd ℝ (extZero U f) (U : Set _) := by rfl

/-- The subset `RM(U_n, ℝ^{n+1}) ⊆ A(U_n, ℝ^{n+1})` of real-analytic mappings whose regular locus
is dense in `U_n` (`_23022026_recovery.tex:1062`). -/
def regularMapSet (U : Opens (EuclideanSpace ℝ (Fin n))) : Set (SmoothMapSpace U) :=
  { f | AnalyticOnNhd ℝ (extZero U f) (U : Set _) ∧
      (U : Set _) ⊆ closure (regularSet (U : Set _) (extZero U f)) }

/-- Membership in `regularMapSet U`. -/
@[simp]
theorem mem_regularMapSet_iff {U : Opens (EuclideanSpace ℝ (Fin n))} {f : SmoothMapSpace U} :
    f ∈ regularMapSet U ↔
      AnalyticOnNhd ℝ (extZero U f) (U : Set _) ∧
        (U : Set _) ⊆ closure (regularSet (U : Set _) (extZero U f)) := by rfl

/-- The subset `PRF(U_n, ℝ^{n+1}) ⊆ RM(U_n, ℝ^{n+1})` of pseudo regular frontals
(`_23022026_recovery.tex:767`). -/
def pseudoRegularFrontalSet (U : Opens (EuclideanSpace ℝ (Fin n))) : Set (SmoothMapSpace U) :=
  { f | IsPseudoRegularFrontal (U : Set _) (extZero U f) }

/-- Membership in `pseudoRegularFrontalSet U`. -/
@[simp]
theorem mem_pseudoRegularFrontalSet_iff {U : Opens (EuclideanSpace ℝ (Fin n))}
    {f : SmoothMapSpace U} :
    f ∈ pseudoRegularFrontalSet U ↔ IsPseudoRegularFrontal (U : Set _) (extZero U f) := by rfl

/-- Inclusion `PRF(U_n, ℝ^{n+1}) ⊆ RM(U_n, ℝ^{n+1})` (`_23022026_recovery.tex:1072-1076`). -/
theorem pseudoRegularFrontalSet_subset_regularMapSet (U : Opens (EuclideanSpace ℝ (Fin n))) :
    pseudoRegularFrontalSet U ⊆ regularMapSet U := by
  rintro f ⟨_, hf, hreg, _, _⟩
  exact ⟨hf, hreg⟩

/-- Inclusion `RM(U_n, ℝ^{n+1}) ⊆ A(U_n, ℝ^{n+1})` (`_23022026_recovery.tex:1072-1076`). -/
theorem regularMapSet_subset_analyticMapSet (U : Opens (EuclideanSpace ℝ (Fin n))) :
    regularMapSet U ⊆ analyticMapSet U :=
  fun _ hf => hf.1

/-- Construct a `SmoothMapSpace U` from a real-analytic function `g : ℝ^n → ℝ^{n+1}` on `U`. -/
def smoothMapOfAnalyticOnNhd (U : Opens (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (hg : AnalyticOnNhd ℝ g (U : Set _)) : SmoothMapSpace U :=
  ⟨fun x : U => g x.1, by
    have hcd : ContDiffOn ℝ (∞ : ℕ∞ω) g (U : Set _) :=
      hg.contDiffOn U.isOpen.uniqueDiffOn
    exact (contMDiffOn_iff_contDiffOn.mpr hcd).comp_contMDiff contMDiff_subtype_val (fun x => x.2)⟩

/-- Evaluation of `smoothMapOfAnalyticOnNhd`. -/
@[simp]
theorem smoothMapOfAnalyticOnNhd_apply (U : Opens (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (hg : AnalyticOnNhd ℝ g (U : Set _)) (x : U) :
    smoothMapOfAnalyticOnNhd U g hg x = g x.1 := by rfl

/-- `extZero` of `smoothMapOfAnalyticOnNhd U g hg` agrees with `g` on `U`. -/
theorem extZero_smoothMapOfAnalyticOnNhd_eqOn (U : Opens (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (hg : AnalyticOnNhd ℝ g (U : Set _)) :
    EqOn (extZero U (smoothMapOfAnalyticOnNhd U g hg)) g (U : Set _) := by
  intro x hx
  exact extZero_apply U (smoothMapOfAnalyticOnNhd U g hg) ⟨x, hx⟩

/-- `smoothMapOfAnalyticOnNhd U g hg` belongs to `analyticMapSet U`. -/
theorem smoothMapOfAnalyticOnNhd_mem_analyticMapSet (U : Opens (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n + 1)))
    (hg : AnalyticOnNhd ℝ g (U : Set _)) :
    smoothMapOfAnalyticOnNhd U g hg ∈ analyticMapSet U :=
  hg.congr U.isOpen (extZero_smoothMapOfAnalyticOnNhd_eqOn U g hg).symm

end FunctionSpaces

end Papers.arxiv_2602_19924

end
end
