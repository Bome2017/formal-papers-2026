module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Philipp J. di Dio, "Linear Operators T : R[x_1,...,x_n] -> R[x_1,...,x_n] and K-Positivity
Preserver: A Short Review", arXiv:2602.00967 (v1), https://arxiv.org/abs/2602.00967. Original
paper copyright (c) 2026 Philipp J. di Dio, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import PaperLib.Geometry.Lie.FrechetLieGroup
public import Papers.arxiv_2602_00967.InfinitelyDivisibleGenerators
public import Papers.arxiv_2602_00967.PowerSeriesFrechet

import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.StdBasis

/-!
# Regular Fréchet Lie Group Structure on Constant-Coefficient Differential Operators

This module formalizes Subsection 2.3 (Definition 2.2, lines 295–315) and the regular Fréchet
Lie group structure on constant-coefficient differential operators from Section 6 (Definition 6.2
and Theorem 6.3, , lines 710–732) of Philipp J. di Dio,
*"Linear Operators $T : \mathbb{R}[x_1,\dots,x_n] \to \mathbb{R}[x_1,\dots,x_n]$ and
$K$-Positivity Preserver: A Short Review"* (`arXiv:2602.00967v1`), proved under standard Lean
axioms:

1. **Model Fréchet hyperplane, Lie algebra $\mathfrak{d}_c$, and group $\mathfrak{D}_c$**:
   `constDiffModelSubmodule`, `ConstDiffModel`, `ConstDiffLieAlg`, and `ConstDiffGroup`, equipped
   with canonical Fréchet topologies matching $\mathbb{R}^{\mathbb{N}_0^n} \cong
   \mathbb{R}[[x_1,\dots,x_n]]$, injective operator homomorphisms onto `constDiffLieAlgSet n` and
   `constDiffGroupSet n`, commutative non-unital ring and abelian Fréchet Lie algebra structure on
   `ConstDiffLieAlg n`, commutative group structure on `ConstDiffGroup n`, and global homeomorphic
   chart `constDiffGroupChart n : ConstDiffGroup n ≃ₜ ConstDiffModel n`.
2. **Dimension dichotomy ($n = 0$ vs $n \ge 1$)**: `finite_constDiffModel_zero` shows
   `ConstDiffModel 0` is 0-dimensional, whereas `not_module_finite_constDiffModel` and
   `not_module_finite_constDiffLieAlg` prove infinite-dimensionality whenever $n \ge 1$.
3. **Exponential, logarithm, Bastiani $C^\infty$ smoothness, and directional derivative at $0$**:
   `constGroupExp` and `constGroupLog` are mutually inverse continuous/smooth group isomorphisms
   matching `polyExp` and `constLogOp` on `Module.End ℝ (MvPolynomial (Fin n) ℝ)` and the
   LF-space power series, with `BastianiDiff.ContDiff ⊤` in charts and tangent derivative at $0$
   given by `ConstDiffLieAlg.toModelCLE n`.
4. **Regular Fréchet Lie group (Theorem 6.3 and Definition 2.2)**:
   `isRegularFrechetLieGroup_constDiffGroup` and (for $n \ge 1$)
   `isInfiniteDimRegularFrechetLieGroup_constDiffGroup`, together with explicit right evolution
   `constGroupEvol` and $C^1$-curve characterization `contDiff_one_curve_constDiffGroup_iff`.

## Main declarations

* `Papers.arxiv_2602_00967.constDiffModelSubmodule`,
  `Papers.arxiv_2602_00967.ConstDiffModel`,
  `Papers.arxiv_2602_00967.ConstDiffLieAlg`,
  `Papers.arxiv_2602_00967.ConstDiffGroup`.
* `Papers.arxiv_2602_00967.constDiffGroupChart`,
  `Papers.arxiv_2602_00967.constGroupExp`,
  `Papers.arxiv_2602_00967.constGroupLog`.
* `Papers.arxiv_2602_00967.contDiff_chart_constGroupExp`,
  `Papers.arxiv_2602_00967.contDiff_constGroupLog_chart_symm`,
  `Papers.arxiv_2602_00967.hasDirectionalDerivAt_chart_constGroupExp`.
* `Papers.arxiv_2602_00967.isRegularFrechetLieGroup_constDiffGroup`,
  `Papers.arxiv_2602_00967.isInfiniteDimRegularFrechetLieGroup_constDiffGroup`,
  `Papers.arxiv_2602_00967.constGroupEvol`,
  `Papers.arxiv_2602_00967.constDiffGroup_isCommutativeRegularFrechetLieGroup`.

## Source correspondence

Anchored to `2026-01-13-DDG-ConfProc.tex` (`arXiv:2602.00967v1`):

* Subsection 2.3, Definition 2.2 (, lines 295–315): regular Fréchet
  Lie group axioms `(i)–(vi)` via `FrechetLie.IsRegularFrechetLieGroup` and
  `FrechetLie.IsInfiniteDimRegularFrechetLieGroup`.
* Section 6, Definition 6.2 & Theorem 6.3 (, lines 710–732):
  `ConstDiffGroup`, `ConstDiffLieAlg`, `constGroupExp`, `constGroupLog`,
  `isRegularFrechetLieGroup_constDiffGroup`, `isInfiniteDimRegularFrechetLieGroup_constDiffGroup`,
  and `constDiffGroup_isCommutativeRegularFrechetLieGroup`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_00967

open Filter Set Topology TopologicalSpace OpenPartialHomeomorph
open scoped BigOperators Manifold MvPowerSeries.WithPiTopology unitInterval

/-! ### Part 1: Model Fréchet space, Lie algebra $\mathfrak{d}_c$, and group $\mathfrak{D}_c$ -/

section ModelSpaceAndConvolution

private lemma multiConv_zero_index {n : ℕ} (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) :
    multiConv c₁ c₂ 0 = c₁ 0 * c₂ 0 := by
  have hIic0 : Finset.Iic (0 : Fin n →₀ ℕ) = {0} := by
    ext α; simp
  simp [multiConv_apply, hIic0]

private lemma multiConv_assoc {n : ℕ} (c₁ c₂ c₃ : (Fin n →₀ ℕ) → ℝ) :
    multiConv (multiConv c₁ c₂) c₃ = multiConv c₁ (multiConv c₂ c₃) := by
  apply constDiffOp_injective
  rw [← constDiffOp_mul, ← constDiffOp_mul, ← constDiffOp_mul, ← constDiffOp_mul, mul_assoc]

private lemma multiConv_add_left {n : ℕ} (c₁ c₂ c₃ : (Fin n →₀ ℕ) → ℝ) :
    multiConv (c₁ + c₂) c₃ = multiConv c₁ c₃ + multiConv c₂ c₃ := by
  apply constDiffOp_injective
  rw [← constDiffOp_mul, constDiffOp_add, add_mul, constDiffOp_add, constDiffOp_mul,
    constDiffOp_mul]

private lemma multiConv_add_right {n : ℕ} (c₁ c₂ c₃ : (Fin n →₀ ℕ) → ℝ) :
    multiConv c₁ (c₂ + c₃) = multiConv c₁ c₂ + multiConv c₁ c₃ := by
  apply constDiffOp_injective
  rw [← constDiffOp_mul, constDiffOp_add, mul_add, constDiffOp_add, constDiffOp_mul,
    constDiffOp_mul]

private lemma multiConv_zero_left {n : ℕ} (c : (Fin n →₀ ℕ) → ℝ) :
    multiConv 0 c = 0 := by
  apply constDiffOp_injective
  rw [← constDiffOp_mul, constDiffOp_zero, zero_mul]

private lemma multiConv_zero_right {n : ℕ} (c : (Fin n →₀ ℕ) → ℝ) :
    multiConv c 0 = 0 := by
  apply constDiffOp_injective
  rw [← constDiffOp_mul, constDiffOp_zero, mul_zero]

private lemma multiConv_smul_left {n : ℕ} (r : ℝ) (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) :
    multiConv (r • c₁) c₂ = r • multiConv c₁ c₂ := by
  apply constDiffOp_injective
  rw [← constDiffOp_mul, constDiffOp_smul, smul_mul_assoc, constDiffOp_mul, constDiffOp_smul]

private lemma multiConv_smul_right {n : ℕ} (r : ℝ) (c₁ c₂ : (Fin n →₀ ℕ) → ℝ) :
    multiConv c₁ (r • c₂) = r • multiConv c₁ c₂ := by
  apply constDiffOp_injective
  rw [← constDiffOp_mul, constDiffOp_smul, mul_smul_comm, constDiffOp_mul, constDiffOp_smul]

/-- The closed hyperplane $\{d \in \mathbb{R}^{\mathbb{N}_0^n} \mid d_0 = 0\}$ inside the real
Fréchet sequence space `((Fin n →₀ ℕ) → ℝ)`. -/
def constDiffModelSubmodule (n : ℕ) : Submodule ℝ ((Fin n →₀ ℕ) → ℝ) :=
  LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n →₀ ℕ ↦ ℝ) (0 : Fin n →₀ ℕ))

/-- Definitional characterization of `constDiffModelSubmodule`. -/
theorem constDiffModelSubmodule_def (n : ℕ) :
    constDiffModelSubmodule n =
      LinearMap.ker (LinearMap.proj (R := ℝ) (φ := fun _ : Fin n →₀ ℕ ↦ ℝ) (0 : Fin n →₀ ℕ)) := by
  rfl

/-- Membership characterization for `constDiffModelSubmodule`. -/
@[simp, grind =]
theorem mem_constDiffModelSubmodule_iff {n : ℕ} {d : (Fin n →₀ ℕ) → ℝ} :
    d ∈ constDiffModelSubmodule n ↔ d 0 = 0 := by
  rfl

/-- `constDiffModelSubmodule n` is a closed hyperplane in `((Fin n →₀ ℕ) → ℝ)`. -/
theorem isClosed_constDiffModelSubmodule (n : ℕ) :
    IsClosed (constDiffModelSubmodule n : Set ((Fin n →₀ ℕ) → ℝ)) :=
  isClosed_eq (continuous_apply (0 : Fin n →₀ ℕ)) continuous_const

/-- The canonical real Fréchet model space $\mathbb{R}^{\mathbb{N}_0^n \setminus \{0\}}$
(realized as the closed hyperplane $d_0 = 0$ in `((Fin n →₀ ℕ) → ℝ)`) for both $\mathfrak{d}_c$
and $\mathfrak{D}_c$. -/
abbrev ConstDiffModel (n : ℕ) : Type :=
  constDiffModelSubmodule n

/-- `ConstDiffModel n` is a real Fréchet space as a closed subspace of `((Fin n →₀ ℕ) → ℝ)`. -/
instance instIsFrechetSpaceConstDiffModel (n : ℕ) : IsFrechetSpace ℝ (ConstDiffModel n) :=
  have := isFrechetSpace_pi_finsupp_real n
  IsFrechetSpace.submodule_of_isClosed (isClosed_constDiffModelSubmodule n)

/-- For $n = 0$, the multi-index set $\mathbb{N}_0^0 = \{0\}$ has no nonzero elements, so
`ConstDiffModel 0` is a subsingleton (0-dimensional). -/
theorem subsingleton_constDiffModel_zero : Subsingleton (ConstDiffModel 0) :=
  ⟨fun x y ↦ Subtype.ext (funext fun α ↦ by
    have hα : α = 0 := Subsingleton.elim α 0
    rw [hα, mem_constDiffModelSubmodule_iff.mp x.2, mem_constDiffModelSubmodule_iff.mp y.2])⟩

/-- For $n = 0$, `ConstDiffModel 0` is finite-dimensional (of dimension $0$). -/
theorem finite_constDiffModel_zero : Module.Finite ℝ (ConstDiffModel 0) := by
  have : Subsingleton (ConstDiffModel 0) := subsingleton_constDiffModel_zero
  have : Finite (ConstDiffModel 0) := Finite.of_subsingleton
  exact Module.Finite.of_finite

/-- Whenever $n \ge 1$, the Fréchet model space `ConstDiffModel n` is infinite-dimensional. -/
theorem not_module_finite_constDiffModel {n : ℕ} (hn : 0 < n) :
    ¬ Module.Finite ℝ (ConstDiffModel n) := by
  intro hfin
  let i₀ : Fin n := ⟨0, hn⟩
  let idx : ℕ → Fin n →₀ ℕ := fun k ↦ Finsupp.single i₀ (k + 1)
  have hidx_ne : ∀ k : ℕ, idx k ≠ 0 := fun k hk ↦ by
    have := DFunLike.congr_fun hk i₀
    simp [idx] at this
  have hidx_inj : Function.Injective idx := fun a b hab ↦ by
    have h := DFunLike.congr_fun hab i₀
    simp only [idx, Finsupp.single_eq_same] at h
    omega
  let v : ℕ → ConstDiffModel n := fun k ↦
    ⟨Pi.single (idx k) (1 : ℝ), mem_constDiffModelSubmodule_iff.mpr
      (Pi.single_eq_of_ne (M := fun _ : Fin n →₀ ℕ ↦ ℝ) (Ne.symm (hidx_ne k)) 1)⟩
  have hlin_amb : LinearIndependent ℝ (fun k : ℕ ↦ (v k : (Fin n →₀ ℕ) → ℝ)) :=
    (Pi.linearIndependent_single_one (Fin n →₀ ℕ) ℝ).comp idx hidx_inj
  have hlin : LinearIndependent ℝ v :=
    LinearIndependent.of_comp (constDiffModelSubmodule n).subtype hlin_amb
  exact Module.Finite.not_linearIndependent_of_infinite v hlin

end ModelSpaceAndConvolution

section LieAlgebraType

/-- The commutative Fréchet Lie algebra $(\mathfrak{d}_c, \cdot, +)$ of constant-coefficient
differential operators without zero-order term, parameterized by sequences $d \in
\mathbb{R}^{\mathbb{N}_0^n}$ with $d_0 = 0$. -/
@[ext]
structure ConstDiffLieAlg (n : ℕ) where
  /-- Scalar coefficient sequence $(d_\alpha)_{\alpha \in \mathbb{N}_0^n}$. -/
  seq : (Fin n →₀ ℕ) → ℝ
  /-- Vanishing of the zero-order coefficient $d_0 = 0$. -/
  zero_index : seq 0 = 0

namespace ConstDiffLieAlg

variable {n : ℕ}

instance instNonUnitalCommRing : NonUnitalCommRing (ConstDiffLieAlg n) :=
  let instZ : Zero (ConstDiffLieAlg n) := ⟨⟨0, rfl⟩⟩
  let instA : Add (ConstDiffLieAlg n) :=
    ⟨fun u v ↦ ⟨u.seq + v.seq, by simp [u.zero_index, v.zero_index]⟩⟩
  let instN : Neg (ConstDiffLieAlg n) := ⟨fun u ↦ ⟨-u.seq, by simp [u.zero_index]⟩⟩
  let nsmulFn := @nsmulRec _ instZ instA
  let zsmulFn := @zsmulRec _ instZ instA instN nsmulFn
  { zero := ⟨0, rfl⟩
    add u v := ⟨u.seq + v.seq, by simp [u.zero_index, v.zero_index]⟩
    neg u := ⟨-u.seq, by simp [u.zero_index]⟩
    sub u v := ⟨u.seq - v.seq, by simp [u.zero_index, v.zero_index]⟩
    mul u v := ⟨multiConv u.seq v.seq,
      by rw [multiConv_zero_index, u.zero_index, v.zero_index, mul_zero]⟩
    nsmul := nsmulFn
    zsmul := zsmulFn
    nsmul_zero _ := rfl
    nsmul_succ _ _ := rfl
    zsmul_zero' _ := rfl
    zsmul_succ' _ _ := rfl
    zsmul_neg' _ _ := rfl
    add_assoc a b c := by ext α; exact add_assoc (a.seq α) (b.seq α) (c.seq α)
    zero_add a := by ext α; exact zero_add (a.seq α)
    add_zero a := by ext α; exact add_zero (a.seq α)
    neg_add_cancel a := by ext α; exact neg_add_cancel (a.seq α)
    add_comm a b := by ext α; exact add_comm (a.seq α) (b.seq α)
    sub_eq_add_neg a b := by ext α; exact sub_eq_add_neg (a.seq α) (b.seq α)
    left_distrib a b c := by ext α; exact congrFun (multiConv_add_right a.seq b.seq c.seq) α
    right_distrib a b c := by ext α; exact congrFun (multiConv_add_left a.seq b.seq c.seq) α
    zero_mul a := by ext α; exact congrFun (multiConv_zero_left a.seq) α
    mul_zero a := by ext α; exact congrFun (multiConv_zero_right a.seq) α
    mul_assoc a b c := by ext α; exact congrFun (multiConv_assoc a.seq b.seq c.seq) α
    mul_comm a b := by ext α; exact congrFun (multiConv_comm a.seq b.seq) α }

instance instModule : Module ℝ (ConstDiffLieAlg n) where
  smul r u := ⟨r • u.seq, by simp [u.zero_index]⟩
  one_smul u := by ext α; exact one_mul (u.seq α)
  mul_smul r s u := by ext α; exact mul_assoc r s (u.seq α)
  smul_zero r := by ext α; exact mul_zero r
  smul_add r u v := by ext α; exact mul_add r (u.seq α) (v.seq α)
  add_smul r s u := by ext α; exact add_mul r s (u.seq α)
  zero_smul u := by ext α; exact zero_mul (u.seq α)

@[simp, grind =] theorem seq_zero : (0 : ConstDiffLieAlg n).seq = 0 := by rfl
@[simp, grind =] theorem seq_add (u v : ConstDiffLieAlg n) :
    (u + v).seq = u.seq + v.seq := by rfl
@[simp, grind =] theorem seq_neg (u : ConstDiffLieAlg n) : (-u).seq = -u.seq := by rfl
@[simp, grind =] theorem seq_sub (u v : ConstDiffLieAlg n) :
    (u - v).seq = u.seq - v.seq := by rfl
@[simp, grind =] theorem seq_smul (r : ℝ) (u : ConstDiffLieAlg n) :
    (r • u).seq = r • u.seq := by rfl
@[simp, grind =] theorem seq_mul (u v : ConstDiffLieAlg n) :
    (u * v).seq = multiConv u.seq v.seq := by rfl

instance instIsScalarTower : IsScalarTower ℝ (ConstDiffLieAlg n) (ConstDiffLieAlg n) :=
  ⟨fun r u v ↦ by
    ext α
    change multiConv (r • u.seq) v.seq α = (r • multiConv u.seq v.seq) α
    exact congrFun (multiConv_smul_left r u.seq v.seq) α⟩

instance instSMulCommClass : SMulCommClass ℝ (ConstDiffLieAlg n) (ConstDiffLieAlg n) :=
  ⟨fun r u v ↦ by
    ext α
    change (r • multiConv u.seq v.seq) α = multiConv u.seq (r • v.seq) α
    exact (congrFun (multiConv_smul_right r u.seq v.seq) α).symm⟩

/-- The commutator Lie bracket on `ConstDiffLieAlg n` vanishes identically. -/
@[simp, grind =]
theorem lie_eq (u v : ConstDiffLieAlg n) : ⁅u, v⁆ = 0 := by
  rw [Ring.lie_def, mul_comm, sub_self]

instance instLieRing : LieRing (ConstDiffLieAlg n) where
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := by simp
  leibniz_lie _ _ _ := by simp

instance instLieAlgebra : LieAlgebra ℝ (ConstDiffLieAlg n) where
  lie_smul _ _ _ := by simp

instance instIsLieAbelian : IsLieAbelian (ConstDiffLieAlg n) where
  trivial u v := lie_eq u v

instance instUniformSpace : UniformSpace (ConstDiffLieAlg n) :=
  UniformSpace.comap ConstDiffLieAlg.seq inferInstance

instance instIsUniformAddGroup : IsUniformAddGroup (ConstDiffLieAlg n) :=
  let f : ConstDiffLieAlg n →+ ((Fin n →₀ ℕ) → ℝ) :=
    { toFun := ConstDiffLieAlg.seq, map_zero' := by rfl, map_add' := fun _ _ ↦ by rfl }
  IsUniformAddGroup.comap f

instance instContinuousSMul : ContinuousSMul ℝ (ConstDiffLieAlg n) where
  continuous_smul := by
    rw [continuous_induced_rng]
    exact continuous_fst.smul (continuous_induced_dom.comp continuous_snd)

/-- Canonical topological linear isomorphism `ConstDiffLieAlg n ≃L[ℝ] ConstDiffModel n`. -/
def toModelCLE (n : ℕ) : ConstDiffLieAlg n ≃L[ℝ] ConstDiffModel n where
  toFun u := ⟨u.seq, mem_constDiffModelSubmodule_iff.mpr u.zero_index⟩
  invFun x := ⟨x.1, mem_constDiffModelSubmodule_iff.mp x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := by rfl
  map_smul' _ _ := by rfl
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr continuous_subtype_val

/-- Definitional formula for `ConstDiffLieAlg.toModelCLE`. -/
theorem toModelCLE_def (n : ℕ) (u : ConstDiffLieAlg n) :
    (toModelCLE n u : (Fin n →₀ ℕ) → ℝ) = u.seq := by rfl

@[simp, grind =]
theorem toModelCLE_apply (n : ℕ) (u : ConstDiffLieAlg n) (α : Fin n →₀ ℕ) :
    (toModelCLE n u : (Fin n →₀ ℕ) → ℝ) α = u.seq α := by rfl

@[simp, grind =]
theorem toModelCLE_symm_apply (n : ℕ) (x : ConstDiffModel n) :
    ((toModelCLE n).symm x).seq = (x : (Fin n →₀ ℕ) → ℝ) := by
  have h := congrArg (fun y : ConstDiffModel n ↦ (y : (Fin n →₀ ℕ) → ℝ))
    ((toModelCLE n).apply_symm_apply x)
  rwa [toModelCLE_def] at h

/-- Coefficient sequence extraction `ConstDiffLieAlg n →L[ℝ] ((Fin n →₀ ℕ) → ℝ)` as a
continuous linear map. -/
def toSeqCLM (n : ℕ) : ConstDiffLieAlg n →L[ℝ] ((Fin n →₀ ℕ) → ℝ) :=
  (constDiffModelSubmodule n).subtypeL.comp (toModelCLE n).toContinuousLinearMap

@[simp, grind =]
theorem toSeqCLM_apply (n : ℕ) (u : ConstDiffLieAlg n) : toSeqCLM n u = u.seq := by
  change ((toModelCLE n u : ConstDiffModel n) : (Fin n →₀ ℕ) → ℝ) = u.seq
  exact toModelCLE_def n u

/-- Continuous linear embedding of `ConstDiffLieAlg n` into the Fréchet space of formal power
series `MvPowerSeries (Fin n) ℝ`, identifying $\mathfrak{d}_c$ with formal power series of zero
constant term. -/
def toPowerSeriesCLM (n : ℕ) : ConstDiffLieAlg n →L[ℝ] MvPowerSeries (Fin n) ℝ :=
  (mvPowerSeriesContinuousLinearEquivPi n ℝ).symm.toContinuousLinearMap.comp (toSeqCLM n)

@[simp, grind =]
theorem coeff_toPowerSeriesCLM (n : ℕ) (u : ConstDiffLieAlg n) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (toPowerSeriesCLM n u) = u.seq α := by
  change MvPowerSeries.coeff α ((mvPowerSeriesContinuousLinearEquivPi n ℝ).symm (toSeqCLM n u)) = _
  rw [mvPowerSeriesContinuousLinearEquivPi_symm_apply, toSeqCLM_apply]

theorem isUniformInducing_toModelCLE (n : ℕ) :
    IsUniformInducing (toModelCLE n : ConstDiffLieAlg n → ConstDiffModel n) := by
  refine ⟨?_⟩
  change Filter.comap (Prod.map (toModelCLE n) (toModelCLE n))
      (Filter.comap (Prod.map Subtype.val Subtype.val) (uniformity ((Fin n →₀ ℕ) → ℝ))) =
    Filter.comap (Prod.map ConstDiffLieAlg.seq ConstDiffLieAlg.seq)
      (uniformity ((Fin n →₀ ℕ) → ℝ))
  rw [Filter.comap_comap]
  rfl

instance instIsFrechetSpace : IsFrechetSpace ℝ (ConstDiffLieAlg n) := by
  have hM : IsFrechetSpace ℝ (ConstDiffModel n) := instIsFrechetSpaceConstDiffModel n
  have hind := isUniformInducing_toModelCLE n
  have hequiv : ConstDiffLieAlg n ≃ᵤ ConstDiffModel n :=
    { toFun := toModelCLE n
      invFun := (toModelCLE n).symm
      left_inv := (toModelCLE n).left_inv
      right_inv := (toModelCLE n).right_inv
      uniformContinuous_toFun := hind.uniformContinuous
      uniformContinuous_invFun := hind.uniformContinuous_iff.mpr (by
        have hcomp : (⇑(toModelCLE n) ∘ ⇑(toModelCLE n).symm) = id :=
          funext (toModelCLE n).apply_symm_apply
        rw [hcomp]
        exact uniformContinuous_id) }
  have hpol : PolynormableSpace ℝ (ConstDiffLieAlg n) := (toModelCLE n).PolynormableSpace
  have hfc : FirstCountableTopology (ConstDiffLieAlg n) := by
    have := hM.firstCountableTopology
    exact hequiv.toHomeomorph.isInducing.firstCountableTopology
  have ht2 : T2Space (ConstDiffLieAlg n) := by
    have := hM.t2Space; exact hequiv.toHomeomorph.isEmbedding.t2Space
  have hcomp : CompleteSpace (ConstDiffLieAlg n) := by
    have := hM.completeSpace; exact hequiv.completeSpace_iff.mpr this
  exact ⟨hpol, inferInstance, hfc, ht2, hcomp⟩

instance instT2Space : T2Space (ConstDiffLieAlg n) :=
  (instIsFrechetSpace (n := n)).t2Space

instance instIsFrechetLieAlgebra : FrechetLie.IsFrechetLieAlgebra (ConstDiffLieAlg n) := by
  have := instIsFrechetSpace (n := n)
  refine ⟨?_⟩
  have hzero : (fun p : ConstDiffLieAlg n × ConstDiffLieAlg n ↦ ⁅p.1, p.2⁆) =
      fun _ ↦ (0 : ConstDiffLieAlg n) := funext fun p ↦ lie_eq p.1 p.2
  rw [hzero]
  exact continuous_const

/-- `ConstDiffLieAlg n` is infinite-dimensional whenever $n \ge 1$. -/
theorem not_module_finite {n : ℕ} (hn : 0 < n) : ¬ Module.Finite ℝ (ConstDiffLieAlg n) := fun _ ↦
  not_module_finite_constDiffModel hn (Module.Finite.equiv (toModelCLE n).toLinearEquiv)

/-- Canonical non-unital $\mathbb{R}$-algebra homomorphism embedding `ConstDiffLieAlg n` into
`Module.End ℝ (MvPolynomial (Fin n) ℝ)` via `constDiffOp`. -/
def toEnd (n : ℕ) : ConstDiffLieAlg n →ₙₐ[ℝ] Module.End ℝ (MvPolynomial (Fin n) ℝ) where
  toFun u := constDiffOp u.seq
  map_mul' u v := by simp [constDiffOp_mul]
  map_zero' := by simp
  map_add' u v := by simp
  map_smul' r u := by simp

/-- Definitional formula for `ConstDiffLieAlg.toEnd`. -/
theorem toEnd_def (n : ℕ) (u : ConstDiffLieAlg n) : toEnd n u = constDiffOp u.seq := by rfl

@[simp, grind =]
theorem toEnd_apply (n : ℕ) (u : ConstDiffLieAlg n) (p : MvPolynomial (Fin n) ℝ) :
    toEnd n u p = constDiffOp u.seq p := by rfl

/-- `ConstDiffLieAlg.toEnd` is injective. -/
theorem toEnd_injective (n : ℕ) : Function.Injective (toEnd n) := fun u v huv ↦ by
  rw [toEnd_def, toEnd_def] at huv
  ext α
  exact congrFun (constDiffOp_injective huv) α

/-- `ConstDiffLieAlg.toEnd` maps every element into `constDiffLieAlgSet n`. -/
theorem toEnd_mem_constDiffLieAlgSet (n : ℕ) (u : ConstDiffLieAlg n) :
    toEnd n u ∈ constDiffLieAlgSet n := by
  rw [toEnd_def, mem_constDiffLieAlgSet_iff]
  exact ⟨u.seq, u.zero_index, rfl⟩

/-- The range of `ConstDiffLieAlg.toEnd n` equals `constDiffLieAlgSet n`. -/
theorem mem_constDiffLieAlgSet_iff_exists {n : ℕ}
    {A : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    A ∈ constDiffLieAlgSet n ↔ ∃ u : ConstDiffLieAlg n, toEnd n u = A := by
  rw [mem_constDiffLieAlgSet_iff]
  refine ⟨fun ⟨d, hd0, hA⟩ ↦ ⟨⟨d, hd0⟩, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u.seq, u.zero_index, ?_⟩⟩
  · rw [toEnd_def]; exact hA.symm
  · rw [← hu, toEnd_def]

/-- `ConstDiffLieAlg.toEnd` preserves the Lie bracket (`[u, v] = 0`). -/
theorem toEnd_lie (n : ℕ) (u v : ConstDiffLieAlg n) :
    toEnd n ⁅u, v⁆ = ⁅toEnd n u, toEnd n v⁆ := by
  rw [lie_eq, NonUnitalAlgHom.map_zero, Ring.lie_def, ← NonUnitalAlgHom.map_mul,
    ← NonUnitalAlgHom.map_mul, mul_comm, sub_self]

end ConstDiffLieAlg

end LieAlgebraType

section GroupType

/-- The commutative group $(\mathfrak{D}_c, \cdot)$ of unital constant-coefficient differential
operators $\sum_{\alpha \in \mathbb{N}_0^n} q_\alpha \partial^\alpha$ ($q_0 = 1$) on
$\mathbb{R}[x_1,\dots,x_n]$. -/
@[ext]
structure ConstDiffGroup (n : ℕ) where
  /-- Scalar coefficient sequence $(q_\alpha)_{\alpha \in \mathbb{N}_0^n}$. -/
  seq : (Fin n →₀ ℕ) → ℝ
  /-- Unit normalization $q_0 = 1$. -/
  zero_index : seq 0 = 1

namespace ConstDiffGroup

variable {n : ℕ}

instance instCommGroup : CommGroup (ConstDiffGroup n) :=
  let instO : One (ConstDiffGroup n) := ⟨⟨Pi.single (0 : Fin n →₀ ℕ) (1 : ℝ), by simp⟩⟩
  let instM : Mul (ConstDiffGroup n) :=
    ⟨fun p q ↦ ⟨multiConv p.seq q.seq,
      by rw [multiConv_zero_index, p.zero_index, q.zero_index, mul_one]⟩⟩
  let instI : Inv (ConstDiffGroup n) :=
    ⟨fun p ↦ ⟨invConstSeq p.seq, invConstSeq_zero_index p.seq⟩⟩
  let npowFn := @npowRec _ instO instM
  let zpowFn := @zpowRec _ instO instM instI npowFn
  { one := ⟨Pi.single (0 : Fin n →₀ ℕ) (1 : ℝ), by simp⟩
    mul p q := ⟨multiConv p.seq q.seq,
      by rw [multiConv_zero_index, p.zero_index, q.zero_index, mul_one]⟩
    inv p := ⟨invConstSeq p.seq, invConstSeq_zero_index p.seq⟩
    div p q := ⟨multiConv p.seq (invConstSeq q.seq),
      by rw [multiConv_zero_index, p.zero_index, invConstSeq_zero_index, mul_one]⟩
    npow := npowFn
    zpow := zpowFn
    npow_zero _ := rfl
    npow_succ _ _ := rfl
    zpow_zero' _ := rfl
    zpow_succ' _ _ := rfl
    zpow_neg' _ _ := rfl
    div_eq_mul_inv _ _ := rfl
    mul_assoc a b c := by ext α; exact congrFun (multiConv_assoc a.seq b.seq c.seq) α
    one_mul a := by ext α; exact congrFun (multiConv_single_zero_left a.seq) α
    mul_one a := by ext α; exact congrFun (multiConv_single_zero_right a.seq) α
    inv_mul_cancel a := by ext α; exact congrFun (multiConv_invConstSeq_left a.zero_index) α
    mul_comm a b := by ext α; exact congrFun (multiConv_comm a.seq b.seq) α }

@[simp, grind =]
theorem seq_one : (1 : ConstDiffGroup n).seq = Pi.single 0 1 := by rfl

@[simp, grind =]
theorem seq_mul (p q : ConstDiffGroup n) : (p * q).seq = multiConv p.seq q.seq := by rfl

@[simp, grind =]
theorem seq_inv (p : ConstDiffGroup n) : (p⁻¹).seq = invConstSeq p.seq := by rfl

/-- Canonical monoid homomorphism embedding `ConstDiffGroup n` into
`Module.End ℝ (MvPolynomial (Fin n) ℝ)` via `constDiffOp`. -/
def toEnd (n : ℕ) : ConstDiffGroup n →* Module.End ℝ (MvPolynomial (Fin n) ℝ) where
  toFun q := constDiffOp q.seq
  map_one' := by simp [constDiffOp_single_zero_one]
  map_mul' p q := by simp [constDiffOp_mul]

/-- Definitional formula for `ConstDiffGroup.toEnd`. -/
theorem toEnd_def (n : ℕ) (q : ConstDiffGroup n) : toEnd n q = constDiffOp q.seq := by rfl

@[simp, grind =]
theorem toEnd_apply (n : ℕ) (q : ConstDiffGroup n) (p : MvPolynomial (Fin n) ℝ) :
    toEnd n q p = constDiffOp q.seq p := by rfl

/-- `ConstDiffGroup.toEnd` is injective. -/
theorem toEnd_injective (n : ℕ) : Function.Injective (toEnd n) := fun p q hpq ↦ by
  rw [toEnd_def, toEnd_def] at hpq
  ext α
  exact congrFun (constDiffOp_injective hpq) α

/-- `ConstDiffGroup.toEnd` maps every element into `constDiffGroupSet n`. -/
theorem toEnd_mem_constDiffGroupSet (n : ℕ) (q : ConstDiffGroup n) :
    toEnd n q ∈ constDiffGroupSet n := by
  rw [toEnd_def, mem_constDiffGroupSet_iff]
  exact ⟨q.seq, q.zero_index, rfl⟩

/-- The range of `ConstDiffGroup.toEnd n` equals `constDiffGroupSet n`. -/
theorem mem_constDiffGroupSet_iff_exists {n : ℕ}
    {T : Module.End ℝ (MvPolynomial (Fin n) ℝ)} :
    T ∈ constDiffGroupSet n ↔ ∃ q : ConstDiffGroup n, toEnd n q = T := by
  rw [mem_constDiffGroupSet_iff]
  refine ⟨fun ⟨q, hq0, hT⟩ ↦ ⟨⟨q, hq0⟩, ?_⟩, fun ⟨q, hq⟩ ↦ ⟨q.seq, q.zero_index, ?_⟩⟩
  · rw [toEnd_def]; exact hT.symm
  · rw [← hq, toEnd_def]

/-- Operator inverse correspondence `(q⁻¹).toEnd = Ring.inverse (q.toEnd)`. -/
theorem toEnd_inv (n : ℕ) (q : ConstDiffGroup n) :
    toEnd n q⁻¹ = Ring.inverse (toEnd n q) := by
  let u : (Module.End ℝ (MvPolynomial (Fin n) ℝ))ˣ :=
    ⟨toEnd n q, toEnd n q⁻¹,
      by rw [← MonoidHom.map_mul, mul_inv_cancel, MonoidHom.map_one],
      by rw [← MonoidHom.map_mul, inv_mul_cancel, MonoidHom.map_one]⟩
  exact (Ring.inverse_unit u).symm

instance instTopologicalSpace : TopologicalSpace (ConstDiffGroup n) :=
  TopologicalSpace.induced ConstDiffGroup.seq inferInstance

/-- Continuous embedding of `ConstDiffGroup n` into the Fréchet space `MvPowerSeries (Fin n) ℝ`
as the affine hyperplane of formal power series with constant term $1$. -/
def toPowerSeries (n : ℕ) (q : ConstDiffGroup n) : MvPowerSeries (Fin n) ℝ :=
  (mvPowerSeriesContinuousLinearEquivPi n ℝ).symm q.seq

@[simp, grind =]
theorem coeff_toPowerSeries (n : ℕ) (q : ConstDiffGroup n) (α : Fin n →₀ ℕ) :
    MvPowerSeries.coeff α (toPowerSeries n q) = q.seq α := by
  change MvPowerSeries.coeff α ((mvPowerSeriesContinuousLinearEquivPi n ℝ).symm q.seq) = _
  rw [mvPowerSeriesContinuousLinearEquivPi_symm_apply]

theorem isEmbedding_toPowerSeries (n : ℕ) : Topology.IsEmbedding (toPowerSeries n) := by
  have hpi : Topology.IsEmbedding (mvPowerSeriesContinuousLinearEquivPi n ℝ).symm :=
    (mvPowerSeriesContinuousLinearEquivPi n ℝ).symm.toHomeomorph.isEmbedding
  have hseq : Topology.IsInducing (ConstDiffGroup.seq (n := n)) := ⟨rfl⟩
  have hinj : Function.Injective (ConstDiffGroup.seq (n := n)) := fun a b hab ↦ by
    ext α; exact congrFun hab α
  exact hpi.comp ⟨hseq, hinj⟩

theorem range_toPowerSeries (n : ℕ) :
    Set.range (toPowerSeries n) =
      {f : MvPowerSeries (Fin n) ℝ | MvPowerSeries.constantCoeff f = 1} := by
  ext f
  simp only [Set.mem_range, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨q, rfl⟩
    rw [← MvPowerSeries.coeff_zero_eq_constantCoeff, coeff_toPowerSeries, q.zero_index]
  · intro hf
    refine ⟨⟨fun α ↦ MvPowerSeries.coeff α f, ?_⟩, ?_⟩
    · rwa [MvPowerSeries.coeff_zero_eq_constantCoeff]
    · ext α; simp [coeff_toPowerSeries]

end ConstDiffGroup

/-- Global homeomorphic chart `ConstDiffGroup n ≃ₜ ConstDiffModel n` sending $q \mapsto q -
\mathbf{1}$ (matching the Fréchet affine subspace $q_0 = 1$ of $\mathbb{R}^{\mathbb{N}_0^n}$). -/
def constDiffGroupChart (n : ℕ) : ConstDiffGroup n ≃ₜ ConstDiffModel n where
  toFun q := ⟨q.seq - Pi.single 0 1,
    mem_constDiffModelSubmodule_iff.mpr (by simp [q.zero_index])⟩
  invFun d := ⟨(d : (Fin n →₀ ℕ) → ℝ) + Pi.single 0 1,
    by simp [mem_constDiffModelSubmodule_iff.mp d.2]⟩
  left_inv q := by ext α; simp
  right_inv d := by ext α; simp
  continuous_toFun := (continuous_induced_dom.sub continuous_const).subtype_mk _
  continuous_invFun := continuous_induced_rng.mpr (continuous_subtype_val.add continuous_const)

/-- Definitional formula for `constDiffGroupChart`. -/
theorem constDiffGroupChart_def (n : ℕ) (q : ConstDiffGroup n) :
    (constDiffGroupChart n q : (Fin n →₀ ℕ) → ℝ) = q.seq - Pi.single 0 1 := by rfl

@[simp, grind =]
theorem constDiffGroupChart_apply (n : ℕ) (q : ConstDiffGroup n) (α : Fin n →₀ ℕ) :
    (constDiffGroupChart n q : (Fin n →₀ ℕ) → ℝ) α =
      q.seq α - (Pi.single 0 1 : (Fin n →₀ ℕ) → ℝ) α := by rfl

@[simp, grind =]
theorem constDiffGroupChart_symm_apply (n : ℕ) (d : ConstDiffModel n) (α : Fin n →₀ ℕ) :
    ((constDiffGroupChart n).symm d).seq α =
      (d : (Fin n →₀ ℕ) → ℝ) α + (Pi.single 0 1 : (Fin n →₀ ℕ) → ℝ) α := by
  have h := congrArg (fun x : ConstDiffModel n ↦ (x : (Fin n →₀ ℕ) → ℝ) α)
    ((constDiffGroupChart n).apply_symm_apply d)
  simpa [constDiffGroupChart_apply] using eq_add_of_sub_eq h

/-- The global chart maps `1 : ConstDiffGroup n` to `0 : ConstDiffModel n`. -/
@[simp]
theorem constDiffGroupChart_one (n : ℕ) : constDiffGroupChart n 1 = 0 := by
  ext α; simp

instance instChartedSpaceConstDiffGroup (n : ℕ) :
    ChartedSpace (ConstDiffModel n) (ConstDiffGroup n) :=
  (constDiffGroupChart n).toOpenPartialHomeomorph.singletonChartedSpace rfl

theorem atlas_constDiffGroup (n : ℕ) :
    atlas (ConstDiffModel n) (ConstDiffGroup n) =
      {(constDiffGroupChart n).toOpenPartialHomeomorph} := by rfl

theorem chartAt_constDiffGroup (n : ℕ) (g : ConstDiffGroup n) :
    chartAt (ConstDiffModel n) g = (constDiffGroupChart n).toOpenPartialHomeomorph := by rfl

end GroupType

/-! ### Part 2: Exponential, logarithm, Bastiani smoothness, and tangent derivative -/

section ExpLogAndSmoothness

variable {n : ℕ}

/-- The exponential map $\exp : \mathfrak{d}_c \to \mathfrak{D}_c$ on `ConstDiffLieAlg n`,
defined on coefficient sequences by `expConstSeq`. -/
def constGroupExp (d : ConstDiffLieAlg n) : ConstDiffGroup n :=
  ⟨expConstSeq d.seq, expConstSeq_zero_index d.seq⟩

/-- Definitional characterization of `constGroupExp`. -/
theorem constGroupExp_def (d : ConstDiffLieAlg n) :
    constGroupExp d = ⟨expConstSeq d.seq, expConstSeq_zero_index d.seq⟩ := by rfl

@[simp, grind =]
theorem seq_constGroupExp (d : ConstDiffLieAlg n) :
    (constGroupExp d).seq = expConstSeq d.seq := by rfl

/-- The logarithm map $\log : \mathfrak{D}_c \to \mathfrak{d}_c$ on `ConstDiffGroup n`,
defined on coefficient sequences by `logConstSeq`. -/
def constGroupLog (q : ConstDiffGroup n) : ConstDiffLieAlg n :=
  ⟨logConstSeq q.seq, logConstSeq_zero_index q.seq⟩

/-- Definitional characterization of `constGroupLog`. -/
theorem constGroupLog_def (q : ConstDiffGroup n) :
    constGroupLog q = ⟨logConstSeq q.seq, logConstSeq_zero_index q.seq⟩ := by rfl

@[simp, grind =]
theorem seq_constGroupLog (q : ConstDiffGroup n) :
    (constGroupLog q).seq = logConstSeq q.seq := by rfl

/-- Left inverse identity $\log(\exp d) = d$ on `ConstDiffLieAlg n`. -/
@[simp]
theorem constGroupLog_constGroupExp (d : ConstDiffLieAlg n) :
    constGroupLog (constGroupExp d) = d := by
  ext α
  simp [logConstSeq_expConstSeq d.zero_index]

/-- Right inverse identity $\exp(\log q) = q$ on `ConstDiffGroup n`. -/
@[simp]
theorem constGroupExp_constGroupLog (q : ConstDiffGroup n) :
    constGroupExp (constGroupLog q) = q := by
  ext α
  simp [expConstSeq_logConstSeq q.zero_index]

/-- `constGroupExp` is bijective (`ConstDiffLieAlg n ≃ ConstDiffGroup n`). -/
theorem constGroupExp_bijective : Function.Bijective (constGroupExp (n := n)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨constGroupLog, constGroupLog_constGroupExp, constGroupExp_constGroupLog⟩

/-- `constGroupLog` is bijective (`ConstDiffGroup n ≃ ConstDiffLieAlg n`). -/
theorem constGroupLog_bijective : Function.Bijective (constGroupLog (n := n)) :=
  Function.bijective_iff_has_inverse.mpr
    ⟨constGroupExp, constGroupExp_constGroupLog, constGroupLog_constGroupExp⟩

@[simp]
theorem constGroupExp_zero : constGroupExp (0 : ConstDiffLieAlg n) = 1 := by
  ext α; simp

@[simp]
theorem constGroupLog_one : constGroupLog (1 : ConstDiffGroup n) = 0 := by
  rw [← constGroupExp_zero, constGroupLog_constGroupExp]

/-- Exponential homomorphism law $\exp(u + v) = \exp(u) \cdot \exp(v)$. -/
theorem constGroupExp_add (u v : ConstDiffLieAlg n) :
    constGroupExp (u + v) = constGroupExp u * constGroupExp v := by
  ext α
  simp [expConstSeq_add u.zero_index v.zero_index]

/-- Logarithm homomorphism law $\log(p \cdot q) = \log p + \log q$. -/
theorem constGroupLog_mul (p q : ConstDiffGroup n) :
    constGroupLog (p * q) = constGroupLog p + constGroupLog q := by
  rw [← constGroupExp_constGroupLog p, ← constGroupExp_constGroupLog q,
    ← constGroupExp_add, constGroupLog_constGroupExp, constGroupLog_constGroupExp,
    constGroupLog_constGroupExp]

/-- Exponential inversion law $\exp(-u) = (\exp u)^{-1}$. -/
theorem constGroupExp_neg (u : ConstDiffLieAlg n) :
    constGroupExp (-u) = (constGroupExp u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← constGroupExp_add, neg_add_cancel, constGroupExp_zero]

/-- Logarithm inversion law $\log(q^{-1}) = -\log q$. -/
theorem constGroupLog_inv (q : ConstDiffGroup n) :
    constGroupLog q⁻¹ = -constGroupLog q := by
  have h := constGroupLog_mul q q⁻¹
  rw [mul_inv_cancel, constGroupLog_one] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- Operator-level compatibility: `constGroupExp d` embeds into `Module.End` as `polyExp`. -/
theorem constGroupExp_toEnd_eq_polyExp (d : ConstDiffLieAlg n)
    (hd : ConstDiffLieAlg.toEnd n d ∈ polyExpGenSet n :=
      constDiffLieAlgSet_subset_polyExpGenSet (ConstDiffLieAlg.toEnd_mem_constDiffLieAlgSet n d)) :
    ConstDiffGroup.toEnd n (constGroupExp d) = polyExp (ConstDiffLieAlg.toEnd n d) hd := by
  rw [ConstDiffGroup.toEnd_def, seq_constGroupExp]
  have hd' : constDiffOp d.seq ∈ polyExpGenSet n := by
    rwa [← ConstDiffLieAlg.toEnd_def]
  have h := (polyExp_constDiffOp_of_zero d.zero_index hd').symm
  convert h using 2
  exact (ConstDiffLieAlg.toEnd_def n d).symm

/-- Operator-level compatibility: `constGroupLog q` embeds into `Module.End` as
`constLogOp`. -/
theorem constGroupLog_toEnd_eq_constLogOp (q : ConstDiffGroup n) :
    ConstDiffLieAlg.toEnd n (constGroupLog q) = constLogOp (ConstDiffGroup.toEnd n q) := by
  rw [ConstDiffLieAlg.toEnd_def, seq_constGroupLog, ConstDiffGroup.toEnd_def,
    constLogOp_constDiffOp]

/-- LF-space series representation $\exp(d)(p) = \sum_{k=0}^\infty \frac{1}{k!} d^k(p)$. -/
theorem hasSum_constGroupExp (d : ConstDiffLieAlg n) (p : MvPolynomial (Fin n) ℝ) :
    HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        ((1 / (k.factorial : ℝ)) • ((ConstDiffLieAlg.toEnd n d) ^ k) p))
      (MvPolynomialLF.ofMvPolynomial (ConstDiffGroup.toEnd n (constGroupExp d) p)) := by
  have hd : ConstDiffLieAlg.toEnd n d ∈ polyExpGenSet n :=
    constDiffLieAlgSet_subset_polyExpGenSet (ConstDiffLieAlg.toEnd_mem_constDiffLieAlgSet n d)
  rw [constGroupExp_toEnd_eq_polyExp d hd]
  exact hasSum_polyExp (ConstDiffLieAlg.toEnd n d) hd p

/-- LF-space series representation
$\log(q)(p) = -\sum_{k=1}^\infty \frac{1}{k} (\mathbf{1} - q)^k(p)$. -/
theorem hasSum_constGroupLog (q : ConstDiffGroup n) (p : MvPolynomial (Fin n) ℝ) :
    HasSum
      (fun k : ℕ ↦ MvPolynomialLF.ofMvPolynomial
        (- ((1 / ((k + 1 : ℕ) : ℝ)) • ((1 - ConstDiffGroup.toEnd n q) ^ (k + 1)) p)))
      (MvPolynomialLF.ofMvPolynomial (ConstDiffLieAlg.toEnd n (constGroupLog q) p)) := by
  rw [constGroupLog_toEnd_eq_constLogOp q]
  exact hasSum_constLogOp (ConstDiffGroup.toEnd_mem_constDiffGroupSet n q) p

private lemma contDiff_add' {X F : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {f g : X → F}
    (hf : BastianiDiff.ContDiff ⊤ f) (hg : BastianiDiff.ContDiff ⊤ g) :
    BastianiDiff.ContDiff ⊤ (fun x ↦ f x + g x) :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    ((BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf).add
      (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hg))

private lemma contDiff_sub' {X F : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {f g : X → F}
    (hf : BastianiDiff.ContDiff ⊤ f) (hg : BastianiDiff.ContDiff ⊤ g) :
    BastianiDiff.ContDiff ⊤ (fun x ↦ f x - g x) :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    ((BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf).sub
      (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hg))

private lemma contDiff_neg' {X F : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] {f : X → F} (hf : BastianiDiff.ContDiff ⊤ f) :
    BastianiDiff.ContDiff ⊤ (fun x ↦ -f x) :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf).neg

private lemma contDiff_const_smul' {X F : Type*} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X]
    [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [IsTopologicalAddGroup F]
    [ContinuousSMul ℝ F] (r : ℝ) {f : X → F} (hf : BastianiDiff.ContDiff ⊤ f) :
    BastianiDiff.ContDiff ⊤ (fun x ↦ r • f x) :=
  BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    ((BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf).const_smul r)

private lemma contDiff_finset_sum {X ι : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {s : Finset ι} {φ : ι → X → ℝ}
    (hφ : ∀ i ∈ s, BastianiDiff.ContDiff ⊤ (φ i)) :
    BastianiDiff.ContDiff ⊤ (fun x ↦ ∑ i ∈ s, φ i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (BastianiDiff.ContDiff.const (E := X) (0 : ℝ) (n := ⊤))
  | insert a s ha ih =>
    have ha_cd : BastianiDiff.ContDiff ⊤ (φ a) := hφ a (Finset.mem_insert_self a s)
    have hs_cd : BastianiDiff.ContDiff ⊤ (fun x ↦ ∑ i ∈ s, φ i x) :=
      ih fun i hi ↦ hφ i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using contDiff_add' ha_cd hs_cd

private lemma contDiff_multiConv {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {f g : X → (Fin n →₀ ℕ) → ℝ}
    (hf : BastianiDiff.ContDiff ⊤ f) (hg : BastianiDiff.ContDiff ⊤ g) :
    BastianiDiff.ContDiff ⊤ (fun x ↦ multiConv (f x) (g x)) := by
  rw [BastianiDiff.contDiff_pi] at hf hg ⊢
  intro γ
  simp_rw [multiConv_apply]
  refine contDiff_finset_sum fun α _ ↦ ?_
  exact (hf α).smul (hg (γ - α))

private lemma contDiff_multiConvPow {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {f : X → (Fin n →₀ ℕ) → ℝ}
    (hf : BastianiDiff.ContDiff ⊤ f) :
    ∀ k : ℕ, BastianiDiff.ContDiff ⊤ (fun x ↦ multiConvPow (f x) k)
  | 0 => by
    simpa [multiConvPow_zero] using
      (BastianiDiff.ContDiff.const (E := X)
        (Pi.single (0 : Fin n →₀ ℕ) (1 : ℝ) : (Fin n →₀ ℕ) → ℝ) (n := ⊤))
  | k + 1 => by
    simp_rw [multiConvPow_succ]
    exact contDiff_multiConv (contDiff_multiConvPow hf k) hf

private lemma contDiff_expConstSeq {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {f : X → (Fin n →₀ ℕ) → ℝ}
    (hf : BastianiDiff.ContDiff ⊤ f) :
    BastianiDiff.ContDiff ⊤ (fun x ↦ expConstSeq (f x)) := by
  rw [BastianiDiff.contDiff_pi]
  intro γ
  simp_rw [expConstSeq_def]
  refine contDiff_finset_sum fun k _ ↦ ?_
  have hk := BastianiDiff.contDiff_pi.mp (contDiff_multiConvPow hf k) γ
  exact contDiff_const_smul' (1 / (k.factorial : ℝ)) hk

private lemma contDiff_logConstSeq {X : Type*} [AddCommGroup X] [Module ℝ X]
    [TopologicalSpace X] {f : X → (Fin n →₀ ℕ) → ℝ}
    (hf : BastianiDiff.ContDiff ⊤ f) :
    BastianiDiff.ContDiff ⊤ (fun x ↦ logConstSeq (f x)) := by
  have hsub : BastianiDiff.ContDiff ⊤
      (fun x ↦ (Pi.single (0 : Fin n →₀ ℕ) (1 : ℝ) : (Fin n →₀ ℕ) → ℝ) - f x) :=
    contDiff_sub'
      (BastianiDiff.ContDiff.const (E := X)
        (Pi.single (0 : Fin n →₀ ℕ) (1 : ℝ) : (Fin n →₀ ℕ) → ℝ) (n := ⊤)) hf
  rw [BastianiDiff.contDiff_pi]
  intro γ
  simp_rw [logConstSeq_apply]
  refine contDiff_neg' (contDiff_finset_sum fun k _ ↦ ?_)
  have hk := BastianiDiff.contDiff_pi.mp (contDiff_multiConvPow hsub k) γ
  exact contDiff_const_smul' (1 / (k : ℝ)) hk

/-- Operator multiplication `(u, v) ↦ u * v` on `ConstDiffLieAlg n` is globally Bastiani
$C^\infty$. -/
theorem contDiff_mul_constDiffLieAlg (n : ℕ) :
    BastianiDiff.ContDiff ⊤ (fun p : ConstDiffLieAlg n × ConstDiffLieAlg n ↦ p.1 * p.2) := by
  let f : ConstDiffLieAlg n × ConstDiffLieAlg n → ConstDiffModel n :=
    fun p ↦ ConstDiffLieAlg.toModelCLE n (p.1 * p.2)
  have hf_val : BastianiDiff.ContDiff ⊤ (fun p : ConstDiffLieAlg n × ConstDiffLieAlg n ↦
      (f p : (Fin n →₀ ℕ) → ℝ)) := by
    have h1 : BastianiDiff.ContDiff ⊤ (fun p : ConstDiffLieAlg n × ConstDiffLieAlg n ↦
        (ConstDiffLieAlg.toSeqCLM n) p.1) :=
      BastianiDiff.ContDiff.clm (n := ⊤) ((ConstDiffLieAlg.toSeqCLM n).comp
        (ContinuousLinearMap.fst ℝ (ConstDiffLieAlg n) (ConstDiffLieAlg n)))
    have h2 : BastianiDiff.ContDiff ⊤ (fun p : ConstDiffLieAlg n × ConstDiffLieAlg n ↦
        (ConstDiffLieAlg.toSeqCLM n) p.2) :=
      BastianiDiff.ContDiff.clm (n := ⊤) ((ConstDiffLieAlg.toSeqCLM n).comp
        (ContinuousLinearMap.snd ℝ (ConstDiffLieAlg n) (ConstDiffLieAlg n)))
    have h1' : BastianiDiff.ContDiff ⊤
        (fun p : ConstDiffLieAlg n × ConstDiffLieAlg n ↦ p.1.seq) := by
      simpa [ConstDiffLieAlg.toSeqCLM_apply] using h1
    have h2' : BastianiDiff.ContDiff ⊤
        (fun p : ConstDiffLieAlg n × ConstDiffLieAlg n ↦ p.2.seq) := by
      simpa [ConstDiffLieAlg.toSeqCLM_apply] using h2
    have hm := contDiff_multiConv h1' h2'
    have heq : (fun p : ConstDiffLieAlg n × ConstDiffLieAlg n ↦ multiConv p.1.seq p.2.seq) =
        fun p ↦ (f p : (Fin n →₀ ℕ) → ℝ) := by
      funext p
      dsimp only [f]
      rw [ConstDiffLieAlg.toModelCLE_def, ConstDiffLieAlg.seq_mul]
    rwa [heq] at hm
  have hf : BastianiDiff.ContDiff ⊤ f :=
    BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
      ((BastianiDiff.contDiffOn_subtypeVal_iff (isClosed_constDiffModelSubmodule n)
        isOpen_univ).mp (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf_val))
  have hcomp := BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    ((BastianiDiff.contDiff_iff_contDiffOn_univ.mp hf).clm_comp
      (ConstDiffLieAlg.toModelCLE n).symm.toContinuousLinearMap)
  simpa [f] using hcomp

instance instContinuousMulConstDiffLieAlg (n : ℕ) : ContinuousMul (ConstDiffLieAlg n) :=
  ⟨(contDiff_mul_constDiffLieAlg n).continuous⟩

/-- The chart-composed exponential `constDiffGroupChart n ∘ constGroupExp` is globally
Bastiani $C^\infty$ from `ConstDiffLieAlg n` to `ConstDiffModel n`. -/
theorem contDiff_chart_constGroupExp (n : ℕ) :
    BastianiDiff.ContDiff ⊤
      (fun d : ConstDiffLieAlg n ↦ constDiffGroupChart n (constGroupExp d)) := by
  have hseq : BastianiDiff.ContDiff ⊤
      (fun d : ConstDiffLieAlg n ↦
        (constDiffGroupChart n (constGroupExp d) : (Fin n →₀ ℕ) → ℝ)) := by
    have hc := BastianiDiff.ContDiff.clm (n := ⊤) (ConstDiffLieAlg.toSeqCLM n)
    have hclm : BastianiDiff.ContDiff ⊤ (fun d : ConstDiffLieAlg n ↦ d.seq) := by
      have heq : (⇑(ConstDiffLieAlg.toSeqCLM n) : ConstDiffLieAlg n → (Fin n →₀ ℕ) → ℝ) =
          fun d ↦ d.seq := funext (ConstDiffLieAlg.toSeqCLM_apply n)
      rwa [heq] at hc
    have hexp : BastianiDiff.ContDiff ⊤ (fun d : ConstDiffLieAlg n ↦ expConstSeq d.seq) :=
      contDiff_expConstSeq hclm
    have hsub := contDiff_sub' hexp
      (BastianiDiff.ContDiff.const (E := ConstDiffLieAlg n)
        (Pi.single (0 : Fin n →₀ ℕ) (1 : ℝ) : (Fin n →₀ ℕ) → ℝ) (n := ⊤))
    have heq : (fun d : ConstDiffLieAlg n ↦ expConstSeq d.seq - Pi.single 0 1) =
        fun d ↦ (constDiffGroupChart n (constGroupExp d) : (Fin n →₀ ℕ) → ℝ) := by
      funext d
      rw [constDiffGroupChart_def, seq_constGroupExp]
    rwa [heq] at hsub
  exact BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
    ((BastianiDiff.contDiffOn_subtypeVal_iff (isClosed_constDiffModelSubmodule n) isOpen_univ).mp
      (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hseq))

/-- The chart-composed logarithm `constGroupLog ∘ (constDiffGroupChart n).symm` is globally
Bastiani $C^\infty$ from `ConstDiffModel n` to `ConstDiffLieAlg n`. -/
theorem contDiff_constGroupLog_chart_symm (n : ℕ) :
    BastianiDiff.ContDiff ⊤
      (fun x : ConstDiffModel n ↦ constGroupLog ((constDiffGroupChart n).symm x)) := by
  let g : ConstDiffModel n → ConstDiffModel n := fun x ↦
    ⟨logConstSeq ((x : (Fin n →₀ ℕ) → ℝ) + Pi.single 0 1),
      mem_constDiffModelSubmodule_iff.mpr (logConstSeq_zero_index _)⟩
  have hg_val : BastianiDiff.ContDiff ⊤ (fun x : ConstDiffModel n ↦ (g x : (Fin n →₀ ℕ) → ℝ)) := by
    have hx : BastianiDiff.ContDiff ⊤ (fun x : ConstDiffModel n ↦ (x : (Fin n →₀ ℕ) → ℝ)) :=
      BastianiDiff.ContDiff.clm (n := ⊤) (constDiffModelSubmodule n).subtypeL
    exact contDiff_logConstSeq (contDiff_add' hx
      (BastianiDiff.ContDiff.const (E := ConstDiffModel n)
        (Pi.single (0 : Fin n →₀ ℕ) (1 : ℝ) : (Fin n →₀ ℕ) → ℝ) (n := ⊤)))
  have hg : BastianiDiff.ContDiff ⊤ g :=
    BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
      ((BastianiDiff.contDiffOn_subtypeVal_iff (isClosed_constDiffModelSubmodule n)
        isOpen_univ).mp (BastianiDiff.contDiff_iff_contDiffOn_univ.mp hg_val))
  have hcomp : BastianiDiff.ContDiff ⊤
      (fun x : ConstDiffModel n ↦ (ConstDiffLieAlg.toModelCLE n).symm (g x)) :=
    BastianiDiff.contDiff_iff_contDiffOn_univ.mpr
      ((BastianiDiff.contDiff_iff_contDiffOn_univ.mp hg).clm_comp
        (ConstDiffLieAlg.toModelCLE n).symm.toContinuousLinearMap)
  have heq : (fun x : ConstDiffModel n ↦ (ConstDiffLieAlg.toModelCLE n).symm (g x)) =
      fun x : ConstDiffModel n ↦ constGroupLog ((constDiffGroupChart n).symm x) := by
    funext x
    ext α
    rw [ConstDiffLieAlg.toModelCLE_symm_apply, seq_constGroupLog]
    have hseq : ((constDiffGroupChart n).symm x).seq =
        (x : (Fin n →₀ ℕ) → ℝ) + Pi.single 0 1 :=
      funext fun β ↦ constDiffGroupChart_symm_apply n x β
    rw [hseq]
  rwa [heq] at hcomp

/-- `constGroupExp : ConstDiffLieAlg n → ConstDiffGroup n` is globally Bastiani smooth as a map
between Fréchet manifolds. -/
theorem isSmooth_constGroupExp (n : ℕ) :
    FrechetLie.IsSmooth (ConstDiffLieAlg n) (ConstDiffModel n) (constGroupExp (n := n)) := by
  rw [FrechetLie.isSmooth_iff]
  intro d
  have hcont : Continuous (constGroupExp (n := n)) := by
    have hfn : (constGroupExp (n := n)) =
        (constDiffGroupChart n).symm ∘ (fun u ↦ constDiffGroupChart n (constGroupExp u)) :=
      funext fun u ↦ ((constDiffGroupChart n).symm_apply_apply _).symm
    rw [hfn]
    exact (constDiffGroupChart n).symm.continuous.comp (contDiff_chart_constGroupExp n).continuous
  refine ⟨hcont.continuousAt, Set.univ, isOpen_univ, trivial, by simp, ?_⟩
  simpa [chartAt_constDiffGroup, chartAt_self_eq, Function.comp_def] using
    BastianiDiff.contDiff_iff_contDiffOn_univ.mp (contDiff_chart_constGroupExp n)

/-- `constGroupLog : ConstDiffGroup n → ConstDiffLieAlg n` is globally Bastiani smooth as a map
between Fréchet manifolds. -/
theorem isSmooth_constGroupLog (n : ℕ) :
    FrechetLie.IsSmooth (ConstDiffModel n) (ConstDiffLieAlg n) (constGroupLog (n := n)) := by
  rw [FrechetLie.isSmooth_iff]
  intro q
  have hcont : Continuous (constGroupLog (n := n)) := by
    have hfn : (constGroupLog (n := n)) =
        (fun x ↦ constGroupLog ((constDiffGroupChart n).symm x)) ∘ (constDiffGroupChart n) :=
      funext fun g ↦ by simp
    rw [hfn]
    exact (contDiff_constGroupLog_chart_symm n).continuous.comp (constDiffGroupChart n).continuous
  refine ⟨hcont.continuousAt, Set.univ, isOpen_univ, trivial, by simp, ?_⟩
  have himg : (constDiffGroupChart n).toOpenPartialHomeomorph '' Set.univ = Set.univ := by
    ext x; exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨(constDiffGroupChart n).symm x, trivial, by simp⟩⟩
  rw [chartAt_constDiffGroup, himg]
  simpa [chartAt_self_eq, Function.comp_def] using
    BastianiDiff.contDiff_iff_contDiffOn_univ.mp (contDiff_constGroupLog_chart_symm n)

private lemma expConstSeq_smul_sub_linear_eq (d : ConstDiffLieAlg n) (γ : Fin n →₀ ℕ) (t : ℝ) :
    t⁻¹ * (expConstSeq (t • d.seq) γ - (Pi.single 0 1 : (Fin n →₀ ℕ) → ℝ) γ - t * d.seq γ) =
      t * ∑ j ∈ Finset.range ((γ.sum fun _ m ↦ m) - 1),
        ((1 / ((j + 2).factorial : ℝ)) * multiConvPow d.seq (j + 2) γ) * t ^ j := by
  by_cases hγ : γ = 0
  · subst hγ
    simp [d.zero_index]
  · have hpos : 0 < (γ.sum fun _ m ↦ m) := by
      obtain ⟨i, hi⟩ : ∃ i, γ i ≠ 0 := by
        by_contra hall; push Not at hall; exact hγ (Finsupp.ext hall)
      exact lt_of_lt_of_le (Nat.pos_of_ne_zero hi)
        (Finset.single_le_sum (f := fun j ↦ γ j) (fun _ _ ↦ Nat.zero_le _)
          (Finsupp.mem_support_iff.mpr hi))
    let m : ℕ := (γ.sum fun _ k ↦ k) - 1
    have hm1 : (γ.sum fun _ k ↦ k) + 1 = m + 2 := by omega
    have hexp : expConstSeq (t • d.seq) γ =
        t * d.seq γ + t ^ 2 * ∑ j ∈ Finset.range m,
          ((1 / ((j + 2).factorial : ℝ)) * multiConvPow d.seq (j + 2) γ) * t ^ j := by
      rw [expConstSeq_def]
      dsimp only
      rw [hm1]
      let fn : ℕ → ℝ := fun k ↦ (1 / (k.factorial : ℝ)) * multiConvPow (t • d.seq) k γ
      change ∑ k ∈ Finset.range (m + 2), fn k = _
      rw [Finset.sum_range_succ' fn (m + 1), Finset.sum_range_succ' (fun k ↦ fn (k + 1)) m]
      have h0 : fn 0 = 0 := by simp [fn, multiConvPow_zero, Pi.single_eq_of_ne hγ]
      have h1 : fn (0 + 1) = t * d.seq γ := by
        dsimp only [fn]
        rw [show (0 + 1 : ℕ) = 1 from rfl, multiConvPow_one]
        simp
      rw [h0, h1, add_zero, add_comm _ (t * d.seq γ)]
      congr 1
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [fn]
      rw [multiConvPow_smul, Pi.smul_apply, smul_eq_mul]
      have hpow : t ^ (j + 2) = t ^ 2 * t ^ j := by ring
      rw [hpow]
      ring
    rw [hexp, Pi.single_eq_of_ne hγ, sub_zero, add_sub_cancel_left]
    by_cases ht : t = 0
    · subst ht; simp
    · calc t⁻¹ * (t ^ 2 * ∑ j ∈ Finset.range m,
            ((1 / ((j + 2).factorial : ℝ)) * multiConvPow d.seq (j + 2) γ) * t ^ j)
        _ = (t⁻¹ * t) * (t * ∑ j ∈ Finset.range m,
            ((1 / ((j + 2).factorial : ℝ)) * multiConvPow d.seq (j + 2) γ) * t ^ j) := by ring
        _ = _ := by rw [inv_mul_cancel₀ ht, one_mul]

/-- The directional derivative of `constDiffGroupChart n ∘ constGroupExp` at `0 : ConstDiffLieAlg n`
is the canonical linear identification `ConstDiffLieAlg.toModelCLE n`. -/
theorem hasDirectionalDerivAt_chart_constGroupExp (n : ℕ) :
    BastianiDiff.HasDirectionalDerivAt
      (fun d : ConstDiffLieAlg n ↦ constDiffGroupChart n (constGroupExp d))
      (ConstDiffLieAlg.toModelCLE n).toContinuousLinearMap 0 := by
  rw [BastianiDiff.hasDirectionalDerivAt_iff]
  intro d
  rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS]
  have hzero : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), t - 0 = 0 →
      constDiffGroupChart n (constGroupExp (0 + t • d)) -
        constDiffGroupChart n (constGroupExp (0 + (0 : ℝ) • d)) -
        ContinuousLinearMap.toSpanSingleton ℝ
          ((ConstDiffLieAlg.toModelCLE n : ConstDiffLieAlg n →L[ℝ] ConstDiffModel n) d)
          (t - 0) = 0 :=
    Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
  rw [Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero]
  simp only [zero_add, zero_smul, sub_zero, constGroupExp_zero, constDiffGroupChart_one,
    ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearEquiv.coe_coe]
  rw [Topology.IsInducing.subtypeVal.tendsto_nhds_iff, tendsto_pi_nhds]
  intro γ
  have hfn : (fun t : ℝ ↦ ((t⁻¹ • (constDiffGroupChart n (constGroupExp (t • d)) -
      t • ConstDiffLieAlg.toModelCLE n d) : ConstDiffModel n) : (Fin n →₀ ℕ) → ℝ) γ) =
      fun t : ℝ ↦ t * ∑ j ∈ Finset.range ((γ.sum fun _ m ↦ m) - 1),
        ((1 / ((j + 2).factorial : ℝ)) * multiConvPow d.seq (j + 2) γ) * t ^ j := by
    funext t
    have hcoeff : ((t⁻¹ • (constDiffGroupChart n (constGroupExp (t • d)) -
        t • ConstDiffLieAlg.toModelCLE n d) : ConstDiffModel n) : (Fin n →₀ ℕ) → ℝ) γ =
        t⁻¹ * (expConstSeq (t • d.seq) γ - (Pi.single 0 1 : (Fin n →₀ ℕ) → ℝ) γ -
          t * d.seq γ) := by
      simp [smul_eq_mul]
    rw [hcoeff, expConstSeq_smul_sub_linear_eq]
  dsimp only [Function.comp_def]
  rw [hfn]
  have hcont : Continuous (fun t : ℝ ↦ t * ∑ j ∈ Finset.range ((γ.sum fun _ m ↦ m) - 1),
      ((1 / ((j + 2).factorial : ℝ)) * multiConvPow d.seq (j + 2) γ) * t ^ j) := by
    fun_prop
  simpa using hcont.tendsto 0

/-- Velocity at $t = 0$ of one-parameter subgroups $t \mapsto \exp(t \cdot d)$ in the identity
chart (Definition 2.2(v)). -/
theorem hasDerivAt_chartAt_constGroupExp (d : ConstDiffLieAlg n) :
    HasDerivAt
      (fun t : ℝ ↦ chartAt (ConstDiffModel n) (1 : ConstDiffGroup n) (constGroupExp (t • d)))
      (ConstDiffLieAlg.toModelCLE n d) 0 := by
  have hd := (hasDirectionalDerivAt_chart_constGroupExp n).hasDerivAt d
  have hfn : (fun t : ℝ ↦ constDiffGroupChart n (constGroupExp (0 + t • d))) =
      fun t : ℝ ↦ chartAt (ConstDiffModel n) (1 : ConstDiffGroup n) (constGroupExp (t • d)) := by
    funext t
    rw [zero_add, chartAt_constDiffGroup, Homeomorph.toOpenPartialHomeomorph_apply]
  rwa [hfn] at hd

end ExpLogAndSmoothness

/-! ### Part 3: Regular Fréchet Lie group theorems (Theorem 6.3 & Definition 2.2) -/

section RegularFrechetLieGroupMain

/-- **Theorem 6.3 (all dimensions $n \in \mathbb{N}$)**: $(\mathfrak{D}_c, \cdot)$ is a
commutative regular Fréchet Lie group modeled on `ConstDiffModel n` with commutative Fréchet Lie
algebra `ConstDiffLieAlg n` ($\mathfrak{d}_c$). -/
instance instIsRegularFrechetLieGroupConstDiffGroup (n : ℕ) :
    FrechetLie.IsRegularFrechetLieGroup (ConstDiffModel n) (ConstDiffGroup n)
      (ConstDiffLieAlg n) :=
  FrechetLie.isRegularFrechetLieGroup_of_globalLogEquiv
    (constDiffGroupChart n) (atlas_constDiffGroup n) (chartAt_constDiffGroup n)
    (constDiffGroupChart_one n) (constGroupExp (n := n)) (constGroupLog (n := n))
    constGroupLog_constGroupExp constGroupExp_constGroupLog constGroupExp_add
    (contDiff_chart_constGroupExp n) (contDiff_constGroupLog_chart_symm n)
    (ConstDiffLieAlg.toModelCLE n) (hasDirectionalDerivAt_chart_constGroupExp n)

/-- Named theorem asserting `FrechetLie.IsRegularFrechetLieGroup` for `ConstDiffGroup n`. -/
theorem isRegularFrechetLieGroup_constDiffGroup (n : ℕ) :
    FrechetLie.IsRegularFrechetLieGroup (ConstDiffModel n) (ConstDiffGroup n)
      (ConstDiffLieAlg n) :=
  instIsRegularFrechetLieGroupConstDiffGroup n

/-- **Theorem 6.3 ($n \ge 1$)**: whenever $n \ge 1$, $(\mathfrak{D}_c, \cdot)$ is an
**infinite-dimensional** commutative regular Fréchet Lie group (Definition 2.2 `(i)–(vi)`). -/
theorem isInfiniteDimRegularFrechetLieGroup_constDiffGroup {n : ℕ} (hn : 0 < n) :
    FrechetLie.IsInfiniteDimRegularFrechetLieGroup (ConstDiffModel n) (ConstDiffGroup n)
      (ConstDiffLieAlg n) :=
  FrechetLie.isInfiniteDimRegularFrechetLieGroup_iff.mpr
    ⟨isRegularFrechetLieGroup_constDiffGroup n, not_module_finite_constDiffModel hn⟩

/-- Explicit right evolution operator `evol u t = exp (∫_0^t u(s) ds)` on `ConstDiffGroup n`. -/
def constGroupEvol {n : ℕ} (u : C(ℝ, ConstDiffLieAlg n)) (t : ℝ) : ConstDiffGroup n :=
  constGroupExp (FrechetLie.frechetIntervalIntegral u t)

/-- Definitional expansion of `constGroupEvol`. -/
theorem constGroupEvol_def {n : ℕ} (u : C(ℝ, ConstDiffLieAlg n)) (t : ℝ) :
    constGroupEvol u t = constGroupExp (FrechetLie.frechetIntervalIntegral u t) := by rfl

/-- Time-$1$ evolution endpoint `evol₁ : C(I, ConstDiffLieAlg n) → ConstDiffGroup n`. -/
def constGroupEvolOne {n : ℕ} (u : C(I, ConstDiffLieAlg n)) : ConstDiffGroup n :=
  constGroupExp (FrechetLie.frechetUnitIntegralCLM u)

/-- Definitional expansion of `constGroupEvolOne`. -/
theorem constGroupEvolOne_def {n : ℕ} (u : C(I, ConstDiffLieAlg n)) :
    constGroupEvolOne u = constGroupExp (FrechetLie.frechetUnitIntegralCLM u) := by rfl

private lemma hasDerivAt_comp_real' {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F]
    {ψ : ℝ → F} {w : F} {f : ℝ → ℝ} {a t₀ : ℝ}
    (hψ : HasDerivAt ψ w (f t₀)) (hf : HasDerivAt f a t₀) :
    HasDerivAt (ψ ∘ f) (a • w) t₀ := by
  have h1 := (hasDerivAt_iff_hasFDerivAt.mp hψ).comp t₀ (hasDerivAt_iff_hasFDerivAt.mp hf)
  rw [hasDerivAt_iff_hasFDerivAt]
  have heq : (ContinuousLinearMap.toSpanSingleton ℝ w).comp
      (ContinuousLinearMap.toSpanSingleton ℝ a) =
      ContinuousLinearMap.toSpanSingleton ℝ (a • w) :=
    ContinuousLinearMap.ext fun x ↦ by
      simp [smul_smul, mul_comm]
  rwa [← heq]

/-- `constGroupEvol u` is a right evolution curve for `u : C(ℝ, ConstDiffLieAlg n)` relative to
`ConstDiffLieAlg.toModelCLE n`. -/
theorem isRightEvolutionCurve_constGroupEvol {n : ℕ} (u : C(ℝ, ConstDiffLieAlg n)) :
    FrechetLie.IsRightEvolutionCurve (ConstDiffLieAlg.toModelCLE n) u (constGroupEvol u) := by
  have hcont : Continuous (constGroupEvol u) := by
    have hexp : Continuous (constGroupExp (n := n)) := (isSmooth_constGroupExp n).continuous
    have hint : Continuous (fun t : ℝ ↦ FrechetLie.frechetIntervalIntegral u t) :=
      continuous_iff_continuousAt.mpr fun t₀ ↦ by
        have hd := FrechetLie.hasDerivAt_frechetIntervalIntegral u t₀
        rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hd
        have hzero : ∀ᶠ t : ℝ in 𝓝 t₀, t - t₀ = 0 →
            FrechetLie.frechetIntervalIntegral u t -
              FrechetLie.frechetIntervalIntegral u t₀ -
              ContinuousLinearMap.toSpanSingleton ℝ (u t₀) (t - t₀) = 0 :=
          Filter.Eventually.of_forall fun t ht ↦ by simp [sub_eq_zero.mp ht]
        have htend := (Asymptotics.isLittleOTVS_iff_tendsto_inv_smul hzero).mp hd
        have hmul : Tendsto (fun t : ℝ ↦ (t - t₀) • ((t - t₀)⁻¹ •
            (FrechetLie.frechetIntervalIntegral u t -
              FrechetLie.frechetIntervalIntegral u t₀ -
              ContinuousLinearMap.toSpanSingleton ℝ (u t₀) (t - t₀)))) (𝓝 t₀) (𝓝 0) := by
          simpa using ((continuous_id.sub continuous_const).tendsto' t₀ 0 (by simp)).smul htend
        have hrem : Tendsto (fun t : ℝ ↦ FrechetLie.frechetIntervalIntegral u t -
            FrechetLie.frechetIntervalIntegral u t₀ - (t - t₀) • u t₀) (𝓝 t₀) (𝓝 0) := by
          refine hmul.congr' (Filter.Eventually.of_forall fun t ↦ ?_)
          by_cases ht : t - t₀ = 0
          · simp [sub_eq_zero.mp ht]
          · simp [smul_inv_smul₀ ht]
        have hlin : Tendsto (fun t : ℝ ↦ (t - t₀) • u t₀) (𝓝 t₀) (𝓝 0) :=
          ((continuous_id.sub continuous_const).smul continuous_const).tendsto' t₀ 0 (by simp)
        rw [ContinuousAt]
        have hdiff : Tendsto (fun t : ℝ ↦ FrechetLie.frechetIntervalIntegral u t -
            FrechetLie.frechetIntervalIntegral u t₀) (𝓝 t₀) (𝓝 0) := by
          simpa [sub_add_cancel] using hrem.add hlin
        simpa using hdiff.add (tendsto_const_nhds (x := FrechetLie.frechetIntervalIntegral u t₀))
    exact hexp.comp hint
  rw [FrechetLie.isRightEvolutionCurve_iff]
  refine ⟨hcont, by simp [constGroupEvol_def], fun t₀ ↦ ?_⟩
  have hfn : (fun t : ℝ ↦ chartAt (ConstDiffModel n) (1 : ConstDiffGroup n)
        (constGroupEvol u t * (constGroupEvol u t₀)⁻¹)) =
      fun t : ℝ ↦ constDiffGroupChart n
        (constGroupExp (FrechetLie.frechetIntervalIntegral u t -
          FrechetLie.frechetIntervalIntegral u t₀)) := by
    funext t
    simp only [chartAt_constDiffGroup, Homeomorph.toOpenPartialHomeomorph_apply,
      constGroupEvol_def, ← constGroupExp_neg, ← constGroupExp_add]
    rw [sub_eq_add_neg]
  rw [hfn]
  have hcd1 : BastianiDiff.ContDiffOn 1
      (fun v : ConstDiffLieAlg n ↦ constDiffGroupChart n (constGroupExp v)) Set.univ :=
    (BastianiDiff.contDiff_iff_contDiffOn_univ.mp (contDiff_chart_constGroupExp n)).of_le le_top
  obtain ⟨_, df, hdf_deriv, hdf_cont⟩ := BastianiDiff.contDiffOn_one_iff.mp hcd1
  have hdf0 : df 0 = (ConstDiffLieAlg.toModelCLE n).toContinuousLinearMap :=
    (hdf_deriv 0 trivial).unique (hasDirectionalDerivAt_chart_constGroupExp n)
  let ψ : ℝ → ConstDiffLieAlg n := fun t ↦
    FrechetLie.frechetIntervalIntegral u t - FrechetLie.frechetIntervalIntegral u t₀
  have hψ : HasDerivAt ψ (u t₀) t₀ := by
    have hftc := FrechetLie.hasDerivAt_frechetIntervalIntegral u t₀
    rw [hasDerivAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleOTVS] at hftc ⊢
    refine hftc.congr_left fun t ↦ ?_
    simp only [ψ, ContinuousLinearMap.toSpanSingleton_apply]
    abel
  have hdir : BastianiDiff.HasDirectionalDerivAt ψ
      (ContinuousLinearMap.toSpanSingleton ℝ (u t₀)) t₀ := by
    rw [BastianiDiff.hasDirectionalDerivAt_iff]; intro s
    have haff : HasDerivAt (fun τ : ℝ ↦ t₀ + τ * s) s 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const s).const_add t₀
    have hcomp := hasDerivAt_comp_real' (by simpa using hψ) haff
    simpa [Function.comp_def, smul_eq_mul, ContinuousLinearMap.toSpanSingleton_apply] using hcomp
  have hcomp0 := (hdir.comp univ_mem hdf_deriv hdf_cont).hasDerivAt 1
  have hψ0 : ψ t₀ = 0 := sub_self _
  rw [hψ0, hdf0] at hcomp0
  have hsub : HasDerivAt (fun t : ℝ ↦ t - t₀) 1 t₀ := (hasDerivAt_id t₀).sub_const t₀
  have hshift := hasDerivAt_comp_real' (by simpa [sub_self] using hcomp0) hsub
  simpa [ψ, Function.comp_def, one_smul, add_sub_cancel] using hshift

/-- The time-$1$ endpoint `constGroupEvolOne : C(I, ConstDiffLieAlg n) → ConstDiffGroup n` is
Bastiani smooth (regularity condition). -/
theorem isSmooth_constGroupEvolOne (n : ℕ) :
    FrechetLie.IsSmooth C(I, ConstDiffLieAlg n) (ConstDiffModel n)
      (constGroupEvolOne (n := n)) := by
  have := (FrechetLie.isFrechetSpace_continuousMap_compact (α := I)
    (L := ConstDiffLieAlg n)).isUniformAddGroup
  have hclm : FrechetLie.IsSmooth C(I, ConstDiffLieAlg n) (ConstDiffLieAlg n)
      (FrechetLie.frechetUnitIntegralCLM : C(I, ConstDiffLieAlg n) → ConstDiffLieAlg n) :=
    FrechetLie.isSmooth_vectorSpace_iff.mpr
      (BastianiDiff.ContDiff.clm (FrechetLie.frechetUnitIntegralCLM (L := ConstDiffLieAlg n)))
  have heq : (constGroupEvolOne (n := n)) =
      constGroupExp ∘ (FrechetLie.frechetUnitIntegralCLM :
        C(I, ConstDiffLieAlg n) → ConstDiffLieAlg n) :=
    funext constGroupEvolOne_def
  rw [heq]
  exact (isSmooth_constGroupExp n).comp hclm

/-- Characterization of $C^1$ curves in `ConstDiffGroup n` under the Fréchet topology
(Definition 2.2(vi)). -/
theorem contDiff_one_curve_constDiffGroup_iff {n : ℕ} (γ : ℝ → ConstDiffGroup n) :
    BastianiDiff.ContDiff 1 (constDiffGroupChart n ∘ γ) ↔
      Continuous γ ∧ ∃ dγ : ℝ → ConstDiffModel n,
        (∀ t : ℝ, HasDerivAt (fun s : ℝ ↦ constDiffGroupChart n (γ s)) (dγ t) t) ∧ Continuous dγ :=
  FrechetLie.contDiff_one_curve_iff_chart (constDiffGroupChart n) γ

/-- **Main Theorem 6.3 summary**: for every $n \ge 1$, `ConstDiffGroup n` ($\mathfrak{D}_c$) is a
commutative, infinite-dimensional regular Fréchet Lie group with commutative Fréchet Lie algebra
`ConstDiffLieAlg n` ($\mathfrak{d}_c$), and `constGroupExp` / `constGroupLog` are mutually
inverse Bastiani-smooth bijections agreeing with `polyExp` and `constLogOp`. -/
theorem constDiffGroup_isCommutativeRegularFrechetLieGroup {n : ℕ} (hn : 0 < n) :
    FrechetLie.IsInfiniteDimRegularFrechetLieGroup (ConstDiffModel n) (ConstDiffGroup n)
        (ConstDiffLieAlg n) ∧
      (∀ p q : ConstDiffGroup n, p * q = q * p) ∧
      IsLieAbelian (ConstDiffLieAlg n) ∧
      Function.Bijective (constGroupExp (n := n)) ∧
      Function.Bijective (constGroupLog (n := n)) ∧
      FrechetLie.IsSmooth (ConstDiffLieAlg n) (ConstDiffModel n) (constGroupExp (n := n)) ∧
      FrechetLie.IsSmooth (ConstDiffModel n) (ConstDiffLieAlg n) (constGroupLog (n := n)) ∧
      (∀ d : ConstDiffLieAlg n, constGroupLog (constGroupExp d) = d) ∧
      (∀ q : ConstDiffGroup n, constGroupExp (constGroupLog q) = q) :=
  ⟨isInfiniteDimRegularFrechetLieGroup_constDiffGroup hn, fun p q ↦ mul_comm p q, inferInstance,
    constGroupExp_bijective, constGroupLog_bijective, isSmooth_constGroupExp n,
    isSmooth_constGroupLog n, constGroupLog_constGroupExp, constGroupExp_constGroupLog⟩

end RegularFrechetLieGroupMain

end Papers.arxiv_2602_00967

end
