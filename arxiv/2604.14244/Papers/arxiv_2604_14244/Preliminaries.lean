module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liang Feng, Xiao Tang, "Higher regularity
   of solutions of an iterative functional equation", arXiv:2604.14244 (v1),
   https://arxiv.org/abs/2604.14244. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.GlobalInverse.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Lipschitz

import PaperLib.Analysis.Calculus.GlobalInverse.HadamardLevy
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Topology.UniformSpace.HeineCantor
import TauCeti.Analysis.Calculus.ContDiff.FaaDiBruno

/-!
# Preliminaries: Function Spaces, Pointwise Operators, Global Inverse, and Composition Continuity

This module formalizes the foundational spaces and analytic lemmas from Sections 2 and 3 of
Liang Feng and Xiao Tang, *Higher regularity of solutions of an iterative functional equation*
(`arXiv:2604.14244v1`), under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `ClosedBallBcf`, `LipBcf`: the closed supremum-norm ball $C_{b,\rho}^0(\mathbb{R})$ and the
  Lipschitz ball $C_b^{0,1}(\mathbb{R}; L)$ inside $C_b^0(\mathbb{R}) = \mathbb{R} \to_b \mathbb{R}$
  with their `MetricSpace`, `CompleteSpace`, and `Nonempty` instances.
- `opAdd`, `opScalarMul`, `opMul`: the pointwise operations $\oplus$, $\bullet$, and $\odot$ on
  maps $X \to C_b^0(\mathbb{R})$.
- `continuous_opAdd`, `continuous_opScalarMul`, `continuous_opMul`,
  `continuous_opAdd_of_continuous`, `continuous_opMul_of_continuous`: continuity preservation under
  $\oplus$, $\bullet$, and $\odot$, including continuity in the first $k$ coordinates when the last
  coordinate is held fixed.
- `globalDiffeoOfDerivBound`, `lipschitzWith_symm_globalDiffeoOfDerivBound`,
  `exists_bound_iteratedDeriv_symm`, `bcfOfBoundedContDiff`: global $C^n$ diffeomorphism
  construction for $h : \mathbb{R} \to \mathbb{R}$ with $\inf_{x \in \mathbb{R}} |h'(x)| \ge m > 0$
  and bounded derivatives up to order $n$, $m^{-1}$-Lipschitz regularity of $h^{-1}$, uniform
  supremum bounds on $(h^{-1})^{(j)}$ for $1 \le j \le n$, and embedding into $C_b^0(\mathbb{R})$.
- `fOp`, `gOp`, `bOp`, `continuous_fOp`, `continuous_gOp`, `continuous_bOp`: continuity of the
  composition operators $\mathcal{F}_j(\phi) = (h^{-1})^{(j)} \circ (\phi^2 - g) \circ f^{-1}$,
  $\mathcal{G}(\psi, \phi) = \psi \circ \phi \circ f^{-1}$, and
  $\mathcal{B}(\psi) = \psi \circ f^{-1}$.

## Source correspondence

- `Smooth_solu._func._equa.-latex-FT.tex`:
  - Section 2 function spaces (lines 200–213): `ClosedBallBcf`, `LipBcf`.
  - Section 2 pointwise operations and `\label{lm-operation}` (lines 214–258): `opAdd`,
    `opScalarMul`, `opMul`, `continuous_opAdd_of_continuous`, `continuous_opMul_of_continuous`.
  - `\label{coninuous of fg}` (lines 261–329): `fOp`, `gOp`, `bOp`, `continuous_fOp`,
    `continuous_gOp`, `continuous_bOp`.
  - Section 3 global bijectivity and bounded inverse derivatives (lines 342–350, 433):
    `globalDiffeoOfDerivBound`, `lipschitzWith_symm_globalDiffeoOfDerivBound`,
    `exists_bound_iteratedDeriv_symm`.
-/

@[expose] public section

noncomputable section

open Filter Function Set
open scoped BoundedContinuousFunction ContDiff NNReal Topology

namespace Papers.arxiv_2604_14244

/-! ### Function Spaces $C_{b,\rho}^0(\mathbb{R})$ and $C_b^{0,1}(\mathbb{R}; L)$ -/

/-- The closed ball
$C_{b,\rho}^0(\mathbb{R}) = \{ \phi \in C_b^0(\mathbb{R}) \mid \|\phi\| \le \rho \}$
of bounded continuous functions on $\mathbb{R}$ with supremum norm at most $\rho$. -/
def ClosedBallBcf (ρ : ℝ) : Type :=
  { φ : ℝ →ᵇ ℝ // ‖φ‖ ≤ ρ }

instance instMetricSpaceClosedBallBcf (ρ : ℝ) : MetricSpace (ClosedBallBcf ρ) :=
  Subtype.metricSpace

instance instCoeFunClosedBallBcf (ρ : ℝ) : CoeFun (ClosedBallBcf ρ) (fun _ ↦ ℝ → ℝ) where
  coe φ := ⇑φ.1

/-- Two elements of `ClosedBallBcf ρ` are equal if they agree pointwise on $\mathbb{R}$. -/
@[ext] theorem ClosedBallBcf.ext {ρ : ℝ} {φ₁ φ₂ : ClosedBallBcf ρ}
    (h : ∀ x : ℝ, φ₁ x = φ₂ x) : φ₁ = φ₂ :=
  Subtype.ext (DFunLike.ext _ _ h)

/-- Coercing `⟨φ, hφ⟩ : ClosedBallBcf ρ` to a function recovers `⇑φ`. -/
@[simp] lemma ClosedBallBcf.coe_mk {ρ : ℝ} (φ : ℝ →ᵇ ℝ) (hφ : ‖φ‖ ≤ ρ) :
    ((⟨φ, hφ⟩ : ClosedBallBcf ρ) : ℝ → ℝ) = ⇑φ :=
  rfl

/-- Supremum norm bound `‖φ.1‖ ≤ ρ` for `φ : ClosedBallBcf ρ`. -/
lemma ClosedBallBcf.norm_val_le {ρ : ℝ} (φ : ClosedBallBcf ρ) : ‖φ.1‖ ≤ ρ :=
  φ.2

/-- Pointwise absolute-value bound `|φ x| ≤ ρ` for `φ : ClosedBallBcf ρ`. -/
lemma ClosedBallBcf.abs_apply_le {ρ : ℝ} (φ : ClosedBallBcf ρ) (x : ℝ) : |φ x| ≤ ρ := by
  have hx : |φ.1 x| ≤ ‖φ.1‖ := by simpa [Real.norm_eq_abs] using φ.1.norm_coe_le_norm x
  exact hx.trans φ.2

/-- Distance formula on `ClosedBallBcf ρ` induced by the supremum norm on `ℝ →ᵇ ℝ`. -/
lemma ClosedBallBcf.dist_eq {ρ : ℝ} (φ₁ φ₂ : ClosedBallBcf ρ) :
    dist φ₁ φ₂ = ‖φ₁.1 - φ₂.1‖ :=
  dist_eq_norm φ₁.1 φ₂.1

/-- The closed ball `{ φ : ℝ →ᵇ ℝ | ‖φ‖ ≤ ρ }` is closed in `ℝ →ᵇ ℝ`. -/
lemma ClosedBallBcf.isClosed_set (ρ : ℝ) : IsClosed { φ : ℝ →ᵇ ℝ | ‖φ‖ ≤ ρ } :=
  isClosed_le continuous_norm continuous_const

instance instCompleteSpaceClosedBallBcf (ρ : ℝ) : CompleteSpace (ClosedBallBcf ρ) :=
  (ClosedBallBcf.isClosed_set ρ).completeSpace_coe

/-- For $\rho \ge 0$, $C_{b,\rho}^0(\mathbb{R})$ is inhabited by the zero function. -/
lemma ClosedBallBcf.nonempty {ρ : ℝ} (hρ : 0 ≤ ρ) : Nonempty (ClosedBallBcf ρ) :=
  ⟨⟨0, by simp [hρ]⟩⟩

/-- Construct an element of `ClosedBallBcf ρ` from a continuous function
$f : \mathbb{R} \to \mathbb{R}$ satisfying $|f(x)| \le \rho$ everywhere. -/
def ClosedBallBcf.ofContinuousBound {ρ : ℝ} (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ x : ℝ, |f x| ≤ ρ) : ClosedBallBcf ρ :=
  have hρ : 0 ≤ ρ := (abs_nonneg (f 0)).trans (hbound 0)
  ⟨BoundedContinuousFunction.ofNormedAddCommGroup f hf ρ
      (fun x ↦ by simpa [Real.norm_eq_abs] using hbound x),
    BoundedContinuousFunction.norm_ofNormedAddCommGroup_le hf hρ
      (fun x ↦ by simpa [Real.norm_eq_abs] using hbound x)⟩

/-- Pointwise evaluation of `ClosedBallBcf.ofContinuousBound`. -/
@[simp, grind =] lemma ClosedBallBcf.coe_ofContinuousBound {ρ : ℝ} (f : ℝ → ℝ) (hf : Continuous f)
    (hbound : ∀ x : ℝ, |f x| ≤ ρ) (x : ℝ) :
    ClosedBallBcf.ofContinuousBound f hf hbound x = f x :=
  rfl

/-- The bounded Lipschitz space $C_b^{0,1}(\mathbb{R}; L)$ of bounded continuous functions on
$\mathbb{R}$ with Lipschitz constant at most $L$. -/
def LipBcf (L : ℝ) : Type :=
  { φ : ℝ →ᵇ ℝ // LipschitzWith (Real.toNNReal L) φ }

instance instMetricSpaceLipBcf (L : ℝ) : MetricSpace (LipBcf L) :=
  Subtype.metricSpace

instance instCoeFunLipBcf (L : ℝ) : CoeFun (LipBcf L) (fun _ ↦ ℝ → ℝ) where
  coe φ := ⇑φ.1

/-- Two elements of `LipBcf L` are equal if they agree pointwise on $\mathbb{R}$. -/
@[ext] theorem LipBcf.ext {L : ℝ} {φ₁ φ₂ : LipBcf L}
    (h : ∀ x : ℝ, φ₁ x = φ₂ x) : φ₁ = φ₂ :=
  Subtype.ext (DFunLike.ext _ _ h)

/-- Coercing `⟨φ, hφ⟩ : LipBcf L` to a function recovers `⇑φ`. -/
@[simp] lemma LipBcf.coe_mk {L : ℝ} (φ : ℝ →ᵇ ℝ)
    (hφ : LipschitzWith (Real.toNNReal L) φ) :
    ((⟨φ, hφ⟩ : LipBcf L) : ℝ → ℝ) = ⇑φ :=
  rfl

/-- Lipschitz property of `φ : LipBcf L`. -/
lemma LipBcf.lipschitzWith {L : ℝ} (φ : LipBcf L) : LipschitzWith (Real.toNNReal L) φ :=
  φ.2

/-- Pointwise Lipschitz inequality `|φ x - φ y| ≤ L * |x - y|` for `0 ≤ L` and `φ : LipBcf L`. -/
lemma LipBcf.abs_sub_apply_le {L : ℝ} (hL : 0 ≤ L) (φ : LipBcf L) (x y : ℝ) :
    |φ x - φ y| ≤ L * |x - y| := by
  have h := φ.2.dist_le_mul x y
  simpa [Real.dist_eq, Real.coe_toNNReal L hL] using h

/-- Distance formula on `LipBcf L` induced by the supremum norm on `ℝ →ᵇ ℝ`. -/
lemma LipBcf.dist_eq {L : ℝ} (φ₁ φ₂ : LipBcf L) :
    dist φ₁ φ₂ = ‖φ₁.1 - φ₂.1‖ :=
  dist_eq_norm φ₁.1 φ₂.1

/-- The set `{ φ : ℝ →ᵇ ℝ | LipschitzWith (Real.toNNReal L) φ }` is closed in `ℝ →ᵇ ℝ`. -/
lemma LipBcf.isClosed_set (L : ℝ) :
    IsClosed { φ : ℝ →ᵇ ℝ | LipschitzWith (Real.toNNReal L) φ } := by
  have heq : { φ : ℝ →ᵇ ℝ | LipschitzWith (Real.toNNReal L) φ } =
      ⋂ (x : ℝ) (y : ℝ), { φ : ℝ →ᵇ ℝ | dist (φ x) (φ y) ≤ (Real.toNNReal L : ℝ) * dist x y } := by
    ext φ
    simp [lipschitzWith_iff_dist_le_mul]
  rw [heq]
  refine isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ ?_
  have heval : ∀ z : ℝ, Continuous (fun φ : ℝ →ᵇ ℝ ↦ φ z) := fun z ↦
    Metric.continuous_iff.mpr fun φ ε hε ↦
      ⟨ε, hε, fun ψ h ↦ (BoundedContinuousFunction.dist_coe_le_dist z).trans_lt h⟩
  exact isClosed_le ((heval x).dist (heval y)) continuous_const

instance instCompleteSpaceLipBcf (L : ℝ) : CompleteSpace (LipBcf L) :=
  (LipBcf.isClosed_set L).completeSpace_coe

/-- For $L \ge 0$, $C_b^{0,1}(\mathbb{R}; L)$ is inhabited by the zero function. -/
lemma LipBcf.nonempty {L : ℝ} (hL : 0 ≤ L) : Nonempty (LipBcf L) := by
  have _ := hL
  refine ⟨⟨0, ?_⟩⟩
  have hconst : LipschitzWith 0 (0 : ℝ →ᵇ ℝ) := LipschitzWith.const (0 : ℝ)
  exact hconst.weaken (by positivity)

/-! ### Pointwise Operations $\oplus$, $\bullet$, $\odot$ and Continuity -/

/-- Pointwise addition $F_1 \oplus F_2$ of maps $F_1, F_2 : X \to C_b^0(\mathbb{R})$. -/
def opAdd {X : Type*} (F₁ F₂ : X → (ℝ →ᵇ ℝ)) (x : X) : ℝ →ᵇ ℝ :=
  F₁ x + F₂ x

/-- Left scalar multiplication $G \bullet F$ by $G \in C_b^0(\mathbb{R})$ on
$F : X \to C_b^0(\mathbb{R})$. -/
def opScalarMul {X : Type*} (G : ℝ →ᵇ ℝ) (F : X → (ℝ →ᵇ ℝ)) (x : X) : ℝ →ᵇ ℝ :=
  G * F x

/-- Pointwise multiplication $F_1 \odot F_2$ of maps $F_1, F_2 : X \to C_b^0(\mathbb{R})$. -/
def opMul {X : Type*} (F₁ F₂ : X → (ℝ →ᵇ ℝ)) (x : X) : ℝ →ᵇ ℝ :=
  F₁ x * F₂ x

/-- Evaluation of `opAdd F₁ F₂` at `x : X`. -/
@[simp, grind =] lemma opAdd_apply {X : Type*} (F₁ F₂ : X → (ℝ →ᵇ ℝ)) (x : X) :
    opAdd F₁ F₂ x = F₁ x + F₂ x :=
  rfl

/-- Evaluation of `opScalarMul G F` at `x : X`. -/
@[simp, grind =] lemma opScalarMul_apply {X : Type*} (G : ℝ →ᵇ ℝ) (F : X → (ℝ →ᵇ ℝ)) (x : X) :
    opScalarMul G F x = G * F x :=
  rfl

/-- Evaluation of `opMul F₁ F₂` at `x : X`. -/
@[simp, grind =] lemma opMul_apply {X : Type*} (F₁ F₂ : X → (ℝ →ᵇ ℝ)) (x : X) :
    opMul F₁ F₂ x = F₁ x * F₂ x :=
  rfl

/-- Pointwise addition `opAdd F₁ F₂` preserves continuity on any topological space $X$. -/
theorem continuous_opAdd {X : Type*} [TopologicalSpace X] {F₁ F₂ : X → (ℝ →ᵇ ℝ)}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) : Continuous (opAdd F₁ F₂) :=
  hF₁.add hF₂

/-- Left multiplication `opScalarMul G F` by $G \in C_b^0(\mathbb{R})$ preserves continuity. -/
theorem continuous_opScalarMul {X : Type*} [TopologicalSpace X] (G : ℝ →ᵇ ℝ)
    {F : X → (ℝ →ᵇ ℝ)} (hF : Continuous F) : Continuous (opScalarMul G F) :=
  continuous_const.mul hF

/-- Pointwise multiplication `opMul F₁ F₂` preserves continuity on any topological space $X$. -/
theorem continuous_opMul {X : Type*} [TopologicalSpace X] {F₁ F₂ : X → (ℝ →ᵇ ℝ)}
    (hF₁ : Continuous F₁) (hF₂ : Continuous F₂) : Continuous (opMul F₁ F₂) :=
  hF₁.mul hF₂

/-- If $S_1, S_2$ are continuous with respect to the first $k$ coordinates for every fixed last
coordinate $\phi_k$, then $(G_1 \bullet S_1) \oplus (G_2 \bullet S_2)$ is also continuous with
respect to the first $k$ coordinates for every fixed $\phi_k$ and all
$G_1, G_2 \in C_b^0(\mathbb{R})$. -/
theorem continuous_opAdd_of_continuous {k : ℕ} {L ρ_last ρ_out : ℝ} {ρ : Fin k → ℝ}
    {S₁ S₂ : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) × ClosedBallBcf ρ_last →
      ClosedBallBcf ρ_out}
    (hS₁ : ∀ φ_last : ClosedBallBcf ρ_last,
      Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
        S₁ (p.1, p.2, φ_last))
    (hS₂ : ∀ φ_last : ClosedBallBcf ρ_last,
      Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
        S₂ (p.1, p.2, φ_last))
    (G₁ G₂ : ℝ →ᵇ ℝ) (φ_last : ClosedBallBcf ρ_last) :
    Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
      opAdd (opScalarMul G₁ fun q ↦ (S₁ q).1) (opScalarMul G₂ fun q ↦ (S₂ q).1)
        (p.1, p.2, φ_last) := by
  have h1 : Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
      (S₁ (p.1, p.2, φ_last)).1 :=
    continuous_subtype_val.comp (hS₁ φ_last)
  have h2 : Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
      (S₂ (p.1, p.2, φ_last)).1 :=
    continuous_subtype_val.comp (hS₂ φ_last)
  exact continuous_opAdd (continuous_opScalarMul G₁ h1) (continuous_opScalarMul G₂ h2)

/-- If $S_1, S_2$ are continuous with respect to the first $k$ coordinates for every fixed last
coordinate $\phi_k$, then $S_1 \odot S_2$ is also continuous with respect to the first $k$
coordinates for every fixed $\phi_k$. -/
theorem continuous_opMul_of_continuous {k : ℕ} {L ρ_last ρ_out : ℝ} {ρ : Fin k → ℝ}
    {S₁ S₂ : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) × ClosedBallBcf ρ_last →
      ClosedBallBcf ρ_out}
    (hS₁ : ∀ φ_last : ClosedBallBcf ρ_last,
      Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
        S₁ (p.1, p.2, φ_last))
    (hS₂ : ∀ φ_last : ClosedBallBcf ρ_last,
      Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
        S₂ (p.1, p.2, φ_last))
    (φ_last : ClosedBallBcf ρ_last) :
    Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
      opMul (fun q ↦ (S₁ q).1) (fun q ↦ (S₂ q).1) (p.1, p.2, φ_last) := by
  have h1 : Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
      (S₁ (p.1, p.2, φ_last)).1 :=
    continuous_subtype_val.comp (hS₁ φ_last)
  have h2 : Continuous fun p : LipBcf L × (∀ i : Fin k, ClosedBallBcf (ρ i)) ↦
      (S₂ (p.1, p.2, φ_last)).1 :=
    continuous_subtype_val.comp (hS₂ φ_last)
  exact continuous_opMul h1 h2

/-! ### Global $C^n$ Diffeomorphisms and Bounded Inverse Derivatives -/

/-- A $C^n$ function $h : \mathbb{R} \to \mathbb{R}$ ($1 \le n$) with $|h'(x)| \ge m > 0$
everywhere is a global $C^n$ diffeomorphism whose inverse satisfies
$\|x_1 - x_2\| \le m^{-1} \|h(x_1) - h(x_2)\|$. -/
theorem isContDiffDiffeomorph_and_lip_of_deriv_bound {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiff ℝ n h) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|) :
    IsContDiffDiffeomorph ℝ n h ∧ ∀ x₁ x₂ : ℝ, ‖x₁ - x₂‖ ≤ m⁻¹ * ‖h x₁ - h x₂‖ := by
  have hn_top : (1 : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hn
  have hdiff : Differentiable ℝ h := hh.differentiable (by positivity)
  have hd_ne : ∀ x : ℝ, deriv h x ≠ 0 := fun x h0 ↦ by
    have hx := hm x
    rw [iteratedDeriv_one, h0, abs_zero] at hx
    linarith
  let e : ℝ → ℝ ≃L[ℝ] ℝ := fun x ↦
    ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 (deriv h x) (hd_ne x))
  have he : ∀ x : ℝ, (e x : ℝ →L[ℝ] ℝ) = fderiv ℝ h x := fun x ↦ by
    ext
    have hfd : fderiv ℝ h x = ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h x) :=
      (hasDerivAt_iff_hasFDerivAt.mp (hdiff x).hasDerivAt).fderiv
    simp [e, hfd]
  have hM : ∀ x : ℝ, ‖((e x).symm : ℝ →L[ℝ] ℝ)‖ ≤ m⁻¹ := fun x ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.2 hm_pos.le) fun w ↦ ?_
    have hsymm : ((e x).symm : ℝ →L[ℝ] ℝ) w = (deriv h x)⁻¹ * w := by
      simp [e, mul_comm]
    rw [hsymm, norm_mul, Real.norm_eq_abs, abs_inv]
    have hinv_le : |deriv h x|⁻¹ ≤ m⁻¹ := by
      rw [inv_le_inv₀ (abs_pos.2 (hd_ne x)) hm_pos]
      simpa [iteratedDeriv_one] using hm x
    exact mul_le_mul_of_nonneg_right hinv_le (norm_nonneg w)
  exact isContDiffDiffeomorph_and_norm_sub_le_of_norm_fderiv_symm_le hn_top hh he hM

/-- A $C^n$ map $h : \mathbb{R} \to \mathbb{R}$ ($1 \le n$) satisfying $|h'(x)| \ge m > 0$
everywhere on $\mathbb{R}$ induces a bundled global $C^n$ diffeomorphism
`ContDiffDiffeomorph ℝ n ℝ ℝ` whose forward map is $h$. -/
def globalDiffeoOfDerivBound {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiff ℝ n h) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|) :
    ContDiffDiffeomorph ℝ n ℝ ℝ :=
  (isContDiffDiffeomorph_and_lip_of_deriv_bound hn hh hm_pos hm).1.toContDiffDiffeomorph

/-- Coercing `globalDiffeoOfDerivBound` to a function recovers `h`. -/
@[simp, grind =] lemma coe_globalDiffeoOfDerivBound {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiff ℝ n h) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|) :
    ⇑(globalDiffeoOfDerivBound hn hh hm_pos hm) = h :=
  IsContDiffDiffeomorph.coe_toContDiffDiffeomorph _

/-- Pointwise evaluation of `globalDiffeoOfDerivBound` recovers `h x`. -/
@[simp, grind =] lemma globalDiffeoOfDerivBound_apply {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiff ℝ n h) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|) (x : ℝ) :
    globalDiffeoOfDerivBound hn hh hm_pos hm x = h x :=
  rfl

/-- The inverse of `globalDiffeoOfDerivBound` is globally $m^{-1}$-Lipschitz on $\mathbb{R}$. -/
theorem lipschitzWith_symm_globalDiffeoOfDerivBound {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiff ℝ n h) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|) :
    LipschitzWith (Real.toNNReal m⁻¹) (globalDiffeoOfDerivBound hn hh hm_pos hm).symm := by
  have hlip := (isContDiffDiffeomorph_and_lip_of_deriv_bound hn hh hm_pos hm).2
  set e := globalDiffeoOfDerivBound hn hh hm_pos hm
  rw [lipschitzWith_iff_norm_sub_le]
  intro y₁ y₂
  have h1 : h (e.symm y₁) = y₁ := by
    have happ := e.apply_symm_apply y₁
    simpa only [e, coe_globalDiffeoOfDerivBound] using happ
  have h2 : h (e.symm y₂) = y₂ := by
    have happ := e.apply_symm_apply y₂
    simpa only [e, coe_globalDiffeoOfDerivBound] using happ
  calc
    ‖e.symm y₁ - e.symm y₂‖ ≤ m⁻¹ * ‖h (e.symm y₁) - h (e.symm y₂)‖ :=
      hlip (e.symm y₁) (e.symm y₂)
    _ = (Real.toNNReal m⁻¹ : ℝ) * ‖y₁ - y₂‖ := by
      rw [h1, h2, Real.coe_toNNReal m⁻¹ (inv_nonneg.2 hm_pos.le)]

private lemma deriv_symm_globalDiffeoOfDerivBound {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiff ℝ n h) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|) (y : ℝ) :
    deriv (globalDiffeoOfDerivBound hn hh hm_pos hm).symm y =
      (deriv h ((globalDiffeoOfDerivBound hn hh hm_pos hm).symm y))⁻¹ := by
  have hn_top : (1 : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hn
  set e := globalDiffeoOfDerivBound hn hh hm_pos hm
  have hdiff_h : Differentiable ℝ h := hh.differentiable (by positivity)
  have hdiff_symm : Differentiable ℝ e.symm := e.symm.differentiable hn_top
  have hcomp : HasDerivAt (h ∘ e.symm) (deriv h (e.symm y) * deriv e.symm y) y :=
    (hdiff_h (e.symm y)).hasDerivAt.comp y (hdiff_symm y).hasDerivAt
  have hid_eq : h ∘ e.symm = id := funext fun z ↦ by
    change e (e.symm z) = z
    exact e.apply_symm_apply z
  rw [hid_eq] at hcomp
  have hmul_one : deriv h (e.symm y) * deriv e.symm y = 1 :=
    hcomp.unique (hasDerivAt_id y)
  exact eq_inv_of_mul_eq_one_right hmul_one

/-- First-derivative bound `|(h⁻¹)'(y)| ≤ m⁻¹` on $\mathbb{R}$ for `globalDiffeoOfDerivBound`. -/
theorem abs_deriv_symm_le_inv {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiff ℝ n h) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|) (y : ℝ) :
    |deriv (globalDiffeoOfDerivBound hn hh hm_pos hm).symm y| ≤ m⁻¹ := by
  rw [deriv_symm_globalDiffeoOfDerivBound hn hh hm_pos hm y, abs_inv]
  set x := (globalDiffeoOfDerivBound hn hh hm_pos hm).symm y
  have hx : m ≤ |deriv h x| := by simpa [iteratedDeriv_one] using hm x
  exact inv_anti₀ hm_pos hx

private lemma iteratedDeriv_inv_eq (i : ℕ) {t : ℝ} (ht : t ≠ 0) :
    iteratedDeriv i (fun s : ℝ ↦ s⁻¹) t = (-1 : ℝ) ^ i * (i.factorial : ℝ) * t⁻¹ ^ (i + 1) := by
  induction i using Nat.strongRecOn generalizing t with
  | ind i ih =>
    rcases i with _ | i
    · simp
    · rw [iteratedDeriv_succ']
      have hderiv_eq : deriv (fun s : ℝ ↦ s⁻¹) =ᶠ[𝓝 t] fun s : ℝ ↦ -(s ^ 2)⁻¹ := by
        filter_upwards [isOpen_ne.mem_nhds ht] with s _
        exact congrFun deriv_inv' s
      rw [hderiv_eq.iteratedDeriv_eq i]
      have hneg : iteratedDeriv i (fun s : ℝ ↦ -(s ^ 2)⁻¹) t =
          -(iteratedDeriv i (fun s : ℝ ↦ (s ^ 2)⁻¹) t) :=
        iteratedDeriv_neg i (fun s : ℝ ↦ (s ^ 2)⁻¹) t
      have hmul : (fun s : ℝ ↦ (s ^ 2)⁻¹) = (fun s : ℝ ↦ s⁻¹) * (fun s : ℝ ↦ s⁻¹) := by
        ext s; simp [sq]
      have hcont : ContDiffAt ℝ i (fun s : ℝ ↦ s⁻¹) t := contDiffAt_inv _ ht
      rw [hneg, hmul, iteratedDeriv_mul hcont hcont]
      have hsum : ∑ j ∈ Finset.range (i + 1),
          (i.choose j : ℝ) * iteratedDeriv j (fun s : ℝ ↦ s⁻¹) t *
            iteratedDeriv (i - j) (fun s : ℝ ↦ s⁻¹) t =
          (i + 1 : ℝ) * ((-1 : ℝ) ^ i * (i.factorial : ℝ) * t⁻¹ ^ (i + 2)) := by
        have hterm : ∀ j ∈ Finset.range (i + 1),
            (i.choose j : ℝ) * iteratedDeriv j (fun s : ℝ ↦ s⁻¹) t *
              iteratedDeriv (i - j) (fun s : ℝ ↦ s⁻¹) t =
            (-1 : ℝ) ^ i * (i.factorial : ℝ) * t⁻¹ ^ (i + 2) := fun j hj ↦ by
          have hj_le : j ≤ i := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [ih j (by omega) ht, ih (i - j) (by omega) ht]
          have hchoose : (i.choose j : ℝ) * (j.factorial : ℝ) * ((i - j).factorial : ℝ) =
              (i.factorial : ℝ) := by
            exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj_le
          have hpow_neg : (-1 : ℝ) ^ j * (-1 : ℝ) ^ (i - j) = (-1 : ℝ) ^ i := by
            rw [← pow_add, Nat.add_sub_of_le hj_le]
          have hpow_t : t⁻¹ ^ (j + 1) * t⁻¹ ^ (i - j + 1) = t⁻¹ ^ (i + 2) := by
            rw [← pow_add]
            congr 1
            omega
          calc
            (i.choose j : ℝ) * ((-1 : ℝ) ^ j * (j.factorial : ℝ) * t⁻¹ ^ (j + 1)) *
                ((-1 : ℝ) ^ (i - j) * ((i - j).factorial : ℝ) * t⁻¹ ^ (i - j + 1))
              = ((i.choose j : ℝ) * (j.factorial : ℝ) * ((i - j).factorial : ℝ)) *
                  ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (i - j)) *
                  (t⁻¹ ^ (j + 1) * t⁻¹ ^ (i - j + 1)) := by ring
            _ = (i.factorial : ℝ) * (-1 : ℝ) ^ i * t⁻¹ ^ (i + 2) := by
                  rw [hchoose, hpow_neg, hpow_t]
            _ = (-1 : ℝ) ^ i * (i.factorial : ℝ) * t⁻¹ ^ (i + 2) := by ring
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
          Nat.cast_add, Nat.cast_one]
      rw [hsum, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
      ring

private lemma abs_iteratedDeriv_inv_le {m : ℝ} (hm_pos : 0 < m) (i : ℕ) {t : ℝ}
    (ht : m ≤ |t|) :
    |iteratedDeriv i (fun s : ℝ ↦ s⁻¹) t| ≤ (i.factorial : ℝ) * m⁻¹ ^ (i + 1) := by
  have ht_ne : t ≠ 0 := fun h0 ↦ by rw [h0, abs_zero] at ht; linarith
  rw [iteratedDeriv_inv_eq i ht_ne, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    Nat.abs_cast, abs_pow, abs_inv]
  have hinv : |t|⁻¹ ≤ m⁻¹ := inv_anti₀ hm_pos ht
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.2 (abs_nonneg t)) hinv _)
    (Nat.cast_nonneg _)

/-- Under the hypotheses of Section 3 (`ContDiff ℝ n h` with $1 \le n$, $|h'(x)| \ge m > 0$, and
uniform bounds on $h^{(k)}$ for $1 \le k \le n$), every derivative $(h^{-1})^{(j)}$
($1 \le j \le n$) is uniformly bounded on $\mathbb{R}$. -/
theorem exists_bound_iteratedDeriv_symm {h : ℝ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hh : ContDiff ℝ n h) {m : ℝ} (hm_pos : 0 < m)
    (hm : ∀ x : ℝ, m ≤ |iteratedDeriv 1 h x|)
    (h_bnd : ∀ k ∈ Finset.Icc 1 n, ∃ M : ℝ, ∀ x : ℝ, |iteratedDeriv k h x| ≤ M) :
    ∀ j ∈ Finset.Icc 1 n, ∃ C : ℝ, 0 ≤ C ∧
      ∀ y : ℝ, |iteratedDeriv j (globalDiffeoOfDerivBound hn hh hm_pos hm).symm y| ≤ C := by
  set e := globalDiffeoOfDerivBound hn hh hm_pos hm
  have h_deriv_bnd : ∀ p : ℕ, p + 1 ≤ n → ∃ M : ℝ, 0 ≤ M ∧
      ∀ x : ℝ, |iteratedDeriv p (deriv h) x| ≤ M := fun p hp ↦ by
    obtain ⟨M, hM⟩ := h_bnd (p + 1) (Finset.mem_Icc.mpr ⟨by omega, hp⟩)
    refine ⟨max 0 M, le_max_left _ _, fun x ↦ ?_⟩
    rw [← iteratedDeriv_succ']
    exact (hM x).trans (le_max_right _ _)
  intro j hj
  obtain ⟨hj1, hjn⟩ := Finset.mem_Icc.mp hj
  clear hj
  induction j using Nat.strongRecOn with
  | ind j ih =>
    obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
    by_cases hk0 : k = 0
    · subst hk0
      refine ⟨m⁻¹, inv_nonneg.2 hm_pos.le, fun y ↦ ?_⟩
      simpa [iteratedDeriv_one] using abs_deriv_symm_le_inv hn hh hm_pos hm y
    · have ih_prev : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∃ C : ℝ, 0 ≤ C ∧
          ∀ y : ℝ, |iteratedDeriv i e.symm y| ≤ C := fun i hi1 hik ↦
        ih i (by omega) hi1 (hik.trans (by omega))
      choose C_prev _ hC_bound using ih_prev
      let B : ℝ := Finset.sup' (Finset.Icc 1 k)
        ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, Nat.one_le_iff_ne_zero.mpr hk0⟩⟩
        (fun i ↦ if h : 1 ≤ i ∧ i ≤ k then C_prev i h.1 h.2 else 0)
      have hB_bound : ∀ i : ℕ, 1 ≤ i → i ≤ k → ∀ y : ℝ, |iteratedDeriv i e.symm y| ≤ B := by
        intro i hi1 hik y
        have hi_mem : i ∈ Finset.Icc 1 k := Finset.mem_Icc.mpr ⟨hi1, hik⟩
        have hle := Finset.le_sup'
          (fun r ↦ if h : 1 ≤ r ∧ r ≤ k then C_prev r h.1 h.2 else 0) hi_mem
        simp only [hi1, hik, and_self, ↓reduceDIte] at hle
        exact (hC_bound i hi1 hik y).trans hle
      have hk_le_n : (k : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast (show k ≤ n by omega)
      have hk_lt_n : ((k + 1 : ℕ) : ℕ∞ω) ≤ (n : ℕ∞ω) := by exact_mod_cast hjn
      have hcont_symm_k : ContDiff ℝ k e.symm := e.contDiff_symm.of_le hk_le_n
      have hcont_dh_k : ContDiff ℝ k (deriv h) := by
        have h1 : ContDiff ℝ ((k : ℕ∞ω) + 1) h := by
          simpa [Nat.cast_add_one] using hh.of_le hk_lt_n
        exact (contDiff_succ_iff_deriv.mp h1).2.2
      choose M_dh _ hM_bound using h_deriv_bnd
      let M_top : ℝ := Finset.sup' (Finset.Icc 0 k)
        ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩⟩
        (fun p ↦ if hp : p + 1 ≤ n then M_dh p hp else 0)
      have hM_top_bound : ∀ p ≤ k, ∀ x : ℝ, |iteratedDeriv p (deriv h) x| ≤ M_top := by
        intro p hp x
        have hp_n : p + 1 ≤ n := by omega
        have hp_mem : p ∈ Finset.Icc 0 k := Finset.mem_Icc.mpr ⟨Nat.zero_le p, hp⟩
        have hle := Finset.le_sup' (fun r ↦ if hr : r + 1 ≤ n then M_dh r hr else 0) hp_mem
        simp only [hp_n, ↓reduceDIte] at hle
        exact (hM_bound p hp_n x).trans hle
      let D : ℝ := Finset.sup' (Finset.Icc 0 k)
        ⟨0, Finset.mem_Icc.mpr ⟨le_rfl, Nat.zero_le k⟩⟩
        (fun q ↦ max 1 B ^ q * (Fintype.card (OrderedFinpartition q) : ℝ) * M_top)
      have hmax1B_nonneg : 0 ≤ max (1 : ℝ) B := zero_le_one.trans (le_max_left 1 B)
      have hD_bound : ∀ q ≤ k, ∀ y : ℝ, |iteratedDeriv q (deriv h ∘ e.symm) y| ≤ D := by
        intro q hq y
        have hq_le_k : (q : ℕ∞ω) ≤ (k : ℕ∞ω) := by exact_mod_cast hq
        have hstep := (hcont_dh_k.of_le hq_le_k).contDiffAt.norm_iteratedFDeriv_comp_le_sum
          (hcont_symm_k.of_le hq_le_k).contDiffAt (B := B)
          (fun i hi1 hiq ↦ by
            rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
            exact hB_bound i hi1 (hiq.trans hq) y)
        rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hstep
        have hsum_le :
            ∑ c : OrderedFinpartition q, ‖iteratedFDeriv ℝ c.length (deriv h) (e.symm y)‖ ≤
              (Fintype.card (OrderedFinpartition q) : ℝ) * M_top := by
          calc
            ∑ c : OrderedFinpartition q, ‖iteratedFDeriv ℝ c.length (deriv h) (e.symm y)‖
              ≤ ∑ _c : OrderedFinpartition q, M_top := by
                  refine Finset.sum_le_sum fun c _ ↦ ?_
                  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
                  exact hM_top_bound c.length (c.length_le.trans hq) (e.symm y)
            _ = (Fintype.card (OrderedFinpartition q) : ℝ) * M_top := by
                  simp [Finset.sum_const, nsmul_eq_mul]
        have hq_mem : q ∈ Finset.Icc 0 k := Finset.mem_Icc.mpr ⟨Nat.zero_le q, hq⟩
        have hle_D := Finset.le_sup'
          (fun r ↦ max 1 B ^ r * (Fintype.card (OrderedFinpartition r) : ℝ) * M_top) hq_mem
        calc
          |iteratedDeriv q (deriv h ∘ e.symm) y|
            ≤ max 1 B ^ q * ∑ c : OrderedFinpartition q,
                ‖iteratedFDeriv ℝ c.length (deriv h) (e.symm y)‖ := hstep
          _ ≤ max 1 B ^ q * ((Fintype.card (OrderedFinpartition q) : ℝ) * M_top) :=
                mul_le_mul_of_nonneg_left hsum_le (pow_nonneg hmax1B_nonneg q)
          _ = max 1 B ^ q * (Fintype.card (OrderedFinpartition q) : ℝ) * M_top := by ring
          _ ≤ D := hle_D
      let C_final : ℝ := max 1 D ^ k *
        ∑ c : OrderedFinpartition k, (c.length.factorial : ℝ) * m⁻¹ ^ (c.length + 1)
      have hmax1D_nonneg : 0 ≤ max (1 : ℝ) D := zero_le_one.trans (le_max_left 1 D)
      refine ⟨C_final, mul_nonneg (pow_nonneg hmax1D_nonneg k)
        (Finset.sum_nonneg fun c _ ↦ mul_nonneg (Nat.cast_nonneg _)
          (pow_nonneg (inv_nonneg.2 hm_pos.le) _)), fun y ↦ ?_⟩
      have hderiv_eq : deriv e.symm = (fun s : ℝ ↦ s⁻¹) ∘ (deriv h ∘ e.symm) := by
        ext z
        exact deriv_symm_globalDiffeoOfDerivBound hn hh hm_pos hm z
      rw [iteratedDeriv_succ', hderiv_eq]
      have hy_ge : m ≤ |deriv h (e.symm y)| := by
        simpa [iteratedDeriv_one] using hm (e.symm y)
      have hy_ne : deriv h (e.symm y) ≠ 0 := fun h0 ↦ by
        rw [h0, abs_zero] at hy_ge
        linarith
      have hcomp_cont : ContDiff ℝ k (deriv h ∘ e.symm) := hcont_dh_k.comp hcont_symm_k
      have hinv_cont : ContDiffAt ℝ k (fun s : ℝ ↦ s⁻¹) ((deriv h ∘ e.symm) y) :=
        contDiffAt_inv _ hy_ne
      have hfinal := hinv_cont.norm_iteratedFDeriv_comp_le_sum hcomp_cont.contDiffAt (B := D)
        (fun i _ hik ↦ by
          rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
          exact hD_bound i hik y)
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs] at hfinal
      refine hfinal.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _ ↦ ?_)
        (pow_nonneg hmax1D_nonneg k))
      rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv, Real.norm_eq_abs]
      exact abs_iteratedDeriv_inv_le hm_pos c.length hy_ge

/-- Package a uniformly bounded continuous function $u : \mathbb{R} \to \mathbb{R}$ as an element
of $C_b^0(\mathbb{R}) = \mathbb{R} \to_b \mathbb{R}$. -/
def bcfOfBoundedContDiff (u : ℝ → ℝ) (hu : Continuous u)
    (hb : ∃ C : ℝ, ∀ x : ℝ, |u x| ≤ C) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup u hu hb.choose
    (fun x ↦ by simpa [Real.norm_eq_abs] using hb.choose_spec x)

/-- Pointwise evaluation of `bcfOfBoundedContDiff` recovers `u x`. -/
@[simp, grind =] lemma coe_bcfOfBoundedContDiff (u : ℝ → ℝ) (hu : Continuous u)
    (hb : ∃ C : ℝ, ∀ x : ℝ, |u x| ≤ C) (x : ℝ) :
    bcfOfBoundedContDiff u hu hb x = u x :=
  rfl

/-! ### Continuity of the Composition Operators $\mathcal{F}_j$, $\mathcal{G}$, and $\mathcal{B}$ -/

/-- The nonlinear composition operator
$\mathcal{F}_j(\phi) := (h^{-1})^{(j)} \circ (\phi^2 - g) \circ f^{-1}$ on
$C_b^{0,1}(\mathbb{R}; L)$, where $\phi^2 = \phi \circ \phi$. -/
def fOp {L : ℝ} (h_inv_j : ℝ →ᵇ ℝ) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ)
    (hf_cont : Continuous f_inv) (φ : LipBcf L) : ℝ →ᵇ ℝ :=
  h_inv_j.compContinuous
    ⟨fun x ↦ φ (φ (f_inv x)) - g (f_inv x),
      (φ.1.continuous.comp (φ.1.continuous.comp hf_cont)).sub (g.continuous.comp hf_cont)⟩

/-- Pointwise evaluation of `fOp h_inv_j g f_inv hf_cont φ` at `x : ℝ`. -/
@[simp, grind =] lemma fOp_apply {L : ℝ} (h_inv_j : ℝ →ᵇ ℝ) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ)
    (hf_cont : Continuous f_inv) (φ : LipBcf L) (x : ℝ) :
    fOp h_inv_j g f_inv hf_cont φ x = h_inv_j (φ (φ (f_inv x)) - g (f_inv x)) :=
  rfl

/-- For every $j$, the operator $\mathcal{F}_j : C_b^{0,1}(\mathbb{R}; L) \to C_b^0(\mathbb{R})$
defined by $\mathcal{F}_j(\phi) = (h^{-1})^{(j)} \circ (\phi^2 - g) \circ f^{-1}$ is continuous. -/
theorem continuous_fOp {L : ℝ} (h_inv_j : ℝ →ᵇ ℝ) (g : ℝ →ᵇ ℝ) (f_inv : ℝ → ℝ)
    (hf_cont : Continuous f_inv) : Continuous (fOp (L := L) h_inv_j g f_inv hf_cont) := by
  rw [Metric.continuous_iff]
  intro φ₀ ε hε
  let R : ℝ := ‖φ₀.1‖ + ‖g‖ + 1
  let I : Set ℝ := Set.Icc (-R) R
  have hunif : UniformContinuousOn h_inv_j I :=
    isCompact_Icc.uniformContinuousOn_of_continuous h_inv_j.continuous.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  let M : ℝ := max L 0
  have hM_nonneg : 0 ≤ M := le_max_right L 0
  have hM_pos : 0 < M + 1 := by linarith
  let δ : ℝ := min 1 (δ₀ / (M + 1))
  refine ⟨δ, lt_min zero_lt_one (div_pos hδ₀_pos hM_pos), fun φ hφ_dist ↦ ?_⟩
  rw [LipBcf.dist_eq] at hφ_dist
  have hφ_lt_one : ‖φ.1 - φ₀.1‖ < 1 := lt_of_lt_of_le hφ_dist (min_le_left _ _)
  have hφ_lt_div : ‖φ.1 - φ₀.1‖ < δ₀ / (M + 1) := lt_of_lt_of_le hφ_dist (min_le_right _ _)
  have hφ_norm : ‖φ.1‖ ≤ ‖φ₀.1‖ + 1 := by
    calc
      ‖φ.1‖ = ‖(φ.1 - φ₀.1) + φ₀.1‖ := by ring_nf
      _ ≤ ‖φ.1 - φ₀.1‖ + ‖φ₀.1‖ := norm_add_le _ _
      _ ≤ 1 + ‖φ₀.1‖ := by linarith
      _ = ‖φ₀.1‖ + 1 := by ring
  have hφ_lip : ∀ u v : ℝ, |φ u - φ v| ≤ M * |u - v| := fun u v ↦ by
    have h1 := φ.2.dist_le_mul u v
    rw [Real.dist_eq, Real.dist_eq] at h1
    have h2 : (Real.toNNReal L : ℝ) ≤ M := by
      rcases le_total L 0 with hL | hL
      · simp [Real.toNNReal_of_nonpos hL, hM_nonneg]
      · rw [Real.coe_toNNReal L hL]
        exact le_max_left L 0
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (abs_nonneg _))
  refine lt_of_le_of_lt ((BoundedContinuousFunction.dist_le (half_pos hε).le).2 fun x ↦ ?_)
    (half_lt_self hε)
  set y : ℝ := f_inv x
  have hmem_φ : φ (φ y) - g y ∈ I := by
    rw [Set.mem_Icc, abs_le.symm]
    have h1 : |φ (φ y)| ≤ ‖φ.1‖ := by
      simpa [Real.norm_eq_abs] using φ.1.norm_coe_le_norm (φ y)
    have h2 : |g y| ≤ ‖g‖ := by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y
    calc
      |φ (φ y) - g y| ≤ |φ (φ y)| + |g y| := abs_sub _ _
      _ ≤ ‖φ.1‖ + ‖g‖ := add_le_add h1 h2
      _ ≤ R := by dsimp [R]; linarith
  have hmem_φ₀ : φ₀ (φ₀ y) - g y ∈ I := by
    rw [Set.mem_Icc, abs_le.symm]
    have h1 : |φ₀ (φ₀ y)| ≤ ‖φ₀.1‖ := by
      simpa [Real.norm_eq_abs] using φ₀.1.norm_coe_le_norm (φ₀ y)
    have h2 : |g y| ≤ ‖g‖ := by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y
    calc
      |φ₀ (φ₀ y) - g y| ≤ |φ₀ (φ₀ y)| + |g y| := abs_sub _ _
      _ ≤ ‖φ₀.1‖ + ‖g‖ := add_le_add h1 h2
      _ ≤ R := by dsimp [R]; linarith
  have hdist_arg : dist (φ (φ y) - g y) (φ₀ (φ₀ y) - g y) < δ₀ := by
    rw [Real.dist_eq]
    have hrew : (φ (φ y) - g y) - (φ₀ (φ₀ y) - g y) =
        (φ (φ y) - φ (φ₀ y)) + (φ (φ₀ y) - φ₀ (φ₀ y)) := by ring
    have hdiff_y : |φ y - φ₀ y| ≤ ‖φ.1 - φ₀.1‖ := by
      simpa [Real.norm_eq_abs] using (φ.1 - φ₀.1).norm_coe_le_norm y
    have hdiff_φ₀y : |φ (φ₀ y) - φ₀ (φ₀ y)| ≤ ‖φ.1 - φ₀.1‖ := by
      simpa [Real.norm_eq_abs] using (φ.1 - φ₀.1).norm_coe_le_norm (φ₀ y)
    calc
      |(φ (φ y) - g y) - (φ₀ (φ₀ y) - g y)|
        ≤ |φ (φ y) - φ (φ₀ y)| + |φ (φ₀ y) - φ₀ (φ₀ y)| := by rw [hrew]; exact abs_add_le _ _
      _ ≤ M * |φ y - φ₀ y| + ‖φ.1 - φ₀.1‖ := add_le_add (hφ_lip (φ y) (φ₀ y)) hdiff_φ₀y
      _ ≤ M * ‖φ.1 - φ₀.1‖ + ‖φ.1 - φ₀.1‖ := by gcongr
      _ = (M + 1) * ‖φ.1 - φ₀.1‖ := by ring
      _ < (M + 1) * (δ₀ / (M + 1)) := mul_lt_mul_of_pos_left hφ_lt_div hM_pos
      _ = δ₀ := mul_div_cancel₀ δ₀ hM_pos.ne'
  exact (hδ₀ _ hmem_φ _ hmem_φ₀ hdist_arg).le

/-- The composition operator $\mathcal{G}(\psi, \phi) := \psi \circ \phi \circ f^{-1}$ mapping
$C_{b,\rho}^0(\mathbb{R}) \times C_b^{0,1}(\mathbb{R}; L)$ into $C_{b,\rho}^0(\mathbb{R})$. -/
def gOp {ρ L : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (p : ClosedBallBcf ρ × LipBcf L) : ClosedBallBcf ρ :=
  ⟨p.1.1.compContinuous ⟨fun x ↦ p.2 (f_inv x), p.2.1.continuous.comp hf_cont⟩,
    (BoundedContinuousFunction.norm_le hρ).2 fun x ↦ by
      simpa [Real.norm_eq_abs] using p.1.abs_apply_le (p.2 (f_inv x))⟩

/-- Pointwise evaluation of `gOp hρ f_inv hf_cont p` at `x : ℝ`. -/
@[simp, grind =] lemma gOp_apply {ρ L : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ)
    (hf_cont : Continuous f_inv) (p : ClosedBallBcf ρ × LipBcf L) (x : ℝ) :
    gOp hρ f_inv hf_cont p x = p.1 (p.2 (f_inv x)) :=
  rfl

/-- The composition operator
$\mathcal{G} : C_{b,\rho}^0(\mathbb{R}) \times C_b^{0,1}(\mathbb{R}; L) \to
C_{b,\rho}^0(\mathbb{R})$ is jointly continuous. -/
theorem continuous_gOp {ρ L : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv) :
    Continuous (gOp (L := L) hρ f_inv hf_cont) := by
  rw [Metric.continuous_iff]
  intro p₀ ε hε
  obtain ⟨ψ₀, φ₀⟩ := p₀
  let R : ℝ := ‖φ₀.1‖ + 1
  let I : Set ℝ := Set.Icc (-R) R
  have hunif : UniformContinuousOn ψ₀.1 I :=
    isCompact_Icc.uniformContinuousOn_of_continuous ψ₀.1.continuous.continuousOn
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.uniformContinuousOn_iff.mp hunif (ε / 2) (half_pos hε)
  let δ : ℝ := min (min 1 δ₀) (ε / 2)
  refine ⟨δ, lt_min (lt_min zero_lt_one hδ₀_pos) (half_pos hε), fun p hp_dist ↦ ?_⟩
  obtain ⟨ψ, φ⟩ := p
  have hψ_dist : ‖ψ.1 - ψ₀.1‖ < ε / 2 := by
    have h1 := (le_max_left (dist ψ ψ₀) (dist φ φ₀)).trans_lt hp_dist
    rw [ClosedBallBcf.dist_eq] at h1
    exact lt_of_lt_of_le h1 (min_le_right _ _)
  have hφ_dist : ‖φ.1 - φ₀.1‖ < min 1 δ₀ := by
    have h1 := (le_max_right (dist ψ ψ₀) (dist φ φ₀)).trans_lt hp_dist
    rw [LipBcf.dist_eq] at h1
    exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hφ_lt_one : ‖φ.1 - φ₀.1‖ < 1 := lt_of_lt_of_le hφ_dist (min_le_left _ _)
  have hφ_lt_δ₀ : ‖φ.1 - φ₀.1‖ < δ₀ := lt_of_lt_of_le hφ_dist (min_le_right _ _)
  have hφ_norm : ‖φ.1‖ ≤ ‖φ₀.1‖ + 1 := by
    calc
      ‖φ.1‖ = ‖(φ.1 - φ₀.1) + φ₀.1‖ := by ring_nf
      _ ≤ ‖φ.1 - φ₀.1‖ + ‖φ₀.1‖ := norm_add_le _ _
      _ ≤ 1 + ‖φ₀.1‖ := by linarith
      _ = ‖φ₀.1‖ + 1 := by ring
  rw [ClosedBallBcf.dist_eq]
  have hbound : ‖(gOp hρ f_inv hf_cont (ψ, φ)).1 - (gOp hρ f_inv hf_cont (ψ₀, φ₀)).1‖ ≤
      ‖ψ.1 - ψ₀.1‖ + ε / 2 := by
    refine (BoundedContinuousFunction.norm_le
      (add_nonneg (norm_nonneg _) (half_pos hε).le)).2 fun x ↦ ?_
    set y : ℝ := f_inv x
    have hmem_φ : φ y ∈ I := by
      rw [Set.mem_Icc, abs_le.symm]
      have h1 : |φ y| ≤ ‖φ.1‖ := by simpa [Real.norm_eq_abs] using φ.1.norm_coe_le_norm y
      exact h1.trans hφ_norm
    have hmem_φ₀ : φ₀ y ∈ I := by
      rw [Set.mem_Icc, abs_le.symm]
      have h1 : |φ₀ y| ≤ ‖φ₀.1‖ := by simpa [Real.norm_eq_abs] using φ₀.1.norm_coe_le_norm y
      exact h1.trans (by dsimp [R]; linarith)
    have hdist_y : dist (φ y) (φ₀ y) < δ₀ := by
      rw [Real.dist_eq]
      have h1 : |φ y - φ₀ y| ≤ ‖φ.1 - φ₀.1‖ := by
        simpa [Real.norm_eq_abs] using (φ.1 - φ₀.1).norm_coe_le_norm y
      exact lt_of_le_of_lt h1 hφ_lt_δ₀
    have hterm1 : |ψ (φ y) - ψ₀ (φ y)| ≤ ‖ψ.1 - ψ₀.1‖ := by
      simpa [Real.norm_eq_abs] using (ψ.1 - ψ₀.1).norm_coe_le_norm (φ y)
    have hterm2 : |ψ₀ (φ y) - ψ₀ (φ₀ y)| ≤ ε / 2 :=
      (hδ₀ _ hmem_φ _ hmem_φ₀ hdist_y).le
    rw [Real.norm_eq_abs]
    have hrew : ψ (φ y) - ψ₀ (φ₀ y) = (ψ (φ y) - ψ₀ (φ y)) + (ψ₀ (φ y) - ψ₀ (φ₀ y)) := by ring
    calc
      |ψ (φ y) - ψ₀ (φ₀ y)| ≤ |ψ (φ y) - ψ₀ (φ y)| + |ψ₀ (φ y) - ψ₀ (φ₀ y)| := by
        rw [hrew]; exact abs_add_le _ _
      _ ≤ ‖ψ.1 - ψ₀.1‖ + ε / 2 := add_le_add hterm1 hterm2
  linarith

/-- The right-composition operator $\mathcal{B}(\psi) := \psi \circ f^{-1}$ mapping
$C_{b,\rho}^0(\mathbb{R})$ into $C_{b,\rho}^0(\mathbb{R})$. -/
def bOp {ρ : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv)
    (ψ : ClosedBallBcf ρ) : ClosedBallBcf ρ :=
  ⟨ψ.1.compContinuous ⟨f_inv, hf_cont⟩,
    (BoundedContinuousFunction.norm_le hρ).2 fun x ↦ by
      simpa [Real.norm_eq_abs] using ψ.abs_apply_le (f_inv x)⟩

/-- Pointwise evaluation of `bOp hρ f_inv hf_cont ψ` at `x : ℝ`. -/
@[simp, grind =] lemma bOp_apply {ρ : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ)
    (hf_cont : Continuous f_inv) (ψ : ClosedBallBcf ρ) (x : ℝ) :
    bOp hρ f_inv hf_cont ψ x = ψ (f_inv x) :=
  rfl

/-- The right-composition operator
$\mathcal{B} : C_{b,\rho}^0(\mathbb{R}) \to C_{b,\rho}^0(\mathbb{R})$
is continuous (in fact $1$-Lipschitz). -/
theorem continuous_bOp {ρ : ℝ} (hρ : 0 ≤ ρ) (f_inv : ℝ → ℝ) (hf_cont : Continuous f_inv) :
    Continuous (bOp hρ f_inv hf_cont) := by
  rw [Metric.continuous_iff]
  intro ψ₀ ε hε
  refine ⟨ε, hε, fun ψ hψ_dist ↦ ?_⟩
  rw [ClosedBallBcf.dist_eq] at hψ_dist ⊢
  refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun x ↦ ?_) hψ_dist
  simpa [Real.norm_eq_abs] using (ψ.1 - ψ₀.1).norm_coe_le_norm (f_inv x)

end Papers.arxiv_2604_14244

end
