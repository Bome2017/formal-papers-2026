module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debanjan Dutta, Anish Chakrabarty, Swagatam
   Das, "Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity",
   arXiv:2608.11716, https://arxiv.org/abs/2608.11716. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Module.LinearMap.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.Topology.Instances.Real.Lemmas

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Transformer Decoder Architecture and Bilinear Preliminaries

This module formalizes Section 3 (`sec:trans`) and Appendix C (`app:prelim`) of
`arXiv:2608.11716` (*Chain-of-Thought Shows the Path to a Tree: Realizing Branching Complexity*).

## Main definitions

* `BilinProj`: degree-at-most-2 (bilinear + linear + bias) projections unifying linear, affine,
  and bilinear block maps.
* `ReLUFFN`: standard single-hidden-layer ReLU feed-forward network `W₂ ReLU(W₁ v + b₁) + b₂`.
* `uhaArgmax`: unique hard-attention index (smallest index attaining the maximum score).
* `AttentionHead`, `DecoderLayer`, `TransformerDecoder`: causal multi-layer, multi-head unique
  hard-attention Transformer decoder without layer normalization or positional encodings.
* `RealizesViaCoT`: Definition 1 (`def:algorelationbycot`), exact CoT realization of an algorithm.

## Main results

* `affine_as_linear`: Appendix C Fact 1 (`main.tex:702-714`).
* `linear_as_bilinear`: Appendix C Fact 2 (`main.tex:716-737`).
* `bilinear_stack`: Appendix C Lemma `lem:bilinearstack` (`main.tex:739-769`).
* `BilinProj.exists_homogeneous_bilinear`: every `BilinProj` is a single homogeneous bilinear map
  on `[v ‖ 1]`.
* `uhaArgmax_eq_iff`: exact characterization of unique hard-attention index selection.
-/

public section

namespace Papers.arxiv_2608_11716

/-! ### Section 1: Affine and Bilinear Preliminaries (Appendix C) -/

/-- Appendix C, Fact 1 (`main.tex:702-714`): an affine map `v ↦ W v + c` on `ℝⁿ → ℝᵐ` is
realized strictly as a linear map `W' [v ‖ c]` by concatenating `v` with the bias vector `c`. -/
theorem affine_as_linear {m n : ℕ} (W : Matrix (Fin m) (Fin n) ℝ) :
    ∃ W' : Matrix (Fin m) (Fin (n + m)) ℝ,
      ∀ (v : Fin n → ℝ) (c : Fin m → ℝ),
        W'.mulVec (Fin.append v c) = W.mulVec v + c := by
  refine ⟨Matrix.of fun i j ↦
    Fin.addCases (fun j₁ ↦ W i j₁) (fun j₂ ↦ if i = j₂ then 1 else 0) j, fun v c ↦ ?_⟩
  ext i
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply]
  rw [Fin.sum_univ_add]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp [Fin.addCases_left, Fin.append_left]
  · simp [Fin.addCases_right, Fin.append_right]

/-- Appendix C, Fact 2 (`main.tex:716-737`): any linear transformation `L : X →ₗ[ℝ] U` induces a
bilinear map `B : X × ℝ → U`, `B(v, c) = c • L(v)`, recovering `L` at `c = 1`. -/
def linearToBilin {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U] [Module ℝ U]
    (L : X →ₗ[ℝ] U) : X →ₗ[ℝ] ℝ →ₗ[ℝ] U :=
  LinearMap.mk₂ ℝ (fun v c ↦ c • L v)
    (fun v₁ v₂ c ↦ by simp [smul_add])
    (fun a v c ↦ by simp [smul_smul, mul_comm])
    (fun v c₁ c₂ ↦ by simp [add_smul])
    (fun a v c ↦ by simp [smul_smul])

@[simp]
theorem linearToBilin_apply {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U]
    [Module ℝ U] (L : X →ₗ[ℝ] U) (v : X) (c : ℝ) :
    linearToBilin L v c = c • L v := by
  rfl

/-- Appendix C, Fact 2 (`main.tex:716-737`): existential statement for a linear map `L : X →ₗ[ℝ] U`
represented as a bilinear map `B : X →ₗ[ℝ] ℝ →ₗ[ℝ] U` with `B v 1 = L v`. -/
theorem linear_as_bilinear {X U : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup U]
    [Module ℝ U] (L : X →ₗ[ℝ] U) :
    ∃ B : X →ₗ[ℝ] ℝ →ₗ[ℝ] U, ∀ v : X, B v 1 = L v :=
  ⟨linearToBilin L, fun v ↦ by simp⟩

/-- Appendix C, Lemma `lem:bilinearstack` (`main.tex:739-769`): stacking two bilinear maps
`B₁ : U × U → U'` and `B₂ : U × U → U''` yields a bilinear map `U × U → U' × U''`. -/
def bilinearStack {R U U' U'' : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]
    [AddCommMonoid U'] [Module R U'] [AddCommMonoid U''] [Module R U'']
    (B₁ : U →ₗ[R] U →ₗ[R] U') (B₂ : U →ₗ[R] U →ₗ[R] U'') :
    U →ₗ[R] U →ₗ[R] U' × U'' :=
  LinearMap.mk₂ R (fun v w ↦ (B₁ v w, B₂ v w))
    (fun v₁ v₂ w ↦ by ext <;> simp)
    (fun c v w ↦ by ext <;> simp)
    (fun v w₁ w₂ ↦ by ext <;> simp)
    (fun c v w ↦ by ext <;> simp)

@[simp]
theorem bilinearStack_apply {R U U' U'' : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]
    [AddCommMonoid U'] [Module R U'] [AddCommMonoid U''] [Module R U'']
    (B₁ : U →ₗ[R] U →ₗ[R] U') (B₂ : U →ₗ[R] U →ₗ[R] U'') (v w : U) :
    bilinearStack B₁ B₂ v w = (B₁ v w, B₂ v w) := by
  rfl

/-- Appendix C, Lemma `lem:bilinearstack` (`main.tex:739-769`): the direct-sum stacking
`v, w ↦ (B₁(v, w), B₂(v, w))` of two bilinear maps is bilinear. -/
theorem bilinear_stack {R U U' U'' : Type*} [CommSemiring R] [AddCommMonoid U] [Module R U]
    [AddCommMonoid U'] [Module R U'] [AddCommMonoid U''] [Module R U'']
    (B₁ : U →ₗ[R] U →ₗ[R] U') (B₂ : U →ₗ[R] U →ₗ[R] U'') :
    ∃ B : U →ₗ[R] U →ₗ[R] U' × U'', ∀ v w : U, B v w = (B₁ v w, B₂ v w) :=
  ⟨bilinearStack B₁ B₂, fun _ _ ↦ rfl⟩

/-! ### Section 2: Bilinear-Affine Projections and ReLU FFNs -/

/-- A degree-at-most-2 projection `v ↦ bilin v v + linear v + bias` on `ℝᵈ → ℝᵈ'`, unifying linear,
affine, and bilinear block operations as justified by Facts 1–2 and Lemma `lem:bilinearstack`. -/
@[ext]
structure BilinProj (d d' : ℕ) where
  /-- Degree-2 bilinear part. -/
  bilin : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)
  /-- Degree-1 linear part. -/
  linear : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)
  /-- Degree-0 constant bias. -/
  bias : Fin d' → ℝ

/-- Evaluate a `BilinProj` at a vector `v : Fin d → ℝ`. -/
def BilinProj.eval {d d' : ℕ} (f : BilinProj d d') (v : Fin d → ℝ) : Fin d' → ℝ :=
  f.bilin v v + f.linear v + f.bias

/-- Coordinate evaluation formula for `BilinProj.eval`. -/
theorem BilinProj.eval_eq {d d' : ℕ} (f : BilinProj d d') (v : Fin d → ℝ) :
    f.eval v = f.bilin v v + f.linear v + f.bias := by rfl

/-- The zero `BilinProj`. -/
def BilinProj.zero (d d' : ℕ) : BilinProj d d' where
  bilin := 0
  linear := 0
  bias := 0

@[simp]
theorem BilinProj.eval_zero {d d' : ℕ} (v : Fin d → ℝ) :
    (BilinProj.zero d d').eval v = 0 := by
  simp [BilinProj.eval, BilinProj.zero]

/-- Promote a linear map to a `BilinProj`. -/
def BilinProj.ofLinear {d d' : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)) : BilinProj d d' where
  bilin := 0
  linear := L
  bias := 0

@[simp]
theorem BilinProj.eval_ofLinear {d d' : ℕ} (L : (Fin d → ℝ) →ₗ[ℝ] (Fin d' → ℝ)) (v : Fin d → ℝ) :
    (BilinProj.ofLinear L).eval v = L v := by
  simp [BilinProj.eval, BilinProj.ofLinear]

/-- Promote a matrix `W` to a strictly linear `BilinProj`. -/
def BilinProj.ofMatrix {d d' : ℕ} (W : Matrix (Fin d') (Fin d) ℝ) : BilinProj d d' :=
  BilinProj.ofLinear (Matrix.mulVecLin W)

@[simp]
theorem BilinProj.eval_ofMatrix {d d' : ℕ} (W : Matrix (Fin d') (Fin d) ℝ) (v : Fin d → ℝ) :
    (BilinProj.ofMatrix W).eval v = W.mulVec v := by
  simp [BilinProj.ofMatrix]

/-- Promote an affine map `v ↦ W v + b` to a `BilinProj`. -/
def BilinProj.ofAffine {d d' : ℕ} (W : Matrix (Fin d') (Fin d) ℝ) (b : Fin d' → ℝ) :
    BilinProj d d' where
  bilin := 0
  linear := Matrix.mulVecLin W
  bias := b

@[simp]
theorem BilinProj.eval_ofAffine {d d' : ℕ} (W : Matrix (Fin d') (Fin d) ℝ) (b : Fin d' → ℝ)
    (v : Fin d → ℝ) :
    (BilinProj.ofAffine W b).eval v = W.mulVec v + b := by
  simp [BilinProj.eval, BilinProj.ofAffine]

/-- Every `BilinProj d d'` is represented by a single homogeneous bilinear map on `ℝ^{d+1}`
evaluated on `[v ‖ 1]`, certifying Section 4 and Appendix C. -/
theorem BilinProj.exists_homogeneous_bilinear {d d' : ℕ} (f : BilinProj d d') :
    ∃ B : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d' → ℝ),
      ∀ v : Fin d → ℝ, B (Fin.snoc v 1) (Fin.snoc v 1) = f.eval v := by
  let proj : (Fin (d + 1) → ℝ) →ₗ[ℝ] (Fin d → ℝ) :=
    { toFun := fun x i ↦ x i.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  let last : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x ↦ x (Fin.last d)
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  refine ⟨LinearMap.mk₂ ℝ
    (fun x y ↦ f.bilin (proj x) (proj y) + last y • f.linear (proj x) +
      (last x * last y) • f.bias)
    (fun x₁ x₂ y ↦ by
      simp only [map_add, LinearMap.add_apply, smul_add, add_mul, add_smul]
      abel)
    (fun a x y ↦ by
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, smul_add, smul_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring)
    (fun x y₁ y₂ ↦ by
      simp only [map_add, add_smul, mul_add]
      abel)
    (fun a x y ↦ by
      simp only [map_smul, smul_eq_mul, smul_add, smul_smul]
      ext i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      ring), fun v ↦ ?_⟩
  have hproj : proj (Fin.snoc v 1) = v := by
    ext i
    simp [proj]
  have hlast : last (Fin.snoc v 1) = 1 := by
    simp [last]
  simp [hproj, hlast, BilinProj.eval]

/-- Scalar ReLU activation `max 0 x`. -/
def relu (x : ℝ) : ℝ := max 0 x

/-- Coordinatewise ReLU activation on `ℝᵈ`. -/
def reluVec {d : ℕ} (v : Fin d → ℝ) : Fin d → ℝ := fun i ↦ relu (v i)

@[simp]
theorem reluVec_apply {d : ℕ} (v : Fin d → ℝ) (i : Fin d) :
    reluVec v i = relu (v i) := by
  rfl

theorem relu_of_nonneg {x : ℝ} (hx : 0 ≤ x) : relu x = x := max_eq_right hx

theorem relu_of_nonpos {x : ℝ} (hx : x ≤ 0) : relu x = 0 := max_eq_left hx

theorem relu_nonneg (x : ℝ) : 0 ≤ relu x := le_max_left 0 x

theorem relu_sub_relu_neg (x : ℝ) : relu x - relu (-x) = x := by
  unfold relu
  rcases le_total 0 x with hx | hx
  · rw [max_eq_right hx, max_eq_left (by linarith)]
    ring
  · rw [max_eq_left hx, max_eq_right (by linarith)]
    ring

/-- Integer positivity indicator via two ReLUs: `ReLU(z) - ReLU(z - 1) = 1[z > 0]`. -/
theorem relu_int_gt_zero (z : ℤ) :
    relu (z : ℝ) - relu ((z : ℝ) - 1) = if 0 < z then 1 else 0 := by
  split_ifs with hz
  · have h1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith)]
    ring
  · have h0 : (z : ℝ) ≤ 0 := by exact_mod_cast (not_lt.mp hz)
    rw [relu_of_nonpos h0, relu_of_nonpos (by linarith)]
    ring

/-- Integer zero indicator via three ReLUs:
`ReLU(z + 1) - 2 ReLU(z) + ReLU(z - 1) = 1[z = 0]`. -/
theorem relu_int_eq_zero (z : ℤ) :
    relu ((z : ℝ) + 1) - 2 * relu (z : ℝ) + relu ((z : ℝ) - 1) = if z = 0 then 1 else 0 := by
  split_ifs with hz
  · subst hz
    simp [relu]
  · rcases lt_or_gt_of_ne hz with hlt | hgt
    · have h1 : (z : ℝ) ≤ -1 := by exact_mod_cast (Int.le_sub_one_of_lt hlt)
      rw [relu_of_nonpos (by linarith), relu_of_nonpos (by linarith),
        relu_of_nonpos (by linarith)]
      ring
    · have h1 : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hgt
      rw [relu_of_nonneg (by linarith), relu_of_nonneg (by linarith),
        relu_of_nonneg (by linarith)]
      ring

/-- Integer negativity indicator via two ReLUs: `ReLU(-z) - ReLU(-z - 1) = 1[z < 0]`. -/
theorem relu_int_lt_zero (z : ℤ) :
    relu (-(z : ℝ)) - relu (-(z : ℝ) - 1) = if z < 0 then 1 else 0 := by
  have h := relu_int_gt_zero (-z)
  simp only [Int.cast_neg, Right.neg_pos_iff] at h
  exact h

/-- ReLU branch-gating identity (`eq:proprelu`, `main.tex:879`):
for `v ∈ {0, 1}` and `q ∈ {+1, -1}`, `ReLU(v + q - 1) = 1[q = +1] * v`. -/
theorem relu_branch_pos {v q : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hq : q = 1 ∨ q = -1) :
    relu (v + q - 1) = if q = 1 then v else 0 := by
  rcases hq with rfl | rfl
  · simp [relu_of_nonneg hv0]
  · simp [show (-1 : ℝ) ≠ 1 by norm_num, relu_of_nonpos (show v + -1 - 1 ≤ 0 by linarith)]

/-- ReLU branch-gating identity (`eq:proprelu`, `main.tex:879`):
for `v ∈ {0, 1}` and `q ∈ {+1, -1}`, `ReLU(v - q - 1) = 1[q = -1] * v`. -/
theorem relu_branch_neg {v q : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1) (hq : q = 1 ∨ q = -1) :
    relu (v - q - 1) = if q = -1 then v else 0 := by
  rcases hq with rfl | rfl
  · simp [show (1 : ℝ) ≠ -1 by norm_num, relu_of_nonpos (show v - 1 - 1 ≤ 0 by linarith)]
  · simp [relu_of_nonneg hv0]

@[fun_prop]
theorem continuous_relu : Continuous relu :=
  continuous_const.max continuous_id

@[fun_prop]
theorem continuous_reluVec {d : ℕ} : Continuous (reluVec (d := d)) :=
  continuous_pi fun i ↦ continuous_relu.comp (continuous_apply i)

/-- A standard single-hidden-layer ReLU feed-forward network `v ↦ W₂ ReLU(W₁ v + b₁) + b₂`. -/
@[ext]
structure ReLUFFN (dIn dHid dOut : ℕ) where
  /-- First-layer weight matrix. -/
  W1 : Matrix (Fin dHid) (Fin dIn) ℝ
  /-- First-layer bias vector. -/
  b1 : Fin dHid → ℝ
  /-- Second-layer weight matrix. -/
  W2 : Matrix (Fin dOut) (Fin dHid) ℝ
  /-- Second-layer bias vector. -/
  b2 : Fin dOut → ℝ

/-- Evaluate a `ReLUFFN` at input vector `v`. -/
def ReLUFFN.eval {dIn dHid dOut : ℕ} (net : ReLUFFN dIn dHid dOut) (v : Fin dIn → ℝ) :
    Fin dOut → ℝ :=
  net.W2.mulVec (reluVec (net.W1.mulVec v + net.b1)) + net.b2

/-- Evaluation formula for `ReLUFFN.eval`. -/
theorem ReLUFFN.eval_eq {dIn dHid dOut : ℕ} (net : ReLUFFN dIn dHid dOut) (v : Fin dIn → ℝ) :
    net.eval v = net.W2.mulVec (reluVec (net.W1.mulVec v + net.b1)) + net.b2 := by rfl

@[fun_prop]
theorem ReLUFFN.continuous_eval {dIn dHid dOut : ℕ} (net : ReLUFFN dIn dHid dOut) :
    Continuous net.eval := by
  unfold ReLUFFN.eval
  have h1 : Continuous (fun v : Fin dIn → ℝ ↦ net.W1.mulVec v) :=
    (Matrix.mulVecLin net.W1).continuous_of_finiteDimensional
  have h2 : Continuous (fun h : Fin dHid → ℝ ↦ net.W2.mulVec h) :=
    (Matrix.mulVecLin net.W2).continuous_of_finiteDimensional
  exact (h2.comp (continuous_reluVec.comp (h1.add continuous_const))).add continuous_const

/-! ### Section 3: Unique Hard-Attention Transformer Decoder & CoT Realization -/

/-- Unique hard-attention argmax: the smallest index in `Fin m` attaining the maximum score. -/
noncomputable def uhaArgmax {m : ℕ} (hm : 0 < m) (score : Fin m → ℝ) : Fin m :=
  let hneU : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  let M := Finset.univ.sup' hneU score
  have hne : (Finset.univ.filter fun i : Fin m ↦ score i = M).Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hneU score
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  (Finset.univ.filter fun i : Fin m ↦ score i = M).min' hne

/-- Complete characterization of `uhaArgmax`: `j` is selected iff `score j` is maximal and
strictly exceeds all earlier scores `score i` (`i < j`). -/
theorem uhaArgmax_eq_iff {m : ℕ} (hm : 0 < m) (score : Fin m → ℝ) (j : Fin m) :
    uhaArgmax hm score = j ↔ (∀ i, score i ≤ score j) ∧ (∀ i < j, score i < score j) := by
  unfold uhaArgmax
  set hneU : (Finset.univ : Finset (Fin m)).Nonempty :=
    Finset.univ_nonempty_iff.mpr ⟨⟨0, hm⟩⟩
  set M := Finset.univ.sup' hneU score
  set S := Finset.univ.filter fun i : Fin m ↦ score i = M
  have hne : S.Nonempty := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' hneU score
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.symm⟩⟩
  constructor
  · intro hmin
    have hj_mem : j ∈ S := hmin ▸ Finset.min'_mem S hne
    have hj_eq : score j = M := (Finset.mem_filter.mp hj_mem).2
    refine ⟨fun i ↦ ?_, fun i hij ↦ ?_⟩
    · rw [hj_eq]
      exact Finset.le_sup' score (Finset.mem_univ i)
    · have hle : score i ≤ score j := by
        rw [hj_eq]
        exact Finset.le_sup' score (Finset.mem_univ i)
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hi_mem : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq.trans hj_eq⟩
      have hge : j ≤ i := hmin ▸ Finset.min'_le S i hi_mem
      exact not_lt_of_ge hge hij
  · rintro ⟨hmax, hlt⟩
    have hj_eq : score j = M := by
      apply le_antisymm
      · exact Finset.le_sup' score (Finset.mem_univ j)
      · exact Finset.sup'_le hneU score fun i _ ↦ hmax i
    have hj_mem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj_eq⟩
    apply le_antisymm
    · exact Finset.min'_le S j hj_mem
    · apply Finset.le_min' S hne j
      intro i hi
      by_contra hnot
      have hij : i < j := lt_of_not_ge hnot
      have hi_eq : score i = M := (Finset.mem_filter.mp hi).2
      exact (hlt i hij).ne (hi_eq.trans hj_eq.symm)

/-- A single unique hard-attention head with bilinear-affine query projection `Q` and linear
key/value projection matrices `K, V`. -/
@[ext]
structure AttentionHead (d dK dV : ℕ) where
  /-- Query projection `Q : ℝᵈ → ℝ^{d_K}`. -/
  Q : BilinProj d dK
  /-- Key projection matrix `K ∈ ℝ^{d_K × d}`. -/
  K : Matrix (Fin dK) (Fin d) ℝ
  /-- Value projection matrix `V ∈ ℝ^{d_V × d}`. -/
  V : Matrix (Fin dV) (Fin d) ℝ

/-- Evaluate a unique hard-attention head on a nonempty token sequence `seq : Fin m → ℝᵈ`. -/
noncomputable def AttentionHead.eval {d dK dV m : ℕ} (head : AttentionHead d dK dV)
    (hm : 0 < m) (seq : Fin m → Fin d → ℝ) : Fin dV → ℝ :=
  let qVec := head.Q.eval (seq ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)
  let idx := uhaArgmax hm (fun i ↦ dotProduct (head.K.mulVec (seq i)) qVec)
  head.V.mulVec (seq idx)

/-- Evaluation formula for `AttentionHead.eval`. -/
theorem AttentionHead.eval_eq {d dK dV m : ℕ} (head : AttentionHead d dK dV)
    (hm : 0 < m) (seq : Fin m → Fin d → ℝ) :
    head.eval hm seq =
      head.V.mulVec
        (seq (uhaArgmax hm fun i ↦
          dotProduct (head.K.mulVec (seq i))
            (head.Q.eval (seq ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩)))) := by rfl

/-- A single causal Transformer decoder layer with `numHeads` unique hard-attention heads,
output projection `W_O`, residual connection, and two-layer ReLU FFN `(W₁, W₂)`. -/
structure DecoderLayer (d numHeads : ℕ) where
  /-- Key/query dimension per head. -/
  dK : ℕ
  /-- Value dimension per head. -/
  dV : ℕ
  /-- Hidden dimension of the position-wise FFN. -/
  dFF : ℕ
  /-- Attention heads. -/
  heads : Fin numHeads → AttentionHead d dK dV
  /-- Multi-head output projection matrix `W_O ∈ ℝ^{d × (numHeads · dV)}`. -/
  W_O : Matrix (Fin d) (Fin numHeads × Fin dV) ℝ
  /-- First FFN projection. -/
  W1 : BilinProj d dFF
  /-- Second FFN projection. -/
  W2 : BilinProj dFF d

/-- Multi-head attention output of a decoder layer on a nonempty prefix `seq`. -/
noncomputable def DecoderLayer.attnOut {d numHeads m : ℕ} (layer : DecoderLayer d numHeads)
    (hm : 0 < m) (seq : Fin m → Fin d → ℝ) : Fin d → ℝ :=
  layer.W_O.mulVec (fun p ↦ (layer.heads p.1).eval hm seq p.2)

/-- Single-layer decoder output `L(x_0, ..., x_{m-1}) = W₂ ReLU(W₁(attnOut + x_{m-1}))`. -/
noncomputable def DecoderLayer.eval {d numHeads m : ℕ} (layer : DecoderLayer d numHeads)
    (hm : 0 < m) (seq : Fin m → Fin d → ℝ) : Fin d → ℝ :=
  let last := seq ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩
  layer.W2.eval (reluVec (layer.W1.eval (layer.attnOut hm seq + last)))

/-- Evaluation formula for `DecoderLayer.eval`. -/
theorem DecoderLayer.eval_eq {d numHeads m : ℕ} (layer : DecoderLayer d numHeads)
    (hm : 0 < m) (seq : Fin m → Fin d → ℝ) :
    layer.eval hm seq =
      layer.W2.eval (reluVec (layer.W1.eval
        (layer.attnOut hm seq + seq ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩))) := by rfl

/-- Causal sequence-to-sequence pass of a single decoder layer: position `j` sees
`(seq 0, ..., seq j)`. -/
noncomputable def DecoderLayer.evalSeq {d numHeads m : ℕ} (layer : DecoderLayer d numHeads)
    (seq : Fin m → Fin d → ℝ) : Fin m → Fin d → ℝ :=
  fun j ↦ layer.eval (Nat.succ_pos j.val)
    (fun i : Fin (j.val + 1) ↦ seq ⟨i.val, Nat.lt_of_lt_of_le i.isLt j.isLt⟩)

/-- Evaluation formula for `DecoderLayer.evalSeq`. -/
theorem DecoderLayer.evalSeq_eq {d numHeads m : ℕ} (layer : DecoderLayer d numHeads)
    (seq : Fin m → Fin d → ℝ) (j : Fin m) :
    layer.evalSeq seq j = layer.eval (Nat.succ_pos j.val)
      (fun i : Fin (j.val + 1) ↦ seq ⟨i.val, Nat.lt_of_lt_of_le i.isLt j.isLt⟩) := by rfl

/-- A decoder layer with trivial attention (`W_O = 0`) and arbitrary FFN `(W₁, W₂)`. -/
def DecoderLayer.trivialAttn (d numHeads dFF : ℕ) (W1 : BilinProj d dFF) (W2 : BilinProj dFF d) :
    DecoderLayer d numHeads where
  dK := 0
  dV := 0
  dFF := dFF
  heads := fun _ ↦ ⟨BilinProj.zero d 0, 0, 0⟩
  W_O := 0
  W1 := W1
  W2 := W2

@[simp]
theorem DecoderLayer.attnOut_trivialAttn {d numHeads dFF m : ℕ} (W1 : BilinProj d dFF)
    (W2 : BilinProj dFF d) (hm : 0 < m) (seq : Fin m → Fin d → ℝ) :
    (DecoderLayer.trivialAttn d numHeads dFF W1 W2).attnOut hm seq = 0 := by
  ext i
  simp [DecoderLayer.attnOut, DecoderLayer.trivialAttn, Matrix.mulVec, dotProduct]

@[simp]
theorem DecoderLayer.eval_trivialAttn {d numHeads dFF m : ℕ} (W1 : BilinProj d dFF)
    (W2 : BilinProj dFF d) (hm : 0 < m) (seq : Fin m → Fin d → ℝ) :
    (DecoderLayer.trivialAttn d numHeads dFF W1 W2).eval hm seq =
      W2.eval (reluVec (W1.eval (seq ⟨m - 1, Nat.sub_lt hm Nat.one_pos⟩))) := by
  unfold DecoderLayer.eval
  dsimp only
  rw [DecoderLayer.attnOut_trivialAttn, zero_add]
  rfl

@[simp]
theorem DecoderLayer.evalSeq_trivialAttn {d numHeads dFF m : ℕ} (W1 : BilinProj d dFF)
    (W2 : BilinProj dFF d) (seq : Fin m → Fin d → ℝ) (j : Fin m) :
    (DecoderLayer.trivialAttn d numHeads dFF W1 W2).evalSeq seq j =
      W2.eval (reluVec (W1.eval (seq j))) := by
  simp [DecoderLayer.evalSeq]

/-- Helper for evaluating `W_O.mulVec` on a 1-head layer. -/
theorem DecoderLayer.attnOut_oneHead {d m : ℕ} (layer : DecoderLayer d 1) (hm : 0 < m)
    (seq : Fin m → Fin d → ℝ) :
    layer.attnOut hm seq =
      (Matrix.of fun i r ↦ layer.W_O i (0, r)).mulVec ((layer.heads 0).eval hm seq) := by
  ext i
  simp only [DecoderLayer.attnOut, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Fintype.sum_prod_type, Fin.sum_univ_one]

/-- Helper for evaluating `W_O.mulVec` on a 2-head layer. -/
theorem DecoderLayer.attnOut_twoHead {d m : ℕ} (layer : DecoderLayer d 2) (hm : 0 < m)
    (seq : Fin m → Fin d → ℝ) :
    layer.attnOut hm seq =
      (Matrix.of fun i r ↦ layer.W_O i (0, r)).mulVec ((layer.heads 0).eval hm seq) +
      (Matrix.of fun i r ↦ layer.W_O i (1, r)).mulVec ((layer.heads 1).eval hm seq) := by
  ext i
  simp only [DecoderLayer.attnOut, Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.add_apply,
    Fintype.sum_prod_type, Fin.sum_univ_two]

/-- A depth-`numLayers`, `numHeads`-head causal Transformer decoder of embedding dimension `d`. -/
structure TransformerDecoder (d numLayers numHeads : ℕ) where
  /-- Ordered sequence of decoder layers `L^{(1)}, ..., L^{(ℓ)}`. -/
  layers : Fin numLayers → DecoderLayer d numHeads

/-- Apply the first `k` layers of a decoder causally to a token sequence `seq`. -/
noncomputable def TransformerDecoder.evalPrefix {d numLayers numHeads m : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) :
    ∀ k : ℕ, k ≤ numLayers → (Fin m → Fin d → ℝ) → (Fin m → Fin d → ℝ)
  | 0, _, seq => seq
  | k + 1, hk, seq =>
      (dec.layers ⟨k, hk⟩).evalSeq (dec.evalPrefix k (Nat.le_of_succ_le hk) seq)

/-- Apply all layers of a decoder causally to a token sequence `seq`. -/
noncomputable def TransformerDecoder.evalSeq {d numLayers numHeads m : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (seq : Fin m → Fin d → ℝ) :
    Fin m → Fin d → ℝ :=
  dec.evalPrefix numLayers le_rfl seq

/-- Compute the next generated token `y_t = z_{m-1}^{(ℓ)}` from a nonempty context `ctx`. -/
noncomputable def TransformerDecoder.nextToken {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (ctx : List (Fin d → ℝ))
    (h : 0 < ctx.length) : Fin d → ℝ :=
  dec.evalSeq (fun i : Fin ctx.length ↦ ctx[i.val]) ⟨ctx.length - 1, Nat.sub_lt h Nat.one_pos⟩

/-- Evaluation formula for `TransformerDecoder.nextToken`. -/
theorem TransformerDecoder.nextToken_eq {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (ctx : List (Fin d → ℝ))
    (h : 0 < ctx.length) :
    dec.nextToken ctx h =
      dec.evalSeq (fun i : Fin ctx.length ↦ ctx[i.val])
        ⟨ctx.length - 1, Nat.sub_lt h Nat.one_pos⟩ := by rfl

/-- Append one autoregressive CoT token to a context (no-op on empty context). -/
noncomputable def TransformerDecoder.cotStep {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (ctx : List (Fin d → ℝ)) :
    List (Fin d → ℝ) :=
  if h : 0 < ctx.length then ctx ++ [dec.nextToken ctx h] else ctx

/-- Full token context `[x_0, ..., x_{m-1}, y_0, ..., y_t]` after `t` CoT steps. -/
noncomputable def TransformerDecoder.cotTokens {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) : ℕ → List (Fin d → ℝ)
  | 0 => prompt ++ [y0]
  | t + 1 => dec.cotStep (dec.cotTokens prompt y0 t)

@[simp]
theorem TransformerDecoder.cotTokens_zero {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) :
    dec.cotTokens prompt y0 0 = prompt ++ [y0] := by
  rfl

@[simp]
theorem TransformerDecoder.cotTokens_length {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) (t : ℕ) :
    (dec.cotTokens prompt y0 t).length = prompt.length + t + 1 := by
  induction t with
  | zero => simp [cotTokens]
  | succ t ih =>
      have hpos : 0 < (dec.cotTokens prompt y0 t).length := by omega
      simp only [cotTokens, cotStep]
      rw [dite_eq_left hpos, List.length_append, List.length_singleton, ih]
      omega

theorem TransformerDecoder.cotTokens_pos {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) (t : ℕ) :
    0 < (dec.cotTokens prompt y0 t).length := by
  rw [cotTokens_length]
  omega

theorem TransformerDecoder.cotTokens_succ {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) (t : ℕ) :
    dec.cotTokens prompt y0 (t + 1) =
      dec.cotTokens prompt y0 t ++
        [dec.nextToken (dec.cotTokens prompt y0 t) (dec.cotTokens_pos prompt y0 t)] := by
  simp only [cotTokens, cotStep, dite_eq_left (dec.cotTokens_pos prompt y0 t)]

/-- The `t`-th generated CoT token `y_t` (with `y_0` the initial token). -/
noncomputable def TransformerDecoder.cotOutput {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) (t : ℕ) : Fin d → ℝ :=
  (dec.cotTokens prompt y0 t)[prompt.length + t]'(by rw [cotTokens_length]; omega)

@[simp]
theorem TransformerDecoder.cotOutput_zero {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) :
    dec.cotOutput prompt y0 0 = y0 := by
  unfold cotOutput
  simp [cotTokens]

theorem TransformerDecoder.cotOutput_succ {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) (t : ℕ) :
    dec.cotOutput prompt y0 (t + 1) =
      dec.nextToken (dec.cotTokens prompt y0 t) (dec.cotTokens_pos prompt y0 t) := by
  unfold cotOutput
  simp only [cotTokens_succ]
  rw [List.getElem_append_right (by rw [cotTokens_length]; omega)]
  have hidx : prompt.length + (t + 1) - (dec.cotTokens prompt y0 t).length = 0 := by
    rw [cotTokens_length]; omega
  simp only [hidx, List.getElem_singleton]

theorem TransformerDecoder.cotTokens_getElem_prompt {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) (t : ℕ) (i : ℕ) (hi : i < prompt.length) :
    (dec.cotTokens prompt y0 t)[i]'(by rw [cotTokens_length]; omega) = prompt[i] := by
  induction t with
  | zero =>
      simp only [cotTokens]
      rw [List.getElem_append_left hi]
  | succ t ih =>
      simp only [cotTokens_succ]
      rw [List.getElem_append_left (by rw [cotTokens_length]; omega)]
      exact ih

theorem TransformerDecoder.cotTokens_getElem_cot {d numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads) (prompt : List (Fin d → ℝ))
    (y0 : Fin d → ℝ) (t k : ℕ) (hk : k ≤ t) :
    (dec.cotTokens prompt y0 t)[prompt.length + k]'(by rw [cotTokens_length]; omega) =
      dec.cotOutput prompt y0 k := by
  induction t with
  | zero =>
      have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
      subst hk0
      rfl
  | succ t ih =>
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rfl
      · have hle : k ≤ t := Nat.lt_succ_iff.mp hlt
        simp only [cotTokens_succ]
        rw [List.getElem_append_left (by rw [cotTokens_length]; omega)]
        exact ih hle

/-- Unfolding `evalSeq` for a 1-layer decoder. -/
theorem TransformerDecoder.evalSeq_one {d numHeads m : ℕ}
    (dec : TransformerDecoder d 1 numHeads) (seq : Fin m → Fin d → ℝ) :
    dec.evalSeq seq = (dec.layers 0).evalSeq seq := by
  rfl

/-- Unfolding `evalSeq` for a 2-layer decoder. -/
theorem TransformerDecoder.evalSeq_two {d numHeads m : ℕ}
    (dec : TransformerDecoder d 2 numHeads) (seq : Fin m → Fin d → ℝ) :
    dec.evalSeq seq = (dec.layers 1).evalSeq ((dec.layers 0).evalSeq seq) := by
  rfl

/-- Unfolding `evalSeq` for a 3-layer decoder. -/
theorem TransformerDecoder.evalSeq_three {d numHeads m : ℕ}
    (dec : TransformerDecoder d 3 numHeads) (seq : Fin m → Fin d → ℝ) :
    dec.evalSeq seq =
      (dec.layers 2).evalSeq ((dec.layers 1).evalSeq ((dec.layers 0).evalSeq seq)) := by
  rfl

/-- Unfolding `evalSeq` for a 4-layer decoder. -/
theorem TransformerDecoder.evalSeq_four {d numHeads m : ℕ}
    (dec : TransformerDecoder d 4 numHeads) (seq : Fin m → Fin d → ℝ) :
    dec.evalSeq seq =
      (dec.layers 3).evalSeq
        ((dec.layers 2).evalSeq ((dec.layers 1).evalSeq ((dec.layers 0).evalSeq seq))) := by
  rfl

/-- Definition 1 (`def:algorelationbycot`, `main.tex:555-558`): a Transformer decoder realizes an
algorithm via chain-of-thought if for every valid input `inp` and every step `1 ≤ t ≤ T(inp)`,
the coordinate projection `proj` of generated token `y_t` equals the encoded algorithmic state
`enc (statesOf inp t)`. -/
def RealizesViaCoT {Input State : Type*} {d dS numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads)
    (valid : Input → Prop)
    (promptOf : Input → List (Fin d → ℝ))
    (initOf : Input → Fin d → ℝ)
    (stepsOf : Input → ℕ)
    (statesOf : Input → ℕ → State)
    (proj : (Fin d → ℝ) →ₗ[ℝ] (Fin dS → ℝ))
    (enc : State → Fin dS → ℝ) : Prop :=
  ∀ inp, valid inp → ∀ t, 1 ≤ t → t ≤ stepsOf inp →
    proj (dec.cotOutput (promptOf inp) (initOf inp) t) = enc (statesOf inp t)

/-- Characterization of `RealizesViaCoT`. -/
theorem realizesViaCoT_iff {Input State : Type*} {d dS numLayers numHeads : ℕ}
    (dec : TransformerDecoder d numLayers numHeads)
    (valid : Input → Prop)
    (promptOf : Input → List (Fin d → ℝ))
    (initOf : Input → Fin d → ℝ)
    (stepsOf : Input → ℕ)
    (statesOf : Input → ℕ → State)
    (proj : (Fin d → ℝ) →ₗ[ℝ] (Fin dS → ℝ))
    (enc : State → Fin dS → ℝ) :
    RealizesViaCoT dec valid promptOf initOf stepsOf statesOf proj enc ↔
      ∀ inp, valid inp → ∀ t, 1 ≤ t → t ≤ stepsOf inp →
        proj (dec.cotOutput (promptOf inp) (initOf inp) t) = enc (statesOf inp t) := by rfl

/-! ### Section 6: Linear-to-Matrix and One-Hot Vector Helpers -/

/-- Represent any linear map `(α → ℝ) →ₗ[ℝ] (Fin d' → ℝ)` as a matrix `Matrix (Fin d') α ℝ`. -/
def linToMatrix {α : Type*} [DecidableEq α] {d' : ℕ}
    (L : (α → ℝ) →ₗ[ℝ] (Fin d' → ℝ)) : Matrix (Fin d') α ℝ :=
  Matrix.of fun i j ↦ L (Pi.single j 1) i

theorem linToMatrix_mulVec {α : Type*} [Fintype α] [DecidableEq α] {d' : ℕ}
    (L : (α → ℝ) →ₗ[ℝ] (Fin d' → ℝ)) (v : α → ℝ) :
    (linToMatrix L).mulVec v = L v := by
  ext i
  have hv : v = ∑ j : α, v j • Pi.single j (1 : ℝ) := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp [linToMatrix, Matrix.mulVec, dotProduct, Finset.sum_apply, map_smul, mul_comm]

/-- Standard basis (one-hot) vector `e_i ∈ ℝ^n`. -/
def oneHot {n : ℕ} (i : Fin n) : Fin n → ℝ :=
  Pi.single i 1

theorem oneHot_apply {n : ℕ} (i j : Fin n) :
    oneHot i j = if j = i then 1 else 0 := by
  simp [oneHot, Pi.single_apply]

@[simp]
theorem oneHot_apply_self {n : ℕ} (i : Fin n) : oneHot i i = 1 := by
  simp [oneHot]

theorem oneHot_apply_ne {n : ℕ} {i j : Fin n} (h : j ≠ i) : oneHot i j = 0 := by
  simp [oneHot, h]

theorem oneHot_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ oneHot i j := by
  rw [oneHot_apply]
  split_ifs <;> norm_num

theorem sum_oneHot {n : ℕ} (i : Fin n) : (∑ j : Fin n, oneHot i j) = 1 := by
  simp [oneHot, Pi.single_apply]

theorem dotProduct_oneHot_left {n : ℕ} (i : Fin n) (v : Fin n → ℝ) :
    dotProduct (oneHot i) v = v i := by
  simp [dotProduct, oneHot, Pi.single_apply]

theorem dotProduct_oneHot_right {n : ℕ} (v : Fin n → ℝ) (i : Fin n) :
    dotProduct v (oneHot i) = v i := by
  simp [dotProduct, oneHot, Pi.single_apply]

/-- Optional one-hot vector: `e_i` for `some i`, and `0` for `none`. -/
def optOneHot {n : ℕ} : Option (Fin n) → (Fin n → ℝ)
  | some i => oneHot i
  | none => 0

@[simp]
theorem optOneHot_some {n : ℕ} (i : Fin n) : optOneHot (some i) = oneHot i := by rfl

@[simp]
theorem optOneHot_none {n : ℕ} : optOneHot (none : Option (Fin n)) = 0 := by rfl

theorem optOneHot_nonneg {n : ℕ} (o : Option (Fin n)) (j : Fin n) : 0 ≤ optOneHot o j := by
  cases o with
  | none => simp
  | some i => exact oneHot_nonneg i j

theorem sum_optOneHot {n : ℕ} (o : Option (Fin n)) :
    (∑ j : Fin n, optOneHot o j) = if o.isSome then 1 else 0 := by
  cases o with
  | none => simp
  | some i => simp [sum_oneHot]

theorem reluVec_of_nonneg {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 ≤ v i) :
    reluVec v = v := by
  ext i
  exact relu_of_nonneg (hv i)

theorem reluVec_neg_of_nonneg {d : ℕ} {v : Fin d → ℝ} (hv : ∀ i, 0 ≤ v i) :
    reluVec (-v) = 0 := by
  ext i
  exact relu_of_nonpos (neg_nonpos.mpr (hv i))

theorem reluVec_oneHot_sub_oneHot {n : ℕ} {i j : Fin n} (hne : i ≠ j) :
    reluVec (oneHot i - oneHot j) = oneHot i := by
  ext k
  simp only [reluVec_apply, Pi.sub_apply, oneHot_apply]
  by_cases hki : k = i
  · subst hki
    simp [hne, relu_of_nonneg]
  · by_cases hkj : k = j
    · subst hkj
      simp [hki, relu_of_nonpos]
    · simp [hki, hkj, relu_of_nonpos]

theorem reluVec_optOneHot_sub_oneHot {n : ℕ} {o : Option (Fin n)} {j : Fin n}
    (hne : o ≠ some j) :
    reluVec (optOneHot o - oneHot j) = optOneHot o := by
  cases o with
  | none =>
      ext k
      simp only [optOneHot_none, Pi.zero_apply, zero_sub, reluVec_apply]
      exact relu_of_nonpos (neg_nonpos.mpr (oneHot_nonneg j k))
  | some i =>
      have hij : i ≠ j := fun h ↦ hne (congrArg some h)
      exact reluVec_oneHot_sub_oneHot hij

end Papers.arxiv_2608_11716
