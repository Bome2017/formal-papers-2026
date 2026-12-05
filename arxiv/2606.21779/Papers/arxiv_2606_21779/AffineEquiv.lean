module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Victor Duarte Melo, "FrogBard-512: Design
   and Experimental Evaluation of a Four-Voice Permutation-Based Hash Function",
   arXiv:2606.21779, https://arxiv.org/abs/2606.21779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.BooleanAnalysis.Degree
public import CslibFrontier.Foundations.BooleanAnalysis.Fourier
public import CslibFrontier.Foundations.BooleanAnalysis.Mobius
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2606_21779.Defs
import Mathlib.Algebra.CharP.Two
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Affine-Equivalence Invariance of Cryptographic S-Box Metrics and Nyberg's Theorem

This module proves the general Boolean-function and finite-field theorems underlying Section 3.3
of Victor Duarte Melo, *FrogBard-512: Design and Experimental Evaluation of a Four-Voice
Permutation-Based Hash Function* (`arXiv:2606.21779`, `main.tex:200-209`):

> "Because the input and output maps are affine bijections, each CroackBox is affine-equivalent to
> the AES S-box. Bijectivity, differential uniformity 4, nonlinearity, and algebraic degree are
> therefore preserved under the transformation [Nyberg 1994]."

## Main definitions

* `Papers.arxiv_2606_21779.Vec2`: the `n`-dimensional vector space `Fin n → ZMod 2`.
* `bitStringEquivVec2`, `byteEquivVec2`: canonical equivalences between `Cslib.BitString`,
  `BitVec 8`, and `Vec2`.
* `diffCount`, `diffUniformity`: differential spectrum counts and differential uniformity `δ(F)`.
* `dot2`, `walshTransform`, `maxWalshAbs`, `boolNonlinearity`, `nonlinearity`: Walsh–Hadamard
  transform and vectorial nonlinearity (minimum Hamming distance of nonzero components to affine
  Boolean functions).
* `componentDeg`, `algDegree`: algebraic degree of a vectorial Boolean function over `GF(2)`,
  built directly on `Cslib.BitString.totalDegree` and `Cslib.BitString.subsetMobius`.
* `invMap`: finite-field inversion `x ↦ x⁻¹` (with `0 ↦ 0`) transported to `Vec2 n`.

## Main results

* `bijective_affineEquiv_iff`: affine equivalence preserves bijectivity.
* `diffUniformity_affineEquiv`: affine equivalence preserves differential uniformity.
* `two_mul_nonlinearity_add_maxWalshAbs`: exact Walsh–Hadamard characterization of nonlinearity.
* `walshTransform_eq_fourierCoeff`: bridge to `Cslib.BitString.fourierCoeff`.
* `nonlinearity_affineEquiv`: affine equivalence preserves nonlinearity.
* `algDegree_affineEquiv`: affine equivalence preserves algebraic degree.
* `algDegree_le_pred_of_bijective`: every bijection on `𝔽₂ⁿ` (`n ≥ 2`) has algebraic degree
  at most `n - 1`.
* `diffUniformity_invMap_le_four`, `diffUniformity_invMap_eq_four`: Nyberg's theorem (1994)
  that inversion in any finite field of characteristic 2 has differential uniformity at most 4,
  and exactly 4 whenever `𝔽₄` embeds in the field (in particular `𝔽_{2⁸}`).
-/

public section

namespace Papers.arxiv_2606_21779

open Cslib

/-! ### Binary vector spaces `𝔽₂ⁿ` and bridges to `BitString` / `Byte` -/

/-- The `n`-dimensional vector space `𝔽₂ⁿ = Fin n → ZMod 2`. -/
public abbrev Vec2 (n : ℕ) := Fin n → ZMod 2

private lemma zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

private lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := rfl

private lemma card_filter_add_card_filter_not {α : Type*} (s : Finset α) (p : α → Prop)
    [DecidablePred p] :
    (s.filter p).card + (s.filter fun x ↦ ¬ p x).card = s.card := by
  classical
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not s s p)]
  congr 1
  ext x
  by_cases h : p x <;> simp [h]

/-- Equivalence identifying `Cslib.BitString n` (`Fin n → Bool`) with `Vec2 n`. -/
@[expose] def bitStringEquivVec2 (n : ℕ) : BitString n ≃ Vec2 n where
  toFun x i := BitString.bitVal (ZMod 2) (x i)
  invFun v i := decide (v i = 1)
  left_inv x := by
    funext i
    cases h : x i <;> simp [h, BitString.bitVal]
  right_inv v := by
    funext i
    rcases zmod2_eq_zero_or_one (v i) with hi | hi <;> simp [hi, BitString.bitVal]

/-- Coordinate evaluation of `bitStringEquivVec2`. -/
theorem bitStringEquivVec2_apply {n : ℕ} (x : BitString n) (i : Fin n) :
    bitStringEquivVec2 n x i = BitString.bitVal (ZMod 2) (x i) := rfl

/-- Equivalence identifying a `Byte` (`BitVec 8`) with `Vec2 8`. -/
@[expose] def byteEquivVec2 : Byte ≃ Vec2 8 :=
  BitString.equivBitVec.symm.trans (bitStringEquivVec2 8)

/-- Coordinate evaluation of `byteEquivVec2`. -/
theorem byteEquivVec2_apply (x : Byte) (i : Fin 8) :
    byteEquivVec2 x i = BitString.bitVal (ZMod 2) (x.getLsbD i.val) := by
  simp [byteEquivVec2, bitStringEquivVec2, BitVec.getLsbD_eq_getElem]

@[simp]
theorem byteEquivVec2_xor (x y : Byte) :
    byteEquivVec2 (x ^^^ y) = byteEquivVec2 x + byteEquivVec2 y := by
  funext i
  simp only [byteEquivVec2, Equiv.trans_apply, BitString.equivBitVec_symm_apply,
    bitStringEquivVec2, Equiv.coe_fn_mk, Pi.add_apply, BitVec.getElem_xor]
  cases x[i.val] <;> cases y[i.val] <;> decide

@[simp]
theorem byteEquivVec2_zero : byteEquivVec2 (0#8 : Byte) = 0 := by
  funext i
  simp [byteEquivVec2, bitStringEquivVec2, BitString.bitVal]

private theorem vec2_add_self {n : ℕ} (x : Vec2 n) : x + x = 0 := by
  funext i
  rcases zmod2_eq_zero_or_one (x i) with hi | hi <;> simp [hi, zmod2_one_add_one]

/-- Standard `𝔽₂`-dot product `u · v = ∑ i, u_i * v_i` on `Vec2 n`. -/
@[expose] def dot2 {n : ℕ} (u v : Vec2 n) : ZMod 2 :=
  ∑ i : Fin n, u i * v i

/-- Sum expansion of `dot2`. -/
theorem dot2_eq_sum {n : ℕ} (u v : Vec2 n) : dot2 u v = ∑ i : Fin n, u i * v i := rfl

theorem dot2_comm {n : ℕ} (u v : Vec2 n) : dot2 u v = dot2 v u := by
  simp only [dot2, mul_comm]

theorem dot2_add_left {n : ℕ} (u₁ u₂ v : Vec2 n) :
    dot2 (u₁ + u₂) v = dot2 u₁ v + dot2 u₂ v := by
  simp only [dot2, Pi.add_apply, add_mul, Finset.sum_add_distrib]

theorem dot2_add_right {n : ℕ} (u v₁ v₂ : Vec2 n) :
    dot2 u (v₁ + v₂) = dot2 u v₁ + dot2 u v₂ := by
  simp only [dot2, Pi.add_apply, mul_add, Finset.sum_add_distrib]

theorem dot2_zero_left {n : ℕ} (v : Vec2 n) : dot2 0 v = 0 := by
  simp [dot2]

theorem dot2_zero_right {n : ℕ} (u : Vec2 n) : dot2 u 0 = 0 := by
  simp [dot2]

theorem dot2_single_left {n : ℕ} (i : Fin n) (v : Vec2 n) :
    dot2 (Pi.single i (1 : ZMod 2)) v = v i := by
  simp [dot2, Pi.single_apply]

private theorem dot2_single_right {n : ℕ} (u : Vec2 n) (i : Fin n) :
    dot2 u (Pi.single i (1 : ZMod 2)) = u i := by
  rw [dot2_comm, dot2_single_left]

private theorem eq_of_dot2_eq {n : ℕ} {u₁ u₂ : Vec2 n} (h : ∀ v, dot2 u₁ v = dot2 u₂ v) :
    u₁ = u₂ := by
  funext i
  simpa only [dot2_single_right] using h (Pi.single i (1 : ZMod 2))

/-- The transpose (adjoint with respect to `dot2`) of an `𝔽₂`-linear map on `Vec2 n`. -/
def linAdj {n : ℕ} (L : Vec2 n →ₗ[ZMod 2] Vec2 n) : Vec2 n →ₗ[ZMod 2] Vec2 n where
  toFun u i := dot2 u (L (Pi.single i 1))
  map_add' u₁ u₂ := by
    funext i
    simp [dot2_add_left]
  map_smul' c u := by
    funext i
    rcases zmod2_eq_zero_or_one c with rfl | rfl
    · simp [dot2_zero_left]
    · simp

theorem dot2_linAdj {n : ℕ} (L : Vec2 n →ₗ[ZMod 2] Vec2 n) (u v : Vec2 n) :
    dot2 (linAdj L u) v = dot2 u (L v) := by
  have hv : v = ∑ i : Fin n, v i • Pi.single i (1 : ZMod 2) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [dot2, Finset.sum_apply, linAdj, LinearMap.coe_mk, AddHom.coe_mk, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- The transpose of an `𝔽₂`-linear equivalence on `Vec2 n` is a linear equivalence. -/
def linAdjEquiv {n : ℕ} (L : Vec2 n ≃ₗ[ZMod 2] Vec2 n) : Vec2 n ≃ₗ[ZMod 2] Vec2 n :=
  LinearEquiv.ofLinearMap (linAdj L.toLinearMap) (linAdj L.symm.toLinearMap)
    (LinearMap.ext fun u ↦ eq_of_dot2_eq fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, dot2_linAdj]
      change dot2 u (L.symm (L v)) = dot2 u v
      simp)
    (LinearMap.ext fun u ↦ eq_of_dot2_eq fun v ↦ by
      simp only [LinearMap.comp_apply, LinearMap.id_apply, dot2_linAdj]
      change dot2 u (L (L.symm v)) = dot2 u v
      simp)

theorem dot2_linAdjEquiv {n : ℕ} (L : Vec2 n ≃ₗ[ZMod 2] Vec2 n) (u v : Vec2 n) :
    dot2 (linAdjEquiv L u) v = dot2 u (L v) :=
  dot2_linAdj L.toLinearMap u v

private theorem affineEquiv_map_add {n : ℕ}
    (A : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (x a : Vec2 n) :
    A (x + a) = A x + A.linear a := by
  have h := A.map_vadd x a
  simp only [vadd_eq_add] at h
  rw [add_comm x a, h, add_comm]

private theorem affineEquiv_add_eq_linear {n : ℕ}
    (A : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (y₁ y₂ : Vec2 n) :
    A y₁ + A y₂ = A.linear (y₁ + y₂) := by
  have h : y₁ = y₂ + (y₁ + y₂) := by
    rw [add_comm y₁ y₂, ← add_assoc, vec2_add_self, zero_add]
  conv_lhs => rw [h]
  rw [affineEquiv_map_add, add_comm (A y₂) _, add_assoc, vec2_add_self, add_zero]

private theorem affineEquiv_eq_linear_add {n : ℕ}
    (A : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (x : Vec2 n) :
    A x = A.linear x + A 0 := by
  have h := affineEquiv_map_add A 0 x
  rw [zero_add, add_comm] at h
  exact h

/-! ### 1. Bijectivity invariance (`main.tex:208`) -/

/-- Affine equivalence preserves bijectivity of vectorial Boolean functions (`main.tex:208`). -/
theorem bijective_affineEquiv_iff {n : ℕ}
    (A_in A_out : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (F : Vec2 n → Vec2 n) :
    Function.Bijective (A_out ∘ F ∘ A_in) ↔ Function.Bijective F := by
  constructor
  · intro h
    have h1 : Function.Bijective (A_out.symm ∘ (A_out ∘ F ∘ A_in) ∘ A_in.symm) :=
      A_out.symm.bijective.comp (h.comp A_in.symm.bijective)
    have hfun : (A_out.symm ∘ (A_out ∘ F ∘ A_in) ∘ A_in.symm) = F := by
      funext x
      simp
    rwa [hfun] at h1
  · intro h
    exact A_out.bijective.comp (h.comp A_in.bijective)

/-! ### 2. Differential uniformity and affine invariance (`main.tex:208`) -/

/-- The finite set of nonzero vectors in `𝔽₂ⁿ`. -/
@[expose] def nonzeroVec2 (n : ℕ) : Finset (Vec2 n) :=
  Finset.univ.filter fun a : Vec2 n ↦ a ≠ 0

theorem mem_nonzeroVec2 {n : ℕ} {a : Vec2 n} : a ∈ nonzeroVec2 n ↔ a ≠ 0 := by
  simp [nonzeroVec2]

theorem nonempty_nonzeroVec2 {n : ℕ} (hn : 0 < n) : (nonzeroVec2 n).Nonempty := by
  refine ⟨Pi.single ⟨0, hn⟩ 1, mem_nonzeroVec2.mpr ?_⟩
  intro h
  have := congrFun h ⟨0, hn⟩
  simp at this

/-- Differential count `δ_F(a, b) = |{x ∈ 𝔽₂ⁿ : F(x + a) + F(x) = b}|`. -/
@[expose] def diffCount {n : ℕ} (F : Vec2 n → Vec2 n) (a b : Vec2 n) : ℕ :=
  (Finset.univ.filter fun x : Vec2 n ↦ F (x + a) + F x = b).card

/-- Differential uniformity `δ(F) = max_{a ≠ 0, b} δ_F(a, b)` of a vectorial Boolean function. -/
@[expose] def diffUniformity {n : ℕ} (F : Vec2 n → Vec2 n) : ℕ :=
  (nonzeroVec2 n).sup fun a ↦ Finset.univ.sup fun b ↦ diffCount F a b

theorem diffCount_le_diffUniformity {n : ℕ} (F : Vec2 n → Vec2 n)
    {a : Vec2 n} (ha : a ≠ 0) (b : Vec2 n) :
    diffCount F a b ≤ diffUniformity F := by
  refine le_trans ?_ (Finset.le_sup (f := fun a' : Vec2 n ↦ Finset.univ.sup (diffCount F a'))
    (mem_nonzeroVec2.mpr ha))
  exact Finset.le_sup (f := diffCount F a) (Finset.mem_univ b)

theorem diffUniformity_le_iff {n : ℕ} (F : Vec2 n → Vec2 n) (k : ℕ) :
    diffUniformity F ≤ k ↔ ∀ a ≠ 0, ∀ b, diffCount F a b ≤ k := by
  simp only [diffUniformity, Finset.sup_le_iff, mem_nonzeroVec2, Finset.mem_univ, true_implies]

/-- Exact differential count transformation under affine equivalence. -/
theorem diffCount_affineEquiv {n : ℕ}
    (A_in A_out : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (F : Vec2 n → Vec2 n)
    (a b : Vec2 n) :
    diffCount (A_out ∘ F ∘ A_in) a b = diffCount F (A_in.linear a) (A_out.linear.symm b) := by
  unfold diffCount
  refine Finset.card_bij (fun x _ ↦ A_in x) ?_ ?_ ?_
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply] at hx ⊢
    rw [affineEquiv_map_add, affineEquiv_add_eq_linear] at hx
    have h := congrArg A_out.linear.symm hx
    simpa only [LinearEquiv.symm_apply_apply] using h
  · intro x₁ _ x₂ _ h
    exact A_in.injective h
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    refine ⟨A_in.symm y, ?_, A_in.apply_symm_apply y⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
    rw [affineEquiv_map_add, A_in.apply_symm_apply, affineEquiv_add_eq_linear, hy,
      LinearEquiv.apply_symm_apply]

/-- Affine equivalence preserves differential uniformity (`main.tex:208`). -/
theorem diffUniformity_affineEquiv {n : ℕ}
    (A_in A_out : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (F : Vec2 n → Vec2 n) :
    diffUniformity (A_out ∘ F ∘ A_in) = diffUniformity F := by
  apply le_antisymm
  · rw [diffUniformity_le_iff]
    intro a ha b
    rw [diffCount_affineEquiv]
    have ha' : A_in.linear a ≠ 0 := by
      intro h0
      exact ha (A_in.linear.injective (by simpa only [map_zero] using h0))
    exact diffCount_le_diffUniformity F ha' (A_out.linear.symm b)
  · rw [diffUniformity_le_iff]
    intro a ha b
    have ha' : A_in.linear.symm a ≠ 0 := by
      intro h0
      exact ha (A_in.linear.symm.injective (by simpa only [map_zero] using h0))
    have h := diffCount_le_diffUniformity (A_out ∘ F ∘ A_in) ha' (A_out.linear b)
    simpa only [diffCount_affineEquiv, LinearEquiv.apply_symm_apply,
      LinearEquiv.symm_apply_apply] using h

/-! ### 3. Walsh–Hadamard transform, nonlinearity, and affine invariance (`main.tex:208`) -/

/-- Walsh–Hadamard transform `W_F(a, b) = ∑_{x ∈ 𝔽₂ⁿ} (-1)^{b · F(x) + a · x}` in `ℤ`. -/
@[expose] def walshTransform {n : ℕ} (F : Vec2 n → Vec2 n) (a b : Vec2 n) : ℤ :=
  ∑ x : Vec2 n, if dot2 b (F x) + dot2 a x = 0 then (1 : ℤ) else -1

/-- Sum expansion of `walshTransform`. -/
theorem walshTransform_eq_sum {n : ℕ} (F : Vec2 n → Vec2 n) (a b : Vec2 n) :
    walshTransform F a b =
      ∑ x : Vec2 n, if dot2 b (F x) + dot2 a x = 0 then (1 : ℤ) else -1 := rfl

/-- Maximum absolute Walsh coefficient `max_{a, b ≠ 0} |W_F(a, b)|`. -/
@[expose] def maxWalshAbs {n : ℕ} (F : Vec2 n → Vec2 n) : ℕ :=
  (nonzeroVec2 n).sup fun b ↦ Finset.univ.sup fun a ↦ (walshTransform F a b).natAbs

/-- Upper-bound characterization of `maxWalshAbs`. -/
theorem maxWalshAbs_le_iff {n : ℕ} (F : Vec2 n → Vec2 n) (k : ℕ) :
    maxWalshAbs F ≤ k ↔ ∀ b ≠ 0, ∀ a, (walshTransform F a b).natAbs ≤ k := by
  simp only [maxWalshAbs, Finset.sup_le_iff, mem_nonzeroVec2, Finset.mem_univ, true_implies]

/-- Every Walsh coefficient with `b ≠ 0` is bounded in magnitude by `maxWalshAbs F`. -/
theorem walshTransform_natAbs_le_maxWalshAbs {n : ℕ} (F : Vec2 n → Vec2 n)
    (a : Vec2 n) {b : Vec2 n} (hb : b ≠ 0) :
    (walshTransform F a b).natAbs ≤ maxWalshAbs F := by
  refine le_trans ?_
    (Finset.le_sup (f := fun b' : Vec2 n ↦ Finset.univ.sup fun a' ↦ (walshTransform F a' b').natAbs)
      (mem_nonzeroVec2.mpr hb))
  exact Finset.le_sup (f := fun a' : Vec2 n ↦ (walshTransform F a' b).natAbs) (Finset.mem_univ a)

/-- Nonlinearity of a scalar Boolean function `f : 𝔽₂ⁿ → 𝔽₂`: minimum Hamming distance to all
affine Boolean functions `x ↦ a · x + c`. -/
@[expose] def boolNonlinearity {n : ℕ} (f : Vec2 n → ZMod 2) : ℕ :=
  (Finset.univ : Finset (Vec2 n × ZMod 2)).inf' Finset.univ_nonempty fun p ↦
    hammingDist f (fun x ↦ dot2 p.1 x + p.2)

/-- Nonlinearity of a vectorial Boolean function `F : 𝔽₂ⁿ → 𝔽₂ⁿ`: minimum nonlinearity over all
nonzero component functions `x ↦ b · F(x)` (`b ≠ 0`). -/
def nonlinearity {n : ℕ} (F : Vec2 n → Vec2 n) : ℕ :=
  if hn : 0 < n then
    (nonzeroVec2 n).inf' (nonempty_nonzeroVec2 hn) fun b ↦
      boolNonlinearity (fun x ↦ dot2 b (F x))
  else 0

private lemma card_vec2 (n : ℕ) : Fintype.card (Vec2 n) = 2 ^ n := by
  simp

private theorem walsh_eq_sub_two_hammingDist {n : ℕ} (f : Vec2 n → ZMod 2) (a : Vec2 n) :
    (∑ x : Vec2 n, if f x + dot2 a x = 0 then (1 : ℤ) else -1) =
      ((2 ^ n : ℕ) : ℤ) - 2 * (hammingDist f (fun x ↦ dot2 a x + 0) : ℤ) := by
  have hpart :
      (∑ x : Vec2 n, if f x + dot2 a x = 0 then (1 : ℤ) else -1) =
        ((Finset.univ.filter fun x : Vec2 n ↦ f x + dot2 a x = 0).card : ℤ) -
          ((Finset.univ.filter fun x : Vec2 n ↦ f x + dot2 a x ≠ 0).card : ℤ) := by
    rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
      mul_one, mul_neg_one, sub_eq_add_neg]
  have hsum :
      (Finset.univ.filter fun x : Vec2 n ↦ f x + dot2 a x = 0).card +
        (Finset.univ.filter fun x : Vec2 n ↦ f x + dot2 a x ≠ 0).card = 2 ^ n := by
    rw [card_filter_add_card_filter_not, Finset.card_univ, card_vec2]
  have hhd :
      hammingDist f (fun x ↦ dot2 a x + 0) =
        (Finset.univ.filter fun x : Vec2 n ↦ f x + dot2 a x ≠ 0).card := by
    unfold hammingDist
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, add_zero]
    rcases zmod2_eq_zero_or_one (f x) with hfx | hfx <;>
      rcases zmod2_eq_zero_or_one (dot2 a x) with hax | hax <;>
      simp [hfx, hax, zmod2_one_add_one]
  rw [hpart, hhd]
  omega

private theorem hammingDist_add_one {n : ℕ} (f : Vec2 n → ZMod 2) (a : Vec2 n) :
    hammingDist f (fun x ↦ dot2 a x + 0) + hammingDist f (fun x ↦ dot2 a x + 1) = 2 ^ n := by
  have h0 : hammingDist f (fun x ↦ dot2 a x + 0) =
      (Finset.univ.filter fun x : Vec2 n ↦ f x ≠ dot2 a x).card := by
    simp [hammingDist]
  have h1 : hammingDist f (fun x ↦ dot2 a x + 1) =
      (Finset.univ.filter fun x : Vec2 n ↦ ¬ (f x ≠ dot2 a x)).card := by
    unfold hammingDist
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, not_not]
    rcases zmod2_eq_zero_or_one (f x) with hfx | hfx <;>
      rcases zmod2_eq_zero_or_one (dot2 a x) with hax | hax <;>
      simp [hfx, hax, zmod2_one_add_one]
  rw [h0, h1, card_filter_add_card_filter_not, Finset.card_univ, card_vec2]

private theorem two_mul_min_hammingDist_add_abs_walsh {n : ℕ} (f : Vec2 n → ZMod 2) (a : Vec2 n) :
    2 * min (hammingDist f (fun x ↦ dot2 a x + 0)) (hammingDist f (fun x ↦ dot2 a x + 1)) +
        (∑ x : Vec2 n, if f x + dot2 a x = 0 then (1 : ℤ) else -1).natAbs =
      2 ^ n := by
  have h1 := walsh_eq_sub_two_hammingDist f a
  have h2 := hammingDist_add_one f a
  set d₀ := hammingDist f (fun x ↦ dot2 a x + 0)
  set d₁ := hammingDist f (fun x ↦ dot2 a x + 1)
  set w : ℤ := ∑ x : Vec2 n, if f x + dot2 a x = 0 then (1 : ℤ) else -1
  rcases le_or_gt d₀ d₁ with hle | hgt
  · rw [min_eq_left hle]
    have hw_nonneg : 0 ≤ w := by omega
    have hnat : (w.natAbs : ℤ) = w := Int.natAbs_of_nonneg hw_nonneg
    omega
  · rw [min_eq_right (le_of_lt hgt)]
    have hw_neg : w ≤ 0 := by omega
    have hnat : (w.natAbs : ℤ) = -w := Int.ofNat_natAbs_of_nonpos hw_neg
    omega

/-- Exact Walsh–Hadamard relation for scalar Boolean nonlinearity:
`2 * boolNonlinearity f + max_a |W_f(a)| = 2^n`. -/
theorem two_mul_boolNonlinearity_add_sup_walsh {n : ℕ} (f : Vec2 n → ZMod 2) :
    2 * boolNonlinearity f +
        (Finset.univ.sup fun a : Vec2 n ↦
          (∑ x : Vec2 n, if f x + dot2 a x = 0 then (1 : ℤ) else -1).natAbs) =
      2 ^ n := by
  set W : Vec2 n → ℕ := fun a ↦
    (∑ x : Vec2 n, if f x + dot2 a x = 0 then (1 : ℤ) else -1).natAbs
  have hpoint : ∀ a : Vec2 n, 2 * boolNonlinearity f + W a ≤ 2 ^ n := by
    intro a
    have hle0 : boolNonlinearity f ≤ hammingDist f (fun x ↦ dot2 a x + 0) :=
      Finset.inf'_le _ (Finset.mem_univ (a, 0))
    have hle1 : boolNonlinearity f ≤ hammingDist f (fun x ↦ dot2 a x + 1) :=
      Finset.inf'_le _ (Finset.mem_univ (a, 1))
    have hleMin : boolNonlinearity f ≤
        min (hammingDist f (fun x ↦ dot2 a x + 0)) (hammingDist f (fun x ↦ dot2 a x + 1)) :=
      le_min hle0 hle1
    have hmin : 2 * min (hammingDist f (fun x ↦ dot2 a x + 0))
        (hammingDist f (fun x ↦ dot2 a x + 1)) + W a = 2 ^ n :=
      two_mul_min_hammingDist_add_abs_walsh f a
    omega
  have hle : 2 * boolNonlinearity f + Finset.univ.sup W ≤ 2 ^ n := by
    have hsup : Finset.univ.sup W ≤ 2 ^ n - 2 * boolNonlinearity f := by
      rw [Finset.sup_le_iff]
      intro a _
      have := hpoint a
      omega
    have h0 := hpoint 0
    omega
  obtain ⟨⟨a₀, c₀⟩, _, hminEq⟩ :=
    Finset.exists_mem_eq_inf' Finset.univ_nonempty
      (fun p : Vec2 n × ZMod 2 ↦ hammingDist f (fun x ↦ dot2 p.1 x + p.2))
  have hwa : W a₀ ≤ Finset.univ.sup W := Finset.le_sup (f := W) (Finset.mem_univ a₀)
  have h01 : min (hammingDist f (fun x ↦ dot2 a₀ x + 0))
      (hammingDist f (fun x ↦ dot2 a₀ x + 1)) = boolNonlinearity f := by
    apply le_antisymm
    · rw [boolNonlinearity, hminEq]
      rcases zmod2_eq_zero_or_one c₀ with rfl | rfl
      · exact min_le_left _ _
      · exact min_le_right _ _
    · exact le_min (Finset.inf'_le _ (Finset.mem_univ (a₀, 0)))
        (Finset.inf'_le _ (Finset.mem_univ (a₀, 1)))
  have htight : 2 * min (hammingDist f (fun x ↦ dot2 a₀ x + 0))
      (hammingDist f (fun x ↦ dot2 a₀ x + 1)) + W a₀ = 2 ^ n :=
    two_mul_min_hammingDist_add_abs_walsh f a₀
  rw [h01] at htight
  omega

/-- Exact Walsh–Hadamard relation for vectorial Boolean nonlinearity (`0 < n`):
`2 * nonlinearity F + maxWalshAbs F = 2^n`. -/
theorem two_mul_nonlinearity_add_maxWalshAbs {n : ℕ} (hn : 0 < n) (F : Vec2 n → Vec2 n) :
    2 * nonlinearity F + maxWalshAbs F = 2 ^ n := by
  have hne := nonempty_nonzeroVec2 hn
  have hnl : nonlinearity F =
      (nonzeroVec2 n).inf' hne fun b ↦ boolNonlinearity (fun x ↦ dot2 b (F x)) := by
    simp [nonlinearity, hn]
  rw [hnl]
  set nl := (nonzeroVec2 n).inf' hne fun b ↦ boolNonlinearity (fun x ↦ dot2 b (F x))
  set supW : Vec2 n → ℕ := fun b ↦ Finset.univ.sup fun a : Vec2 n ↦ (walshTransform F a b).natAbs
  have hpoint : ∀ b ∈ nonzeroVec2 n, 2 * nl + supW b ≤ 2 ^ n := by
    intro b hb
    have hle : nl ≤ boolNonlinearity (fun x ↦ dot2 b (F x)) :=
      Finset.inf'_le (f := fun b' : Vec2 n ↦ boolNonlinearity (fun x ↦ dot2 b' (F x))) hb
    have hcomp := two_mul_boolNonlinearity_add_sup_walsh (fun x ↦ dot2 b (F x))
    change 2 * boolNonlinearity (fun x ↦ dot2 b (F x)) + supW b = 2 ^ n at hcomp
    omega
  have hle : 2 * nl + maxWalshAbs F ≤ 2 ^ n := by
    have hsup : maxWalshAbs F ≤ 2 ^ n - 2 * nl := by
      rw [maxWalshAbs, Finset.sup_le_iff]
      intro b hb
      have hpb := hpoint b hb
      change supW b ≤ 2 ^ n - 2 * nl
      omega
    obtain ⟨b₀, hb₀⟩ := hne
    have hpb₀ := hpoint b₀ hb₀
    omega
  obtain ⟨b₀, hb₀, hb₀eq⟩ := Finset.exists_mem_eq_inf' hne
    (fun b : Vec2 n ↦ boolNonlinearity (fun x ↦ dot2 b (F x)))
  have hcomp := two_mul_boolNonlinearity_add_sup_walsh (fun x ↦ dot2 b₀ (F x))
  change 2 * boolNonlinearity (fun x ↦ dot2 b₀ (F x)) + supW b₀ = 2 ^ n at hcomp
  have hsup_le : supW b₀ ≤ maxWalshAbs F :=
    Finset.le_sup (f := supW) hb₀
  change nl = boolNonlinearity (fun x ↦ dot2 b₀ (F x)) at hb₀eq
  rw [← hb₀eq] at hcomp
  omega

/-- Bridge connecting `walshTransform` to `Cslib.BitString.fourierCoeff`
(`CslibFrontier.Foundations.BooleanAnalysis.Fourier`). -/
theorem walshTransform_eq_fourierCoeff {n : ℕ} (F : Vec2 n → Vec2 n) (a b : Vec2 n) :
    (walshTransform F a b : ℝ) =
      (2 ^ n : ℝ) *
        BitString.fourierCoeff
          (fun x : BitString n ↦
            BitString.signVal (decide (dot2 b (F (bitStringEquivVec2 n x)) = 1)))
          (Finset.univ.filter fun i : Fin n ↦ a i = 1) := by
  rw [BitString.fourierCoeff_eq_sum]
  simp only [Fintype.card_fin]
  rw [mul_div_cancel₀ _ (by positivity)]
  rw [walshTransform, Int.cast_sum]
  refine Fintype.sum_equiv (bitStringEquivVec2 n).symm _ _ fun x ↦ ?_
  have hxi : bitStringEquivVec2 n ((bitStringEquivVec2 n).symm x) = x :=
    (bitStringEquivVec2 n).apply_symm_apply x
  rw [hxi]
  have hchi :
      BitString.chi ℝ (Finset.univ.filter fun i : Fin n ↦ a i = 1)
          ((bitStringEquivVec2 n).symm x) =
        if dot2 a x = 0 then (1 : ℝ) else -1 := by
    rw [BitString.chi_eq_prod_signVal]
    have hcnt :
        (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ a i = 1,
          if ((bitStringEquivVec2 n).symm x) i then (1 : ℕ) else 0) % 2 =
          (dot2 a x).val := by
      have hcast :
          ((∑ i ∈ Finset.univ.filter fun i : Fin n ↦ a i = 1,
              if ((bitStringEquivVec2 n).symm x) i then (1 : ℕ) else 0 : ℕ) : ZMod 2) =
            dot2 a x := by
        rw [Nat.cast_sum, dot2, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun i : Fin n ↦ a i = 1)]
        have hzero :
            ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ ¬ a i = 1), a i * x i = 0 := by
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          have hne : a i ≠ 1 := (Finset.mem_filter.mp hi).2
          rcases zmod2_eq_zero_or_one (a i) with hai | hai
          · simp [hai]
          · exact absurd hai hne
        rw [hzero, add_zero]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        have hai : a i = 1 := (Finset.mem_filter.mp hi).2
        rw [hai, one_mul]
        simp only [bitStringEquivVec2, Equiv.coe_fn_symm_mk]
        rcases zmod2_eq_zero_or_one (x i) with hxi' | hxi' <;> simp [hxi']
      rw [← hcast, ZMod.val_natCast]
    have hpow :
        (-1 : ℝ) ^ (Finset.univ.filter (fun i : Fin n ↦ a i = 1) |>.filter
            fun i ↦ ((bitStringEquivVec2 n).symm x) i = true).card =
          if dot2 a x = 0 then (1 : ℝ) else -1 := by
      have hcard_eq :
          ((Finset.univ.filter (fun i : Fin n ↦ a i = 1)).filter
              fun i ↦ ((bitStringEquivVec2 n).symm x) i = true).card =
            ∑ i ∈ Finset.univ.filter fun i : Fin n ↦ a i = 1,
              if ((bitStringEquivVec2 n).symm x) i then (1 : ℕ) else 0 := by
        simp [Finset.sum_boole]
      rw [hcard_eq]
      rcases zmod2_eq_zero_or_one (dot2 a x) with hdot | hdot
      · simp only [hdot, ite_true]
        have heven : Even (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ a i = 1,
            if ((bitStringEquivVec2 n).symm x) i then (1 : ℕ) else 0) := by
          rw [Nat.even_iff]
          simpa [hdot] using hcnt
        exact heven.neg_one_pow
      · simp only [hdot, one_ne_zero, ite_false]
        have hodd : Odd (∑ i ∈ Finset.univ.filter fun i : Fin n ↦ a i = 1,
            if ((bitStringEquivVec2 n).symm x) i then (1 : ℕ) else 0) := by
          rw [Nat.odd_iff]
          simpa [hdot, ZMod.val_one] using hcnt
        exact hodd.neg_one_pow
    have hprod :
        ∏ i ∈ Finset.univ.filter fun i : Fin n ↦ a i = 1,
            BitString.signVal (((bitStringEquivVec2 n).symm x) i) =
          (-1 : ℝ) ^ ((Finset.univ.filter (fun i : Fin n ↦ a i = 1)).filter
            fun i ↦ ((bitStringEquivVec2 n).symm x) i = true).card := by
      rw [← Finset.prod_filter_mul_prod_filter_not _
        (fun i ↦ ((bitStringEquivVec2 n).symm x) i = true)]
      have hfalse :
          ∏ i ∈ (Finset.univ.filter fun i : Fin n ↦ a i = 1).filter
              (fun i ↦ ¬ ((bitStringEquivVec2 n).symm x) i = true),
            BitString.signVal (((bitStringEquivVec2 n).symm x) i) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hnb : ((bitStringEquivVec2 n).symm x) i = false := by
          cases h : ((bitStringEquivVec2 n).symm x) i
          · rfl
          · exact absurd h (Finset.mem_filter.mp hi).2
        simp [hnb, BitString.signVal]
      have htrue :
          ∏ i ∈ (Finset.univ.filter fun i : Fin n ↦ a i = 1).filter
              (fun i ↦ ((bitStringEquivVec2 n).symm x) i = true),
            BitString.signVal (((bitStringEquivVec2 n).symm x) i) =
            (-1 : ℝ) ^ ((Finset.univ.filter (fun i : Fin n ↦ a i = 1)).filter
              fun i ↦ ((bitStringEquivVec2 n).symm x) i = true).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        simp [(Finset.mem_filter.mp hi).2, BitString.signVal]
      rw [hfalse, mul_one, htrue]
    rw [hprod, hpow]
  rw [hchi]
  rcases zmod2_eq_zero_or_one (dot2 b (F x)) with hbf | hbf <;>
    rcases zmod2_eq_zero_or_one (dot2 a x) with hax | hax <;>
    simp [hbf, hax, zmod2_one_add_one, BitString.signVal]

/-- Exact transformation of `|W_F(a, b)|` under affine equivalence. -/
theorem natAbs_walshTransform_affineEquiv {n : ℕ}
    (A_in A_out : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (F : Vec2 n → Vec2 n)
    (a b : Vec2 n) :
    (walshTransform (A_out ∘ F ∘ A_in) a b).natAbs =
      (walshTransform F (linAdjEquiv A_in.linear.symm a) (linAdjEquiv A_out.linear b)).natAbs := by
  set a' := linAdjEquiv A_in.linear.symm a
  set b' := linAdjEquiv A_out.linear b
  set c : ZMod 2 := dot2 b (A_out 0) + dot2 a' (A_in 0)
  have hsum : walshTransform (A_out ∘ F ∘ A_in) a b =
      (if c = 0 then (1 : ℤ) else -1) * walshTransform F a' b' := by
    rw [walshTransform, walshTransform, Finset.mul_sum]
    refine Fintype.sum_equiv A_in.toEquiv _ _ fun x ↦ ?_
    have h1 : dot2 b (A_out (F (A_in x))) = dot2 b' (F (A_in x)) + dot2 b (A_out 0) := by
      rw [affineEquiv_eq_linear_add A_out, dot2_add_right, ← dot2_linAdjEquiv]
    have h2 : dot2 a x = dot2 a' (A_in x) + dot2 a' (A_in 0) := by
      have hx : x = A_in.linear.symm (A_in x + A_in 0) := by
        have := affineEquiv_eq_linear_add A_in x
        have hadd : A_in x + A_in 0 = A_in.linear x := by
          rw [this, add_assoc, vec2_add_self, add_zero]
        rw [hadd, LinearEquiv.symm_apply_apply]
      conv_lhs => rw [hx]
      rw [← dot2_linAdjEquiv, dot2_add_right]
    have htot : dot2 b ((A_out ∘ F ∘ A_in) x) + dot2 a x =
        (dot2 b' (F (A_in x)) + dot2 a' (A_in x)) + c := by
      simp only [Function.comp_apply, h1, h2, c]
      ring
    rw [htot]
    change (if dot2 b' (F (A_in x)) + dot2 a' (A_in x) + c = 0 then (1 : ℤ) else -1) =
      (if c = 0 then (1 : ℤ) else -1) *
        (if dot2 b' (F (A_in x)) + dot2 a' (A_in x) = 0 then (1 : ℤ) else -1)
    rcases zmod2_eq_zero_or_one (dot2 b' (F (A_in x)) + dot2 a' (A_in x)) with hterm | hterm <;>
      rcases zmod2_eq_zero_or_one c with hc | hc <;>
      simp [hterm, hc, zmod2_one_add_one]
  rw [hsum, Int.natAbs_mul]
  rcases zmod2_eq_zero_or_one c with hc | hc <;> simp [hc]

/-- Affine equivalence preserves the maximum absolute Walsh coefficient. -/
theorem maxWalshAbs_affineEquiv {n : ℕ}
    (A_in A_out : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (F : Vec2 n → Vec2 n) :
    maxWalshAbs (A_out ∘ F ∘ A_in) = maxWalshAbs F := by
  apply le_antisymm
  · rw [maxWalshAbs, Finset.sup_le_iff]
    intro b hb
    rw [Finset.sup_le_iff]
    intro a _
    rw [natAbs_walshTransform_affineEquiv]
    have hb' : linAdjEquiv A_out.linear b ≠ 0 := by
      intro h0
      exact (mem_nonzeroVec2.mp hb)
        ((linAdjEquiv A_out.linear).injective (by simpa only [map_zero] using h0))
    refine le_trans ?_
      (Finset.le_sup
        (f := fun b' : Vec2 n ↦ Finset.univ.sup fun a' ↦ (walshTransform F a' b').natAbs)
        (mem_nonzeroVec2.mpr hb'))
    exact Finset.le_sup
      (f := fun a' : Vec2 n ↦ (walshTransform F a' (linAdjEquiv A_out.linear b)).natAbs)
      (Finset.mem_univ (linAdjEquiv A_in.linear.symm a))
  · rw [maxWalshAbs, Finset.sup_le_iff]
    intro b hb
    rw [Finset.sup_le_iff]
    intro a _
    have hb' : (linAdjEquiv A_out.linear).symm b ≠ 0 := by
      intro h0
      exact (mem_nonzeroVec2.mp hb)
        ((linAdjEquiv A_out.linear).symm.injective (by simpa only [map_zero] using h0))
    have h1 := Finset.le_sup
      (f := fun b' : Vec2 n ↦
        Finset.univ.sup fun a' ↦ (walshTransform (A_out ∘ F ∘ A_in) a' b').natAbs)
      (mem_nonzeroVec2.mpr hb')
    have h2 := Finset.le_sup
      (f := fun a' : Vec2 n ↦
        (walshTransform (A_out ∘ F ∘ A_in) a' ((linAdjEquiv A_out.linear).symm b)).natAbs)
      (Finset.mem_univ ((linAdjEquiv A_in.linear.symm).symm a))
    have hle : (walshTransform (A_out ∘ F ∘ A_in)
        ((linAdjEquiv A_in.linear.symm).symm a) ((linAdjEquiv A_out.linear).symm b)).natAbs ≤
        maxWalshAbs (A_out ∘ F ∘ A_in) := le_trans h2 h1
    simpa only [natAbs_walshTransform_affineEquiv, LinearEquiv.apply_symm_apply] using hle

/-- Affine equivalence preserves vectorial nonlinearity (`main.tex:208`). -/
theorem nonlinearity_affineEquiv {n : ℕ}
    (A_in A_out : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (F : Vec2 n → Vec2 n) :
    nonlinearity (A_out ∘ F ∘ A_in) = nonlinearity F := by
  by_cases hn : 0 < n
  · have h1 := two_mul_nonlinearity_add_maxWalshAbs hn (A_out ∘ F ∘ A_in)
    have h2 := two_mul_nonlinearity_add_maxWalshAbs hn F
    rw [maxWalshAbs_affineEquiv] at h1
    omega
  · simp [nonlinearity, hn]

/-! ### 4. Algebraic degree over `𝔽₂` and affine invariance (`main.tex:208`) -/

/-- Algebraic degree of the component Boolean function `x ↦ b · F(x)` over `𝔽₂`, defined via
`Cslib.BitString.totalDegree` (`CslibFrontier.Foundations.BooleanAnalysis.Degree`). -/
noncomputable def componentDeg {n : ℕ} (F : Vec2 n → Vec2 n) (b : Vec2 n) : ℕ :=
  BitString.totalDegree (fun x : BitString n ↦ dot2 b (F (bitStringEquivVec2 n x)))

/-- Algebraic degree of a vectorial Boolean function `F : 𝔽₂ⁿ → 𝔽₂ⁿ`: maximum algebraic degree
across all component functions `b · F`. -/
noncomputable def algDegree {n : ℕ} (F : Vec2 n → Vec2 n) : ℕ :=
  Finset.univ.sup (componentDeg F)

/-- Every component degree is bounded above by the overall algebraic degree. -/
theorem componentDeg_le_algDegree {n : ℕ} (F : Vec2 n → Vec2 n) (b : Vec2 n) :
    componentDeg F b ≤ algDegree F :=
  Finset.le_sup (f := componentDeg F) (Finset.mem_univ b)

/-- A component function has algebraic degree at most `D` iff all Möbius coefficients on subsets
of size strictly greater than `D` vanish. -/
theorem componentDeg_le_iff_subsetMobius_eq_zero {n D : ℕ} (F : Vec2 n → Vec2 n) (b : Vec2 n) :
    componentDeg F b ≤ D ↔
      ∀ S : Finset (Fin n), D < S.card →
        BitString.subsetMobius
          (fun T : Finset (Fin n) ↦
            dot2 b (F (bitStringEquivVec2 n fun i ↦ decide (i ∈ T)))) S = 0 := by
  rw [componentDeg, BitString.totalDegree_le_iff_mem_lowDegree,
    BitString.mem_lowDegree_iff_subsetMobius_eq_zero]

private theorem bitVal_vec2_inv (z : ZMod 2) :
    BitString.bitVal (ZMod 2) (decide (z = 1)) = z := by
  fin_cases z <;> rfl

private theorem monomial_eq_prod_bitVal {n : ℕ} (S : Finset (Fin n)) (x : BitString n) :
    BitString.monomial (ZMod 2) S x = ∏ i ∈ S, BitString.bitVal (ZMod 2) (x i) := by
  rw [BitString.monomial_apply]
  split_ifs with h
  · exact (Finset.prod_eq_one fun i hi ↦ by simp [h i hi, BitString.bitVal]).symm
  · push Not at h
    obtain ⟨i, hi, hxi⟩ := h
    have hxf : x i = false := Bool.eq_false_iff.mpr hxi
    exact (Finset.prod_eq_zero hi (by simp [hxf, BitString.bitVal])).symm

private theorem coord_affine_mem_lowDegree {n : ℕ}
    (A : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (i : Fin n) :
    (fun x : BitString n ↦ A (bitStringEquivVec2 n x) i) ∈
      BitString.lowDegree (ZMod 2) (Fin n) 1 := by
  have heq : (fun x : BitString n ↦ A (bitStringEquivVec2 n x) i) =
      (fun _ : BitString n ↦ A 0 i) +
        ∑ j : Fin n, (A.linear (Pi.single j 1) i) •
          (fun x : BitString n ↦ BitString.bitVal (ZMod 2) (x j)) := by
    funext x
    rw [affineEquiv_eq_linear_add]
    have hv : bitStringEquivVec2 n x =
        ∑ j : Fin n, (bitStringEquivVec2 n x j) • Pi.single j (1 : ZMod 2) := by
      funext k
      simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]
    simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_smul,
      bitStringEquivVec2, Equiv.coe_fn_mk]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  rw [heq]
  refine Submodule.add_mem _ (BitString.const_mem_lowDegree 1 (A 0 i)) ?_
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  exact Submodule.smul_mem _ _ (BitString.bitVal_mem_lowDegree j)

private theorem comp_affine_mem_lowDegree {n D : ℕ}
    (A : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) {f : BitString n → ZMod 2}
    (hf : f ∈ BitString.lowDegree (ZMod 2) (Fin n) D) :
    (fun x : BitString n ↦ f ((bitStringEquivVec2 n).symm (A (bitStringEquivVec2 n x)))) ∈
      BitString.lowDegree (ZMod 2) (Fin n) D := by
  set φ : (BitString n → ZMod 2) →ₗ[ZMod 2] (BitString n → ZMod 2) :=
    { toFun := fun g x ↦ g ((bitStringEquivVec2 n).symm (A (bitStringEquivVec2 n x)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  change φ f ∈ BitString.lowDegree (ZMod 2) (Fin n) D
  have hle : BitString.lowDegree (ZMod 2) (Fin n) D ≤
      Submodule.comap φ (BitString.lowDegree (ZMod 2) (Fin n) D) := by
    rw [BitString.lowDegree, Submodule.span_le]
    rintro g ⟨S, hS, rfl⟩
    change φ (BitString.monomial (ZMod 2) S) ∈ BitString.lowDegree (ZMod 2) (Fin n) D
    have hmon : φ (BitString.monomial (ZMod 2) S) =
        ∏ i ∈ S, (fun x : BitString n ↦ A (bitStringEquivVec2 n x) i) := by
      funext x
      simp only [φ, LinearMap.coe_mk, AddHom.coe_mk, monomial_eq_prod_bitVal, Finset.prod_apply]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      simp only [bitStringEquivVec2, Equiv.coe_fn_symm_mk]
      exact bitVal_vec2_inv (A (bitStringEquivVec2 n x) i)
    rw [hmon]
    have hprod := BitString.prod_mem_lowDegree S (fun i _ ↦ coord_affine_mem_lowDegree A i)
    rw [mul_one] at hprod
    exact BitString.lowDegree_mono hS hprod
  exact hle hf

private theorem totalDegree_comp_affine {n : ℕ}
    (A : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (f : BitString n → ZMod 2) :
    BitString.totalDegree
        (fun x : BitString n ↦ f ((bitStringEquivVec2 n).symm (A (bitStringEquivVec2 n x)))) =
      BitString.totalDegree f := by
  apply le_antisymm
  · rw [BitString.totalDegree_le_iff_mem_lowDegree]
    exact comp_affine_mem_lowDegree A (BitString.mem_lowDegree_totalDegree f)
  · rw [BitString.totalDegree_le_iff_mem_lowDegree]
    have h := comp_affine_mem_lowDegree A.symm
      (BitString.mem_lowDegree_totalDegree
        (fun x : BitString n ↦ f ((bitStringEquivVec2 n).symm (A (bitStringEquivVec2 n x)))))
    have heq : (fun x : BitString n ↦
        f ((bitStringEquivVec2 n).symm
          (A (bitStringEquivVec2 n
            ((bitStringEquivVec2 n).symm (A.symm (bitStringEquivVec2 n x))))))) =
        f := by
      funext x
      simp
    rwa [heq] at h

private theorem totalDegree_add_const {n : ℕ} (f : BitString n → ZMod 2) (c : ZMod 2) :
    BitString.totalDegree (fun x : BitString n ↦ f x + c) = BitString.totalDegree f := by
  have hstep : ∀ g : BitString n → ZMod 2,
      BitString.totalDegree (fun x ↦ g x + c) ≤ BitString.totalDegree g := by
    intro g
    rw [BitString.totalDegree_le_iff_mem_lowDegree]
    exact Submodule.add_mem _ (BitString.mem_lowDegree_totalDegree g)
      (BitString.const_mem_lowDegree _ c)
  apply le_antisymm (hstep f)
  have hback := hstep (fun x ↦ f x + c)
  have heq : (fun x : BitString n ↦ f x + c + c) = f := by
    funext x
    have hc : c + c = 0 := by fin_cases c <;> rfl
    rw [add_assoc, hc, add_zero]
  rwa [heq] at hback

/-- Exact component algebraic degree transformation under affine equivalence. -/
theorem componentDeg_affineEquiv {n : ℕ}
    (A_in A_out : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (F : Vec2 n → Vec2 n) (b : Vec2 n) :
    componentDeg (A_out ∘ F ∘ A_in) b = componentDeg F (linAdjEquiv A_out.linear b) := by
  unfold componentDeg
  have h1 : (fun x : BitString n ↦ dot2 b ((A_out ∘ F ∘ A_in) (bitStringEquivVec2 n x))) =
      fun x : BitString n ↦
        dot2 (linAdjEquiv A_out.linear b) (F (A_in (bitStringEquivVec2 n x))) +
          dot2 b (A_out 0) := by
    funext x
    simp only [Function.comp_apply]
    rw [affineEquiv_eq_linear_add A_out, dot2_add_right, ← dot2_linAdjEquiv]
  rw [h1, totalDegree_add_const]
  simpa only [Equiv.apply_symm_apply] using
    totalDegree_comp_affine A_in
      (fun x : BitString n ↦ dot2 (linAdjEquiv A_out.linear b) (F (bitStringEquivVec2 n x)))

/-- Affine equivalence preserves algebraic degree (`main.tex:208`). -/
theorem algDegree_affineEquiv {n : ℕ}
    (A_in A_out : AffineEquiv (ZMod 2) (Vec2 n) (Vec2 n)) (F : Vec2 n → Vec2 n) :
    algDegree (A_out ∘ F ∘ A_in) = algDegree F := by
  apply le_antisymm
  · rw [algDegree, Finset.sup_le_iff]
    intro b _
    rw [componentDeg_affineEquiv]
    exact Finset.le_sup (f := componentDeg F) (Finset.mem_univ (linAdjEquiv A_out.linear b))
  · rw [algDegree, Finset.sup_le_iff]
    intro b _
    have hle := Finset.le_sup (f := componentDeg (A_out ∘ F ∘ A_in))
      (Finset.mem_univ ((linAdjEquiv A_out.linear).symm b))
    rw [componentDeg_affineEquiv, LinearEquiv.apply_symm_apply] at hle
    exact hle

/-- Over `ZMod 2`, the subset Möbius transform reduces to a sum over the powerset. -/
theorem subsetMobius_zmod2 {n : ℕ} (f : Finset (Fin n) → ZMod 2) (S : Finset (Fin n)) :
    BitString.subsetMobius f S = ∑ T ∈ S.powerset, f T := by
  simp only [BitString.subsetMobius]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  have hneg : (-1 : ZMod 2) = 1 := rfl
  simp [hneg]

private theorem sum_vec2_coord_eq_zero {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    ∑ y : Vec2 n, y i = 0 := by
  have hcard : (Finset.univ.filter fun y : Vec2 n ↦ y i = 1).card = 2 ^ (n - 1) := by
    have heq : (Finset.univ.filter fun y : Vec2 n ↦ y i = 1).card =
        Fintype.card ({j : Fin n // j ≠ i} → ZMod 2) := by
      refine Finset.card_bij (fun y _ j ↦ y j.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro y₁ hy₁ y₂ hy₂ h
        funext j
        by_cases hj : j = i
        · subst hj
          rw [(Finset.mem_filter.mp hy₁).2, (Finset.mem_filter.mp hy₂).2]
        · exact congrFun h ⟨j, hj⟩
      · intro g _
        refine ⟨fun j ↦ if hj : j = i then 1 else g ⟨j, hj⟩, ?_, ?_⟩
        · simp
        · funext j
          simp [j.2]
    have hsub : Fintype.card {j : Fin n // j ≠ i} = n - 1 := by
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
    rw [heq, Fintype.card_fun, ZMod.card, hsub]
  have hsum : (∑ y : Vec2 n, y i) =
      ((Finset.univ.filter fun y : Vec2 n ↦ y i = 1).card : ZMod 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y : Vec2 n ↦ y i = 1)]
    have h0 : ∑ y ∈ Finset.univ.filter (fun y : Vec2 n ↦ ¬ y i = 1), y i = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hne := (Finset.mem_filter.mp hy).2
      rcases zmod2_eq_zero_or_one (y i) with hyi | hyi
      · exact hyi
      · exact absurd hyi hne
    rw [h0, add_zero]
    have h1 : ∑ y ∈ Finset.univ.filter (fun y : Vec2 n ↦ y i = 1), y i =
        ∑ _ ∈ Finset.univ.filter (fun y : Vec2 n ↦ y i = 1), (1 : ZMod 2) :=
      Finset.sum_congr rfl fun y hy ↦ (Finset.mem_filter.mp hy).2
    rw [h1, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [hsum, hcard]
  have htwo : 2 ∣ 2 ^ (n - 1) := dvd_pow_self 2 (by omega)
  exact (ZMod.natCast_eq_zero_iff _ _).mpr htwo

/-- Every bijection on `𝔽₂ⁿ` with `n ≥ 2` has algebraic degree at most `n - 1`. -/
theorem algDegree_le_pred_of_bijective {n : ℕ} (hn : 2 ≤ n) {F : Vec2 n → Vec2 n}
    (hF : Function.Bijective F) :
    algDegree F ≤ n - 1 := by
  rw [algDegree, Finset.sup_le_iff]
  intro b _
  rw [componentDeg, BitString.totalDegree_le_iff_mem_lowDegree,
    BitString.mem_lowDegree_iff_subsetMobius_eq_zero]
  intro S hS
  have hcardS : S.card ≤ n := by
    simpa only [Finset.card_univ, Fintype.card_fin] using Finset.card_le_univ S
  have hSn : S.card = n := by omega
  have hSuniv : S = Finset.univ := Finset.eq_univ_of_card S (by simpa using hSn)
  rw [hSuniv, subsetMobius_zmod2, Finset.powerset_univ]
  let hEquivFinset : Finset (Fin n) ≃ Vec2 n :=
    { toFun := fun T ↦ bitStringEquivVec2 n fun i ↦ decide (i ∈ T)
      invFun := fun v ↦ Finset.univ.filter fun i ↦ v i = 1
      left_inv := fun T ↦ by
        ext i
        simp [bitStringEquivVec2, BitString.bitVal]
      right_inv := fun v ↦ by
        funext i
        rcases zmod2_eq_zero_or_one (v i) with hvi | hvi <;>
          simp [hvi, bitStringEquivVec2, BitString.bitVal] }
  have hsum1 :
      (∑ T : Finset (Fin n), dot2 b (F (bitStringEquivVec2 n fun i ↦ decide (i ∈ T)))) =
        ∑ x : Vec2 n, dot2 b (F x) :=
    Fintype.sum_equiv hEquivFinset _ _ fun _ ↦ rfl
  have hsum2 : (∑ x : Vec2 n, dot2 b (F x)) = ∑ y : Vec2 n, dot2 b y :=
    Fintype.sum_equiv (Equiv.ofBijective F hF) _ (fun y ↦ dot2 b y) (fun _ ↦ rfl)
  rw [hsum1, hsum2]
  simp only [dot2]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [← Finset.mul_sum, sum_vec2_coord_eq_zero hn i, mul_zero]

/-! ### 5. Nyberg's Theorem (1994) for finite-field inversion in char 2 (`main.tex:208`) -/

/-- Finite-field inversion `x ↦ x⁻¹` (with `0⁻¹ = 0`) transported via an `𝔽₂`-linear isomorphism
`e : Vec2 n ≃ₗ[ZMod 2] K`. -/
@[expose] def invMap {n : ℕ} {K : Type*} [Field K] [Module (ZMod 2) K]
    (e : Vec2 n ≃ₗ[ZMod 2] K) (x : Vec2 n) : Vec2 n :=
  e.symm ((e x)⁻¹)

/-- Evaluation formula for `invMap`. -/
theorem invMap_apply {n : ℕ} {K : Type*} [Field K] [Module (ZMod 2) K]
    (e : Vec2 n ≃ₗ[ZMod 2] K) (x : Vec2 n) :
    invMap e x = e.symm ((e x)⁻¹) := rfl

theorem invMap_involutive {n : ℕ} {K : Type*} [Field K] [Module (ZMod 2) K]
    (e : Vec2 n ≃ₗ[ZMod 2] K) :
    Function.Involutive (invMap e) := by
  intro x
  simp [invMap]

theorem invMap_bijective {n : ℕ} {K : Type*} [Field K] [Module (ZMod 2) K]
    (e : Vec2 n ≃ₗ[ZMod 2] K) :
    Function.Bijective (invMap e) :=
  (invMap_involutive e).bijective

private lemma char2_add_self {K : Type*} [Field K] [CharP K 2] (x : K) : x + x = 0 :=
  CharTwo.add_self_eq_zero x

/-- **Nyberg's theorem (upper bound)**: for any finite field `K` of characteristic 2, the
inversion map `x ↦ x⁻¹` has differential uniformity at most `4`. -/
theorem diffUniformity_invMap_le_four {n : ℕ} {K : Type*} [Field K]
    [CharP K 2] [Module (ZMod 2) K] (e : Vec2 n ≃ₗ[ZMod 2] K) :
    diffUniformity (invMap e) ≤ 4 := by
  classical
  let _ : Fintype K := Fintype.ofEquiv (Vec2 n) e.toEquiv
  rw [diffUniformity_le_iff]
  intro a ha b
  set α : K := e a
  set β : K := e b
  have hα : α ≠ 0 := by
    intro h0
    exact ha (e.injective (by simpa only [map_zero] using h0))
  have hcard :
      diffCount (invMap e) a b =
        (Finset.univ.filter fun x : K ↦ (x + α)⁻¹ + x⁻¹ = β).card := by
    unfold diffCount
    refine Finset.card_bij (fun x _ ↦ e x) ?_ ?_ ?_
    · intro x hx
      have hx' : e.symm (e (x + a))⁻¹ + e.symm (e x)⁻¹ = b := (Finset.mem_filter.mp hx).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h := congrArg e hx'
      simpa only [map_add, LinearEquiv.apply_symm_apply] using h
    · intro x₁ _ x₂ _ h
      exact e.injective h
    · intro y hy
      have hy' : (y + α)⁻¹ + y⁻¹ = β := (Finset.mem_filter.mp hy).2
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      apply e.injective
      simpa only [invMap, map_add, LinearEquiv.apply_symm_apply] using hy'
  rw [hcard]
  set S := Finset.univ.filter fun x : K ↦ (x + α)⁻¹ + x⁻¹ = β
  set S₀ := S.filter fun x : K ↦ x = 0 ∨ x = α
  set S₁ := S.filter fun x : K ↦ ¬ (x = 0 ∨ x = α)
  have hsplit : S.card = S₀.card + S₁.card :=
    (card_filter_add_card_filter_not S (fun x : K ↦ x = 0 ∨ x = α)).symm
  have hS₀ : S₀.card ≤ 2 := by
    have hsub : S₀ ⊆ ({0, α} : Finset K) := by
      intro x hx
      simp only [S₀, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      exact hx.2
    exact le_trans (Finset.card_le_card hsub) (Finset.card_le_two)
  have hS₁ : S₁.card ≤ 2 := by
    by_cases hβ : β = 0
    · have hempty : S₁ = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hx
        have heq : (x + α)⁻¹ = x⁻¹ := by
          have := congrArg (· + x⁻¹) hx.1
          simpa only [hβ, add_assoc, char2_add_self, add_zero, zero_add] using this
        have hxax : x + α = x := inv_injective heq
        have : α = 0 := by
          have := congrArg (x + ·) hxax
          simpa only [← add_assoc, char2_add_self, zero_add] using this
        exact hα this
      simp [hempty]
    · set p : Polynomial K :=
        Polynomial.C β * Polynomial.X ^ 2 + Polynomial.C (α * β) * Polynomial.X + Polynomial.C α
      have hp_deg : p.natDegree ≤ 2 := by
        refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
        · refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ?_)
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
          · exact le_trans (Polynomial.natDegree_C_mul_le _ _) (by simp)
        · simp
      have hp_ne : p ≠ 0 := by
        intro hp0
        have hc := congrArg (fun q : Polynomial K ↦ q.coeff 0) hp0
        exact hα (by simpa [p] using hc)
      have hsub : S₁ ⊆ p.roots.toFinset := by
        intro x hx
        simp only [S₁, S, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hx
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hp_ne, Polynomial.IsRoot.def]
        have hxa : x + α ≠ 0 := by
          intro h0
          have : x = α := by
            have := congrArg (· + α) h0
            simpa only [add_assoc, char2_add_self, add_zero, zero_add] using this
          exact hx.2.2 this
        have hmul := congrArg (fun t : K ↦ x * (x + α) * t) hx.1
        have hlhs : x * (x + α) * ((x + α)⁻¹ + x⁻¹) = α := by
          rw [mul_add, mul_assoc, mul_inv_cancel₀ hxa, mul_one,
            mul_comm x (x + α), mul_assoc, mul_inv_cancel₀ hx.2.1, mul_one,
            ← add_assoc, char2_add_self, zero_add]
        rw [hlhs] at hmul
        simp only [p, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
          Polynomial.eval_pow, Polynomial.eval_X]
        have hexp : β * x ^ 2 + α * β * x = x * (x + α) * β := by ring
        rw [hexp, ← hmul, char2_add_self]
      calc S₁.card ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ p.roots.card := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
        _ ≤ 2 := hp_deg
  omega

/-- **Nyberg's theorem (sharpness = 4)**: when `K` is a finite field of characteristic 2 containing
a root `ω` of `t² + t + 1 = 0` (i.e. `𝔽₄ ⊆ K`, which holds for `𝔽_{2^{2m}}`, including `𝔽_{2⁸}`),
the inversion map `x ↦ x⁻¹` has differential uniformity **exact 4**. -/
theorem diffUniformity_invMap_eq_four {n : ℕ} {K : Type*} [Field K]
    [CharP K 2] [Module (ZMod 2) K] (e : Vec2 n ≃ₗ[ZMod 2] K) (ω : K) (hω : ω ^ 2 + ω + 1 = 0) :
    diffUniformity (invMap e) = 4 := by
  classical
  apply le_antisymm (diffUniformity_invMap_le_four e)
  have h10 : (1 : K) ≠ 0 := one_ne_zero
  have ha : e.symm (1 : K) ≠ 0 := by
    intro h0
    exact h10 (by simpa only [LinearEquiv.apply_symm_apply, map_zero] using congrArg e h0)
  refine le_trans ?_ (diffCount_le_diffUniformity (invMap e) ha (e.symm 1))
  have hω0 : ω ≠ 0 := by
    intro h0
    simp [h0] at hω
  have hω1 : ω ≠ 1 := by
    intro h1
    have h2 : (1 : K) + 1 = 0 := char2_add_self 1
    rw [h1, one_pow, h2, zero_add] at hω
    exact h10 hω
  have hωp1_0 : ω + 1 ≠ 0 := by
    intro h0
    have : ω = 1 := by
      have := congrArg (· + 1) h0
      simpa only [add_assoc, char2_add_self, add_zero, zero_add] using this
    exact hω1 this
  have hωp1_1 : ω + 1 ≠ 1 := by
    intro h1
    have : ω = 0 := by
      have := congrArg (· + 1) h1
      simpa only [add_assoc, char2_add_self, add_zero] using this
    exact hω0 this
  have hωp1_ω : ω + 1 ≠ ω := by
    intro hEq
    have := congrArg (ω + ·) hEq
    rw [← add_assoc, char2_add_self, zero_add] at this
    exact h10 this
  have hωsq : ω * (ω + 1) = 1 := by
    have : ω * (ω + 1) = ω ^ 2 + ω := by ring
    rw [this]
    have := congrArg (· + 1) hω
    simpa only [add_assoc, char2_add_self, add_zero, zero_add] using this
  have hinv_ω : ω⁻¹ = ω + 1 := inv_eq_of_mul_eq_one_right hωsq
  have hinv_ωp1 : (ω + 1)⁻¹ = ω := inv_eq_of_mul_eq_one_right (by rw [mul_comm]; exact hωsq)
  have hsol : ∀ y ∈ ({0, 1, ω, ω + 1} : Finset K),
      invMap e (e.symm y + e.symm 1) + invMap e (e.symm y) = e.symm 1 := by
    intro y hy
    apply e.injective
    simp only [invMap, map_add, LinearEquiv.apply_symm_apply]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · simp
    · simp [char2_add_self]
    · rw [hinv_ωp1, hinv_ω, ← add_assoc, char2_add_self, zero_add]
    · rw [add_assoc, char2_add_self, add_zero, hinv_ω, hinv_ωp1, add_assoc,
        add_comm 1 ω, ← add_assoc, char2_add_self, zero_add]
  have hsub : ({0, 1, ω, ω + 1} : Finset K).image e.symm ⊆
      Finset.univ.filter fun x : Vec2 n ↦ invMap e (x + e.symm 1) + invMap e x = e.symm 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsol y hy⟩
  have hcard4 : ({0, 1, ω, ω + 1} : Finset K).card = 4 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [hωp1_ω.symm]
    · simp [hω1.symm, hωp1_1.symm]
    · simp [h10.symm, hω0.symm, hωp1_0.symm]
  have himg : (({0, 1, ω, ω + 1} : Finset K).image e.symm).card = 4 := by
    rw [Finset.card_image_of_injective _ e.symm.injective, hcard4]
  calc 4 = (({0, 1, ω, ω + 1} : Finset K).image e.symm).card := himg.symm
    _ ≤ diffCount (invMap e) (e.symm 1) (e.symm 1) := Finset.card_le_card hsub

end Papers.arxiv_2606_21779
