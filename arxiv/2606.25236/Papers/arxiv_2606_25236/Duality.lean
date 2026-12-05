module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas S. Bridges, "Notes on q-normed
   Spaces in Constructive Analysis", arXiv:2606.25236, https://arxiv.org/abs/2606.25236.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Uniform
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Normed.Module.DoubleDual
public import Papers.arxiv_2606_25236.Basic

import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.Convex.Uniform.Basic

/-!
# Duality, Kernel Locatedness, Uniform Convexity & Milman–Pettis for q-Normed Spaces

Operator q-normed spaces `ℬ(X, Y)`, the dual `X*` and second dual `X**`, the natural embedding
`evalDoubleDual`, kernel locatedness, uniformly convex q-normed spaces, strong uniqueness of
norm-attaining functionals, pliancy, reflexivity, and the constructive Milman–Pettis theorem from
Douglas S. Bridges, *Notes on q-normed Spaces in Constructive Analysis* (`arXiv:2606.25236v1`),
proved under standard Lean axioms. Real scalars are used throughout as in Footnote 3 of the
source paper.

## Main declarations

* `BoundedQLinearMap`, `opQNormFamily`, `instIsQNormOpQNormFamily`,
  `qnorm_opQNormFamily_eq_iSup_qnorm`: bundled q-bounded linear maps `ℬ(X, Y)`, their standard
  q-norm, and classical operator-norm characterization.
* `DualQSpace`, `dualQNormFamily`, `pointwiseDualSeminormFamily`,
  `locConvexTopology_dualQNormFamily_eq`, `DoubleDualQSpace`, `bidualQNormFamily`,
  `evalDoubleDual`, `hatImage`, `bidualQNorm_evalDoubleDual_le`,
  `bidualQNorm_evalDoubleDual_le_qnorm`: duals, biduals, locally convex topology comparison, and
  natural embedding estimates.
* `exists_ker_forall_sub_lt_iff`, `qnorm_pos_and_isQBoundFor_of_ne_zero`,
  `isNormable_dual_iff_isQLocated_ker`: kernel locatedness characterization of normable dual
  functionals.
* `IsUCAssociate`, `IsUniformlyConvexQNormed`, `apply_sub_lt_of_ucAssociate_of_sub_apply_lt`,
  `exists_normOne_apply_eq_qnorm_and_stronglyUnique`: uniform convexity and strong uniqueness of
  norm-attaining elements.
* `IsQReflexive`, `IsPliant`, `evalDoubleDual_injective`,
  `isNormable_evalDoubleDual_iff_and_qnorm_eq`, `instUniformConvexSpaceQNormedAsNormed`,
  `dualEquivStrongDual`, `bidualEquivDoubleStrongDual`, `milman_pettis_qnormed`: pliancy,
  reflexivity, isometric dual/bidual bridges, and the Milman–Pettis theorem.
* `asympNormQNormFamily`, `asympHilbertQNorm`: infinite-dimensional multi-seminorm Hilbert space
  witness satisfying `IsQNorm`, `IsQComplete`, `IsPliant`, and `IsUniformlyConvexQNormed`.

## Source correspondence

* Section "Introduction" operator q-norm (`\mathcal{B}(X, Y)`): `BoundedQLinearMap`,
  `opQNormFamily`, `instIsQNormOpQNormFamily`, `qnorm_opQNormFamily_eq_iSup_qnorm`.
* Duals, biduals, natural embedding, Proposition 4 (`\label{feb13p2}`), locally convex remark:
  `DualQSpace`, `dualQNormFamily`, `DoubleDualQSpace`, `bidualQNormFamily`, `evalDoubleDual`,
  `hatImage`, `bidualQNorm_evalDoubleDual_le`, `bidualQNorm_evalDoubleDual_le_qnorm`,
  `locConvexTopology_dualQNormFamily_eq`.
* Equation `(\ref{02a})` & Proposition 6 (`\label{feb24p1}`): `exists_ker_forall_sub_lt_iff`,
  `isNormable_dual_iff_isQLocated_ker`.
* Uniform convexity, Proposition 7 (`\label{feb28p2}`), Proposition 8 (`\label{feb24p2}`):
  `IsUCAssociate`, `IsUniformlyConvexQNormed`, `apply_sub_lt_of_ucAssociate_of_sub_apply_lt`,
  `exists_normOne_apply_eq_qnorm_and_stronglyUnique`.
* Reflexivity, pliancy, Theorem 9 (`\label{mar05t1}`, Milman–Pettis): `IsQReflexive`,
  `IsPliant`, `evalDoubleDual_injective`, `isNormable_evalDoubleDual_iff_and_qnorm_eq`,
  `milman_pettis_qnormed`.
-/

public section

open scoped NNReal Topology

namespace Papers.arxiv_2606_25236

/-! ### 1. Operator q-Normed Space `ℬ(X, Y)` -/

section BoundedQLinearMap

section ClosureLemmas

variable {I J X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {pX : SeminormFamily ℝ X I} {pY : SeminormFamily ℝ Y J}

/-- The zero linear map is q-bounded whenever the domain index type `I` is nonempty. -/
theorem isQBoundedLinear_zero [Nonempty I] :
    IsQBoundedLinear pX pY (0 : X →ₗ[ℝ] Y) := by
  rw [isQBoundedLinear_iff]
  refine ⟨1, isQBoundFor_iff.mpr ⟨one_pos, fun x j {ε} hε ↦ ?_⟩⟩
  obtain ⟨i⟩ := ‹Nonempty I›
  refine ⟨i, ?_⟩
  simp only [LinearMap.zero_apply, map_zero]
  linarith [apply_nonneg (pX i) x]

/-- The sum of two q-bounded linear maps is q-bounded (with bound `c₁ + c₂`). -/
theorem isQBoundedLinear_add {T₁ T₂ : X →ₗ[ℝ] Y}
    (h₁ : IsQBoundedLinear pX pY T₁) (h₂ : IsQBoundedLinear pX pY T₂) :
    IsQBoundedLinear pX pY (T₁ + T₂) := by
  rw [isQBoundedLinear_iff] at h₁ h₂ ⊢
  rcases h₁ with ⟨c₁, hc₁⟩
  rcases h₂ with ⟨c₂, hc₂⟩
  rw [isQBoundFor_iff] at hc₁ hc₂
  rcases hc₁ with ⟨hc₁0, hc₁⟩
  rcases hc₂ with ⟨hc₂0, hc₂⟩
  refine ⟨c₁ + c₂, isQBoundFor_iff.mpr ⟨add_pos hc₁0 hc₂0, fun x j {ε} hε ↦ ?_⟩⟩
  obtain ⟨i₁, hi₁⟩ := hc₁ x j (half_pos hε)
  obtain ⟨i₂, hi₂⟩ := hc₂ x j (half_pos hε)
  classical
  let i : I := if pX i₁ x ≤ pX i₂ x then i₂ else i₁
  have hle₁ : pX i₁ x ≤ pX i x := by dsimp [i]; split_ifs with h <;> linarith
  have hle₂ : pX i₂ x ≤ pX i x := by dsimp [i]; split_ifs with h <;> linarith
  refine ⟨i, ?_⟩
  calc pY j ((T₁ + T₂) x) - ε
      ≤ pY j (T₁ x) + pY j (T₂ x) - ε := by
        simpa [LinearMap.add_apply] using sub_le_sub_right (map_add_le_add (pY j) (T₁ x) (T₂ x)) ε
    _ = (pY j (T₁ x) - ε / 2) + (pY j (T₂ x) - ε / 2) := by ring
    _ < c₁ * pX i₁ x + c₂ * pX i₂ x := add_lt_add hi₁ hi₂
    _ ≤ c₁ * pX i x + c₂ * pX i x :=
        add_le_add (mul_le_mul_of_nonneg_left hle₁ hc₁0.le)
          (mul_le_mul_of_nonneg_left hle₂ hc₂0.le)
    _ = (c₁ + c₂) * pX i x := by ring

/-- The negation of a q-bounded linear map is q-bounded. -/
theorem isQBoundedLinear_neg {T : X →ₗ[ℝ] Y} (h : IsQBoundedLinear pX pY T) :
    IsQBoundedLinear pX pY (-T) := by
  rw [isQBoundedLinear_iff] at h ⊢
  rcases h with ⟨c, hc⟩
  rw [isQBoundFor_iff] at hc
  refine ⟨c, isQBoundFor_iff.mpr ⟨hc.1, fun x j {ε} hε ↦ ?_⟩⟩
  simpa only [LinearMap.neg_apply, map_neg_eq_map] using hc.2 x j hε

/-- The difference of two q-bounded linear maps is q-bounded. -/
theorem isQBoundedLinear_sub {T₁ T₂ : X →ₗ[ℝ] Y}
    (h₁ : IsQBoundedLinear pX pY T₁) (h₂ : IsQBoundedLinear pX pY T₂) :
    IsQBoundedLinear pX pY (T₁ - T₂) := by
  rw [sub_eq_add_neg]
  exact isQBoundedLinear_add h₁ (isQBoundedLinear_neg h₂)

/-- Scalar multiples of a q-bounded linear map are q-bounded when `I` is nonempty. -/
theorem isQBoundedLinear_smul [Nonempty I] (c : ℝ) {T : X →ₗ[ℝ] Y}
    (h : IsQBoundedLinear pX pY T) : IsQBoundedLinear pX pY (c • T) := by
  by_cases hc : c = 0
  · subst hc; rw [zero_smul]; exact isQBoundedLinear_zero
  · rw [isQBoundedLinear_iff] at h ⊢
    rcases h with ⟨b, hb⟩
    rw [isQBoundFor_iff] at hb
    rcases hb with ⟨hb0, hb⟩
    have hcpos : 0 < |c| := abs_pos.mpr hc
    refine ⟨|c| * b, isQBoundFor_iff.mpr ⟨mul_pos hcpos hb0, fun x j {ε} hε ↦ ?_⟩⟩
    obtain ⟨i, hi⟩ := hb x j (div_pos hε hcpos)
    refine ⟨i, ?_⟩
    have hmul : |c| * (pY j (T x) - ε / |c|) < |c| * (b * pX i x) :=
      mul_lt_mul_of_pos_left hi hcpos
    have hring : |c| * (pY j (T x) - ε / |c|) = |c| * pY j (T x) - ε := by field_simp
    rw [hring] at hmul
    rw [LinearMap.smul_apply, map_smul_eq_mul, Real.norm_eq_abs, mul_assoc]
    exact hmul

end ClosureLemmas

/-- Typeclass witnessing nonemptiness of the domain seminorm index set for `p`, inferred from
either `[Nonempty I]` or `[IsQNorm p]`. -/
class IndexNonempty {I X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : SeminormFamily ℝ X I) : Prop where
  /-- Nonemptiness witness for the index type `I`. -/
  nonempty : Nonempty I

/-- Any inhabited index type `I` equips `p` with `IndexNonempty p`. -/
instance (priority := 100) IndexNonempty.of_nonempty {I X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : SeminormFamily ℝ X I) [Nonempty I] : IndexNonempty p :=
  ⟨inferInstance⟩

/-- Every q-normed seminorm family `p` satisfies `IndexNonempty p`. -/
instance (priority := 50) IndexNonempty.of_isQNorm {I X : Type*} [AddCommGroup X] [Module ℝ X]
    (p : SeminormFamily ℝ X I) [IsQNorm p] : IndexNonempty p :=
  ⟨IsQNorm.index_nonempty p⟩

/-- Bundled q-bounded real linear mappings `ℬ(X, Y)` from `(X, pX)` into `(Y, pY)`. -/
structure BoundedQLinearMap {I J X Y : Type*} [AddCommGroup X] [Module ℝ X]
    [AddCommGroup Y] [Module ℝ Y] (pX : SeminormFamily ℝ X I)
    (pY : SeminormFamily ℝ Y J) extends X →ₗ[ℝ] Y where
  /-- Proof that the underlying linear map is q-bounded. -/
  isQBoundedLinear' : IsQBoundedLinear pX pY toLinearMap

namespace BoundedQLinearMap

variable {I J X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {pX : SeminormFamily ℝ X I} {pY : SeminormFamily ℝ Y J}

/-- Extracts `IsQBoundedLinear` from a bundled `BoundedQLinearMap`. -/
theorem isQBoundedLinear (T : BoundedQLinearMap pX pY) :
    IsQBoundedLinear pX pY T.toLinearMap :=
  T.isQBoundedLinear'

/-- Injectivity of coercion to `X →ₗ[ℝ] Y`. -/
theorem toLinearMap_inj {T₁ T₂ : BoundedQLinearMap pX pY} :
    T₁.toLinearMap = T₂.toLinearMap ↔ T₁ = T₂ := by
  cases T₁; cases T₂; simp

/-- Coercion of a `BoundedQLinearMap` to a function `X → Y`. -/
instance instFunLike : FunLike (BoundedQLinearMap pX pY) X Y where
  coe T := T.toLinearMap
  coe_injective _ _ h := toLinearMap_inj.mp (DFunLike.coe_injective h)

/-- `ℝ`-linear map class structure on `BoundedQLinearMap pX pY`. -/
instance instLinearMapClass : LinearMapClass (BoundedQLinearMap pX pY) ℝ X Y where
  map_add T x y := T.toLinearMap.map_add x y
  map_smulₛₗ T c x := T.toLinearMap.map_smul c x

/-- Pointwise extensionality for `BoundedQLinearMap`. -/
@[ext]
theorem ext {T₁ T₂ : BoundedQLinearMap pX pY} (h : ∀ x : X, T₁ x = T₂ x) : T₁ = T₂ :=
  DFunLike.ext T₁ T₂ h

@[simp] theorem toLinearMap_apply (T : BoundedQLinearMap pX pY) (x : X) :
    T.toLinearMap x = T x := by rfl

/-- The zero q-bounded linear map when the domain seminorm index type is nonempty. -/
instance instZero [IndexNonempty pX] : Zero (BoundedQLinearMap pX pY) where
  zero := ⟨0, @isQBoundedLinear_zero _ _ _ _ _ _ _ _ pX pY (IndexNonempty.nonempty (p := pX))⟩

/-- Pointwise addition of q-bounded linear maps. -/
instance instAdd : Add (BoundedQLinearMap pX pY) where
  add T₁ T₂ := ⟨T₁.toLinearMap + T₂.toLinearMap,
    isQBoundedLinear_add T₁.isQBoundedLinear' T₂.isQBoundedLinear'⟩

/-- Pointwise negation of a q-bounded linear map. -/
instance instNeg : Neg (BoundedQLinearMap pX pY) where
  neg T := ⟨-T.toLinearMap, isQBoundedLinear_neg T.isQBoundedLinear'⟩

/-- Pointwise subtraction of q-bounded linear maps. -/
instance instSub : Sub (BoundedQLinearMap pX pY) where
  sub T₁ T₂ := ⟨T₁.toLinearMap - T₂.toLinearMap,
    isQBoundedLinear_sub T₁.isQBoundedLinear' T₂.isQBoundedLinear'⟩

/-- Real scalar multiplication on `BoundedQLinearMap pX pY`. -/
instance instSMulReal [IndexNonempty pX] : SMul ℝ (BoundedQLinearMap pX pY) where
  smul c T := ⟨c • T.toLinearMap,
    @isQBoundedLinear_smul _ _ _ _ _ _ _ _ pX pY (IndexNonempty.nonempty (p := pX))
      c _ T.isQBoundedLinear'⟩

/-- Additive commutative group structure on `BoundedQLinearMap pX pY`. -/
instance instAddCommGroup [IndexNonempty pX] : AddCommGroup (BoundedQLinearMap pX pY) where
  add_assoc _ _ _ := toLinearMap_inj.mp (add_assoc _ _ _)
  zero_add _ := toLinearMap_inj.mp (zero_add _)
  add_zero _ := toLinearMap_inj.mp (add_zero _)
  nsmul n T := ⟨n • T.toLinearMap, by
    have : Nonempty I := IndexNonempty.nonempty (p := pX)
    rw [← Nat.cast_smul_eq_nsmul ℝ n T.toLinearMap]
    exact isQBoundedLinear_smul (n : ℝ) T.isQBoundedLinear'⟩
  nsmul_zero _ := toLinearMap_inj.mp (zero_smul ℕ _)
  nsmul_succ n T := toLinearMap_inj.mp (succ_nsmul T.toLinearMap n)
  zsmul z T := ⟨z • T.toLinearMap, by
    have : Nonempty I := IndexNonempty.nonempty (p := pX)
    rw [← Int.cast_smul_eq_zsmul ℝ z T.toLinearMap]
    exact isQBoundedLinear_smul (z : ℝ) T.isQBoundedLinear'⟩
  zsmul_zero' _ := toLinearMap_inj.mp (zero_zsmul _)
  zsmul_succ' n T := toLinearMap_inj.mp (SubNegMonoid.zsmul_succ' n T.toLinearMap)
  zsmul_neg' n T := toLinearMap_inj.mp (SubNegMonoid.zsmul_neg' n T.toLinearMap)
  neg_add_cancel _ := toLinearMap_inj.mp (neg_add_cancel _)
  add_comm _ _ := toLinearMap_inj.mp (add_comm _ _)
  sub_eq_add_neg _ _ := toLinearMap_inj.mp (sub_eq_add_neg _ _)

/-- Real vector space structure on `BoundedQLinearMap pX pY`. -/
instance instModuleReal [IndexNonempty pX] : Module ℝ (BoundedQLinearMap pX pY) where
  one_smul _ := toLinearMap_inj.mp (one_smul ℝ _)
  mul_smul _ _ _ := toLinearMap_inj.mp (mul_smul _ _ _)
  smul_zero _ := toLinearMap_inj.mp (smul_zero _)
  smul_add _ _ _ := toLinearMap_inj.mp (smul_add _ _ _)
  add_smul _ _ _ := toLinearMap_inj.mp (add_smul _ _ _)
  zero_smul _ := toLinearMap_inj.mp (zero_smul ℝ _)

@[simp] theorem coe_zero [IndexNonempty pX] :
    ((0 : BoundedQLinearMap pX pY) : X → Y) = 0 := by rfl
@[simp] theorem coe_add (T₁ T₂ : BoundedQLinearMap pX pY) :
    ((T₁ + T₂ : BoundedQLinearMap pX pY) : X → Y) = T₁ + T₂ := by rfl
@[simp] theorem coe_neg (T : BoundedQLinearMap pX pY) :
    ((-T : BoundedQLinearMap pX pY) : X → Y) = -T := by rfl
@[simp] theorem coe_sub (T₁ T₂ : BoundedQLinearMap pX pY) :
    ((T₁ - T₂ : BoundedQLinearMap pX pY) : X → Y) = T₁ - T₂ := by rfl
@[simp] theorem coe_smul [IndexNonempty pX] (c : ℝ) (T : BoundedQLinearMap pX pY) :
    ((c • T : BoundedQLinearMap pX pY) : X → Y) = c • (T : X → Y) := by rfl

theorem zero_apply [IndexNonempty pX] (x : X) : (0 : BoundedQLinearMap pX pY) x = 0 := by simp
theorem add_apply (T₁ T₂ : BoundedQLinearMap pX pY) (x : X) :
    (T₁ + T₂) x = T₁ x + T₂ x := by simp
theorem neg_apply (T : BoundedQLinearMap pX pY) (x : X) : (-T) x = -T x := by simp
theorem sub_apply (T₁ T₂ : BoundedQLinearMap pX pY) (x : X) :
    (T₁ - T₂) x = T₁ x - T₂ x := by simp
theorem smul_apply [IndexNonempty pX] (c : ℝ) (T : BoundedQLinearMap pX pY) (x : X) :
    (c • T) x = c • T x := by simp

end BoundedQLinearMap

section OpQNorm

variable {I J X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
  {pX : SeminormFamily ℝ X I} {pY : SeminormFamily ℝ Y J}

private lemma unitBall_scaling [IsQNorm pX] (x : X) :
    ∃ M : ℝ, 0 < M ∧ (1 / M) • x ∈ unitBall pX := by
  let M : ℝ := max (qnorm pX x) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  refine ⟨M, hM, mem_unitBall_iff.mpr fun i ↦ ?_⟩
  rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM), one_div_mul_eq_div,
    div_le_one hM]
  exact (apply_le_qnorm (p := pX) x i).trans (le_max_left _ _)

/-- Standard operator q-norm `T ↦ pY j (T x.1)` on `ℬ(X, Y)` indexed by `unitBall pX × J`. -/
noncomputable def opQNormFamily (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J)
    [IndexNonempty pX] :
    SeminormFamily ℝ (BoundedQLinearMap pX pY) (unitBall pX × J) :=
  fun idx ↦
    { toFun := fun T ↦ pY idx.2 (T idx.1.1)
      map_zero' := by simp
      add_le' := fun T₁ T₂ ↦ by
        simp only [BoundedQLinearMap.add_apply]
        exact map_add_le_add (pY idx.2) _ _
      neg' := fun T ↦ by
        simp only [BoundedQLinearMap.neg_apply]
        exact map_neg_eq_map (pY idx.2) _
      smul' := fun c T ↦ by
        simp only [BoundedQLinearMap.smul_apply]
        exact map_smul_eq_mul (pY idx.2) c (T idx.1.1) }

@[simp] theorem opQNormFamily_apply (pX : SeminormFamily ℝ X I) (pY : SeminormFamily ℝ Y J)
    [IndexNonempty pX] (idx : unitBall pX × J) (T : BoundedQLinearMap pX pY) :
    opQNormFamily pX pY idx T = pY idx.2 (T idx.1.1) := by rfl

/-- When `(X, pX)` and `(Y, pY)` are q-normed spaces, `(ℬ(X, Y), opQNormFamily pX pY)` is a
q-normed space. -/
instance instIsQNormOpQNormFamily [IsQNorm pX] [IsQNorm pY] :
    IsQNorm (opQNormFamily pX pY) where
  nonempty_index :=
    let ⟨j₀⟩ := IsQNorm.index_nonempty pY
    ⟨⟨⟨0, zero_mem_unitBall pX⟩, j₀⟩⟩
  bddAbove_range T := by
    have hT := T.isQBoundedLinear'
    rw [isQBoundedLinear_iff] at hT
    rcases hT with ⟨c, hc⟩
    rw [isQBoundFor_iff] at hc
    rcases hc with ⟨hc0, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨⟨x, j⟩, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨i, hi⟩ := hc x.1 j hε
    have hle : c * pX i x.1 ≤ c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp x.2 i) hc0.le
    rw [BoundedQLinearMap.toLinearMap_apply] at hi
    change pY j (T x.1) < c + ε
    linarith
  eq_zero_of_forall_apply_eq_zero T hT := by
    ext x
    rw [BoundedQLinearMap.zero_apply]
    obtain ⟨M, hM, hz⟩ := unitBall_scaling (pX := pX) x
    rw [eq_zero_iff_forall_apply_eq_zero (p := pY)]
    intro j
    have h0 : pY j (T ((1 / M) • x)) = 0 := hT ⟨⟨(1 / M) • x, hz⟩, j⟩
    rw [map_smul, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hM),
      mul_eq_zero] at h0
    exact h0.resolve_left (one_div_pos.mpr hM).ne'

/-- Classical operator-norm characterization: `qnorm (opQNormFamily pX pY) T` equals
`⨆ x : unitBall pX, qnorm pY (T x.1)`. -/
theorem qnorm_opQNormFamily_eq_iSup_qnorm [IsQNorm pX] [IsQNorm pY]
    (T : BoundedQLinearMap pX pY) :
    qnorm (opQNormFamily pX pY) T = ⨆ x : unitBall pX, qnorm pY (T x.1) := by
  have : Nonempty (unitBall pX) := ⟨⟨0, zero_mem_unitBall pX⟩⟩
  have hbdd : BddAbove (Set.range fun x : unitBall pX ↦ qnorm pY (T x.1)) := by
    have hT := T.isQBoundedLinear'
    rw [isQBoundedLinear_iff] at hT
    rcases hT with ⟨c, hc⟩
    rw [isQBoundFor_iff] at hc
    rcases hc with ⟨hc0, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine qnorm_le_iff.mpr fun j ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨i, hi⟩ := hc x.1 j hε
    rw [BoundedQLinearMap.toLinearMap_apply] at hi
    have hle : c * pX i x.1 ≤ c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp x.2 i) hc0.le
    linarith
  refine le_antisymm ?_ ?_
  · refine qnorm_le_iff.mpr fun ⟨x, j⟩ ↦ ?_
    rw [opQNormFamily_apply]
    exact (apply_le_qnorm (p := pY) (T x.1) j).trans (le_ciSup hbdd x)
  · refine ciSup_le fun x ↦ qnorm_le_iff.mpr fun j ↦ ?_
    simpa only [opQNormFamily_apply] using
      apply_le_qnorm (p := opQNormFamily pX pY) T (x, j)

end OpQNorm

end BoundedQLinearMap

/-! ### 2. Dual `X*`, Second Dual `X**`, Locally Convex Topology & Natural Embedding -/

section DualAndBidual

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- The dual q-normed space `X* := ℬ(X, ℝ)` of bounded real linear functionals on `(X, p)`. -/
abbrev DualQSpace (p : SeminormFamily ℝ X I) : Type _ :=
  BoundedQLinearMap p (normQNormFamily ℝ)

/-- Standard unit-ball-indexed seminorm family `(u ↦ |u x.1|)_{x ∈ B_X}` on `X*`. -/
noncomputable def dualQNormFamily (p : SeminormFamily ℝ X I)
    [IndexNonempty p] :
    SeminormFamily ℝ (DualQSpace p) (unitBall p) :=
  fun x ↦
    { toFun := fun u ↦ |u x.1|
      map_zero' := by simp
      add_le' := fun u v ↦ by
        simp only [BoundedQLinearMap.add_apply]
        exact abs_add_le _ _
      neg' := fun u ↦ by simp only [BoundedQLinearMap.neg_apply, abs_neg]
      smul' := fun c u ↦ by
        simp only [BoundedQLinearMap.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs] }

@[simp] theorem dualQNormFamily_apply (p : SeminormFamily ℝ X I)
    [IndexNonempty p] (x : unitBall p) (u : DualQSpace p) :
    dualQNormFamily p x u = |u x.1| := by rfl

/-- When `(X, p)` is a q-normed space, `(X*, dualQNormFamily p)` is a q-normed space. -/
instance instIsQNormDualQNormFamily [IsQNorm p] : IsQNorm (dualQNormFamily p) where
  nonempty_index := ⟨⟨0, zero_mem_unitBall p⟩⟩
  bddAbove_range u := by
    have hu := u.isQBoundedLinear'
    rw [isQBoundedLinear_iff] at hu
    rcases hu with ⟨c, hc⟩
    rw [isQBoundFor_iff] at hc
    rcases hc with ⟨hc0, hc⟩
    refine ⟨c, ?_⟩
    rintro _ ⟨x, rfl⟩
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨i, hi⟩ := hc x.1 () hε
    rw [normQNormFamily_apply, BoundedQLinearMap.toLinearMap_apply, Real.norm_eq_abs] at hi
    have hle : c * p i x.1 ≤ c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp x.2 i) hc0.le
    change |u x.1| < c + ε
    linarith
  eq_zero_of_forall_apply_eq_zero u hu := by
    ext x
    rw [BoundedQLinearMap.zero_apply]
    obtain ⟨M, hM, hz⟩ := unitBall_scaling (pX := p) x
    have h0 : |u ((1 / M) • x)| = 0 := hu ⟨(1 / M) • x, hz⟩
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hM), mul_eq_zero,
      abs_eq_zero] at h0
    exact h0.resolve_left (one_div_pos.mpr hM).ne'

/-- Explicit supremum formula `qnorm (dualQNormFamily p) u = ⨆ x : unitBall p, |u x.1|`. -/
theorem qnorm_dualQNormFamily_eq_iSup (p : SeminormFamily ℝ X I)
    [IndexNonempty p] (u : DualQSpace p) :
    qnorm (dualQNormFamily p) u = ⨆ x : unitBall p, |u x.1| := by
  simp [qnorm_def]

/-- Pointwise evaluation bound `|u x| ≤ qnorm (dualQNormFamily p) u * qnorm p x`. -/
theorem abs_apply_le_qnorm_mul_qnorm [IsQNorm p] (u : DualQSpace p) (x : X) :
    |u x| ≤ qnorm (dualQNormFamily p) u * qnorm p x := by
  by_cases hx : x = 0
  · subst hx; simp
  · have hpos : 0 < qnorm p x := qnorm_pos_iff.mpr hx
    let z : X := (qnorm p x)⁻¹ • x
    have hz : z ∈ unitBall p := by
      rw [mem_unitBall_iff]
      intro i
      dsimp [z]
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos)]
      exact (inv_mul_le_one₀ hpos).mpr (apply_le_qnorm x i)
    have huz : |u z| ≤ qnorm (dualQNormFamily p) u := by
      simpa only [dualQNormFamily_apply] using
        apply_le_qnorm (p := dualQNormFamily p) u ⟨z, hz⟩
    have hx_eq : x = qnorm p x • z := by
      dsimp [z]; rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    calc |u x| = |u (qnorm p x • z)| := by rw [← hx_eq]
      _ = qnorm p x * |u z| := by rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hpos]
      _ ≤ qnorm p x * qnorm (dualQNormFamily p) u :=
          mul_le_mul_of_nonneg_left huz hpos.le
      _ = qnorm (dualQNormFamily p) u * qnorm p x := mul_comm _ _

/-- Standard pointwise seminorm family `(u ↦ |u x|)_{x ∈ X}` defining the weak-* locally convex
topology on `X*`. -/
noncomputable def pointwiseDualSeminormFamily (p : SeminormFamily ℝ X I)
    [IndexNonempty p] :
    SeminormFamily ℝ (DualQSpace p) X :=
  fun x ↦
    { toFun := fun u ↦ |u x|
      map_zero' := by simp
      add_le' := fun u v ↦ by
        simp only [BoundedQLinearMap.add_apply]
        exact abs_add_le _ _
      neg' := fun u ↦ by simp only [BoundedQLinearMap.neg_apply, abs_neg]
      smul' := fun c u ↦ by
        simp only [BoundedQLinearMap.smul_apply, smul_eq_mul, abs_mul, Real.norm_eq_abs] }

@[simp] theorem pointwiseDualSeminormFamily_apply (p : SeminormFamily ℝ X I)
    [IndexNonempty p] (x : X) (u : DualQSpace p) :
    pointwiseDualSeminormFamily p x u = |u x| := by rfl

/-- The unit-ball seminorms `(‖·‖_x)_{x ∈ B_X}` define the same locally convex topology on `X*` as
the full pointwise seminorms `(‖·‖_x)_{x ∈ X}`. -/
theorem locConvexTopology_dualQNormFamily_eq [IsQNorm p] :
    locConvexTopology (dualQNormFamily p) =
      locConvexTopology (pointwiseDualSeminormFamily p) := by
  let τ₁ : TopologicalSpace (DualQSpace p) := locConvexTopology (dualQNormFamily p)
  let τ₂ : TopologicalSpace (DualQSpace p) := locConvexTopology (pointwiseDualSeminormFamily p)
  have h₁ : @WithSeminorms ℝ (DualQSpace p) (unitBall p) _ _ _ (dualQNormFamily p) τ₁ :=
    withSeminorms_locConvexTopology _
  have h₂ : @WithSeminorms ℝ (DualQSpace p) X _ _ _ (pointwiseDualSeminormFamily p) τ₂ :=
    withSeminorms_locConvexTopology _
  have hb₁₂ : Seminorm.IsBounded (dualQNormFamily p) (pointwiseDualSeminormFamily p)
      (LinearMap.id : DualQSpace p →ₗ[ℝ] DualQSpace p) := by
    refine Seminorm.IsBounded.of_real fun x ↦ ?_
    obtain ⟨M, hM, hz⟩ := unitBall_scaling (pX := p) x
    refine ⟨{⟨(1 / M) • x, hz⟩}, M, fun u ↦ ?_⟩
    simp only [Finset.sup_singleton, LinearMap.id_coe, id_eq,
      pointwiseDualSeminormFamily_apply, dualQNormFamily_apply]
    rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hM)]
    have hring : M * (1 / M * |u x|) = |u x| := by field_simp
    linarith
  have hb₂₁ : Seminorm.IsBounded (pointwiseDualSeminormFamily p) (dualQNormFamily p)
      (LinearMap.id : DualQSpace p →ₗ[ℝ] DualQSpace p) := by
    refine Seminorm.IsBounded.of_real fun x ↦ ⟨{x.1}, 1, fun u ↦ ?_⟩
    simp [Finset.sup_singleton]
  have hc₁₂ : @Continuous (DualQSpace p) (DualQSpace p) τ₁ τ₂ id :=
    WithSeminorms.continuous_of_isBounded (hp := h₁) (hq := h₂) LinearMap.id hb₁₂
  have hc₂₁ : @Continuous (DualQSpace p) (DualQSpace p) τ₂ τ₁ id :=
    WithSeminorms.continuous_of_isBounded (hp := h₂) (hq := h₁) LinearMap.id hb₂₁
  exact le_antisymm ((@continuous_id_iff_le (DualQSpace p) τ₁ τ₂).mp hc₁₂)
    ((@continuous_id_iff_le (DualQSpace p) τ₂ τ₁).mp hc₂₁)

/-- Every unit-ball element of `X*` is nonempty, giving automatic index nonemptiness for `X**`. -/
instance instNonemptyUnitBall (p : SeminormFamily ℝ X I) : Nonempty (unitBall p) :=
  ⟨⟨0, zero_mem_unitBall p⟩⟩

/-- The second dual q-normed space `X** := (X*)*`. -/
abbrev DoubleDualQSpace (p : SeminormFamily ℝ X I) [IndexNonempty p] :
    Type _ :=
  DualQSpace (dualQNormFamily p)

/-- Standard q-norm on `X**`, indexed by the unit ball of `X*`. -/
noncomputable abbrev bidualQNormFamily (p : SeminormFamily ℝ X I)
    [IndexNonempty p] :
    SeminormFamily ℝ (DoubleDualQSpace p) (unitBall (dualQNormFamily p)) :=
  dualQNormFamily (dualQNormFamily p)

/-- When `(X, p)` is a q-normed space, `(X**, bidualQNormFamily p)` is a q-normed space. -/
instance instIsQNormBidualQNormFamily [IsQNorm p] : IsQNorm (bidualQNormFamily p) :=
  instIsQNormDualQNormFamily

/-- The natural linear embedding `x ↦ (u ↦ u x)` from `(X, p)` into `X**`. -/
noncomputable def evalDoubleDual (p : SeminormFamily ℝ X I) [IsQNorm p] :
    X →ₗ[ℝ] DoubleDualQSpace p where
  toFun x :=
    { toFun := fun u ↦ u x
      map_add' := fun u v ↦ by simp
      map_smul' := fun c u ↦ by simp
      isQBoundedLinear' := by
        rw [isQBoundedLinear_iff]
        obtain ⟨M, hM, hz⟩ := unitBall_scaling (pX := p) x
        refine ⟨M, isQBoundFor_iff.mpr ⟨hM, fun u () {ε} hε ↦ ⟨⟨(1 / M) • x, hz⟩, ?_⟩⟩⟩
        rw [normQNormFamily_apply, Real.norm_eq_abs, dualQNormFamily_apply, LinearMap.coe_mk,
          AddHom.coe_mk, map_smul, smul_eq_mul, abs_mul, abs_of_pos (one_div_pos.mpr hM)]
        have hring : M * (1 / M * |u x|) = |u x| := by field_simp
        linarith }
  map_add' x y := by
    ext u
    change u (x + y) = u x + u y
    exact map_add u x y
  map_smul' c x := by
    ext u
    change u (c • x) = c * u x
    rw [map_smul, smul_eq_mul]

@[simp] theorem evalDoubleDual_apply [IsQNorm p] (x : X) (u : DualQSpace p) :
    evalDoubleDual p x u = u x := by rfl

/-- Image `Ŝ` of a subset `S ⊆ X` under the natural embedding into `X**`. -/
noncomputable def hatImage (p : SeminormFamily ℝ X I) [IsQNorm p] (S : Set X) :
    Set (DoubleDualQSpace p) :=
  evalDoubleDual p '' S

@[simp, grind =] theorem mem_hatImage_iff [IsQNorm p] {S : Set X}
    {φ : DoubleDualQSpace p} :
    φ ∈ hatImage p S ↔ ∃ x ∈ S, evalDoubleDual p x = φ := by rfl

/-- Every functional `u ∈ B_{X*}` has `1` as a constructive q-bound on `(X, p)`. -/
theorem isQBoundFor_one_of_mem_unitBall_dual [IsQNorm p] {u : DualQSpace p}
    (hu : u ∈ unitBall (dualQNormFamily p)) :
    IsQBoundFor p (normQNormFamily ℝ) u.toLinearMap 1 := by
  rw [isQBoundFor_iff]
  refine ⟨one_pos, fun x () {ε} hε ↦ ?_⟩
  rw [normQNormFamily_apply, BoundedQLinearMap.toLinearMap_apply, Real.norm_eq_abs]
  have hle : |u x| ≤ qnorm p x := by
    have hq := (abs_apply_le_qnorm_mul_qnorm u x).trans
      (mul_le_mul_of_nonneg_right (mem_unitBall_iff_qnorm_le_one.mp hu) (qnorm_nonneg p x))
    simpa only [one_mul] using hq
  obtain ⟨i, hi⟩ := lt_qnorm_iff.mp (sub_lt_self (qnorm p x) hε)
  exact ⟨i, by linarith⟩

/-- Uniform seminorm bound on the natural image `x̂` in `X**`. -/
theorem bidualQNorm_evalDoubleDual_le [IsQNorm p] {x : X} {c : ℝ} (hc : ∀ i : I, p i x ≤ c)
    (u : unitBall (dualQNormFamily p)) :
    bidualQNormFamily p u (evalDoubleDual p x) ≤ c := by
  rw [dualQNormFamily_apply, evalDoubleDual_apply]
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  obtain ⟨i, hi⟩ := (isQBoundFor_iff.mp (isQBoundFor_one_of_mem_unitBall_dual u.2)).2 x () hε
  rw [normQNormFamily_apply, BoundedQLinearMap.toLinearMap_apply, Real.norm_eq_abs, one_mul] at hi
  linarith [hc i]

/-- Normable-element bound `‖x̂‖_u ≤ ‖x‖` for all `u ∈ B_{X*}`. -/
theorem bidualQNorm_evalDoubleDual_le_qnorm [IsQNorm p] {x : X} (hx : IsNormable p x)
    (u : unitBall (dualQNormFamily p)) :
    bidualQNormFamily p u (evalDoubleDual p x) ≤ qnorm p x :=
  bidualQNorm_evalDoubleDual_le (fun i ↦ hx.apply_le_qnorm i) u

end DualAndBidual

/-! ### 3. Kernel Locatedness & Normability of Dual Functionals -/

section KernelLocatedness

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- Scaling equivalence relating q-distance to `ker u` with scaled image membership. -/
theorem exists_ker_forall_sub_lt_iff (p : SeminormFamily ℝ X I) (u : X →ₗ[ℝ] ℝ) (a : X)
    {t : ℝ} (ht : 0 < t) :
    (∃ y ∈ LinearMap.ker u, ∀ i : I, p i (a - y) < t) ↔
      u a ∈ (t • ·) '' (u '' {z : X | ∀ i : I, p i z < 1}) := by
  constructor
  · rintro ⟨y, hy, hlt⟩
    refine ⟨u (t⁻¹ • (a - y)), ⟨t⁻¹ • (a - y), fun i ↦ ?_, rfl⟩, ?_⟩
    · rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      simpa only [inv_mul_eq_div, div_lt_one ht] using hlt i
    · dsimp only
      rw [smul_eq_mul, map_smul, map_sub, LinearMap.mem_ker.mp hy, sub_zero, smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ ht.ne', one_mul]
  · rintro ⟨_, ⟨z, hz, rfl⟩, hua⟩
    refine ⟨a - t • z, ?_, fun i ↦ ?_⟩
    · dsimp only at hua
      rw [smul_eq_mul] at hua
      rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul]
      linarith
    · rw [sub_sub_cancel, map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos ht]
      simpa only [mul_one] using mul_lt_mul_of_pos_left (hz i) ht

/-- A nonzero normable functional `u ∈ X*` has strictly positive q-norm, and `qnorm _ u` is a
constructive q-bound for `u`. -/
theorem qnorm_pos_and_isQBoundFor_of_ne_zero [IsQNorm p] {u : DualQSpace p} (hu0 : u ≠ 0)
    (hu : IsNormable (dualQNormFamily p) u) :
    0 < qnorm (dualQNormFamily p) u ∧
      IsQBoundFor p (normQNormFamily ℝ) u.toLinearMap (qnorm (dualQNormFamily p) u) := by
  have hpos : 0 < qnorm (dualQNormFamily p) u := qnorm_pos_iff.mpr hu0
  refine ⟨hpos, isQBoundFor_iff.mpr ⟨hpos, fun x () {ε} hε ↦ ?_⟩⟩
  rw [normQNormFamily_apply, BoundedQLinearMap.toLinearMap_apply, Real.norm_eq_abs]
  have hle_mul : |u x| ≤ qnorm (dualQNormFamily p) u * qnorm p x := by
    by_cases hx : x = 0
    · subst hx; simp
    · have hxpos : 0 < qnorm p x := qnorm_pos_iff.mpr hx
      let z : X := (qnorm p x)⁻¹ • x
      have hz : z ∈ unitBall p := mem_unitBall_iff.mpr fun i ↦ by
        dsimp [z]
        rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hxpos)]
        exact (inv_mul_le_one₀ hxpos).mpr (apply_le_qnorm x i)
      have huz : |u z| ≤ qnorm (dualQNormFamily p) u := by
        simpa only [dualQNormFamily_apply] using hu.apply_le_qnorm ⟨z, hz⟩
      have hx_eq : x = qnorm p x • z := by
        dsimp [z]; rw [smul_smul, mul_inv_cancel₀ hxpos.ne', one_smul]
      calc |u x| = |u (qnorm p x • z)| := by rw [← hx_eq]
        _ = qnorm p x * |u z| := by rw [map_smul, smul_eq_mul, abs_mul, abs_of_pos hxpos]
        _ ≤ qnorm p x * qnorm (dualQNormFamily p) u :=
            mul_le_mul_of_nonneg_left huz hxpos.le
        _ = qnorm (dualQNormFamily p) u * qnorm p x := mul_comm _ _
  obtain ⟨i, hi⟩ := lt_qnorm_iff.mp (sub_lt_self (qnorm p x) (div_pos hε hpos))
  refine ⟨i, ?_⟩
  have hmul := mul_lt_mul_of_pos_left hi hpos
  have hring : qnorm (dualQNormFamily p) u * (qnorm p x - ε / qnorm (dualQNormFamily p) u) =
      qnorm (dualQNormFamily p) u * qnorm p x - ε := by field_simp
  linarith

/-- A nonzero functional `u ∈ X*` is normable iff `ker u` is located in `X`. -/
theorem isNormable_dual_iff_isQLocated_ker [IsQNorm p] {u : DualQSpace p} (hu0 : u ≠ 0) :
    IsNormable (dualQNormFamily p) u ↔ IsQLocated p (LinearMap.ker u.toLinearMap) := by
  constructor
  · intro hu
    obtain ⟨hqpos, hqb⟩ := qnorm_pos_and_isQBoundFor_of_ne_zero hu0 hu
    set U : ℝ := qnorm (dualQNormFamily p) u
    rw [isQLocated_iff]
    refine ⟨⟨0, LinearMap.mem_ker.mpr (map_zero _)⟩, fun a α β hαβ ↦ ?_⟩
    set δ : ℝ := (β - α) / 2
    have hδpos : 0 < δ := half_pos (sub_pos.mpr hαβ)
    rcases lt_or_ge ((α + δ) * U) |u a| with hgt | hle
    · refine Or.inl fun y hy ↦ ?_
      have hy0 : u y = 0 := LinearMap.mem_ker.mp hy
      have hsub_u : u (a - y) = u a := by rw [map_sub, hy0, sub_zero]
      obtain ⟨i, hi⟩ := (isQBoundFor_iff.mp hqb).2 (a - y) () (mul_pos hδpos hqpos)
      rw [normQNormFamily_apply, BoundedQLinearMap.toLinearMap_apply, Real.norm_eq_abs,
        hsub_u] at hi
      refine ⟨i, lt_of_mul_lt_mul_left (lt_trans ?_ hi) hqpos.le⟩
      have hring : U * α = (α + δ) * U - δ * U := by dsimp [δ]; ring
      linarith
    · have hβ_gt : |u a| < β * U := by
        have hlt : (α + δ) * U < β * U := mul_lt_mul_of_pos_right (by dsimp [δ]; linarith) hqpos
        exact hle.trans_lt hlt
      have hβpos : 0 < β := by nlinarith [abs_nonneg (u a)]
      have hdiv_lt : |u a| / β < U := (div_lt_iff₀ hβpos).mpr (by linarith)
      set ε : ℝ := min (U / 2) ((U - |u a| / β) / 2)
      have hεpos : 0 < ε := lt_min (half_pos hqpos) (half_pos (sub_pos.mpr hdiv_lt))
      have hε_lt_U : ε < U := (min_le_left _ _).trans_lt (half_lt_self hqpos)
      have hUε_pos : 0 < U - ε := sub_pos.mpr hε_lt_U
      have hlt_norm : |u a| < β * (U - ε) := by
        have hε_le : ε ≤ (U - |u a| / β) / 2 := min_le_right _ _
        have h1 : |u a| / β < U - ε := by linarith
        have h2 := (div_lt_iff₀ hβpos).mp h1
        linarith
      obtain ⟨x, hx⟩ := lt_qnorm_iff.mp (sub_lt_self U hεpos)
      rw [dualQNormFamily_apply] at hx
      let sgn : ℝ := if 0 ≤ u x.1 then 1 else -1
      let x' : X := sgn • x.1
      have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
      have hx'_ball : x' ∈ unitBall p := smul_mem_unitBall (by rw [Real.norm_eq_abs, hsgn_abs]) x.2
      have hx'_u : u x' = |u x.1| := by
        dsimp [x', sgn]; split_ifs with h
        · rw [one_smul, abs_of_nonneg h]
        · rw [neg_one_smul, map_neg, abs_of_neg (not_le.mp h)]
      have hx'_pos : 0 < u x' := hUε_pos.trans (hx'_u ▸ hx)
      let z : X := a - (u a / u x') • x'
      refine Or.inr ⟨z, ?_, fun i ↦ ?_⟩
      · rw [SetLike.mem_coe, LinearMap.mem_ker, BoundedQLinearMap.toLinearMap_apply, map_sub,
          map_smul, smul_eq_mul, div_mul_cancel₀ _ hx'_pos.ne', sub_self]
      · rw [show a - z = (u a / u x') • x' by dsimp [z]; abel, map_smul_eq_mul, Real.norm_eq_abs,
          abs_div, abs_of_pos hx'_pos]
        have h1 : |u a| / u x' * p i x' ≤ |u a| / u x' := by
          simpa only [mul_one] using
            mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp hx'_ball i)
              (div_nonneg (abs_nonneg _) hx'_pos.le)
        have h2 : |u a| / u x' < β := by
          rw [div_lt_iff₀ hx'_pos]
          exact hlt_norm.trans (mul_lt_mul_of_pos_left (hx'_u ▸ hx) hβpos)
        exact h1.trans_lt h2
  · intro hker
    have hex_ne : ∃ w : X, u w ≠ 0 := by
      by_contra! hzero
      exact hu0 (BoundedQLinearMap.ext fun w ↦ hzero w)
    obtain ⟨w, hw⟩ := hex_ne
    let x₀ : X := (u w)⁻¹ • w
    have hx₀ : u x₀ = 1 := by dsimp [x₀]; rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hw]
    rw [isNormable_iff]
    refine exists_isLUB_of_isOrderLocatedAbove
      ⟨_, ⟨⟨0, zero_mem_unitBall p⟩, rfl⟩⟩
      (IsQNorm.bddAbove_range (p := dualQNormFamily p) u) ?_
    rw [isOrderLocatedAbove_iff]
    intro α β hαβ
    by_cases hα : α < 0
    · exact Or.inr ⟨_, ⟨⟨0, zero_mem_unitBall p⟩, rfl⟩, by
        dsimp only; rw [dualQNormFamily_apply]; simpa using hα⟩
    · have hα0 : 0 ≤ α := not_lt.mp hα
      have hβ0 : 0 < β := lt_of_le_of_lt hα0 hαβ
      let s : ℝ := (α + β) / 2
      have hsα : α < s := by dsimp [s]; linarith
      have hsβ : s < β := by dsimp [s]; linarith
      have hs0 : 0 < s := lt_of_le_of_lt hα0 hsα
      have hrecip : 1 / β < 1 / s := one_div_lt_one_div_of_lt hs0 hsβ
      rcases (isQLocated_iff.mp hker).2 x₀ (1 / β) (1 / s) hrecip with hgt | ⟨y', hy', hlt⟩
      · refine Or.inl ?_
        rintro _ ⟨x, rfl⟩
        dsimp only
        rw [dualQNormFamily_apply]
        by_cases hux : u x.1 = 0
        · simpa [hux] using hβ0
        · have hy_ker : x₀ - (u x.1)⁻¹ • x.1 ∈ LinearMap.ker u.toLinearMap := by
            rw [LinearMap.mem_ker, BoundedQLinearMap.toLinearMap_apply]
            simp only [x₀, map_sub, map_smul, smul_eq_mul, inv_mul_cancel₀ hw,
              inv_mul_cancel₀ hux, sub_self]
          obtain ⟨i, hi⟩ := hgt _ hy_ker
          rw [sub_sub_cancel, map_smul_eq_mul, Real.norm_eq_abs, abs_inv] at hi
          have hinv : 1 / β < |u x.1|⁻¹ := lt_of_lt_of_le hi (by
            simpa only [mul_one] using
              mul_le_mul_of_nonneg_left (mem_unitBall_iff.mp x.2 i)
                (inv_nonneg.mpr (abs_nonneg _)))
          rw [one_div] at hinv
          exact (inv_lt_inv₀ hβ0 (abs_pos.mpr hux)).mp hinv
      · refine Or.inr ?_
        let z : X := s • (x₀ - y')
        have hz_ball : z ∈ unitBall p := mem_unitBall_iff.mpr fun i ↦ by
          dsimp [z]
          rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos hs0]
          have hmul : s * p i (x₀ - y') < s * (1 / s) := mul_lt_mul_of_pos_left (hlt i) hs0
          rw [mul_one_div_cancel hs0.ne'] at hmul
          exact hmul.le
        refine ⟨_, ⟨⟨z, hz_ball⟩, rfl⟩, ?_⟩
        dsimp only
        rw [dualQNormFamily_apply]
        have hy0 : u y' = 0 := LinearMap.mem_ker.mp hy'
        have huz : u z = s := by
          dsimp [z]
          rw [map_smul, map_sub, hy0, sub_zero, hx₀, smul_eq_mul, mul_one]
        rw [huz, abs_of_pos hs0]
        exact hsα

end KernelLocatedness

/-! ### 4. Uniform Convexity & Strong Uniqueness of Norm-Attaining Functionals -/

section UniformConvexity

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- `δ` is a uniform-convexity associate number for `ε` on `(X, p)` if `0 < δ < 1` and any
`x, y ∈ B_X` with `p i (x - y) > ε` for some `i` satisfy `p i ((1 / 2) • (x + y)) < 1 - δ`
for all `i`. -/
def IsUCAssociate (p : SeminormFamily ℝ X I) (ε δ : ℝ) : Prop :=
  0 < δ ∧ δ < 1 ∧
    ∀ x ∈ unitBall p, ∀ y ∈ unitBall p, (∃ i : I, ε < p i (x - y)) →
      ∀ i : I, p i ((1 / 2 : ℝ) • (x + y)) < 1 - δ

theorem isUCAssociate_def (p : SeminormFamily ℝ X I) (ε δ : ℝ) :
    IsUCAssociate p ε δ = (0 < δ ∧ δ < 1 ∧
      ∀ x ∈ unitBall p, ∀ y ∈ unitBall p, (∃ i : I, ε < p i (x - y)) →
        ∀ i : I, p i ((1 / 2 : ℝ) • (x + y)) < 1 - δ) := by rfl

@[simp, grind =] theorem isUCAssociate_iff {ε δ : ℝ} :
    IsUCAssociate p ε δ ↔ 0 < δ ∧ δ < 1 ∧
      ∀ x ∈ unitBall p, ∀ y ∈ unitBall p, (∃ i : I, ε < p i (x - y)) →
        ∀ i : I, p i ((1 / 2 : ℝ) • (x + y)) < 1 - δ := by rfl

/-- A q-normed space `(X, p)` is uniformly convex if every `ε > 0` admits a uc-associate
number `δ`. -/
class IsUniformlyConvexQNormed (p : SeminormFamily ℝ X I) : Prop where
  /-- Existence of a uc-associate number for every `ε > 0`. -/
  exists_ucAssociate : ∀ {ε : ℝ}, 0 < ε → ∃ δ : ℝ, IsUCAssociate p ε δ

/-- Quantitative midpoint-modulus estimate: points in `B_X` nearly maximizing a nonzero normable
functional `u ∈ X*` are uniformly close in every seminorm. Completeness and full uniform convexity
are not needed beyond the given uc-associate `δ`. -/
theorem apply_sub_lt_of_ucAssociate_of_sub_apply_lt [IsQNorm p] {u : DualQSpace p}
    (hu0 : u ≠ 0) (hu : IsNormable (dualQNormFamily p) u) {ε δ : ℝ} (hε : 0 < ε)
    (hδ : IsUCAssociate p (ε / 2) δ) {x y : X} (hx : x ∈ unitBall p) (hy : y ∈ unitBall p)
    (hux : qnorm (dualQNormFamily p) u - u x < (δ / 3) * qnorm (dualQNormFamily p) u)
    (huy : qnorm (dualQNormFamily p) u - u y < (δ / 3) * qnorm (dualQNormFamily p) u)
    (i : I) : p i (x - y) < ε := by
  obtain ⟨hqpos, hqb⟩ := qnorm_pos_and_isQBoundFor_of_ne_zero hu0 hu
  set U : ℝ := qnorm (dualQNormFamily p) u
  have hδpos : 0 < δ := hδ.1
  obtain ⟨i₀, hi₀⟩ := (isQBoundFor_iff.mp hqb).2 ((1 / 2 : ℝ) • (x + y)) ()
    (mul_pos (div_pos hδpos (by norm_num : (0 : ℝ) < 3)) hqpos)
  rw [normQNormFamily_apply, BoundedQLinearMap.toLinearMap_apply, Real.norm_eq_abs,
    map_smul, map_add, smul_eq_mul] at hi₀
  have hmid_gt : U * (1 - δ) < U * p i₀ ((1 / 2 : ℝ) • (x + y)) := by
    have hux_gt : (1 - δ / 3) * U < u x := by linarith
    have huy_gt : (1 - δ / 3) * U < u y := by linarith
    have hsum : (1 - δ / 3) * U < 1 / 2 * (u x + u y) := by linarith
    have habs : 1 / 2 * (u x + u y) ≤ |1 / 2 * (u x + u y)| := le_abs_self _
    have hδ_lt : (1 - δ) * U < (1 - 2 * δ / 3) * U := by
      have : (1 - δ) * U + (δ / 3) * U = (1 - 2 * δ / 3) * U := by ring
      linarith [mul_pos (div_pos hδpos (by norm_num : (0 : ℝ) < 3)) hqpos]
    linarith
  have hi₀_gt : 1 - δ < p i₀ ((1 / 2 : ℝ) • (x + y)) := lt_of_mul_lt_mul_left hmid_gt hqpos.le
  have hle_half : p i (x - y) ≤ ε / 2 := by
    by_contra! hgt
    exact (hδ.2.2 x hx y hy ⟨i, hgt⟩ i₀).not_gt hi₀_gt
  exact hle_half.trans_lt (half_lt_self hε)

/-- Every nonzero normable functional `u ∈ X*` on a complete, uniformly convex q-normed space
attains its norm at a strongly unique normable point `x_inf ∈ B_X` of norm `1`. -/
theorem exists_normOne_apply_eq_qnorm_and_stronglyUnique [IsQNorm p] [IsQComplete p]
    [IsUniformlyConvexQNormed p] {u : DualQSpace p} (hu0 : u ≠ 0)
    (hu : IsNormable (dualQNormFamily p) u) :
    ∃ x_inf ∈ unitBall p, IsNormable p x_inf ∧ qnorm p x_inf = 1 ∧
      u x_inf = qnorm (dualQNormFamily p) u ∧
      ∀ x ∈ unitBall p, x ≠ x_inf → u x < qnorm (dualQNormFamily p) u := by
  have hqpos : 0 < qnorm (dualQNormFamily p) u := qnorm_pos_iff.mpr hu0
  set U : ℝ := qnorm (dualQNormFamily p) u
  have hstep : ∀ n : ℕ, ∃ x : X, x ∈ unitBall p ∧ U - U / ((n : ℝ) + 1) < u x := by
    intro n
    have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    obtain ⟨y, hy⟩ := lt_qnorm_iff.mp (sub_lt_self U (div_pos hqpos hn))
    rw [dualQNormFamily_apply] at hy
    let sgn : ℝ := if 0 ≤ u y.1 then 1 else -1
    have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
    refine ⟨sgn • y.1, smul_mem_unitBall (by rw [Real.norm_eq_abs, hsgn_abs]) y.2, ?_⟩
    have hval : u (sgn • y.1) = |u y.1| := by
      dsimp [sgn]; split_ifs with h
      · rw [one_smul, abs_of_nonneg h]
      · rw [neg_one_smul, map_neg, abs_of_neg (not_le.mp h)]
    linarith
  choose xseq hxseq_ball hxseq_gt using hstep
  have hcauchy : IsQCauchy p xseq := by
    rw [isQCauchy_iff]
    intro ε hε
    obtain ⟨δ, hδ⟩ := IsUniformlyConvexQNormed.exists_ucAssociate (p := p) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt (div_pos hδ.1 (by norm_num : (0 : ℝ) < 3))
    refine ⟨N, fun m hm n hn i ↦ ?_⟩
    have hm' : U - u (xseq m) < (δ / 3) * U := by
      have hm_le : (N : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hm
      have hdiv_le : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hm_le
      have hU_mul : U / ((m : ℝ) + 1) < (δ / 3) * U := by
        rw [div_eq_mul_one_div, mul_comm U _]
        exact mul_lt_mul_of_pos_right (hdiv_le.trans_lt hN) hqpos
      linarith [hxseq_gt m]
    have hn' : U - u (xseq n) < (δ / 3) * U := by
      have hn_le : (N : ℝ) + 1 ≤ (n : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hn
      have hdiv_le : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hn_le
      have hU_mul : U / ((n : ℝ) + 1) < (δ / 3) * U := by
        rw [div_eq_mul_one_div, mul_comm U _]
        exact mul_lt_mul_of_pos_right (hdiv_le.trans_lt hN) hqpos
      linarith [hxseq_gt n]
    exact apply_sub_lt_of_ucAssociate_of_sub_apply_lt hu0 hu hε hδ
      (hxseq_ball m) (hxseq_ball n) hm' hn' i
  have hcomp := IsQComplete.isQComplete_univ (p := p)
  rw [isQCompleteSet_iff] at hcomp
  obtain ⟨x_inf, -, hconv⟩ := hcomp xseq (fun _ ↦ Set.mem_univ _) hcauchy
  rw [isQConvergent_iff] at hconv
  have hx_inf_ball : x_inf ∈ unitBall p := mem_unitBall_iff.mpr fun i ↦ by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := hconv ε hε
    calc p i x_inf = p i ((x_inf - xseq N) + xseq N) := by rw [sub_add_cancel]
      _ ≤ p i (x_inf - xseq N) + p i (xseq N) := map_add_le_add (p i) _ _
      _ < ε + 1 := add_lt_add_of_lt_of_le (hN N le_rfl i) (mem_unitBall_iff.mp (hxseq_ball N) i)
      _ = 1 + ε := add_comm ε 1
  have hu_eq : u x_inf = U := by
    refine le_antisymm ?_ ?_
    · exact (le_abs_self _).trans (by
        simpa only [dualQNormFamily_apply] using hu.apply_le_qnorm ⟨x_inf, hx_inf_ball⟩)
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      have hε2 : 0 < ε / (2 * U) := div_pos hε (mul_pos two_pos hqpos)
      obtain ⟨N₁, hN₁⟩ := hconv (ε / (2 * U)) hε2
      obtain ⟨N₂, hN₂⟩ := exists_nat_one_div_lt (div_pos (half_pos hε) hqpos)
      let N : ℕ := max N₁ N₂
      have hqnorm_diff : qnorm p (x_inf - xseq N) ≤ ε / (2 * U) :=
        qnorm_le_iff.mpr fun i ↦ (hN₁ N (le_max_left N₁ N₂) i).le
      have hdiff_u : u (xseq N) - u x_inf ≤ ε / 2 := by
        calc u (xseq N) - u x_inf = -u (x_inf - xseq N) := by rw [map_sub]; ring
          _ ≤ |u (x_inf - xseq N)| := neg_le_abs _
          _ ≤ U * qnorm p (x_inf - xseq N) := abs_apply_le_qnorm_mul_qnorm u (x_inf - xseq N)
          _ ≤ U * (ε / (2 * U)) := mul_le_mul_of_nonneg_left hqnorm_diff hqpos.le
          _ = ε / 2 := by field_simp
      have hN_le : (N₂ : ℝ) + 1 ≤ (N : ℝ) + 1 := by
        exact_mod_cast Nat.succ_le_succ (le_max_right N₁ N₂)
      have hdiv_le : U / ((N : ℝ) + 1) < ε / 2 := by
        rw [div_eq_mul_one_div, mul_comm]
        calc (1 / ((N : ℝ) + 1)) * U ≤ (1 / ((N₂ : ℝ) + 1)) * U :=
              mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le (by positivity) hN_le) hqpos.le
          _ < (ε / 2 / U) * U := mul_lt_mul_of_pos_right hN₂ hqpos
          _ = ε / 2 := by field_simp
      linarith [hxseq_gt N]
  have hqnorm_one : qnorm p x_inf = 1 := by
    refine le_antisymm (mem_unitBall_iff_qnorm_le_one.mp hx_inf_ball) ?_
    have hmul : U ≤ U * qnorm p x_inf := by
      calc U = u x_inf := hu_eq.symm
        _ ≤ |u x_inf| := le_abs_self _
        _ ≤ U * qnorm p x_inf := abs_apply_le_qnorm_mul_qnorm u x_inf
    exact le_of_mul_le_mul_left (by simpa only [mul_one] using hmul) hqpos
  refine ⟨x_inf, hx_inf_ball, isNormable_of_isQNorm x_inf, hqnorm_one, hu_eq, fun x hx hne ↦ ?_⟩
  have hle : u x ≤ U := (le_abs_self _).trans (by
    simpa only [dualQNormFamily_apply] using hu.apply_le_qnorm ⟨x, hx⟩)
  refine lt_of_le_of_ne hle fun heq ↦ ?_
  obtain ⟨j, hj⟩ := (ne_iff_exists_sub_pos (p := p)).mp hne
  obtain ⟨δ, hδ⟩ := IsUniformlyConvexQNormed.exists_ucAssociate (p := p) (half_pos hj)
  have hux : U - u x < (δ / 3) * U := by
    rw [heq, sub_self]; exact mul_pos (div_pos hδ.1 (by norm_num)) hqpos
  have hux_inf : U - u x_inf < (δ / 3) * U := by
    rw [hu_eq, sub_self]; exact mul_pos (div_pos hδ.1 (by norm_num)) hqpos
  exact (apply_sub_lt_of_ucAssociate_of_sub_apply_lt hu0 hu hj hδ
    hx hx_inf_ball hux hux_inf j).false

end UniformConvexity

/-! ### 5. Reflexivity, Pliancy, Milman–Pettis Theorem & Hilbert Multi-Seminorm Witness -/

section ReflexivityAndMilmanPettis

variable {I X : Type*} [AddCommGroup X] [Module ℝ X] {p : SeminormFamily ℝ X I}

/-- A q-normed space `(X, p)` is reflexive if every normable element of `X**` is in the image of
`evalDoubleDual p`. -/
def IsQReflexive (p : SeminormFamily ℝ X I) [IsQNorm p] : Prop :=
  ∀ φ : DoubleDualQSpace p, IsNormable (bidualQNormFamily p) φ → ∃ x : X, φ = evalDoubleDual p x

theorem isQReflexive_def (p : SeminormFamily ℝ X I) [IsQNorm p] :
    IsQReflexive p = ∀ φ : DoubleDualQSpace p,
      IsNormable (bidualQNormFamily p) φ → ∃ x : X, φ = evalDoubleDual p x := by rfl

@[simp, grind =] theorem isQReflexive_iff [IsQNorm p] :
    IsQReflexive p ↔ ∀ φ : DoubleDualQSpace p,
      IsNormable (bidualQNormFamily p) φ → ∃ x : X, φ = evalDoubleDual p x := by rfl

/-- A q-normed space `(X, p)` is pliant if every seminorm `p i x` can be approximated arbitrarily
closely from below by functionals `u ∈ B_{X*}`. -/
class IsPliant (p : SeminormFamily ℝ X I) : Prop where
  /-- Approximation of each seminorm `p i x` by a unit-ball dual functional. -/
  exists_dual_gt : ∀ (x : X) (i : I) {ε : ℝ}, 0 < ε →
    let _ : Nonempty I := ⟨i⟩
    ∃ u ∈ unitBall (dualQNormFamily p), p i x - ε < u x

/-- On a pliant q-normed space, `evalDoubleDual p` is injective (without Hahn–Banach). -/
theorem evalDoubleDual_injective [IsQNorm p] [IsPliant p] :
    Function.Injective (evalDoubleDual p) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  rw [eq_zero_iff_forall_apply_eq_zero (p := p)]
  intro i
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (apply_nonneg (p i) x)
  rw [zero_add]
  obtain ⟨u, _, hu⟩ := IsPliant.exists_dual_gt (p := p) x i hε
  have hux : u x = 0 := by
    simpa only [evalDoubleDual_apply, BoundedQLinearMap.zero_apply] using
      DFunLike.congr_fun hx u
  linarith

/-- On a pliant q-normed space, `evalDoubleDual p` preserves `qnorm` (without Hahn–Banach). -/
theorem qnorm_evalDoubleDual_eq [IsQNorm p] [IsPliant p] (x : X) :
    qnorm (bidualQNormFamily p) (evalDoubleDual p x) = qnorm p x := by
  refine le_antisymm ?_ ?_
  · refine qnorm_le_iff.mpr fun u ↦ ?_
    exact bidualQNorm_evalDoubleDual_le_qnorm (isNormable_of_isQNorm x) u
  · refine qnorm_le_iff.mpr fun i ↦ le_of_forall_pos_lt_add fun ε hε ↦ ?_
    obtain ⟨u, hu, hgt⟩ := IsPliant.exists_dual_gt (p := p) x i hε
    have hle : u x ≤ qnorm (bidualQNormFamily p) (evalDoubleDual p x) :=
      (le_abs_self (u x)).trans (by
        simpa only [dualQNormFamily_apply, evalDoubleDual_apply] using
          apply_le_qnorm (p := bidualQNormFamily p) (evalDoubleDual p x) ⟨u, hu⟩)
    linarith

/-- On a pliant q-normed space, normability and norm of `x̂` agree with those of `x`. -/
theorem isNormable_evalDoubleDual_iff_and_qnorm_eq [IsQNorm p] [IsPliant p] (x : X) :
    (IsNormable (bidualQNormFamily p) (evalDoubleDual p x) ↔ IsNormable p x) ∧
      (IsNormable p x → qnorm (bidualQNormFamily p) (evalDoubleDual p x) = qnorm p x) :=
  ⟨⟨fun _ ↦ isNormable_of_isQNorm x, fun _ ↦ isNormable_of_isQNorm (evalDoubleDual p x)⟩,
    fun _ ↦ qnorm_evalDoubleDual_eq x⟩

/-- Uniformly convex q-normed spaces induce Mathlib `UniformConvexSpace` on `QNormedAsNormed p`. -/
instance instUniformConvexSpaceQNormedAsNormed [IsQNorm p] [IsUniformlyConvexQNormed p] :
    UniformConvexSpace (QNormedAsNormed p) where
  uniform_convex ε hε := by
    obtain ⟨δ, hδ⟩ := IsUniformlyConvexQNormed.exists_ucAssociate (p := p) (half_pos hε)
    refine ⟨2 * δ, mul_pos two_pos hδ.1, fun x hx y hy hxy ↦ ?_⟩
    have hx_ball : x.val ∈ unitBall p :=
      mem_unitBall_iff_qnorm_le_one.mpr (by rw [← QNormedAsNormed.norm_eq_qnorm_val, hx])
    have hy_ball : y.val ∈ unitBall p :=
      mem_unitBall_iff_qnorm_le_one.mpr (by rw [← QNormedAsNormed.norm_eq_qnorm_val, hy])
    have hxy_lt : ε / 2 < qnorm p (x.val - y.val) := by
      have h1 : ‖x - y‖ = qnorm p (x.val - y.val) := QNormedAsNormed.norm_eq_qnorm_val (x - y)
      linarith
    obtain ⟨i₀, hi₀⟩ := lt_qnorm_iff.mp hxy_lt
    rw [QNormedAsNormed.norm_eq_qnorm_val, QNormedAsNormed.val_add, qnorm_le_iff]
    intro i
    have hmid := hδ.2.2 x.val hx_ball y.val hy_ball ⟨i₀, hi₀⟩ i
    rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hmid
    linarith

private noncomputable def toStrongDualLinear [IsQNorm p]
    (w : QNormedAsNormed (dualQNormFamily p)) :
    QNormedAsNormed p →ₗ[ℝ] ℝ where
  toFun x := w.val x.val
  map_add' x y := map_add w.val x.val y.val
  map_smul' c x := by rw [QNormedAsNormed.val_smul, map_smul]; rfl

private lemma toStrongDualLinear_bound [IsQNorm p]
    (w : QNormedAsNormed (dualQNormFamily p)) (x : QNormedAsNormed p) :
    ‖toStrongDualLinear w x‖ ≤ qnorm (dualQNormFamily p) w.val * ‖x‖ := by
  change |w.val x.val| ≤ qnorm (dualQNormFamily p) w.val * ‖x‖
  rw [QNormedAsNormed.norm_eq_qnorm_val]
  exact abs_apply_le_qnorm_mul_qnorm w.val x.val

/-- Isometric `ℝ`-linear equivalence between `QNormedAsNormed (dualQNormFamily p)` and
`StrongDual ℝ (QNormedAsNormed p)`. -/
noncomputable def dualEquivStrongDual (p : SeminormFamily ℝ X I) [IsQNorm p] :
    QNormedAsNormed (dualQNormFamily p) ≃ₗᵢ[ℝ] StrongDual ℝ (QNormedAsNormed p) where
  toFun w :=
    LinearMap.mkContinuous (toStrongDualLinear w) (qnorm (dualQNormFamily p) w.val)
      (toStrongDualLinear_bound w)
  invFun f :=
    QNormedAsNormed.ofVal
      { toLinearMap :=
          { toFun := fun x ↦ f (QNormedAsNormed.ofVal x)
            map_add' := fun x y ↦ by rw [QNormedAsNormed.ofVal_add, map_add]
            map_smul' := fun c x ↦ by rw [QNormedAsNormed.ofVal_smul, map_smul]; rfl }
        isQBoundedLinear' := by
          rw [isQBoundedLinear_iff]
          let c : ℝ := max ‖f‖ 1
          have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
          refine ⟨c, isQBoundFor_iff.mpr ⟨hc0, fun x () {ε} hε ↦ ?_⟩⟩
          refine (isQBoundFor_apply_iff_le_mul_qnorm (isNormable_of_isQNorm x) hc0).mpr
            (fun () ↦ ?_) () hε
          rw [normQNormFamily_apply, LinearMap.coe_mk, AddHom.coe_mk, Real.norm_eq_abs]
          exact (f.le_opNorm (QNormedAsNormed.ofVal x)).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) (qnorm_nonneg p x)) }
  map_add' _ _ := by ext x; rfl
  map_smul' _ _ := by ext x; rfl
  left_inv w := by ext x; rfl
  right_inv f := by ext x; rfl
  norm_map' w := by
    refine le_antisymm ?_ ?_
    · exact ContinuousLinearMap.opNorm_le_bound _ (qnorm_nonneg _ _) (toStrongDualLinear_bound w)
    · rw [QNormedAsNormed.norm_eq_qnorm_val, qnorm_le_iff]
      intro x
      rw [dualQNormFamily_apply]
      change |w.val x.1| ≤
        ‖LinearMap.mkContinuous (toStrongDualLinear w) (qnorm (dualQNormFamily p) w.val)
          (toStrongDualLinear_bound w)‖
      have h1 : ‖(LinearMap.mkContinuous (toStrongDualLinear w)
          (qnorm (dualQNormFamily p) w.val) (toStrongDualLinear_bound w))
          (QNormedAsNormed.ofVal x.1)‖ = |w.val x.1| := by
        simp only [LinearMap.mkContinuous_apply, Real.norm_eq_abs]
        rfl
      rw [← h1]
      refine (ContinuousLinearMap.le_opNorm _ (QNormedAsNormed.ofVal x.1)).trans ?_
      rw [QNormedAsNormed.norm_ofVal]
      simpa only [mul_one] using mul_le_mul_of_nonneg_left
        (mem_unitBall_iff_qnorm_le_one.mp x.2) (norm_nonneg _)

@[simp] theorem dualEquivStrongDual_apply [IsQNorm p]
    (w : QNormedAsNormed (dualQNormFamily p)) (y : QNormedAsNormed p) :
    dualEquivStrongDual p w y = w.val y.val := by rfl

@[simp] theorem dualEquivStrongDual_symm_apply_val [IsQNorm p]
    (f : StrongDual ℝ (QNormedAsNormed p)) (x : X) :
    ((dualEquivStrongDual p).symm f).val x = f (QNormedAsNormed.ofVal x) := by rfl

/-- Isometric `ℝ`-linear equivalence between `QNormedAsNormed (bidualQNormFamily p)` and
`StrongDual ℝ (StrongDual ℝ (QNormedAsNormed p))`. -/
noncomputable def bidualEquivDoubleStrongDual (p : SeminormFamily ℝ X I) [IsQNorm p] :
    QNormedAsNormed (bidualQNormFamily p) ≃ₗᵢ[ℝ]
      StrongDual ℝ (StrongDual ℝ (QNormedAsNormed p)) :=
  let e₀ := dualEquivStrongDual p
  let e₁ := dualEquivStrongDual (dualQNormFamily p)
  let e₂ : StrongDual ℝ (QNormedAsNormed (dualQNormFamily p)) ≃ₗᵢ[ℝ]
      StrongDual ℝ (StrongDual ℝ (QNormedAsNormed p)) :=
    { toFun := fun ψ ↦ ψ.comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap
      invFun := fun χ ↦ χ.comp e₀.toContinuousLinearEquiv.toContinuousLinearMap
      map_add' := fun _ _ ↦ by ext f; simp
      map_smul' := fun _ _ ↦ by ext f; simp
      left_inv := fun ψ ↦ by ext u; simp
      right_inv := fun χ ↦ by ext f; simp
      norm_map' := fun ψ ↦ by
        refine le_antisymm ?_ ?_
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun f ↦ ?_
          simpa [e₀.symm.norm_map f] using ψ.le_opNorm (e₀.symm f)
        · refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
          have h := (ψ.comp e₀.symm.toContinuousLinearEquiv.toContinuousLinearMap).le_opNorm
            (e₀ u)
          simpa [e₀.norm_map u] using h }
  e₁.trans e₂

@[simp] theorem bidualEquivDoubleStrongDual_apply [IsQNorm p]
    (Φ : QNormedAsNormed (bidualQNormFamily p)) (f : StrongDual ℝ (QNormedAsNormed p)) :
    bidualEquivDoubleStrongDual p Φ f = Φ.val ((dualEquivStrongDual p).symm f).val := by rfl

@[simp] theorem bidualEquivDoubleStrongDual_symm_apply_val [IsQNorm p]
    (χ : StrongDual ℝ (StrongDual ℝ (QNormedAsNormed p))) (u : DualQSpace p) :
    ((bidualEquivDoubleStrongDual p).symm χ).val u =
      χ (dualEquivStrongDual p (QNormedAsNormed.ofVal u)) := by rfl

/-- Intertwining identity between `evalDoubleDual` and Mathlib's `inclusionInDoubleDual` under
`bidualEquivDoubleStrongDual`. -/
theorem bidualEquivDoubleStrongDual_evalDoubleDual [IsQNorm p] (x : X) :
    bidualEquivDoubleStrongDual p (QNormedAsNormed.ofVal (evalDoubleDual p x)) =
      NormedSpace.inclusionInDoubleDual ℝ (QNormedAsNormed p) (QNormedAsNormed.ofVal x) := by
  ext f; rfl

/-- Constructive Milman–Pettis theorem: every complete, pliant, uniformly convex q-normed space is
reflexive, and `evalDoubleDual p` gives a norm-preserving bijection between normable elements of
`X` and normable elements of `X**`. -/
theorem milman_pettis_qnormed [IsQNorm p] [IsQComplete p] [IsPliant p]
    [IsUniformlyConvexQNormed p] :
    IsQReflexive p ∧
      Set.BijOn (evalDoubleDual p) {x : X | IsNormable p x}
        {φ : DoubleDualQSpace p | IsNormable (bidualQNormFamily p) φ} ∧
      ∀ x : X, IsNormable p x →
        qnorm (bidualQNormFamily p) (evalDoubleDual p x) = qnorm p x := by
  have : CompleteSpace (QNormedAsNormed p) :=
    isQComplete_iff_completeSpace_qNormedAsNormed.mp inferInstance
  have hrefl : IsQReflexive p := by
    intro φ _
    obtain ⟨y, hy⟩ := TauCeti.surjective_inclusionInDoubleDual_of_uniformConvexSpace
      (𝕜 := ℝ) (E := QNormedAsNormed p)
      (bidualEquivDoubleStrongDual p (QNormedAsNormed.ofVal φ))
    refine ⟨y.val, ?_⟩
    have hy' : bidualEquivDoubleStrongDual p (QNormedAsNormed.ofVal (evalDoubleDual p y.val)) =
        bidualEquivDoubleStrongDual p (QNormedAsNormed.ofVal φ) := by
      rw [bidualEquivDoubleStrongDual_evalDoubleDual,
        show QNormedAsNormed.ofVal y.val = y by rfl, hy]
    exact congrArg QNormedAsNormed.val ((bidualEquivDoubleStrongDual p).injective hy').symm
  refine ⟨hrefl, ⟨?_, ?_, ?_⟩, fun x _ ↦ qnorm_evalDoubleDual_eq x⟩
  · intro x hx
    exact (isNormable_evalDoubleDual_iff_and_qnorm_eq x).1.mpr hx
  · intro _ _ _ _ h
    exact evalDoubleDual_injective h
  · intro φ hφ
    obtain ⟨x, rfl⟩ := hrefl φ hφ
    exact ⟨x, isNormable_of_isQNorm x, rfl⟩

end ReflexivityAndMilmanPettis

/-! ### 6. Hilbert-Space Instances & Infinite-Dimensional Multi-Seminorm Witness -/

section HilbertWitnesses

private noncomputable def innerUnitLinearMap {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (x : E) : E →ₗ[ℝ] ℝ where
  toFun y := inner ℝ ((‖x‖⁻¹) • x) y
  map_add' y₁ y₂ := inner_add_right _ y₁ y₂
  map_smul' c y := by simp [inner_smul_right]

private lemma innerUnitLinearMap_abs_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) (y : E) :
    |innerUnitLinearMap x y| ≤ ‖y‖ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hv_norm : ‖(‖x‖⁻¹) • x‖ = 1 := by
    rw [norm_smul_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
  calc |innerUnitLinearMap x y|
      ≤ ‖(‖x‖⁻¹) • x‖ * ‖y‖ := abs_real_inner_le_norm _ y
    _ = ‖y‖ := by rw [hv_norm, one_mul]

private lemma innerUnitLinearMap_self {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x : E} (hx : x ≠ 0) :
    innerUnitLinearMap x x = ‖x‖ := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  change inner ℝ ((‖x‖⁻¹) • x) x = ‖x‖
  rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
    sq, ← mul_assoc, inv_mul_cancel₀ hxpos.ne', one_mul]

/-- Every real inner product space equipped with `normQNormFamily E` is pliant. -/
instance instIsPliantNormQNormFamily (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] : IsPliant (normQNormFamily E) where
  exists_dual_gt x _ {ε} hε := by
    by_cases hx : x = 0
    · refine ⟨0, zero_mem_unitBall _, ?_⟩
      simp [hx, hε]
    · let u : DualQSpace (normQNormFamily E) :=
        { toLinearMap := innerUnitLinearMap x
          isQBoundedLinear' := by
            rw [isQBoundedLinear_iff]
            refine ⟨1, isQBoundFor_iff.mpr ⟨one_pos, fun y () {δ} hδ ↦ ⟨(), ?_⟩⟩⟩
            rw [normQNormFamily_apply, normQNormFamily_apply, Real.norm_eq_abs, one_mul]
            linarith [innerUnitLinearMap_abs_le hx y] }
      refine ⟨u, mem_unitBall_iff.mpr fun y ↦ ?_, ?_⟩
      · change |innerUnitLinearMap x y.1| ≤ 1
        exact (innerUnitLinearMap_abs_le hx y.1).trans
          (by simpa only [normQNormFamily_apply] using mem_unitBall_iff.mp y.2 ())
      · rw [normQNormFamily_apply]
        change ‖x‖ - ε < innerUnitLinearMap x x
        rw [innerUnitLinearMap_self hx]
        exact sub_lt_self _ hε

/-- Every uniformly convex real normed space equipped with `normQNormFamily E` is uniformly convex
as a q-normed space (in particular, every real inner product space is). -/
instance instIsUniformlyConvexQNormedNormQNormFamily (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] :
    IsUniformlyConvexQNormed (normQNormFamily E) where
  exists_ucAssociate {ε} hε := by
    obtain ⟨δ₀, hδ₀pos, hconv⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
    let δ : ℝ := min (1 / 2) (δ₀ / 4)
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hδ₀pos (by norm_num))
    have hδlt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨δ, hδpos, hδlt, fun x hx y hy ⟨(), hxy⟩ () ↦ ?_⟩
    rw [normQNormFamily_apply] at hxy ⊢
    have hx' : ‖x‖ ≤ 1 := by simpa only [normQNormFamily_apply] using mem_unitBall_iff.mp hx ()
    have hy' : ‖y‖ ≤ 1 := by simpa only [normQNormFamily_apply] using mem_unitBall_iff.mp hy ()
    have hsum := hconv hx' hy' hxy.le
    rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
    have hδ_le : δ ≤ δ₀ / 4 := min_le_right _ _
    linarith

private lemma asympNormWeight_nonneg (n : ℕ) : 0 ≤ 1 - 1 / ((n : ℝ) + 2) := by
  have h1 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  linarith [div_le_one_of_le₀ h1 (by positivity)]

/-- Countably indexed asymptotic seminorm family `(1 - 1 / (n + 2)) * ‖x‖` on a normed space `E`. -/
noncomputable def asympNormQNormFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    SeminormFamily ℝ E ℕ :=
  fun n ↦ Real.toNNReal (1 - 1 / ((n : ℝ) + 2)) • normSeminorm ℝ E

@[simp] theorem asympNormQNormFamily_apply (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (n : ℕ) (x : E) :
    asympNormQNormFamily E n x = (1 - 1 / ((n : ℝ) + 2)) * ‖x‖ := by
  change ↑(Real.toNNReal (1 - 1 / ((n : ℝ) + 2))) * ‖x‖ = (1 - 1 / ((n : ℝ) + 2)) * ‖x‖
  rw [Real.coe_toNNReal _ (asympNormWeight_nonneg n)]

/-- `asympNormQNormFamily E` is a q-norm on any real normed space `E`. -/
instance instIsQNormAsympNormQNormFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    IsQNorm (asympNormQNormFamily E) where
  nonempty_index := ⟨0⟩
  bddAbove_range x := ⟨‖x‖, by
    rintro _ ⟨n, rfl⟩
    change asympNormQNormFamily E n x ≤ ‖x‖
    rw [asympNormQNormFamily_apply]
    nlinarith [norm_nonneg x, (by positivity : 0 < 1 / ((n : ℝ) + 2))]⟩
  eq_zero_of_forall_apply_eq_zero x hx := by
    have h0 := hx 0
    rw [asympNormQNormFamily_apply] at h0
    norm_num at h0
    exact h0

@[simp] theorem qnorm_asympNormQNormFamily (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] (x : E) :
    qnorm (asympNormQNormFamily E) x = ‖x‖ := by
  refine le_antisymm (qnorm_le_iff.mpr fun n ↦ ?_) ?_
  · rw [asympNormQNormFamily_apply]
    nlinarith [norm_nonneg x, (by positivity : 0 < 1 / ((n : ℝ) + 2))]
  · by_cases hx : x = 0
    · simp [hx]
    · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
      obtain ⟨n, hn⟩ := exists_nat_gt (‖x‖ / ε)
      have hn2 : ‖x‖ / ε < (n : ℝ) + 2 := by linarith
      have hdiv : ‖x‖ / ((n : ℝ) + 2) < ε := by
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ hε] at hn2
        linarith
      have hle := apply_le_qnorm (p := asympNormQNormFamily E) x n
      rw [asympNormQNormFamily_apply] at hle
      have hring : (1 - 1 / ((n : ℝ) + 2)) * ‖x‖ = ‖x‖ - ‖x‖ / ((n : ℝ) + 2) := by ring
      linarith

/-- `(E, asympNormQNormFamily E)` is q-complete whenever `E` is a real Banach space. -/
instance instIsQCompleteAsympNormQNormFamily (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] :
    IsQComplete (asympNormQNormFamily E) := by
  rw [isQComplete_iff_completeSpace_qNormedAsNormed]
  let e : E ≃ₗᵢ[ℝ] QNormedAsNormed (asympNormQNormFamily E) :=
    { QNormedAsNormed.linearEquiv (asympNormQNormFamily E) with norm_map' := fun _ ↦ by simp }
  exact e.symm.toIsometryEquiv.completeSpace

/-- `(E, asympNormQNormFamily E)` is pliant on any real inner product space `E`. -/
instance instIsPliantAsympNormQNormFamily (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    IsPliant (asympNormQNormFamily E) where
  exists_dual_gt x n {ε} hε := by
    by_cases hx : x = 0
    · refine ⟨0, zero_mem_unitBall _, ?_⟩
      simp [hx, hε]
    · let u : DualQSpace (asympNormQNormFamily E) :=
        { toLinearMap := innerUnitLinearMap x
          isQBoundedLinear' := by
            rw [isQBoundedLinear_iff]
            refine ⟨2, isQBoundFor_iff.mpr ⟨by norm_num, fun y () {δ} hδ ↦ ⟨0, ?_⟩⟩⟩
            rw [normQNormFamily_apply, Real.norm_eq_abs, asympNormQNormFamily_apply]
            have h0 : 2 * ((1 - 1 / ((0 : ℕ) + 2 : ℝ)) * ‖y‖) = ‖y‖ := by norm_num; ring
            rw [h0]
            linarith [innerUnitLinearMap_abs_le hx y] }
      refine ⟨u, mem_unitBall_iff.mpr fun y ↦ ?_, ?_⟩
      · have hy_norm : ‖y.1‖ ≤ 1 := by
          rw [← qnorm_asympNormQNormFamily E y.1]
          exact mem_unitBall_iff_qnorm_le_one.mp y.2
        change |innerUnitLinearMap x y.1| ≤ 1
        exact (innerUnitLinearMap_abs_le hx y.1).trans hy_norm
      · have hle : asympNormQNormFamily E n x ≤ ‖x‖ := by
          rw [asympNormQNormFamily_apply]
          nlinarith [norm_nonneg x, (by positivity : 0 < 1 / ((n : ℝ) + 2))]
        change asympNormQNormFamily E n x - ε < innerUnitLinearMap x x
        rw [innerUnitLinearMap_self hx]
        linarith

/-- `(E, asympNormQNormFamily E)` is uniformly convex whenever `E` is uniformly convex. -/
instance instIsUniformlyConvexQNormedAsympNormQNormFamily (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [UniformConvexSpace E] :
    IsUniformlyConvexQNormed (asympNormQNormFamily E) where
  exists_ucAssociate {ε} hε := by
    obtain ⟨δ₀, hδ₀pos, hconv⟩ := exists_forall_closed_ball_dist_add_le_two_sub E hε
    let δ : ℝ := min (1 / 2) (δ₀ / 4)
    have hδpos : 0 < δ := lt_min (by norm_num) (div_pos hδ₀pos (by norm_num))
    have hδlt : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
    refine ⟨δ, hδpos, hδlt, fun x hx y hy ⟨i, hxy⟩ k ↦ ?_⟩
    have hx' : ‖x‖ ≤ 1 := by
      rw [← qnorm_asympNormQNormFamily E x]
      exact mem_unitBall_iff_qnorm_le_one.mp hx
    have hy' : ‖y‖ ≤ 1 := by
      rw [← qnorm_asympNormQNormFamily E y]
      exact mem_unitBall_iff_qnorm_le_one.mp hy
    have hi_le : asympNormQNormFamily E i (x - y) ≤ ‖x - y‖ := by
      rw [asympNormQNormFamily_apply]
      nlinarith [norm_nonneg (x - y), (by positivity : 0 < 1 / ((i : ℝ) + 2))]
    have hsum := hconv hx' hy' (hxy.trans_le hi_le).le
    have hk_le : asympNormQNormFamily E k ((1 / 2 : ℝ) • (x + y)) ≤ ‖(1 / 2 : ℝ) • (x + y)‖ := by
      rw [asympNormQNormFamily_apply]
      nlinarith [norm_nonneg ((1 / 2 : ℝ) • (x + y)), (by positivity : 0 < 1 / ((k : ℝ) + 2))]
    rw [norm_smul_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hk_le
    have hδ_le : δ ≤ δ₀ / 4 := min_le_right _ _
    linarith

/-- Infinite-dimensional multi-seminorm Hilbert space `ℓ²(ℕ, ℝ)` equipped with the strictly
increasing asymptotic norm family `(1 - 1 / (n + 2)) * ‖x‖`. -/
noncomputable abbrev asympHilbertQNorm :
    SeminormFamily ℝ (lp (fun _ : ℕ ↦ ℝ) 2) ℕ :=
  asympNormQNormFamily (lp (fun _ : ℕ ↦ ℝ) 2)

/-- The seminorms of `asympHilbertQNorm` are pairwise distinct on `ℓ²(ℕ, ℝ)` (strictly increasing
on `lp.single 2 0 1`). -/
theorem asympHilbertQNorm_strictMono_unit :
    StrictMono fun n : ℕ ↦ asympHilbertQNorm n (lp.single 2 0 (1 : ℝ)) := by
  intro m n hmn
  dsimp only [asympHilbertQNorm]
  rw [asympNormQNormFamily_apply, asympNormQNormFamily_apply, lp.norm_single (by norm_num),
    norm_one, mul_one, mul_one]
  have h1 : (m : ℝ) + 2 < (n : ℝ) + 2 := by exact_mod_cast Nat.add_lt_add_right hmn 2
  have hdiv : 1 / ((n : ℝ) + 2) < 1 / ((m : ℝ) + 2) :=
    one_div_lt_one_div_of_lt (by positivity) h1
  linarith

/-- Concrete joint non-vacuity witness: `asympHilbertQNorm` satisfies all four hypotheses of the
constructive Milman–Pettis theorem simultaneously. -/
theorem milman_pettis_asympHilbertQNorm :
    IsQReflexive asympHilbertQNorm ∧
      Set.BijOn (evalDoubleDual asympHilbertQNorm)
        {x : lp (fun _ : ℕ ↦ ℝ) 2 | IsNormable asympHilbertQNorm x}
        {φ : DoubleDualQSpace asympHilbertQNorm |
          IsNormable (bidualQNormFamily asympHilbertQNorm) φ} ∧
      ∀ x : lp (fun _ : ℕ ↦ ℝ) 2, IsNormable asympHilbertQNorm x →
        qnorm (bidualQNormFamily asympHilbertQNorm) (evalDoubleDual asympHilbertQNorm x) =
          qnorm asympHilbertQNorm x :=
  milman_pettis_qnormed (p := asympHilbertQNorm)

end HilbertWitnesses

end Papers.arxiv_2606_25236
