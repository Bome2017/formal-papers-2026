module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2601_12235.HyperovalPartition
public import Papers.arxiv_2601_12235.OctonionAutomorphisms
public import Papers.arxiv_2601_12235.OctonionIdempotents
public import Papers.arxiv_2601_12235.SwitchedGraph
public import Papers.arxiv_2601_12235.UnitarySpace
public import TauCeti.Algebra.Octonion.Basic
public import TauCeti.LinearAlgebra.Matrix.CrossProduct

import Mathlib.Tactic.FinCases
import Papers.arxiv_2601_12235.G2TwoGraph

/-!
# Isomorphism between `(switchedGraph h H₀)ᶜ` and the octonion `G₂(2)`-graph

This module establishes the explicit graph isomorphism `(switchedGraph h H₀)ᶜ ≃g g2TwoGraph`
under standard Lean axioms:

1. An explicit `ZMod 2`-linear isomorphism `ψEquiv : F4 × (Fin 3 → F4) ≃ₗ[ZMod 2]
   TauCeti.Octonion (ZMod 2)` together with its exact multiplication law `ψEquiv_mul`.
2. The `36`-vertex bijection `stdVertexToIdempPairEquiv : UnitaryVertex stdHermForm ≃
   IdempotentPair` sending `z ↦ mkPair (ψEquiv (ωF4, z.val))`.
3. Lifts of `stdPermAut`, `stdDiagAut`, `stdU₀Aut`, and `stdFrobAut` to
   `RingAut (TauCeti.Octonion (ZMod 2))` equivariant with `stdVertexToIdempPair`.
4. Local adjacency equivalences and the full graph isomorphisms `stdSwitchedComplIsoG2` and
   `switchedGraphComplIsoG2`.
-/

public section

namespace Papers.arxiv_2601_12235

open Matrix SimpleGraph
open scoped LinearAlgebra.Projectivization

/-! ### Section 1: `ZMod 2` coordinates on `F4` and the `ZMod 2`-linear isomorphism `ψEquiv` -/

private lemma zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private lemma zmod2_two_eq_zero : (2 : ZMod 2) = 0 := rfl
private lemma zmod2_three_eq_one : (3 : ZMod 2) = 1 := rfl
private lemma zmod2_five_eq_one : (5 : ZMod 2) = 1 := rfl
private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
private lemma zmod2_sub_eq_add (x y : ZMod 2) : x - y = x + y := by
  rw [sub_eq_add_neg]; fin_cases y <;> rfl

private lemma oct_ext_coords {x y : TauCeti.Octonion (ZMod 2)} (ha : x.a = y.a) (hb : x.b = y.b)
    (hv₀ : x.v 0 = y.v 0) (hv₁ : x.v 1 = y.v 1) (hv₂ : x.v 2 = y.v 2)
    (hw₀ : x.w 0 = y.w 0) (hw₁ : x.w 1 = y.w 1) (hw₂ : x.w 2 = y.w 2) : x = y := by
  refine TauCeti.Octonion.ext ha hb (funext fun i ↦ ?_) (funext fun i ↦ ?_) <;>
    fin_cases i <;> assumption

private lemma vec3_ext {α : Type*} {f g : Fin 3 → α}
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) (h2 : f 2 = g 2) : f = g := by
  ext i; fin_cases i; exacts [h0, h1, h2]

/-- Coordinate map from `F4` to `ZMod 2 × ZMod 2` in the `ZMod 2`-basis `{1, ωF4}`. -/
noncomputable def toZ2Coords (x : F4) : ZMod 2 × ZMod 2 := by
  classical
  exact if x = 0 then (0, 0) else if x = 1 then (1, 0) else if x = ωF4 then (0, 1) else (1, 1)

/-- Definitional unfolding of `toZ2Coords`. -/
theorem toZ2Coords_def (x : F4) :
    toZ2Coords x =
      @ite _ (x = 0) (Classical.propDecidable _) (0, 0)
        (@ite _ (x = 1) (Classical.propDecidable _) (1, 0)
          (@ite _ (x = ωF4) (Classical.propDecidable _) (0, 1) (1, 1))) := by rfl

private noncomputable def fromZ2Coords (c : ZMod 2 × ZMod 2) : F4 :=
  algebraMap (ZMod 2) F4 c.1 + algebraMap (ZMod 2) F4 c.2 * ωF4

private lemma toZ2Coords_zero : toZ2Coords 0 = (0, 0) := by rw [toZ2Coords_def]; simp
private lemma toZ2Coords_one : toZ2Coords 1 = (1, 0) := by
  rw [toZ2Coords_def]; simp [F4_four_distinct.1.symm]
private lemma toZ2Coords_ωF4 : toZ2Coords ωF4 = (0, 1) := by
  rw [toZ2Coords_def]; simp [F4_four_distinct.2.1.symm, F4_four_distinct.2.2.2.1.symm]
private lemma toZ2Coords_ωF4_add_one : toZ2Coords (ωF4 + 1) = (1, 1) := by
  rw [toZ2Coords_def]
  simp [F4_four_distinct.2.2.1.symm, F4_four_distinct.2.2.2.2.1.symm,
    F4_four_distinct.2.2.2.2.2.symm]

private lemma toZ2Coords_fromZ2Coords (c : ZMod 2 × ZMod 2) :
    toZ2Coords (fromZ2Coords c) = c := by
  rcases c with ⟨a, b⟩
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl <;>
    simp [fromZ2Coords, toZ2Coords_zero, toZ2Coords_ωF4, toZ2Coords_one,
      toZ2Coords_ωF4_add_one, add_comm]

/-- Reconstruction of `x : F4` from its `ZMod 2` coordinates `toZ2Coords x`. -/
theorem fromZ2Coords_toZ2Coords (x : F4) :
    algebraMap (ZMod 2) F4 (toZ2Coords x).1 + algebraMap (ZMod 2) F4 (toZ2Coords x).2 * ωF4 =
      x := by
  rcases mem_F4_cases x with rfl | rfl | rfl | rfl <;>
    simp [toZ2Coords_zero, toZ2Coords_one, toZ2Coords_ωF4, toZ2Coords_ωF4_add_one, add_comm]

private lemma fromZ2Coords_add (c₁ c₂ : ZMod 2 × ZMod 2) :
    fromZ2Coords c₁ + fromZ2Coords c₂ = fromZ2Coords (c₁ + c₂) := by
  simp only [fromZ2Coords, Prod.fst_add, Prod.snd_add, map_add, add_mul]; ring

private lemma fromZ2Coords_sub (c₁ c₂ : ZMod 2 × ZMod 2) :
    fromZ2Coords c₁ - fromZ2Coords c₂ = fromZ2Coords (c₁ + c₂) := by
  rw [sub_eq_add_F4, fromZ2Coords_add]

private lemma fromZ2Coords_mul (c₁ c₂ : ZMod 2 × ZMod 2) :
    fromZ2Coords c₁ * fromZ2Coords c₂ =
      fromZ2Coords (c₁.1 * c₂.1 + c₁.2 * c₂.2, c₁.1 * c₂.2 + c₁.2 * c₂.1 + c₁.2 * c₂.2) := by
  simp only [fromZ2Coords, map_add, map_mul]
  have hsq : ωF4 * ωF4 = ωF4 + 1 := by rw [← sq, ωF4_sq]
  calc _ = algebraMap (ZMod 2) F4 c₁.1 * algebraMap (ZMod 2) F4 c₂.1 +
        (algebraMap (ZMod 2) F4 c₁.1 * algebraMap (ZMod 2) F4 c₂.2 +
          algebraMap (ZMod 2) F4 c₁.2 * algebraMap (ZMod 2) F4 c₂.1) * ωF4 +
        (algebraMap (ZMod 2) F4 c₁.2 * algebraMap (ZMod 2) F4 c₂.2) * (ωF4 * ωF4) := by ring
    _ = _ := by rw [hsq]; ring

private lemma fromZ2Coords_σF4 (c : ZMod 2 × ZMod 2) :
    σF4 (fromZ2Coords c) = fromZ2Coords (c.1 + c.2, c.2) := by
  have hσ : ∀ r : ZMod 2, σF4 (algebraMap (ZMod 2) F4 r) = algebraMap (ZMod 2) F4 r := fun r ↦ by
    rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp
  simp only [fromZ2Coords, map_add, map_mul, hσ, σF4_ωF4]; ring

/-- `toZ2Coords` is additive. -/
theorem toZ2Coords_add (x y : F4) : toZ2Coords (x + y) = toZ2Coords x + toZ2Coords y := by
  conv_lhs => rw [← fromZ2Coords_toZ2Coords x, ← fromZ2Coords_toZ2Coords y]
  change toZ2Coords (fromZ2Coords (toZ2Coords x) + fromZ2Coords (toZ2Coords y)) = _
  rw [fromZ2Coords_add, toZ2Coords_fromZ2Coords]

/-- `toZ2Coords` preserves `ZMod 2`-scalar multiplication. -/
theorem toZ2Coords_smul (r : ZMod 2) (x : F4) : toZ2Coords (r • x) = r • toZ2Coords x := by
  rcases zmod2_eq_zero_or_one r with rfl | rfl <;> simp [toZ2Coords_zero]

/-- `toZ2Coords` is injective. -/
theorem toZ2Coords_inj : Function.Injective toZ2Coords := fun x y h ↦ by
  rw [← fromZ2Coords_toZ2Coords x, ← fromZ2Coords_toZ2Coords y, h]

/-- `toZ2Coords` on `σF4 x`. -/
theorem toZ2Coords_σF4 (x : F4) :
    toZ2Coords (σF4 x) = ((toZ2Coords x).1 + (toZ2Coords x).2, (toZ2Coords x).2) := by
  conv_lhs => rw [← fromZ2Coords_toZ2Coords x]
  change toZ2Coords (σF4 (fromZ2Coords (toZ2Coords x))) = _
  rw [fromZ2Coords_σF4, toZ2Coords_fromZ2Coords]

private noncomputable def ψFun (p : F4 × (Fin 3 → F4)) : TauCeti.Octonion (ZMod 2) :=
  ⟨(toZ2Coords p.1).1 + (toZ2Coords p.1).2 + (toZ2Coords (p.2 0)).2,
    (toZ2Coords p.1).1 + (toZ2Coords (p.2 0)).2,
    ![(toZ2Coords p.1).2 + (toZ2Coords (p.2 0)).1 + (toZ2Coords (p.2 0)).2,
      (toZ2Coords (p.2 1)).1 + (toZ2Coords (p.2 1)).2 + (toZ2Coords (p.2 2)).2,
      (toZ2Coords (p.2 2)).1 + (toZ2Coords (p.2 1)).2 + (toZ2Coords (p.2 2)).2],
    ![(toZ2Coords p.1).2 + (toZ2Coords (p.2 0)).1,
      (toZ2Coords (p.2 1)).1 + (toZ2Coords (p.2 2)).2,
      (toZ2Coords (p.2 2)).1 + (toZ2Coords (p.2 1)).2]⟩

private noncomputable def ψInvFun (x : TauCeti.Octonion (ZMod 2)) : F4 × (Fin 3 → F4) :=
  (fromZ2Coords (x.b + x.v 0 + x.w 0, x.a + x.b),
    ![fromZ2Coords (x.w 0 + x.a + x.b, x.v 0 + x.w 0),
      fromZ2Coords (x.w 1 + x.v 2 + x.w 2, x.v 1 + x.w 1),
      fromZ2Coords (x.w 2 + x.v 1 + x.w 1, x.v 2 + x.w 2)])

/-- The explicit `ZMod 2`-linear isomorphism `F4 × (Fin 3 → F4) ≃ₗ[ZMod 2] Octonion (ZMod 2)`. -/
noncomputable def ψEquiv : (F4 × (Fin 3 → F4)) ≃ₗ[ZMod 2] TauCeti.Octonion (ZMod 2) where
  toFun := ψFun
  invFun := ψInvFun
  left_inv p := by
    rcases p with ⟨c, z⟩
    simp only [ψInvFun, ψFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
    refine Prod.ext ?_ (vec3_ext ?_ ?_ ?_) <;>
      exact (congrArg fromZ2Coords (Prod.ext (by ring_nf; simp [zmod2_two_eq_zero])
        (by ring_nf; simp [zmod2_two_eq_zero]))).trans (fromZ2Coords_toZ2Coords _)
  right_inv x := by
    simp only [ψFun, ψInvFun, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      toZ2Coords_fromZ2Coords]
    refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
       ring_nf; simp only [zmod2_two_eq_zero, mul_zero, add_zero, zero_add])
  map_add' p₁ p₂ := by
    dsimp only [ψFun]; refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
      (simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, toZ2Coords_add, TauCeti.Octonion.add_a,
        TauCeti.Octonion.add_b, TauCeti.Octonion.add_v, TauCeti.Octonion.add_w,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
        Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]; ring)
  map_smul' r p := by
    rcases zmod2_eq_zero_or_one r with rfl | rfl
    · refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp [ψFun, toZ2Coords_zero]
    · simp

/-- Pointwise evaluation formula for `ψEquiv`. -/
theorem ψEquiv_apply (p : F4 × (Fin 3 → F4)) :
    ψEquiv p =
      ⟨(toZ2Coords p.1).1 + (toZ2Coords p.1).2 + (toZ2Coords (p.2 0)).2,
        (toZ2Coords p.1).1 + (toZ2Coords (p.2 0)).2,
        ![(toZ2Coords p.1).2 + (toZ2Coords (p.2 0)).1 + (toZ2Coords (p.2 0)).2,
          (toZ2Coords (p.2 1)).1 + (toZ2Coords (p.2 1)).2 + (toZ2Coords (p.2 2)).2,
          (toZ2Coords (p.2 2)).1 + (toZ2Coords (p.2 1)).2 + (toZ2Coords (p.2 2)).2],
        ![(toZ2Coords p.1).2 + (toZ2Coords (p.2 0)).1,
          (toZ2Coords (p.2 1)).1 + (toZ2Coords (p.2 2)).2,
          (toZ2Coords (p.2 2)).1 + (toZ2Coords (p.2 1)).2]⟩ := by rfl

/-- `ψEquiv (1, 0) = 1`. -/
@[simp]
theorem ψEquiv_one : ψEquiv (1, 0) = 1 := by
  refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [ψEquiv_apply, toZ2Coords_one, toZ2Coords_zero]

/-- `ψEquiv (ωF4, ![1, 0, 0]) = baseIdemp`. -/
@[simp]
theorem ψEquiv_u₁ : ψEquiv (ωF4, ![1, 0, 0]) = baseIdemp := by
  refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [ψEquiv_apply, toZ2Coords_ωF4, toZ2Coords_one, toZ2Coords_zero, zmod2_add_self]

/-- `ψEquiv (ωF4, ![1, 1, ωF4]) = ⟨1, 0, ![0, 0, 1], 0⟩`. -/
@[simp]
theorem ψEquiv_u₃ :
    ψEquiv (ωF4, ![1, 1, ωF4]) = (⟨1, 0, ![0, 0, 1], 0⟩ : TauCeti.Octonion (ZMod 2)) := by
  refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [ψEquiv_apply, toZ2Coords_ωF4, toZ2Coords_one, zmod2_add_self]

/-- Exact multiplication law in `TauCeti.Octonion (ZMod 2)` under `ψEquiv`. -/
theorem ψEquiv_mul (c₁ c₂ : F4) (z₁ z₂ : Fin 3 → F4) :
    ψEquiv (c₁, z₁) * ψEquiv (c₂, z₂) =
      ψEquiv (c₁ * c₂ + σF4 (stdHermForm z₁ z₂),
        c₁ • z₂ + σF4 c₂ • z₁ + (fun i ↦ σF4 (z₁ i)) ⨯₃ (fun i ↦ σF4 (z₂ i))) := by
  have hc₁ : c₁ = fromZ2Coords (toZ2Coords c₁) := (fromZ2Coords_toZ2Coords c₁).symm
  have hc₂ : c₂ = fromZ2Coords (toZ2Coords c₂) := (fromZ2Coords_toZ2Coords c₂).symm
  have hz₁ : z₁ = ![fromZ2Coords (toZ2Coords (z₁ 0)), fromZ2Coords (toZ2Coords (z₁ 1)),
      fromZ2Coords (toZ2Coords (z₁ 2))] := by
    ext i; fin_cases i <;> exact (fromZ2Coords_toZ2Coords _).symm
  have hz₂ : z₂ = ![fromZ2Coords (toZ2Coords (z₂ 0)), fromZ2Coords (toZ2Coords (z₂ 1)),
      fromZ2Coords (toZ2Coords (z₂ 2))] := by
    ext i; fin_cases i <;> exact (fromZ2Coords_toZ2Coords _).symm
  conv_lhs => rw [hc₁, hc₂, hz₁, hz₂]
  conv_rhs => rw [hc₁, hc₂, hz₁, hz₂]
  simp only [ψEquiv_apply, stdHermForm_fin3, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    cross_apply, Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, fromZ2Coords_σF4,
    fromZ2Coords_mul, fromZ2Coords_sub, fromZ2Coords_add, toZ2Coords_fromZ2Coords,
    Prod.fst_add, Prod.snd_add]
  refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [TauCeti.Octonion.mul_a, TauCeti.Octonion.mul_b, TauCeti.Octonion.mul_v,
      TauCeti.Octonion.mul_w, vec3_dotProduct, cross_apply, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Pi.add_apply, Pi.sub_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, zmod2_sub_eq_add]
     ring_nf
     simp only [zmod2_two_eq_zero, zmod2_three_eq_one, zmod2_five_eq_one, mul_zero, mul_one,
       add_zero])

/-! ### Section 2: Bijection between `UnitaryVertex stdHermForm` and `IdempotentPair` -/

private lemma mkPair_eq_mkPair10 (a : ZMod 2) {v w : Fin 3 → ZMod 2} (hvw : v ⬝ᵥ w = 0) :
    mkPair ⟨a, 1 + a, v, w⟩ (mk_isNontrivialIdempotent a hvw) = mkPair10 v w hvw := by
  rw [mkPair10_def]; refine (mkPair_eq_iff _ _).mpr ?_
  rcases zmod2_eq_zero_or_one a with rfl | rfl
  · exact Or.inr (TauCeti.Octonion.ext (by simp) (by simp [zmod2_add_self]) (by simp) (by simp))
  · exact Or.inl (TauCeti.Octonion.ext rfl (by simp [zmod2_add_self]) rfl rfl)

/-- For every unit-norm vector `z`, `ψEquiv (ωF4, z.val)` is a nontrivial idempotent in
`TauCeti.Octonion (ZMod 2)`. -/
theorem isNontrivialIdempotent_ψEquiv (z : UnitaryVertex stdHermForm) :
    IsNontrivialIdempotent (ψEquiv (ωF4, z.val)) := by
  rw [isNontrivialIdempotent_iff]; refine ⟨?_, ?_, ?_⟩
  · rw [ψEquiv_mul, z.norm_eq_one, map_one, σF4_ωF4, ← sq, ωF4_sq, cross_self, add_zero,
      ← add_smul, add_assoc, add_self_F4, add_zero, ← add_assoc, add_self_F4, zero_add, one_smul]
  · intro h0; rw [← map_zero ψEquiv] at h0
    exact ωF4_ne_zero (congrArg Prod.fst (ψEquiv.injective h0))
  · intro h1; rw [← ψEquiv_one] at h1
    exact ωF4_ne_one (congrArg Prod.fst (ψEquiv.injective h1))

/-- Canonical map sending a unit-norm vector `z : UnitaryVertex stdHermForm` to the
complementary idempotent pair `{ψEquiv (ωF4, z.val), 1 + ψEquiv (ωF4, z.val)}`. -/
noncomputable def stdVertexToIdempPair (z : UnitaryVertex stdHermForm) : IdempotentPair :=
  mkPair (ψEquiv (ωF4, z.val)) (isNontrivialIdempotent_ψEquiv z)

/-- Definitional unfolding of `stdVertexToIdempPair`. -/
theorem stdVertexToIdempPair_def (z : UnitaryVertex stdHermForm) :
    stdVertexToIdempPair z =
      mkPair (ψEquiv (ωF4, z.val)) (isNontrivialIdempotent_ψEquiv z) := by rfl

/-- `stdVertexToIdempPair` is injective. -/
theorem stdVertexToIdempPair_injective : Function.Injective stdVertexToIdempPair := by
  intro z₁ z₂ h; rw [stdVertexToIdempPair_def, stdVertexToIdempPair_def, mkPair_eq_iff] at h
  rcases h with heq | heq
  · exact UnitaryVertex.ext (congrArg Prod.snd (ψEquiv.injective heq)).symm
  · have h1 : (1 : TauCeti.Octonion (ZMod 2)) + ψEquiv (ωF4, z₁.val) =
        ψEquiv (ωF4 + 1, z₁.val) := by
      rw [← ψEquiv_one, ← map_add]; exact congrArg ψEquiv (Prod.ext (add_comm 1 ωF4) (by simp))
    rw [h1] at heq
    exact absurd (congrArg Prod.fst (ψEquiv.injective heq)) F4_four_distinct.2.2.2.2.2

/-- Bijection between `UnitaryVertex stdHermForm` and `IdempotentPair`. -/
noncomputable def stdVertexToIdempPairEquiv : UnitaryVertex stdHermForm ≃ IdempotentPair :=
  Equiv.ofBijective stdVertexToIdempPair
    ((Fintype.bijective_iff_injective_and_card stdVertexToIdempPair).mpr
      ⟨stdVertexToIdempPair_injective, by
        rw [card_unitaryVertex isSymm_stdHermForm nondegenerate_stdHermForm (by simp),
          card_idempotentPair]⟩)

/-- Pointwise evaluation of `stdVertexToIdempPairEquiv`. -/
@[simp]
theorem stdVertexToIdempPairEquiv_apply (z : UnitaryVertex stdHermForm) :
    stdVertexToIdempPairEquiv z = stdVertexToIdempPair z := by rfl

private lemma stdVertexToIdempPair_eq_mkPair10 (z : UnitaryVertex stdHermForm) :
    stdVertexToIdempPair z =
      mkPair10 (ψEquiv (ωF4, z.val)).v (ψEquiv (ωF4, z.val)).w
        (isNontrivialIdempotent_coords (isNontrivialIdempotent_ψEquiv z)).2 := by
  have hc := isNontrivialIdempotent_coords (isNontrivialIdempotent_ψEquiv z)
  rw [stdVertexToIdempPair_def, ← mkPair_eq_mkPair10 (ψEquiv (ωF4, z.val)).a hc.2]
  exact (mkPair_eq_iff _ _).mpr (Or.inl (TauCeti.Octonion.ext rfl hc.1.symm rfl rfl))

/-- Any unit-norm vector `u` with coordinates `![1, 0, 0]` maps to `baseIdempPair`. -/
theorem stdVertexToIdempPair_of_val_100 {u : UnitaryVertex stdHermForm} (hu : u.val = ![1, 0, 0]) :
    stdVertexToIdempPair u = baseIdempPair := by
  rw [stdVertexToIdempPair_def, baseIdempPair_def]
  refine (mkPair_eq_iff _ _).mpr (Or.inl ?_); rw [hu, ψEquiv_u₁]

/-- Any unit-norm vector `u` with coordinates `![1, 1, ωF4]` maps to
`upperShear ![0, 0, 1] • baseIdempPair`. -/
theorem stdVertexToIdempPair_of_val_11ω {u : UnitaryVertex stdHermForm}
    (hu : u.val = ![1, 1, ωF4]) :
    stdVertexToIdempPair u = upperShear ![0, 0, 1] • baseIdempPair := by
  rw [stdVertexToIdempPair_def, baseIdempPair_def, smul_mkPair]
  refine (mkPair_eq_iff _ _).mpr (Or.inl ?_); rw [hu, ψEquiv_u₃]
  refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp [baseIdemp_a, baseIdemp_b, baseIdemp_v, baseIdemp_w]

/-! ### Section 3: Lifting `stdPermAut`, `stdDiagAut`, `stdU₀Aut`, and `stdFrobAut` -/

/-- Any `F4`-linear isometry of `(Fin 3 → F4, stdHermForm)` intertwining the twisted cross
product lifts to a `RingAut (TauCeti.Octonion (ZMod 2))` via `ψEquiv`. -/
noncomputable def liftLinearEquiv (e : (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4))
    (he_herm : ∀ x y, stdHermForm (e x) (e y) = stdHermForm x y)
    (he_cross : ∀ x y,
      (fun i ↦ σF4 (e x i)) ⨯₃ (fun i ↦ σF4 (e y i)) =
        e ((fun i ↦ σF4 (x i)) ⨯₃ (fun i ↦ σF4 (y i)))) :
    RingAut (TauCeti.Octonion (ZMod 2)) where
  toFun x := let p := ψEquiv.symm x; ψEquiv (p.1, e p.2)
  invFun x := let p := ψEquiv.symm x; ψEquiv (p.1, e.symm p.2)
  left_inv x := by
    dsimp only; rw [ψEquiv.symm_apply_apply]
    rw [show ((ψEquiv.symm x).1, e.symm (e (ψEquiv.symm x).2)) = ψEquiv.symm x from
      Prod.ext rfl (e.symm_apply_apply _), ψEquiv.apply_symm_apply]
  right_inv x := by
    dsimp only; rw [ψEquiv.symm_apply_apply]
    rw [show ((ψEquiv.symm x).1, e (e.symm (ψEquiv.symm x).2)) = ψEquiv.symm x from
      Prod.ext rfl (e.apply_symm_apply _), ψEquiv.apply_symm_apply]
  map_add' x y := by
    dsimp only; rw [← map_add ψEquiv, map_add ψEquiv.symm, Prod.fst_add, Prod.snd_add, map_add]
    rfl
  map_mul' x y := by
    have hx : ψEquiv (ψEquiv.symm x) = x := ψEquiv.apply_symm_apply x
    have hy : ψEquiv (ψEquiv.symm y) = y := ψEquiv.apply_symm_apply y
    conv_lhs => rw [← hx, ← hy]
    conv_rhs => rw [← hx, ← hy]
    simp only [ψEquiv.symm_apply_apply]; rw [ψEquiv_mul, ψEquiv_mul, ψEquiv.symm_apply_apply]
    congr 1; refine Prod.ext (by dsimp only; rw [he_herm]) ?_
    dsimp only; rw [map_add, map_add, map_smul, map_smul, he_cross]

/-- Action of `liftLinearEquiv` on `ψEquiv (c, z)`. -/
@[simp]
theorem liftLinearEquiv_ψEquiv (e : (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4))
    (he_herm : ∀ x y, stdHermForm (e x) (e y) = stdHermForm x y)
    (he_cross : ∀ x y,
      (fun i ↦ σF4 (e x i)) ⨯₃ (fun i ↦ σF4 (e y i)) =
        e ((fun i ↦ σF4 (x i)) ⨯₃ (fun i ↦ σF4 (y i))))
    (c : F4) (z : Fin 3 → F4) :
    liftLinearEquiv e he_herm he_cross (ψEquiv (c, z)) = ψEquiv (c, e z) := by
  change ψEquiv ((ψEquiv.symm (ψEquiv (c, z))).1, e (ψEquiv.symm (ψEquiv (c, z))).2) = _
  rw [ψEquiv.symm_apply_apply]

/-- Equivariance of `liftLinearEquiv` with respect to `stdVertexToIdempPair`. -/
theorem liftLinearEquiv_smul_stdVertexToIdempPair (e : (Fin 3 → F4) ≃ₗ[F4] (Fin 3 → F4))
    (he_herm : ∀ x y, stdHermForm (e x) (e y) = stdHermForm x y)
    (he_cross : ∀ x y,
      (fun i ↦ σF4 (e x i)) ⨯₃ (fun i ↦ σF4 (e y i)) =
        e ((fun i ↦ σF4 (x i)) ⨯₃ (fun i ↦ σF4 (y i))))
    (u v : UnitaryVertex stdHermForm) (huv : v.val = e u.val) :
    liftLinearEquiv e he_herm he_cross • stdVertexToIdempPair u = stdVertexToIdempPair v := by
  rw [stdVertexToIdempPair_def, smul_mkPair, stdVertexToIdempPair_def]
  refine (mkPair_eq_iff _ _).mpr (Or.inl ?_); rw [liftLinearEquiv_ψEquiv, huv]

private lemma stdPermEquiv_herm_bridge (σ : Equiv.Perm (Fin 3)) (x y : Fin 3 → F4) :
    stdHermForm (stdPermEquiv σ x) (stdPermEquiv σ y) = stdHermForm x y := by
  simp only [stdHermForm_apply, stdPermEquiv_apply]
  exact Equiv.sum_comp σ.symm fun i ↦ σF4 (x i) * y i

private lemma stdPermEquiv_cross (σ : Equiv.Perm (Fin 3)) (x y : Fin 3 → F4) :
    (fun i ↦ σF4 (stdPermEquiv σ x i)) ⨯₃ (fun i ↦ σF4 (stdPermEquiv σ y i)) =
      stdPermEquiv σ ((fun i ↦ σF4 (x i)) ⨯₃ (fun i ↦ σF4 (y i))) := by
  let M : Matrix (Fin 3) (Fin 3) F4 := fun i j ↦ if σ.symm i = j then 1 else 0
  have hMv : ∀ w : Fin 3 → F4, M *ᵥ w = stdPermEquiv σ w := fun w ↦ by
    ext i; simp [M, Matrix.mulVec, dotProduct, stdPermEquiv_apply]
  have hMTM : Mᵀ * M = 1 := by
    ext i j; rw [Matrix.mul_apply, Matrix.one_apply, Finset.sum_eq_single (σ i)]
    · rw [Matrix.transpose_apply]; simp [M]
    · intro k _ hki; rw [Matrix.transpose_apply]
      simp [M, show σ.symm k ≠ i from fun h ↦ hki (σ.symm_apply_eq.mp h)]
    · intro hm; exact (hm (Finset.mem_univ (σ i))).elim
  have hdet : M.det = 1 := by
    have h2 : M.det ^ 2 = 1 := by
      rw [sq]; nth_rw 1 [← Matrix.det_transpose M]; rw [← Matrix.det_mul, hMTM, Matrix.det_one]
    have h0 : (M.det + 1) ^ 2 = 0 := by
      calc (M.det + 1) ^ 2 = M.det ^ 2 + (2 : F4) * M.det + 1 := by ring
        _ = 0 := by rw [h2, two_eq_zero_F4, zero_mul, add_zero, add_self_F4]
    rwa [sq, mul_self_eq_zero, ← neg_eq_self_F4 1, ← sub_eq_add_neg, sub_eq_zero] at h0
  have hadj : M.adjugate = Mᵀ := by
    calc M.adjugate = (Mᵀ * M) * M.adjugate := by rw [hMTM, Matrix.one_mul]
      _ = Mᵀ := by rw [Matrix.mul_assoc, Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
  have hf : ∀ w : Fin 3 → F4, (fun i ↦ σF4 (stdPermEquiv σ w i)) = M *ᵥ (fun i ↦ σF4 (w i)) :=
    fun w ↦ by rw [hMv]; ext i; simp [stdPermEquiv_apply]
  rw [hf x, hf y, Matrix.mulVec_cross_mulVec, hadj, Matrix.transpose_transpose, hMv]

/-- Lift of `stdPermAut σ` to `RingAut (TauCeti.Octonion (ZMod 2))`. -/
noncomputable def liftPerm (σ : Equiv.Perm (Fin 3)) : RingAut (TauCeti.Octonion (ZMod 2)) :=
  liftLinearEquiv (stdPermEquiv σ) (stdPermEquiv_herm_bridge σ) (stdPermEquiv_cross σ)

/-- Equivariance of `liftPerm σ` with `stdPermAut σ`. -/
theorem liftPerm_smul_stdVertexToIdempPair (σ : Equiv.Perm (Fin 3))
    (x : UnitaryVertex stdHermForm) :
    liftPerm σ • stdVertexToIdempPair x = stdVertexToIdempPair (stdPermAut σ x) :=
  liftLinearEquiv_smul_stdVertexToIdempPair _ _ _ x (stdPermAut σ x) (stdPermAut_val σ x)

private lemma stdDiagEquiv_herm_bridge (d : Fin 3 → F4ˣ) (x y : Fin 3 → F4) :
    stdHermForm (stdDiagEquiv d x) (stdDiagEquiv d y) = stdHermForm x y := by
  simp only [stdHermForm_apply, stdDiagEquiv_apply, map_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  calc σF4 (d i : F4) * σF4 (x i) * ((d i : F4) * y i)
      = (σF4 (d i : F4) * (d i : F4)) * (σF4 (x i) * y i) := by ring
    _ = σF4 (x i) * y i := by rw [σF4_mul_self_eq_one (d i).ne_zero, one_mul]

private lemma stdDiagEquiv_cross (d : Fin 3 → F4ˣ) (hdet : d 0 * d 1 * d 2 = 1)
    (x y : Fin 3 → F4) :
    (fun i ↦ σF4 (stdDiagEquiv d x i)) ⨯₃ (fun i ↦ σF4 (stdDiagEquiv d y i)) =
      stdDiagEquiv d ((fun i ↦ σF4 (x i)) ⨯₃ (fun i ↦ σF4 (y i))) := by
  have hd : (d 0 : F4) * (d 1 : F4) * (d 2 : F4) = 1 := by
    simpa [Units.val_mul] using congrArg Units.val hdet
  have hσd : σF4 (d 0 : F4) * σF4 (d 1 : F4) * σF4 (d 2 : F4) = 1 := by
    rw [← map_mul, ← map_mul, hd, map_one]
  have hmul : ∀ i j k : Fin 3, σF4 (d i : F4) * σF4 (d j : F4) * σF4 (d k : F4) = 1 →
      σF4 (d j : F4) * σF4 (d k : F4) = (d i : F4) := fun i j k h ↦ by
    calc σF4 (d j : F4) * σF4 (d k : F4)
        = (σF4 (d i : F4) * (d i : F4)) * (σF4 (d j : F4) * σF4 (d k : F4)) := by
            rw [σF4_mul_self_eq_one (d i).ne_zero, one_mul]
      _ = (d i : F4) := by
          rw [show (σF4 (d i : F4) * (d i : F4)) * (σF4 (d j : F4) * σF4 (d k : F4)) =
            (d i : F4) * (σF4 (d i : F4) * σF4 (d j : F4) * σF4 (d k : F4)) by ring, h, mul_one]
  have h0 := hmul 0 1 2 hσd; have h1 := hmul 1 2 0 (by rw [← hσd]; ring)
  have h2 := hmul 2 0 1 (by rw [← hσd]; ring)
  refine vec3_ext ?_ ?_ ?_ <;>
    (simp only [cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      stdDiagEquiv_apply, map_mul, sub_eq_add_F4])
  · rw [← h0]; ring
  · rw [← h1]; ring
  · rw [← h2]; ring

/-- Lift of `stdDiagAut d hdet` to `RingAut (TauCeti.Octonion (ZMod 2))`. -/
noncomputable def liftDiag (d : Fin 3 → F4ˣ) (hdet : d 0 * d 1 * d 2 = 1) :
    RingAut (TauCeti.Octonion (ZMod 2)) :=
  liftLinearEquiv (stdDiagEquiv d) (stdDiagEquiv_herm_bridge d) (stdDiagEquiv_cross d hdet)

/-- Equivariance of `liftDiag d hdet` with `stdDiagAut d hdet`. -/
theorem liftDiag_smul_stdVertexToIdempPair (d : Fin 3 → F4ˣ) (hdet : d 0 * d 1 * d 2 = 1)
    (x : UnitaryVertex stdHermForm) :
    liftDiag d hdet • stdVertexToIdempPair x = stdVertexToIdempPair (stdDiagAut d hdet x) :=
  liftLinearEquiv_smul_stdVertexToIdempPair _ _ _ x (stdDiagAut d hdet x) (stdDiagAut_val d hdet x)

private lemma stdU₀Equiv_herm_bridge (x y : Fin 3 → F4) :
    stdHermForm (stdU₀Equiv x) (stdU₀Equiv y) = stdHermForm x y := by
  have h11 : ωF4 + (1 : F4) + 1 = ωF4 := by rw [add_assoc, add_self_F4, add_zero]
  simp only [stdHermForm_apply, Fin.sum_univ_three, stdU₀Equiv_apply, stdU₀Fun_def,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, map_add, map_mul, map_one,
    σF4_ωF4, h11]
  refine sub_eq_zero.mp ?_
  calc _ = (2 : F4) * (σF4 (x 0) * y 0 + (ωF4 + 1) * (σF4 (x 0) * y 1 + σF4 (x 0) * y 2 +
      σF4 (x 1) * y 0 + σF4 (x 2) * y 0) + (ωF4 ^ 2 + ωF4) * (σF4 (x 1) * y 1 + σF4 (x 2) * y 2) +
      (ωF4 ^ 2 + ωF4 + 1) * (σF4 (x 1) * y 2 + σF4 (x 2) * y 1)) := by ring
    _ = 0 := by rw [two_eq_zero_F4, zero_mul]

private lemma stdU₀Equiv_cross (x y : Fin 3 → F4) :
    (fun i ↦ σF4 (stdU₀Equiv x i)) ⨯₃ (fun i ↦ σF4 (stdU₀Equiv y i)) =
      stdU₀Equiv ((fun i ↦ σF4 (x i)) ⨯₃ (fun i ↦ σF4 (y i))) := by
  have h11 : ωF4 + (1 : F4) + 1 = ωF4 := by rw [add_assoc, add_self_F4, add_zero]
  refine vec3_ext ?_ ?_ ?_ <;>
    (simp only [cross_apply, stdU₀Equiv_apply, stdU₀Fun_def, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, map_add, map_mul, map_one, σF4_ωF4, h11,
      sub_eq_add_F4]
     refine sub_eq_zero.mp ?_)
  · calc _ = (2 : F4) * (σF4 (x 0) * σF4 (y 0) + ωF4 * (σF4 (x 0) * σF4 (y 1) +
        σF4 (x 0) * σF4 (y 2) + σF4 (x 1) * σF4 (y 0) + σF4 (x 2) * σF4 (y 0)) + (ωF4 ^ 2 + ωF4) *
        (σF4 (x 1) * σF4 (y 1) + σF4 (x 1) * σF4 (y 2) + σF4 (x 2) * σF4 (y 1) +
          σF4 (x 2) * σF4 (y 2))) := by ring
      _ = 0 := by rw [two_eq_zero_F4, zero_mul]
  · calc _ = (2 : F4) * (σF4 (x 0) * σF4 (y 0) + σF4 (x 0) * σF4 (y 2) + σF4 (x 2) * σF4 (y 0) +
        ωF4 * (σF4 (x 1) * σF4 (y 1) + σF4 (x 1) * σF4 (y 2) + σF4 (x 2) * σF4 (y 1)) +
        (ωF4 + 1) * (σF4 (x 2) * σF4 (y 2))) := by ring
      _ = 0 := by rw [two_eq_zero_F4, zero_mul]
  · calc _ = (2 : F4) * (σF4 (x 0) * σF4 (y 0) + σF4 (x 0) * σF4 (y 1) + σF4 (x 1) * σF4 (y 0) +
        ωF4 * (σF4 (x 1) * σF4 (y 2) + σF4 (x 2) * σF4 (y 1) + σF4 (x 2) * σF4 (y 2)) +
        (ωF4 + 1) * (σF4 (x 1) * σF4 (y 1))) := by ring
      _ = 0 := by rw [two_eq_zero_F4, zero_mul]

/-- Lift of `stdU₀Aut` to `RingAut (TauCeti.Octonion (ZMod 2))`. -/
noncomputable def liftU₀ : RingAut (TauCeti.Octonion (ZMod 2)) :=
  liftLinearEquiv stdU₀Equiv stdU₀Equiv_herm_bridge stdU₀Equiv_cross

/-- Equivariance of `liftU₀` with `stdU₀Aut`. -/
theorem liftU₀_smul_stdVertexToIdempPair (x : UnitaryVertex stdHermForm) :
    liftU₀ • stdVertexToIdempPair x = stdVertexToIdempPair (stdU₀Aut x) :=
  liftLinearEquiv_smul_stdVertexToIdempPair _ _ _ x (stdU₀Aut x)
    ((stdU₀Aut_val x).trans (stdU₀Equiv_apply x.val).symm)

private lemma liftFrob_invol (x : TauCeti.Octonion (ZMod 2)) :
    (let p := ψEquiv.symm (ψEquiv (σF4 (ψEquiv.symm x).1, fun i ↦ σF4 ((ψEquiv.symm x).2 i)));
      ψEquiv (σF4 p.1, fun i ↦ σF4 (p.2 i))) = x := by
  dsimp only; rw [ψEquiv.symm_apply_apply]
  exact (congrArg ψEquiv (Prod.ext (σF4_involutive _) (funext fun i ↦ σF4_involutive _))).trans
    (ψEquiv.apply_symm_apply x)

/-- Lift of `stdFrobAut` to `RingAut (TauCeti.Octonion (ZMod 2))`. -/
noncomputable def liftFrob : RingAut (TauCeti.Octonion (ZMod 2)) where
  toFun x := let p := ψEquiv.symm x; ψEquiv (σF4 p.1, fun i ↦ σF4 (p.2 i))
  invFun x := let p := ψEquiv.symm x; ψEquiv (σF4 p.1, fun i ↦ σF4 (p.2 i))
  left_inv := liftFrob_invol
  right_inv := liftFrob_invol
  map_add' x y := by
    dsimp only; rw [← map_add ψEquiv, map_add ψEquiv.symm, Prod.fst_add, Prod.snd_add]
    exact congrArg ψEquiv (Prod.ext (map_add σF4 _ _) (funext fun i ↦ map_add σF4 _ _))
  map_mul' x y := by
    have hx : ψEquiv (ψEquiv.symm x) = x := ψEquiv.apply_symm_apply x
    have hy : ψEquiv (ψEquiv.symm y) = y := ψEquiv.apply_symm_apply y
    conv_lhs => rw [← hx, ← hy]
    conv_rhs => rw [← hx, ← hy]
    simp only [ψEquiv.symm_apply_apply]; rw [ψEquiv_mul, ψEquiv_mul, ψEquiv.symm_apply_apply]
    refine congrArg ψEquiv (Prod.ext ?_ ?_)
    · dsimp only
      rw [map_add, map_mul, σF4_involutive, stdHermForm_apply, stdHermForm_apply, map_sum]
      exact congrArg _ (Finset.sum_congr rfl fun i _ ↦ by
        rw [map_mul, σF4_involutive, σF4_involutive])
    · dsimp only; refine vec3_ext ?_ ?_ ?_ <;>
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, cross_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
          Function.comp_apply, Fin.succ_zero_eq_one, map_add, map_sub, map_mul]

/-- Action of `liftFrob` on `ψEquiv (c, z)`. -/
@[simp]
theorem liftFrob_ψEquiv (c : F4) (z : Fin 3 → F4) :
    liftFrob (ψEquiv (c, z)) = ψEquiv (σF4 c, fun i ↦ σF4 (z i)) := by
  change ψEquiv (σF4 (ψEquiv.symm (ψEquiv (c, z))).1,
    fun i ↦ σF4 ((ψEquiv.symm (ψEquiv (c, z))).2 i)) = _
  rw [ψEquiv.symm_apply_apply]

/-- Equivariance of `liftFrob` with `stdFrobAut`. -/
theorem liftFrob_smul_stdVertexToIdempPair (x : UnitaryVertex stdHermForm) :
    liftFrob • stdVertexToIdempPair x = stdVertexToIdempPair (stdFrobAut x) := by
  rw [stdVertexToIdempPair_def, smul_mkPair, stdVertexToIdempPair_def]
  refine (mkPair_eq_iff _ _).mpr (Or.inr ?_)
  rw [liftFrob_ψEquiv, σF4_ωF4, ← ψEquiv_one, ← map_add]
  have h1 : ωF4 = 1 + (ωF4 + 1) := by rw [add_comm 1 (ωF4 + 1), add_assoc, add_self_F4, add_zero]
  exact congrArg ψEquiv (Prod.ext h1 (funext fun i ↦ by simp [stdFrobAut_val]))

/-! ### Section 4: Local adjacency characterizations and graph isomorphisms -/

private def z2mul (c₁ c₂ : ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 :=
  (c₁.1 * c₂.1 + c₁.2 * c₂.2, c₁.1 * c₂.2 + c₁.2 * c₂.1 + c₁.2 * c₂.2)

private def z2norm (c : ZMod 2 × ZMod 2) : ZMod 2 := c.1 * c.1 + c.1 * c.2 + c.2 * c.2

private lemma toZ2Coords_mul (x y : F4) :
    toZ2Coords (x * y) = z2mul (toZ2Coords x) (toZ2Coords y) := by
  conv_lhs => rw [← fromZ2Coords_toZ2Coords x, ← fromZ2Coords_toZ2Coords y]
  change toZ2Coords (fromZ2Coords (toZ2Coords x) * fromZ2Coords (toZ2Coords y)) = _
  rw [fromZ2Coords_mul, toZ2Coords_fromZ2Coords]; rfl

private lemma toZ2Coords_herm_self (x : F4) :
    toZ2Coords (σF4 x * x) = (z2norm (toZ2Coords x), 0) := by
  rw [toZ2Coords_mul, toZ2Coords_σF4]
  refine Prod.ext (by simp [z2mul, z2norm]; ring) ?_
  simp only [z2mul]; ring_nf; simp [zmod2_two_eq_zero]

private lemma z2norm_unitary (v : UnitaryVertex stdHermForm) :
    z2norm (toZ2Coords (v.val 0)) + z2norm (toZ2Coords (v.val 1)) +
      z2norm (toZ2Coords (v.val 2)) = 1 := by
  have h := congrArg (fun x ↦ (toZ2Coords x).1) v.norm_eq_one
  rw [stdHermForm_apply, Fin.sum_univ_three, toZ2Coords_add, toZ2Coords_add,
    toZ2Coords_herm_self, toZ2Coords_herm_self, toZ2Coords_herm_self, toZ2Coords_one] at h
  exact h

private lemma eq_zero_or_one_iff_z2 (x : F4) : (x = 0 ∨ x = 1) ↔ (toZ2Coords x).2 = 0 := by
  rcases mem_F4_cases x with rfl | rfl | rfl | rfl <;>
    simp [toZ2Coords_zero, toZ2Coords_one, toZ2Coords_ωF4, toZ2Coords_ωF4_add_one,
      F4_four_distinct.2.1.symm, F4_four_distinct.2.2.1.symm, F4_four_distinct.2.2.2.1.symm,
      F4_four_distinct.2.2.2.2.1.symm]

private lemma eq_omega_iff_z2 (x : F4) : (x = ωF4 ∨ x = ωF4 + 1) ↔ (toZ2Coords x).2 = 1 := by
  rcases mem_F4_cases x with rfl | rfl | rfl | rfl <;>
    simp [toZ2Coords_zero, toZ2Coords_one, toZ2Coords_ωF4, toZ2Coords_ωF4_add_one,
      F4_four_distinct.2.1, F4_four_distinct.2.2.1, F4_four_distinct.2.2.2.1,
      F4_four_distinct.2.2.2.2.1]

private lemma eq_one_iff_z2 (x : F4) : x = 1 ↔ toZ2Coords x = (1, 0) :=
  ⟨fun h ↦ h ▸ toZ2Coords_one, fun h ↦ toZ2Coords_inj (h.trans toZ2Coords_one.symm)⟩

private lemma mem_stdPartW_z2_iff (v : UnitaryVertex stdHermForm) :
    v ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      (z2mul (z2mul (toZ2Coords (v.val 0)) (toZ2Coords (v.val 1)))
        (toZ2Coords (v.val 2))).2 = 0 := by
  rw [mem_stdPartW_iff, eq_zero_or_one_iff_z2, toZ2Coords_mul, toZ2Coords_mul]

private lemma vec3_eq_zero_iff (f : Fin 3 → ZMod 2) :
    f = 0 ↔ f 0 = 0 ∧ f 1 = 0 ∧ f 2 = 0 :=
  ⟨fun h ↦ ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩, fun ⟨h0, h1, h2⟩ ↦ vec3_ext h0 h1 h2⟩

private lemma partWtilde_std_iff_not_partW (v : UnitaryVertex stdHermForm) :
    v ∈ partWtilde stdHermForm
        (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
          stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)) ↔
      v ∉ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  refine ⟨fun hWt hW ↦ Set.disjoint_left.mp
      isNonIsoHyperovalPartition_std.partW_disjoint_partWtilde hW hWt, fun hnW ↦ ?_⟩
  have hmem : v ∈ (Set.univ : Set (UnitaryVertex stdHermForm)) := Set.mem_univ v
  rw [← isNonIsoHyperovalPartition_std.partW_union_partWtilde_eq_univ] at hmem
  exact (hmem : v ∈ partW _ _ ∨ v ∈ partWtilde _ _).resolve_left hnW

private lemma bool_not_iff (b : Bool) : (!b) = true ↔ ¬(b = true) := by
  cases b <;> decide

private lemma bool_eq_iff_true_iff (a b : Bool) : (a = b) → (a = true ↔ b = true) := by
  cases a <;> cases b <;> decide

private def adj100Check (c₀ c₁ c₂ : ZMod 2 × ZMod 2) : Bool :=
  let (a₀, b₀) := c₀; let (a₁, b₁) := c₁; let (a₂, b₂) := c₂
  let inW := (z2mul (z2mul c₀ c₁) c₂).2 == 0
  let v0 := (1 + a₀ + b₀ == 0) && (a₁ + b₁ + b₂ == 0) && (a₂ + b₁ + b₂ == 0)
  let w0 := (1 + a₀ == 0) && (a₁ + b₂ == 0) && (a₂ + b₁ == 0)
  !(z2norm c₀ + z2norm c₁ + z2norm c₂ == 1) ||
    ((!((c₀ == (1, 0)) && (c₁ == (0, 0)) && (c₂ == (0, 0))) &&
      ((inW && (b₀ == 1)) || (!inW && (c₀ == (1, 0))))) ==
     ((!v0 && w0) || (v0 && !w0)))

private lemma adj_100_z2_decide (c₀ c₁ c₂ : ZMod 2 × ZMod 2)
    (hn : z2norm c₀ + z2norm c₁ + z2norm c₂ = 1) :
    (¬(c₀ = (1, 0) ∧ c₁ = (0, 0) ∧ c₂ = (0, 0)) ∧
      (((z2mul (z2mul c₀ c₁) c₂).2 = 0 ∧ c₀.2 = 1) ∨
        ((z2mul (z2mul c₀ c₁) c₂).2 ≠ 0 ∧ c₀ = (1, 0)))) ↔
      ((¬(1 + c₀.1 + c₀.2 = 0 ∧ c₁.1 + c₁.2 + c₂.2 = 0 ∧ c₂.1 + c₁.2 + c₂.2 = 0) ∧
          (1 + c₀.1 = 0 ∧ c₁.1 + c₂.2 = 0 ∧ c₂.1 + c₁.2 = 0)) ∨
        ((1 + c₀.1 + c₀.2 = 0 ∧ c₁.1 + c₁.2 + c₂.2 = 0 ∧ c₂.1 + c₁.2 + c₂.2 = 0) ∧
          ¬(1 + c₀.1 = 0 ∧ c₁.1 + c₂.2 = 0 ∧ c₂.1 + c₁.2 = 0))) := by
  have h : ∀ p₀ p₁ p₂ : ZMod 2 × ZMod 2, adj100Check p₀ p₁ p₂ = true := by decide
  have h1 := h c₀ c₁ c₂
  simp only [adj100Check, hn, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
  have h2 := bool_eq_iff_true_iff _ _ h1
  simpa only [Bool.and_eq_true, Bool.or_eq_true, bool_not_iff, beq_iff_eq, ne_eq, and_assoc] using
    h2

/-- Local adjacency characterization at any unit-norm vector `u` with coordinates `![1, 0, 0]`. -/
theorem adj_iff_at_val_100 {u : UnitaryVertex stdHermForm} (hu : u.val = ![1, 0, 0])
    (v : UnitaryVertex stdHermForm) :
    stdSwitchedGraphᶜ.Adj u v ↔
      g2TwoGraph.Adj (stdVertexToIdempPair u) (stdVertexToIdempPair v) := by
  have huW : u ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by rw [mem_stdPartW_iff, hu]; simp
  have huWt : u ∉ partWtilde stdHermForm
      (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
        stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)) := fun h ↦
    (partWtilde_std_iff_not_partW u).mp h huW
  have hh : stdHermForm u.val v.val = v.val 0 := by
    rw [hu, stdHermForm_apply, Fin.sum_univ_three]; simp
  have huv : u = v ↔ toZ2Coords (v.val 0) = (1, 0) ∧ toZ2Coords (v.val 1) = (0, 0) ∧
      toZ2Coords (v.val 2) = (0, 0) := by
    rw [UnitaryVertex.ext_iff, hu]
    refine ⟨fun h ↦ ⟨by rw [← h]; simp [toZ2Coords_one], by rw [← h]; simp [toZ2Coords_zero],
      by rw [← h]; simp [toZ2Coords_zero]⟩, fun ⟨h0, h1, h2⟩ ↦ vec3_ext
      (toZ2Coords_inj (h0.trans toZ2Coords_one.symm)).symm
      (toZ2Coords_inj (h1.trans toZ2Coords_zero.symm)).symm
      (toZ2Coords_inj (h2.trans toZ2Coords_zero.symm)).symm⟩
  rw [stdSwitchedGraph_def, switchedGraph_compl_adj_iff isSymm_stdHermForm (by simp)
    isNonIsoHyperovalPartition_std, stdVertexToIdempPair_of_val_100 hu,
    stdVertexToIdempPair_eq_mkPair10 v, adj_baseIdempPair_mkPair_iff]
  simp only [huW, huWt, true_and, false_and, false_or, or_false, partWtilde_std_iff_not_partW, hh,
    eq_omega_iff_z2, mem_stdPartW_z2_iff, ne_eq, huv, eq_one_iff_z2, vec3_eq_zero_iff,
    ψEquiv_apply, toZ2Coords_ωF4, zero_add, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  exact adj_100_z2_decide (toZ2Coords (v.val 0)) (toZ2Coords (v.val 1))
    (toZ2Coords (v.val 2)) (z2norm_unitary v)

private def adj11ωCheck (c₀ c₁ c₂ : ZMod 2 × ZMod 2) : Bool :=
  let (a₀, b₀) := c₀; let (a₁, b₁) := c₁; let (a₂, b₂) := c₂
  let inW := (z2mul (z2mul c₀ c₁) c₂).2 == 0
  let hv := c₀ + c₁ + z2mul (1, 1) c₂
  let v0 := (1 + a₀ + b₀ == 0) && (a₁ + b₁ + b₂ == 0) &&
    ((a₂ + b₁ + b₂) + ((1 + b₀ + b₀) + (a₂ + b₁)) == 0)
  let w0 := ((1 + a₀) + (a₁ + b₁ + b₂) == 0) && ((a₁ + b₂) + (1 + a₀ + b₀) == 0) &&
    (a₂ + b₁ == 0)
  !(z2norm c₀ + z2norm c₁ + z2norm c₂ == 1) ||
    ((!((c₀ == (1, 0)) && (c₁ == (1, 0)) && (c₂ == (0, 1))) &&
      ((!inW && (hv.2 == 1)) || (inW && (hv == (1, 0))))) ==
     ((!v0 && w0) || (v0 && !w0)))

private lemma adj_11ω_z2_decide (c₀ c₁ c₂ : ZMod 2 × ZMod 2)
    (hn : z2norm c₀ + z2norm c₁ + z2norm c₂ = 1) :
    (¬(c₀ = (1, 0) ∧ c₁ = (1, 0) ∧ c₂ = (0, 1)) ∧
      (((z2mul (z2mul c₀ c₁) c₂).2 ≠ 0 ∧ (c₀ + c₁ + z2mul (1, 1) c₂).2 = 1) ∨
        ((z2mul (z2mul c₀ c₁) c₂).2 = 0 ∧ c₀ + c₁ + z2mul (1, 1) c₂ = (1, 0)))) ↔
      ((¬(1 + c₀.1 + c₀.2 = 0 ∧ c₁.1 + c₁.2 + c₂.2 = 0 ∧
          (c₂.1 + c₁.2 + c₂.2) + ((1 + c₀.2 + c₀.2) + (c₂.1 + c₁.2)) = 0) ∧
          ((1 + c₀.1) + (c₁.1 + c₁.2 + c₂.2) = 0 ∧
            (c₁.1 + c₂.2) + (1 + c₀.1 + c₀.2) = 0 ∧ c₂.1 + c₁.2 = 0)) ∨
        ((1 + c₀.1 + c₀.2 = 0 ∧ c₁.1 + c₁.2 + c₂.2 = 0 ∧
          (c₂.1 + c₁.2 + c₂.2) + ((1 + c₀.2 + c₀.2) + (c₂.1 + c₁.2)) = 0) ∧
          ¬((1 + c₀.1) + (c₁.1 + c₁.2 + c₂.2) = 0 ∧
            (c₁.1 + c₂.2) + (1 + c₀.1 + c₀.2) = 0 ∧ c₂.1 + c₁.2 = 0))) := by
  have h : ∀ p₀ p₁ p₂ : ZMod 2 × ZMod 2, adj11ωCheck p₀ p₁ p₂ = true := by decide
  have h1 := h c₀ c₁ c₂
  simp only [adj11ωCheck, hn, beq_self_eq_true, Bool.not_true, Bool.false_or, beq_iff_eq] at h1
  have h2 := bool_eq_iff_true_iff _ _ h1
  simpa only [Bool.and_eq_true, Bool.or_eq_true, bool_not_iff, beq_iff_eq, ne_eq, and_assoc] using
    h2

private lemma upperShear_e2_invol (x : TauCeti.Octonion (ZMod 2)) :
    upperShear ![0, 0, 1] (upperShear ![0, 0, 1] x) = x := by
  have h4 : (4 : ZMod 2) = 0 := rfl
  refine oct_ext_coords ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [upperShear_apply, vec3_dotProduct, cross_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
      Function.comp_apply, Fin.succ_zero_eq_one, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add, zmod2_sub_eq_add]
  all_goals (ring_nf; simp only [zmod2_two_eq_zero, h4, mul_zero, add_zero])

/-- Local adjacency characterization at any unit-norm vector `u` with coordinates `![1, 1, ωF4]`. -/
theorem adj_iff_at_val_11ω {u : UnitaryVertex stdHermForm} (hu : u.val = ![1, 1, ωF4])
    (v : UnitaryVertex stdHermForm) :
    stdSwitchedGraphᶜ.Adj u v ↔
      g2TwoGraph.Adj (stdVertexToIdempPair u) (stdVertexToIdempPair v) := by
  let s : RingAut (TauCeti.Octonion (ZMod 2)) := upperShear ![0, 0, 1]
  have huW : u ∉ partW stdHermForm (stdT₀ ∪ stdT 1) := by
    rw [mem_stdPartW_z2_iff, hu]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
      toZ2Coords_one, toZ2Coords_ωF4]
    decide
  have huWt := (partWtilde_std_iff_not_partW u).mpr huW
  have hh : toZ2Coords (stdHermForm u.val v.val) =
      toZ2Coords (v.val 0) + toZ2Coords (v.val 1) + z2mul (1, 1) (toZ2Coords (v.val 2)) := by
    rw [hu, stdHermForm_apply, Fin.sum_univ_three]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
      Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, map_one, one_mul, σF4_ωF4]
    rw [toZ2Coords_add, toZ2Coords_add, toZ2Coords_mul, toZ2Coords_ωF4_add_one]
  have huv : u = v ↔ toZ2Coords (v.val 0) = (1, 0) ∧ toZ2Coords (v.val 1) = (1, 0) ∧
      toZ2Coords (v.val 2) = (0, 1) := by
    rw [UnitaryVertex.ext_iff, hu]
    refine ⟨fun h ↦ ⟨by rw [← h]; simp [toZ2Coords_one], by rw [← h]; simp [toZ2Coords_one],
      by rw [← h]; simp [toZ2Coords_ωF4]⟩, fun ⟨h0, h1, h2⟩ ↦ vec3_ext
      (toZ2Coords_inj (h0.trans toZ2Coords_one.symm)).symm
      (toZ2Coords_inj (h1.trans toZ2Coords_one.symm)).symm
      (toZ2Coords_inj (h2.trans toZ2Coords_ωF4.symm)).symm⟩
  let e := ψEquiv (ωF4, v.val)
  have he := isNontrivialIdempotent_ψEquiv v
  have hs_adj : g2TwoGraph.Adj (stdVertexToIdempPair u) (stdVertexToIdempPair v) ↔
      g2TwoGraph.Adj baseIdempPair (s • stdVertexToIdempPair v) := by
    rw [stdVertexToIdempPair_of_val_11ω hu]
    have hss : s • (s • stdVertexToIdempPair v) = stdVertexToIdempPair v := by
      rw [← mul_smul]
      exact (congrArg (· • stdVertexToIdempPair v)
        (RingEquiv.ext upperShear_e2_invol)).trans (one_smul _ _)
    conv_lhs => rw [← hss, ← ringAutToGraphAut_apply s, ← ringAutToGraphAut_apply s]
    exact (ringAutToGraphAut s).map_rel_iff
  have hs_pair : s • stdVertexToIdempPair v = mkPair10 (s e).v (s e).w
      (isNontrivialIdempotent_coords (ringAut_map_isNontrivialIdempotent s he)).2 := by
    rw [stdVertexToIdempPair_def, smul_mkPair]
    have hc := isNontrivialIdempotent_coords (ringAut_map_isNontrivialIdempotent s he)
    rw [← mkPair_eq_mkPair10 (s e).a hc.2]
    exact (mkPair_eq_iff _ _).mpr (Or.inl (TauCeti.Octonion.ext rfl hc.1.symm rfl rfl))
  rw [stdSwitchedGraph_def, switchedGraph_compl_adj_iff isSymm_stdHermForm (by simp)
    isNonIsoHyperovalPartition_std, hs_adj, hs_pair, adj_baseIdempPair_mkPair_iff]
  simp only [huW, huWt, true_and, false_and, false_or, partWtilde_std_iff_not_partW,
    eq_omega_iff_z2, mem_stdPartW_z2_iff, ne_eq, huv, eq_one_iff_z2, hh]
  simp only [s, e, vec3_eq_zero_iff, upperShear_apply, ψEquiv_apply, toZ2Coords_ωF4,
    vec3_dotProduct, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, mul_zero, mul_one, one_mul, zero_mul, add_zero, zero_add,
    zmod2_sub_eq_add]
  exact adj_11ω_z2_decide (toZ2Coords (v.val 0)) (toZ2Coords (v.val 1))
    (toZ2Coords (v.val 2)) (z2norm_unitary v)

private lemma stdU₀Aut_mem_partW_z2 :
    ∀ c₀ c₁ c₂ : ZMod 2 × ZMod 2,
      z2norm c₀ + z2norm c₁ + z2norm c₂ = 1 →
      ((z2mul (z2mul (c₀ + c₁ + c₂) (c₀ + z2mul (0, 1) c₁ + z2mul (1, 1) c₂))
        (c₀ + z2mul (1, 1) c₁ + z2mul (0, 1) c₂)).2 = 0 ↔
       (z2mul (z2mul c₀ c₁) c₂).2 = 0) := by
  decide

private lemma stdU₀Aut_mem_partW (x : UnitaryVertex stdHermForm) :
    stdU₀Aut x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  rw [mem_stdPartW_z2_iff, mem_stdPartW_z2_iff, stdU₀Aut_val, stdU₀Fun_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    toZ2Coords_add, toZ2Coords_mul, toZ2Coords_ωF4, toZ2Coords_one]
  rw [show ((0, 1) : ZMod 2 × ZMod 2) + (1, 0) = (1, 1) from rfl]
  exact stdU₀Aut_mem_partW_z2 (toZ2Coords (x.val 0)) (toZ2Coords (x.val 1))
    (toZ2Coords (x.val 2)) (z2norm_unitary x)

private lemma stdPermAut_mem_partW (σ : Equiv.Perm (Fin 3)) (x : UnitaryVertex stdHermForm) :
    stdPermAut σ x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  rw [mem_stdPartW_iff, mem_stdPartW_iff]
  have hprod : (∏ i : Fin 3, (stdPermAut σ x).val i) = ∏ i : Fin 3, x.val i := by
    simp only [stdPermAut_val, stdPermEquiv_apply]
    exact Equiv.prod_comp σ.symm fun i ↦ x.val i
  simp only [Fin.prod_univ_three] at hprod
  rw [hprod]

private lemma stdDiagAut_mem_partW (d : Fin 3 → F4ˣ) (hdet : d 0 * d 1 * d 2 = 1)
    (x : UnitaryVertex stdHermForm) :
    stdDiagAut d hdet x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  rw [mem_stdPartW_iff, mem_stdPartW_iff]
  have hval : (stdDiagAut d hdet x).val 0 * (stdDiagAut d hdet x).val 1 *
      (stdDiagAut d hdet x).val 2 = x.val 0 * x.val 1 * x.val 2 := by
    simp only [stdDiagAut_val, stdDiagEquiv_apply]
    calc (d 0 : F4) * x.val 0 * ((d 1 : F4) * x.val 1) * ((d 2 : F4) * x.val 2)
        = ((d 0 * d 1 * d 2 : F4ˣ) : F4) * (x.val 0 * x.val 1 * x.val 2) := by push_cast; ring
      _ = x.val 0 * x.val 1 * x.val 2 := by rw [hdet, Units.val_one, one_mul]
  rw [hval]

private lemma stdFrobAut_mem_partW (x : UnitaryVertex stdHermForm) :
    stdFrobAut x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
      x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  rw [mem_stdPartW_iff, mem_stdPartW_iff]
  simp only [stdFrobAut_val, ← map_mul]
  have h0 : σF4 (x.val 0 * x.val 1 * x.val 2) = 0 ↔ x.val 0 * x.val 1 * x.val 2 = 0 :=
    map_eq_zero σF4
  have h1 : σF4 (x.val 0 * x.val 1 * x.val 2) = 1 ↔ x.val 0 * x.val 1 * x.val 2 = 1 :=
    ⟨fun h ↦ σF4.injective (h.trans (map_one σF4).symm), fun h ↦ by rw [h, map_one]⟩
  rw [h0, h1]

private lemma exists_word_and_lift (u : UnitaryVertex stdHermForm) :
    ∃ (φ : stdSwitchedGraph ≃g stdSwitchedGraph) (g : RingAut (TauCeti.Octonion (ZMod 2))),
      (∀ x, φ x ∈ partW stdHermForm (stdT₀ ∪ stdT 1) ↔
        x ∈ partW stdHermForm (stdT₀ ∪ stdT 1)) ∧
      (∀ x, g • stdVertexToIdempPair x = stdVertexToIdempPair (φ x)) ∧
      (φ u = u₁Std ∨ φ u = u₃Std) := by
  rcases exists_stdSwitchedWord_to_u₁_or_u₃ u with
    ⟨σ, d, hdet, h⟩ | ⟨d, hdet, h⟩ | ⟨d, hdet, h⟩ | ⟨d, hdet, h⟩
  · refine ⟨(stdPermAut σ).trans (stdDiagAut d hdet), liftDiag d hdet * liftPerm σ,
      fun x ↦ by simp only [RelIso.trans_apply]; rw [stdDiagAut_mem_partW, stdPermAut_mem_partW],
      fun x ↦ by simp only [RelIso.trans_apply, mul_smul, liftPerm_smul_stdVertexToIdempPair,
        liftDiag_smul_stdVertexToIdempPair], Or.inl h⟩
  · refine ⟨(stdDiagAut d hdet).trans stdU₀Aut, liftU₀ * liftDiag d hdet,
      fun x ↦ by simp only [RelIso.trans_apply]; rw [stdU₀Aut_mem_partW, stdDiagAut_mem_partW],
      fun x ↦ by simp only [RelIso.trans_apply, mul_smul, liftDiag_smul_stdVertexToIdempPair,
        liftU₀_smul_stdVertexToIdempPair], Or.inl h⟩
  · exact ⟨stdDiagAut d hdet, liftDiag d hdet, stdDiagAut_mem_partW d hdet,
      liftDiag_smul_stdVertexToIdempPair d hdet, Or.inr h⟩
  · refine ⟨(stdDiagAut d hdet).trans stdFrobAut, liftFrob * liftDiag d hdet,
      fun x ↦ by simp only [RelIso.trans_apply]; rw [stdFrobAut_mem_partW, stdDiagAut_mem_partW],
      fun x ↦ by simp only [RelIso.trans_apply, mul_smul, liftDiag_smul_stdVertexToIdempPair,
        liftFrob_smul_stdVertexToIdempPair], Or.inr h⟩

private noncomputable def u₁₀ : UnitaryVertex stdHermForm :=
  ⟨![1, 0, 0], by rw [stdHermForm_fin3]; simp⟩

private noncomputable def u₃₀ : UnitaryVertex stdHermForm :=
  ⟨![1, 1, ωF4], (stdHermForm_self_eq_one_iff _).mpr (Or.inr fun i ↦ by
    fin_cases i <;> [exact one_ne_zero; exact one_ne_zero; exact ωF4_ne_zero])⟩

private lemma u₃Std_not_mem_partW : u₃Std ∉ partW stdHermForm (stdT₀ ∪ stdT 1) := by
  let φ := switchedGraphIsoStd isSymm_stdHermForm nondegenerate_stdHermForm (by simp)
    isNonIsoHyperovalPartition_std
  have hwt : φ.symm u₃Std ∈ partWtilde stdHermForm
      (stdT (Units.mk0 ωF4 ωF4_ne_zero) ∪
        stdT (Units.mk0 (ωF4 + 1) F4_four_distinct.2.2.1.symm)) :=
    (switchedGraphIsoStd_mem_partWtilde isSymm_stdHermForm nondegenerate_stdHermForm (by simp)
      isNonIsoHyperovalPartition_std (φ.symm u₃Std)).mp (by simpa [φ] using u₃Std_mem_partWtilde)
  have hnot : φ.symm u₃Std ∉ partW stdHermForm (stdT₀ ∪ stdT 1) := fun h ↦
    Set.disjoint_left.mp isNonIsoHyperovalPartition_std.partW_disjoint_partWtilde h hwt
  intro h
  exact hnot ((switchedGraphIsoStd_mem_partW isSymm_stdHermForm nondegenerate_stdHermForm (by simp)
    isNonIsoHyperovalPartition_std (φ.symm u₃Std)).mp (by simpa [φ] using h))

private lemma exists_word_to_100_or_11ω (u : UnitaryVertex stdHermForm) :
    ∃ (φ : stdSwitchedGraph ≃g stdSwitchedGraph) (g : RingAut (TauCeti.Octonion (ZMod 2))),
      (∀ x, g • stdVertexToIdempPair x = stdVertexToIdempPair (φ x)) ∧
      (φ u = u₁₀ ∨ φ u = u₃₀) := by
  obtain ⟨φ₁, g₁, hW₁, hl₁, hu₁⟩ := exists_word_and_lift u₁₀
  have h1W : u₁₀ ∈ partW stdHermForm (stdT₀ ∪ stdT 1) := by rw [mem_stdPartW_iff]; simp [u₁₀]
  have hφ₁ : φ₁ u₁₀ = u₁Std := hu₁.resolve_right fun h ↦
    u₃Std_not_mem_partW (h ▸ (hW₁ u₁₀).mpr h1W)
  obtain ⟨φ₃, g₃, hW₃, hl₃, hu₃⟩ := exists_word_and_lift u₃₀
  have h3nW : u₃₀ ∉ partW stdHermForm (stdT₀ ∪ stdT 1) := by
    rw [mem_stdPartW_iff]; simp [u₃₀, F4_four_distinct.2.1.symm, F4_four_distinct.2.2.2.1.symm]
  have hφ₃ : φ₃ u₃₀ = u₃Std := hu₃.resolve_left fun h ↦
    h3nW ((hW₃ u₃₀).mp (h ▸ u₁Std_mem_partW))
  obtain ⟨φu, gu, _, hlu, hu⟩ := exists_word_and_lift u
  have lift_symm : ∀ (ψ : stdSwitchedGraph ≃g stdSwitchedGraph)
      (g : RingAut (TauCeti.Octonion (ZMod 2))),
      (∀ x, g • stdVertexToIdempPair x = stdVertexToIdempPair (ψ x)) →
      ∀ y, g⁻¹ • stdVertexToIdempPair y = stdVertexToIdempPair (ψ.symm y) := fun ψ g hl y ↦ by
    conv_lhs => rw [← ψ.apply_symm_apply y, ← hl (ψ.symm y), inv_smul_smul]
  rcases hu with hu | hu
  · refine ⟨φu.trans φ₁.symm, g₁⁻¹ * gu, fun x ↦ ?_, Or.inl ?_⟩
    · simp only [RelIso.trans_apply, mul_smul, hlu, lift_symm φ₁ g₁ hl₁]
    · simp only [RelIso.trans_apply, hu, ← hφ₁, φ₁.symm_apply_apply]
  · refine ⟨φu.trans φ₃.symm, g₃⁻¹ * gu, fun x ↦ ?_, Or.inr ?_⟩
    · simp only [RelIso.trans_apply, mul_smul, hlu, lift_symm φ₃ g₃ hl₃]
    · simp only [RelIso.trans_apply, hu, ← hφ₃, φ₃.symm_apply_apply]

private lemma stdSwitchedCompl_adj_iff (u v : UnitaryVertex stdHermForm) :
    stdSwitchedGraphᶜ.Adj u v ↔
      g2TwoGraph.Adj (stdVertexToIdempPair u) (stdVertexToIdempPair v) := by
  obtain ⟨φ, g, hl, hu⟩ := exists_word_to_100_or_11ω u
  have hφ : stdSwitchedGraphᶜ.Adj u v ↔ stdSwitchedGraphᶜ.Adj (φ u) (φ v) := by
    simp only [SimpleGraph.compl_adj, φ.injective.ne_iff, φ.map_rel_iff]
  have hg : g2TwoGraph.Adj (stdVertexToIdempPair u) (stdVertexToIdempPair v) ↔
      g2TwoGraph.Adj (stdVertexToIdempPair (φ u)) (stdVertexToIdempPair (φ v)) := by
    rw [← hl u, ← hl v, ← ringAutToGraphAut_apply g, ← ringAutToGraphAut_apply g]
    exact (ringAutToGraphAut g).map_rel_iff.symm
  rw [hφ, hg]
  rcases hu with hu | hu <;> rw [hu]
  · exact adj_iff_at_val_100 rfl (φ v)
  · exact adj_iff_at_val_11ω rfl (φ v)

/-- Explicit graph isomorphism `stdSwitchedGraphᶜ ≃g g2TwoGraph`. -/
noncomputable def stdSwitchedComplIsoG2 : stdSwitchedGraphᶜ ≃g g2TwoGraph where
  toEquiv := stdVertexToIdempPairEquiv
  map_rel_iff' {u v} := (stdSwitchedCompl_adj_iff u v).symm

/-- Pointwise evaluation of `stdSwitchedComplIsoG2`. -/
@[simp]
theorem stdSwitchedComplIsoG2_apply (u : UnitaryVertex stdHermForm) :
    stdSwitchedComplIsoG2 u = stdVertexToIdempPair u := by rfl

/-- Local adjacency characterization at `u₁Std`. -/
theorem adj_iff_at_u₁Std (v : UnitaryVertex stdHermForm) :
    stdSwitchedGraphᶜ.Adj u₁Std v ↔
      g2TwoGraph.Adj (stdVertexToIdempPair u₁Std) (stdVertexToIdempPair v) :=
  stdSwitchedCompl_adj_iff u₁Std v

/-- Local adjacency characterization at `u₃Std`. -/
theorem adj_iff_at_u₃Std (v : UnitaryVertex stdHermForm) :
    stdSwitchedGraphᶜ.Adj u₃Std v ↔
      g2TwoGraph.Adj (stdVertexToIdempPair u₃Std) (stdVertexToIdempPair v) :=
  stdSwitchedCompl_adj_iff u₃Std v

open scoped LinearAlgebra.Projectivization in
/-- Explicit graph isomorphism from the complementary switched graph `(switchedGraph h H₀)ᶜ` to
the octonion `G₂(2)`-graph `g2TwoGraph`. -/
noncomputable def switchedGraphComplIsoG2 {V : Type*} [AddCommGroup V] [Module F4 V]
    [FiniteDimensional F4 V] {h : V →ₛₗ[σF4] V →ₗ[F4] F4} (hh : h.IsSymm)
    (hnd : h.Nondegenerate) (hdim : Module.finrank F4 V = 3)
    {H₀ H₁ : Set (ℙ F4 V)} (hp : IsNonIsoHyperovalPartition h H₀ H₁) :
    (switchedGraph h H₀)ᶜ ≃g g2TwoGraph :=
  let iso := switchedGraphIsoStd hh hnd hdim hp
  { toEquiv := iso.toEquiv.trans stdSwitchedComplIsoG2.toEquiv
    map_rel_iff' := fun {u v} ↦ by
      have h1 : (switchedGraph h H₀)ᶜ.Adj u v ↔ stdSwitchedGraphᶜ.Adj (iso u) (iso v) := by
        simp only [SimpleGraph.compl_adj, stdSwitchedGraph_def, iso.injective.ne_iff,
          iso.map_rel_iff]
      exact stdSwitchedComplIsoG2.map_rel_iff.trans h1.symm }

end Papers.arxiv_2601_12235
