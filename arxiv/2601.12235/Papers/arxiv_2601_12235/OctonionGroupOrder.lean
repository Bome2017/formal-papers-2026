module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koichi Inoue, "An alternative construction
   of the $G_2(2)$-graph", arXiv:2601.12235, https://arxiv.org/abs/2601.12235. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2601_12235/README.md.
-/

public import PaperLib.AlgebraicTopology.SimplicialComplex.LocallyInjective
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Papers.arxiv_2601_12235.OctonionAutomorphisms
public import Papers.arxiv_2601_12235.OctonionIdempotents
public import Papers.arxiv_2601_12235.G2TwoGraph

import Mathlib.GroupTheory.GroupAction.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.FinCases
import TauCeti.LinearAlgebra.Matrix.CrossProduct

/-!
# Exact order of `G₂(2)` and `RingAut (Octonion (ZMod 2)) ≃* SimpleGraph.Aut g2TwoGraph`

Computes `Nat.card (RingAut (TauCeti.Octonion (ZMod 2))) = 12096` by classifying the stabilizer
of `baseIdempPair` as `GL(3, 2) ⋊ C₂` of order `336`, proves `Nat.card (SimpleGraph.Aut
g2TwoGraph) ≤ 12096` via the `7 + 7` neighbor partition and basis rigidity, and establishes
`ringAutMulEquivGraphAut : RingAut (TauCeti.Octonion (ZMod 2)) ≃* SimpleGraph.Aut g2TwoGraph`.
-/

public section

namespace Papers.arxiv_2601_12235

open Matrix

private theorem zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x <;> [exact Or.inl rfl; exact Or.inr rfl]
private theorem zmod2_add_self (x : ZMod 2) : x + x = 0 := by fin_cases x <;> rfl
private theorem zmod2_add_cancel_right (a b : ZMod 2) : a + b + b = a := by
  rw [add_assoc, zmod2_add_self, add_zero]
private theorem zmod2_neg_eq (x : ZMod 2) : -x = x := by fin_cases x <;> rfl
private theorem zmod2_one_ne_zero : (1 : ZMod 2) ≠ 0 := one_ne_zero
private theorem zmod2_eq_of_iff (c a b : ZMod 2) (h : a = c ↔ b = c) : a = b := by
  rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases a with rfl | rfl <;>
    rcases zmod2_cases b with rfl | rfl <;>
    (first
      | rfl
      | exact absurd (h.mpr rfl) zero_ne_one
      | exact absurd (h.mp rfl) zero_ne_one
      | exact absurd (h.mp rfl) one_ne_zero
      | exact absurd (h.mpr rfl) one_ne_zero)
private theorem vec_add_self (u : Fin 3 → ZMod 2) : u + u = 0 := funext fun _ ↦ zmod2_add_self _
private theorem vec_add_eq_zero_iff (u v : Fin 3 → ZMod 2) : u + v = 0 ↔ u = v :=
  ⟨fun h ↦ by simpa [add_assoc, vec_add_self] using congrArg (· + v) h, fun h ↦ h ▸ vec_add_self v⟩
private theorem pi_single_ne_zero (i : Fin 3) : (Pi.single i 1 : Fin 3 → ZMod 2) ≠ 0 :=
  fun h ↦ zmod2_one_ne_zero (by simpa using congrFun h i)
private theorem one_add_oct10 (v w : Fin 3 → ZMod 2) :
    (1 + (⟨1, 0, v, w⟩ : TauCeti.Octonion (ZMod 2))) = ⟨0, 1, v, w⟩ := by
  refine TauCeti.Octonion.ext ?_ ?_ (by simp) (by simp) <;> simp [zmod2_add_self]
private theorem cross_zero (v : Fin 3 → ZMod 2) : v ⨯₃ 0 = 0 := map_zero (crossProduct v)
private theorem dot_cross_self_zero (u v : Fin 3 → ZMod 2) : u ⬝ᵥ (u ⨯₃ v) = 0 := by
  rw [← triple_product_permutation, cross_self, dotProduct_zero]
private theorem dot_cross_right_zero (u v : Fin 3 → ZMod 2) : v ⬝ᵥ (u ⨯₃ v) = 0 := by
  rw [triple_product_permutation, cross_self, dotProduct_zero]

private theorem cross_eq_zero_iff_eq {v₁ v₂ : Fin 3 → ZMod 2} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0)
    (h : v₁ ⨯₃ v₂ = 0) : v₁ = v₂ := by
  have h01 : v₁ 0 * v₂ 1 = v₁ 1 * v₂ 0 := by simpa [cross_apply, sub_eq_zero] using congrFun h 2
  have h02 : v₁ 0 * v₂ 2 = v₁ 2 * v₂ 0 :=
    Eq.symm (by simpa [cross_apply, sub_eq_zero] using congrFun h 1)
  have h12 : v₁ 1 * v₂ 2 = v₁ 2 * v₂ 1 := by simpa [cross_apply, sub_eq_zero] using congrFun h 0
  have hmul (i j : Fin 3) : v₁ i * v₂ j = v₁ j * v₂ i := by
    fin_cases i <;> fin_cases j <;>
      (first | rfl | exact h01 | exact h01.symm |
        exact h02 | exact h02.symm | exact h12 | exact h12.symm)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv₁; obtain ⟨k, hk⟩ := Function.ne_iff.mp hv₂
  have hvi := (zmod2_cases (v₁ i)).resolve_left hi
  have hv₂i : v₂ i = 1 := (zmod2_cases (v₂ i)).resolve_left fun h0 ↦ by
    have hvik := hmul i k; simp [hvi, (zmod2_cases (v₂ k)).resolve_left hk, h0] at hvik
  ext j; simpa [hvi, hv₂i] using (hmul i j).symm

private theorem eq_cross_of_dot_zero {v v₂ w : Fin 3 → ZMod 2} (hv : v ≠ 0) (hv₂ : v₂ ≠ 0)
    (hne : v ≠ v₂) (hw : w ≠ 0) (hvw : v ⬝ᵥ w = 0) (hv₂w : v₂ ⬝ᵥ w = 0) : w = v ⨯₃ v₂ :=
  (cross_eq_zero_iff_eq (fun h ↦ hne (cross_eq_zero_iff_eq hv hv₂ h)) hw (by
    rw [cross_cross_eq_smul_sub_smul, hvw, hv₂w, zero_smul, zero_smul, sub_self])).symm

private theorem exists_common_dot_one {v₁ v₂ : Fin 3 → ZMod 2} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ∃ w : Fin 3 → ZMod 2, w ≠ 0 ∧ v₁ ⬝ᵥ w = 1 ∧ v₂ ⬝ᵥ w = 1 := by
  by_cases h : ∃ k : Fin 3, v₁ k = 1 ∧ v₂ k = 1
  · rcases h with ⟨k, hk1, hk2⟩
    exact ⟨Pi.single k 1, pi_single_ne_zero k, by simp [hk1], by simp [hk2]⟩
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hv₁; obtain ⟨j, hj⟩ := Function.ne_iff.mp hv₂
    have hvi := (zmod2_cases (v₁ i)).resolve_left hi
    have hvj := (zmod2_cases (v₂ j)).resolve_left hj
    have hv₂i := (zmod2_cases (v₂ i)).resolve_right fun h1 ↦ h ⟨i, hvi, h1⟩
    have hv₁j := (zmod2_cases (v₁ j)).resolve_right fun h1 ↦ h ⟨j, h1, hvj⟩
    have hij : i ≠ j := fun h' ↦ by subst h'; exact zero_ne_one (hv₁j.symm.trans hvi)
    exact ⟨Pi.single i 1 + Pi.single j 1,
      fun h0 ↦ zmod2_one_ne_zero (by simpa [hij] using congrFun h0 i),
      by simp [dotProduct_add, hvi, hv₁j], by simp [dotProduct_add, hv₂i, hvj]⟩

/-! ### Exact order `|RingAut (TauCeti.Octonion (ZMod 2))| = 12096` -/

private theorem ringAut_map_smul (g : RingAut (TauCeti.Octonion (ZMod 2)))
    (r : ZMod 2) (x : TauCeti.Octonion (ZMod 2)) : g (r • x) = r • g x := by
  rcases zmod2_cases r with rfl | rfl <;> simp

private theorem baseIdemp_lr_iff (y : TauCeti.Octonion (ZMod 2)) :
    baseIdemp * y = y ∧ y * (1 + baseIdemp) = y ↔ y.a = 0 ∧ y.b = 0 ∧ y.w = 0 := by
  rw [show baseIdemp * y = ⟨y.a, 0, y.v, 0⟩ by
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def],
    show y * (1 + baseIdemp) = ⟨0, y.b, y.v, 0⟩ by
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, zmod2_add_self, cross_zero]]
  exact ⟨fun ⟨L, R⟩ ↦ ⟨(congrArg (·.a) R).symm, (congrArg (·.b) L).symm, (congrArg (·.w) L).symm⟩,
    fun ⟨a, b, w⟩ ↦ ⟨TauCeti.Octonion.ext rfl b.symm rfl w.symm,
      TauCeti.Octonion.ext a.symm rfl rfl w.symm⟩⟩

private theorem baseIdemp_rl_iff (y : TauCeti.Octonion (ZMod 2)) :
    y * baseIdemp = y ∧ (1 + baseIdemp) * y = y ↔ y.a = 0 ∧ y.b = 0 ∧ y.v = 0 := by
  rw [show y * baseIdemp = ⟨y.a, 0, 0, y.w⟩ by
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, cross_zero],
    show (1 + baseIdemp) * y = ⟨0, y.b, 0, y.w⟩ by
      refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, zmod2_add_self]]
  exact ⟨fun ⟨L, R⟩ ↦ ⟨(congrArg (·.a) R).symm, (congrArg (·.b) L).symm, (congrArg (·.v) L).symm⟩,
    fun ⟨a, b, v⟩ ↦ ⟨TauCeti.Octonion.ext rfl b.symm v.symm rfl,
      TauCeti.Octonion.ext a.symm rfl v.symm rfl⟩⟩

private def octVecVLin (g : RingAut (TauCeti.Octonion (ZMod 2))) :
    (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun v := (g ⟨0, 0, v, 0⟩).v
  map_add' v₁ v₂ := by
    rw [show (⟨0, 0, v₁ + v₂, 0⟩ : TauCeti.Octonion (ZMod 2)) = ⟨0, 0, v₁, 0⟩ + ⟨0, 0, v₂, 0⟩ from
      TauCeti.Octonion.ext (add_zero 0).symm (add_zero 0).symm rfl (add_zero 0).symm,
      map_add, TauCeti.Octonion.add_v]
  map_smul' r v := by
    rw [show (⟨0, 0, r • v, 0⟩ : TauCeti.Octonion (ZMod 2)) = r • ⟨0, 0, v, 0⟩ from
      TauCeti.Octonion.ext (smul_zero r).symm (smul_zero r).symm rfl (smul_zero r).symm,
      ringAut_map_smul]; rfl

/-- Any ring automorphism of `TauCeti.Octonion (ZMod 2)` fixing `baseIdemp` lies in the image of
`gl3ToOctAut`. -/
theorem ringAut_stabilizer_baseIdemp_eq_gl3 (h : RingAut (TauCeti.Octonion (ZMod 2)))
    (hh : h baseIdemp = baseIdemp) : ∃ A : GL (Fin 3) (ZMod 2), h = gl3ToOctAut A := by
  have hhInv : h⁻¹ baseIdemp = baseIdemp := h.symm_apply_eq.mpr hh.symm
  have hmapV (g : RingAut (TauCeti.Octonion (ZMod 2))) (hg : g baseIdemp = baseIdemp)
      (v : Fin 3 → ZMod 2) : g ⟨0, 0, v, 0⟩ = ⟨0, 0, (g ⟨0, 0, v, 0⟩).v, 0⟩ := by
    have hy := (baseIdemp_lr_iff ⟨0, 0, v, 0⟩).mpr ⟨rfl, rfl, rfl⟩
    obtain ⟨ha, hb, hw⟩ := (baseIdemp_lr_iff (g ⟨0, 0, v, 0⟩)).mp
      ⟨by rw [← hg, ← map_mul, hy.1], by rw [← hg, ← map_one g, ← map_add, ← map_mul, hy.2]⟩
    exact TauCeti.Octonion.ext ha hb rfl hw
  have hmapW (w : Fin 3 → ZMod 2) : h ⟨0, 0, 0, w⟩ = ⟨0, 0, 0, (h ⟨0, 0, 0, w⟩).w⟩ := by
    have hy := (baseIdemp_rl_iff ⟨0, 0, 0, w⟩).mpr ⟨rfl, rfl, rfl⟩
    obtain ⟨ha, hb, hv⟩ := (baseIdemp_rl_iff (h ⟨0, 0, 0, w⟩)).mp
      ⟨by rw [← hh, ← map_mul, hy.1], by rw [← hh, ← map_one h, ← map_add, ← map_mul, hy.2]⟩
    exact TauCeti.Octonion.ext ha hb hv rfl
  let fLin := octVecVLin h; let fInvLin := octVecVLin h⁻¹
  have hcomp (a b : RingAut (TauCeti.Octonion (ZMod 2))) (hb : b baseIdemp = baseIdemp)
      (hab : ∀ x, a (b x) = x) : (octVecVLin a).comp (octVecVLin b) = LinearMap.id :=
    LinearMap.ext fun v ↦ by
      have h2 := (hmapV b hb v).symm; change (a ⟨0, 0, (b ⟨0, 0, v, 0⟩).v, 0⟩).v = v; rw [h2, hab]
  let M := LinearMap.toMatrix' fLin; let M' := LinearMap.toMatrix' fInvLin
  have hMM' : M * M' = 1 := by
    rw [← LinearMap.toMatrix'_comp, hcomp h h⁻¹ hhInv h.apply_symm_apply, LinearMap.toMatrix'_id]
  let A : GL (Fin 3) (ZMod 2) := ⟨M, M', hMM', by
    rw [← LinearMap.toMatrix'_comp, hcomp h⁻¹ h hh h.symm_apply_apply, LinearMap.toMatrix'_id]⟩
  let gLin : (Fin 3 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) :=
    { toFun := fun w ↦ (h ⟨0, 0, 0, w⟩).w
      map_add' := fun w₁ w₂ ↦ by
        rw [show (⟨0, 0, 0, w₁ + w₂⟩ : TauCeti.Octonion (ZMod 2)) = ⟨0, 0, 0, w₁⟩ + ⟨0, 0, 0, w₂⟩
          from TauCeti.Octonion.ext (add_zero 0).symm (add_zero 0).symm (add_zero 0).symm rfl,
          map_add, TauCeti.Octonion.add_w]
      map_smul' := fun r w ↦ by
        rw [show (⟨0, 0, 0, r • w⟩ : TauCeti.Octonion (ZMod 2)) = r • ⟨0, 0, 0, w⟩ from
          TauCeti.Octonion.ext (smul_zero r).symm (smul_zero r).symm (smul_zero r).symm rfl,
          ringAut_map_smul]; rfl }
  let B := LinearMap.toMatrix' gLin
  have hdot (v w : Fin 3 → ZMod 2) : (M *ᵥ v) ⬝ᵥ (B *ᵥ w) = v ⬝ᵥ w := by
    have hmul := congrArg h (show (⟨0, 0, v, 0⟩ : TauCeti.Octonion (ZMod 2)) * ⟨0, 0, 0, w⟩ =
        (v ⬝ᵥ w) • baseIdemp by refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def])
    rw [map_mul, ringAut_map_smul, hh, hmapV h hh v, hmapW w] at hmul
    have ha := congrArg TauCeti.Octonion.a hmul
    simp only [TauCeti.Octonion.mul_a, mul_zero, zero_add, TauCeti.Octonion.smul_a,
      baseIdemp_a, smul_eq_mul, mul_one] at ha
    simpa [M, B, fLin, gLin, octVecVLin, LinearMap.toMatrix'_mulVec] using ha
  have hATB : Mᵀ * B = 1 := by
    ext i j; have hd := hdot (Pi.single i 1) (Pi.single j 1)
    rwa [← Matrix.vecMul_transpose M (Pi.single i 1), ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, single_dotProduct, one_mul, Matrix.mulVec_single_one,
      Matrix.col_apply, single_dotProduct, one_mul, Pi.single_apply, ← Matrix.one_apply] at hd
  have hB : B = ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
      Matrix (Fin 3) (Fin 3) (ZMod 2)) := by
    have hinv : ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
        Matrix (Fin 3) (Fin 3) (ZMod 2)) * Mᵀ = 1 := by
      rw [Matrix.GeneralLinearGroup.coe_inverseTranspose, ← Matrix.transpose_mul]
      change (M * M')ᵀ = 1; rw [hMM', Matrix.transpose_one]
    rw [← Matrix.one_mul B, ← hinv, Matrix.mul_assoc, hATB, Matrix.mul_one]
  refine ⟨A, RingEquiv.ext fun x ↦ ?_⟩
  have hdecomp : x = (x.a + x.b) • baseIdemp + x.b • 1 + ⟨0, 0, x.v, 0⟩ + ⟨0, 0, 0, x.w⟩ := by
    refine TauCeti.Octonion.ext ?_ (by simp [baseIdemp_b]) (by simp [baseIdemp_v])
      (by simp [baseIdemp_w])
    simp only [TauCeti.Octonion.add_a, TauCeti.Octonion.smul_a, baseIdemp_a,
      TauCeti.Octonion.one_a, smul_eq_mul, mul_one, add_zero]
    exact (zmod2_add_cancel_right x.a x.b).symm
  conv_lhs => rw [hdecomp]
  simp only [map_add, ringAut_map_smul, hh, map_one]
  rw [hmapV h hh x.v, hmapW x.w, show (h ⟨0, 0, x.v, 0⟩).v =
      (A : Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ x.v from (LinearMap.toMatrix'_mulVec fLin x.v).symm,
    show (h ⟨0, 0, 0, x.w⟩).w =
        ((Matrix.GeneralLinearGroup.inverseTranspose A : GL (Fin 3) (ZMod 2)) :
          Matrix (Fin 3) (Fin 3) (ZMod 2)) *ᵥ x.w from
      hB ▸ (LinearMap.toMatrix'_mulVec gLin x.w).symm,
    gl3ToOctAut_apply]
  refine TauCeti.Octonion.ext ?_ (by simp [baseIdemp_b]) (by simp [baseIdemp_v])
    (by simp [baseIdemp_w])
  simp only [TauCeti.Octonion.add_a, TauCeti.Octonion.smul_a, baseIdemp_a,
    TauCeti.Octonion.one_a, smul_eq_mul, mul_one, add_zero]; exact zmod2_add_cancel_right x.a x.b

private theorem swapVW_mul_swapVW : swapVW * swapVW = 1 :=
  RingEquiv.ext fun x ↦ by rw [RingAut.mul_apply, swapVW_apply, swapVW_apply, RingAut.one_apply]

/-- Characterization of the stabilizer of `baseIdempPair` in
`RingAut (TauCeti.Octonion (ZMod 2))`. -/
theorem mem_stabilizer_baseIdempPair_iff (g : RingAut (TauCeti.Octonion (ZMod 2))) :
    g ∈ MulAction.stabilizer (RingAut (TauCeti.Octonion (ZMod 2))) baseIdempPair ↔
      (∃ A : GL (Fin 3) (ZMod 2), g = gl3ToOctAut A) ∨
      (∃ A : GL (Fin 3) (ZMod 2), g = swapVW * gl3ToOctAut A) := by
  refine ⟨fun hg ↦ ?_, ?_⟩
  · rw [MulAction.mem_stabilizer_iff] at hg
    have hmem : g baseIdemp ∈ baseIdempPair := by
      rw [← hg, baseIdempPair_def, smul_mkPair, mem_mkPair_iff]; exact Or.inl rfl
    rw [baseIdempPair_def, mem_mkPair_iff] at hmem; rcases hmem with h1 | h2
    · exact Or.inl (ringAut_stabilizer_baseIdemp_eq_gl3 g h1)
    · have hfix : (swapVW * g) baseIdemp = baseIdemp := by
        rw [RingAut.mul_apply, h2, map_add, map_one, swapVW_apply]
        refine TauCeti.Octonion.ext ?_ ?_ ?_ ?_ <;> simp [baseIdemp_def, zmod2_add_self]
      obtain ⟨A, hA⟩ := ringAut_stabilizer_baseIdemp_eq_gl3 (swapVW * g) hfix
      exact Or.inr ⟨A, by rw [← hA, ← mul_assoc, swapVW_mul_swapVW, one_mul]⟩
  · rintro (⟨A, rfl⟩ | ⟨A, rfl⟩)
    · exact gl3ToOctAut_smul_baseIdempPair A
    · rw [MulAction.mem_stabilizer_iff, mul_smul, gl3ToOctAut_smul_baseIdempPair,
        swapVW_smul_baseIdempPair]

/-- The stabilizer of `baseIdempPair` in `RingAut (TauCeti.Octonion (ZMod 2))` has order `336`. -/
theorem natCard_stabilizer_ringAut_baseIdempPair :
    Nat.card (MulAction.stabilizer (RingAut (TauCeti.Octonion (ZMod 2))) baseIdempPair) = 336 := by
  classical
  let G := RingAut (TauCeti.Octonion (ZMod 2))
  let toStab : Bool × GL (Fin 3) (ZMod 2) → MulAction.stabilizer G baseIdempPair := fun x ↦
    if x.1 then ⟨swapVW * gl3ToOctAut x.2, (mem_stabilizer_baseIdempPair_iff _).mpr
      (Or.inr ⟨x.2, rfl⟩)⟩
    else ⟨gl3ToOctAut x.2, gl3ToOctAut_smul_baseIdempPair x.2⟩
  have hne (A₁ A₂ : GL (Fin 3) (ZMod 2)) : gl3ToOctAut A₁ ≠ swapVW * gl3ToOctAut A₂ :=
    fun h ↦ zmod2_one_ne_zero (by
      have ha := congrArg (fun g : G ↦ (g baseIdemp).a) h
      change (gl3ToOctAut A₁ baseIdemp).a = ((swapVW * gl3ToOctAut A₂) baseIdemp).a at ha
      simp only [RingAut.mul_apply, gl3ToOctAut_apply, swapVW_apply, baseIdemp_a, baseIdemp_b]
        at ha; exact ha)
  have hbij : Function.Bijective toStab := by
    refine ⟨fun ⟨b₁, A₁⟩ ⟨b₂, A₂⟩ h ↦ ?_, fun ⟨g, hg⟩ ↦ ?_⟩
    · rcases b₁ with _ | _ <;> rcases b₂ with _ | _
      · exact congrArg (false, ·) (gl3ToOctAut_injective (by simpa [toStab] using congrArg (·.1) h))
      · exact absurd (by simpa [toStab] using congrArg (·.1) h) (hne A₁ A₂)
      · exact absurd (Eq.symm (by simpa [toStab] using congrArg (·.1) h)) (hne A₂ A₁)
      · exact congrArg (true, ·) (gl3ToOctAut_injective (by simpa [toStab] using congrArg (·.1) h))
    · rcases (mem_stabilizer_baseIdempPair_iff g).mp hg with ⟨A, rfl⟩ | ⟨A, rfl⟩
      · exact ⟨(false, A), Subtype.ext rfl⟩
      · exact ⟨(true, A), Subtype.ext rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective toStab hbij), Nat.card_prod, Nat.card_eq_fintype_card,
    Fintype.card_bool, card_gl3_zmod2]

/-- Exact order of the split-octonion automorphism group:
`Nat.card (RingAut (TauCeti.Octonion (ZMod 2))) = 12096`. -/
theorem natCard_ringAut_octonion : Nat.card (RingAut (TauCeti.Octonion (ZMod 2))) = 12096 := by
  let G := RingAut (TauCeti.Octonion (ZMod 2))
  have horb : MulAction.orbit G baseIdempPair = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p ↦ ringAut_transitive_idempotentPair baseIdempPair p
  have h := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (G := G) baseIdempPair)
  rwa [Nat.card_prod, horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
    card_idempotentPair, natCard_stabilizer_ringAut_baseIdempPair, eq_comm] at h

/-! ### Neighbor partition and exact upper bound `|SimpleGraph.Aut g2TwoGraph| ≤ 12096` -/

/-- The `A`-class vertex `mkPair10 v 0 _` (neighbor of `baseIdempPair` when `v ≠ 0`). -/
noncomputable def pairA (v : Fin 3 → ZMod 2) : IdempotentPair := mkPair10 v 0 (by simp)
/-- Definitional unfolding of `pairA`. -/
theorem pairA_def (v : Fin 3 → ZMod 2) : pairA v = mkPair10 v 0 (by simp) := by rfl
/-- The `B`-class vertex `mkPair10 0 w _` (neighbor of `baseIdempPair` when `w ≠ 0`). -/
noncomputable def pairB (w : Fin 3 → ZMod 2) : IdempotentPair := mkPair10 0 w (by simp)
/-- Definitional unfolding of `pairB`. -/
theorem pairB_def (w : Fin 3 → ZMod 2) : pairB w = mkPair10 0 w (by simp) := by rfl

private theorem pairA_inj {v₁ v₂ : Fin 3 → ZMod 2} : pairA v₁ = pairA v₂ ↔ v₁ = v₂ :=
  ⟨fun h ↦ (mkPair10_inj h).1, fun h ↦ h ▸ rfl⟩
private theorem pairB_inj {w₁ w₂ : Fin 3 → ZMod 2} : pairB w₁ = pairB w₂ ↔ w₁ = w₂ :=
  ⟨fun h ↦ (mkPair10_inj h).2, fun h ↦ h ▸ rfl⟩
private theorem pairA_ne_pairB {v w : Fin 3 → ZMod 2} (hv : v ≠ 0) : pairA v ≠ pairB w :=
  fun h ↦ hv (mkPair10_inj h).1
private theorem mkPair10_zero_right {v w : Fin 3 → ZMod 2} {hvw : v ⬝ᵥ w = 0} (hw : w = 0) :
    mkPair10 v w hvw = pairA v := by subst hw; rfl
private theorem mkPair10_zero_left {v w : Fin 3 → ZMod 2} {hvw : v ⬝ᵥ w = 0} (hv : v = 0) :
    mkPair10 v w hvw = pairB w := by subst hv; rfl
private theorem swapVW_smul_mkPair10 {v w : Fin 3 → ZMod 2} (hvw : v ⬝ᵥ w = 0) :
    swapVW • mkPair10 v w hvw = mkPair10 w v (dotProduct_comm v w ▸ hvw) := by
  rw [mkPair10_def, smul_mkPair, mkPair10_def]
  exact (mkPair_eq_iff _ _).mpr (Or.inr
    (TauCeti.Octonion.ext (by simp) (by simp [zmod2_add_self]) (by simp) (by simp)))
private theorem swapVW_smul_pairB (w : Fin 3 → ZMod 2) : swapVW • pairB w = pairA w :=
  swapVW_smul_mkPair10 (by simp)
private theorem pairA_mem_nb {v : Fin 3 → ZMod 2} (hv : v ≠ 0) :
    pairA v ∈ g2TwoGraph.neighborSet baseIdempPair := by
  rw [SimpleGraph.mem_neighborSet, pairA_def, adj_baseIdempPair_mkPair_iff]; exact Or.inl ⟨hv, rfl⟩
private theorem pairB_mem_nb {w : Fin 3 → ZMod 2} (hw : w ≠ 0) :
    pairB w ∈ g2TwoGraph.neighborSet baseIdempPair := by
  rw [SimpleGraph.mem_neighborSet, pairB_def, adj_baseIdempPair_mkPair_iff]; exact Or.inr ⟨rfl, hw⟩
private theorem mem_neighborSet_baseIdempPair_iff (p : IdempotentPair) :
    p ∈ g2TwoGraph.neighborSet baseIdempPair ↔
      (∃ v ≠ 0, p = pairA v) ∨ (∃ w ≠ 0, p = pairB w) := by
  rw [SimpleGraph.mem_neighborSet]; conv_lhs => rw [eq_mkPair_equiv p, adj_baseIdempPair_mkPair_iff]
  refine ⟨?_, ?_⟩
  · rintro (⟨hv, hw⟩ | ⟨hv, hw⟩)
    · exact Or.inl ⟨_, hv, (eq_mkPair_equiv p).trans (mkPair10_zero_right hw)⟩
    · exact Or.inr ⟨_, hw, (eq_mkPair_equiv p).trans (mkPair10_zero_left hv)⟩
  · rintro (⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩)
    · rw [pairA_def, equivOrthogonalVecPairs_mkPair10]; exact Or.inl ⟨hv, rfl⟩
    · rw [pairB_def, equivOrthogonalVecPairs_mkPair10]; exact Or.inr ⟨rfl, hw⟩

/-- No two vertices in the `A`-class (`v₁, v₂ ≠ 0`) are adjacent in `g2TwoGraph`. -/
theorem not_adj_pairA_pairA {v₁ v₂ : Fin 3 → ZMod 2} (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) :
    ¬g2TwoGraph.Adj (pairA v₁) (pairA v₂) := by
  rintro hadj; rw [g2TwoGraph_adj] at hadj; rcases hadj with ⟨hne, e, hep, f, hfq, hef⟩
  rw [pairA_def, mkPair10_def, mem_mkPair_iff] at hep hfq
  rcases hep with rfl | rfl <;> rcases hfq with rfl | rfl <;> try simp only [one_add_oct10] at hef
  · exact zmod2_one_ne_zero (by simpa using congrArg TauCeti.Octonion.a hef)
  · have hv0 := congrArg TauCeti.Octonion.v hef
    simp only [TauCeti.Octonion.mul_v, one_smul, cross_zero, sub_zero,
      TauCeti.Octonion.zero_v] at hv0
    exact hne (pairA_inj.mpr (funext fun i ↦ by
      have h' := eq_neg_of_add_eq_zero_left (congrFun hv0 i); rwa [zmod2_neg_eq, eq_comm] at h'))
  · have hw0 := congrArg TauCeti.Octonion.w hef
    simp only [TauCeti.Octonion.mul_w, smul_zero, zero_add, TauCeti.Octonion.zero_w] at hw0
    exact hne (pairA_inj.mpr (cross_eq_zero_iff_eq hv₁ hv₂ hw0))
  · exact zmod2_one_ne_zero (by simpa using congrArg TauCeti.Octonion.b hef)

/-- No two vertices in the `B`-class (`w₁, w₂ ≠ 0`) are adjacent in `g2TwoGraph`. -/
theorem not_adj_pairB_pairB {w₁ w₂ : Fin 3 → ZMod 2} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    ¬g2TwoGraph.Adj (pairB w₁) (pairB w₂) := fun h ↦ not_adj_pairA_pairA hw₁ hw₂ (by
  simpa [ringAutToGraphAut_apply, swapVW_smul_pairB]
    using (ringAutToGraphAut swapVW).map_rel_iff.mpr h)

/-- Across the `A`- and `B`-classes, `pairA v` and `pairB w` are adjacent iff `v ⬝ᵥ w = 1`. -/
theorem adj_pairA_pairB_iff {v w : Fin 3 → ZMod 2} (hv : v ≠ 0) (hw : w ≠ 0) :
    g2TwoGraph.Adj (pairA v) (pairB w) ↔ v ⬝ᵥ w = 1 := by
  refine ⟨fun hadj ↦ ?_, fun hvw ↦ ?_⟩
  · rw [g2TwoGraph_adj] at hadj; rcases hadj with ⟨_, e, hep, f, hfq, hef⟩
    rw [pairA_def, mkPair10_def, mem_mkPair_iff] at hep
    rw [pairB_def, mkPair10_def, mem_mkPair_iff] at hfq
    rcases hep with rfl | rfl <;> rcases hfq with rfl | rfl <;> try simp only [one_add_oct10] at hef
    · have ha := congrArg TauCeti.Octonion.a hef
      simp only [TauCeti.Octonion.mul_a, mul_one, TauCeti.Octonion.zero_a] at ha
      exact (zmod2_cases (v ⬝ᵥ w)).resolve_left fun h0 ↦ by simp [h0] at ha
    · exact absurd (by simpa using congrArg TauCeti.Octonion.v hef) hv
    · exact absurd (by simpa using congrArg TauCeti.Octonion.w hef) hw
    · exact absurd (by simpa using congrArg TauCeti.Octonion.b hef) zmod2_one_ne_zero
  · rw [g2TwoGraph_adj]; refine ⟨pairA_ne_pairB hv, ⟨1, 0, v, 0⟩,
      by rw [pairA_def, mkPair10_def, mem_mkPair_iff]; exact Or.inl rfl, ⟨1, 0, 0, w⟩,
      by rw [pairB_def, mkPair10_def, mem_mkPair_iff]; exact Or.inl rfl,
      TauCeti.Octonion.ext (by simp [hvw, zmod2_add_self]) (by simp) (by simp) (by simp)⟩

/-- Adjacency of a non-neighbor `mkPair10 v w hvw` (`v, w ≠ 0`) to `pairA v₂` (`v₂ ≠ 0`). -/
theorem adj_nonNeighbor_pairA_iff {v w v₂ : Fin 3 → ZMod 2} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : v ⬝ᵥ w = 0) (hv₂ : v₂ ≠ 0) :
    g2TwoGraph.Adj (mkPair10 v w hvw) (pairA v₂) ↔ v₂ ⬝ᵥ w = 0 := by
  have hne : mkPair10 v w hvw ≠ pairA v₂ := fun h ↦ hw (mkPair10_inj h).2
  refine ⟨fun hadj ↦ ?_, fun hv₂w ↦ ?_⟩
  · rw [g2TwoGraph_adj] at hadj; rcases hadj with ⟨_, e, hep, f, hfq, hef⟩
    rw [mkPair10_def, mem_mkPair_iff] at hep; rw [pairA_def, mkPair10_def, mem_mkPair_iff] at hfq
    rcases hep with rfl | rfl <;> rcases hfq with rfl | rfl <;> try simp only [one_add_oct10] at hef
    · exact absurd (by simpa using congrArg TauCeti.Octonion.a hef) zmod2_one_ne_zero
    · simpa [dotProduct_comm] using congrArg TauCeti.Octonion.b hef
    · simpa [dotProduct_comm] using congrArg TauCeti.Octonion.b hef
    · exact absurd (by simpa using congrArg TauCeti.Octonion.v hef) hv
  · rw [g2TwoGraph_adj]; by_cases hvv₂ : v₂ = v
    · subst hvv₂; refine ⟨hne, ⟨1, 0, v₂, w⟩,
        by rw [mkPair10_def, mem_mkPair_iff]; exact Or.inl rfl, 1 + ⟨1, 0, v₂, 0⟩,
        by rw [pairA_def, mkPair10_def, mem_mkPair_iff]; exact Or.inr rfl, ?_⟩
      rw [one_add_oct10]; exact TauCeti.Octonion.ext (by simp)
        (by simpa [dotProduct_comm] using hvw) (by simp [vec_add_self]) (by simp [cross_self])
    · have hcross := eq_cross_of_dot_zero hv hv₂ (fun h ↦ hvv₂ h.symm) hw hvw hv₂w
      refine ⟨hne, 1 + ⟨1, 0, v, w⟩,
        by rw [mkPair10_def, mem_mkPair_iff]; exact Or.inr rfl, ⟨1, 0, v₂, 0⟩,
        by rw [pairA_def, mkPair10_def, mem_mkPair_iff]; exact Or.inl rfl, ?_⟩
      rw [one_add_oct10]; exact TauCeti.Octonion.ext (by simp)
        (by simpa [dotProduct_comm] using hv₂w) (by simp [cross_zero])
        (by simp [hcross, vec_add_self])

/-- Adjacency of a non-neighbor `mkPair10 v w hvw` (`v, w ≠ 0`) to `pairB w₂` (`w₂ ≠ 0`). -/
theorem adj_nonNeighbor_pairB_iff {v w w₂ : Fin 3 → ZMod 2} (hv : v ≠ 0) (hw : w ≠ 0)
    (hvw : v ⬝ᵥ w = 0) (hw₂ : w₂ ≠ 0) :
    g2TwoGraph.Adj (mkPair10 v w hvw) (pairB w₂) ↔ v ⬝ᵥ w₂ = 0 := by
  have h := ((ringAutToGraphAut swapVW).map_rel_iff (a := mkPair10 v w hvw) (b := pairB w₂)).symm
  rwa [ringAutToGraphAut_apply, ringAutToGraphAut_apply, swapVW_smul_mkPair10 hvw,
    swapVW_smul_pairB, adj_nonNeighbor_pairA_iff hw hv (dotProduct_comm v w ▸ hvw) hw₂,
    dotProduct_comm w₂ v] at h

/-- Action of `SimpleGraph.Aut g2TwoGraph` on `IdempotentPair`. -/
instance instMulActionGraphAutIdempotentPair :
    MulAction (SimpleGraph.Aut g2TwoGraph) IdempotentPair where
  smul φ p := φ p; one_smul _ := rfl; mul_smul _ _ _ := rfl

/-- Pointwise evaluation of the `SimpleGraph.Aut g2TwoGraph` action on `IdempotentPair`. -/
@[simp]
theorem graphAut_smul_apply (φ : SimpleGraph.Aut g2TwoGraph) (p : IdempotentPair) :
    φ • p = φ p := by rfl

private theorem pair_map_inv {g : (Fin 3 → ZMod 2) → IdempotentPair}
    {φ : SimpleGraph.Aut g2TwoGraph} (hg : Function.Injective g)
    (hm : ∀ u ≠ (0 : Fin 3 → ZMod 2), ∃ u' ≠ 0, φ (g u) = g u') :
    ∀ u' ≠ (0 : Fin 3 → ZMod 2), ∃ u ≠ 0, φ⁻¹ (g u') = g u := fun u' hu' ↦ by
  let f : {u : Fin 3 → ZMod 2 // u ≠ 0} → {u : Fin 3 → ZMod 2 // u ≠ 0} :=
    fun u ↦ ⟨(hm u.1 u.2).choose, (hm u.1 u.2).choose_spec.1⟩
  have hf : Function.Injective f := fun a b h ↦ Subtype.ext <| hg <| φ.injective <|
    (hm a.1 a.2).choose_spec.2.trans <|
      (congrArg (fun x ↦ g x.1) h).trans (hm b.1 b.2).choose_spec.2.symm
  obtain ⟨u, hu⟩ := Finite.surjective_of_injective hf ⟨u', hu'⟩
  exact ⟨u.1, u.2,
    φ.symm_apply_eq.mpr ((hm u.1 u.2).choose_spec.2.trans (congrArg (fun x ↦ g x.1) hu)).symm⟩

private theorem graphAut_stab_maps_pairA_pairB {φ : SimpleGraph.Aut g2TwoGraph}
    (hfix : φ baseIdempPair = baseIdempPair)
    (he₀ : ∃ v' ≠ 0, φ (pairA ![1, 0, 0]) = pairA v') :
    (∀ v ≠ 0, ∃ v' ≠ 0, φ (pairA v) = pairA v') ∧
    (∀ w ≠ 0, ∃ w' ≠ 0, φ (pairB w) = pairB w') := by
  classical
  obtain ⟨v₀, hv₀, he₀'⟩ := he₀
  have hnb : ∀ p ∈ g2TwoGraph.neighborSet baseIdempPair,
      φ p ∈ g2TwoGraph.neighborSet baseIdempPair := fun p hp ↦ by
    rwa [SimpleGraph.mem_neighborSet, ← hfix, φ.map_rel_iff]
  have hmemA : ∀ v ≠ 0, ∃ v' ≠ 0, φ (pairA v) = pairA v' := fun v hv ↦ by
    rcases (mem_neighborSet_baseIdempPair_iff _).mp (hnb _ (pairA_mem_nb hv))
        with hA | ⟨w', hw', hB⟩
    · exact hA
    · have he0 : (![1, 0, 0] : Fin 3 → ZMod 2) ≠ 0 := by decide
      obtain ⟨w, hw, hd1, hd2⟩ := exists_common_dot_one he0 hv
      have h1 : g2TwoGraph.Adj (pairA v₀) (φ (pairB w)) := by
        rw [← he₀', φ.map_rel_iff, adj_pairA_pairB_iff he0 hw]; exact hd1
      have h2 : g2TwoGraph.Adj (pairB w') (φ (pairB w)) := by
        rw [← hB, φ.map_rel_iff, adj_pairA_pairB_iff hv hw]; exact hd2
      rcases (mem_neighborSet_baseIdempPair_iff _).mp (hnb _ (pairB_mem_nb hw))
          with ⟨v'', hv'', hAv⟩ | ⟨w'', hw'', hBw⟩
      · exact False.elim (not_adj_pairA_pairA hv₀ hv'' (hAv ▸ h1))
      · exact False.elim (not_adj_pairB_pairB hw' hw'' (hBw ▸ h2))
  refine ⟨hmemA, fun w hw ↦ ?_⟩
  rcases (mem_neighborSet_baseIdempPair_iff _).mp (hnb _ (pairB_mem_nb hw)) with ⟨v', hv', hAv⟩ | hB
  · obtain ⟨v, hv, hinv⟩ := pair_map_inv (fun _ _ ↦ pairA_inj.mp) hmemA v' hv'
    exact False.elim ((pairA_ne_pairB hv).symm (φ.injective (hAv.trans (φ.symm_apply_eq.mp hinv))))
  · exact hB

private theorem graphAut_stab_dichotomy (φ : SimpleGraph.Aut g2TwoGraph)
    (hfix : φ baseIdempPair = baseIdempPair) :
    ((∀ v ≠ 0, ∃ v' ≠ 0, φ (pairA v) = pairA v') ∧
      (∀ w ≠ 0, ∃ w' ≠ 0, φ (pairB w) = pairB w')) ∨
    ((∀ v ≠ 0, ∃ v' ≠ 0, (ringAutToGraphAut swapVW * φ) (pairA v) = pairA v') ∧
      (∀ w ≠ 0, ∃ w' ≠ 0, (ringAutToGraphAut swapVW * φ) (pairB w) = pairB w')) := by
  have hnb : φ (pairA ![1, 0, 0]) ∈ g2TwoGraph.neighborSet baseIdempPair := by
    rw [SimpleGraph.mem_neighborSet, ← hfix, φ.map_rel_iff]; exact pairA_mem_nb (by decide)
  rcases (mem_neighborSet_baseIdempPair_iff _).mp hnb with hA | ⟨w₀, hw₀, hB⟩
  · exact Or.inl (graphAut_stab_maps_pairA_pairB hfix hA)
  · exact Or.inr (graphAut_stab_maps_pairA_pairB
      (by rw [RelIso.mul_apply, hfix, ringAutToGraphAut_apply, swapVW_smul_baseIdempPair])
      ⟨w₀, hw₀, by rw [RelIso.mul_apply, hB, ringAutToGraphAut_apply, swapVW_smul_pairB]⟩)

private theorem nonNeighbor_coords {p : IdempotentPair} (hp : p ≠ baseIdempPair)
    (hnadj : ¬g2TwoGraph.Adj baseIdempPair p) :
    (equivOrthogonalVecPairs p).1.1 ≠ 0 ∧ (equivOrthogonalVecPairs p).1.2 ≠ 0 := by
  have h00 : (equivOrthogonalVecPairs baseIdempPair).1 = (0, 0) := by
    rw [show baseIdempPair = mkPair10 0 0 (by simp) by
        rw [baseIdempPair_def, mkPair10_def]
        exact ((mkPair_eq_iff _ _).mpr (Or.inl baseIdemp_def)).symm,
      equivOrthogonalVecPairs_mkPair10]
  have hv0 : (equivOrthogonalVecPairs p).1.1 ≠ 0 := fun hv0 ↦ by
    by_cases hw0 : (equivOrthogonalVecPairs p).1.2 = 0
    · exact hp (equivOrthogonalVecPairs.injective (Subtype.ext ((Prod.ext hv0 hw0).trans h00.symm)))
    · exact hnadj (by rw [eq_mkPair_equiv p, adj_baseIdempPair_mkPair_iff]; exact Or.inr ⟨hv0, hw0⟩)
  exact ⟨hv0, fun hw0 ↦
    hnadj (by rw [eq_mkPair_equiv p, adj_baseIdempPair_mkPair_iff]; exact Or.inl ⟨hv0, hw0⟩)⟩

private theorem adj_nonNeighbor_pairB_equiv (p : IdempotentPair) (hp : p ≠ baseIdempPair)
    (hn : ¬g2TwoGraph.Adj baseIdempPair p) (w₂ : Fin 3 → ZMod 2) (hw₂ : w₂ ≠ 0) :
    g2TwoGraph.Adj p (pairB w₂) ↔ (equivOrthogonalVecPairs p).1.1 ⬝ᵥ w₂ = 0 := by
  obtain ⟨hv, hw⟩ := nonNeighbor_coords hp hn; conv_lhs => rw [eq_mkPair_equiv p]
  exact adj_nonNeighbor_pairB_iff hv hw (equivOrthogonalVecPairs p).2 hw₂

private theorem adj_nonNeighbor_pairA_equiv (p : IdempotentPair) (hp : p ≠ baseIdempPair)
    (hn : ¬g2TwoGraph.Adj baseIdempPair p) (v₂ : Fin 3 → ZMod 2) (hv₂ : v₂ ≠ 0) :
    g2TwoGraph.Adj p (pairA v₂) ↔ v₂ ⬝ᵥ (equivOrthogonalVecPairs p).1.2 = 0 := by
  obtain ⟨hv, hw⟩ := nonNeighbor_coords hp hn; conv_lhs => rw [eq_mkPair_equiv p]
  exact adj_nonNeighbor_pairA_iff hv hw (equivOrthogonalVecPairs p).2 hv₂

/-- Uniqueness on the `A`-basis: any automorphism of `g2TwoGraph` fixing `baseIdempPair`,
preserving the `A`-class, and fixing the three basis vertices `pairA eᵢ` is the identity. -/
theorem graphAut_stab_eq_one_of_fix_basis (ψ : SimpleGraph.Aut g2TwoGraph)
    (hfix : ψ baseIdempPair = baseIdempPair)
    (hA : ∀ v ≠ 0, ∃ v' ≠ 0, ψ (pairA v) = pairA v')
    (he₀ : ψ (pairA ![1, 0, 0]) = pairA ![1, 0, 0])
    (he₁ : ψ (pairA ![0, 1, 0]) = pairA ![0, 1, 0])
    (he₂ : ψ (pairA ![0, 0, 1]) = pairA ![0, 0, 1]) : ψ = 1 := by
  have hB := (graphAut_stab_maps_pairA_pairB hfix ⟨![1, 0, 0], by decide, he₀⟩).2
  have hfix_std : ∀ i : Fin 3, ψ (pairA (Pi.single i 1)) = pairA (Pi.single i 1) := fun i ↦
    match i with
    | 0 => (by ext j; fin_cases j <;> rfl : (![1, 0, 0] : Fin 3 → ZMod 2) = Pi.single 0 1) ▸ he₀
    | 1 => (by ext j; fin_cases j <;> rfl : (![0, 1, 0] : Fin 3 → ZMod 2) = Pi.single 1 1) ▸ he₁
    | 2 => (by ext j; fin_cases j <;> rfl : (![0, 0, 1] : Fin 3 → ZMod 2) = Pi.single 2 1) ▸ he₂
  have hfixB : ∀ w ≠ 0, ψ (pairB w) = pairB w := fun w hw ↦ by
    obtain ⟨w', hw', hbw⟩ := hB w hw; rw [hbw]
    refine congrArg pairB (funext fun i ↦ zmod2_eq_of_iff 1 _ _ ?_)
    have hdot (u : Fin 3 → ZMod 2) : Pi.single i (1 : ZMod 2) ⬝ᵥ u = u i := by simp
    rw [← hdot w', ← hdot w, ← adj_pairA_pairB_iff (pi_single_ne_zero i) hw', ← hbw, ← hfix_std i,
      ψ.map_rel_iff, adj_pairA_pairB_iff (pi_single_ne_zero i) hw]
  have hfixA : ∀ v ≠ 0, ψ (pairA v) = pairA v := fun v hv ↦ by
    obtain ⟨v', hv', hav⟩ := hA v hv; rw [hav]
    refine congrArg pairA (funext fun i ↦ zmod2_eq_of_iff 1 _ _ ?_)
    have hdot (u : Fin 3 → ZMod 2) : u ⬝ᵥ Pi.single i (1 : ZMod 2) = u i := by simp
    rw [← hdot v', ← hdot v, ← adj_pairA_pairB_iff hv' (pi_single_ne_zero i), ← hav,
      ← hfixB _ (pi_single_ne_zero i), ψ.map_rel_iff, adj_pairA_pairB_iff hv (pi_single_ne_zero i)]
  refine RelIso.ext fun p ↦ ?_; rw [RelIso.one_apply]
  by_cases hp : p = baseIdempPair
  · rw [hp, hfix]
  · by_cases hadj : g2TwoGraph.Adj baseIdempPair p
    · rcases (mem_neighborSet_baseIdempPair_iff p).mp hadj with ⟨v, hv, rfl⟩ | ⟨w, hw, rfl⟩
      · exact hfixA v hv
      · exact hfixB w hw
    · have hne' : ψ p ≠ baseIdempPair := fun h ↦ hp (ψ.injective (h.trans hfix.symm))
      have hnadj' : ¬g2TwoGraph.Adj baseIdempPair (ψ p) := fun h ↦
        hadj (by rw [← hfix] at h; exact ψ.map_rel_iff.mp h)
      refine equivOrthogonalVecPairs.injective (Subtype.ext (Prod.ext ?_ ?_)) <;> ext i <;>
        let ui : Fin 3 → ZMod 2 := Pi.single i 1 <;> have hui := pi_single_ne_zero i <;>
        refine zmod2_eq_of_iff 0 _ _ ?_
      · have heq := (adj_nonNeighbor_pairB_equiv (ψ p) hne' hnadj' ui hui).symm.trans
          ((hfixB ui hui ▸ ψ.map_rel_iff (a := p) (b := pairB ui)).trans
            (adj_nonNeighbor_pairB_equiv p hp hadj ui hui))
        simpa [ui, dotProduct_single] using heq
      · have heq := (adj_nonNeighbor_pairA_equiv (ψ p) hne' hnadj' ui hui).symm.trans
          ((hfixA ui hui ▸ ψ.map_rel_iff (a := p) (b := pairA ui)).trans
            (adj_nonNeighbor_pairA_equiv p hp hadj ui hui))
        simpa [ui, single_dotProduct] using heq

private theorem graphAut_stab_basis_linIndep {φ : SimpleGraph.Aut g2TwoGraph}
    (hfix : φ baseIdempPair = baseIdempPair) {u₀ u₁ u₂ : Fin 3 → ZMod 2} (hu₀ : u₀ ≠ 0)
    (hu₁ : u₁ ≠ 0) (h0 : φ (pairA ![1, 0, 0]) = pairA u₀)
    (h1 : φ (pairA ![0, 1, 0]) = pairA u₁) (h2 : φ (pairA ![0, 0, 1]) = pairA u₂) :
    u₁ ≠ u₀ ∧ u₂ ≠ u₀ ∧ u₂ ≠ u₁ ∧ u₂ ≠ u₀ + u₁ := by
  have hne_u {a b u v : Fin 3 → ZMod 2} (hab : a ≠ b)
      (ha : φ (pairA a) = pairA u) (hb : φ (pairA b) = pairA v) : u ≠ v :=
    fun h ↦ hab (pairA_inj.mp (φ.injective (ha.trans (h ▸ hb.symm))))
  have h10 := hne_u (by decide) h1 h0
  refine ⟨h10, hne_u (by decide) h2 h0, hne_u (by decide) h2 h1, fun hsum ↦ ?_⟩
  let w := u₀ ⨯₃ u₁
  have hw : w ≠ 0 := fun h ↦ h10.symm (cross_eq_zero_iff_eq hu₀ hu₁ h)
  have hd0 := dot_cross_self_zero u₀ u₁; have hd1 := dot_cross_right_zero u₀ u₁
  have hd2 : u₂ ⬝ᵥ w = 0 := by rw [hsum, add_dotProduct, hd0, hd1, add_zero]
  obtain ⟨w', hw', hBw'⟩ :=
    pair_map_inv (fun _ _ ↦ pairB_inj.mp) (graphAut_stab_maps_pairA_pairB hfix ⟨u₀, hu₀, h0⟩).2 w hw
  refine hw' (funext fun i ↦ ?_)
  have hbasis : ∃ ei ≠ (0 : Fin 3 → ZMod 2), ∃ u ≠ (0 : Fin 3 → ZMod 2),
      φ (pairA ei) = pairA u ∧ u ⬝ᵥ w = 0 ∧ ei ⬝ᵥ w' = w' i := match i with
    | 0 => ⟨_, by decide, u₀, hu₀, h0, hd0, by simp [dotProduct, Fin.sum_univ_three]⟩
    | 1 => ⟨_, by decide, u₁, hu₁, h1, hd1, by simp [dotProduct, Fin.sum_univ_three]⟩
    | 2 => ⟨_, by decide, u₂,
        fun h ↦ h10.symm ((vec_add_eq_zero_iff u₀ u₁).mp (hsum.symm.trans h)),
        h2, hd2, by simp [dotProduct, Fin.sum_univ_three]⟩
  obtain ⟨ei, hei, u, hu, hφe, hdu, hdot⟩ := hbasis
  have hnadj : ¬g2TwoGraph.Adj (pairA ei) (pairB w') := fun hadj ↦ by
    have hadj' := φ.map_rel_iff.mpr hadj
    rw [hφe, show φ (pairB w') = pairB w from hBw' ▸ φ.apply_symm_apply _,
      adj_pairA_pairB_iff hu hw, hdu] at hadj'
    exact zero_ne_one hadj'
  rw [adj_pairA_pairB_iff hei hw', hdot] at hnadj; exact (zmod2_cases (w' i)).resolve_right hnadj

/-- `SimpleGraph.Aut g2TwoGraph` is finite. -/
theorem finite_graphAut_g2TwoGraph : Finite (SimpleGraph.Aut g2TwoGraph) :=
  Finite.of_injective (fun φ : SimpleGraph.Aut g2TwoGraph ↦ (φ : IdempotentPair → IdempotentPair))
    DFunLike.coe_injective

/-- The stabilizer of `baseIdempPair` in `SimpleGraph.Aut g2TwoGraph` has order at most `336`. -/
theorem natCard_stabilizer_graphAut_le :
    Nat.card (MulAction.stabilizer (SimpleGraph.Aut g2TwoGraph) baseIdempPair) ≤ 336 := by
  classical
  let StabA := {φ : SimpleGraph.Aut g2TwoGraph // φ baseIdempPair = baseIdempPair ∧
    (∀ v ≠ 0, ∃ v' ≠ 0, φ (pairA v) = pairA v') ∧ (∀ w ≠ 0, ∃ w' ≠ 0, φ (pairB w) = pairB w')}
  let T1 := {u₀ : Fin 3 → ZMod 2 // u₀ ≠ 0}
  let T2 (u₀ : Fin 3 → ZMod 2) := {u₁ : Fin 3 → ZMod 2 // u₁ ∉ ({0, u₀} : Finset _)}
  let T3 (u₀ u₁ : Fin 3 → ZMod 2) :=
    {u₂ : Fin 3 → ZMod 2 // u₂ ∉ ({0, u₀, u₁, u₀ + u₁} : Finset _)}
  let toSigma : StabA → Σ u₀ : T1, Σ u₁ : T2 u₀.1, T3 u₀.1 u₁.1 := fun φ ↦
    let h0 := φ.2.2.1 ![1, 0, 0] (by decide); let h1 := φ.2.2.1 ![0, 1, 0] (by decide)
    let h2 := φ.2.2.1 ![0, 0, 1] (by decide)
    have hli := graphAut_stab_basis_linIndep φ.2.1 h0.choose_spec.1 h1.choose_spec.1
      h0.choose_spec.2 h1.choose_spec.2 h2.choose_spec.2
    ⟨⟨h0.choose, h0.choose_spec.1⟩, ⟨⟨h1.choose, by simp [h1.choose_spec.1, hli.1]⟩,
      ⟨h2.choose, by simp [h2.choose_spec.1, hli]⟩⟩⟩
  have hinjT : Function.Injective toSigma := fun φ₁ φ₂ heq ↦ by
    let ψ := φ₁.1⁻¹ * φ₂.1
    have hfix1 : φ₁.1⁻¹ baseIdempPair = baseIdempPair := by
      change φ₁.1.symm baseIdempPair = baseIdempPair; exact φ₁.1.symm_apply_eq.mpr φ₁.2.1.symm
    have hinvA := pair_map_inv (fun _ _ ↦ pairA_inj.mp) φ₁.2.2.1
    have hAψ : ∀ v ≠ 0, ∃ v' ≠ 0, ψ (pairA v) = pairA v' := fun v hv ↦ by
      obtain ⟨v₁, hv₁, h1⟩ := φ₂.2.2.1 v hv; obtain ⟨v', hv', h2⟩ := hinvA v₁ hv₁
      exact ⟨v', hv', by rw [RelIso.mul_apply, h1, h2]⟩
    have hfb (e : Fin 3 → ZMod 2) (he : e ≠ 0)
        (h_eq : (φ₁.2.2.1 e he).choose = (φ₂.2.2.1 e he).choose) : ψ (pairA e) = pairA e := by
      rw [RelIso.mul_apply, (φ₂.2.2.1 e he).choose_spec.2, ← h_eq, ← (φ₁.2.2.1 e he).choose_spec.2]
      exact φ₁.1.symm_apply_apply _
    have hc := congrArg (fun s : Σ u₀ : T1, Σ u₁ : T2 u₀.1, T3 u₀.1 u₁.1 ↦
      (s.1.1, s.2.1.1, s.2.2.1)) heq
    have hψ : ψ = 1 := graphAut_stab_eq_one_of_fix_basis ψ (by rw [RelIso.mul_apply, φ₂.2.1, hfix1])
      hAψ (hfb _ (by decide) (congrArg (·.1) hc))
      (hfb _ (by decide) (congrArg (·.2.1) hc)) (hfb _ (by decide) (congrArg (·.2.2) hc))
    exact Subtype.ext <| by rw [← mul_one φ₁.1, ← hψ, ← mul_assoc, mul_inv_cancel, one_mul]
  have : Finite (SimpleGraph.Aut g2TwoGraph) := finite_graphAut_g2TwoGraph
  let _ : Fintype StabA := Fintype.ofFinite _
  let _ : Fintype (MulAction.stabilizer (SimpleGraph.Aut g2TwoGraph) baseIdempPair) :=
    Fintype.ofFinite _
  have h8 : Fintype.card (Fin 3 → ZMod 2) = 8 := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]; norm_num
  have hc1 : Fintype.card T1 = 7 := by rw [Fintype.card_subtype_compl, h8, Fintype.card_unique]
  have hc2 (u₀ : T1) : Fintype.card (T2 u₀.1) = 6 := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_pair u₀.2.symm, h8]
  have hc3 (u₀ : T1) (u₁ : T2 u₀.1) : Fintype.card (T3 u₀.1 u₁.1) = 4 := by
    have h12 := u₁.2; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at h12
    rw [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_insert_of_notMem (by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨u₀.2.symm, Ne.symm h12.1,
          fun h ↦ Ne.symm h12.2 ((vec_add_eq_zero_iff _ _).mp h.symm)⟩),
      Finset.card_insert_of_notMem (by simp [Ne.symm h12.2, h12.1] : u₀.1 ∉ _),
      Finset.card_insert_of_notMem (by simp [u₀.2] : u₁.1 ∉ _), Finset.card_singleton, h8]
  have hcardA : Fintype.card StabA ≤ 168 := by
    refine (Fintype.card_le_of_injective toSigma hinjT).trans_eq ?_
    rw [Fintype.card_sigma]; simp_rw [Fintype.card_sigma, hc3, Finset.sum_const, Finset.card_univ,
      hc2, smul_eq_mul, Finset.sum_const, Finset.card_univ, hc1, smul_eq_mul]
  let toBool : MulAction.stabilizer (SimpleGraph.Aut g2TwoGraph) baseIdempPair → Bool × StabA :=
    fun φ ↦ if h : (∀ v ≠ 0, ∃ v' ≠ 0, φ.1 (pairA v) = pairA v') ∧
        (∀ w ≠ 0, ∃ w' ≠ 0, φ.1 (pairB w) = pairB w')
      then (false, ⟨φ.1, φ.2, h⟩)
      else (true, ⟨ringAutToGraphAut swapVW * φ.1,
        by rw [RelIso.mul_apply, show φ.1 baseIdempPair = baseIdempPair from φ.2,
            ringAutToGraphAut_apply, swapVW_smul_baseIdempPair],
        (graphAut_stab_dichotomy φ.1 φ.2).resolve_left h⟩)
  have hinjB : Function.Injective toBool := fun φ₁ φ₂ h ↦ by
    dsimp [toBool] at h; split_ifs at h with h₁ h₂
    · exact Subtype.ext (congrArg (fun x : Bool × StabA ↦ x.2.1) h)
    · exact absurd (congrArg Prod.fst h) Bool.false_ne_true
    · exact absurd (congrArg Prod.fst h).symm Bool.false_ne_true
    · exact Subtype.ext (mul_left_cancel (congrArg (fun x : Bool × StabA ↦ x.2.1) h))
  have hle := Fintype.card_le_of_injective toBool hinjB
  rw [Nat.card_eq_fintype_card]; simp only [Fintype.card_prod, Fintype.card_bool] at hle; omega

/-- Upper bound `Nat.card (SimpleGraph.Aut g2TwoGraph) ≤ 12096`. -/
theorem natCard_graphAut_g2TwoGraph_le : Nat.card (SimpleGraph.Aut g2TwoGraph) ≤ 12096 := by
  have : Finite (SimpleGraph.Aut g2TwoGraph) := finite_graphAut_g2TwoGraph
  let H := SimpleGraph.Aut g2TwoGraph
  have horb : MulAction.orbit H baseIdempPair = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun p ↦ by
      obtain ⟨g, hg⟩ := ringAut_transitive_idempotentPair baseIdempPair p
      exact ⟨ringAutToGraphAut g, by
        change (ringAutToGraphAut g) baseIdempPair = p; simpa [ringAutToGraphAut_apply] using hg⟩
  have hcard := Nat.card_congr (MulAction.orbitProdStabilizerEquivGroup (G := H) baseIdempPair)
  rw [Nat.card_prod, horb, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_eq_fintype_card,
    card_idempotentPair] at hcard
  rw [← hcard]; exact Nat.le_trans (Nat.mul_le_mul_left 36 natCard_stabilizer_graphAut_le)
    (by decide)

/-- The canonical group isomorphism
`RingAut (TauCeti.Octonion (ZMod 2)) ≃* SimpleGraph.Aut g2TwoGraph`. -/
noncomputable def ringAutMulEquivGraphAut :
    RingAut (TauCeti.Octonion (ZMod 2)) ≃* SimpleGraph.Aut g2TwoGraph :=
  MulEquiv.ofBijective ringAutToGraphAut <| by
    have : Finite (RingAut (TauCeti.Octonion (ZMod 2))) := finite_ringAut_octonion
    have : Finite (SimpleGraph.Aut g2TwoGraph) := finite_graphAut_g2TwoGraph
    let _ := Fintype.ofFinite (RingAut (TauCeti.Octonion (ZMod 2)))
    let _ := Fintype.ofFinite (SimpleGraph.Aut g2TwoGraph)
    exact (Fintype.bijective_iff_injective_and_card ringAutToGraphAut).mpr
      ⟨ringAutToGraphAut_injective, le_antisymm
        (Fintype.card_le_of_injective ringAutToGraphAut ringAutToGraphAut_injective) <| by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, natCard_ringAut_octonion]
          exact natCard_graphAut_g2TwoGraph_le⟩

/-- Pointwise evaluation of `ringAutMulEquivGraphAut`. -/
@[simp]
theorem ringAutMulEquivGraphAut_apply (g : RingAut (TauCeti.Octonion (ZMod 2))) :
    ringAutMulEquivGraphAut g = ringAutToGraphAut g := by rfl

/-- Exact order of `SimpleGraph.Aut g2TwoGraph`: `12096`. -/
theorem natCard_graphAut_g2TwoGraph : Nat.card (SimpleGraph.Aut g2TwoGraph) = 12096 := by
  rw [← Nat.card_congr ringAutMulEquivGraphAut.toEquiv, natCard_ringAut_octonion]

end Papers.arxiv_2601_12235
