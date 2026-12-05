module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Markus Dannemüller, Tim Netzer, "Operator
   Systems in Duality", arXiv:2608.16395, https://arxiv.org/abs/2608.16395. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_16395.MaximalityCharacterizations
public import Papers.arxiv_2608_16395.SeparableEmbeddingDuality

import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Analysis.Normed.Algebra.Spectrum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Module.HahnBanach
import TauCeti.Analysis.CStarAlgebra.GNS.Basic
import TauCeti.Analysis.CStarAlgebra.State.Space

/-!
# The Square-Cone Operator Systems and the Finite-Dimensional `C^*`-Envelope

Formalization of the cone over a square `C ⊆ ℝ³`, its dual cone `C^\vee`, the maximal/minimal dual
operator system pair `(squareMaxOpSys, squareDualMinOpSys)`, and the finite-dimensional
`C^*`-envelope of `squareMaxOpSys` in Section 3.6 (`duality.tex` lines 837–846) from
Markus Dannemüller and Tim Netzer, *Operator Systems in Duality* (`arXiv:2608.16395`):
- `Papers.arxiv_2608_16395.squareCone` and `Papers.arxiv_2608_16395.squareDualCone`:
  the cone `C = {(x₀, x₁, x₂) ∈ ℝ³ | |x₁| ≤ x₀ ∧ |x₂| ≤ x₀}` over a square in `ℝ³` and its dual
  cone `C^\vee = {(y₀, y₁, y₂) ∈ ℝ³ | |y₁| + |y₂| ≤ y₀}`, which is again linearly isomorphic to
  `squareCone` (`squareDualToSquareEquiv_mem_iff`) and in conic duality with `squareCone` under the
  standard dot-product pairing `fin3DotPairing` (`isConicPairing_squareCone_squareDualCone`).
- `Papers.arxiv_2608_16395.squareMaxOpSys`, `Papers.arxiv_2608_16395.squareDualMinOpSys`, and
  `Papers.arxiv_2608_16395.squareConeDuality`: the `1`-maximal operator system structure on
  `squareCone` (`isDMaximal_squareMaxOpSys`) and its dual `1`-minimal operator system structure on
  `squareDualCone` (`isDMinimal_squareDualMinOpSys`).
- `Papers.arxiv_2608_16395.squareMaxOpSys_isCStarCover_fin4`,
  `Papers.arxiv_2608_16395.squareMaxOpSys_isCStarEnvelope_fin4`, and
  `Papers.arxiv_2608_16395.finiteDimensional_of_isCStarEnvelope_squareMaxOpSys`:
  `squareMaxOpSys` embeds into the `4`-dimensional `C^*`-algebra `Fin 4 → ℂ` as its `C^*`-envelope,
  and every `C^*`-envelope of `squareMaxOpSys` is finite-dimensional.
  (See `Papers.arxiv_2608_16395.SquareConeNoFiniteDim` for the proof that `squareDualMinOpSys`
  admits no finite-dimensional realization and that the two `C^*`-envelopes cannot form a dual
  pair.)

## Source correspondence

- `duality.tex`, Section 3.6 (lines 837–855).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ComplexConjugate Filter Function Matrix Set TensorProduct Topology
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace Kronecker Matrix.Norms.L2Operator
  MatrixOrder NNReal

namespace Papers.arxiv_2608_16395

section SquareConeAndDuality

/-- Standard unit `(1, 0, 0)` of the square cone and its dual in `ℝ³ = (Fin 3 → ℝ)`. -/
def squareUnit : Fin 3 → ℝ := ![1, 0, 0]

@[simp, grind =] theorem squareUnit_eq : squareUnit = ![1, 0, 0] := rfl

/-- Standard Euclidean dot-product pairing on `Fin 3 → ℝ`. -/
def fin3DotPairing : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := fun y ↦ x 0 * y 0 + x 1 * y 1 + x 2 * y 2
      map_add' := fun y₁ y₂ ↦ by simp only [Pi.add_apply]; ring
      map_smul' := fun r y ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x₁ x₂ := LinearMap.ext fun y ↦ by
    simp only [Pi.add_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
    ring
  map_smul' r x := LinearMap.ext fun y ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply,
      LinearMap.smul_apply]
    ring

@[simp, grind =] theorem fin3DotPairing_apply (x y : Fin 3 → ℝ) :
    fin3DotPairing x y = x 0 * y 0 + x 1 * y 1 + x 2 * y 2 := rfl

theorem isDualPair_fin3DotPairing : IsDualPair fin3DotPairing := by
  have hsep : fin3DotPairing.SeparatingLeft := fun x hx ↦ by
    have h0 := hx x
    rw [fin3DotPairing_apply] at h0
    ext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2)]
  exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
    have h := hy x; rw [fin3DotPairing_apply] at h ⊢; linarith⟩

/-- The cone over a square `C = {(x₀, x₁, x₂) ∈ ℝ³ | |x₁| ≤ x₀ ∧ |x₂| ≤ x₀}`
(Section 3.6, lines 837–841). -/
def squareCone : PointedCone ℝ (Fin 3 → ℝ) where
  carrier := {x : Fin 3 → ℝ | |x 1| ≤ x 0 ∧ |x 2| ≤ x 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy :=
    ⟨(abs_add_le _ _).trans (add_le_add hx.1 hy.1),
      (abs_add_le _ _).trans (add_le_add hx.2 hy.2)⟩
  smul_mem' r x hx := by
    change |r.1 * x 1| ≤ r.1 * x 0 ∧ |r.1 * x 2| ≤ r.1 * x 0
    rw [abs_mul, abs_mul, abs_of_nonneg r.2]
    exact ⟨mul_le_mul_of_nonneg_left hx.1 r.2, mul_le_mul_of_nonneg_left hx.2 r.2⟩

@[simp, grind =] theorem mem_squareCone_iff (x : Fin 3 → ℝ) :
    x ∈ squareCone ↔ |x 1| ≤ x 0 ∧ |x 2| ≤ x 0 := Iff.rfl

/-- The dual cone `C^\vee = {(y₀, y₁, y₂) ∈ ℝ³ | |y₁| + |y₂| ≤ y₀}` over a rotated square
(Section 3.6, lines 839–841). -/
def squareDualCone : PointedCone ℝ (Fin 3 → ℝ) where
  carrier := {y : Fin 3 → ℝ | |y 1| + |y 2| ≤ y 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change |x 1| + |x 2| ≤ x 0 at hx
    change |y 1| + |y 2| ≤ y 0 at hy
    change |x 1 + y 1| + |x 2 + y 2| ≤ x 0 + y 0
    linarith [abs_add_le (x 1) (y 1), abs_add_le (x 2) (y 2)]
  smul_mem' r y hy := by
    change |r.1 * y 1| + |r.1 * y 2| ≤ r.1 * y 0
    rw [abs_mul, abs_mul, abs_of_nonneg r.2, ← mul_add]
    exact mul_le_mul_of_nonneg_left hy r.2

@[simp, grind =] theorem mem_squareDualCone_iff (y : Fin 3 → ℝ) :
    y ∈ squareDualCone ↔ |y 1| + |y 2| ≤ y 0 := Iff.rfl

/-- Explicit linear equivalence `(y₀, y₁, y₂) ↦ (y₀, y₁ + y₂, y₁ - y₂)` identifying `squareDualCone`
with `squareCone` ("which is again a cone over a square", line 840). -/
def squareDualToSquareEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) where
  toFun y := ![y 0, y 1 + y 2, y 1 - y 2]
  map_add' y₁ y₂ := by
    ext i
    fin_cases i
    · simp
    · simp; ring
    · simp; ring
  map_smul' r y := by
    ext i
    fin_cases i
    · simp
    · simp; ring
    · simp; ring
  invFun z := ![z 0, (z 1 + z 2) / 2, (z 1 - z 2) / 2]
  left_inv y := by
    ext i
    fin_cases i <;> simp
  right_inv z := by
    ext i
    fin_cases i
    · simp
    · simp; ring
    · simp; ring

theorem squareDualToSquareEquiv_mem_iff (y : Fin 3 → ℝ) :
    squareDualToSquareEquiv y ∈ squareCone ↔ y ∈ squareDualCone := by
  simp only [mem_squareCone_iff, mem_squareDualCone_iff, squareDualToSquareEquiv,
    LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, abs_le]
  constructor
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    rcases le_total 0 (y 1) with hy1 | hy1 <;> rcases le_total 0 (y 2) with hy2 | hy2
    · rw [abs_of_nonneg hy1, abs_of_nonneg hy2]; linarith
    · rw [abs_of_nonneg hy1, abs_of_nonpos hy2]; linarith
    · rw [abs_of_nonpos hy1, abs_of_nonneg hy2]; linarith
    · rw [abs_of_nonpos hy1, abs_of_nonpos hy2]; linarith
  · intro h
    have h1 := le_abs_self (y 1); have h2 := neg_abs_le (y 1)
    have h3 := le_abs_self (y 2); have h4 := neg_abs_le (y 2)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Conic duality between `squareCone` and `squareDualCone` under `fin3DotPairing`. -/
theorem isConicPairing_squareCone_squareDualCone :
    IsConicPairing fin3DotPairing squareCone squareDualCone := by
  have hnonneg : ∀ x ∈ squareCone, ∀ y ∈ squareDualCone, 0 ≤ fin3DotPairing x y := by
    intro x hx y hy
    rw [mem_squareCone_iff] at hx
    rw [mem_squareDualCone_iff] at hy
    rw [fin3DotPairing_apply]
    have h1 : -(x 0 * |y 1|) ≤ x 1 * y 1 := by
      have habs : |x 1 * y 1| ≤ x 0 * |y 1| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx.1 (abs_nonneg _)
      linarith [neg_abs_le (x 1 * y 1)]
    have h2 : -(x 0 * |y 2|) ≤ x 2 * y 2 := by
      have habs : |x 2 * y 2| ≤ x 0 * |y 2| := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx.2 (abs_nonneg _)
      linarith [neg_abs_le (x 2 * y 2)]
    have hx0 : 0 ≤ x 0 := (abs_nonneg (x 1)).trans hx.1
    nlinarith
  refine ⟨?_, ?_⟩
  · ext y
    refine ⟨fun hy x hx ↦ hnonneg x hx y hy, fun hy ↦ ?_⟩
    rw [mem_squareDualCone_iff]
    let s₁ : ℝ := if 0 ≤ y 1 then -1 else 1
    let s₂ : ℝ := if 0 ≤ y 2 then -1 else 1
    have hs₁_abs : |s₁| = 1 := by dsimp [s₁]; split_ifs <;> norm_num
    have hs₂_abs : |s₂| = 1 := by dsimp [s₂]; split_ifs <;> norm_num
    have hs₁_mul : s₁ * y 1 = -|y 1| := by
      dsimp [s₁]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    have hs₂_mul : s₂ * y 2 = -|y 2| := by
      dsimp [s₂]; split_ifs with h
      · rw [abs_of_nonneg h]; ring
      · rw [abs_of_neg (not_le.mp h)]; ring
    have hx_mem : ![1, s₁, s₂] ∈ squareCone := by
      simp [mem_squareCone_iff, hs₁_abs, hs₂_abs]
    have h0 : 0 ≤ fin3DotPairing ![1, s₁, s₂] y := hy hx_mem
    simp only [fin3DotPairing_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, one_mul, hs₁_mul, hs₂_mul] at h0
    linarith
  · ext x
    refine ⟨fun hx y hy ↦ hnonneg x hx y hy, fun hx ↦ ?_⟩
    rw [mem_squareCone_iff, abs_le, abs_le]
    have h1 : 0 ≤ fin3DotPairing x ![1, 1, 0] := hx (by simp [mem_squareDualCone_iff])
    have h2 : 0 ≤ fin3DotPairing x ![1, -1, 0] := hx (by simp [mem_squareDualCone_iff])
    have h3 : 0 ≤ fin3DotPairing x ![1, 0, 1] := hx (by simp [mem_squareDualCone_iff])
    have h4 : 0 ≤ fin3DotPairing x ![1, 0, -1] := hx (by simp [mem_squareDualCone_iff])
    simp only [fin3DotPairing_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h1 h2 h3 h4
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Canonical unital linear embedding `(x₀, x₁, x₂) ↦ (x₀ + x₁, x₀ - x₁, x₀ + x₂, x₀ - x₂)` of
`ℝ³` into `selfAdjoint (Fin 4 → ℂ)`. -/
def squareMaxToFin4 : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint (Fin 4 → ℂ) where
  toFun x :=
    ⟨![((x 0 + x 1 : ℝ) : ℂ), ((x 0 - x 1 : ℝ) : ℂ),
        ((x 0 + x 2 : ℝ) : ℂ), ((x 0 - x 2 : ℝ) : ℂ)], by
      rw [selfAdjoint.mem_iff]; ext j; fin_cases j <;> simp⟩
  map_add' x y := Subtype.ext <| by ext j; fin_cases j <;> simp <;> ring
  map_smul' r x := Subtype.ext <| by ext j; fin_cases j <;> simp [Complex.real_smul] <;> ring

@[simp, grind =] theorem squareMaxToFin4_val (x : Fin 3 → ℝ) :
    (squareMaxToFin4 x : Fin 4 → ℂ) =
      ![((x 0 + x 1 : ℝ) : ℂ), ((x 0 - x 1 : ℝ) : ℂ),
        ((x 0 + x 2 : ℝ) : ℂ), ((x 0 - x 2 : ℝ) : ℂ)] := rfl

theorem squareMaxToFin4_injective : Function.Injective squareMaxToFin4 := fun x y hxy ↦ by
  have h0 : x 0 + x 1 = y 0 + y 1 := by
    simpa [squareMaxToFin4_val] using
      congrArg (fun f : Fin 4 → ℂ ↦ (f 0).re) (congrArg Subtype.val hxy)
  have h1 : x 0 - x 1 = y 0 - y 1 := by
    simpa [squareMaxToFin4_val] using
      congrArg (fun f : Fin 4 → ℂ ↦ (f 1).re) (congrArg Subtype.val hxy)
  have h2 : x 0 + x 2 = y 0 + y 2 := by
    simpa [squareMaxToFin4_val] using
      congrArg (fun f : Fin 4 → ℂ ↦ (f 2).re) (congrArg Subtype.val hxy)
  ext i; fin_cases i <;> simp <;> linarith

theorem squareMaxToFin4_unit : squareMaxToFin4 squareUnit = (cstarOpSys (Fin 4 → ℂ)).unit := by
  rw [cstarOpSys_unit]
  apply Subtype.ext; ext j; fin_cases j <;> simp [squareMaxToFin4_val, squareUnit_eq]

/-- The maximal operator system structure on `(ℝ³, squareCone, squareUnit)`, constructed as the
induced operator subsystem of `Fin 4 → ℂ` along `squareMaxToFin4` (Section 3.6, lines 837–846). -/
def squareMaxOpSys : OperatorSystem (Fin 3 → ℝ) :=
  (cstarOpSys (Fin 4 → ℂ)).comap squareMaxToFin4 squareMaxToFin4_injective squareUnit
    squareMaxToFin4_unit

theorem cstarMatrix_fin4_nonneg_iff (m : ℕ)
    (M : selfAdjoint (CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ))) :
    (0 : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) ≤ (M : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) ↔
      ∀ j : Fin 4, (Matrix.of fun p q : Fin m ↦
        (M : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) p q j).PosSemidef := by
  have hM_herm : ∀ j : Fin 4,
      (Matrix.of fun p q : Fin m ↦
        (M : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) p q j).IsHermitian := fun j ↦ by
    ext p q
    have h := congrFun (congrFun (congrFun M.2.star_eq p) q) j
    simpa [CStarMatrix.star_apply, conjTranspose_apply] using h
  refine ⟨fun hM j ↦ ?_, fun hall ↦ ?_⟩
  · obtain ⟨R, hR⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM
    let Rj : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun p q ↦ R p q j
    have heq : (Matrix.of fun p q : Fin m ↦
        (M : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) p q j) = Rjᴴ * Rj := by
      ext p q
      have h := congrFun (congrFun (congrFun hR p) q) j
      simp only [CStarMatrix.mul_apply, CStarMatrix.star_apply, Finset.sum_apply, Pi.mul_apply,
        Pi.star_apply] at h
      simpa [Rj, Matrix.mul_apply, conjTranspose_apply] using h
    rw [heq]
    exact Matrix.posSemidef_conjTranspose_mul_self Rj
  · let Dj : Fin 4 → Matrix (Fin m) (Fin m) ℂ := fun j ↦
      Matrix.diagonal (fun p ↦ (Real.sqrt ((hM_herm j).eigenvalues p) : ℂ))
    let Uj : Fin 4 → Matrix (Fin m) (Fin m) ℂ := fun j ↦
      ((hM_herm j).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
    let Rj : Fin 4 → Matrix (Fin m) (Fin m) ℂ := fun j ↦ Dj j * (Uj j)ᴴ
    let R : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ) :=
      CStarMatrix.ofMatrix (Matrix.of fun p q j ↦ Rj j p q)
    have hRR : star R * R = (M : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) := by
      ext p q j
      have hspec : (Matrix.of fun r s : Fin m ↦
          (M : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) r s j) =
          Uj j * Matrix.diagonal (RCLike.ofReal ∘ (hM_herm j).eigenvalues) * (Uj j)ᴴ := by
        simpa [Uj, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using
          (hM_herm j).spectral_theorem
      have hDD : (Dj j)ᴴ * Dj j =
          Matrix.diagonal (RCLike.ofReal ∘ (hM_herm j).eigenvalues) := by
        ext r s
        by_cases hrs : r = s
        · subst hrs
          have hnn : 0 ≤ (hM_herm j).eigenvalues r := (hall j).eigenvalues_nonneg r
          rw [Matrix.mul_apply, Matrix.diagonal_apply_eq,
            Finset.sum_eq_single r (fun k _ hkr ↦ by simp [Dj, hkr])
              (fun hr ↦ absurd (Finset.mem_univ r) hr)]
          simpa [Dj, Function.comp_apply] using
            congrArg (Complex.ofReal : ℝ → ℂ) (Real.mul_self_sqrt hnn)
        · simp [Dj, Matrix.mul_apply, Matrix.diagonal_apply, hrs]
      have hRj : (Rj j)ᴴ * Rj j = (Matrix.of fun r s : Fin m ↦
          (M : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) r s j) := by
        calc (Rj j)ᴴ * Rj j
            = Uj j * ((Dj j)ᴴ * Dj j) * (Uj j)ᴴ := by
                dsimp [Rj]
                rw [conjTranspose_mul, conjTranspose_conjTranspose]
                simp only [Matrix.mul_assoc]
          _ = Uj j * Matrix.diagonal (RCLike.ofReal ∘ (hM_herm j).eigenvalues) * (Uj j)ᴴ := by
                rw [hDD]
          _ = _ := hspec.symm
      have hentry := congrFun (congrFun hRj p) q
      simpa [R, CStarMatrix.mul_apply, CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply,
        Matrix.mul_apply, conjTranspose_apply] using hentry
    rw [← hRR]
    exact star_mul_self_nonneg R

/-- Level-1 cone of `squareMaxOpSys` coincides with `squareCone`. -/
theorem mem_squareMaxOpSys_levelOne_iff (x : Fin 3 → ℝ) :
    x ∈ squareMaxOpSys.levelOneAOUS.cone ↔ x ∈ squareCone := by
  change (0 : CStarMatrix (Fin 1) (Fin 1) (Fin 4 → ℂ)) ≤
      (herSpaceEquivSelfAdjointMatrix 1 (Fin 4 → ℂ)
        (ampMap 1 squareMaxToFin4 (herUnit 1 x)) : CStarMatrix (Fin 1) (Fin 1) (Fin 4 → ℂ)) ↔
    x ∈ squareCone
  rw [cstarMatrix_fin4_nonneg_iff, mem_squareCone_iff, abs_le, abs_le]
  have hentry : ∀ j : Fin 4,
      (Matrix.of fun p q : Fin 1 ↦
        (herSpaceEquivSelfAdjointMatrix 1 (Fin 4 → ℂ)
          (ampMap 1 squareMaxToFin4 (herUnit 1 x)) :
            CStarMatrix (Fin 1) (Fin 1) (Fin 4 → ℂ)) p q j)
        = Matrix.of fun _ _ : Fin 1 ↦ (squareMaxToFin4 x : Fin 4 → ℂ) j := fun j ↦ by
    ext p q; fin_cases p; fin_cases q
    simp [herUnit_def, ampMap_tmul, herSpaceEquivSelfAdjointMatrix_tmul]
  simp_rw [hentry]
  have h1x1 : ∀ r : ℝ, (Matrix.of fun _ _ : Fin 1 ↦ (r : ℂ)).PosSemidef ↔ 0 ≤ r := fun r ↦ by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨fun h ↦ ?_, fun hr ↦ ⟨by ext p q; fin_cases p; fin_cases q; simp, fun ξ ↦ ?_⟩⟩
    · have h0 := h.2 (fun _ ↦ 1)
      simpa [dotProduct, mulVec, Complex.nonneg_iff] using h0
    · simp only [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        of_apply, Pi.star_apply]
      rw [Complex.nonneg_iff]
      refine ⟨?_, ?_⟩
      · simp
        nlinarith [hr, sq_nonneg (ξ 0).re, sq_nonneg (ξ 0).im]
      · simp
        ring
  refine ⟨fun h ↦ ?_, fun h j ↦ ?_⟩
  · have h0 : 0 ≤ x 0 + x 1 := (h1x1 _).mp (by simpa [squareMaxToFin4_val] using h 0)
    have h1 : 0 ≤ x 0 - x 1 := (h1x1 _).mp (by simpa [squareMaxToFin4_val] using h 1)
    have h2 : 0 ≤ x 0 + x 2 := (h1x1 _).mp (by simpa [squareMaxToFin4_val] using h 2)
    have h3 : 0 ≤ x 0 - x 2 := (h1x1 _).mp (by simpa [squareMaxToFin4_val] using h 3)
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rcases h with ⟨⟨h0, h1⟩, ⟨h2, h3⟩⟩
    fin_cases j
    · simpa [squareMaxToFin4_val, ← Complex.ofReal_add, h1x1] using (by linarith : 0 ≤ x 0 + x 1)
    · simpa [squareMaxToFin4_val, ← Complex.ofReal_sub, h1x1] using (by linarith : 0 ≤ x 0 - x 1)
    · simpa [squareMaxToFin4_val, ← Complex.ofReal_add, h1x1] using (by linarith : 0 ≤ x 0 + x 2)
    · simpa [squareMaxToFin4_val, ← Complex.ofReal_sub, h1x1] using (by linarith : 0 ≤ x 0 - x 2)

/-- `squareMaxOpSys` is `1`-maximal (`duality.tex` line 838). -/
theorem isDMaximal_squareMaxOpSys : IsDMaximal squareMaxOpSys 1 := by
  intro m a
  refine ⟨fun ha v ↦ squareMaxOpSys.conj_mem v ha, fun hconj ↦ ?_⟩
  change (0 : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) ≤
    (herSpaceEquivSelfAdjointMatrix m (Fin 4 → ℂ) (ampMap m squareMaxToFin4 a) : _)
  rw [cstarMatrix_fin4_nonneg_iff]
  intro j
  let M := herSpaceEquivSelfAdjointMatrix m (Fin 4 → ℂ) (ampMap m squareMaxToFin4 a)
  have hM_herm : (Matrix.of fun p q : Fin m ↦
      (M : CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) p q j).IsHermitian := by
    ext p q
    have h := congrFun (congrFun (congrFun M.2.star_eq p) q) j
    simpa [CStarMatrix.star_apply, conjTranspose_apply] using h
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hM_herm, fun ξ ↦ ?_⟩
  let v : Matrix (Fin m) (Fin 1) ℂ := Matrix.of fun p _ ↦ ξ p
  have hv_mem : conjHerSpace (Fin 3 → ℝ) v a ∈ squareMaxOpSys.cone 1 := hconj v
  change (0 : CStarMatrix (Fin 1) (Fin 1) (Fin 4 → ℂ)) ≤
    (herSpaceEquivSelfAdjointMatrix 1 (Fin 4 → ℂ)
      (ampMap 1 squareMaxToFin4 (conjHerSpace (Fin 3 → ℝ) v a)) : _) at hv_mem
  rw [cstarMatrix_fin4_nonneg_iff] at hv_mem
  have hvj := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hv_mem j)).2 (fun _ ↦ 1)
  have hquad : ∀ z : HerSpace m (Fin 3 → ℝ),
      (herSpaceEquivSelfAdjointMatrix 1 (Fin 4 → ℂ)
        (ampMap 1 squareMaxToFin4 (conjHerSpace (Fin 3 → ℝ) v z)) :
          CStarMatrix (Fin 1) (Fin 1) (Fin 4 → ℂ)) 0 0 j =
      star ξ ⬝ᵥ ((Matrix.of fun p q : Fin m ↦
        (herSpaceEquivSelfAdjointMatrix m (Fin 4 → ℂ) (ampMap m squareMaxToFin4 z) :
          CStarMatrix (Fin m) (Fin m) (Fin 4 → ℂ)) p q j) *ᵥ ξ) := fun z ↦ by
    induction z using TensorProduct.inductionOn with
    | tmul A x =>
      simp only [conjHerSpace_tmul, ampMap_tmul, herSpaceEquivSelfAdjointMatrix_tmul,
        Matrix.of_apply, coe_conjHerMat, Matrix.mul_apply, conjTranspose_apply, Pi.smul_apply,
        smul_eq_mul, dotProduct, mulVec, Pi.star_apply, v, RCLike.star_def]
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      conv_lhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by ring
    | add z₁ z₂ hz₁ hz₂ =>
      simp only [map_add, AddSubgroup.coe_add, CStarMatrix.add_apply, Pi.add_apply, hz₁, hz₂]
      rw [← dotProduct_add, ← Matrix.add_mulVec]
      rfl
  simpa [dotProduct, mulVec, Finset.univ_unique, Fin.default_eq_zero, hquad a] using hvj

/-- Identification of `ℝ³` with its algebraic dual `Module.Dual ℝ (Fin 3 → ℝ)` via the standard dot
product pairing `fin3DotPairing`. -/
def fin3DotDualEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] Module.Dual ℝ (Fin 3 → ℝ) :=
  dualEquiv_of_isDualPair isDualPair_fin3DotPairing

theorem fin3DotDualEquiv_apply (y x : Fin 3 → ℝ) :
    fin3DotDualEquiv y x = fin3DotPairing x y :=
  dualEquiv_of_isDualPair_apply isDualPair_fin3DotPairing y x

theorem isOrderUnit_squareDual_eval :
    IsOrderUnit
      (PointedCone.dual (Module.Dual.eval ℝ (Fin 3 → ℝ))
        (squareMaxOpSys.levelOneAOUS.cone : Set (Fin 3 → ℝ)))
      (fin3DotDualEquiv squareUnit) := by
  refine ⟨fun x hx ↦ ?_, fun f ↦ ?_⟩
  · rw [SetLike.mem_coe, mem_squareMaxOpSys_levelOne_iff, mem_squareCone_iff] at hx
    change 0 ≤ fin3DotDualEquiv squareUnit x
    rw [fin3DotDualEquiv_apply, fin3DotPairing_apply, squareUnit]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, mul_one, mul_zero, add_zero]
    exact (abs_nonneg _).trans hx.1
  · let y := fin3DotDualEquiv.symm f
    let r : ℝ := |y 0| + |y 1| + |y 2| + 1
    refine ⟨r, by positivity, fun x hx ↦ ?_⟩
    rw [SetLike.mem_coe, mem_squareMaxOpSys_levelOne_iff] at hx
    change 0 ≤ (r • fin3DotDualEquiv squareUnit + f) x
    have hf : f = fin3DotDualEquiv y := (fin3DotDualEquiv.apply_symm_apply f).symm
    rw [hf, ← map_smul, ← map_add, fin3DotDualEquiv_apply]
    refine isConicPairing_squareCone_squareDualCone.1.le ?_ hx
    rw [mem_squareDualCone_iff]
    simp only [Pi.add_apply, Pi.smul_apply, squareUnit, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, smul_eq_mul, mul_one, mul_zero,
      zero_add]
    dsimp [r]
    linarith [neg_abs_le (y 0)]

/-- The `1`-minimal dual operator system structure on `(ℝ³, squareDualCone, squareUnit)`
(Section 3.6, lines 838–841). -/
def squareDualMinOpSys : OperatorSystem (Fin 3 → ℝ) :=
  (dualOperatorSystemFiniteDim squareMaxOpSys (fin3DotDualEquiv squareUnit)
    isOrderUnit_squareDual_eval).comap fin3DotDualEquiv.toLinearMap fin3DotDualEquiv.injective
    squareUnit rfl

private lemma matrixDualPairing_fin3DotDualEquiv (m : ℕ) (a b : HerSpace m (Fin 3 → ℝ)) :
    matrixDualPairing (Module.Dual.eval ℝ (Fin 3 → ℝ)) m a
        (ampMap m fin3DotDualEquiv.toLinearMap b) =
      matrixDualPairing fin3DotPairing m a b := by
  induction a using TensorProduct.inductionOn with
  | tmul A x =>
    induction b using TensorProduct.inductionOn with
    | tmul B y =>
      simp only [ampMap_tmul, matrixDualPairing_tmul, LinearEquiv.coe_coe]
      exact congrArg _ (fin3DotDualEquiv_apply y x)
    | add b₁ b₂ hb₁ hb₂ => rw [map_add, map_add, map_add, hb₁, hb₂]
  | add a₁ a₂ ha₁ ha₂ =>
    rw [map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, ha₁, ha₂]

/-- Operator system duality between `squareMaxOpSys` and `squareDualMinOpSys` under
`fin3DotPairing` (Section 3.6, lines 838–841). -/
def squareConeDuality : OperatorSystemDuality squareMaxOpSys squareDualMinOpSys where
  pairing := fin3DotPairing
  isDualPair := isDualPair_fin3DotPairing
  levelwise_conic m := by
    have hfd := isConicPairing_dual_of_finiteDimensional squareMaxOpSys m
    have hbw : ∀ w : HerSpace m (Module.Dual ℝ (Fin 3 → ℝ)),
        ampMap m fin3DotDualEquiv.toLinearMap (ampMap m fin3DotDualEquiv.symm.toLinearMap w) = w :=
      fun w ↦ by
        induction w using TensorProduct.inductionOn with
        | tmul B f => simp [ampMap_tmul]
        | add w₁ w₂ hw₁ hw₂ => rw [map_add, map_add, hw₁, hw₂]
    refine ⟨?_, ?_⟩
    · ext b
      rw [PointedCone.mem_dual]
      change (∀ a ∈ (squareMaxOpSys.cone m : Set _),
          0 ≤ matrixDualPairing (Module.Dual.eval ℝ (Fin 3 → ℝ)) m a
            (ampMap m fin3DotDualEquiv.toLinearMap b)) ↔ _
      refine ⟨fun hb a ha ↦ ?_, fun hb a ha ↦ ?_⟩
      · rw [← matrixDualPairing_fin3DotDualEquiv]; exact hb a ha
      · rw [matrixDualPairing_fin3DotDualEquiv]; exact hb ha
    · ext a
      rw [PointedCone.mem_dual]
      have ha_fd : a ∈ squareMaxOpSys.cone m ↔
          ∀ w ∈ (PointedCone.dual (matrixDualPairing (Module.Dual.eval ℝ (Fin 3 → ℝ)) m)
            (squareMaxOpSys.cone m : Set _) : Set _),
          0 ≤ matrixDualPairing (Module.Dual.eval ℝ (Fin 3 → ℝ)) m a w := by
        conv_lhs => rw [hfd.2]
        exact PointedCone.mem_dual
      rw [ha_fd]
      refine ⟨fun ha b hb ↦ ?_, fun ha w hw ↦ ?_⟩
      · rw [LinearMap.flip_apply, ← matrixDualPairing_fin3DotDualEquiv]
        exact ha (ampMap m fin3DotDualEquiv.toLinearMap b) hb
      · let b := ampMap m fin3DotDualEquiv.symm.toLinearMap w
        have hb_mem : b ∈ squareDualMinOpSys.cone m := by
          change ampMap m fin3DotDualEquiv.toLinearMap b ∈
            PointedCone.dual (matrixDualPairing (Module.Dual.eval ℝ (Fin 3 → ℝ)) m)
              (squareMaxOpSys.cone m : Set _)
          rwa [hbw w]
        have h0 := ha hb_mem
        rwa [LinearMap.flip_apply, ← matrixDualPairing_fin3DotDualEquiv, hbw w] at h0

/-- Level-1 cone of `squareDualMinOpSys` coincides with `squareDualCone`. -/
theorem mem_squareDualMinOpSys_levelOne_iff (y : Fin 3 → ℝ) :
    y ∈ squareDualMinOpSys.levelOneAOUS.cone ↔ y ∈ squareDualCone := by
  change herUnit 1 y ∈ squareDualMinOpSys.cone 1 ↔ y ∈ squareDualCone
  rw [(squareConeDuality.levelwise_conic 1).1, isConicPairing_squareCone_squareDualCone.1]
  refine ⟨fun hy x hx ↦ ?_, fun hy a ha ↦ ?_⟩
  · rw [SetLike.mem_coe, ← mem_squareMaxOpSys_levelOne_iff] at hx
    have hx' : herUnit 1 x ∈ squareMaxOpSys.cone 1 := hx
    have h0 := hy hx'
    rwa [matrixDualPairing_one_herUnit] at h0
  · have ha1 : a = herUnit 1 ((herUnitEquivOne (Fin 3 → ℝ)).symm a) :=
      ((herUnitEquivOne (Fin 3 → ℝ)).apply_symm_apply a).symm
    have hx : (herUnitEquivOne (Fin 3 → ℝ)).symm a ∈ squareCone := by
      rw [← mem_squareMaxOpSys_levelOne_iff]
      change herUnit 1 ((herUnitEquivOne (Fin 3 → ℝ)).symm a) ∈ squareMaxOpSys.cone 1
      rwa [← ha1]
    change 0 ≤ matrixDualPairing fin3DotPairing 1 a (herUnit 1 y)
    rw [ha1, matrixDualPairing_one_herUnit]
    exact hy hx

/-- `squareDualMinOpSys` is `1`-minimal with respect to `squareConeDuality` (line 839). -/
theorem isDMinimal_squareDualMinOpSys : IsDMinimal squareConeDuality 1 :=
  (isDMaximal_iff_isDMinimal squareConeDuality 1).mp isDMaximal_squareMaxOpSys

end SquareConeAndDuality

section FiniteDimCStarEnvelopeOfSquareMax

theorem starAlgebra_adjoin_squareMaxToFin4_eq_top :
    StarAlgebra.adjoin ℂ ((Subtype.val : selfAdjoint (Fin 4 → ℂ) → (Fin 4 → ℂ)) ''
      Set.range squareMaxToFin4) = ⊤ := by
  let S := StarAlgebra.adjoin ℂ ((Subtype.val : selfAdjoint (Fin 4 → ℂ) → (Fin 4 → ℂ)) ''
    Set.range squareMaxToFin4)
  have hmem : ∀ x : Fin 3 → ℝ, (squareMaxToFin4 x : Fin 4 → ℂ) ∈ S := fun x ↦
    StarAlgebra.subset_adjoin ℂ _ ⟨squareMaxToFin4 x, ⟨x, rfl⟩, rfl⟩
  have ha₁ : (![(1 : ℂ), -1, 0, 0] : Fin 4 → ℂ) ∈ S := by
    have heq : (![(1 : ℂ), -1, 0, 0] : Fin 4 → ℂ) = (squareMaxToFin4 ![0, 1, 0] : Fin 4 → ℂ) := by
      ext j; fin_cases j <;> simp [squareMaxToFin4_val]
    rw [heq]; exact hmem ![0, 1, 0]
  have ha₂ : (![(0 : ℂ), 0, 1, -1] : Fin 4 → ℂ) ∈ S := by
    have heq : (![(0 : ℂ), 0, 1, -1] : Fin 4 → ℂ) = (squareMaxToFin4 ![0, 0, 1] : Fin 4 → ℂ) := by
      ext j; fin_cases j <;> simp [squareMaxToFin4_val]
    rw [heq]; exact hmem ![0, 0, 1]
  have ha₁_sq : (![(1 : ℂ), 1, 0, 0] : Fin 4 → ℂ) ∈ S := by
    have heq : (![(1 : ℂ), 1, 0, 0] : Fin 4 → ℂ) =
        ![(1 : ℂ), -1, 0, 0] * ![(1 : ℂ), -1, 0, 0] := by
      ext j; fin_cases j <;> simp
    rw [heq]; exact S.mul_mem ha₁ ha₁
  have ha₂_sq : (![(0 : ℂ), 0, 1, 1] : Fin 4 → ℂ) ∈ S := by
    have heq : (![(0 : ℂ), 0, 1, 1] : Fin 4 → ℂ) =
        ![(0 : ℂ), 0, 1, -1] * ![(0 : ℂ), 0, 1, -1] := by
      ext j; fin_cases j <;> simp
    rw [heq]; exact S.mul_mem ha₂ ha₂
  have hδ₀ : (![(1 : ℂ), 0, 0, 0] : Fin 4 → ℂ) ∈ S := by
    have heq : (![(1 : ℂ), 0, 0, 0] : Fin 4 → ℂ) =
        (2⁻¹ : ℂ) • (![(1 : ℂ), 1, 0, 0] + ![(1 : ℂ), -1, 0, 0]) := by
      ext j; fin_cases j <;> simp; norm_num
    rw [heq]; exact S.smul_mem (S.add_mem ha₁_sq ha₁) (2⁻¹ : ℂ)
  have hδ₁ : (![(0 : ℂ), 1, 0, 0] : Fin 4 → ℂ) ∈ S := by
    have heq : (![(0 : ℂ), 1, 0, 0] : Fin 4 → ℂ) =
        (2⁻¹ : ℂ) • (![(1 : ℂ), 1, 0, 0] - ![(1 : ℂ), -1, 0, 0]) := by
      ext j; fin_cases j <;> simp; norm_num
    rw [heq]; exact S.smul_mem (S.sub_mem ha₁_sq ha₁) (2⁻¹ : ℂ)
  have hδ₂ : (![(0 : ℂ), 0, 1, 0] : Fin 4 → ℂ) ∈ S := by
    have heq : (![(0 : ℂ), 0, 1, 0] : Fin 4 → ℂ) =
        (2⁻¹ : ℂ) • (![(0 : ℂ), 0, 1, 1] + ![(0 : ℂ), 0, 1, -1]) := by
      ext j; fin_cases j <;> simp; norm_num
    rw [heq]; exact S.smul_mem (S.add_mem ha₂_sq ha₂) (2⁻¹ : ℂ)
  have hδ₃ : (![(0 : ℂ), 0, 0, 1] : Fin 4 → ℂ) ∈ S := by
    have heq : (![(0 : ℂ), 0, 0, 1] : Fin 4 → ℂ) =
        (2⁻¹ : ℂ) • (![(0 : ℂ), 0, 1, 1] - ![(0 : ℂ), 0, 1, -1]) := by
      ext j; fin_cases j <;> simp; norm_num
    rw [heq]; exact S.smul_mem (S.sub_mem ha₂_sq ha₂) (2⁻¹ : ℂ)
  rw [StarSubalgebra.eq_top_iff]
  intro f
  have hf : f = f 0 • ![(1 : ℂ), 0, 0, 0] + f 1 • ![(0 : ℂ), 1, 0, 0] +
      f 2 • ![(0 : ℂ), 0, 1, 0] + f 3 • ![(0 : ℂ), 0, 0, 1] := by
    ext j; fin_cases j <;> simp
  rw [hf]
  exact S.add_mem (S.add_mem (S.add_mem (S.smul_mem hδ₀ _) (S.smul_mem hδ₁ _))
    (S.smul_mem hδ₂ _)) (S.smul_mem hδ₃ _)

/-- `(Fin 4 → ℂ, squareMaxToFin4)` is a finite-dimensional `C^*`-cover of `squareMaxOpSys`. -/
theorem squareMaxOpSys_isCStarCover_fin4 :
    squareMaxOpSys.IsCStarCover (Fin 4 → ℂ) squareMaxToFin4 := by
  refine ⟨squareMaxToFin4_unit, ⟨squareMaxToFin4_injective, fun _ ↦ rfl⟩, ?_⟩
  rw [starAlgebra_adjoin_squareMaxToFin4_eq_top]
  exact le_antisymm le_top (StarSubalgebra.le_topologicalClosure ⊤)

/-- **Section 3.6 (line 845)**: every `C^*`-envelope `(E₁, j₁)` of `squareMaxOpSys` is
finite-dimensional (over `ℂ`, over `ℝ`, and on `selfAdjoint E₁`). -/
theorem finiteDimensional_of_isCStarEnvelope_squareMaxOpSys
    {E₁ : Type} [CStarAlgebra E₁] [PartialOrder E₁] [StarOrderedRing E₁]
    {j₁ : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint E₁} (henv : squareMaxOpSys.IsCStarEnvelope E₁ j₁) :
    FiniteDimensional ℂ E₁ ∧ FiniteDimensional ℝ E₁ ∧ FiniteDimensional ℝ (selfAdjoint E₁) := by
  obtain ⟨π, hπ_surj, _⟩ := henv.2 (Fin 4 → ℂ) squareMaxToFin4 squareMaxOpSys_isCStarCover_fin4
  have hC : FiniteDimensional ℂ E₁ := Module.Finite.of_surjective π.toLinearMap hπ_surj
  have hR : FiniteDimensional ℝ E₁ := FiniteDimensional.trans ℝ ℂ E₁
  have hSA : FiniteDimensional ℝ (selfAdjoint E₁) :=
    FiniteDimensional.of_injective
      ({ toFun := Subtype.val, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        selfAdjoint E₁ →ₗ[ℝ] E₁) Subtype.val_injective
  exact ⟨hC, hR, hSA⟩

private lemma exists_state_apply_one_of_one_mem_spectrum {B : Type*} [CStarAlgebra B]
    [PartialOrder B] [StarOrderedRing B] [Nontrivial B] {a : selfAdjoint B}
    (hspec : (1 : ℝ) ∈ spectrum ℝ (a : B)) :
    ∃ ω : B →ₚ[ℂ] ℂ, ω 1 = 1 ∧ ω (a : B) = 1 := by
  have htC : (1 : ℂ) ∈ spectrum ℂ (a : B) := by
    simpa using spectrum.algebraMap_mem ℂ hspec
  have hspec_comb : ∀ u v : ℂ, u + v ∈ spectrum ℂ (u • (1 : B) + v • (a : B)) := by
    intro u v
    rw [spectrum.mem_iff]
    intro hunit
    have heq : algebraMap ℂ B (u + v) - (u • (1 : B) + v • (a : B)) =
        v • (algebraMap ℂ B 1 - (a : B)) := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, add_smul, smul_sub,
        one_smul]
      abel
    rw [heq] at hunit
    by_cases hv : v = 0
    · simp [hv] at hunit
    · have hv_inv_unit : IsUnit (algebraMap ℂ B v⁻¹) :=
        IsUnit.map (algebraMap ℂ B) (Ne.isUnit (inv_ne_zero hv))
      have hmul : algebraMap ℂ B v⁻¹ * (v • (algebraMap ℂ B 1 - (a : B))) =
          algebraMap ℂ B 1 - (a : B) := by
        rw [Algebra.smul_def, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hv, map_one, one_mul]
      exact spectrum.mem_iff.mp htC (hmul ▸ hv_inv_unit.mul hunit)
  let S : Submodule ℂ B := Submodule.span ℂ ({(1 : B), (a : B)} : Set B)
  have hex : ∀ x : S, ∃ c : ℂ × ℂ, (x : B) = c.1 • 1 + c.2 • (a : B) := fun x ↦ by
    obtain ⟨c₁, c₂, hc⟩ := Submodule.mem_span_pair.mp x.2
    exact ⟨(c₁, c₂), hc.symm⟩
  choose coeff hcoeff using hex
  have hwell : ∀ u₁ u₂ v₁ v₂ : ℂ,
      u₁ • (1 : B) + u₂ • (a : B) = v₁ • 1 + v₂ • (a : B) → u₁ + u₂ = v₁ + v₂ := by
    intro u₁ u₂ v₁ v₂ heq
    have h0 : (u₁ - v₁) • (1 : B) + (u₂ - v₂) • (a : B) = 0 := by
      rw [sub_smul, sub_smul, sub_add_sub_comm, heq, sub_self]
    have hmem0 := hspec_comb (u₁ - v₁) (u₂ - v₂)
    rw [h0, spectrum.zero_eq, Set.mem_singleton_iff] at hmem0
    linear_combination hmem0
  let φ₀ : S →L[ℂ] ℂ :=
    LinearMap.mkContinuous
      { toFun := fun x ↦ (coeff x).1 + (coeff x).2
        map_add' := fun x y ↦ by
          have h1 := hwell (coeff (x + y)).1 (coeff (x + y)).2
            ((coeff x).1 + (coeff y).1) ((coeff x).2 + (coeff y).2)
            (by rw [← hcoeff (x + y), Submodule.coe_add, hcoeff x, hcoeff y, add_smul, add_smul]
                abel)
          rw [h1]; ring
        map_smul' := fun c x ↦ by
          have h1 := hwell (coeff (c • x)).1 (coeff (c • x)).2
            (c * (coeff x).1) (c * (coeff x).2)
            (by rw [← hcoeff (c • x), Submodule.coe_smul, hcoeff x, smul_add, smul_smul, smul_smul])
          rw [h1, RingHom.id_apply]; ring }
      1 (fun x ↦ by
        rw [one_mul]
        have hm := hspec_comb (coeff x).1 (coeff x).2
        rw [← hcoeff x] at hm
        exact spectrum.norm_le_norm_of_mem hm)
  obtain ⟨g, hg_ext, hg_norm⟩ := exists_extension_norm_eq S φ₀
  have h1_mem : (1 : B) ∈ S := Submodule.subset_span (by simp)
  have ha_mem : (a : B) ∈ S := Submodule.subset_span (by simp)
  have hg1 : g 1 = 1 := by
    have h1 := hg_ext ⟨1, h1_mem⟩
    have h2 : φ₀ ⟨1, h1_mem⟩ = 1 := by
      have hw := hwell (coeff ⟨1, h1_mem⟩).1 (coeff ⟨1, h1_mem⟩).2 1 0
        (by rw [← hcoeff ⟨1, h1_mem⟩]; simp)
      dsimp [φ₀, LinearMap.mkContinuous_apply]; rw [hw]; ring
    simpa [h2] using h1
  have hga : g (a : B) = 1 := by
    have h1 := hg_ext ⟨(a : B), ha_mem⟩
    have h2 : φ₀ ⟨(a : B), ha_mem⟩ = 1 := by
      have hw := hwell (coeff ⟨(a : B), ha_mem⟩).1 (coeff ⟨(a : B), ha_mem⟩).2 0 1
        (by rw [← hcoeff ⟨(a : B), ha_mem⟩]; simp)
      dsimp [φ₀, LinearMap.mkContinuous_apply]; rw [hw]; ring
    simpa [h2] using h1
  have hg_norm1 : ‖g‖ = 1 := by
    refine le_antisymm (hg_norm.trans_le (LinearMap.mkContinuous_norm_le _ zero_le_one _)) ?_
    simpa [hg1] using g.le_opNorm 1
  have hstate : StrongDual.toWeakDual g ∈ TauCeti.stateSpace B :=
    TauCeti.mem_stateSpace_iff_norm_eq_one_and_map_one.mpr ⟨by simpa using hg_norm1, hg1⟩
  obtain ⟨ω, _, hω_eq⟩ := TauCeti.mem_stateSpace_iff_exists_positiveLinearMap.mp hstate
  have hω_eval : ∀ y : B, ω y = g y := fun y ↦ by
    simpa using congrArg (fun φ : WeakDual ℂ B ↦ φ y) hω_eq
  exact ⟨ω, by rw [hω_eval, hg1], by rw [hω_eval, hga]⟩

private lemma cstarOpSys_levelOne_iff_nonneg {B : Type*} [CStarAlgebra B] [PartialOrder B]
    [StarOrderedRing B] (a : selfAdjoint B) :
    herUnit 1 a ∈ (cstarOpSys B).cone 1 ↔ (0 : B) ≤ (a : B) := by
  change (0 : CStarMatrix (Fin 1) (Fin 1) B) ≤
      (herSpaceEquivSelfAdjointMatrix 1 B (herUnit 1 a) : CStarMatrix (Fin 1) (Fin 1) B) ↔
    (0 : B) ≤ (a : B)
  have hmat : (herSpaceEquivSelfAdjointMatrix 1 B (herUnit 1 a) : CStarMatrix (Fin 1) (Fin 1) B) =
      CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ (a : B)) := by
    ext i j; fin_cases i; fin_cases j
    simp [herUnit_def, herSpaceEquivSelfAdjointMatrix_tmul]
  rw [hmat]
  let φ : B →⋆ₙₐ[ℂ] CStarMatrix (Fin 1) (Fin 1) B :=
    { toFun := fun b ↦ CStarMatrix.ofMatrix (Matrix.of fun _ _ ↦ b)
      map_zero' := by ext i j; simp [CStarMatrix.ofMatrix_apply]
      map_add' := fun _ _ ↦ by ext i j; simp [CStarMatrix.ofMatrix_apply]
      map_mul' := fun _ _ ↦ by
        ext i j; fin_cases i; fin_cases j
        simp [CStarMatrix.mul_apply, CStarMatrix.ofMatrix_apply]
      map_smul' := fun _ _ ↦ by ext i j; simp [CStarMatrix.ofMatrix_apply]
      map_star' := fun _ ↦ by ext i j; simp [CStarMatrix.star_apply, CStarMatrix.ofMatrix_apply] }
  have hφ_inj : Function.Injective φ := fun b₁ b₂ hb ↦ by
    simpa [φ, CStarMatrix.ofMatrix_apply] using congrFun (congrFun hb 0) 0
  change (0 : CStarMatrix (Fin 1) (Fin 1) B) ≤ φ (a : B) ↔ (0 : B) ≤ (a : B)
  rw [← map_zero φ]
  exact NonUnitalStarAlgHom.map_le_map_iff φ hφ_inj

private def squareFaceEigenState {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {κ : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint B} (hcov : squareMaxOpSys.IsCStarCover B κ)
    (s₁ s₂ : ℝ) (hs : (|s₁| = 1 ∧ s₂ = 0) ∨ (s₁ = 0 ∧ |s₂| = 1)) :
    {ω : B →ₚ[ℂ] ℂ // ω 1 = 1 ∧ ∀ x : Fin 3 → ℝ,
      ω.gnsStarAlgHom (κ x : B) ω.gnsVector =
        ((x 0 + s₁ * x 1 + s₂ * x 2 : ℝ) : ℂ) • ω.gnsVector} := by
  have hnt : Nontrivial B := by
    refine ⟨⟨0, 1, fun h01 ↦ ?_⟩⟩
    have hκ0 : κ squareUnit = 0 := Subtype.ext (by
      change (κ squareUnit : B) = 0
      rw [show (κ squareUnit : B) = 1 from congrArg Subtype.val hcov.1]
      exact h01.symm)
    have hsu0 : squareUnit = 0 := hcov.2.1.1 (hκ0.trans (map_zero κ).symm)
    have h10 := congrFun hsu0 0
    simp [squareUnit_eq] at h10
  have hemb1 : ∀ x : Fin 3 → ℝ, (0 : B) ≤ (κ x : B) ↔ x ∈ squareCone := fun x ↦ by
    rw [← cstarOpSys_levelOne_iff_nonneg, ← mem_squareMaxOpSys_levelOne_iff]
    change ampMap 1 κ (herUnit 1 x) ∈ (cstarOpSys B).cone 1 ↔ herUnit 1 x ∈ squareMaxOpSys.cone 1
    rw [← hcov.2.1.2 1, PointedCone.mem_comap]
  let vf : Fin 3 → ℝ := ![1 / 2, s₁ / 2, s₂ / 2]
  have hvf_cone : vf ∈ squareCone := by
    rw [mem_squareCone_iff]
    rcases hs with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · simp [vf, abs_div, h1]
    · simp [vf, abs_div, h2]
  have hvf_nn : (0 : B) ≤ (κ vf : B) := (hemb1 vf).mpr hvf_cone
  have hvf_le1 : (κ vf : B) ≤ 1 := by
    rw [← sub_nonneg, ← show (κ squareUnit : B) = 1 from congrArg Subtype.val hcov.1,
      ← AddSubgroup.coe_sub, ← map_sub, hemb1, mem_squareCone_iff]
    rcases hs with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · simp [squareUnit_eq, vf, abs_div, h1]; norm_num
    · simp [squareUnit_eq, vf, abs_div, h2]; norm_num
  have hvf_norm : ‖(κ vf : B)‖ = 1 := by
    refine le_antisymm ((CStarAlgebra.norm_le_one_iff_of_nonneg (κ vf : B) hvf_nn).mpr hvf_le1) ?_
    by_contra hlt
    push Not at hlt
    set r := ‖(κ vf : B)‖
    have hle_r : (κ vf : B) ≤ r • (1 : B) := by
      simpa [Algebra.algebraMap_eq_smul_one] using (κ vf).2.le_algebraMap_norm_self
    have hsub_nn : (0 : B) ≤ (κ (r • squareUnit - vf) : B) := by
      rw [map_sub, map_smul, AddSubgroup.coe_sub, selfAdjoint.val_smul,
        show (κ squareUnit : B) = 1 from congrArg Subtype.val hcov.1]
      exact sub_nonneg.mpr hle_r
    have hcone := (hemb1 _).mp hsub_nn
    rw [mem_squareCone_iff] at hcone
    rcases hs with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · have hc1 := hcone.1
      simp only [Pi.sub_apply, Pi.smul_apply, squareUnit_eq, vf, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, mul_one, mul_zero, zero_sub, abs_neg, abs_div, h1,
        abs_of_pos (two_pos : (0 : ℝ) < 2)] at hc1
      linarith
    · have hc2 := hcone.2
      simp [squareUnit_eq, vf, abs_div, h2] at hc2
      linarith
  have h1_spec : (1 : ℝ) ∈ spectrum ℝ (κ vf : B) := by
    rw [← hvf_norm]
    exact CStarAlgebra.norm_mem_spectrum_of_nonneg (κ vf : B) hvf_nn
  have hex := exists_state_apply_one_of_one_mem_spectrum (a := κ vf) h1_spec
  let ω : B →ₚ[ℂ] ℂ := hex.choose
  have hω1 : ω 1 = 1 := hex.choose_spec.1
  have hω_vf : ω (κ vf : B) = 1 := hex.choose_spec.2
  let ξ₀ : ω.GNS := ω.gnsVector
  let ρ : B →⋆ₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) := ω.gnsStarAlgHom
  have hρ_zero_of_nn : ∀ p : B, 0 ≤ p → ω p = 0 → ρ p ξ₀ = 0 := fun p hp hωp ↦ by
    let s : B := CFC.sqrt p
    have hs_sa : IsSelfAdjoint s := by dsimp [s]; cfc_tac
    have hss : s * s = p := CFC.sqrt_mul_sqrt_self p hp
    have hin : inner ℂ (ρ s ξ₀) (ρ s ξ₀) = 0 := by
      rw [PositiveLinearMap.inner_gnsStarAlgHom_gnsVector, hs_sa.star_eq, hss, hωp]
    have hs0 : ρ s ξ₀ = 0 := inner_self_eq_zero.mp hin
    have hps : p = s * s := hss.symm
    rw [hps, map_mul, mul_apply_eq_comp]
    change ρ s (ρ s ξ₀) = 0
    rw [hs0, map_zero]
  let vopp : Fin 3 → ℝ := ![1, -s₁, -s₂]
  have hvopp_eq : vopp = (2 : ℝ) • (squareUnit - vf) := by
    ext i; fin_cases i <;> simp [vopp, squareUnit_eq, vf] <;> ring
  have hvopp_nn : (0 : B) ≤ (κ vopp : B) := (hemb1 vopp).mpr (by
    rw [mem_squareCone_iff]
    rcases hs with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · simp [vopp, h1]
    · simp [vopp, h2])
  have hω_vopp : ω (κ vopp : B) = 0 := by
    have hsub : (κ vopp : B) = (2 : ℂ) • ((1 : B) - (κ vf : B)) := by
      rw [hvopp_eq, map_smul, map_sub, selfAdjoint.val_smul, AddSubgroup.coe_sub,
        show (κ squareUnit : B) = 1 from congrArg Subtype.val hcov.1,
        ← IsScalarTower.algebraMap_smul ℂ (2 : ℝ)]
      simp
    rw [hsub, map_smul, map_sub, hω1, hω_vf, sub_self, smul_zero]
  let worth : Fin 3 → ℝ := ![0, -s₂, s₁]
  have hpm_nn : (0 : B) ≤ (κ (vopp + worth) : B) ∧ (0 : B) ≤ (κ (vopp - worth) : B) := by
    rw [hemb1, hemb1, mem_squareCone_iff, mem_squareCone_iff]
    rcases hs with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · simp [vopp, worth, h1]
    · simp [vopp, worth, h2]
  have hω_pm_sum : ω (κ (vopp + worth) : B) + ω (κ (vopp - worth) : B) = 0 := by
    have hsum : (κ (vopp + worth) : B) + (κ (vopp - worth) : B) = (2 : ℂ) • (κ vopp : B) := by
      rw [← AddSubgroup.coe_add, ← map_add,
        show vopp + worth + (vopp - worth) = (2 : ℝ) • vopp
          by ext i; fin_cases i <;> simp <;> ring,
        map_smul, selfAdjoint.val_smul, ← IsScalarTower.algebraMap_smul ℂ (2 : ℝ)]
      simp
    rw [← map_add, hsum, map_smul, hω_vopp, smul_zero]
  have hω_plus : ω (κ (vopp + worth) : B) = 0 := by
    have h1 := Complex.nonneg_iff.mp (ω.map_nonneg hpm_nn.1)
    have h2 := Complex.nonneg_iff.mp (ω.map_nonneg hpm_nn.2)
    have hre := congrArg Complex.re hω_pm_sum
    simp only [Complex.add_re, Complex.zero_re] at hre
    exact Complex.ext (by rw [Complex.zero_re]; linarith [h1.1, h2.1])
      (by rw [Complex.zero_im]; exact h1.2.symm)
  have hρ_vopp : ρ (κ vopp : B) ξ₀ = 0 := hρ_zero_of_nn _ hvopp_nn hω_vopp
  have hρ_plus : ρ (κ (vopp + worth) : B) ξ₀ = 0 := hρ_zero_of_nn _ hpm_nn.1 hω_plus
  have hρ_worth : ρ (κ worth : B) ξ₀ = 0 := by
    have h1 : (κ worth : B) = (κ (vopp + worth) : B) - (κ vopp : B) := by
      rw [← AddSubgroup.coe_sub, ← map_sub, add_sub_cancel_left]
    rw [h1, map_sub, sub_apply, hρ_plus, hρ_vopp, sub_zero]
  have hρ_s : ρ (κ ![0, s₁, s₂] : B) ξ₀ = ξ₀ := by
    have h1 : (κ ![0, s₁, s₂] : B) = (1 : B) - (κ vopp : B) := by
      rw [← show (κ squareUnit : B) = 1 from congrArg Subtype.val hcov.1,
        ← AddSubgroup.coe_sub, ← map_sub]
      congr 2; ext i; fin_cases i <;> simp [squareUnit_eq, vopp]
    rw [h1, map_sub, map_one, sub_apply, one_apply_eq_self, hρ_vopp, sub_zero]
  have hs_sq : s₁ ^ 2 + s₂ ^ 2 = 1 := by
    rcases hs with ⟨h1, rfl⟩ | ⟨rfl, h2⟩
    · rw [← sq_abs s₁, h1]; norm_num
    · rw [← sq_abs s₂, h2]; norm_num
  refine ⟨ω, hω1, fun x ↦ ?_⟩
  change ρ (κ x : B) ξ₀ = ((x 0 + s₁ * x 1 + s₂ * x 2 : ℝ) : ℂ) • ξ₀
  have hx_decomp : x = x 0 • squareUnit + (s₁ * x 1 + s₂ * x 2) • ![0, s₁, s₂] +
      (-s₂ * x 1 + s₁ * x 2) • worth := by
    ext i; fin_cases i <;> simp [squareUnit_eq, worth]
    · linear_combination -(x 1 * hs_sq)
    · linear_combination -(x 2 * hs_sq)
  have hκ_decomp : (κ x : B) = (x 0 : ℂ) • (1 : B) +
      ((s₁ * x 1 + s₂ * x 2 : ℝ) : ℂ) • (κ ![0, s₁, s₂] : B) +
      ((-s₂ * x 1 + s₁ * x 2 : ℝ) : ℂ) • (κ worth : B) := by
    conv_lhs => rw [hx_decomp]
    simp only [map_add, map_smul, AddSubgroup.coe_add, selfAdjoint.val_smul,
      show (κ squareUnit : B) = 1 from congrArg Subtype.val hcov.1]
    rw [← IsScalarTower.algebraMap_smul ℂ (x 0),
      ← IsScalarTower.algebraMap_smul ℂ (s₁ * x 1 + s₂ * x 2),
      ← IsScalarTower.algebraMap_smul ℂ (-s₂ * x 1 + s₁ * x 2)]
    rfl
  rw [hκ_decomp, map_add, map_add, map_smul, map_smul, map_smul, map_one,
    add_apply, add_apply, smul_apply, smul_apply, smul_apply, one_apply_eq_self, hρ_s,
    hρ_worth, smul_zero, add_zero, ← add_smul]
  congr 1
  push_cast
  ring

private def squareFaceCharacter {B : Type} [CStarAlgebra B] [PartialOrder B] [StarOrderedRing B]
    {κ : (Fin 3 → ℝ) →ₗ[ℝ] selfAdjoint B} (hcov : squareMaxOpSys.IsCStarCover B κ)
    (s₁ s₂ : ℝ) (hs : (|s₁| = 1 ∧ s₂ = 0) ∨ (s₁ = 0 ∧ |s₂| = 1)) :
    {χ : B →⋆ₐ[ℂ] ℂ // ∀ x : Fin 3 → ℝ, χ (κ x : B) = ((x 0 + s₁ * x 1 + s₂ * x 2 : ℝ) : ℂ)} := by
  let st := squareFaceEigenState hcov s₁ s₂ hs
  let ω : B →ₚ[ℂ] ℂ := st.1
  have hω1 : ω 1 = 1 := st.2.1
  let ξ₀ : ω.GNS := ω.gnsVector
  let ρ : B →⋆ₐ[ℂ] (ω.GNS →L[ℂ] ω.GNS) := ω.gnsStarAlgHom
  have hρ_eval : ∀ x : Fin 3 → ℝ,
      ρ (κ x : B) ξ₀ = ((x 0 + s₁ * x 1 + s₂ * x 2 : ℝ) : ℂ) • ξ₀ := st.2.2
  have hω_from_ρ : ∀ b : B, inner ℂ ξ₀ (ρ b ξ₀) = ω b := fun b ↦ by
    change inner ℂ ω.gnsVector (ω.gnsNonUnitalStarAlgHom b ω.gnsVector) = ω b
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_gnsVector,
      PositiveLinearMap.inner_gnsVector_coe]
  have hξ_inner : inner ℂ ξ₀ ξ₀ = 1 := by
    simpa [ρ, map_one, one_apply_eq_self, hω1] using hω_from_ρ 1
  have hω_κ : ∀ x : Fin 3 → ℝ, ω (κ x : B) = ((x 0 + s₁ * x 1 + s₂ * x 2 : ℝ) : ℂ) := fun x ↦ by
    rw [← hω_from_ρ, hρ_eval, inner_smul_right, hξ_inner, mul_one]
  let ωCLM : B →L[ℂ] ℂ := PositiveContinuousLinearMap.ofClass ω
  let M_set : Set B := {b : B | ρ b ξ₀ = ω b • ξ₀ ∧ ρ (star b) ξ₀ = star (ω b) • ξ₀}
  have hM_closed : IsClosed M_set := by
    have hc1 : Continuous fun b : B ↦ ρ b ξ₀ :=
      ω.toGNS.continuous.congr fun b ↦ by
        change ω.toGNS b = ω.gnsNonUnitalStarAlgHom b ω.gnsVector
        simp
    have hc2 : Continuous fun b : B ↦ ω b • ξ₀ := ωCLM.continuous.smul continuous_const
    exact (isClosed_eq hc1 hc2).inter
      (isClosed_eq (hc1.comp continuous_star) (continuous_star.comp ωCLM.continuous |>.smul
        continuous_const))
  have hM_mul : ∀ {a b : B}, a ∈ M_set → b ∈ M_set → a * b ∈ M_set ∧ ω (a * b) = ω a * ω b := by
    intro a b ha hb
    have h1 : ρ (a * b) ξ₀ = (ω a * ω b) • ξ₀ := by
      rw [map_mul, mul_apply_eq_comp, hb.1, map_smul, ha.1, smul_smul, mul_comm]
    have hω_ab : ω (a * b) = ω a * ω b := by
      rw [← hω_from_ρ, h1, inner_smul_right, hξ_inner, mul_one]
    have h2 : ρ (star (a * b)) ξ₀ = star (ω (a * b)) • ξ₀ := by
      rw [star_mul, map_mul, mul_apply_eq_comp]
      change ρ (star b) (ρ (star a) ξ₀) = star (ω (a * b)) • ξ₀
      rw [ha.2, map_smul, hb.2, smul_smul, hω_ab, star_mul']
    exact ⟨⟨by rwa [hω_ab], h2⟩, hω_ab⟩
  have hM_star : ∀ {b : B}, b ∈ M_set → ω (star b) = star (ω b) := fun {b} hb ↦ by
    rw [← hω_from_ρ, hb.2, inner_smul_right, hξ_inner, mul_one]
  let M_alg : StarSubalgebra ℂ B :=
    { carrier := M_set
      mul_mem' := fun ha hb ↦ (hM_mul ha hb).1
      one_mem' := ⟨by simp [hω1], by simp [hω1]⟩
      add_mem' := fun {a b} ha hb ↦
        ⟨by rw [map_add, add_apply, ha.1, hb.1, map_add, add_smul],
         by rw [star_add, map_add, add_apply, ha.2, hb.2, map_add, star_add, add_smul]⟩
      zero_mem' := ⟨by simp, by simp⟩
      algebraMap_mem' := fun c ↦ by
        have hρ_alg : ∀ d : ℂ, ρ (algebraMap ℂ B d) ξ₀ = d • ξ₀ := fun d ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one, smul_apply, one_apply_eq_self]
        have hω_alg : ∀ d : ℂ, ω (algebraMap ℂ B d) = d := fun d ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, hω1, smul_eq_mul, mul_one]
        have hstar_alg : star (algebraMap ℂ B c) = algebraMap ℂ B (star c) := by
          simp [Algebra.algebraMap_eq_smul_one]
        exact ⟨by rw [hρ_alg c, hω_alg c], by rw [hstar_alg, hρ_alg (star c), hω_alg c]⟩
      star_mem' := fun {b} hb ↦ ⟨by rw [hM_star hb]; exact hb.2, by
        rw [star_star, hM_star hb, star_star]; exact hb.1⟩ }
  have hadj_le : StarAlgebra.adjoin ℂ
      ((Subtype.val : selfAdjoint B → B) '' Set.range κ) ≤ M_alg := by
    rw [StarAlgebra.adjoin_le_iff]
    rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
    change (κ x : B) ∈ M_set
    refine ⟨by rw [hρ_eval, hω_κ], ?_⟩
    rw [(κ x).2.star_eq, hρ_eval, hω_κ, Complex.star_def, Complex.conj_ofReal]
  have hM_top : M_alg = ⊤ := by
    have hcl : (StarAlgebra.adjoin ℂ
        ((Subtype.val : selfAdjoint B → B) '' Set.range κ)).topologicalClosure ≤ M_alg :=
      closure_minimal hadj_le hM_closed
    rw [hcov.2.2] at hcl
    exact top_unique hcl
  have hall : ∀ b : B, b ∈ M_set := fun b ↦ by
    change b ∈ M_alg; rw [hM_top]; trivial
  exact ⟨{ toFun := ω
           map_one' := hω1
           map_mul' := fun a b ↦ (hM_mul (hall a) (hall b)).2
           map_zero' := map_zero ω
           map_add' := map_add ω
           commutes' := fun c ↦ by
             rw [Algebra.algebraMap_eq_smul_one, map_smul, hω1, Algebra.algebraMap_eq_smul_one,
               smul_eq_mul, mul_one]
           map_star' := fun b ↦ hM_star (hall b) }, hω_κ⟩

/-- **Section 3.6 (lines 844–846)**: `(Fin 4 → ℂ, squareMaxToFin4)` is a finite-dimensional
`C^*`-envelope of `squareMaxOpSys`. -/
theorem squareMaxOpSys_isCStarEnvelope_fin4 :
    squareMaxOpSys.IsCStarEnvelope (Fin 4 → ℂ) squareMaxToFin4 := by
  refine ⟨squareMaxOpSys_isCStarCover_fin4, fun B _ _ _ κ hcov ↦ ?_⟩
  let χ₀ := squareFaceCharacter hcov 1 0 (Or.inl ⟨by norm_num, rfl⟩)
  let χ₁ := squareFaceCharacter hcov (-1) 0 (Or.inl ⟨by norm_num, rfl⟩)
  let χ₂ := squareFaceCharacter hcov 0 1 (Or.inr ⟨rfl, by norm_num⟩)
  let χ₃ := squareFaceCharacter hcov 0 (-1) (Or.inr ⟨rfl, by norm_num⟩)
  let π : B →⋆ₐ[ℂ] (Fin 4 → ℂ) :=
    { toFun := fun b ↦ ![χ₀.1 b, χ₁.1 b, χ₂.1 b, χ₃.1 b]
      map_one' := by ext j; fin_cases j <;> simp
      map_mul' := fun a b ↦ by ext j; fin_cases j <;> simp
      map_zero' := by ext j; fin_cases j <;> simp
      map_add' := fun a b ↦ by ext j; fin_cases j <;> simp
      commutes' := fun c ↦ by ext j; fin_cases j <;> simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun b ↦ by ext j; fin_cases j <;> simp [map_star] }
  have hπ_intertwine : ∀ x : Fin 3 → ℝ, π (κ x : B) = (squareMaxToFin4 x : Fin 4 → ℂ) := fun x ↦ by
    ext j
    fin_cases j
    · simpa [π, squareMaxToFin4] using χ₀.2 x
    · simpa [π, squareMaxToFin4, sub_eq_add_neg] using χ₁.2 x
    · simpa [π, squareMaxToFin4] using χ₂.2 x
    · simpa [π, squareMaxToFin4, sub_eq_add_neg] using χ₃.2 x
  have hπ_surj : Function.Surjective π := by
    let R : StarSubalgebra ℂ (Fin 4 → ℂ) := StarAlgHom.range π
    have hadj : StarAlgebra.adjoin ℂ ((Subtype.val : selfAdjoint (Fin 4 → ℂ) → (Fin 4 → ℂ)) ''
        Set.range squareMaxToFin4) ≤ R := by
      rw [StarAlgebra.adjoin_le_iff]
      rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨(κ x : B), hπ_intertwine x⟩
    rw [starAlgebra_adjoin_squareMaxToFin4_eq_top] at hadj
    intro f
    have hf : f ∈ R := hadj trivial
    exact hf
  exact ⟨π, hπ_surj, hπ_intertwine⟩

end FiniteDimCStarEnvelopeOfSquareMax

end Papers.arxiv_2608_16395
