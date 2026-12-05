module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Jesús Bermejo Valdés, "Complex
   slices, inverses, and deformations of a three-dimensional real algebra", arXiv:2610.12483,
   https://arxiv.org/abs/2610.12483. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.NonAssociative.Jordan.SpinFactor
public import Mathlib.Algebra.DualNumber
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Papers.arxiv_2610_12483.Defs

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Exceptional Parameters, Quadratic Sections, and Spin Factor of `𝒜_t`

Formalizes Proposition 9.2 and Table 2 of
Section 9 (`\section{A nontrivial family of deformations}`) of `arXiv:2610.12483`:

- Classification of two-dimensional unital subalgebras of `AlgAt ℝ t` for `t ≠ 0`
  (`algAtSliceI`, `algAtSliceJ`, `algAtSliceK`, `algAt_two_dim_unital_subalgebras`).
- Explicit `ℝ`-algebra isomorphisms `algAtSliceI t ≃ₙₐ[ℝ] ℂ`, `algAtSliceJ t ≃ₙₐ[ℝ] ℂ`, the
  polynomial quotient presentation `algAtSliceK t ≃ₙₐ[ℝ] ℝ[X] / (X^2 - t X + 2)`, and the
  three regime classifications `ℂ` (`t^2 < 8`), `DualNumber ℝ` (`t^2 = 8`), and `ℝ × ℝ`
  (`t^2 > 8`).
- Complex planes in `AlgAt ℝ 0` (`algAt_zero_plane_equiv_complex`) and identification of
  `AlgAt ℝ 0` with the classical Jordan spin factor of `-⟨·, ·⟩` on `ℝ^2`
  (`algAtZeroEquivSpinFactor`).
- Classification and distinctness of one-dimensional real subalgebras across `t^2 < 8`,
  `t^2 = 8`, and `t^2 > 8` (`algAt_one_dim_subalgebras`, `algAt_one_dim_subalgebras_distinct`).
- Commutator bracket formula `[x, y]_t = t (x_j y_i - x_i y_j) k` and commutator Lie algebra
  isomorphism across all `t ≠ 0` (`algAt_commutator_bracket`, `algAtCommutatorEquiv`,
  `algAtCommutatorEquiv_map_bracket`).

## Source correspondence

- `three_dimensional_lie_admissible_algebra.tex`
  (`arXiv:2610.12483`):
  - ,  — `algAtSliceI`, `algAtSliceJ`,
    `algAtSliceK`, `algAt_two_dim_unital_subalgebras`, `algAtSliceI_equiv_complex`,
    `algAtSliceJ_equiv_complex`, `algAtSliceK_equiv_quot`, `algAtSliceK_equiv_complex`,
    `algAtSliceK_equiv_dualNumber`, `algAtSliceK_equiv_prod`,
    `algAt_zero_plane_equiv_complex`, `algAtZeroEquivSpinFactor`,
    `algAt_one_dim_subalgebras`, `algAt_one_dim_subalgebras_distinct`,
    `algAt_commutator_bracket`, `algAtCommutatorEquiv`, `algAtCommutatorEquiv_map_bracket`

## Formalization Notes

None.
-/

public section

open PaperLib
open scoped NonUnitalAlgEquiv

namespace Papers.arxiv_2610_12483

section ExceptionalSectionsAndSpinFactor

private lemma sqrt_pos_props' {u : ℝ} (hu : 0 < u) :
    (Real.sqrt u) ^ 2 = u ∧ Real.sqrt u ≠ 0 :=
  ⟨Real.sq_sqrt hu.le, Real.sqrt_ne_zero'.mpr hu⟩

/-- The two-dimensional slice `span_ℝ {1, i}` inside `AlgAt ℝ t` (Proposition 9.2). -/
def algAtSliceI (t : ℝ) : Submodule ℝ (AlgAt ℝ t) :=
  Submodule.span ℝ {(1 : AlgAt ℝ t), AlgAt.elemI}

theorem algAtSliceI_def (t : ℝ) :
    algAtSliceI t = Submodule.span ℝ {(1 : AlgAt ℝ t), AlgAt.elemI} := by
  unfold algAtSliceI; rfl

@[simp]
theorem mem_algAtSliceI_iff {t : ℝ} {x : AlgAt ℝ t} : x ∈ algAtSliceI t ↔ x.imJ = 0 := by
  rw [algAtSliceI_def, Submodule.mem_span_pair]
  exact ⟨by rintro ⟨a, b, rfl⟩; simp, fun hx ↦ ⟨x.re, x.imI, by ext <;> simp [hx]⟩⟩

instance instMulAlgAtSliceI (t : ℝ) : Mul (algAtSliceI t) where
  mul x y := ⟨x.1 * y.1, mem_algAtSliceI_iff.mpr (by
    simp [mem_algAtSliceI_iff.mp x.2, mem_algAtSliceI_iff.mp y.2])⟩

instance instNonUnitalNonAssocSemiringAlgAtSliceI (t : ℝ) :
    NonUnitalNonAssocSemiring (algAtSliceI t) where
  left_distrib x y z := Subtype.ext (mul_add x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)

/-- The two-dimensional slice `span_ℝ {1, j}` inside `AlgAt ℝ t` (Proposition 9.2). -/
def algAtSliceJ (t : ℝ) : Submodule ℝ (AlgAt ℝ t) :=
  Submodule.span ℝ {(1 : AlgAt ℝ t), AlgAt.elemJ}

theorem algAtSliceJ_def (t : ℝ) :
    algAtSliceJ t = Submodule.span ℝ {(1 : AlgAt ℝ t), AlgAt.elemJ} := by
  unfold algAtSliceJ; rfl

@[simp]
theorem mem_algAtSliceJ_iff {t : ℝ} {x : AlgAt ℝ t} : x ∈ algAtSliceJ t ↔ x.imI = 0 := by
  rw [algAtSliceJ_def, Submodule.mem_span_pair]
  exact ⟨by rintro ⟨a, c, rfl⟩; simp, fun hx ↦ ⟨x.re, x.imJ, by ext <;> simp [hx]⟩⟩

instance instMulAlgAtSliceJ (t : ℝ) : Mul (algAtSliceJ t) where
  mul x y := ⟨x.1 * y.1, mem_algAtSliceJ_iff.mpr (by
    simp [mem_algAtSliceJ_iff.mp x.2, mem_algAtSliceJ_iff.mp y.2])⟩

instance instNonUnitalNonAssocSemiringAlgAtSliceJ (t : ℝ) :
    NonUnitalNonAssocSemiring (algAtSliceJ t) where
  left_distrib x y z := Subtype.ext (mul_add x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)

/-- The two-dimensional slice `span_ℝ {1, k}` inside `AlgAt ℝ t` (Proposition 9.2). -/
def algAtSliceK (t : ℝ) : Submodule ℝ (AlgAt ℝ t) :=
  Submodule.span ℝ {(1 : AlgAt ℝ t), AlgAt.elemK}

theorem algAtSliceK_def (t : ℝ) :
    algAtSliceK t = Submodule.span ℝ {(1 : AlgAt ℝ t), AlgAt.elemK} := by
  unfold algAtSliceK; rfl

@[simp]
theorem mem_algAtSliceK_iff {t : ℝ} {x : AlgAt ℝ t} : x ∈ algAtSliceK t ↔ x.imI = x.imJ := by
  rw [algAtSliceK_def, Submodule.mem_span_pair]
  exact ⟨by rintro ⟨a, b, rfl⟩; simp, fun hx ↦ ⟨x.re, x.imI, by ext <;> simp [hx]⟩⟩

instance instOneAlgAtSliceK (t : ℝ) : One (algAtSliceK t) := ⟨⟨1, by simp⟩⟩

instance instMulAlgAtSliceK (t : ℝ) : Mul (algAtSliceK t) where
  mul x y := ⟨x.1 * y.1, mem_algAtSliceK_iff.mpr (by
    simp [mem_algAtSliceK_iff.mp x.2, mem_algAtSliceK_iff.mp y.2]; ring)⟩

instance instCommRingAlgAtSliceK (t : ℝ) : CommRing (algAtSliceK t) where
  left_distrib x y z := Subtype.ext (mul_add x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  mul_assoc x y z := by
    refine Subtype.ext ?_; change (x.1 * y.1) * z.1 = x.1 * (y.1 * z.1)
    ext <;> simp [mem_algAtSliceK_iff.mp x.2, mem_algAtSliceK_iff.mp y.2,
      mem_algAtSliceK_iff.mp z.2] <;> ring
  mul_comm x y := by
    refine Subtype.ext ?_; change x.1 * y.1 = y.1 * x.1
    ext <;> simp [mem_algAtSliceK_iff.mp x.2, mem_algAtSliceK_iff.mp y.2] <;> ring

instance instAlgebraRealAlgAtSliceK (t : ℝ) : Algebra ℝ (algAtSliceK t) :=
  Algebra.ofModule'
    (fun r x ↦ Subtype.ext (by
      change (r • (1 : AlgAt ℝ t)) * x.1 = r • x.1; rw [smul_mul_assoc, one_mul]))
    (fun r x ↦ Subtype.ext (by
      change x.1 * (r • (1 : AlgAt ℝ t)) = r • x.1; rw [mul_smul_comm, mul_one]))

private theorem algAtSliceK_one_val {t : ℝ} : ((1 : algAtSliceK t) : AlgAt ℝ t) = 1 := rfl
private theorem algAtSliceK_mul_val {t : ℝ} (x y : algAtSliceK t) : (x * y).1 = x.1 * y.1 := rfl

/-- `algAtSliceI t ≃ₙₐ[ℝ] ℂ` for every `t : ℝ` (Proposition 9.2, Table 2). -/
def algAtSliceI_equiv_complex (t : ℝ) : algAtSliceI t ≃ₙₐ[ℝ] ℂ where
  toFun x := ⟨x.1.re, x.1.imI⟩
  invFun z := ⟨⟨z.re, z.im, 0⟩, by simp⟩
  left_inv x := Subtype.ext (by ext <;> simp [mem_algAtSliceI_iff.mp x.2])
  right_inv _ := rfl
  map_mul' x y := by
    have hx := mem_algAtSliceI_iff.mp x.2; have hy := mem_algAtSliceI_iff.mp y.2
    apply Complex.ext <;> simp [show (x * y).1 = x.1 * y.1 from rfl, hx, hy]
  map_add' _ _ := rfl
  map_smul' _ _ := by apply Complex.ext <;> simp

/-- `algAtSliceJ t ≃ₙₐ[ℝ] ℂ` for every `t : ℝ` (Proposition 9.2, Table 2). -/
def algAtSliceJ_equiv_complex (t : ℝ) : algAtSliceJ t ≃ₙₐ[ℝ] ℂ where
  toFun x := ⟨x.1.re, x.1.imJ⟩
  invFun z := ⟨⟨z.re, 0, z.im⟩, by simp⟩
  left_inv x := Subtype.ext (by ext <;> simp [mem_algAtSliceJ_iff.mp x.2])
  right_inv _ := rfl
  map_mul' x y := by
    have hx := mem_algAtSliceJ_iff.mp x.2; have hy := mem_algAtSliceJ_iff.mp y.2
    apply Complex.ext <;> simp [show (x * y).1 = x.1 * y.1 from rfl, hx, hy]
  map_add' _ _ := rfl
  map_smul' _ _ := by apply Complex.ext <;> simp

open scoped Polynomial in
/-- Quotient presentation `algAtSliceK t ≃ₙₐ[ℝ] ℝ[X] / (X^2 - t X + 2)` (Proposition 9.2). -/
noncomputable def algAtSliceK_equiv_quot (t : ℝ) :
    algAtSliceK t ≃ₙₐ[ℝ]
      (ℝ[X] ⧸ Ideal.span {Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 2}) := by
  let P : ℝ[X] := Polynomial.X ^ 2 - Polynomial.C t * Polynomial.X + 2
  let I : Ideal ℝ[X] := Ideal.span {P}
  let κ : algAtSliceK t := ⟨AlgAt.elemK, by simp⟩
  have hκ_sq : Polynomial.aeval κ P = 0 := by
    simp only [P, sq, map_add, map_sub, map_mul, Polynomial.aeval_X, Polynomial.aeval_C,
      map_ofNat, Algebra.algebraMap_eq_smul_one]
    refine Subtype.ext ?_; change (κ * κ - t • 1 * κ + (2 : algAtSliceK t)).1 = 0
    ext <;> simp [κ, algAtSliceK_mul_val, algAtSliceK_one_val, ← one_add_one_eq_two]
  let invHom : (ℝ[X] ⧸ I) →+* algAtSliceK t :=
    Ideal.Quotient.lift I (Polynomial.aeval κ).toRingHom fun a ha ↦
      RingHom.mem_ker.mp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hκ_sq) ha)
  refine
    { toFun := fun x ↦
        Ideal.Quotient.mk I (Polynomial.C x.1.re + Polynomial.C x.1.imI * Polynomial.X)
      invFun := invHom
      left_inv := fun x ↦ ?_
      right_inv := fun q ↦ ?_
      map_mul' := fun x y ↦ ?_
      map_add' := fun x y ↦ by
        simp only [Submodule.coe_add, AlgAt.add_re, AlgAt.add_imI, map_add, add_mul]; abel
      map_smul' := fun r x ↦ by
        change Ideal.Quotient.mk I
            (Polynomial.C (r * x.1.re) + Polynomial.C (r * x.1.imI) * Polynomial.X) =
          Ideal.Quotient.mk I (r • (Polynomial.C x.1.re + Polynomial.C x.1.imI * Polynomial.X))
        congr 1; simp only [Polynomial.smul_eq_C_mul, Polynomial.C_mul]; ring }
  · change Polynomial.aeval κ (Polynomial.C x.1.re + Polynomial.C x.1.imI * Polynomial.X) = x
    simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
      Algebra.algebraMap_eq_smul_one]
    refine Subtype.ext ?_; ext <;> simp [κ, algAtSliceK_one_val, mem_algAtSliceK_iff.mp x.2]
  · obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective q
    have hlin : ∃ a b : ℝ, Ideal.Quotient.mk I p =
        Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * Polynomial.X) := by
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        obtain ⟨a₁, b₁, h₁⟩ := ih₁; obtain ⟨a₂, b₂, h₂⟩ := ih₂
        exact ⟨a₁ + a₂, b₁ + b₂, by
          rw [map_add, h₁, h₂, ← map_add, Polynomial.C_add, Polynomial.C_add]; ring_nf⟩
      | monomial n r =>
        induction n with
        | zero => exact ⟨r, 0, by simp⟩
        | succ n ih =>
          obtain ⟨a, b, h⟩ := ih; refine ⟨-2 * b, a + t * b, ?_⟩
          have hstep : Polynomial.monomial (n + 1) r = Polynomial.monomial n r * Polynomial.X := by
            ext k; cases k <;> simp [Polynomial.coeff_monomial]
          rw [hstep, map_mul, h, ← map_mul]; apply Ideal.Quotient.eq.mpr
          have hdiff : (Polynomial.C a + Polynomial.C b * Polynomial.X) * Polynomial.X -
              (Polynomial.C (-2 * b) + Polynomial.C (a + t * b) * Polynomial.X) =
              Polynomial.C b * P := by
            simp only [P, Polynomial.C_mul, Polynomial.C_add, Polynomial.C_neg,
              Polynomial.C_ofNat]; ring
          rw [hdiff]; exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton P))
    obtain ⟨a, b, hq⟩ := hlin; rw [hq]
    have heval : invHom (Ideal.Quotient.mk I (Polynomial.C a + Polynomial.C b * Polynomial.X)) =
        ⟨⟨a, b, b⟩, by simp⟩ := by
      change Polynomial.aeval κ (Polynomial.C a + Polynomial.C b * Polynomial.X) =
        ⟨⟨a, b, b⟩, by simp⟩
      simp only [map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Algebra.algebraMap_eq_smul_one]
      refine Subtype.ext ?_; ext <;> simp [κ, algAtSliceK_one_val]
    rw [heval]
  · have hx := mem_algAtSliceK_iff.mp x.2; have hy := mem_algAtSliceK_iff.mp y.2
    apply Ideal.Quotient.eq.mpr
    have hdiff :
        (Polynomial.C (x.1 * y.1).re + Polynomial.C (x.1 * y.1).imI * Polynomial.X) -
          (Polynomial.C x.1.re + Polynomial.C x.1.imI * Polynomial.X) *
            (Polynomial.C y.1.re + Polynomial.C y.1.imI * Polynomial.X) =
          Polynomial.C (-x.1.imI * y.1.imI) * P := by
      simp only [P, AlgAt.mul_re, AlgAt.mul_imI, hx, hy, Polynomial.C_sub, Polynomial.C_add,
        Polynomial.C_mul, Polynomial.C_neg]; ring
    change (Polynomial.C (x.1 * y.1).re + Polynomial.C (x.1 * y.1).imI * Polynomial.X) - _ ∈ I
    rw [hdiff]; exact I.mul_mem_left _ (Ideal.subset_span (Set.mem_singleton P))

/-- For `t ^ 2 < 8`, `algAtSliceK t ≃ₙₐ[ℝ] ℂ` (Proposition 9.2, Table 2). -/
noncomputable def algAtSliceK_equiv_complex {t : ℝ} (ht : t ^ 2 < 8) :
    algAtSliceK t ≃ₙₐ[ℝ] ℂ := by
  set s := Real.sqrt ((8 - t ^ 2) / 4) with hs_def
  obtain ⟨hsq, hne⟩ := sqrt_pos_props' (show 0 < (8 - t ^ 2) / 4 by linarith)
  rw [← hs_def] at hsq hne
  exact
    { toFun := fun x ↦ ⟨x.1.re + (t / 2) * x.1.imI, s * x.1.imI⟩
      invFun := fun z ↦ ⟨⟨z.re - (t / 2) * (s⁻¹ * z.im), s⁻¹ * z.im, s⁻¹ * z.im⟩, by simp⟩
      left_inv := fun x ↦ Subtype.ext (by
        ext <;> simp [mem_algAtSliceK_iff.mp x.2, ← mul_assoc, inv_mul_cancel₀ hne])
      right_inv := fun z ↦ by apply Complex.ext <;> simp [← mul_assoc, mul_inv_cancel₀ hne]
      map_mul' := fun x y ↦ by
        have hx := mem_algAtSliceK_iff.mp x.2; have hy := mem_algAtSliceK_iff.mp y.2
        apply Complex.ext
        · simp [algAtSliceK_mul_val, ← hx, ← hy]; ring_nf; rw [hsq]; ring
        · simp [algAtSliceK_mul_val, hx, hy]; ring
      map_add' := fun x y ↦ by apply Complex.ext <;> simp <;> ring
      map_smul' := fun r x ↦ by apply Complex.ext <;> simp <;> ring }

/-- For `t ^ 2 = 8`, `algAtSliceK t ≃ₙₐ[ℝ] DualNumber ℝ` (Proposition 9.2, Table 2). -/
noncomputable def algAtSliceK_equiv_dualNumber {t : ℝ} (ht : t ^ 2 = 8) :
    algAtSliceK t ≃ₙₐ[ℝ] DualNumber ℝ where
  toFun x := TrivSqZeroExt.inl (x.1.re + (t / 2) * x.1.imI) + TrivSqZeroExt.inr x.1.imI
  invFun w := ⟨⟨w.fst - (t / 2) * w.snd, w.snd, w.snd⟩, by simp⟩
  left_inv x := Subtype.ext (by ext <;> simp [mem_algAtSliceK_iff.mp x.2])
  right_inv w := by ext <;> simp
  map_mul' x y := by
    have hx := mem_algAtSliceK_iff.mp x.2; have hy := mem_algAtSliceK_iff.mp y.2
    change TrivSqZeroExt.inl ((x.1 * y.1).re + (t / 2) * (x.1 * y.1).imI) +
      TrivSqZeroExt.inr (x.1 * y.1).imI = _
    ext
    · simp [hx, hy]; ring_nf; rw [ht]; ring
    · simp [hx, hy]; ring
  map_add' x y := by ext <;> simp; ring
  map_smul' r x := by ext <;> simp; ring

/-- For `8 < t ^ 2`, `algAtSliceK t ≃ₙₐ[ℝ] ℝ × ℝ` (Proposition 9.2, Table 2). -/
noncomputable def algAtSliceK_equiv_prod {t : ℝ} (ht : 8 < t ^ 2) :
    algAtSliceK t ≃ₙₐ[ℝ] ℝ × ℝ := by
  set s := Real.sqrt ((t ^ 2 - 8) / 4) with hs_def
  obtain ⟨hsq, hne⟩ := sqrt_pos_props' (show 0 < (t ^ 2 - 8) / 4 by linarith)
  rw [← hs_def] at hsq hne
  exact
    { toFun := fun x ↦
        (x.1.re + (t / 2) * x.1.imI + s * x.1.imI, x.1.re + (t / 2) * x.1.imI - s * x.1.imI)
      invFun := fun p ↦
        ⟨⟨(p.1 + p.2) / 2 - (t / 2) * ((p.1 - p.2) / (2 * s)),
          (p.1 - p.2) / (2 * s), (p.1 - p.2) / (2 * s)⟩, by simp⟩
      left_inv := fun x ↦ Subtype.ext (by
        ext <;> simp [mem_algAtSliceK_iff.mp x.2] <;> field_simp [hne] <;> ring)
      right_inv := fun p ↦ by ext <;> simp <;> field_simp [hne] <;> ring
      map_mul' := fun x y ↦ by
        have hx := mem_algAtSliceK_iff.mp x.2; have hy := mem_algAtSliceK_iff.mp y.2
        change ((x.1 * y.1).re + (t / 2) * (x.1 * y.1).imI + s * (x.1 * y.1).imI,
          (x.1 * y.1).re + (t / 2) * (x.1 * y.1).imI - s * (x.1 * y.1).imI) = _
        ext
        · simp [← hx, ← hy]; ring_nf; rw [hsq]; ring
        · simp [← hx, ← hy]; ring_nf; rw [hsq]; ring
      map_add' x y := by ext <;> simp <;> ring
      map_smul' r x := by ext <;> simp <;> ring }

private lemma finrank_algAt_slice_eq_two {t : ℝ} (S : Submodule ℝ (AlgAt ℝ t))
    (proj : AlgAt ℝ t → ℝ × ℝ) (lift : ℝ × ℝ → AlgAt ℝ t)
    (hadd : ∀ x y : AlgAt ℝ t, proj (x + y) = proj x + proj y)
    (hsmul : ∀ (r : ℝ) (x : AlgAt ℝ t), proj (r • x) = r • proj x)
    (hlift_mem : ∀ p, lift p ∈ S)
    (hleft : ∀ x ∈ S, lift (proj x) = x) (hright : ∀ p, proj (lift p) = p) :
    Module.finrank ℝ S = 2 := by
  let e : S ≃ₗ[ℝ] ℝ × ℝ :=
    { toFun := fun x ↦ proj x.1, map_add' := fun x y ↦ hadd x.1 y.1,
      map_smul' := fun r x ↦ hsmul r x.1, invFun := fun p ↦ ⟨lift p, hlift_mem p⟩,
      left_inv := fun x ↦ Subtype.ext (hleft x.1 x.2), right_inv := hright }
  rw [e.finrank_eq, Module.finrank_prod, Module.finrank_self]

/-- Classification of two-dimensional unital subalgebras of `AlgAt ℝ t` for `t ≠ 0`
(Proposition 9.2). -/
theorem algAt_two_dim_unital_subalgebras {t : ℝ} (ht : t ≠ 0) (S : Submodule ℝ (AlgAt ℝ t)) :
    (Module.finrank ℝ S = 2 ∧ (1 : AlgAt ℝ t) ∈ S ∧ (∀ x ∈ S, ∀ y ∈ S, x * y ∈ S)) ↔
      S = algAtSliceI t ∨ S = algAtSliceJ t ∨ S = algAtSliceK t := by
  have hfinI : Module.finrank ℝ (algAtSliceI t) = 2 :=
    finrank_algAt_slice_eq_two _ (fun x ↦ (x.re, x.imI)) (fun p ↦ ⟨p.1, p.2, 0⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ by simp)
      (fun x hx ↦ by ext <;> simp [mem_algAtSliceI_iff.mp hx]) (fun _ ↦ rfl)
  have hfinJ : Module.finrank ℝ (algAtSliceJ t) = 2 :=
    finrank_algAt_slice_eq_two _ (fun x ↦ (x.re, x.imJ)) (fun p ↦ ⟨p.1, 0, p.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ by simp)
      (fun x hx ↦ by ext <;> simp [mem_algAtSliceJ_iff.mp hx]) (fun _ ↦ rfl)
  have hfinK : Module.finrank ℝ (algAtSliceK t) = 2 :=
    finrank_algAt_slice_eq_two _ (fun x ↦ (x.re, x.imI)) (fun p ↦ ⟨p.1, p.2, p.2⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ by simp)
      (fun x hx ↦ by ext <;> simp [mem_algAtSliceK_iff.mp hx]) (fun _ ↦ rfl)
  have hfd : FiniteDimensional ℝ (AlgAt ℝ t) := Module.Finite.of_basis (AlgAt.basis ℝ t)
  constructor
  · rintro ⟨hdim, h1, hmul⟩
    have hex : ∃ v ∈ S, v.imI ≠ 0 ∨ v.imJ ≠ 0 := by
      by_contra hall; push Not at hall
      have hle : S ≤ Submodule.span ℝ {(1 : AlgAt ℝ t)} := fun v hv ↦
        Submodule.mem_span_singleton.mpr ⟨v.re, by ext <;> simp [(hall v hv).1, (hall v hv).2]⟩
      have hle1 : Module.finrank ℝ S ≤ 1 :=
        (Submodule.finrank_mono hle).trans
          ((finrank_span_le_card ({(1 : AlgAt ℝ t)} : Set (AlgAt ℝ t))).trans (by simp))
      omega
    obtain ⟨v, hvS, hv_ne⟩ := hex
    set w : AlgAt ℝ t := v - v.re • (1 : AlgAt ℝ t)
    have hwS : w ∈ S := S.sub_mem hvS (S.smul_mem v.re h1)
    have hw_re : w.re = 0 := by simp [w]
    have hw_ne : w.imI ≠ 0 ∨ w.imJ ≠ 0 := by simpa [w] using hv_ne
    have hli : LinearIndependent ℝ ![(1 : AlgAt ℝ t), w] := by
      rw [Fintype.linearIndependent_iff]; intro c hc
      have hre : c 0 = 0 := by
        have h := congrArg AlgAt.re hc
        simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, AlgAt.add_re,
          AlgAt.smul_re, AlgAt.one_re, hw_re, AlgAt.zero_re, smul_eq_mul, mul_one, mul_zero,
          add_zero] at h
        exact h
      have hc1 : c 1 = 0 := by
        rcases hw_ne with hi | hj
        · have h := congrArg AlgAt.imI hc; simp [hre] at h; exact h.resolve_right hi
        · have h := congrArg AlgAt.imJ hc; simp [hre] at h; exact h.resolve_right hj
      intro i; fin_cases i <;> assumption
    have hspan_eq : Submodule.span ℝ {(1 : AlgAt ℝ t), w} = S := by
      apply Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.pair_subset h1 hwS))
      have hr : Set.range ![(1 : AlgAt ℝ t), w] = {(1 : AlgAt ℝ t), w} := by ext x; simp [or_comm]
      rw [← hr, finrank_span_eq_card hli, Fintype.card_fin, hdim]
    obtain ⟨p, q, hpq⟩ := Submodule.mem_span_pair.mp (hspan_eq ▸ hmul w hwS w hwS)
    have hi : q * w.imI = t * w.imI * w.imJ := by
      have h := congrArg AlgAt.imI hpq
      simp only [AlgAt.add_imI, AlgAt.smul_imI, AlgAt.one_imI, AlgAt.mul_imI, hw_re,
        smul_eq_mul, mul_zero, zero_mul, zero_add, add_zero] at h; linarith
    have hj : q * w.imJ = t * w.imI * w.imJ := by
      have h := congrArg AlgAt.imJ hpq
      simp only [AlgAt.add_imJ, AlgAt.smul_imJ, AlgAt.one_imJ, AlgAt.mul_imJ, hw_re,
        smul_eq_mul, mul_zero, zero_mul, zero_add, add_zero] at h; linarith
    rcases mul_eq_zero.mp (show q * (w.imI - w.imJ) = 0 by linear_combination hi - hj) with
      hq0 | hij
    · rw [hq0, zero_mul] at hi
      rcases mul_eq_zero.mp hi.symm with hti | hwJ
      · have hwI : w.imI = 0 := (mul_eq_zero.mp hti).resolve_left ht
        right; left; rw [← hspan_eq]
        exact Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.pair_subset (by simp) (mem_algAtSliceJ_iff.mpr hwI)))
          (by rw [hspan_eq, hdim, hfinJ])
      · left; rw [← hspan_eq]
        exact Submodule.eq_of_le_of_finrank_eq
          (Submodule.span_le.mpr (Set.pair_subset (by simp) (mem_algAtSliceI_iff.mpr hwJ)))
          (by rw [hspan_eq, hdim, hfinI])
    · right; right; rw [← hspan_eq]
      exact Submodule.eq_of_le_of_finrank_eq
        (Submodule.span_le.mpr
          (Set.pair_subset (by simp) (mem_algAtSliceK_iff.mpr (sub_eq_zero.mp hij))))
        (by rw [hspan_eq, hdim, hfinK])
  · rintro (rfl | rfl | rfl)
    · exact ⟨hfinI, by simp, fun x hx y hy ↦ by
        simp only [mem_algAtSliceI_iff] at hx hy ⊢; simp [hx, hy]⟩
    · exact ⟨hfinJ, by simp, fun x hx y hy ↦ by
        simp only [mem_algAtSliceJ_iff] at hx hy ⊢; simp [hx, hy]⟩
    · exact ⟨hfinK, by simp, fun x hx y hy ↦ by
        simp only [mem_algAtSliceK_iff] at hx hy ⊢; simp [hx, hy]; ring⟩

/-- Every plane `span_ℝ {1, b i + c j}` in `AlgAt ℝ 0` is closed under multiplication
(Proposition 9.2). -/
theorem algAt_zero_plane_mul_mem (b c : ℝ) :
    ∀ x ∈ Submodule.span ℝ {(1 : AlgAt ℝ 0), b • AlgAt.elemI + c • AlgAt.elemJ},
      ∀ y ∈ Submodule.span ℝ {(1 : AlgAt ℝ 0), b • AlgAt.elemI + c • AlgAt.elemJ},
        x * y ∈ Submodule.span ℝ {(1 : AlgAt ℝ 0), b • AlgAt.elemI + c • AlgAt.elemJ} := by
  intro x hx y hy
  rw [Submodule.mem_span_pair] at hx hy ⊢
  obtain ⟨a₁, s₁, rfl⟩ := hx; obtain ⟨a₂, s₂, rfl⟩ := hy
  refine ⟨a₁ * a₂ - s₁ * s₂ * (b ^ 2 + c ^ 2), a₁ * s₂ + a₂ * s₁, ?_⟩
  ext <;> simp <;> ring

instance instMulAlgAtZeroPlane (b c : ℝ) :
    Mul (Submodule.span ℝ {(1 : AlgAt ℝ 0), b • AlgAt.elemI + c • AlgAt.elemJ}) where
  mul x y := ⟨x.1 * y.1, algAt_zero_plane_mul_mem b c x.1 x.2 y.1 y.2⟩

instance instNonUnitalNonAssocSemiringAlgAtZeroPlane (b c : ℝ) :
    NonUnitalNonAssocSemiring
      (Submodule.span ℝ {(1 : AlgAt ℝ 0), b • AlgAt.elemI + c • AlgAt.elemJ}) where
  left_distrib x y z := Subtype.ext (mul_add x.1 y.1 z.1)
  right_distrib x y z := Subtype.ext (add_mul x.1 y.1 z.1)
  zero_mul x := Subtype.ext (zero_mul x.1)
  mul_zero x := Subtype.ext (mul_zero x.1)

private theorem algAtZeroPlane_mul_val {b c : ℝ}
    (x y : Submodule.span ℝ {(1 : AlgAt ℝ 0), b • AlgAt.elemI + c • AlgAt.elemJ}) :
    (x * y).1 = x.1 * y.1 := rfl

/-- Every plane `span_ℝ {1, b i + c j}` with `(b, c) ≠ (0, 0)` in `AlgAt ℝ 0` is isomorphic to `ℂ`
(Proposition 9.2). -/
noncomputable def algAt_zero_plane_equiv_complex (b c : ℝ) (hbc : b ≠ 0 ∨ c ≠ 0) :
    Submodule.span ℝ {(1 : AlgAt ℝ 0), b • AlgAt.elemI + c • AlgAt.elemJ} ≃ₙₐ[ℝ] ℂ := by
  have hpos : 0 < b ^ 2 + c ^ 2 := by
    rcases hbc with hb | hc
    · nlinarith [sq_pos_of_ne_zero hb, sq_nonneg c]
    · nlinarith [sq_nonneg b, sq_pos_of_ne_zero hc]
  have hne_bc : b ^ 2 + c ^ 2 ≠ 0 := hpos.ne'
  obtain ⟨hsq, hne⟩ := sqrt_pos_props' hpos
  set r := Real.sqrt (b ^ 2 + c ^ 2)
  exact
    { toFun := fun x ↦ ⟨x.1.re, r * ((b * x.1.imI + c * x.1.imJ) / (b ^ 2 + c ^ 2))⟩
      invFun := fun z ↦
        ⟨z.re • (1 : AlgAt ℝ 0) + (z.im / r) • (b • AlgAt.elemI + c • AlgAt.elemJ),
          Submodule.mem_span_pair.mpr ⟨z.re, z.im / r, rfl⟩⟩
      left_inv := fun x ↦ by
        obtain ⟨a, s, hs⟩ := Submodule.mem_span_pair.mp x.2
        have hre : x.1.re = a := by have h := congrArg AlgAt.re hs; simp at h; exact h.symm
        have himI : x.1.imI = s * b := by
          have h := congrArg AlgAt.imI hs; simp at h; linear_combination -h
        have himJ : x.1.imJ = s * c := by
          have h := congrArg AlgAt.imJ hs; simp at h; linear_combination -h
        have hs_eq : (b * x.1.imI + c * x.1.imJ) / (b ^ 2 + c ^ 2) = s := by
          rw [himI, himJ]; field_simp [hne_bc]
        refine Subtype.ext ?_; dsimp only; rw [hre, hs_eq]; field_simp [hne]; exact hs
      right_inv := fun z ↦ by apply Complex.ext <;> simp; field_simp [hne, hne_bc]
      map_mul' := fun x y ↦ by
        obtain ⟨a₁, s₁, hs₁⟩ := Submodule.mem_span_pair.mp x.2
        obtain ⟨a₂, s₂, hs₂⟩ := Submodule.mem_span_pair.mp y.2
        apply Complex.ext
        · simp only [algAtZeroPlane_mul_val, Complex.mul_re, ← hs₁, ← hs₂, AlgAt.mul_re,
            AlgAt.add_re, AlgAt.smul_re, AlgAt.one_re, AlgAt.elemI_re, AlgAt.elemJ_re,
            AlgAt.add_imI, AlgAt.smul_imI, AlgAt.one_imI, AlgAt.elemI_imI, AlgAt.elemJ_imI,
            AlgAt.add_imJ, AlgAt.smul_imJ, AlgAt.one_imJ, AlgAt.elemI_imJ, AlgAt.elemJ_imJ,
            smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
          have h1 : (b * (s₁ * b) + c * (s₁ * c)) / (b ^ 2 + c ^ 2) = s₁ := by field_simp [hne_bc]
          have h2 : (b * (s₂ * b) + c * (s₂ * c)) / (b ^ 2 + c ^ 2) = s₂ := by field_simp [hne_bc]
          rw [h1, h2]; field_simp [hne]; rw [hsq]; ring
        · simp [algAtZeroPlane_mul_val, ← hs₁, ← hs₂]; field_simp [hne_bc]
      map_add' := fun x y ↦ by apply Complex.ext <;> simp; ring
      map_smul' := fun s x ↦ by apply Complex.ext <;> simp; ring }

/-- `AlgAt ℝ 0` is isomorphic to the Jordan spin factor of `-⟨·, ·⟩` on `ℝ^2`
(Proposition 9.2). -/
def algAtZeroEquivSpinFactor :
    AlgAt ℝ 0 ≃ₙₐ[ℝ] CommJordan.SpinFactor (-CommJordan.dotBilin ℝ) where
  toFun x := ⟨x.re, (x.imI, x.imJ)⟩
  invFun y := ⟨y.scalar, y.vec.1, y.vec.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' x y := by
    refine CommJordan.SpinFactor.ext ?_ ?_
    · simp; ring
    · ext <;> simp <;> ring
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem algAtZeroEquivSpinFactor_apply (x : AlgAt ℝ 0) :
    algAtZeroEquivSpinFactor x = ⟨x.re, (x.imI, x.imJ)⟩ := by
  unfold algAtZeroEquivSpinFactor; rfl

@[simp]
theorem algAtZeroEquivSpinFactor_symm_apply
    (y : CommJordan.SpinFactor (-CommJordan.dotBilin ℝ)) :
    algAtZeroEquivSpinFactor.symm y = ⟨y.scalar, y.vec.1, y.vec.2⟩ := by
  unfold algAtZeroEquivSpinFactor; rfl

/-- Classification of one-dimensional real subalgebras `L ≠ span_ℝ {1}` of `AlgAt ℝ t` across the
regimes `t ^ 2 < 8`, `t ^ 2 = 8`, and `8 < t ^ 2` (Proposition 9.2). -/
theorem algAt_one_dim_subalgebras (t : ℝ) (L : Submodule ℝ (AlgAt ℝ t)) :
    (Module.finrank ℝ L = 1 ∧ (∀ x ∈ L, ∀ y ∈ L, x * y ∈ L) ∧
      L ≠ Submodule.span ℝ {(1 : AlgAt ℝ t)}) ↔
      if t ^ 2 < 8 then False
      else if t ^ 2 = 8 then
        L = Submodule.span ℝ {AlgAt.elemK - (t / 2 : ℝ) • 1}
      else
        L = Submodule.span ℝ
          {(1 / 2 : ℝ) • 1 + (Real.sqrt (t ^ 2 - 8))⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1)} ∨
        L = Submodule.span ℝ
          {(1 / 2 : ℝ) • 1 - (Real.sqrt (t ^ 2 - 8))⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1)} := by
  have hfd : FiniteDimensional ℝ (AlgAt ℝ t) := Module.Finite.of_basis (AlgAt.basis ℝ t)
  constructor
  · rintro ⟨hdim, hmul, hne1⟩
    obtain ⟨v, hv0, hvspan⟩ := finrank_eq_one_iff'.mp hdim
    set x : AlgAt ℝ t := v.1
    have hx0 : x ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
    have hxspan : Submodule.span ℝ {x} = L := by
      refine le_antisymm (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr v.2)) fun y hy ↦ ?_
      obtain ⟨c, hc⟩ := hvspan ⟨y, hy⟩
      exact Submodule.mem_span_singleton.mpr ⟨c, congrArg Subtype.val hc⟩
    have hnot1 : x.imI ≠ 0 ∨ x.imJ ≠ 0 := by
      by_contra hall; push Not at hall
      apply hne1; rw [← hxspan]
      have hx1 : x = x.re • (1 : AlgAt ℝ t) := by ext <;> simp [hall.1, hall.2]
      have hre0 : x.re ≠ 0 := fun h0 ↦ hx0 (by rw [hx1, h0, zero_smul])
      rw [hx1, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hre0)]
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp (hxspan ▸ hmul x v.2 x v.2)
    have hre : x.re ^ 2 - x.imI ^ 2 - x.imJ ^ 2 = r * x.re := by
      have h := congrArg AlgAt.re hr; simp at h; linarith
    have himI : 2 * x.re * x.imI + t * x.imI * x.imJ = r * x.imI := by
      have h := congrArg AlgAt.imI hr; simp at h; linarith
    have himJ : 2 * x.re * x.imJ + t * x.imI * x.imJ = r * x.imJ := by
      have h := congrArg AlgAt.imJ hr; simp at h; linarith
    rcases mul_eq_zero.mp (show (2 * x.re - r) * (x.imI - x.imJ) = 0 by
      linear_combination himI - himJ) with hr2a | hij
    · have hr_eq : r = 2 * x.re := by linarith
      have hsum0 : x.re ^ 2 + x.imI ^ 2 + x.imJ ^ 2 = 0 := by rw [hr_eq] at hre; linarith
      exact False.elim (hx0 (AlgAt.ext
        (by dsimp; nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ])
        (by dsimp; nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ])
        (by dsimp; nlinarith [sq_nonneg x.re, sq_nonneg x.imI, sq_nonneg x.imJ])))
    · have hij' : x.imI = x.imJ := sub_eq_zero.mp hij
      have hb0 : x.imI ≠ 0 := by
        rcases hnot1 with h | h
        · exact h
        · rwa [hij']
      have hr_eq : r = 2 * x.re + t * x.imI := by
        have h : (2 * x.re + t * x.imI - r) * x.imI = 0 := by
          linear_combination himI + t * x.imI * hij
        linarith [(mul_eq_zero.mp h).resolve_right hb0]
      have hquad : (2 * x.re + t * x.imI) ^ 2 = (t ^ 2 - 8) * x.imI ^ 2 := by
        rw [hr_eq] at hre; linear_combination -4 * hre + 4 * (x.imI + x.imJ) * hij
      split_ifs with ht8 hteq
      · have hpos := mul_pos (sub_pos.mpr ht8) (sq_pos_of_ne_zero hb0)
        nlinarith [sq_nonneg (2 * x.re + t * x.imI)]
      · have ha : x.re = -(t / 2) * x.imI := by
          have hlin : 2 * x.re + t * x.imI = 0 :=
            sq_eq_zero_iff.mp (by rw [hquad, hteq]; ring : (2 * x.re + t * x.imI) ^ 2 = 0)
          linarith
        have hx_eq : x = x.imI • (AlgAt.elemK - (t / 2 : ℝ) • 1) := by
          ext <;> simp [ha, hij']; ring
        rw [← hxspan, hx_eq, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hb0)]
      · obtain ⟨hsq, hne⟩ :=
          sqrt_pos_props' (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp ht8) (Ne.symm hteq)))
        set s := Real.sqrt (t ^ 2 - 8)
        have hfac : (2 * x.re + t * x.imI - s * x.imI) *
            (2 * x.re + t * x.imI + s * x.imI) = 0 := by linear_combination hquad - x.imI ^ 2 * hsq
        rcases mul_eq_zero.mp hfac with hplus | hminus
        · left
          have hx_eq : x = (x.imI * s) •
              ((1 / 2 : ℝ) • 1 + s⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1)) := by
            ext
            · simp; field_simp [hne]; linarith
            · simp; field_simp [hne]
            · simp [hij']; field_simp [hne]
          rw [← hxspan, hx_eq,
            Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (mul_ne_zero hb0 hne))]
        · right
          have hx_eq : x = (-x.imI * s) •
              ((1 / 2 : ℝ) • 1 - s⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1)) := by
            ext
            · simp; field_simp [hne]; linarith
            · simp; field_simp [hne]
            · simp [hij']; field_simp [hne]
          rw [← hxspan, hx_eq,
            Submodule.span_singleton_smul_eq (IsUnit.mk0 _ (mul_ne_zero (neg_ne_zero.mpr hb0) hne))]
  · split_ifs with ht8 hteq
    · rintro ⟨⟩
    · rintro rfl
      set n : AlgAt ℝ t := AlgAt.elemK - (t / 2 : ℝ) • 1
      have hn0 : n ≠ 0 := fun h ↦ by simpa [n] using congrArg AlgAt.imI h
      have hnn : n * n = 0 := by
        ext
        · simp [n]; linear_combination hteq / 4
        · simp [n]; ring
        · simp [n]; ring
      refine ⟨finrank_span_singleton hn0, fun x hx y hy ↦ ?_, fun h ↦ ?_⟩
      · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
        rw [smul_mul_assoc, mul_smul_comm, hnn, smul_zero, smul_zero]; exact Submodule.zero_mem _
      · obtain ⟨_, ha⟩ := Submodule.mem_span_singleton.mp
          (h ▸ Submodule.subset_span (Set.mem_singleton n))
        simpa [n] using congrArg AlgAt.imI ha
    · obtain ⟨hsq, hne⟩ :=
        sqrt_pos_props' (sub_pos.mpr (lt_of_le_of_ne (not_lt.mp ht8) (Ne.symm hteq)))
      set s := Real.sqrt (t ^ 2 - 8)
      have hIdem : ∀ ε : ℝ, ε ^ 2 = 1 →
          let e : AlgAt ℝ t := (1 / 2 : ℝ) • 1 + (ε * s⁻¹) • (AlgAt.elemK - (t / 2 : ℝ) • 1)
          Module.finrank ℝ (Submodule.span ℝ {e}) = 1 ∧
            (∀ x ∈ Submodule.span ℝ {e}, ∀ y ∈ Submodule.span ℝ {e}, x * y ∈ Submodule.span ℝ {e}) ∧
            Submodule.span ℝ {e} ≠ Submodule.span ℝ {(1 : AlgAt ℝ t)} := by
        intro ε hε e
        have he0 : e ≠ 0 := fun h ↦ by
          have hi := congrArg AlgAt.imI h
          simp only [AlgAt.add_imI, AlgAt.smul_imI, AlgAt.one_imI, AlgAt.sub_imI, AlgAt.elemK_imI,
            AlgAt.zero_imI, smul_eq_mul, mul_zero, sub_zero, mul_one, zero_add, e] at hi
          rcases mul_eq_zero.mp hi with h0 | h0
          · rw [h0] at hε; norm_num at hε
          · exact inv_ne_zero hne h0
        have hee : e * e = e := by
          ext
          · simp [e]; field_simp [hne]; linear_combination -hsq + (t ^ 2 - 8) * hε
          · simp [e]; ring
          · simp [e]; ring
        refine ⟨finrank_span_singleton he0, fun x hx y hy ↦ ?_, fun h ↦ ?_⟩
        · obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
          obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hy
          rw [smul_mul_assoc, mul_smul_comm, hee, smul_smul]
          exact Submodule.mem_span_singleton.mpr ⟨a * b, rfl⟩
        · obtain ⟨_, ha⟩ := Submodule.mem_span_singleton.mp
            (h ▸ Submodule.subset_span (Set.mem_singleton e))
          have hi := congrArg AlgAt.imI ha
          simp only [AlgAt.add_imI, AlgAt.smul_imI, AlgAt.one_imI, AlgAt.sub_imI, AlgAt.elemK_imI,
            smul_eq_mul, mul_zero, sub_zero, mul_one, zero_add, e] at hi
          rcases mul_eq_zero.mp hi.symm with hε0 | hs0
          · rw [hε0] at hε; norm_num at hε
          · exact inv_ne_zero hne hs0
      rintro (rfl | rfl)
      · have heq : (1 / 2 : ℝ) • (1 : AlgAt ℝ t) +
            ((1 : ℝ) * s⁻¹) • (AlgAt.elemK - (t / 2 : ℝ) • 1) =
            (1 / 2 : ℝ) • 1 + s⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1) := by simp
        rw [← heq]; exact hIdem 1 (by norm_num)
      · have heq : (1 / 2 : ℝ) • (1 : AlgAt ℝ t) +
            ((-1 : ℝ) * s⁻¹) • (AlgAt.elemK - (t / 2 : ℝ) • 1) =
            (1 / 2 : ℝ) • 1 - s⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1) := by
          ext <;> simp [sub_eq_add_neg]
        rw [← heq]; exact hIdem (-1) (by norm_num)

/-- For `8 < t ^ 2`, the two non-scalar one-dimensional subalgebras of `AlgAt ℝ t` are distinct
(Proposition 9.2). -/
theorem algAt_one_dim_subalgebras_distinct {t : ℝ} (ht : 8 < t ^ 2) :
    Submodule.span ℝ
      {(1 / 2 : ℝ) • (1 : AlgAt ℝ t) +
        (Real.sqrt (t ^ 2 - 8))⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1)} ≠
    Submodule.span ℝ
      {(1 / 2 : ℝ) • (1 : AlgAt ℝ t) -
        (Real.sqrt (t ^ 2 - 8))⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1)} := by
  have hne : Real.sqrt (t ^ 2 - 8) ≠ 0 := Real.sqrt_ne_zero'.mpr (sub_pos.mpr ht)
  intro h
  have hmem : (1 / 2 : ℝ) • (1 : AlgAt ℝ t) +
      (Real.sqrt (t ^ 2 - 8))⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1) ∈
      Submodule.span ℝ
        {(1 / 2 : ℝ) • (1 : AlgAt ℝ t) -
          (Real.sqrt (t ^ 2 - 8))⁻¹ • (AlgAt.elemK - (t / 2 : ℝ) • 1)} :=
    h ▸ Submodule.subset_span (Set.mem_singleton _)
  obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp hmem
  have hi := congrArg AlgAt.imI hr
  simp only [AlgAt.smul_imI, AlgAt.sub_imI, AlgAt.add_imI, AlgAt.one_imI, AlgAt.elemK_imI,
    smul_eq_mul, mul_zero, sub_zero, mul_one, zero_add] at hi
  have hr1 : r = -1 := by apply mul_right_cancel₀ (inv_ne_zero hne); linear_combination -hi
  have hre := congrArg AlgAt.re hr; simp [hr1] at hre; linarith

/-- Commutator bracket formula `[x, y]_t = t (x_j y_i - x_i y_j) k` in `AlgAt ℝ t`
(Table 2 discussion). -/
theorem algAt_commutator_bracket (t : ℝ) (x y : AlgAt ℝ t) :
    x * y - y * x = (t * (x.imJ * y.imI - x.imI * y.imJ)) • AlgAt.elemK := by
  ext <;> simp <;> ring

/-- Explicit linear equivalence `AlgAt ℝ s ≃ₗ[ℝ] AlgAt ℝ t` (`s, t ≠ 0`) sending
`⟨a, b, c⟩ ↦ ⟨a, b, b + (s / t) * (c - b)⟩` and preserving commutator brackets (Table 2). -/
noncomputable def algAtCommutatorEquiv {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) :
    AlgAt ℝ s ≃ₗ[ℝ] AlgAt ℝ t where
  toFun x := ⟨x.re, x.imI, x.imI + (s / t) * (x.imJ - x.imI)⟩
  invFun y := ⟨y.re, y.imI, y.imI + (t / s) * (y.imJ - y.imI)⟩
  left_inv _ := by ext <;> simp; field_simp [hs, ht]; ring
  right_inv _ := by ext <;> simp; field_simp [hs, ht]; ring
  map_add' _ _ := by ext <;> simp; ring
  map_smul' _ _ := by ext <;> simp; ring

@[simp]
theorem algAtCommutatorEquiv_apply {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (x : AlgAt ℝ s) :
    algAtCommutatorEquiv hs ht x = ⟨x.re, x.imI, x.imI + (s / t) * (x.imJ - x.imI)⟩ := by
  unfold algAtCommutatorEquiv; rfl

@[simp]
theorem algAtCommutatorEquiv_symm_apply {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (y : AlgAt ℝ t) :
    (algAtCommutatorEquiv hs ht).symm y = ⟨y.re, y.imI, y.imI + (t / s) * (y.imJ - y.imI)⟩ := by
  unfold algAtCommutatorEquiv; rfl

theorem algAtCommutatorEquiv_map_bracket {s t : ℝ} (hs : s ≠ 0) (ht : t ≠ 0) (x y : AlgAt ℝ s) :
    algAtCommutatorEquiv hs ht (x * y - y * x) =
      algAtCommutatorEquiv hs ht x * algAtCommutatorEquiv hs ht y -
        algAtCommutatorEquiv hs ht y * algAtCommutatorEquiv hs ht x := by
  rw [algAt_commutator_bracket s x y, algAt_commutator_bracket t]
  ext <;> simp <;> field_simp [ht] <;> ring

end ExceptionalSectionsAndSpinFactor

end Papers.arxiv_2610_12483
