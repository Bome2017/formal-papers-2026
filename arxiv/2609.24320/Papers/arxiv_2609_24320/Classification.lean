module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leonid A. Kurdachenko, Oleksandr O. Pypka,
   Mykola M. Semko, "Automorphism Groups of Three-Dimensional Leibniz Algebras: A Complete
   Description", arXiv:2609.24320, https://arxiv.org/abs/2609.24320. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_24320.Models
public import Mathlib.Algebra.Polynomial.Degree.Lemmas
public import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.CharP.Two
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-!
# Classification of Three-Dimensional Non-Lie Left Leibniz Algebras over Arbitrary Fields

This module proves that every three-dimensional non-Lie left Leibniz algebra `L` over an
arbitrary field `F` (`Module.finrank F L = 3` and `∃ x : L, ⁅x, x⁆ ≠ 0`) is isomorphic to
one of the sixteen canonical models `L₁` through `L₁₆(β, γ)` in Table 1
of `arXiv:2609.24320`, with exact parameter and characteristic restrictions.

## Main declarations

- `SixteenTypeClassification`: disjunction asserting that a left Leibniz `F`-algebra `L` is
  isomorphic (`LeibnizEquiv F L M`) to one of the sixteen canonical models `L1`–`L16(β, γ)`.
- `exists_leibnizEquiv_sixteenTypes`: complete sixteen-type classification theorem for any
  three-dimensional non-Lie left Leibniz algebra over an arbitrary field `F`.

## Source correspondence

- `automorphism_groups_3d_leibniz.tex`, Section 2 and
  : `SixteenTypeClassification`, `exists_leibnizEquiv_sixteenTypes`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_24320

universe u v

section Helpers

variable {F : Type u} [Field F]

/-- A monic quadratic polynomial `X^2 + p X + q` over a field `F` with no root in `F` is
irreducible. -/
theorem irreducible_quadratic_of_no_root {p q : F}
    (hroot : ∀ x : F, x ^ 2 + p * x + q ≠ 0) :
    Irreducible (Polynomial.X ^ 2 + Polynomial.C p * Polynomial.X + Polynomial.C q) := by
  open Polynomial in
  set P : Polynomial F := X ^ 2 + C p * X + C q
  have hlt : (-(C p * X + C q)).degree < (X ^ 2 : Polynomial F).degree := by
    rw [degree_neg]
    have h1 : (C p).degree + 1 ≤ 0 + (1 : WithBot ℕ) :=
      add_le_add_left degree_C_le (1 : WithBot ℕ)
    calc (C p * X + C q).degree ≤ max (C p * X).degree (C q).degree := degree_add_le _ _
      _ ≤ max ((C p).degree + X.degree) 0 := max_le_max (degree_mul_le _ _) degree_C_le
      _ ≤ max (0 + (1 : WithBot ℕ)) 0 := by rw [degree_X]; exact max_le_max h1 le_rfl
      _ < (2 : WithBot ℕ) := by decide
      _ = (X ^ 2 : Polynomial F).degree := by simp
  have hsub : P = X ^ 2 - (-(C p * X + C q)) := by simp [P]; ring
  have hmonic : P.Monic := hsub ▸ (monic_X_pow 2).sub_of_left hlt
  have hdegP : P.natDegree = 2 := natDegree_eq_of_degree_eq_some
    (by rw [hsub, degree_sub_eq_left_of_degree_lt hlt]; simp)
  refine ⟨fun hu ↦ by have h0 := natDegree_eq_zero_of_isUnit hu; omega, fun A B hAB ↦ ?_⟩
  have hA0 : A ≠ 0 := left_ne_zero_of_mul (hAB ▸ hmonic.ne_zero)
  have hB0 : B ≠ 0 := right_ne_zero_of_mul (hAB ▸ hmonic.ne_zero)
  have hdegSum : A.natDegree + B.natDegree = 2 := by rw [← natDegree_mul hA0 hB0, ← hAB, hdegP]
  by_cases hAdeg : A.natDegree = 0
  · left; rw [eq_C_of_natDegree_eq_zero hAdeg] at hA0 ⊢
    exact isUnit_C.mpr (Ne.isUnit (by simpa using hA0))
  · by_cases hBdeg : B.natDegree = 0
    · right; rw [eq_C_of_natDegree_eq_zero hBdeg] at hB0 ⊢
      exact isUnit_C.mpr (Ne.isUnit (by simpa using hB0))
    · exfalso
      have hlin : A = C (A.coeff 1) * X + C (A.coeff 0) :=
        eq_X_add_C_of_natDegree_le_one (by omega)
      have ha1 : A.coeff 1 ≠ 0 := fun h0 ↦ hAdeg (by rw [hlin, h0]; simp)
      let x₀ : F := -(A.coeff 0) / A.coeff 1
      have hAx₀ : eval x₀ A = 0 := by rw [hlin]; simp [x₀]; field_simp; ring
      have hPx₀ : eval x₀ P = 0 := by rw [hAB, eval_mul, hAx₀, zero_mul]
      exact hroot x₀ (by simpa [P] using hPx₀)

/-- Build a `LeibnizEquiv F (Leibniz3 F c) L` from an `F`-basis `b` of `L` whose brackets satisfy
the structure constants `c`. -/
noncomputable def equivOfBasisWithTable {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (b : Module.Basis (Fin 3) F L) {c : Fin 3 → Fin 3 → Fin 3 → F}
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)
    (htable : ∀ i j : Fin 3, ⁅b i, b j⁆ = ∑ k : Fin 3, c i j k • b k) :
    @LeibnizEquiv F (Leibniz3 F c) L _
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac) _ _ :=
  let _ : LeftLeibnizRing (Leibniz3 F c) := Leibniz3.mkLeftLeibnizRing hjac
  let _ : LeftLeibnizAlgebra F (Leibniz3 F c) := Leibniz3.mkLeftLeibnizAlgebra hjac
  { toLinearEquiv :=
      (Leibniz3.linearEquivFin3.trans (Finsupp.linearEquivFunOnFinite F F (Fin 3)).symm).trans
        b.repr.symm
    map_lie' := fun x y ↦ by
      have hmap_vec : ∀ z : Leibniz3 F c,
          b.repr.symm ((Finsupp.linearEquivFunOnFinite F F (Fin 3)).symm z.vec) =
            z.vec 0 • b 0 + z.vec 1 • b 1 + z.vec 2 • b 2 := by
        intro z; apply b.repr.injective; ext j; fin_cases j <;> simp
      change b.repr.symm ((Finsupp.linearEquivFunOnFinite F F (Fin 3)).symm ⁅x, y⁆.vec) =
        ⁅b.repr.symm ((Finsupp.linearEquivFunOnFinite F F (Fin 3)).symm x.vec),
         b.repr.symm ((Finsupp.linearEquivFunOnFinite F F (Fin 3)).symm y.vec)⁆
      rw [hmap_vec, hmap_vec, hmap_vec]
      simp only [Leibniz3.bracket_vec, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
        LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, htable, Fin.sum_univ_three]
      module }

/-- Convenience builder producing `Nonempty (LeibnizEquiv F L (Leibniz3 F c))` from three linearly
independent elements `(v₀, v₁, v₂)` in a three-dimensional left Leibniz `F`-algebra `L`
satisfying the structure constants `c`. -/
theorem nonempty_leibnizEquiv_of_triple {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) {c : Fin 3 → Fin 3 → Fin 3 → F}
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)
    (v₀ v₁ v₂ : L)
    (hli : LinearIndependent F ![v₀, v₁, v₂])
    (htable : ∀ i j : Fin 3,
      ⁅(![v₀, v₁, v₂] i), (![v₀, v₁, v₂] j)⁆ =
        ∑ k : Fin 3, c i j k • (![v₀, v₁, v₂] k)) :
    Nonempty (@LeibnizEquiv F L (Leibniz3 F c) _ _ _
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)) := by
  let _ : LeftLeibnizRing (Leibniz3 F c) := Leibniz3.mkLeftLeibnizRing hjac
  let _ : LeftLeibnizAlgebra F (Leibniz3 F c) := Leibniz3.mkLeftLeibnizAlgebra hjac
  let b : Module.Basis (Fin 3) F L :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp [hdim])
  have hb_apply : ∀ i : Fin 3, b i = ![v₀, v₁, v₂] i := by
    intro i; simp [b]
  refine ⟨(equivOfBasisWithTable b hjac fun i j ↦ ?_).symm⟩
  simpa [hb_apply] using htable i j

/-- Helper for linear independence of three vectors when the third spans a `1`-dimensional
submodule `K` (`v₂ ∈ K`, `v₂ ≠ 0`) and `(v₀, v₁)` is linearly independent modulo `K`. -/
theorem linearIndependent_triple_of_quot {L : Type v} [AddCommGroup L] [Module F L]
    {K : Submodule F L} {v₀ v₁ v₂ : L}
    (hv₂K : v₂ ∈ K) (hv₂0 : v₂ ≠ 0)
    (hquot : ∀ a b : F, a • v₀ + b • v₁ ∈ K → a = 0 ∧ b = 0) :
    LinearIndependent F ![v₀, v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • v₀ + g 1 • v₁ + g 2 • v₂ = 0 := by simpa [Fin.sum_univ_three] using hg
  have hK : g 0 • v₀ + g 1 • v₁ ∈ K := by
    have heq : g 0 • v₀ + g 1 • v₁ = (-g 2) • v₂ := by
      calc g 0 • v₀ + g 1 • v₁ = (g 0 • v₀ + g 1 • v₁ + g 2 • v₂) - g 2 • v₂ := by abel
        _ = 0 - g 2 • v₂ := by rw [hg']
        _ = (-g 2) • v₂ := by rw [zero_sub, neg_smul]
    rw [heq]; exact K.smul_mem _ hv₂K
  obtain ⟨hg0, hg1⟩ := hquot (g 0) (g 1) hK
  have hg2 : g 2 = 0 := by
    rw [hg0, hg1, zero_smul, zero_smul, zero_add, zero_add, smul_eq_zero] at hg'
    exact hg'.resolve_right hv₂0
  intro i; fin_cases i <;> assumption

/-- Helper for linear independence of three vectors when `(v₁, v₂)` is a basis of a
`2`-dimensional submodule `K` and `v₀ ∉ K`. -/
theorem linearIndependent_triple_of_codimOne {L : Type v} [AddCommGroup L] [Module F L]
    {K : Submodule F L} {v₀ v₁ v₂ : L}
    (hv₀K : v₀ ∉ K) (hv₁K : v₁ ∈ K) (hv₂K : v₂ ∈ K)
    (hli12 : ∀ b c : F, b • v₁ + c • v₂ = 0 → b = 0 ∧ c = 0) :
    LinearIndependent F ![v₀, v₁, v₂] := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : g 0 • v₀ + g 1 • v₁ + g 2 • v₂ = 0 := by simpa [Fin.sum_univ_three] using hg
  have hg0 : g 0 = 0 := by
    by_contra h0
    have hv₀mem : v₀ ∈ K := by
      have heq : v₀ = (g 0)⁻¹ • (-(g 1 • v₁ + g 2 • v₂)) := by
        calc v₀ = (g 0)⁻¹ • (g 0 • v₀) := by rw [smul_smul, inv_mul_cancel₀ h0, one_smul]
          _ = (g 0)⁻¹ • ((g 0 • v₀ + g 1 • v₁ + g 2 • v₂) - (g 1 • v₁ + g 2 • v₂)) := by
              congr 1; abel
          _ = (g 0)⁻¹ • (-(g 1 • v₁ + g 2 • v₂)) := by rw [hg', zero_sub]
      rw [heq]; exact K.smul_mem _ (K.neg_mem (K.add_mem (K.smul_mem _ hv₁K) (K.smul_mem _ hv₂K)))
    exact hv₀K hv₀mem
  rw [hg0, zero_smul, zero_add] at hg'
  obtain ⟨hg1, hg2⟩ := hli12 (g 1) (g 2) hg'
  intro i; fin_cases i <;> assumption

private theorem eq_of_smul_eq_smul {L : Type v} [AddCommGroup L] [Module F L] {e : L}
    (he : e ≠ 0) {a b : F} (h : a • e = b • e) : a = b :=
  sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, sub_eq_zero]; exact h)).resolve_right he)

private theorem mkEquiv_dimTwo {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) {c : Fin 3 → Fin 3 → Fin 3 → F}
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)
    (hc0 : ∀ i j, c i j 0 = 0) (hc1 : ∀ j k, c 1 j k = 0) (hc2 : ∀ j k, c 2 j k = 0)
    (c001 c002 c011 c012 c021 c022 : F)
    (hc_vals : c 0 0 1 = c001 ∧ c 0 0 2 = c002 ∧ c 0 1 1 = c011 ∧ c 0 1 2 = c012 ∧
      c 0 2 1 = c021 ∧ c 0 2 2 = c022)
    (v₀ v₁ v₂ : L)
    (hv₀K : v₀ ∉ LeftLeibnizAlgebra.leibnizKernel F L)
    (hv₁K : v₁ ∈ LeftLeibnizAlgebra.leibnizKernel F L)
    (hv₂K : v₂ ∈ LeftLeibnizAlgebra.leibnizKernel F L)
    (hli12 : ∀ b d : F, b • v₁ + d • v₂ = 0 → b = 0 ∧ d = 0)
    (h00 : ⁅v₀, v₀⁆ = c001 • v₁ + c002 • v₂)
    (h01 : ⁅v₀, v₁⁆ = c011 • v₁ + c012 • v₂)
    (h02 : ⁅v₀, v₂⁆ = c021 • v₁ + c022 • v₂) :
    Nonempty (@LeibnizEquiv F L (Leibniz3 F c) _ _ _
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)) := by
  rcases hc_vals with ⟨h001, h002, h011, h012, h021, h022⟩
  refine nonempty_leibnizEquiv_of_triple hdim hjac v₀ v₁ v₂
    (linearIndependent_triple_of_codimOne hv₀K hv₁K hv₂K hli12) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, hc0, hc1, hc2, h001, h002, h011, h012, h021, h022, h00, h01, h02,
      LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hv₁K,
      LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hv₂K]

private theorem mkEquiv_nilpDimOne {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) {c : Fin 3 → Fin 3 → Fin 3 → F}
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)
    (hc0 : ∀ i j, c i j 0 = 0) (hc1 : ∀ i j, c i j 1 = 0)
    (hc2l : ∀ j k, c 2 j k = 0) (hc2r : ∀ i k, c i 2 k = 0)
    (c002 c012 c102 c112 : F)
    (hc_vals : c 0 0 2 = c002 ∧ c 0 1 2 = c012 ∧ c 1 0 2 = c102 ∧ c 1 1 2 = c112)
    (v₀ v₁ v₂ : L)
    (hv₂K : v₂ ∈ LeftLeibnizAlgebra.leibnizKernel F L) (hv₂0 : v₂ ≠ 0)
    (hquot : ∀ a b : F, a • v₀ + b • v₁ ∈ LeftLeibnizAlgebra.leibnizKernel F L → a = 0 ∧ b = 0)
    (hz02 : ⁅v₀, v₂⁆ = 0) (hz12 : ⁅v₁, v₂⁆ = 0)
    (h00 : ⁅v₀, v₀⁆ = c002 • v₂) (h01 : ⁅v₀, v₁⁆ = c012 • v₂)
    (h10 : ⁅v₁, v₀⁆ = c102 • v₂) (h11 : ⁅v₁, v₁⁆ = c112 • v₂) :
    Nonempty (@LeibnizEquiv F L (Leibniz3 F c) _ _ _
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)) := by
  rcases hc_vals with ⟨h002, h012, h102, h112⟩
  refine nonempty_leibnizEquiv_of_triple hdim hjac v₀ v₁ v₂
    (linearIndependent_triple_of_quot hv₂K hv₂0 hquot) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, hc0, hc1, hc2l, hc2r, h002, h012, h102, h112, hz02, hz12,
      h00, h01, h10, h11, LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hv₂K]

private theorem mkEquiv_nonNilpDimOne {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]
    (hdim : Module.finrank F L = 3) {c : Fin 3 → Fin 3 → Fin 3 → F}
    (hjac : ∀ i j k m : Fin 3,
      ∑ p : Fin 3, c j k p * c i p m =
        ∑ p : Fin 3, c i j p * c p k m + ∑ p : Fin 3, c i k p * c j p m)
    (hc0 : ∀ i j, c i j 0 = 0) (hc2l : ∀ j k, c 2 j k = 0) (hc12 : ∀ k, c 1 2 k = 0)
    (hc021 : c 0 2 1 = 0) (hc001 : c 0 0 1 = 0) (hc111 : c 1 1 1 = 0)
    (hc012 : c 0 1 2 = 0) (hc102 : c 1 0 2 = 0)
    (c002 c011 c022 c101 c112 : F)
    (hc_vals : c 0 0 2 = c002 ∧ c 0 1 1 = c011 ∧ c 0 2 2 = c022 ∧ c 1 0 1 = c101 ∧
      c 1 1 2 = c112)
    (v₀ v₁ v₂ : L)
    (hv₂K : v₂ ∈ LeftLeibnizAlgebra.leibnizKernel F L) (hv₂0 : v₂ ≠ 0)
    (hquot : ∀ a b : F, a • v₀ + b • v₁ ∈ LeftLeibnizAlgebra.leibnizKernel F L → a = 0 ∧ b = 0)
    (h00 : ⁅v₀, v₀⁆ = c002 • v₂)
    (h01 : ⁅v₀, v₁⁆ = c011 • v₁)
    (h02 : ⁅v₀, v₂⁆ = c022 • v₂)
    (h10 : ⁅v₁, v₀⁆ = c101 • v₁)
    (h11 : ⁅v₁, v₁⁆ = c112 • v₂)
    (h12 : ⁅v₁, v₂⁆ = 0) :
    Nonempty (@LeibnizEquiv F L (Leibniz3 F c) _ _ _
      (Leibniz3.mkLeftLeibnizRing hjac) (Leibniz3.mkLeftLeibnizAlgebra hjac)) := by
  rcases hc_vals with ⟨h002, h011, h022, h101, h112⟩
  refine nonempty_leibnizEquiv_of_triple hdim hjac v₀ v₁ v₂
    (linearIndependent_triple_of_quot hv₂K hv₂0 hquot) fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_three, hc0, hc2l, hc12, hc021, hc001, hc111, hc012, hc102,
      h002, h011, h022, h101, h112, h00, h01, h02, h10, h11, h12,
      LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hv₂K]

end Helpers

/-! ### The sixteen-type classification predicate and main classification theorem -/

/-- Disjunction asserting that a left Leibniz `F`-algebra `L` is isomorphic (`LeibnizEquiv F L M`)
to one of the sixteen canonical three-dimensional non-Lie models `L₁` through `L₁₆(β, γ)` of
Table 1 with its exact parameter and characteristic conditions. -/
@[expose] def SixteenTypeClassification (F : Type u) [Field F] (L : Type v)
    [LeftLeibnizRing L] [LeftLeibnizAlgebra F L] : Prop :=
  Nonempty (LeibnizEquiv F L (L1 F)) ∨
  Nonempty (LeibnizEquiv F L (L2 F)) ∨
  (∃ α : F, α ≠ 0 ∧ α ≠ -1 ∧ Nonempty (LeibnizEquiv F L (L3 F α))) ∨
  Nonempty (LeibnizEquiv F L (L4 F)) ∨
  (∃ β : F, Irreducible (Polynomial.X ^ 2 + Polynomial.C β) ∧
    Nonempty (LeibnizEquiv F L (L5 F β))) ∨
  (∃ δ : F, Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ) ∧
    Nonempty (LeibnizEquiv F L (L6 F δ))) ∨
  Nonempty (LeibnizEquiv F L (L7 F)) ∨
  (∃ (_ : CharP F 2) (lam : F), Nonempty (LeibnizEquiv F L (L8 F lam))) ∨
  Nonempty (LeibnizEquiv F L (L9 F)) ∨
  (∃ r : F, r ≠ 0 ∧ Nonempty (LeibnizEquiv F L (L10 F r))) ∨
  ((2 : F) ≠ 0 ∧ Nonempty (LeibnizEquiv F L (L11 F))) ∨
  Nonempty (LeibnizEquiv F L (L12 F)) ∨
  Nonempty (LeibnizEquiv F L (L13 F)) ∨
  (∃ ρ : F, ρ ≠ 0 ∧ Nonempty (LeibnizEquiv F L (L14 F ρ))) ∨
  Nonempty (LeibnizEquiv F L (L15 F)) ∨
  (∃ β γ : F,
    Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β) ∧
    Nonempty (LeibnizEquiv F L (L16 F β γ)))

section Proof

variable {F : Type u} [Field F] {L : Type v} [LeftLeibnizRing L] [LeftLeibnizAlgebra F L]

/-- Pure `2 × 2` linear-algebraic lemma: if `T` is non-scalar and no nonzero linear functional on
`F²` annihilates both `s` and `range T`, then some `c ∈ F²` makes `s + T c` cyclic for `T`. -/
private theorem exists_cyclic_coords {t₁₁ t₁₂ t₂₁ t₂₂ s₁ s₂ : F}
    (hns : ¬ (t₂₁ = 0 ∧ t₁₂ = 0 ∧ t₁₁ = t₂₂))
    (hfull : ∀ α₁ α₂ : F, α₁ * s₁ + α₂ * s₂ = 0 → α₁ * t₁₁ + α₂ * t₂₁ = 0 →
      α₁ * t₁₂ + α₂ * t₂₂ = 0 → α₁ = 0 ∧ α₂ = 0) :
    ∃ c₁ c₂ : F,
      let x₁ := s₁ + t₁₁ * c₁ + t₁₂ * c₂
      let x₂ := s₂ + t₂₁ * c₁ + t₂₂ * c₂
      x₁ * (t₂₁ * x₁ + t₂₂ * x₂) - x₂ * (t₁₁ * x₁ + t₁₂ * x₂) ≠ 0 := by
  set detT := t₁₁ * t₂₂ - t₁₂ * t₂₁
  by_cases hdet : detT ≠ 0
  · have solve (y₁ y₂ : F) :
        ∃ c₁ c₂ : F, s₁ + t₁₁ * c₁ + t₁₂ * c₂ = y₁ ∧ s₂ + t₂₁ * c₁ + t₂₂ * c₂ = y₂ := by
      let u₁ := ((y₁ - s₁) * t₂₂ - (y₂ - s₂) * t₁₂) / detT
      let u₂ := (t₁₁ * (y₂ - s₂) - t₂₁ * (y₁ - s₁)) / detT
      have hu₁ : u₁ * detT = (y₁ - s₁) * t₂₂ - (y₂ - s₂) * t₁₂ := div_mul_cancel₀ _ hdet
      have hu₂ : u₂ * detT = t₁₁ * (y₂ - s₂) - t₂₁ * (y₁ - s₁) := div_mul_cancel₀ _ hdet
      exact ⟨u₁, u₂,
        sub_eq_zero.mp ((mul_eq_zero.mp (by
          dsimp only [detT] at hu₁ hu₂ ⊢
          linear_combination t₁₁ * hu₁ + t₁₂ * hu₂ :
            (s₁ + t₁₁ * u₁ + t₁₂ * u₂ - y₁) * detT = 0)).resolve_right hdet),
        sub_eq_zero.mp ((mul_eq_zero.mp (by
          dsimp only [detT] at hu₁ hu₂ ⊢
          linear_combination t₂₁ * hu₁ + t₂₂ * hu₂ :
            (s₂ + t₂₁ * u₁ + t₂₂ * u₂ - y₂) * detT = 0)).resolve_right hdet)⟩
    by_cases ht₂₁ : t₂₁ ≠ 0
    · obtain ⟨c₁, c₂, hx₁, hx₂⟩ := solve 1 0
      refine ⟨c₁, c₂, ?_⟩; dsimp only; rw [hx₁, hx₂]; simpa using ht₂₁
    · push Not at ht₂₁
      by_cases ht₁₂ : t₁₂ ≠ 0
      · obtain ⟨c₁, c₂, hx₁, hx₂⟩ := solve 0 1
        refine ⟨c₁, c₂, ?_⟩; dsimp only; rw [hx₁, hx₂]; simpa using ht₁₂
      · push Not at ht₁₂
        have hdiff : t₂₂ - t₁₁ ≠ 0 := sub_ne_zero.mpr fun h ↦ hns ⟨ht₂₁, ht₁₂, h.symm⟩
        obtain ⟨c₁, c₂, hx₁, hx₂⟩ := solve 1 1
        refine ⟨c₁, c₂, ?_⟩; dsimp only; rw [hx₁, hx₂]
        simpa [ht₂₁, ht₁₂, sub_eq_add_neg] using hdiff
  · push Not at hdet
    set d₁ := s₁ * t₂₂ - s₂ * t₁₂
    set d₂ := t₁₁ * s₂ - t₂₁ * s₁
    have hd_ne : d₁ ≠ 0 ∨ d₂ ≠ 0 := by
      by_contra hd; push Not at hd; rcases hd with ⟨hd₁, hd₂⟩
      have hcol1 := hfull t₂₁ (-t₁₁) (by linear_combination -hd₂) (by ring)
        (by linear_combination -hdet)
      have hcol2 := hfull (-t₂₂) t₁₂ (by linear_combination -hd₁) (by linear_combination -hdet)
        (by ring)
      exact hns ⟨hcol1.1, hcol2.2, by linear_combination -hcol1.2 + hcol2.1⟩
    by_contra hall; push Not at hall
    have hQ0 : s₁ * (t₂₁ * s₁ + t₂₂ * s₂) - s₂ * (t₁₁ * s₁ + t₁₂ * s₂) = 0 := by
      simpa using hall 0 0
    have hQ1 : (s₁ + t₁₁) * (t₂₁ * (s₁ + t₁₁) + t₂₂ * (s₂ + t₂₁)) -
        (s₂ + t₂₁) * (t₁₁ * (s₁ + t₁₁) + t₁₂ * (s₂ + t₂₁)) = 0 := by
      simpa using hall 1 0
    have hQ2 : (s₁ + t₁₂) * (t₂₁ * (s₁ + t₁₂) + t₂₂ * (s₂ + t₂₂)) -
        (s₂ + t₂₂) * (t₁₁ * (s₁ + t₁₂) + t₁₂ * (s₂ + t₂₂)) = 0 := by
      simpa using hall 0 1
    have hTs : t₁₁ * s₁ + t₁₂ * s₂ = 0 ∧ t₂₁ * s₁ + t₂₂ * s₂ = 0 := by
      rcases hd_ne with hd₁ | hd₂
      · exact ⟨(mul_eq_zero.mp (by linear_combination t₁₂ * hQ0 + s₁ ^ 2 * hdet :
            d₁ * (t₁₁ * s₁ + t₁₂ * s₂) = 0)).resolve_left hd₁,
          (mul_eq_zero.mp (by linear_combination t₂₂ * hQ0 + s₁ * s₂ * hdet :
            d₁ * (t₂₁ * s₁ + t₂₂ * s₂) = 0)).resolve_left hd₁⟩
      · exact ⟨(mul_eq_zero.mp (by linear_combination -t₁₁ * hQ0 + s₁ * s₂ * hdet :
            d₂ * (t₁₁ * s₁ + t₁₂ * s₂) = 0)).resolve_left hd₂,
          (mul_eq_zero.mp (by linear_combination -t₂₁ * hQ0 + s₂ ^ 2 * hdet :
            d₂ * (t₂₁ * s₁ + t₂₂ * s₂) = 0)).resolve_left hd₂⟩
    have htr_ne : t₁₁ + t₂₂ ≠ 0 := by
      intro htr
      have hd₁0 : d₁ = 0 := by linear_combination -hTs.1 + s₁ * htr
      have hd₂0 : d₂ = 0 := by linear_combination -hTs.2 + s₂ * htr
      rcases hd_ne with h | h <;> [exact h hd₁0; exact h hd₂0]
    have hd₂0 : d₂ = 0 := (mul_eq_zero.mp (by
      linear_combination -hQ1 + (s₁ + t₁₁) * hTs.2 - (s₂ + t₂₁) * hTs.1 +
        (s₂ + t₂₁) * hdet : (t₁₁ + t₂₂) * d₂ = 0)).resolve_left htr_ne
    have hd₁0 : d₁ = 0 := (mul_eq_zero.mp (by
      linear_combination hQ2 - (s₁ + t₁₂) * hTs.2 + (s₂ + t₂₂) * hTs.1 +
        (s₁ + t₁₂) * hdet : (t₁₁ + t₂₂) * d₁ = 0)).resolve_left htr_ne
    rcases hd_ne with h | h <;> [exact h hd₁0; exact h hd₂0]

/-- Classify a cyclic `dim(Leib(L)) = 2` basis `(e₁, v, v')` with `⁅e₁, e₁⁆ = v`, `⁅e₁, v⁆ = v'`,
`⁅e₁, v'⁆ = β • v + γ • v'` into `L₁₂`, `L₁₃`, `L₁₄(ρ)`, `L₁₅`, or `L₁₆(β, γ)`. -/
private theorem classify_dimTwo_cyclic (hdim : Module.finrank F L = 3)
    (e₁ v v' : L) (he₁ : e₁ ∉ LeftLeibnizAlgebra.leibnizKernel F L)
    (hv : v ∈ LeftLeibnizAlgebra.leibnizKernel F L)
    (hv' : v' ∈ LeftLeibnizAlgebra.leibnizKernel F L)
    (hli : ∀ b d : F, b • v + d • v' = 0 → b = 0 ∧ d = 0)
    (h00 : ⁅e₁, e₁⁆ = v) (h01 : ⁅e₁, v⁆ = v') (β γ : F) (h02 : ⁅e₁, v'⁆ = β • v + γ • v') :
    SixteenTypeClassification F L := by
  let K := LeftLeibnizAlgebra.leibnizKernel F L
  have hv_lie : ∀ z : L, ⁅v, z⁆ = 0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hv
  have hv'_lie : ∀ z : L, ⁅v', z⁆ = 0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hv'
  by_cases hroot : ∃ lam₁ : F, lam₁ ^ 2 - γ * lam₁ - β = 0
  · rcases hroot with ⟨lam₁, hlam₁⟩
    let lam₂ : F := γ - lam₁
    have hγ : γ = lam₁ + lam₂ := by ring
    have hβ : β = -lam₁ * lam₂ := by linear_combination -hlam₁
    by_cases h0 : lam₁ = 0 ∧ lam₂ = 0
    · rcases h0 with ⟨rfl, h20⟩
      have hγ0 : γ = 0 := by rw [hγ, h20]; ring
      have hβ0 : β = 0 := by rw [hβ, h20]; ring
      right; right; right; right; right; right; right; right; right; right; right; left
      exact mkEquiv_dimTwo hdim (hjacL12 F)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
        (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
        1 0 0 1 0 0 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
        e₁ v v' he₁ hv hv' hli (by simp [h00]) (by simp [h01])
        (by simp [h02, hβ0, hγ0])
    · by_cases hone0 : lam₁ = 0 ∨ lam₂ = 0
      · have hβ0 : β = 0 := by rcases hone0 with h | h <;> simp [hβ, h]
        have hγ_ne : γ ≠ 0 := by
          intro hγ0; apply h0
          rcases hone0 with h | h
          · exact ⟨h, by simp [lam₂, hγ0, h]⟩
          · exact ⟨by dsimp only [lam₂] at h; linear_combination hγ0 - h, h⟩
        let a₁ := γ⁻¹ • e₁; let a₂ := (γ⁻¹ ^ 2) • v; let a₃ := (γ⁻¹ ^ 3) • v' - (γ⁻¹ ^ 2) • v
        have ha₁K : a₁ ∉ K := fun h ↦ he₁ (by simpa [a₁, smul_smul, hγ_ne] using K.smul_mem γ h)
        have ha₂K : a₂ ∈ K := K.smul_mem _ hv
        have ha₃K : a₃ ∈ K := K.sub_mem (K.smul_mem _ hv') (K.smul_mem _ hv)
        have hli_a : ∀ b d : F, b • a₂ + d • a₃ = 0 → b = 0 ∧ d = 0 := by
          intro b d hbd
          have hrew : ((b - d) * γ⁻¹ ^ 2) • v + (d * γ⁻¹ ^ 3) • v' = 0 := by
            convert hbd using 1; dsimp only [a₂, a₃]; module
          rcases hli _ _ hrew with ⟨h1, h2⟩
          have hd0 : d = 0 := (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 3 (inv_ne_zero hγ_ne))
          have hb0 : b = 0 := by
            rw [hd0, sub_zero] at h1
            exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (inv_ne_zero hγ_ne))
          exact ⟨hb0, hd0⟩
        right; right; right; right; right; right; right; right; right; right; right; right; left
        refine mkEquiv_dimTwo hdim (hjacL13 F)
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
          (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
          (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
          1 0 1 1 0 0 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
          a₁ a₂ a₃ ha₁K ha₂K ha₃K hli_a ?_ ?_ ?_
        · simp only [a₁, a₂, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, h00]
          module
        · simp only [a₁, a₂, a₃, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, h01]
          module
        · simp only [a₁, a₃, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.smul_lie,
            LeftLeibnizAlgebra.lie_smul, h01, h02, hβ0, zero_smul, zero_add, smul_smul, ← sub_smul]
          rw [show γ⁻¹ ^ 3 * (γ⁻¹ * γ) - γ⁻¹ ^ 2 * γ⁻¹ = 0 by field_simp; ring, zero_smul]
      · push Not at hone0; rcases hone0 with ⟨hlam₁_ne, hlam₂_ne⟩
        by_cases heq : lam₁ = lam₂
        · let a₁ := lam₁⁻¹ • e₁
          let a₂ := (lam₁⁻¹ ^ 2) • v
          let a₃ := (lam₁⁻¹ ^ 3) • v' - (lam₁⁻¹ ^ 2) • v
          have ha₁K : a₁ ∉ K :=
            fun h ↦ he₁ (by simpa [a₁, smul_smul, hlam₁_ne] using K.smul_mem lam₁ h)
          have ha₂K : a₂ ∈ K := K.smul_mem _ hv
          have ha₃K : a₃ ∈ K := K.sub_mem (K.smul_mem _ hv') (K.smul_mem _ hv)
          have hli_a : ∀ b d : F, b • a₂ + d • a₃ = 0 → b = 0 ∧ d = 0 := by
            intro b d hbd
            have hrew : ((b - d) * lam₁⁻¹ ^ 2) • v + (d * lam₁⁻¹ ^ 3) • v' = 0 := by
              convert hbd using 1; dsimp only [a₂, a₃]; module
            rcases hli _ _ hrew with ⟨h1, h2⟩
            have hd0 : d = 0 :=
              (mul_eq_zero.mp h2).resolve_right (pow_ne_zero 3 (inv_ne_zero hlam₁_ne))
            have hb0 : b = 0 := by
              rw [hd0, sub_zero] at h1
              exact (mul_eq_zero.mp h1).resolve_right (pow_ne_zero 2 (inv_ne_zero hlam₁_ne))
            exact ⟨hb0, hd0⟩
          right; right; right; right; right; right; right; right; right; right; right; right
          right; right; left
          refine mkEquiv_dimTwo hdim (hjacL15 F)
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
            (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
            (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
            1 0 1 1 0 1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            a₁ a₂ a₃ ha₁K ha₂K ha₃K hli_a ?_ ?_ ?_
          · simp only [a₁, a₂, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, h00]
            module
          · simp only [a₁, a₂, a₃, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, h01]
            module
          · have hγ2 : γ = 2 * lam₁ := by rw [hγ, ← heq]; ring
            have hβ2 : β = -lam₁ ^ 2 := by rw [hβ, ← heq]; ring
            rw [show a₁ = lam₁⁻¹ • e₁ from rfl,
              show a₃ = (lam₁⁻¹ ^ 3) • v' - (lam₁⁻¹ ^ 2) • v from rfl,
              LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul, LeftLeibnizAlgebra.lie_smul,
              LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.smul_lie, h01, h02, hγ2, hβ2]
            simp only [smul_add, smul_smul, zero_smul, one_smul, zero_add]
            rw [show lam₁⁻¹ ^ 3 * (lam₁⁻¹ * -lam₁ ^ 2) = -(lam₁⁻¹ ^ 2) by field_simp,
              show lam₁⁻¹ ^ 3 * (lam₁⁻¹ * (2 * lam₁)) = 2 * lam₁⁻¹ ^ 3 by field_simp]
            module
        · have hdiff : lam₁ - lam₂ ≠ 0 := sub_ne_zero.mpr heq
          let ρ := lam₂ * lam₁⁻¹
          have hρ : ρ ≠ 0 := mul_ne_zero hlam₂_ne (inv_ne_zero hlam₁_ne)
          let w₁ := v' - lam₂ • v; let w₂ := v' - lam₁ • v
          let μ := lam₁⁻¹ ^ 2 * (lam₁ - lam₂)⁻¹
          let c := lam₁⁻¹ * lam₂⁻¹ * (lam₁ - lam₂)⁻¹
          let a₁ := lam₁⁻¹ • e₁ + c • w₂; let a₂ := μ • w₁; let a₃ := w₂
          have hμ_ne : μ ≠ 0 := mul_ne_zero (pow_ne_zero 2 (inv_ne_zero hlam₁_ne))
            (inv_ne_zero hdiff)
          have hw₁K : w₁ ∈ K := K.sub_mem hv' (K.smul_mem _ hv)
          have hw₂K : w₂ ∈ K := K.sub_mem hv' (K.smul_mem _ hv)
          have ha₁K : a₁ ∉ K := fun h ↦ he₁ (by
            have h1 : lam₁⁻¹ • e₁ ∈ K := by
              simpa [a₁] using K.sub_mem h (K.smul_mem c hw₂K)
            simpa [smul_smul, hlam₁_ne] using K.smul_mem lam₁ h1)
          have ha₂K : a₂ ∈ K := K.smul_mem _ hw₁K
          have hli_a : ∀ b d : F, b • a₂ + d • a₃ = 0 → b = 0 ∧ d = 0 := by
            intro b d hbd
            have hrew : (-(b * μ * lam₂ + d * lam₁)) • v + (b * μ + d) • v' = 0 := by
              convert hbd using 1; dsimp only [a₂, a₃, w₁, w₂]; module
            rcases hli _ _ hrew with ⟨h1, h2⟩
            have hbμ : b * μ * (lam₁ - lam₂) = 0 := by linear_combination h1 + lam₁ * h2
            have hb0 : b = 0 := (mul_eq_zero.mp ((mul_eq_zero.mp hbμ).resolve_right
              hdiff)).resolve_right hμ_ne
            have hd0 : d = 0 := by rw [hb0, zero_mul, zero_add] at h2; exact h2
            exact ⟨hb0, hd0⟩
          have hew₁ : ⁅e₁, w₁⁆ = lam₁ • w₁ := by
            simp only [w₁, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul, h01, h02,
              hγ, hβ]
            module
          have hew₂ : ⁅e₁, w₂⁆ = lam₂ • w₂ := by
            simp only [w₂, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul, h01, h02,
              hγ, hβ]
            module
          have hw₂_lie : ∀ z : L, ⁅w₂, z⁆ = 0 :=
            LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hw₂K
          right; right; right; right; right; right; right; right; right; right; right; right
          right; left
          refine ⟨ρ, hρ, mkEquiv_dimTwo hdim (hjacL14 ρ)
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
            (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
            (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
            1 0 1 0 0 ρ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
            a₁ a₂ a₃ ha₁K ha₂K hw₂K hli_a ?_ ?_ ?_⟩
          · simp only [a₁, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
              LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hw₂_lie, smul_zero,
              add_zero, h00, hew₂, one_smul, zero_smul]
            dsimp only [a₂, w₁, w₂]
            have hc1 : lam₁⁻¹ * lam₁⁻¹ = μ * (lam₁ - lam₂) := by dsimp only [μ]; field_simp
            have hc2 : c * (lam₁⁻¹ * lam₂) = μ := by dsimp only [c, μ]; field_simp
            simp only [smul_smul]; rw [hc1, hc2]; module
          · simp only [a₁, a₂, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie,
              LeftLeibnizAlgebra.lie_smul, hw₂_lie, smul_zero, add_zero, hew₁, smul_smul,
              zero_smul]
            have hc1 : μ * (lam₁⁻¹ * lam₁) = 1 * μ := by field_simp
            rw [hc1]
          · simp only [a₁, a₃, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie,
              hw₂_lie, smul_zero, add_zero, hew₂, smul_smul, zero_smul, zero_add]
            congr 1; dsimp only [ρ]; ring
  · push Not at hroot
    have hirr :
        Irreducible (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β) := by
      have heq :
          (Polynomial.X ^ 2 - Polynomial.C γ * Polynomial.X - Polynomial.C β : Polynomial F) =
            Polynomial.X ^ 2 + Polynomial.C (-γ) * Polynomial.X + Polynomial.C (-β) := by
        simp [sub_eq_add_neg]
      rw [heq]
      refine irreducible_quadratic_of_no_root fun x ↦ ?_
      have hx : x ^ 2 + -γ * x + -β = x ^ 2 - γ * x - β := by ring
      rw [hx]; exact hroot x
    right; right; right; right; right; right; right; right; right; right; right; right
    right; right; right
    exact ⟨β, γ, hirr, mkEquiv_dimTwo hdim (hjacL16 β γ)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
      (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
      1 0 0 1 β γ ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      e₁ v v' he₁ hv hv' hli (by simp [h00]) (by simp [h01]) (by simp [h02])⟩

/-- Classification when `dim_F(Leib(L)) = 2` (`L₁₂` through `L₁₆(β, γ)`). -/
private theorem classify_dimTwo (hdim : Module.finrank F L = 3)
    (hK_ne_top : LeftLeibnizAlgebra.leibnizKernel F L ≠ ⊤)
    (hK2 : Module.finrank F (LeftLeibnizAlgebra.leibnizKernel F L) = 2) :
    SixteenTypeClassification F L := by
  have : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  let K := LeftLeibnizAlgebra.leibnizKernel F L
  let bK : Module.Basis (Fin 2) F K := Module.finBasisOfFinrankEq F K hK2
  let w₁ : L := (bK 0).1; let w₂ : L := (bK 1).1
  have hw₁ : w₁ ∈ K := (bK 0).2; have hw₂ : w₂ ∈ K := (bK 1).2
  have hK_decomp : ∀ u ∈ K, ∃ x y : F, u = x • w₁ + y • w₂ := fun u hu ↦
    ⟨bK.repr ⟨u, hu⟩ 0, bK.repr ⟨u, hu⟩ 1,
      congrArg Subtype.val ((Fin.sum_univ_two _).symm.trans (bK.sum_repr ⟨u, hu⟩)).symm⟩
  have hK_li : ∀ x y : F, x • w₁ + y • w₂ = 0 → x = 0 ∧ y = 0 := by
    intro x y hxy
    have hsub : x • bK 0 + y • bK 1 = 0 := Subtype.ext (by simpa [w₁, w₂] using hxy)
    have hx : bK.repr (x • bK 0 + y • bK 1) 0 = 0 := by rw [hsub]; simp
    have hy : bK.repr (x • bK 0 + y • bK 1) 1 = 0 := by rw [hsub]; simp
    exact ⟨by simpa using hx, by simpa using hy⟩
  obtain ⟨e₀, he₀⟩ : ∃ e₀ : L, e₀ ∉ K := by
    by_contra hall; push Not at hall; exact hK_ne_top (Submodule.eq_top_iff'.mpr hall)
  let bL : Module.Basis (Fin 3) F L := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_triple_of_codimOne he₀ hw₁ hw₂ hK_li) (by simp [hdim])
  have hL_decomp : ∀ z : L, ∃ a c₁ c₂ : F, z = a • e₀ + c₁ • w₁ + c₂ • w₂ := fun z ↦
    ⟨bL.repr z 0, bL.repr z 1, bL.repr z 2, by
      have hz := (bL.sum_repr z).symm
      simpa [bL, Fin.sum_univ_three, add_assoc] using hz⟩
  obtain ⟨t₁₁, t₂₁, htw₁⟩ := hK_decomp ⁅e₀, w₁⁆
    (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right e₀ hw₁)
  obtain ⟨t₁₂, t₂₂, htw₂⟩ := hK_decomp ⁅e₀, w₂⁆
    (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right e₀ hw₂)
  obtain ⟨s₁, s₂, hs⟩ := hK_decomp ⁅e₀, e₀⁆ (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel e₀)
  have hw₁_lie : ∀ z : L, ⁅w₁, z⁆ = 0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hw₁
  have hw₂_lie : ∀ z : L, ⁅w₂, z⁆ = 0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hw₂
  have hfull : ∀ α₁ α₂ : F, α₁ * s₁ + α₂ * s₂ = 0 → α₁ * t₁₁ + α₂ * t₂₁ = 0 →
      α₁ * t₁₂ + α₂ * t₂₂ = 0 → α₁ = 0 ∧ α₂ = 0 := by
    intro α₁ α₂ hs0 ht1 ht2
    let S : Submodule F L :=
      { carrier := {u : L | ∃ x y : F, u = x • w₁ + y • w₂ ∧ α₁ * x + α₂ * y = 0}
        add_mem' := by
          rintro _ _ ⟨x₁, y₁, rfl, h1⟩ ⟨x₂, y₂, rfl, h2⟩
          exact ⟨x₁ + x₂, y₁ + y₂, by module, by linear_combination h1 + h2⟩
        zero_mem' := ⟨0, 0, by simp, by ring⟩
        smul_mem' := by
          rintro c _ ⟨x, y, rfl, h⟩
          exact ⟨c * x, c * y, by module, by linear_combination c * h⟩ }
    have hKS : K ≤ S := by
      dsimp only [K]; rw [LeftLeibnizAlgebra.leibnizKernel_def]
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨z, rfl⟩
      obtain ⟨a, c₁, c₂, rfl⟩ := hL_decomp z
      refine ⟨a ^ 2 * s₁ + a * c₁ * t₁₁ + a * c₂ * t₁₂,
        a ^ 2 * s₂ + a * c₁ * t₂₁ + a * c₂ * t₂₂, ?_,
        by linear_combination a ^ 2 * hs0 + a * c₁ * ht1 + a * c₂ * ht2⟩
      simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
        LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hw₁_lie, hw₂_lie,
        smul_zero, add_zero, hs, htw₁, htw₂]
      module
    obtain ⟨x₁, y₁, heq₁, hlin₁⟩ := hKS hw₁
    have hxy₁ := hK_li (x₁ - 1) y₁ (by
      have h0 : x₁ • w₁ + y₁ • w₂ - w₁ = 0 := sub_eq_zero.mpr heq₁.symm
      convert h0 using 1; module)
    have hx₁ : x₁ = 1 := sub_eq_zero.mp hxy₁.1
    obtain ⟨x₂, y₂, heq₂, hlin₂⟩ := hKS hw₂
    have hxy₂ := hK_li x₂ (y₂ - 1) (by
      have h0 : x₂ • w₁ + y₂ • w₂ - w₂ = 0 := sub_eq_zero.mpr heq₂.symm
      convert h0 using 1; module)
    have hy₂ : y₂ = 1 := sub_eq_zero.mp hxy₂.2
    exact ⟨by linear_combination hlin₁ - α₁ * hx₁ - α₂ * hxy₁.2,
      by linear_combination hlin₂ - α₁ * hxy₂.1 - α₂ * hy₂⟩
  by_cases hscal : t₂₁ = 0 ∧ t₁₂ = 0 ∧ t₁₁ = t₂₂
  · rcases hscal with ⟨ht₂₁, ht₁₂, htt⟩
    have ht_ne : t₁₁ ≠ 0 := by
      intro ht0
      have htt0 : t₂₂ = 0 := htt ▸ ht0
      rcases hfull s₂ (-s₁) (by ring) (by simp [ht0, ht₂₁]) (by simp [ht₁₂, htt0]) with ⟨hs₂0, hs₁0⟩
      have hs₁' : s₁ = 0 := neg_eq_zero.mp hs₁0
      exact one_ne_zero (hfull 1 0 (by simp [hs₁']) (by simp [ht0]) (by simp [ht₁₂])).1
    let u₀ : L := w₁ - (t₁₁⁻¹ ^ 2) • ⁅e₀, e₀⁆
    have hu₀K : u₀ ∈ K := K.sub_mem hw₁
      (K.smul_mem _ (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel e₀))
    let a₁ : L := t₁₁⁻¹ • e₀ + u₀
    have ha₁K : a₁ ∉ K := fun h ↦ he₀ (by
      have h1 : t₁₁⁻¹ • e₀ ∈ K := by simpa [a₁] using K.sub_mem h hu₀K
      simpa [smul_smul, ht_ne] using K.smul_mem t₁₁ h1)
    have hu₀_lie : ∀ z : L, ⁅u₀, z⁆ = 0 :=
      LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel hu₀K
    have he₀_u : ∀ u ∈ K, ⁅e₀, u⁆ = t₁₁ • u := by
      intro u hu; obtain ⟨x, y, rfl⟩ := hK_decomp u hu
      simp [LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.lie_smul, htw₁, htw₂, ht₂₁, ht₁₂, ← htt,
        smul_add, smul_smul, mul_comm]
    right; right; right; right; right; right; right; right; right; right; right; right; right; left
    refine ⟨1, one_ne_zero, mkEquiv_dimTwo hdim (hjacL14 1)
      (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
      (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
      (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
      1 0 1 0 0 1 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
      a₁ w₁ w₂ ha₁K hw₁ hw₂ hK_li ?_ ?_ ?_⟩
    · simp only [a₁, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
        LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hu₀_lie, add_zero,
        he₀_u u₀ hu₀K]
      dsimp only [u₀]
      simp only [smul_sub, smul_smul, inv_mul_cancel₀ ht_ne, one_smul, zero_smul]
      have hinv2 : t₁₁⁻¹ * (t₁₁ * t₁₁⁻¹ ^ 2) = t₁₁⁻¹ * t₁₁⁻¹ := by field_simp
      rw [hinv2]; module
    · simp [a₁, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, hu₀_lie,
        he₀_u w₁ hw₁, smul_smul, inv_mul_cancel₀ ht_ne]
    · simp [a₁, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, hu₀_lie,
        he₀_u w₂ hw₂, smul_smul, inv_mul_cancel₀ ht_ne]
  · obtain ⟨c₁, c₂, hQ⟩ := exists_cyclic_coords hscal hfull
    dsimp only at hQ
    let x₁ := s₁ + t₁₁ * c₁ + t₁₂ * c₂; let x₂ := s₂ + t₂₁ * c₁ + t₂₂ * c₂
    let y₁ := t₁₁ * x₁ + t₁₂ * x₂; let y₂ := t₂₁ * x₁ + t₂₂ * x₂
    have hΔ : x₁ * y₂ - x₂ * y₁ ≠ 0 := hQ
    let u := c₁ • w₁ + c₂ • w₂
    have huK : u ∈ K := K.add_mem (K.smul_mem _ hw₁) (K.smul_mem _ hw₂)
    have hu_lie : ∀ z : L, ⁅u, z⁆ = 0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel huK
    let e₁ := e₀ + u
    have he₁K : e₁ ∉ K := fun h ↦ he₀ (by simpa [e₁] using K.sub_mem h huK)
    let v := ⁅e₁, e₁⁆; let v' := ⁅e₁, v⁆
    have hvK : v ∈ K := LeftLeibnizAlgebra.lie_self_mem_leibnizKernel e₁
    have hv'K : v' ∈ K := LeftLeibnizAlgebra.lie_mem_leibnizKernel_right e₁ hvK
    have hv_eq : v = x₁ • w₁ + x₂ • w₂ := by
      simp only [v, e₁, u, x₁, x₂, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
        LeftLeibnizAlgebra.lie_smul, hu_lie, add_zero, hs, htw₁, htw₂, smul_add, add_smul,
        smul_smul]
      have h1 : (c₁ * t₁₁) • w₁ = (t₁₁ * c₁) • w₁ := by rw [mul_comm]
      have h2 : (c₂ * t₁₂) • w₁ = (t₁₂ * c₂) • w₁ := by rw [mul_comm]
      have h3 : (c₁ * t₂₁) • w₂ = (t₂₁ * c₁) • w₂ := by rw [mul_comm]
      have h4 : (c₂ * t₂₂) • w₂ = (t₂₂ * c₂) • w₂ := by rw [mul_comm]
      rw [h1, h2, h3, h4]; abel
    have hv'_eq : v' = y₁ • w₁ + y₂ • w₂ := by
      simp only [v', e₁, y₁, y₂, hv_eq, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
        LeftLeibnizAlgebra.lie_smul, hu_lie, add_zero, htw₁, htw₂, smul_add, add_smul, smul_smul]
      have h1 : (x₁ * t₁₁) • w₁ = (t₁₁ * x₁) • w₁ := by rw [mul_comm]
      have h2 : (x₂ * t₁₂) • w₁ = (t₁₂ * x₂) • w₁ := by rw [mul_comm]
      have h3 : (x₁ * t₂₁) • w₂ = (t₂₁ * x₁) • w₂ := by rw [mul_comm]
      have h4 : (x₂ * t₂₂) • w₂ = (t₂₂ * x₂) • w₂ := by rw [mul_comm]
      rw [h1, h2, h3, h4]; abel
    have hli_vv : ∀ b d : F, b • v + d • v' = 0 → b = 0 ∧ d = 0 := by
      intro b d hbd
      have hrew : (b * x₁ + d * y₁) • w₁ + (b * x₂ + d * y₂) • w₂ = 0 := by
        convert hbd using 1; rw [hv_eq, hv'_eq, smul_add, smul_add, add_smul, add_smul,
          smul_smul, smul_smul, smul_smul, smul_smul]; abel
      rcases hK_li _ _ hrew with ⟨h1, h2⟩
      exact ⟨(mul_eq_zero.mp (by linear_combination y₂ * h1 - y₁ * h2 :
          b * (x₁ * y₂ - x₂ * y₁) = 0)).resolve_right hΔ,
        (mul_eq_zero.mp (by linear_combination x₁ * h2 - x₂ * h1 :
          d * (x₁ * y₂ - x₂ * y₁) = 0)).resolve_right hΔ⟩
    obtain ⟨z₁, z₂, hev'⟩ := hK_decomp ⁅e₁, v'⁆
      (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right e₁ hv'K)
    let β := (z₁ * y₂ - z₂ * y₁) / (x₁ * y₂ - x₂ * y₁)
    let γ := (x₁ * z₂ - x₂ * z₁) / (x₁ * y₂ - x₂ * y₁)
    have h02 : ⁅e₁, v'⁆ = β • v + γ • v' := by
      have hΔ' : y₂ * x₁ - y₁ * x₂ ≠ 0 := fun h ↦ hΔ (by linear_combination h)
      rw [hev', hv_eq, hv'_eq, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul]
      have hz₁ : β * x₁ + γ * y₁ = z₁ := by dsimp only [β, γ]; field_simp; ring
      have hz₂ : β * x₂ + γ * y₂ = z₂ := by dsimp only [β, γ]; field_simp; ring
      calc z₁ • w₁ + z₂ • w₂ = (β * x₁ + γ * y₁) • w₁ + (β * x₂ + γ * y₂) • w₂ := by rw [hz₁, hz₂]
        _ = _ := by rw [add_smul, add_smul]; abel
    exact classify_dimTwo_cyclic hdim e₁ v v' he₁K hvK hv'K hli_vv rfl rfl β γ h02

/-- Nilpotent `dim_F(Leib(L)) = 1` subcase (`L₁` through `L₆(δ)`). -/
private theorem classify_dimOne_nilpotent (hdim : Module.finrank F L = 3)
    (hnonLie : ∃ x : L, ⁅x, x⁆ ≠ 0)
    (u₁ u₂ e₃ : L) (he₃K : e₃ ∈ LeftLeibnizAlgebra.leibnizKernel F L) (he₃0 : e₃ ≠ 0)
    (hquot : ∀ a b : F, a • u₁ + b • u₂ ∈ LeftLeibnizAlgebra.leibnizKernel F L → a = 0 ∧ b = 0)
    (d₁ d₂ p₃ q₃ : F)
    (hu₁₁ : ⁅u₁, u₁⁆ = d₁ • e₃) (hu₂₂ : ⁅u₂, u₂⁆ = d₂ • e₃)
    (hu₁₂ : ⁅u₁, u₂⁆ = p₃ • e₃) (hu₂₁ : ⁅u₂, u₁⁆ = q₃ • e₃)
    (hu₁₃ : ⁅u₁, e₃⁆ = 0) (hu₂₃ : ⁅u₂, e₃⁆ = 0) :
    SixteenTypeClassification F L := by
  let K := LeftLeibnizAlgebra.leibnizKernel F L
  have he₃_lie : ∀ z : L, ⁅e₃, z⁆ = 0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel he₃K
  have hquad : ∀ x y : F, ⁅x • u₁ + y • u₂, x • u₁ + y • u₂⁆ =
      (d₁ * x ^ 2 + (p₃ + q₃) * x * y + d₂ * y ^ 2) • e₃ := by
    intro x y
    simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie,
      LeftLeibnizAlgebra.lie_smul, hu₁₁, hu₂₂, hu₁₂, hu₂₁]
    module
  by_cases hiso : ∃ x₀ y₀ : F, (x₀ ≠ 0 ∨ y₀ ≠ 0) ∧
      d₁ * x₀ ^ 2 + (p₃ + q₃) * x₀ * y₀ + d₂ * y₀ ^ 2 = 0
  · rcases hiso with ⟨x₀, y₀, hxy₀, hQ₀⟩
    let z₂ := x₀ • u₁ + y₀ • u₂
    have hz₂₂ : ⁅z₂, z₂⁆ = 0 := by rw [hquad, hQ₀, zero_smul]
    have hz₂₃ : ⁅z₂, e₃⁆ = 0 := by
      simp [z₂, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, hu₁₃, hu₂₃]
    have hz₁₀_ex : ∃ (z₁₀ : L) (d₀ c₁₂ c₂₁ : F),
        ⁅z₁₀, e₃⁆ = 0 ∧ (∀ a b : F, a • z₁₀ + b • z₂ ∈ K → a = 0 ∧ b = 0) ∧
        ⁅z₁₀, z₁₀⁆ = d₀ • e₃ ∧ ⁅z₁₀, z₂⁆ = c₁₂ • e₃ ∧ ⁅z₂, z₁₀⁆ = c₂₁ • e₃ := by
      by_cases hx₀ : x₀ ≠ 0
      · refine ⟨u₂, d₂, x₀ * q₃ + y₀ * d₂, x₀ * p₃ + y₀ * d₂, hu₂₃, ?_, hu₂₂, ?_, ?_⟩
        · intro a b hmem
          have hm : (b * x₀) • u₁ + (a + b * y₀) • u₂ ∈ K := by
            convert hmem using 1; dsimp only [z₂]; module
          rcases hquot _ _ hm with ⟨h1, h2⟩
          have hb0 : b = 0 := (mul_eq_zero.mp h1).resolve_right hx₀
          exact ⟨by rw [hb0, zero_mul, add_zero] at h2; exact h2, hb0⟩
        · simp only [z₂, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.lie_smul, hu₂₁, hu₂₂]
          module
        · simp only [z₂, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, hu₁₂, hu₂₂]
          module
      · push Not at hx₀
        have hy₀ : y₀ ≠ 0 := hxy₀.resolve_left (not_not.mpr hx₀)
        refine ⟨u₁, d₁, x₀ * d₁ + y₀ * p₃, x₀ * d₁ + y₀ * q₃, hu₁₃, ?_, hu₁₁, ?_, ?_⟩
        · intro a b hmem
          have hm : a • u₁ + (b * y₀) • u₂ ∈ K := by
            convert hmem using 1; dsimp only [z₂]; rw [hx₀]; module
          rcases hquot _ _ hm with ⟨ha0, h2⟩
          exact ⟨ha0, (mul_eq_zero.mp h2).resolve_right hy₀⟩
        · simp only [z₂, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.lie_smul, hu₁₁, hu₁₂]
          module
        · simp only [z₂, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, hu₁₁, hu₂₁]
          module
    rcases hz₁₀_ex with ⟨z₁₀, d₀, c₁₂, c₂₁, hz₁₀₃, hquot₀, hd₀, hz₁₀₂, hz₂₁₀⟩
    have hz₁_ex : ∃ (z₁ : L) (s₀ : F),
        (∀ a b : F, a • z₁ + b • z₂ ∈ K → a = 0 ∧ b = 0) ∧
        ⁅z₁, e₃⁆ = 0 ∧ s₀ ≠ 0 ∧ ⁅z₁, z₁⁆ = s₀ • e₃ ∧
        ⁅z₁, z₂⁆ = c₁₂ • e₃ ∧ ⁅z₂, z₁⁆ = c₂₁ • e₃ := by
      by_cases hz0 : ⁅z₁₀, z₁₀⁆ ≠ 0
      · exact ⟨z₁₀, d₀, hquot₀, hz₁₀₃, fun h0 ↦ hz0 (by rw [hd₀, h0, zero_smul]),
          hd₀, hz₁₀₂, hz₂₁₀⟩
      · push Not at hz0
        have hsum_ne : ⁅z₁₀ + z₂, z₁₀ + z₂⁆ ≠ 0 := by
          intro hsum0
          have hcross0 : ⁅z₂, z₁₀⁆ + ⁅z₁₀, z₂⁆ = 0 := by
            simpa [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, hz0, hz₂₂] using hsum0
          let bL := basisOfLinearIndependentOfCardEqFinrank
            (linearIndependent_triple_of_quot he₃K he₃0 hquot₀) (by simp [hdim])
          rcases hnonLie with ⟨w, hw⟩; apply hw
          have hw_eq : w = bL.repr w 0 • z₁₀ + bL.repr w 1 • z₂ + bL.repr w 2 • e₃ := by
            simpa [bL, Fin.sum_univ_three, add_assoc] using (bL.sum_repr w).symm
          rw [hw_eq]
          simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie,
            LeftLeibnizAlgebra.lie_smul, he₃_lie, hz₁₀₃, hz₂₃, hz0, hz₂₂, smul_zero, add_zero,
            zero_add, smul_smul]
          rw [show bL.repr w 1 * bL.repr w 0 = bL.repr w 0 * bL.repr w 1 by ring, ← smul_add,
            hcross0, smul_zero]
        have hs₀ : ⁅z₁₀ + z₂, z₁₀ + z₂⁆ = (d₀ + c₁₂ + c₂₁) • e₃ := by
          simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, hd₀, hz₁₀₂, hz₂₁₀, hz₂₂,
            add_zero]
          module
        refine ⟨z₁₀ + z₂, d₀ + c₁₂ + c₂₁, ?_,
          by simp [LeftLeibnizRing.add_lie, hz₁₀₃, hz₂₃],
          fun h0 ↦ hsum_ne (by rw [hs₀, h0, zero_smul]), hs₀,
          by simp [LeftLeibnizRing.add_lie, hz₁₀₂, hz₂₂],
          by simp [LeftLeibnizRing.lie_add, hz₂₁₀, hz₂₂]⟩
        intro a b hm
        have hm' : a • z₁₀ + (a + b) • z₂ ∈ K := by convert hm using 1; module
        rcases hquot₀ _ _ hm' with ⟨ha0, hab0⟩
        exact ⟨ha0, by rw [ha0, zero_add] at hab0; exact hab0⟩
    rcases hz₁_ex with ⟨z₁, s₀, hz₁_quot, hz₁₃, hs₀_ne, hs₀, hz₁_z₂, hz₂_z₁⟩
    have hz₁₁_ne : ⁅z₁, z₁⁆ ≠ 0 := by rw [hs₀]; exact smul_ne_zero hs₀_ne he₃0
    let a₃ := ⁅z₁, z₁⁆
    have ha₃K : a₃ ∈ K := LeftLeibnizAlgebra.lie_self_mem_leibnizKernel z₁
    let b₁₂ := c₁₂ * s₀⁻¹
    let b₂₁ := c₂₁ * s₀⁻¹
    have hb₁₂ : ⁅z₁, z₂⁆ = b₁₂ • a₃ := by
      simp [b₁₂, a₃, hz₁_z₂, hs₀, smul_smul, inv_mul_cancel_right₀ hs₀_ne]
    have hb₂₁ : ⁅z₂, z₁⁆ = b₂₁ • a₃ := by
      simp [b₂₁, a₃, hz₂_z₁, hs₀, smul_smul, inv_mul_cancel_right₀ hs₀_ne]
    have hz₁_a₃ : ⁅z₁, a₃⁆ = 0 := by simp [a₃, hs₀, LeftLeibnizAlgebra.lie_smul, hz₁₃]
    have hz₂_a₃ : ⁅z₂, a₃⁆ = 0 := by simp [a₃, hs₀, LeftLeibnizAlgebra.lie_smul, hz₂₃]
    by_cases h12 : b₁₂ = 0
    · by_cases h21 : b₂₁ = 0
      · left
        exact mkEquiv_nilpDimOne hdim (hjacL1 F)
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
          (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
          (fun i k ↦ by fin_cases i <;> fin_cases k <;> rfl)
          1 0 0 0 ⟨rfl, rfl, rfl, rfl⟩
          z₁ z₂ a₃ ha₃K hz₁₁_ne hz₁_quot hz₁_a₃ hz₂_a₃
          (by simp [a₃]) (by simp [hb₁₂, h12])
          (by simp [hb₂₁, h21]) (by simp [hz₂₂])
      · right; left
        let a₂ := z₁ - b₂₁⁻¹ • z₂
        have hq₂ : ∀ a b : F, a • z₁ + b • a₂ ∈ K → a = 0 ∧ b = 0 := by
          intro a b hm
          have hm' : (a + b) • z₁ + (-(b * b₂₁⁻¹)) • z₂ ∈ K := by
            convert hm using 1; dsimp only [a₂]; module
          rcases hz₁_quot _ _ hm' with ⟨h1, h2⟩
          have hb0 : b = 0 :=
            (mul_eq_zero.mp (neg_eq_zero.mp h2)).resolve_right (inv_ne_zero h21)
          exact ⟨by rw [hb0, add_zero] at h1; exact h1, hb0⟩
        exact mkEquiv_nilpDimOne hdim (hjacL2 F)
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
          (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
          (fun i k ↦ by fin_cases i <;> fin_cases k <;> rfl)
          1 1 0 0 ⟨rfl, rfl, rfl, rfl⟩
          z₁ a₂ a₃ ha₃K hz₁₁_ne hq₂ hz₁_a₃
          (by simp [a₂, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, hz₁_a₃, hz₂_a₃])
          (by simp [a₃])
          (by simp [a₂, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul, hb₁₂, h12]; rfl)
          (by simp [a₂, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, hb₂₁, smul_smul,
              inv_mul_cancel₀ h21, a₃])
          (by simp [a₂, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub,
              LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hb₁₂, h12, hb₂₁, hz₂₂,
              smul_smul, inv_mul_cancel₀ h21, a₃])
    · by_cases h21 : b₂₁ = 0
      · right; left
        let a₂ := b₁₂⁻¹ • z₂
        have hq₂ : ∀ a b : F, a • z₁ + b • a₂ ∈ K → a = 0 ∧ b = 0 := by
          intro a b hm; rw [show b • a₂ = (b * b₁₂⁻¹) • z₂ by simp [a₂, smul_smul]] at hm
          rcases hz₁_quot _ _ hm with ⟨ha0, h2⟩
          exact ⟨ha0, (mul_eq_zero.mp h2).resolve_right (inv_ne_zero h12)⟩
        exact mkEquiv_nilpDimOne hdim (hjacL2 F)
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
          (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
          (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
          (fun i k ↦ by fin_cases i <;> fin_cases k <;> rfl)
          1 1 0 0 ⟨rfl, rfl, rfl, rfl⟩
          z₁ a₂ a₃ ha₃K hz₁₁_ne hq₂ hz₁_a₃
          (by simp [a₂, LeftLeibnizAlgebra.smul_lie, hz₂_a₃])
          (by simp [a₃])
          (by simp [a₂, LeftLeibnizAlgebra.lie_smul, hb₁₂, smul_smul, inv_mul_cancel₀ h12])
          (by simp [a₂, LeftLeibnizAlgebra.smul_lie, hb₂₁, h21])
          (by simp [a₂, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hz₂₂])
      · let a₂ := b₂₁⁻¹ • z₂
        let α := b₁₂ * b₂₁⁻¹
        have hα0 : α ≠ 0 := mul_ne_zero h12 (inv_ne_zero h21)
        have hq₂ : ∀ a b : F, a • z₁ + b • a₂ ∈ K → a = 0 ∧ b = 0 := by
          intro a b hm; rw [show b • a₂ = (b * b₂₁⁻¹) • z₂ by simp [a₂, smul_smul]] at hm
          rcases hz₁_quot _ _ hm with ⟨ha0, h2⟩
          exact ⟨ha0, (mul_eq_zero.mp h2).resolve_right (inv_ne_zero h21)⟩
        by_cases hα1 : α = -1
        · right; right; right; left
          exact mkEquiv_nilpDimOne hdim (hjacL4 F)
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
            (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
            (fun i k ↦ by fin_cases i <;> fin_cases k <;> rfl)
            1 (-1) 1 0 ⟨rfl, rfl, rfl, rfl⟩
            z₁ a₂ a₃ ha₃K hz₁₁_ne hq₂ hz₁_a₃
            (by simp [a₂, LeftLeibnizAlgebra.smul_lie, hz₂_a₃])
            (by simp [a₃])
            (by
              simp only [a₂, LeftLeibnizAlgebra.lie_smul, hb₁₂, smul_smul]
              rw [show b₂₁⁻¹ * b₁₂ = α by dsimp only [α]; ring, hα1])
            (by simp [a₂, LeftLeibnizAlgebra.smul_lie, hb₂₁, smul_smul, inv_mul_cancel₀ h21])
            (by simp [a₂, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hz₂₂])
        · right; right; left
          refine ⟨α, hα0, hα1, mkEquiv_nilpDimOne hdim (hjacL3 α)
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
            (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
            (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
            (fun i k ↦ by fin_cases i <;> fin_cases k <;> rfl)
            1 α 1 0 ⟨rfl, rfl, rfl, rfl⟩
            z₁ a₂ a₃ ha₃K hz₁₁_ne hq₂ hz₁_a₃
            (by simp [a₂, LeftLeibnizAlgebra.smul_lie, hz₂_a₃])
            (by simp [a₃])
            (by
              simp only [a₂, LeftLeibnizAlgebra.lie_smul, hb₁₂, smul_smul]
              rw [show b₂₁⁻¹ * b₁₂ = α by dsimp only [α]; ring])
            (by simp [a₂, LeftLeibnizAlgebra.smul_lie, hb₂₁, smul_smul, inv_mul_cancel₀ h21])
            (by simp [a₂, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hz₂₂])⟩
  · push Not at hiso
    have hd₁_ne : d₁ ≠ 0 := by
      have h10 := hiso 1 0 (.inl one_ne_zero); simpa using h10
    let a₃ := d₁ • e₃
    have ha₃K : a₃ ∈ K := K.smul_mem _ he₃K
    have ha₃0 : a₃ ≠ 0 := smul_ne_zero hd₁_ne he₃0
    let c₂₁ := q₃ * d₁⁻¹
    let v₂ := u₂ - c₂₁ • u₁
    have hq_v₂ : ∀ a b : F, a • u₁ + b • v₂ ∈ K → a = 0 ∧ b = 0 := by
      intro a b hm
      have hm' : (a - b * c₂₁) • u₁ + b • u₂ ∈ K := by
        convert hm using 1; dsimp only [v₂]; module
      rcases hquot _ _ hm' with ⟨h1, hb0⟩
      exact ⟨by rw [hb0, zero_mul, sub_zero] at h1; exact h1, hb0⟩
    have hv₂_u₁ : ⁅v₂, u₁⁆ = 0 := by
      simp [v₂, c₂₁, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, hu₂₁, hu₁₁,
        smul_smul, inv_mul_cancel_right₀ hd₁_ne]
    let s := (p₃ - c₂₁ * d₁) * d₁⁻¹
    let t := (d₂ - (p₃ + q₃) * c₂₁ + d₁ * c₂₁ ^ 2) * d₁⁻¹
    have hu₁_v₂ : ⁅u₁, v₂⁆ = s • a₃ := by
      simp only [v₂, s, a₃, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul, hu₁₂, hu₁₁,
        smul_smul, ← sub_smul]; congr 1; field_simp
    have hv₂_v₂ : ⁅v₂, v₂⁆ = t • a₃ := by
      have h := hquad (-c₂₁) 1
      have hexp : (-c₂₁) • u₁ + (1 : F) • u₂ = v₂ := by dsimp only [v₂]; module
      rw [hexp] at h; rw [h]; simp only [t, a₃, smul_smul]; congr 1; field_simp; ring
    have hno_root : ∀ x : F, x ^ 2 + s * x + t ≠ 0 := by
      intro x hx
      have hvec : ⁅(x - c₂₁) • u₁ + (1 : F) • u₂, (x - c₂₁) • u₁ + (1 : F) • u₂⁆ =
          (x ^ 2 + s * x + t) • a₃ := by
        have hw : (x - c₂₁) • u₁ + (1 : F) • u₂ = x • u₁ + v₂ := by dsimp only [v₂]; module
        rw [hw]
        simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie,
          LeftLeibnizAlgebra.lie_smul, show ⁅u₁, u₁⁆ = a₃ from hu₁₁, hu₁_v₂, hv₂_u₁, hv₂_v₂]
        module
      rw [hquad] at hvec
      exact hiso (x - c₂₁) 1 (.inr one_ne_zero)
        (eq_of_smul_eq_smul he₃0 (by rw [hvec, hx, zero_smul, zero_smul]))
    have hu₁_a₃ : ⁅u₁, a₃⁆ = 0 := by simp [a₃, LeftLeibnizAlgebra.lie_smul, hu₁₃]
    have hv₂_a₃ : ⁅v₂, a₃⁆ = 0 := by
      simp [v₂, a₃, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie,
        LeftLeibnizAlgebra.lie_smul, hu₁₃, hu₂₃]
    by_cases hs0 : s = 0
    · right; right; right; right; left
      have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.C t) := by
        have heq : (Polynomial.X ^ 2 + Polynomial.C t : Polynomial F) =
            Polynomial.X ^ 2 + Polynomial.C 0 * Polynomial.X + Polynomial.C t := by simp
        rw [heq]; refine irreducible_quadratic_of_no_root fun x ↦ ?_
        simpa [hs0] using hno_root x
      exact ⟨t, hirr, mkEquiv_nilpDimOne hdim (hjacL5 t)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
        (fun i k ↦ by fin_cases i <;> fin_cases k <;> rfl)
        1 0 0 t ⟨rfl, rfl, rfl, rfl⟩
        u₁ v₂ a₃ ha₃K ha₃0 hq_v₂ hu₁_a₃ hv₂_a₃
        (by simp [a₃, hu₁₁]) (by simp [hu₁_v₂, hs0])
        (by simp [hv₂_u₁]) (by simp [hv₂_v₂])⟩
    · right; right; right; right; right; left
      let a₂ := s⁻¹ • v₂; let δ := s⁻¹ ^ 2 * t
      have hq_a₂ : ∀ a b : F, a • u₁ + b • a₂ ∈ K → a = 0 ∧ b = 0 := by
        intro a b hm; rw [show b • a₂ = (b * s⁻¹) • v₂ by simp [a₂, smul_smul]] at hm
        rcases hq_v₂ _ _ hm with ⟨ha0, h2⟩
        exact ⟨ha0, (mul_eq_zero.mp h2).resolve_right (inv_ne_zero hs0)⟩
      have hirr : Irreducible (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ) := by
        have heq : (Polynomial.X ^ 2 + Polynomial.X + Polynomial.C δ : Polynomial F) =
            Polynomial.X ^ 2 + Polynomial.C 1 * Polynomial.X + Polynomial.C δ := by simp
        rw [heq]; refine irreducible_quadratic_of_no_root fun x ↦ ?_
        intro hx
        apply hno_root (s * x)
        have hscale : (s * x) ^ 2 + s * (s * x) + t = s ^ 2 * (x ^ 2 + 1 * x + δ) := by
          dsimp only [δ]; field_simp
        rw [hscale, hx, mul_zero]
      exact ⟨δ, hirr, mkEquiv_nilpDimOne hdim (hjacL6 δ)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
        (fun i k ↦ by fin_cases i <;> fin_cases k <;> rfl)
        1 1 0 δ ⟨rfl, rfl, rfl, rfl⟩
        u₁ a₂ a₃ ha₃K ha₃0 hq_a₂ hu₁_a₃
        (by simp [a₂, LeftLeibnizAlgebra.smul_lie, hv₂_a₃])
        (by simp [a₃, hu₁₁])
        (by simp [a₂, LeftLeibnizAlgebra.lie_smul, hu₁_v₂, smul_smul, inv_mul_cancel₀ hs0])
        (by simp [a₂, LeftLeibnizAlgebra.smul_lie, hv₂_u₁])
        (by simp only [a₂, δ, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul,
              hv₂_v₂]; module)⟩

/-- Non-central abelian-quotient `dim_F(Leib(L)) = 1` subcase (`L₉`). -/
private theorem classify_dimOne_L9 (hdim : Module.finrank F L = 3)
    (u₁ u₂ e₃ : L) (he₃K : e₃ ∈ LeftLeibnizAlgebra.leibnizKernel F L) (he₃0 : e₃ ≠ 0)
    (hquot : ∀ a b : F, a • u₁ + b • u₂ ∈ LeftLeibnizAlgebra.leibnizKernel F L → a = 0 ∧ b = 0)
    (d₁ d₂ p₃ q₃ r₁ r₂ : F) (hr : ¬ (r₁ = 0 ∧ r₂ = 0))
    (hu₁₁ : ⁅u₁, u₁⁆ = d₁ • e₃) (hu₂₂ : ⁅u₂, u₂⁆ = d₂ • e₃)
    (hu₁₂ : ⁅u₁, u₂⁆ = p₃ • e₃) (hu₂₁ : ⁅u₂, u₁⁆ = q₃ • e₃)
    (hu₁₃ : ⁅u₁, e₃⁆ = r₁ • e₃) (hu₂₃ : ⁅u₂, e₃⁆ = r₂ • e₃) :
    SixteenTypeClassification F L := by
  let K := LeftLeibnizAlgebra.leibnizKernel F L
  have he₃_lie : ∀ z : L, ⁅e₃, z⁆ = 0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel he₃K
  have hex : ∃ w₁ w₂ : L, (∀ a b : F, a • w₁ + b • w₂ ∈ K → a = 0 ∧ b = 0) ∧
      ⁅w₁, e₃⁆ = e₃ ∧ ⁅w₂, e₃⁆ = 0 ∧
      (∃ m₀₀ m₀₁ m₁₀ m₁₁ : F, ⁅w₁, w₁⁆ = m₀₀ • e₃ ∧ ⁅w₁, w₂⁆ = m₀₁ • e₃ ∧
        ⁅w₂, w₁⁆ = m₁₀ • e₃ ∧ ⁅w₂, w₂⁆ = m₁₁ • e₃) := by
    by_cases hr₁ : r₁ ≠ 0
    · let w₁ := r₁⁻¹ • u₁; let w₂ := u₂ - (r₂ * r₁⁻¹) • u₁
      refine ⟨w₁, w₂, ?_, ?_, ?_, r₁⁻¹ ^ 2 * d₁, r₁⁻¹ * p₃ - r₁⁻¹ ^ 2 * r₂ * d₁,
        r₁⁻¹ * q₃ - r₁⁻¹ ^ 2 * r₂ * d₁,
        d₂ - r₂ * r₁⁻¹ * (p₃ + q₃) + (r₂ * r₁⁻¹) ^ 2 * d₁, ?_, ?_, ?_, ?_⟩
      · intro a b hm
        have hm' : ((a - b * r₂) * r₁⁻¹) • u₁ + b • u₂ ∈ K := by
          convert hm using 1; dsimp only [w₁, w₂]; module
        rcases hquot _ _ hm' with ⟨h1, hb0⟩
        have ha0 : a = 0 := by
          rw [hb0, zero_mul, sub_zero] at h1
          exact (mul_eq_zero.mp h1).resolve_right (inv_ne_zero hr₁)
        exact ⟨ha0, hb0⟩
      · simp [w₁, LeftLeibnizAlgebra.smul_lie, hu₁₃, smul_smul, inv_mul_cancel₀ hr₁]
      · simp [w₂, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, hu₁₃, hu₂₃, smul_smul,
          inv_mul_cancel_right₀ hr₁]
      · simp only [w₁, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hu₁₁]; module
      · simp only [w₁, w₂, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.smul_lie,
          LeftLeibnizAlgebra.lie_smul, hu₁₂, hu₁₁]; module
      · simp only [w₁, w₂, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie,
          LeftLeibnizAlgebra.lie_smul, hu₂₁, hu₁₁]; module
      · simp only [w₂, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub,
          LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hu₂₂, hu₂₁, hu₁₂, hu₁₁]
        module
    · push Not at hr₁
      have hr₂ : r₂ ≠ 0 := fun h0 ↦ hr ⟨hr₁, h0⟩
      let w₁ := r₂⁻¹ • u₂; let w₂ := u₁
      refine ⟨w₁, w₂, ?_, ?_, hu₁₃.trans (by simp [hr₁]), r₂⁻¹ ^ 2 * d₂, r₂⁻¹ * q₃, r₂⁻¹ * p₃, d₁,
        ?_, ?_, ?_, hu₁₁⟩
      · intro a b hm
        have hm' : b • u₁ + (a * r₂⁻¹) • u₂ ∈ K := by
          convert hm using 1; dsimp only [w₁, w₂]; module
        rcases hquot _ _ hm' with ⟨hb0, h2⟩
        exact ⟨(mul_eq_zero.mp h2).resolve_right (inv_ne_zero hr₂), hb0⟩
      · simp [w₁, LeftLeibnizAlgebra.smul_lie, hu₂₃, smul_smul, inv_mul_cancel₀ hr₂]
      · simp only [w₁, LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, hu₂₂]; module
      · simp [w₁, w₂, LeftLeibnizAlgebra.smul_lie, hu₂₁, smul_smul]
      · simp [w₁, w₂, LeftLeibnizAlgebra.lie_smul, hu₁₂, smul_smul]
  rcases hex with ⟨w₁, w₂, hqw, hw₁₃, hw₂₃, m₀₀, m₀₁, m₁₀, m₁₁, hw₁₁, hw₁₂, hw₂₁, hw₂₂⟩
  have hm₁₀ : m₁₀ = 0 := by
    have hj := LeftLeibnizRing.leibniz_lie w₁ w₂ w₁
    simp only [hw₂₁, hw₁₂, hw₁₁, hw₁₃, hw₂₃, he₃_lie, LeftLeibnizAlgebra.lie_smul,
      LeftLeibnizAlgebra.smul_lie, smul_zero, add_zero] at hj
    exact eq_of_smul_eq_smul he₃0 (hj.trans (zero_smul F e₃).symm)
  have hm₁₁ : m₁₁ = 0 := by
    have hj := LeftLeibnizRing.leibniz_lie w₁ w₂ w₂
    simp only [hw₂₂, hw₁₂, hw₁₃, hw₂₃, he₃_lie, LeftLeibnizAlgebra.lie_smul,
      LeftLeibnizAlgebra.smul_lie, smul_zero, add_zero] at hj
    exact eq_of_smul_eq_smul he₃0 (hj.trans (zero_smul F e₃).symm)
  let a₁ := w₁ + (1 - m₀₀) • e₃; let a₂ := w₂ - m₀₁ • e₃
  have hqa : ∀ a b : F, a • a₁ + b • a₂ ∈ K → a = 0 ∧ b = 0 := by
    intro a b hm
    have hm' : a • w₁ + b • w₂ ∈ K := by
      have heq : a • w₁ + b • w₂ = (a • a₁ + b • a₂) -
          (a * (1 - m₀₀) - b * m₀₁) • e₃ := by dsimp only [a₁, a₂]; module
      rw [heq]; exact K.sub_mem hm (K.smul_mem _ he₃K)
    exact hqw a b hm'
  right; right; right; right; right; right; right; right; left
  exact mkEquiv_nonNilpDimOne hdim (hjacL9 F)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
    (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
    (fun k ↦ by fin_cases k <;> rfl) rfl rfl rfl rfl rfl
    1 0 1 0 0 ⟨rfl, rfl, rfl, rfl, rfl⟩
    a₁ a₂ e₃ he₃K he₃0 hqa
    (by simp [a₁, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
        LeftLeibnizAlgebra.lie_smul, he₃_lie, hw₁₁, hw₁₃, ← add_smul])
    (by simp [a₁, a₂, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_sub,
        LeftLeibnizAlgebra.lie_smul, he₃_lie, hw₁₂, hw₁₃])
    (by simp [a₁, LeftLeibnizRing.add_lie, he₃_lie, hw₁₃])
    (by simp [a₁, a₂, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_add,
        LeftLeibnizAlgebra.lie_smul, he₃_lie, hw₂₁, hm₁₀, hw₂₃])
    (by simp [a₂, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub,
        LeftLeibnizAlgebra.lie_smul, he₃_lie, hw₂₂, hm₁₁, hw₂₃])
    (by simp [a₂, LeftLeibnizRing.sub_lie, he₃_lie, hw₂₃])

/-- Non-abelian quotient `dim_F(Leib(L)) = 1` subcase (`L₇`, `L₈(λ)`, `L₁₀(r)`, `L₁₁`). -/
private theorem classify_dimOne_nonabelian (hdim : Module.finrank F L = 3)
    (hnonLie : ∃ x : L, ⁅x, x⁆ ≠ 0)
    (u₁ u₂ e₃ : L) (he₃K : e₃ ∈ LeftLeibnizAlgebra.leibnizKernel F L) (he₃0 : e₃ ≠ 0)
    (hK_span : ∀ w ∈ LeftLeibnizAlgebra.leibnizKernel F L, ∃ c : F, w = c • e₃)
    (hquot : ∀ a b : F, a • u₁ + b • u₂ ∈ LeftLeibnizAlgebra.leibnizKernel F L → a = 0 ∧ b = 0)
    (d₁ p₁ p₂ p₃ q₃ : F) (hp : ¬ (p₁ = 0 ∧ p₂ = 0))
    (hu₁₁ : ⁅u₁, u₁⁆ = d₁ • e₃)
    (hu₁₂ : ⁅u₁, u₂⁆ = p₁ • u₁ + p₂ • u₂ + p₃ • e₃)
    (hu₂₁ : ⁅u₂, u₁⁆ = (-p₁) • u₁ + (-p₂) • u₂ + q₃ • e₃) :
    SixteenTypeClassification F L := by
  let K := LeftLeibnizAlgebra.leibnizKernel F L
  have he₃_lie : ∀ z : L, ⁅e₃, z⁆ = 0 := LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel he₃K
  have hex_g : ∃ (g₁ g₂₀ : L) (c : F), (∀ a b : F, a • g₁ + b • g₂₀ ∈ K → a = 0 ∧ b = 0) ∧
      ⁅g₁, g₂₀⁆ = g₂₀ + c • e₃ := by
    let g₂₀ := p₁ • u₁ + p₂ • u₂
    by_cases hp₂ : p₂ ≠ 0
    · let g₁ := p₂⁻¹ • u₁
      refine ⟨g₁, g₂₀, p₂⁻¹ * p₁ * d₁ + p₃, ?_, ?_⟩
      · intro a b hm
        have hm' : (a * p₂⁻¹ + b * p₁) • u₁ + (b * p₂) • u₂ ∈ K := by
          convert hm using 1; dsimp only [g₁, g₂₀]; module
        rcases hquot _ _ hm' with ⟨h1, h2⟩
        have hb0 : b = 0 := (mul_eq_zero.mp h2).resolve_right hp₂
        rw [hb0, zero_mul, add_zero] at h1
        exact ⟨(mul_eq_zero.mp h1).resolve_right (inv_ne_zero hp₂), hb0⟩
      · simp only [g₁, g₂₀, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie,
          LeftLeibnizAlgebra.lie_smul, hu₁₁, hu₁₂, smul_add, smul_smul]
        have h1 : p₂ * (p₂⁻¹ * p₁) = p₁ := by field_simp
        have h2 : p₂ * (p₂⁻¹ * p₂) = p₂ := by field_simp
        have h3 : p₂ * (p₂⁻¹ * p₃) = p₃ := by field_simp
        rw [h1, h2, h3]; module
    · push Not at hp₂
      have hp₁ : p₁ ≠ 0 := fun h0 ↦ hp ⟨h0, hp₂⟩
      let g₁ := (-p₁⁻¹) • u₂
      refine ⟨g₁, g₂₀, -q₃, ?_, ?_⟩
      · intro a b hm
        have hm' : (b * p₁) • u₁ + (-a * p₁⁻¹) • u₂ ∈ K := by
          convert hm using 1; dsimp only [g₁, g₂₀]; rw [hp₂]; module
        rcases hquot _ _ hm' with ⟨h1, h2⟩
        exact ⟨neg_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right (inv_ne_zero hp₁)),
          (mul_eq_zero.mp h1).resolve_right hp₁⟩
      · simp only [g₁, g₂₀, hp₂, zero_smul, add_zero, LeftLeibnizAlgebra.smul_lie,
          LeftLeibnizAlgebra.lie_smul, hu₂₁, neg_zero, smul_add, smul_smul]
        have h1 : p₁ * (-p₁⁻¹ * -p₁) = p₁ := by field_simp
        have h2 : p₁ * (-p₁⁻¹ * q₃) = -q₃ := by field_simp
        rw [h1, h2]
  rcases hex_g with ⟨g₁, g₂₀, c, hqg₀, hg₁₂₀⟩
  obtain ⟨d_sum, hd_sum⟩ := hK_span (⁅g₁, g₂₀⁆ + ⁅g₂₀, g₁⁆)
    (LeftLeibnizAlgebra.lie_add_swap_mem_leibnizKernel g₁ g₂₀)
  let d := d_sum - c
  have hg₂₀₁ : ⁅g₂₀, g₁⁆ = -g₂₀ + d • e₃ := by
    have h1 : ⁅g₂₀, g₁⁆ = (⁅g₁, g₂₀⁆ + ⁅g₂₀, g₁⁆) - ⁅g₁, g₂₀⁆ := by abel
    rw [h1, hd_sum, hg₁₂₀]; dsimp only [d]; module
  obtain ⟨α, hg₁₁⟩ := hK_span ⁅g₁, g₁⁆ (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel g₁)
  obtain ⟨β, hg₂₀₂₀⟩ := hK_span ⁅g₂₀, g₂₀⁆ (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel g₂₀)
  obtain ⟨r, hg₁₃⟩ := hK_span ⁅g₁, e₃⁆ (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right g₁ he₃K)
  obtain ⟨s, hg₂₀₃⟩ := hK_span ⁅g₂₀, e₃⁆ (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right g₂₀ he₃K)
  have hs0 : s = 0 := by
    have hj := LeftLeibnizRing.leibniz_lie g₁ g₂₀ e₃
    rw [hg₂₀₃, LeftLeibnizAlgebra.lie_smul, hg₁₃, hg₁₂₀, LeftLeibnizRing.add_lie,
      LeftLeibnizAlgebra.smul_lie, he₃_lie, smul_zero, add_zero, hg₂₀₃,
      LeftLeibnizAlgebra.lie_smul, hg₂₀₃, smul_smul, smul_smul] at hj
    have hj' : (s * r) • e₃ = (s + r * s) • e₃ := by rw [hj]; module
    have hsr : s * r = s + r * s := eq_of_smul_eq_smul he₃0 hj'
    linear_combination -hsr
  have hg₂₀₃' : ⁅g₂₀, e₃⁆ = 0 := by rw [hg₂₀₃, hs0, zero_smul]
  have hcd : d * r - c = d := by
    have hj := LeftLeibnizRing.leibniz_lie g₁ g₂₀ g₁
    rw [hg₂₀₁, LeftLeibnizRing.lie_add, LeftLeibnizRing.lie_neg, hg₁₂₀,
      LeftLeibnizAlgebra.lie_smul, hg₁₃, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie,
      he₃_lie, smul_zero, add_zero, hg₂₀₁, hg₁₁, LeftLeibnizAlgebra.lie_smul, hg₂₀₃',
      smul_zero, add_zero, smul_smul] at hj
    have he₃_eq : (d * r - c) • e₃ = d • e₃ := by
      have hsub : (-g₂₀ + d • e₃) - (-g₂₀ + d • e₃) = 0 := sub_self _
      have h2 : (d * r - c) • e₃ - d • e₃ =
          (-(g₂₀ + c • e₃) + (d * r) • e₃) - (-g₂₀ + d • e₃) := by module
      exact sub_eq_zero.mp (h2.trans (by rw [hj]; exact hsub))
    exact eq_of_smul_eq_smul he₃0 he₃_eq
  let g₂ := g₂₀ - d • e₃
  have hqg : ∀ a b : F, a • g₁ + b • g₂ ∈ K → a = 0 ∧ b = 0 := by
    intro a b hm
    have hm' : a • g₁ + b • g₂₀ ∈ K := by
      have heq : a • g₁ + b • g₂₀ = (a • g₁ + b • g₂) + (b * d) • e₃ := by
        dsimp only [g₂]; module
      rw [heq]; exact K.add_mem hm (K.smul_mem _ he₃K)
    exact hqg₀ a b hm'
  have hg₁₂ : ⁅g₁, g₂⁆ = g₂ := by
    simp only [g₂, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul, hg₁₂₀, hg₁₃, smul_smul]
    have hc_eq : c • e₃ - (d * r) • e₃ = -(d • e₃) := by
      rw [← sub_smul, show c - d * r = -d by linear_combination -hcd, neg_smul]
    calc g₂₀ + c • e₃ - (d * r) • e₃ = g₂₀ + (c • e₃ - (d * r) • e₃) := by abel
      _ = g₂₀ - d • e₃ := by rw [hc_eq, sub_eq_add_neg]
  have hg₂₁ : ⁅g₂, g₁⁆ = -g₂ := by
    simp only [g₂, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, he₃_lie, smul_zero,
      sub_zero, hg₂₀₁]; abel
  have hg₂₃ : ⁅g₂, e₃⁆ = 0 := by
    simp [g₂, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, he₃_lie, hg₂₀₃']
  have hg₂₂ : ⁅g₂, g₂⁆ = β • e₃ := by
    simp [g₂, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.smul_lie,
      LeftLeibnizAlgebra.lie_smul, he₃_lie, hg₂₀₃', hg₂₀₂₀]
  have hrβ : (r - 2) * β = 0 := by
    have hj := LeftLeibnizRing.leibniz_lie g₁ g₂ g₂
    rw [hg₂₂, LeftLeibnizAlgebra.lie_smul, hg₁₃, hg₁₂, hg₂₂, smul_smul, ← add_smul] at hj
    have heq := eq_of_smul_eq_smul he₃0 hj
    linear_combination heq
  by_cases hβ0 : β = 0
  · by_cases hr0 : r = 0
    · have hα_ne : α ≠ 0 := by
        intro hα0
        let bL := basisOfLinearIndependentOfCardEqFinrank
          (linearIndependent_triple_of_quot he₃K he₃0 hqg) (by simp [hdim])
        rcases hnonLie with ⟨w, hw⟩; apply hw
        have hw_eq : w = bL.repr w 0 • g₁ + bL.repr w 1 • g₂ + bL.repr w 2 • e₃ := by
          simpa [bL, Fin.sum_univ_three, add_assoc] using (bL.sum_repr w).symm
        rw [hw_eq]
        simp only [LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.smul_lie,
          LeftLeibnizAlgebra.lie_smul, he₃_lie, hg₁₁, hα0, hg₁₂, hg₂₁, hg₂₂, hβ0, hg₁₃, hr0,
          hg₂₃, zero_smul, smul_zero, add_zero, zero_add, smul_neg, smul_smul]
        rw [show bL.repr w 1 * bL.repr w 0 = bL.repr w 0 * bL.repr w 1 by ring, neg_add_cancel]
      let a₃ := α • e₃
      right; right; right; right; right; right; left
      exact mkEquiv_nonNilpDimOne hdim (hjacL7 F)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
        (fun k ↦ by fin_cases k <;> rfl) rfl rfl rfl rfl rfl
        1 1 0 (-1) 0 ⟨rfl, rfl, rfl, rfl, rfl⟩
        g₁ g₂ a₃ (K.smul_mem _ he₃K) (smul_ne_zero hα_ne he₃0) hqg
        (by simp [a₃, hg₁₁]) (by simp [hg₁₂])
        (by simp [a₃, LeftLeibnizAlgebra.lie_smul, hg₁₃, hr0])
        (by simp [hg₂₁]) (by simp [hg₂₂, hβ0])
        (by simp [a₃, LeftLeibnizAlgebra.lie_smul, hg₂₃])
    · let a₁ := g₁ + ((1 - α) * r⁻¹) • e₃
      have hqa : ∀ a b : F, a • a₁ + b • g₂ ∈ K → a = 0 ∧ b = 0 := by
        intro a b hm
        have hm' : a • g₁ + b • g₂ ∈ K := by
          have heq : a • g₁ + b • g₂ = (a • a₁ + b • g₂) - (a * ((1 - α) * r⁻¹)) • e₃ := by
            dsimp only [a₁]; module
          rw [heq]; exact K.sub_mem hm (K.smul_mem _ he₃K)
        exact hqg a b hm'
      right; right; right; right; right; right; right; right; right; left
      refine ⟨r, hr0, mkEquiv_nonNilpDimOne hdim (hjacL10 r)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
        (fun k ↦ by fin_cases k <;> rfl) rfl rfl rfl rfl rfl
        1 1 r (-1) 0 ⟨rfl, rfl, rfl, rfl, rfl⟩
        a₁ g₂ e₃ he₃K he₃0 hqa ?_ ?_ ?_ ?_ ?_ hg₂₃⟩
      · simp only [a₁, LeftLeibnizRing.add_lie, LeftLeibnizRing.lie_add,
          LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, he₃_lie, smul_zero, add_zero,
          hg₁₁, hg₁₃, smul_smul, ← add_smul]
        congr 1; field_simp; ring
      · simp [a₁, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, he₃_lie, hg₁₂]
      · simp [a₁, LeftLeibnizRing.add_lie, LeftLeibnizAlgebra.smul_lie, he₃_lie, hg₁₃]
      · simp [a₁, LeftLeibnizRing.lie_add, LeftLeibnizAlgebra.lie_smul, hg₂₁, hg₂₃]
      · simp [hg₂₂, hβ0]
  · have hr2 : r = 2 := sub_eq_zero.mp ((mul_eq_zero.mp hrβ).resolve_right hβ0)
    let a₃ := β • e₃
    have ha₃K : a₃ ∈ K := K.smul_mem _ he₃K
    have ha₃0 : a₃ ≠ 0 := smul_ne_zero hβ0 he₃0
    by_cases h2 : (2 : F) = 0
    · let hchar2 : CharP F 2 := CharTwo.of_one_ne_zero_of_two_eq_zero one_ne_zero h2
      let lam := α * β⁻¹
      right; right; right; right; right; right; right; left
      refine ⟨hchar2, lam, mkEquiv_nonNilpDimOne hdim (hjacL8 lam)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
        (fun k ↦ by fin_cases k <;> rfl) rfl rfl rfl rfl rfl
        lam 1 0 1 1 ⟨rfl, rfl, rfl, rfl, rfl⟩
        g₁ g₂ a₃ ha₃K ha₃0 hqg ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp [a₃, lam, hg₁₁, smul_smul, inv_mul_cancel_right₀ hβ0]
      · simp [hg₁₂]
      · simp [a₃, LeftLeibnizAlgebra.lie_smul, hg₁₃, hr2, h2]
      · have hneg1 : (-1 : F) = 1 := by linear_combination -h2
        rw [hg₂₁, ← neg_one_smul F g₂, hneg1]
      · simp [a₃, hg₂₂]
      · simp [a₃, LeftLeibnizAlgebra.lie_smul, hg₂₃]
    · let a₁ := g₁ - (α * 2⁻¹) • e₃
      have hqa : ∀ a b : F, a • a₁ + b • g₂ ∈ K → a = 0 ∧ b = 0 := by
        intro a b hm
        have hm' : a • g₁ + b • g₂ ∈ K := by
          have heq : a • g₁ + b • g₂ = (a • a₁ + b • g₂) + (a * (α * 2⁻¹)) • e₃ := by
            dsimp only [a₁]; module
          rw [heq]; exact K.add_mem hm (K.smul_mem _ he₃K)
        exact hqg a b hm'
      right; right; right; right; right; right; right; right; right; right; left
      refine ⟨h2, mkEquiv_nonNilpDimOne hdim (hjacL11 F)
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> rfl)
        (fun j k ↦ by fin_cases j <;> fin_cases k <;> rfl)
        (fun k ↦ by fin_cases k <;> rfl) rfl rfl rfl rfl rfl
        0 1 2 (-1) 1 ⟨rfl, rfl, rfl, rfl, rfl⟩
        a₁ g₂ a₃ ha₃K ha₃0 hqa ?_ ?_ ?_ ?_ ?_ ?_⟩
      · simp only [a₁, LeftLeibnizRing.sub_lie, LeftLeibnizRing.lie_sub,
          LeftLeibnizAlgebra.smul_lie, LeftLeibnizAlgebra.lie_smul, he₃_lie, smul_zero, sub_zero,
          hg₁₁, hg₁₃, hr2, smul_smul, zero_smul]
        rw [inv_mul_cancel_right₀ h2, sub_self]
      · simp [a₁, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie, he₃_lie, hg₁₂]
      · simp only [a₁, a₃, LeftLeibnizRing.sub_lie, LeftLeibnizAlgebra.smul_lie,
          LeftLeibnizAlgebra.lie_smul, he₃_lie, smul_zero, sub_zero, hg₁₃, hr2, smul_smul]
        rw [mul_comm]
      · simp [a₁, LeftLeibnizRing.lie_sub, LeftLeibnizAlgebra.lie_smul, hg₂₁, hg₂₃]
      · simp [a₃, hg₂₂]
      · simp [a₃, LeftLeibnizAlgebra.lie_smul, hg₂₃]

/-- Classification when `dim_F(Leib(L)) = 1` (`L₁` through `L₁₁`). -/
private theorem classify_dimOne (hdim : Module.finrank F L = 3)
    (hnonLie : ∃ x : L, ⁅x, x⁆ ≠ 0)
    (hK1 : Module.finrank F (LeftLeibnizAlgebra.leibnizKernel F L) = 1) :
    SixteenTypeClassification F L := by
  have : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  let K := LeftLeibnizAlgebra.leibnizKernel F L
  let bK : Module.Basis (Fin 1) F K := Module.finBasisOfFinrankEq F K hK1
  let e₃ : L := (bK 0).1
  have he₃K : e₃ ∈ K := (bK 0).2
  have he₃0 : e₃ ≠ 0 := fun h0 ↦ bK.ne_zero 0 (Subtype.ext h0)
  have hK_span : ∀ w ∈ K, ∃ c : F, w = c • e₃ := fun w hw ↦
    ⟨bK.repr ⟨w, hw⟩ 0, congrArg Subtype.val (by simpa using (bK.sum_repr ⟨w, hw⟩).symm)⟩
  have hQ2 : Module.finrank F (L ⧸ K) = 2 := by
    have hadd := Submodule.finrank_quotient_add_finrank K
    rw [show Module.finrank F K = 1 from hK1, hdim] at hadd; omega
  let bQ : Module.Basis (Fin 2) F (L ⧸ K) := Module.finBasisOfFinrankEq F (L ⧸ K) hQ2
  obtain ⟨u₁, hu₁⟩ := Submodule.Quotient.mk_surjective K (bQ 0)
  obtain ⟨u₂, hu₂⟩ := Submodule.Quotient.mk_surjective K (bQ 1)
  have hquot : ∀ a b : F, a • u₁ + b • u₂ ∈ K → a = 0 ∧ b = 0 := by
    intro a b hm
    have hq0 : (Submodule.Quotient.mk (a • u₁ + b • u₂) : L ⧸ K) = 0 :=
      (Submodule.Quotient.mk_eq_zero K).mpr hm
    rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_smul, Submodule.Quotient.mk_smul,
      hu₁, hu₂] at hq0
    have ha : bQ.repr (a • bQ 0 + b • bQ 1) 0 = 0 := by rw [hq0]; simp
    have hb : bQ.repr (a • bQ 0 + b • bQ 1) 1 = 0 := by rw [hq0]; simp
    exact ⟨by simpa using ha, by simpa using hb⟩
  let bL := basisOfLinearIndependentOfCardEqFinrank
    (linearIndependent_triple_of_quot he₃K he₃0 hquot) (by simp [hdim])
  have hL_decomp : ∀ z : L, ∃ a b c : F, z = a • u₁ + b • u₂ + c • e₃ := fun z ↦
    ⟨bL.repr z 0, bL.repr z 1, bL.repr z 2, by
      simpa [bL, Fin.sum_univ_three, add_assoc] using (bL.sum_repr z).symm⟩
  obtain ⟨d₁, hu₁₁⟩ := hK_span ⁅u₁, u₁⁆ (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel u₁)
  obtain ⟨d₂, hu₂₂⟩ := hK_span ⁅u₂, u₂⁆ (LeftLeibnizAlgebra.lie_self_mem_leibnizKernel u₂)
  obtain ⟨r₁, hu₁₃⟩ := hK_span ⁅u₁, e₃⁆ (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right u₁ he₃K)
  obtain ⟨r₂, hu₂₃⟩ := hK_span ⁅u₂, e₃⁆ (LeftLeibnizAlgebra.lie_mem_leibnizKernel_right u₂ he₃K)
  obtain ⟨p₁, p₂, p₃, hu₁₂⟩ := hL_decomp ⁅u₁, u₂⁆
  obtain ⟨s_sum, hs_sum⟩ := hK_span (⁅u₁, u₂⁆ + ⁅u₂, u₁⁆)
    (LeftLeibnizAlgebra.lie_add_swap_mem_leibnizKernel u₁ u₂)
  let q₃ := s_sum - p₃
  have hu₂₁ : ⁅u₂, u₁⁆ = (-p₁) • u₁ + (-p₂) • u₂ + q₃ • e₃ := by
    have h1 : ⁅u₂, u₁⁆ = (⁅u₁, u₂⁆ + ⁅u₂, u₁⁆) - ⁅u₁, u₂⁆ := by abel
    rw [h1, hs_sum, hu₁₂]; dsimp only [q₃]; module
  by_cases hp : p₁ = 0 ∧ p₂ = 0
  · rcases hp with ⟨hp₁, hp₂⟩
    have hu₁₂' : ⁅u₁, u₂⁆ = p₃ • e₃ := by simp [hu₁₂, hp₁, hp₂]
    have hu₂₁' : ⁅u₂, u₁⁆ = q₃ • e₃ := by simp [hu₂₁, hp₁, hp₂]
    by_cases hr : r₁ = 0 ∧ r₂ = 0
    · rcases hr with ⟨hr₁, hr₂⟩
      exact classify_dimOne_nilpotent hdim hnonLie u₁ u₂ e₃ he₃K he₃0 hquot d₁ d₂ p₃ q₃
        hu₁₁ hu₂₂ hu₁₂' hu₂₁' (by simp [hu₁₃, hr₁]) (by simp [hu₂₃, hr₂])
    · exact classify_dimOne_L9 hdim u₁ u₂ e₃ he₃K he₃0 hquot d₁ d₂ p₃ q₃ r₁ r₂ hr
        hu₁₁ hu₂₂ hu₁₂' hu₂₁' hu₁₃ hu₂₃
  · exact classify_dimOne_nonabelian hdim hnonLie u₁ u₂ e₃ he₃K he₃0 hK_span hquot
      d₁ p₁ p₂ p₃ q₃ hp hu₁₁ hu₁₂ hu₂₁

/-- **Complete Classification of 3D Non-Lie Left Leibniz Algebras** (`Section 2`,
): every three-dimensional non-Lie left Leibniz algebra `L` over an arbitrary
field `F` is isomorphic to one of the sixteen canonical models `L₁` through `L₁₆(β, γ)` with its
stated parameter and characteristic restrictions. -/
theorem exists_leibnizEquiv_sixteenTypes (hdim : Module.finrank F L = 3)
    (hnonLie : ∃ x : L, ⁅x, x⁆ ≠ 0) : SixteenTypeClassification F L := by
  have : Module.Finite F L := Module.finite_of_finrank_pos (by omega)
  let K := LeftLeibnizAlgebra.leibnizKernel F L
  have hK_ne_bot : K ≠ ⊥ := fun hbot ↦ by
    rcases hnonLie with ⟨x, hx⟩
    exact hx (LeftLeibnizAlgebra.leibnizKernel_eq_bot_iff.mp hbot x)
  have hK_ne_top : K ≠ ⊤ := fun htop ↦ by
    rcases hnonLie with ⟨x, hx⟩
    exact hx (LeftLeibnizAlgebra.lie_eq_zero_of_mem_leibnizKernel (htop ▸ Submodule.mem_top) x)
  have hK_ne0 : Module.finrank F K ≠ 0 := Submodule.finrank_eq_zero.not.mpr hK_ne_bot
  have hK_ne3 : Module.finrank F K ≠ 3 := fun h3 ↦
    hK_ne_top (Submodule.eq_top_iff_finrank_eq.mpr (h3.trans hdim.symm))
  have hadd := Submodule.finrank_quotient_add_finrank K
  have hK12 : Module.finrank F K = 1 ∨ Module.finrank F K = 2 := by omega
  rcases hK12 with hK1 | hK2
  · exact classify_dimOne hdim hnonLie hK1
  · exact classify_dimTwo hdim hK_ne_top hK2

end Proof

end Papers.arxiv_2609_24320
