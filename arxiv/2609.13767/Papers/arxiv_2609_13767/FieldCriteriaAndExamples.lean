module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. I. Plakosh, O. O. Pypka, "Dedekind
   Poisson Algebras over Arbitrary Fields", arXiv:2609.13767, https://arxiv.org/abs/2609.13767.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_13767.Isomorphism
public import PaperLib.FieldTheory.PurelyInseparable.ImperfectionDegree

import Mathlib.Basic.Real.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-!
# Ground Fields, Mixed Algebras, and Explicit Examples (Section 8)

Formalization of Section 8 of *Dedekind Poisson Algebras over Arbitrary
Fields* (`arXiv:2609.13767`) by A. I. Plakosh and O. O. Pypka.

## Main declarations

- `Papers.arxiv_2609_13767.prop_char2_linearIndependent`,
  `Papers.arxiv_2609_13767.prop_char2_rank`,
  `Papers.arxiv_2609_13767.prop_char2_imperfectionDegree`,
  `Papers.arxiv_2609_13767.prop_char2_finrank`,
  `Papers.arxiv_2609_13767.prop_char2_dim`: characteristic-`2` dimension bound
  $\dim_F V \le [F : F^2]$ via $F^2$-linear independence of the diagonal entries
  $(\beta(v_i, v_i))_{i \in I}$ for arbitrary (possibly infinite) bases.
- `Papers.arxiv_2609_13767.thm_field_criterion_char_ne_two`,
  `Papers.arxiv_2609_13767.thm_field_criterion_char_two`,
  `Papers.arxiv_2609_13767.thm_field_criterion`: field-theoretic criterion for the existence of
  mixed Dedekind Poisson algebras ($F$ has a non-square when $\mathrm{char}(F) \ne 2$, and $F$ is
  imperfect when $\mathrm{char}(F) = 2$).
- `Papers.arxiv_2609_13767.cor_algclosed`, `Papers.arxiv_2609_13767.cor_perfect_char2`,
  `Papers.arxiv_2609_13767.cor_perfect_char2_finite`,
  `Papers.arxiv_2609_13767.cor_finite_fields`: vanishing and existence corollaries for
  algebraically closed fields, perfect characteristic-`2` fields, and finite fields.
- `Papers.arxiv_2609_13767.diagMatrixTwo`, `Papers.arxiv_2609_13767.altMatrixTwo`,
  `Papers.arxiv_2609_13767.offDiagMatrixTwo`,
  `Papers.arxiv_2609_13767.finsuppSumSquaresBilin`,
  `Papers.arxiv_2609_13767.finsuppAltBilin`: explicit symmetric and alternating bilinear forms
  for Section 8 constructions.
- `Papers.arxiv_2609_13767.ex_RQ`, `Papers.arxiv_2609_13767.rem_infinite_dim_mixed`,
  `Papers.arxiv_2609_13767.ex_finite_odd`, `Papers.arxiv_2609_13767.ex_zmod3`,
  `Papers.arxiv_2609_13767.ex_char2`, `Papers.arxiv_2609_13767.ex_char2_offdiag`,
  `Papers.arxiv_2609_13767.ex_char2_offdiag_sharpness`: explicit realizations over $\mathbb{R}$,
  $\mathbb{Q}$, arbitrary-dimension $\bigoplus_{i \in I} F v_i$, finite fields of odd order
  ($\mathbb{F}_3$), $\mathbb{F}_2(t)$, and the pairwise non-isomorphic characteristic-`2`
  off-diagonal family $P_s$ attaining $[F : F^2] = 2$ sharply.

## Source correspondence

From `dedekind_poisson_algebras.tex`:
- Proposition `\label{prop:char2-dim}`: `Papers.arxiv_2609_13767.prop_char2_linearIndependent`,
  `Papers.arxiv_2609_13767.prop_char2_rank`,
  `Papers.arxiv_2609_13767.prop_char2_imperfectionDegree`,
  `Papers.arxiv_2609_13767.prop_char2_finrank`, `Papers.arxiv_2609_13767.prop_char2_dim`.
- Theorem `\label{thm:field-criterion}`:
  `Papers.arxiv_2609_13767.thm_field_criterion_char_ne_two`,
  `Papers.arxiv_2609_13767.thm_field_criterion_char_two`,
  `Papers.arxiv_2609_13767.thm_field_criterion`.
- Corollary `\label{cor:algclosed}`: `Papers.arxiv_2609_13767.cor_algclosed`.
- Corollary `\label{cor:perfect-char2}`: `Papers.arxiv_2609_13767.cor_perfect_char2`,
  `Papers.arxiv_2609_13767.cor_perfect_char2_finite`.
- Corollary `\label{cor:finite-fields}`: `Papers.arxiv_2609_13767.cor_finite_fields`.
- Example `\label{ex:RQ}`: `Papers.arxiv_2609_13767.ex_RQ`.
- Remark (infinite-dimensional mixed examples):
  `Papers.arxiv_2609_13767.rem_infinite_dim_mixed`.
- Example `\label{ex:finite-odd}`: `Papers.arxiv_2609_13767.ex_finite_odd`,
  `Papers.arxiv_2609_13767.ex_zmod3`.
- Example `\label{ex:char2}`: `Papers.arxiv_2609_13767.ex_char2`.
- Example `\label{ex:char2-offdiag}`: `Papers.arxiv_2609_13767.ex_char2_offdiag`,
  `Papers.arxiv_2609_13767.ex_char2_offdiag_sharpness`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib

universe u v w

namespace Papers.arxiv_2609_13767

section CharTwoHelpers

private theorem char2_two_eq_zero {F : Type*} [Field F] [CharP F 2] : (2 : F) = 0 := by
  simpa using (CharP.cast_eq_zero_iff F 2 2).mpr dvd_rfl

private theorem char2_bilin_sum_self {F V I : Type*} [Field F] [CharP F 2]
    [AddCommGroup V] [Module F V] (β : LinearMap.BilinForm F V) (hβ : β.IsSymm)
    (v : I → V) (y : I → F) (s : Finset I) :
    β (∑ i ∈ s, y i • v i) (∑ i ∈ s, y i • v i) = ∑ i ∈ s, (y i) ^ 2 * β (v i) (v i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    let u := y a • v a
    let w := ∑ i ∈ s, y i • v i
    have hadd : β (u + w) (u + w) = β u u + β u w + β w u + β w w := by
      simp only [map_add, LinearMap.add_apply]
      ring
    have hcross : β u w + β w u = 0 := by
      rw [hβ.eq w u, ← two_mul, char2_two_eq_zero, zero_mul]
    have hdiag : β u u = (y a) ^ 2 * β (v a) (v a) := by
      simp only [u, LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right,
        pow_two, mul_assoc]
    calc
      β (u + w) (u + w) = β u u + (β u w + β w u) + β w w := by
        rw [hadd]
        abel
      _ = (y a) ^ 2 * β (v a) (v a) + 0 + ∑ i ∈ s, (y i) ^ 2 * β (v i) (v i) := by
        rw [hdiag, hcross, ih]
      _ = (y a) ^ 2 * β (v a) (v a) + ∑ i ∈ s, (y i) ^ 2 * β (v i) (v i) := by rw [add_zero]

end CharTwoHelpers

section CharTwoBound

/-- **Characteristic-2 linear independence**: in characteristic `2`, for any symmetric
anisotropic bilinear form `β` on `V` and any `F`-basis `(v_i)_{i ∈ I}` of `V`, the family
`(β (v_i) (v_i))_{i ∈ I}` is linearly independent over `Field.frobeniusSubfield F 2`. -/
theorem prop_char2_linearIndependent {F : Type u} {V : Type v} {I : Type w}
    [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (β : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0)
    (b : Module.Basis I F V) :
    LinearIndependent (Field.frobeniusSubfield F 2) (fun i : I ↦ β (b i) (b i)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i hi
  choose y hy using fun j : s ↦ (Field.mem_frobeniusSubfield_iff.mp (g j).2)
  let yExt : I → F := fun j ↦ if hj : j ∈ s then y ⟨j, hj⟩ else 0
  let v : V := ∑ j ∈ s, yExt j • b j
  have hv_diag : β v v = ∑ j ∈ s, (g j : F) * β (b j) (b j) := by
    rw [char2_bilin_sum_self β hβ b yExt s]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hyj : (yExt j) ^ 2 = (g j : F) := by
      simp only [yExt, hj, ↓reduceDIte]
      exact hy ⟨j, hj⟩
    rw [hyj]
  have hsum0 : (∑ j ∈ s, (g j : F) * β (b j) (b j)) = 0 := by
    have hg_coe := congrArg (fun z : F ↦ z) hg
    simpa [Subfield.smul_def, smul_eq_mul] using hg_coe
  have hv0 : v = 0 := by
    by_contra hne
    exact hβ_aniso v hne (hv_diag.trans hsum0)
  have hlin := b.linearIndependent
  rw [linearIndependent_iff'] at hlin
  have hyi0 : yExt i = 0 := hlin s yExt hv0 i hi
  have hgi0 : (g i : F) = 0 := by
    have hyi_sq : (yExt i) ^ 2 = (g i : F) := by
      simp only [yExt, hi, ↓reduceDIte]
      exact hy ⟨i, hi⟩
    rw [← hyi_sq, hyi0, zero_pow (by omega)]
  exact Subtype.ext hgi0

/-- **Characteristic-2 cardinal dimension bound**: in characteristic `2`, any vector space `V`
carrying a symmetric anisotropic bilinear form `β` satisfies `dim_F V ≤ [F : F^2]`. -/
theorem prop_char2_rank {F : Type u} {V : Type v}
    [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (β : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0) :
    Cardinal.lift.{u} (Module.rank F V) ≤
      Cardinal.lift.{v} (Module.rank (Field.frobeniusSubfield F 2) F) := by
  let b := Module.Free.chooseBasis F V
  have hli := prop_char2_linearIndependent β hβ hβ_aniso b
  rw [← b.mk_eq_rank'']
  exact hli.cardinal_lift_le_rank

/-- Same-universe specialization of `prop_char2_rank`. -/
theorem prop_char2_rank_sameUniverse {F V : Type u}
    [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (β : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0) :
    Module.rank F V ≤ Module.rank (Field.frobeniusSubfield F 2) F := by
  simpa using prop_char2_rank β hβ hβ_aniso

/-- `ℕ∞`-valued dimension bound `(Module.rank F V).toENat ≤ Field.imperfectionDegree F 2`. -/
theorem prop_char2_imperfectionDegree {F : Type u} {V : Type v}
    [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    (β : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0) :
    Cardinal.toENat (Module.rank F V) ≤ Field.imperfectionDegree F 2 := by
  rw [Field.imperfectionDegree_def]
  have hrank := prop_char2_rank β hβ hβ_aniso
  simpa using OrderHom.mono (β := ℕ∞) Cardinal.toENat hrank

/-- Finite-dimensional specialization of `prop_char2_rank`: when
`[FiniteDimensional (Field.frobeniusSubfield F 2) F]`, `V` is finite-dimensional over `F` and
`Module.finrank F V ≤ Module.finrank (Field.frobeniusSubfield F 2) F`. -/
theorem prop_char2_finrank {F : Type u} {V : Type v}
    [Field F] [CharP F 2] [AddCommGroup V] [Module F V]
    [FiniteDimensional (Field.frobeniusSubfield F 2) F]
    (β : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0) :
    Module.Finite F V ∧
      Module.finrank F V ≤ Module.finrank (Field.frobeniusSubfield F 2) F := by
  have himp := prop_char2_imperfectionDegree β hβ hβ_aniso
  rw [Field.imperfectionDegree_eq_finrank] at himp
  have hlt : Module.rank F V < Cardinal.aleph0 := by
    have hcard := prop_char2_rank β hβ hβ_aniso
    have hfin : Module.rank (Field.frobeniusSubfield F 2) F < Cardinal.aleph0 :=
      Module.rank_lt_aleph0 _ _
    have hlt' : Cardinal.lift.{u} (Module.rank F V) < Cardinal.aleph0 :=
      hcard.trans_lt (Cardinal.lift_lt_aleph0.mpr hfin)
    exact Cardinal.lift_lt_aleph0.mp hlt'
  have hfinV : Module.Finite F V := Module.rank_lt_aleph0_iff.mp hlt
  have hrank_eq : Cardinal.toENat (Module.rank F V) = (Module.finrank F V : ℕ∞) := by
    rw [← Module.finrank_eq_rank, map_natCast]
  rw [hrank_eq, Nat.cast_le] at himp
  exact ⟨hfinV, himp⟩

/-- **Characteristic-2 dimension bound for Type (II) Dedekind Poisson algebras**: if
`ringChar F = 2` and `(P, B)` is a Dedekind Poisson algebra of canonical Type (II), then `(P, B)`
admits a canonical Type (II) decomposition `P = E ⊕ Z ⊕ V ⊕ F c` whose active component `V`
satisfies `dim_F V ≤ [F : F^2]` (and for every basis `(v_i)` of `V`, `(β (v_i) (v_i))` is
`F^2`-linearly independent). -/
theorem prop_char2_dim {F : Type u} {P : Type v} [Field F] (hchar : ringChar F = 2)
    [NonUnitalCommRing P] [Module F P] {B : P →ₗ[F] P →ₗ[F] P}
    (hII : IsCanonicalTypeII F P B) :
    let _ : CharP F 2 := ringChar.of_eq hchar
    ∃ (E Z V : Submodule F P) (c : P) (β ω : LinearMap.BilinForm F V),
      (c ≠ 0 ∧
        Z ⊓ Submodule.span F {c} = ⊥ ∧
        V ⊓ (Z ⊔ Submodule.span F {c}) = ⊥ ∧
        IsCompl E (V ⊔ (Z ⊔ Submodule.span F {c})) ∧
        Nontrivial V ∧
        (E = ⊥ ∨ ∃ e : P, e ≠ 0 ∧ e * e = e ∧ E = Submodule.span F {e} ∧
          (∀ x ∈ V ⊔ (Z ⊔ Submodule.span F {c}), e * x = 0) ∧
          (∀ p : P, B e p = 0 ∧ B p e = 0)) ∧
        β.IsSymm ∧ (∀ v : V, v ≠ 0 → β v v ≠ 0) ∧ ω.IsAlt ∧
        (∀ u v : V, (u : P) * (v : P) = β u v • c ∧ B (u : P) (v : P) = ω u v • c) ∧
        (∀ z ∈ Z, ∀ p : P, z * p = 0 ∧ B z p = 0 ∧ B p z = 0) ∧
        (∀ p : P, c * p = 0 ∧ B c p = 0 ∧ B p c = 0)) ∧
      Cardinal.lift.{u} (Module.rank F V) ≤
        Cardinal.lift.{v} (Module.rank (Field.frobeniusSubfield F 2) F) ∧
      Cardinal.toENat (Module.rank F V) ≤ Field.imperfectionDegree F 2 := by
  let : CharP F 2 := ringChar.of_eq hchar
  rcases hII with ⟨E, Z, V, c, β, ω, hc0, hZ_inf, hV_inf, hcomp, hVnontriv, hE,
    hβ_symm, hβ_aniso, hω_alt, hVops, hZops, hcops⟩
  exact ⟨E, Z, V, c, β, ω,
    ⟨hc0, hZ_inf, hV_inf, hcomp, hVnontriv, hE, hβ_symm, hβ_aniso, hω_alt, hVops, hZops, hcops⟩,
    prop_char2_rank β hβ_symm hβ_aniso,
    prop_char2_imperfectionDegree β hβ_symm hβ_aniso⟩

end CharTwoBound

section MixedExistence

/-- Diagonal `2 × 2` matrix `diag(a, d)` over `F`. -/
def diagMatrixTwo {F : Type*} [Field F] (a d : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦ if i.val = j.val then (if i.val = 0 then a else d) else 0

/-- Standard `2 × 2` alternating matrix `[[0, 1], [-1, 0]]` over `F`. -/
def altMatrixTwo {F : Type*} [Field F] : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦
    if i.val = 0 then (if j.val = 0 then 0 else 1) else (if j.val = 0 then -1 else 0)

/-- The bilinear form induced by `diagMatrixTwo a d` is symmetric. -/
lemma diagBilinFormTwo_symm {F : Type*} [Field F] (a d : F) :
    (Matrix.toBilin' (diagMatrixTwo a d)).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [Matrix.toBilin'_apply, diagMatrixTwo, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    Fin.val_zero, Fin.val_one, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

private lemma diagBilinFormTwo_apply {F : Type*} [Field F] (a d : F) (x y : Fin 2 → F) :
    Matrix.toBilin' (diagMatrixTwo a d) x y = a * (x 0 * y 0) + d * (x 1 * y 1) := by
  simp only [Matrix.toBilin'_apply, diagMatrixTwo, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    Fin.val_zero, Fin.val_one, ↓reduceIte, zero_ne_one, one_ne_zero]
  ring

private lemma altBilinFormTwo_alt {F : Type*} [Field F] :
    (Matrix.toBilin' (altMatrixTwo (F := F))).IsAlt := by
  intro x
  simp only [Matrix.toBilin'_apply, altMatrixTwo, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  ring

private lemma altBilinFormTwo_apply {F : Type*} [Field F] (x y : Fin 2 → F) :
    Matrix.toBilin' (altMatrixTwo (F := F)) x y = x 0 * y 1 - x 1 * y 0 := by
  simp only [Matrix.toBilin'_apply, altMatrixTwo, Matrix.of_apply, Fin.sum_univ_two, Fin.isValue,
    Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  ring

private lemma diagBilinFormTwo_aniso_of_neg_not_isSquare {F : Type*} [Field F] {d : F}
    (hd : ¬ IsSquare (-d)) (v : Fin 2 → F) (hv : v ≠ 0) :
    Matrix.toBilin' (diagMatrixTwo (1 : F) d) v v ≠ 0 := by
  intro h0
  rw [diagBilinFormTwo_apply, one_mul] at h0
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 = 0 := by
      rw [hv1, mul_zero, mul_zero, add_zero, mul_eq_zero] at h0
      exact h0.elim id id
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  · apply hd
    refine ⟨v 0 / v 1, ?_⟩
    rw [← pow_two, div_pow, eq_div_iff (pow_ne_zero 2 hv1)]
    linear_combination -h0

private lemma mixed_of_typeIISpace {F : Type u} [Field F] {V : Type u}
    [AddCommGroup V] [Module F V] [Nontrivial V]
    (β ω : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0)
    (hω : ω.IsAlt) (hω_ne : ∃ u v : V, ω u v ≠ 0) :
    ∃ (P : Type u) (_ : NonUnitalCommRing P) (_ : Module F P)
      (_ : IsScalarTower F P P) (_ : SMulCommClass F P P) (B : P →ₗ[F] P →ₗ[F] P),
      B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson := by
  let _ : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) V) :=
    typeIIMul F false (Fin 0 → F) V β hβ
  have hst : IsScalarTower F (TypeIISpace F false (Fin 0 → F) V)
      (TypeIISpace F false (Fin 0 → F) V) :=
    typeIIMul_isScalarTower F false (Fin 0 → F) V β hβ
  have hsc : SMulCommClass F (TypeIISpace F false (Fin 0 → F) V)
      (TypeIISpace F false (Fin 0 → F) V) :=
    typeIIMul_smulCommClass F false (Fin 0 → F) V β hβ
  let B := typeIIBracket F false (Fin 0 → F) V ω
  have hB : B.IsNonUnitalPoissonBracket := rem_no_compatibility F false (Fin 0 → F) V β ω hβ hω
  have hD : B.IsDedekindPoisson := TypeIISpace.isDedekindPoisson F false (Fin 0 → F) V β ω hβ
    hβ_aniso hω
  have hM : B.IsMixedPoisson := by
    rw [LinearMap.isMixedPoisson_iff_exists_mul_ne_zero_and_apply_ne_zero]
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨u₁, v₁, huv⟩ := hω_ne
    refine ⟨⟨⟨0, 0, v₀, 0⟩, ⟨0, 0, v₀, 0⟩, fun h ↦ ?_⟩,
        ⟨⟨0, 0, u₁, 0⟩, ⟨0, 0, v₁, 0⟩, fun h ↦ ?_⟩⟩
    · have hc := congrArg TypeIISpace.squareCoeff h
      change β v₀ v₀ = 0 at hc
      exact hβ_aniso v₀ hv₀ hc
    · have hc := congrArg TypeIISpace.squareCoeff h
      change ω u₁ v₁ = 0 at hc
      exact huv hc
  exact ⟨TypeIISpace F false (Fin 0 → F) V, inferInstance, inferInstance, hst, hsc, B, hB, hD, hM⟩

private theorem not_perfectField_iff_exists_not_isSquare_of_char_two {F : Type*} [Field F]
    (hchar : ringChar F = 2) :
    ¬ PerfectField F ↔ ∃ d : F, ¬ IsSquare d := by
  let : CharP F 2 := ringChar.of_eq hchar
  have hiff : PerfectField F ↔ ∀ d : F, IsSquare d := by
    rw [Field.perfectField_iff_imperfectionDegree_eq_one 2, Field.imperfectionDegree_def,
      Cardinal.toENat_eq_one, Field.rank_frobeniusSubfield_eq_one_iff_eq_top,
      Field.frobeniusSubfield_eq_top_iff]
    constructor
    · intro hsurj d
      obtain ⟨r, rfl⟩ := hsurj d
      exact ⟨r, by simp [frobenius_def, pow_two]⟩
    · intro hsq d
      obtain ⟨r, hr⟩ := hsq d
      exact ⟨r, by simp [frobenius_def, pow_two, hr]⟩
  simpa [not_forall] using hiff.not

private theorem two_independent_of_mixed {F : Type*} {P : Type v} [Field F]
    [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    (hM : B.IsMixedPoisson) :
    ∃ (V : Submodule F P) (β ω : LinearMap.BilinForm F V),
      β.IsSymm ∧ (∀ v : V, v ≠ 0 → β v v ≠ 0) ∧ ω.IsAlt ∧ ∃ u v : V, ω u v ≠ 0 := by
  rcases isCanonicalTypeI_or_isCanonicalTypeII_of_isDedekind hB hD with hI | hII
  · exfalso
    rcases hI with ⟨_, _, _, _, _, hB0⟩
    exact hM.2 (LinearMap.derivedSubmodule_eq_bot_iff.mpr hB0)
  · rcases hII with ⟨E, Z, V, c, β, ω, hc0, _, _, hcomp, _, hE, hβ_symm, hβ_aniso, hω_alt,
      hVops, hZops, hcops⟩
    have hω_ne : ∃ u v : V, ω u v ≠ 0 := by
      by_contra hnot
      push Not at hnot
      apply hM.2
      rw [LinearMap.derivedSubmodule_eq_bot_iff]
      intro x y
      have hdecomp : ∀ p : P, ∃ ep ∈ E, ∃ v : V, ∃ z ∈ Z, ∃ γ : F,
          p = ep + ((v : P) + z + γ • c) := fun p ↦ by
        have hp : p ∈ E ⊔ (V ⊔ (Z ⊔ Submodule.span F {c})) :=
          hcomp.codisjoint.eq_top ▸ Submodule.mem_top
        rcases Submodule.mem_sup.mp hp with ⟨ep, hep, np, hnp, rfl⟩
        rcases Submodule.mem_sup.mp hnp with ⟨vp, hvp, ap, hap, rfl⟩
        rcases Submodule.mem_sup.mp hap with ⟨zp, hzp, cp, hcp, rfl⟩
        rcases Submodule.mem_span_singleton.mp hcp with ⟨γ, rfl⟩
        exact ⟨ep, hep, ⟨vp, hvp⟩, zp, hzp, γ, by simp only [add_assoc]⟩
      have hEbr : ∀ ep ∈ E, ∀ p : P, B ep p = 0 ∧ B p ep = 0 := fun ep hep p ↦ by
        rcases hE with rfl | ⟨e, _, _, rfl, _, heB⟩
        · simp [(Submodule.mem_bot F).mp hep]
        · rcases Submodule.mem_span_singleton.mp hep with ⟨α, rfl⟩
          exact ⟨by rw [map_smul, LinearMap.smul_apply, (heB p).1, smul_zero],
            by rw [map_smul, (heB p).2, smul_zero]⟩
      rcases hdecomp x with ⟨ep₁, hep₁, v₁, z₁, hz₁, γ₁, rfl⟩
      rcases hdecomp y with ⟨ep₂, hep₂, v₂, z₂, hz₂, γ₂, rfl⟩
      simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply,
        (hEbr ep₁ hep₁ _).1, (hEbr ep₂ hep₂ _).2, (hZops z₁ hz₁ _).2.1, (hZops z₂ hz₂ _).2.2,
        (hcops _).2.1, (hcops _).2.2, smul_zero, add_zero, zero_add]
      rw [(hVops v₁ v₂).2, hnot v₁ v₂, zero_smul]
    exact ⟨V, β, ω, hβ_symm, hβ_aniso, hω_alt, hω_ne⟩

/-- **Field criterion, characteristic `≠ 2`**: when `ringChar F ≠ 2`, a mixed Dedekind Poisson
algebra over `F` exists if and only if `F` contains a non-square element. -/
theorem thm_field_criterion_char_ne_two (F : Type u) [Field F] (hchar : ringChar F ≠ 2) :
    (∃ (P : Type u) (_ : NonUnitalCommRing P) (_ : Module F P)
        (_ : IsScalarTower F P P) (_ : SMulCommClass F P P) (B : P →ₗ[F] P →ₗ[F] P),
        B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson) ↔
      ∃ d : F, d ≠ 0 ∧ ¬ IsSquare d := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hchar
  constructor
  · rintro ⟨P, _, _, _, _, B, hB, hD, hM⟩
    obtain ⟨V, β, ω, hβ_symm, hβ_aniso, hω_alt, u, v, huv⟩ := two_independent_of_mixed hB hD hM
    by_contra hnot
    push Not at hnot
    let a : F := β u u
    let b : F := β u v
    let c₀ : F := β v v
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, map_zero, LinearMap.zero_apply] at huv
      exact huv rfl
    have ha0 : a ≠ 0 := hβ_aniso u hu0
    have hno_root : ∀ t : F, a * t ^ 2 + 2 * b * t + c₀ ≠ 0 := by
      intro t ht
      have hvec0 : t • u + v ≠ 0 := by
        intro h0
        have h1 : ω u (t • u + v) = 0 := by rw [h0, map_zero]
        rw [map_add, map_smul, hω_alt.self_eq_zero u, smul_zero, zero_add] at h1
        exact huv h1
      apply hβ_aniso (t • u + v) hvec0
      have hsym : β v u = b := hβ_symm.eq v u
      have hquad : β (t • u + v) (t • u + v) = a * t ^ 2 + 2 * b * t + c₀ := by
        simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.smul_right, hsym]
        change t * (t * a) + t * b + (t * b + c₀) = a * t ^ 2 + 2 * b * t + c₀
        ring
      rw [hquad]
      exact ht
    by_cases hdisc : 4 * (b ^ 2 - a * c₀) = 0
    · have hdisc0 : b ^ 2 - a * c₀ = 0 := by
        have h4 : (4 : F) = 2 * 2 := by ring
        rw [h4] at hdisc
        exact (mul_eq_zero.mp hdisc).resolve_left (mul_ne_zero h2 h2)
      apply hno_root (-b / a)
      have hid : a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c₀) = 0 := by
        calc
          a * (a * (-b / a) ^ 2 + 2 * b * (-b / a) + c₀) =
              (a * (-b / a) + b) ^ 2 - (b ^ 2 - a * c₀) := by ring
          _ = 0 := by
            rw [mul_div_cancel₀ (-b) ha0, neg_add_cancel, zero_pow (by omega), hdisc0, sub_zero]
      exact (mul_eq_zero.mp hid).resolve_left ha0
    · obtain ⟨s, hs⟩ := hnot (4 * (b ^ 2 - a * c₀)) hdisc
      have hs' : s ^ 2 = 4 * (b ^ 2 - a * c₀) := by rw [pow_two, ← hs]
      apply hno_root ((s - 2 * b) / (2 * a))
      have h4a : (4 : F) * a ≠ 0 := by
        have h4 : (4 : F) = 2 * 2 := by ring
        rw [h4]
        exact mul_ne_zero (mul_ne_zero h2 h2) ha0
      have hid : 4 * a * (a * ((s - 2 * b) / (2 * a)) ^ 2 +
          2 * b * ((s - 2 * b) / (2 * a)) + c₀) = 0 := by
        calc
          4 * a * (a * ((s - 2 * b) / (2 * a)) ^ 2 + 2 * b * ((s - 2 * b) / (2 * a)) + c₀) =
              s ^ 2 - 4 * (b ^ 2 - a * c₀) := by
            field_simp [ha0, h2]
            ring
          _ = 0 := sub_eq_zero.mpr hs'
      exact (mul_eq_zero.mp hid).resolve_left h4a
  · rintro ⟨d, _, hd_nsq⟩
    let β := Matrix.toBilin' (diagMatrixTwo (1 : F) (-d))
    let ω := Matrix.toBilin' (altMatrixTwo (F := F))
    have hβ_symm : β.IsSymm := diagBilinFormTwo_symm 1 (-d)
    have hβ_aniso : ∀ v : Fin 2 → F, v ≠ 0 → β v v ≠ 0 :=
      diagBilinFormTwo_aniso_of_neg_not_isSquare (by rwa [neg_neg])
    have hω_alt : ω.IsAlt := altBilinFormTwo_alt
    have hω_ne : ∃ u v : Fin 2 → F, ω u v ≠ 0 := by
      refine ⟨Pi.single 0 1, Pi.single 1 1, ?_⟩
      rw [altBilinFormTwo_apply]
      simp
    exact mixed_of_typeIISpace β ω hβ_symm hβ_aniso hω_alt hω_ne

/-- **Field criterion, characteristic `2`**: when `ringChar F = 2`, a mixed Dedekind Poisson
algebra over `F` exists if and only if `F` is imperfect (`¬ PerfectField F`). -/
theorem thm_field_criterion_char_two (F : Type u) [Field F] (hchar : ringChar F = 2) :
    (∃ (P : Type u) (_ : NonUnitalCommRing P) (_ : Module F P)
        (_ : IsScalarTower F P P) (_ : SMulCommClass F P P) (B : P →ₗ[F] P →ₗ[F] P),
        B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson) ↔
      ¬ PerfectField F := by
  let : CharP F 2 := ringChar.of_eq hchar
  rw [not_perfectField_iff_exists_not_isSquare_of_char_two hchar]
  constructor
  · rintro ⟨P, _, _, _, _, B, hB, hD, hM⟩
    obtain ⟨V, β, ω, hβ_symm, hβ_aniso, hω_alt, u, v, huv⟩ := two_independent_of_mixed hB hD hM
    by_contra hnot
    push Not at hnot
    let a : F := β u u
    let c₀ : F := β v v
    have hu0 : u ≠ 0 := by
      intro h0
      rw [h0, map_zero, LinearMap.zero_apply] at huv
      exact huv rfl
    have ha0 : a ≠ 0 := hβ_aniso u hu0
    obtain ⟨s, hs⟩ := hnot (c₀ / a)
    have hvec0 : s • u + v ≠ 0 := by
      intro h0
      have h1 : ω u (s • u + v) = 0 := by rw [h0, map_zero]
      rw [map_add, map_smul, hω_alt.self_eq_zero u, smul_zero, zero_add] at h1
      exact huv h1
    apply hβ_aniso (s • u + v) hvec0
    have hcross : β u v + β v u = 0 := by
      rw [hβ_symm.eq v u, ← two_mul, char2_two_eq_zero, zero_mul]
    have hdiag : β (s • u + v) (s • u + v) = a * s ^ 2 + c₀ := by
      have hexp : β (s • u + v) (s • u + v) =
          s * s * β u u + s * (β u v + β v u) + β v v := by
        simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left,
          LinearMap.BilinForm.smul_right]
        ring
      rw [hexp, hcross, mul_zero, add_zero]
      change s * s * a + c₀ = a * s ^ 2 + c₀
      ring
    rw [hdiag, pow_two, ← hs, mul_div_cancel₀ c₀ ha0, ← two_mul, char2_two_eq_zero (F := F),
      zero_mul]
  · rintro ⟨d, hd_nsq⟩
    let β := Matrix.toBilin' (diagMatrixTwo (1 : F) d)
    let ω := Matrix.toBilin' (altMatrixTwo (F := F))
    have hβ_symm : β.IsSymm := diagBilinFormTwo_symm 1 d
    have hβ_aniso : ∀ v : Fin 2 → F, v ≠ 0 → β v v ≠ 0 :=
      diagBilinFormTwo_aniso_of_neg_not_isSquare (by rwa [CharTwo.neg_eq])
    have hω_alt : ω.IsAlt := altBilinFormTwo_alt
    have hω_ne : ∃ u v : Fin 2 → F, ω u v ≠ 0 := by
      refine ⟨Pi.single 0 1, Pi.single 1 1, ?_⟩
      rw [altBilinFormTwo_apply]
      simp
    exact mixed_of_typeIISpace β ω hβ_symm hβ_aniso hω_alt hω_ne

/-- **Combined field criterion for mixed algebras**: over an arbitrary field `F`, a mixed Dedekind
Poisson algebra exists if and only if either `ringChar F ≠ 2` and `F` has a non-square, or
`ringChar F = 2` and `F` is imperfect. -/
theorem thm_field_criterion (F : Type u) [Field F] :
    (∃ (P : Type u) (_ : NonUnitalCommRing P) (_ : Module F P)
        (_ : IsScalarTower F P P) (_ : SMulCommClass F P P) (B : P →ₗ[F] P →ₗ[F] P),
        B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson) ↔
      (ringChar F ≠ 2 ∧ ∃ d : F, d ≠ 0 ∧ ¬ IsSquare d) ∨
        (ringChar F = 2 ∧ ¬ PerfectField F) := by
  by_cases h2 : ringChar F = 2
  · rw [thm_field_criterion_char_two F h2]
    simp [h2]
  · rw [thm_field_criterion_char_ne_two F h2]
    simp [h2]

end MixedExistence

section GroundFieldCorollaries

private theorem rank_le_one_of_forall_isSquare_symm_aniso {F V : Type*} [Field F]
    (hsq : ∀ x : F, IsSquare x) [AddCommGroup V] [Module F V]
    (β : LinearMap.BilinForm F V) (hβ : β.IsSymm) (hβ_aniso : ∀ v : V, v ≠ 0 → β v v ≠ 0) :
    Module.rank F V ≤ 1 := by
  by_contra hnot
  rw [rank_le_one_iff] at hnot
  push Not at hnot
  have hnt : Nontrivial V := by
    by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨y, hy⟩ := hnot 0
    exact hy 0 (Subsingleton.elim _ _)
  obtain ⟨x, hx0⟩ := exists_ne (0 : V)
  obtain ⟨y, hy⟩ := hnot x
  have hxy : ∀ t : F, t • x + y ≠ 0 := fun t ht ↦ by
    apply hy (-t)
    rw [neg_smul]
    exact (eq_neg_of_add_eq_zero_right ht).symm
  let a := β x x
  let b := β x y
  let c₀ := β y y
  have ha0 : a ≠ 0 := hβ_aniso x hx0
  have hroot : ∃ t : F, a * t ^ 2 + 2 * b * t + c₀ = 0 := by
    by_cases h2 : (2 : F) = 0
    · obtain ⟨s, hs⟩ := hsq (c₀ / a)
      refine ⟨s, ?_⟩
      rw [h2, zero_mul, zero_mul, add_zero, pow_two, ← hs, mul_div_cancel₀ c₀ ha0]
      simpa [← two_mul] using mul_eq_zero_of_left h2 c₀
    · obtain ⟨s, hs⟩ := hsq (b ^ 2 - a * c₀)
      refine ⟨(s - b) / a, ?_⟩
      have hid : a * (a * ((s - b) / a) ^ 2 + 2 * b * ((s - b) / a) + c₀) = 0 := by
        calc
          a * (a * ((s - b) / a) ^ 2 + 2 * b * ((s - b) / a) + c₀) =
              (a * ((s - b) / a) + b) ^ 2 - (b ^ 2 - a * c₀) := by ring
          _ = 0 := by rw [mul_div_cancel₀ _ ha0, sub_add_cancel, pow_two, ← hs, sub_self]
      exact (mul_eq_zero.mp hid).resolve_left ha0
  rcases hroot with ⟨t, ht⟩
  apply hβ_aniso (t • x + y) (hxy t)
  have hquad : β (t • x + y) (t • x + y) = a * t ^ 2 + 2 * b * t + c₀ := by
    have hsym := hβ.eq y x
    simp only [map_add, LinearMap.add_apply, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.smul_right, hsym]
    change t * (t * a) + t * b + (t * b + c₀) = a * t ^ 2 + 2 * b * t + c₀
    ring
  rwa [hquad]

private theorem derived_eq_bot_of_forall_isSquare {F P : Type*} [Field F]
    (hsq : ∀ x : F, IsSquare x) [NonUnitalCommRing P] [Module F P]
    [IsScalarTower F P P] [SMulCommClass F P P] {B : P →ₗ[F] P →ₗ[F] P}
    (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    B.derivedSubmodule = ⊥ ∧ ∀ x y : P, B x y = 0 := by
  have hB0 : ∀ x y : P, B x y = 0 := by
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨x, y, hxy⟩
    have hder : B.derivedSubmodule ≠ ⊥ := by
      intro hbot
      have hmem : B x y ∈ B.derivedSubmodule := B.apply_mem_derivedSubmodule x y
      rw [hbot, Submodule.mem_bot] at hmem
      exact hxy hmem
    have hsq_sub : NonAssocAlgebra.squareSubmodule F P ≠ ⊥ := fun hbot ↦
      hder (cor_p2_zero hB hD hbot).1
    obtain ⟨V, β, ω, hβ_symm, hβ_aniso, hω_alt, u, v, huv⟩ :=
      two_independent_of_mixed hB hD ⟨hsq_sub, hder⟩
    have hrank : Module.rank F V ≤ 1 :=
      rank_le_one_of_forall_isSquare_symm_aniso hsq β hβ_symm hβ_aniso
    rw [rank_le_one_iff] at hrank
    rcases hrank with ⟨w, hw⟩
    obtain ⟨α, rfl⟩ := hw u
    obtain ⟨γ, rfl⟩ := hw v
    apply huv
    rw [LinearMap.map_smul ω α w, LinearMap.smul_apply, LinearMap.map_smul (ω w) γ w,
      hω_alt.self_eq_zero w, smul_zero, smul_zero]
  exact ⟨LinearMap.derivedSubmodule_eq_bot_iff.mpr hB0, hB0⟩

/-- **Algebraically closed fields**: if `F` is algebraically closed, then every Dedekind Poisson
algebra `(P, B)` over `F` has zero Lie multiplication (`[P, P] = ⊥` and `B x y = 0`), and any
symmetric anisotropic active component `V` satisfies `dim_F V ≤ 1`. -/
theorem cor_algclosed {F P : Type*} [Field F] [IsAlgClosed F]
    [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    (B.derivedSubmodule = ⊥ ∧ ∀ x y : P, B x y = 0) ∧
      ∀ (V : Submodule F P) (β : LinearMap.BilinForm F V),
        β.IsSymm → (∀ v : V, v ≠ 0 → β v v ≠ 0) →
        Module.rank F V ≤ 1 ∧ Module.finrank F V ≤ 1 := by
  refine ⟨derived_eq_bot_of_forall_isSquare IsAlgClosed.isSquare hB hD,
    fun V β hβ_symm hβ_aniso ↦ ?_⟩
  have hrank : Module.rank F V ≤ 1 :=
    rank_le_one_of_forall_isSquare_symm_aniso IsAlgClosed.isSquare β hβ_symm hβ_aniso
  have hlt : Module.rank F V < Cardinal.aleph0 :=
    hrank.trans_lt (Cardinal.one_lt_aleph0)
  have : Module.Finite F V := Module.rank_lt_aleph0_iff.mp hlt
  have hfin : Module.finrank F V ≤ 1 := by
    rw [← Nat.cast_le (α := Cardinal), Module.finrank_eq_rank, Nat.cast_one]
    exact hrank
  exact ⟨hrank, hfin⟩

/-- **Perfect fields of characteristic `2`**: if `ringChar F = 2` and `F` is perfect, then every
Dedekind Poisson algebra `(P, B)` over `F` satisfies `[P, P] = ⊥` (and `B x y = 0`). -/
theorem cor_perfect_char2 {F P : Type*} [Field F] [PerfectField F] (hchar : ringChar F = 2)
    [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    B.derivedSubmodule = ⊥ ∧ ∀ x y : P, B x y = 0 := by
  have hsq : ∀ x : F, IsSquare x := by
    by_contra hnot
    push Not at hnot
    exact (not_perfectField_iff_exists_not_isSquare_of_char_two hchar).mpr hnot inferInstance
  exact derived_eq_bot_of_forall_isSquare hsq hB hD

/-- Finite-field specialization of `cor_perfect_char2`: over every finite field of characteristic
`2`, every Dedekind Poisson algebra has zero Lie bracket. -/
theorem cor_perfect_char2_finite {F P : Type*} [Field F] [Finite F] (hchar : ringChar F = 2)
    [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    B.derivedSubmodule = ⊥ ∧ ∀ x y : P, B x y = 0 :=
  cor_perfect_char2 hchar hB hD

/-- **Finite fields**: for a finite field `F`, if `#F` is even then every Dedekind Poisson algebra
over `F` has zero Lie multiplication; if `#F` is odd then mixed Dedekind Poisson algebras over `F`
exist. -/
theorem cor_finite_fields (F : Type u) [Field F] [Finite F] :
    (Even (Nat.card F) → ∀ {P : Type*} [NonUnitalCommRing P] [Module F P]
      [IsScalarTower F P P] [SMulCommClass F P P] {B : P →ₗ[F] P →ₗ[F] P},
      B.IsNonUnitalPoissonBracket → B.IsDedekindPoisson →
      B.derivedSubmodule = ⊥ ∧ ∀ x y : P, B x y = 0) ∧
    (Odd (Nat.card F) →
      ∃ (P : Type u) (_ : NonUnitalCommRing P) (_ : Module F P)
        (_ : IsScalarTower F P P) (_ : SMulCommClass F P P) (B : P →ₗ[F] P →ₗ[F] P),
        B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson) := by
  let : Fintype F := Fintype.ofFinite F
  constructor
  · intro heven P _ _ _ _ B hB hD
    have hcard : Fintype.card F % 2 = 0 := by
      rw [← Nat.card_eq_fintype_card]
      exact Nat.even_iff.mp heven
    exact cor_perfect_char2 (FiniteField.even_card_iff_char_two.mpr hcard) hB hD
  · intro hodd
    have hne : ringChar F ≠ 2 := by
      intro h2
      have heven := FiniteField.even_card_iff_char_two.mp h2
      rw [← Nat.card_eq_fintype_card] at heven
      have h1 := Nat.odd_iff.mp hodd
      omega
    obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hne
    have hd0 : d ≠ 0 := by
      rintro rfl
      exact hd ⟨0, by simp⟩
    exact (thm_field_criterion_char_ne_two F hne).mpr ⟨d, hd0, hd⟩

end GroundFieldCorollaries

section Examples

/-- Concrete `3`-dimensional mixed Dedekind Poisson algebra over any strictly ordered field `F`
(`V = F a ⊕ F b` with `a^2 = c`, `b^2 = c`, `a * b = 0`, `[a, b] = c`). -/
theorem ex_RQ_ordered (F : Type*) [Field F] [LinearOrder F] [IsStrictOrderedRing F] :
    let β := Matrix.toBilin' (diagMatrixTwo (1 : F) 1)
    let ω := Matrix.toBilin' (altMatrixTwo (F := F))
    let _ : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
      typeIIMul F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 1)
    let B := typeIIBracket F false (Fin 0 → F) (Fin 2 → F) ω
    let a : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 0 1, 0⟩
    let b : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 1 1, 0⟩
    let c : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, 0, 1⟩
    B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson ∧
      (a * a = c ∧ b * b = c ∧ a * b = 0 ∧ B a b = c) ∧
      NonAssocAlgebra.squareSubmodule F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) =
        Submodule.span F {c} ∧
      B.derivedSubmodule = Submodule.span F {c} := by
  let β := Matrix.toBilin' (diagMatrixTwo (1 : F) 1)
  let ω := Matrix.toBilin' (altMatrixTwo (F := F))
  let : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
    typeIIMul F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 1)
  have : IsScalarTower F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F))
      (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
    typeIIMul_isScalarTower F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 1)
  have : SMulCommClass F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F))
      (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
    typeIIMul_smulCommClass F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 1)
  let B := typeIIBracket F false (Fin 0 → F) (Fin 2 → F) ω
  let a : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 0 1, 0⟩
  let b : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 1 1, 0⟩
  let c : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, 0, 1⟩
  have hβ_aniso : ∀ v : Fin 2 → F, v ≠ 0 → β v v ≠ 0 := by
    intro v hv h0
    rw [diagBilinFormTwo_apply, one_mul, one_mul] at h0
    have hsq0 : v 0 * v 0 = 0 :=
      le_antisymm (h0 ▸ le_add_of_nonneg_right (mul_self_nonneg (v 1))) (mul_self_nonneg (v 0))
    have hsq1 : v 1 * v 1 = 0 :=
      le_antisymm (h0 ▸ le_add_of_nonneg_left (mul_self_nonneg (v 0))) (mul_self_nonneg (v 1))
    exact hv (funext fun i ↦ by
      fin_cases i
      · exact mul_self_eq_zero.mp hsq0
      · exact mul_self_eq_zero.mp hsq1)
  have hB : B.IsNonUnitalPoissonBracket :=
    rem_no_compatibility F false (Fin 0 → F) (Fin 2 → F) β ω
      (diagBilinFormTwo_symm 1 1) altBilinFormTwo_alt
  have hD : B.IsDedekindPoisson :=
    TypeIISpace.isDedekindPoisson F false (Fin 0 → F) (Fin 2 → F) β ω
      (diagBilinFormTwo_symm 1 1) hβ_aniso altBilinFormTwo_alt
  have haa : a * a = c := by
    refine TypeIISpace.ext (funext fun i ↦ Fin.elim0 i) rfl rfl ?_
    change β (Pi.single 0 1) (Pi.single 0 1) = 1
    rw [diagBilinFormTwo_apply]
    simp
  have hbb : b * b = c := by
    refine TypeIISpace.ext (funext fun i ↦ Fin.elim0 i) rfl rfl ?_
    change β (Pi.single 1 1) (Pi.single 1 1) = 1
    rw [diagBilinFormTwo_apply]
    simp
  have hab_mul : a * b = 0 := by
    refine TypeIISpace.ext (funext fun i ↦ Fin.elim0 i) rfl rfl ?_
    change β (Pi.single 0 1) (Pi.single 1 1) = 0
    rw [diagBilinFormTwo_apply]
    simp
  have hab : B a b = c := by
    refine TypeIISpace.ext rfl rfl rfl ?_
    change ω (Pi.single 0 1) (Pi.single 1 1) = 1
    rw [altBilinFormTwo_apply]
    simp
  have hc0 : c ≠ 0 := fun h ↦ one_ne_zero (congrArg TypeIISpace.squareCoeff h)
  have hsq_eq :
      NonAssocAlgebra.squareSubmodule F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) =
        Submodule.span F {c} := by
    apply le_antisymm
    · rw [NonAssocAlgebra.squareSubmodule_def, NonAssocAlgebra.mulSubmodule_le_iff]
      intro x _ y _
      refine Submodule.mem_span_singleton.mpr ⟨β x.activePart y.activePart, ?_⟩
      refine TypeIISpace.ext (funext fun i ↦ Fin.elim0 i) (smul_zero _) (smul_zero _) ?_
      change β x.activePart y.activePart * 1 = β x.activePart y.activePart
      exact mul_one _
    · rw [Submodule.span_le, Set.singleton_subset_iff]
      rw [← haa]
      exact NonAssocAlgebra.mul_mem_squareSubmodule a a
  have hder_eq : B.derivedSubmodule = Submodule.span F {c} := by
    apply le_antisymm
    · rw [LinearMap.derivedSubmodule_le_iff]
      intro x y
      refine Submodule.mem_span_singleton.mpr ⟨ω x.activePart y.activePart, ?_⟩
      refine TypeIISpace.ext (funext fun i ↦ Fin.elim0 i) (smul_zero _) (smul_zero _) ?_
      change ω x.activePart y.activePart * 1 = ω x.activePart y.activePart
      exact mul_one _
    · rw [Submodule.span_le, Set.singleton_subset_iff, ← hab]
      exact B.apply_mem_derivedSubmodule a b
  have hM : B.IsMixedPoisson := by
    rw [LinearMap.isMixedPoisson_iff, hsq_eq, hder_eq]
    refine ⟨?_, ?_⟩ <;> exact fun hbot ↦
      hc0 ((Submodule.mem_bot F).mp (hbot ▸ Submodule.subset_span (Set.mem_singleton c)))
  exact ⟨hB, hD, hM, ⟨haa, hbb, hab_mul, hab⟩, hsq_eq, hder_eq⟩

/-- **Example over `ℝ` and `ℚ`**: both over `ℝ` and over `ℚ`, the `3`-dimensional algebra
`F a ⊕ F b ⊕ F c` with `a^2 = b^2 = c`, `a * b = 0`, `[a, b] = c` is a mixed Dedekind Poisson
algebra satisfying `P^2 = [P, P] = F c`. -/
theorem ex_RQ :
    (let β := Matrix.toBilin' (diagMatrixTwo (1 : ℝ) 1)
     let ω := Matrix.toBilin' (altMatrixTwo (F := ℝ))
     let _ : NonUnitalCommRing (TypeIISpace ℝ false (Fin 0 → ℝ) (Fin 2 → ℝ)) :=
       typeIIMul ℝ false (Fin 0 → ℝ) (Fin 2 → ℝ) β (diagBilinFormTwo_symm 1 1)
     let B := typeIIBracket ℝ false (Fin 0 → ℝ) (Fin 2 → ℝ) ω
     let a : TypeIISpace ℝ false (Fin 0 → ℝ) (Fin 2 → ℝ) := ⟨0, 0, Pi.single 0 1, 0⟩
     let b : TypeIISpace ℝ false (Fin 0 → ℝ) (Fin 2 → ℝ) := ⟨0, 0, Pi.single 1 1, 0⟩
     let c : TypeIISpace ℝ false (Fin 0 → ℝ) (Fin 2 → ℝ) := ⟨0, 0, 0, 1⟩
     B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson ∧
       (a * a = c ∧ b * b = c ∧ a * b = 0 ∧ B a b = c) ∧
       NonAssocAlgebra.squareSubmodule ℝ (TypeIISpace ℝ false (Fin 0 → ℝ) (Fin 2 → ℝ)) =
         Submodule.span ℝ {c} ∧
       B.derivedSubmodule = Submodule.span ℝ {c}) ∧
    (let β := Matrix.toBilin' (diagMatrixTwo (1 : ℚ) 1)
     let ω := Matrix.toBilin' (altMatrixTwo (F := ℚ))
     let _ : NonUnitalCommRing (TypeIISpace ℚ false (Fin 0 → ℚ) (Fin 2 → ℚ)) :=
       typeIIMul ℚ false (Fin 0 → ℚ) (Fin 2 → ℚ) β (diagBilinFormTwo_symm 1 1)
     let B := typeIIBracket ℚ false (Fin 0 → ℚ) (Fin 2 → ℚ) ω
     let a : TypeIISpace ℚ false (Fin 0 → ℚ) (Fin 2 → ℚ) := ⟨0, 0, Pi.single 0 1, 0⟩
     let b : TypeIISpace ℚ false (Fin 0 → ℚ) (Fin 2 → ℚ) := ⟨0, 0, Pi.single 1 1, 0⟩
     let c : TypeIISpace ℚ false (Fin 0 → ℚ) (Fin 2 → ℚ) := ⟨0, 0, 0, 1⟩
     B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson ∧
       (a * a = c ∧ b * b = c ∧ a * b = 0 ∧ B a b = c) ∧
       NonAssocAlgebra.squareSubmodule ℚ (TypeIISpace ℚ false (Fin 0 → ℚ) (Fin 2 → ℚ)) =
         Submodule.span ℚ {c} ∧
       B.derivedSubmodule = Submodule.span ℚ {c}) :=
  ⟨ex_RQ_ordered ℝ, ex_RQ_ordered ℚ⟩

/-- Standard dot-product symmetric bilinear form `β(f, g) = ∑ i, f i * g i` on `I →₀ F`. -/
noncomputable def finsuppSumSquaresBilin (F I : Type*) [Field F] :
    LinearMap.BilinForm F (I →₀ F) where
  toFun f :=
    { toFun := fun g ↦ f.sum fun i a ↦ a * g i
      map_add' := fun g₁ g₂ ↦ by
        simp only [Finsupp.coe_add, Pi.add_apply, mul_add, Finsupp.sum_add]
      map_smul' := fun r g ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        calc
          (f.sum fun i a ↦ a * (r * g i)) = f.sum fun i a ↦ r * (a * g i) := by
            dsimp only [Finsupp.sum]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          _ = r * f.sum fun i a ↦ a * g i := by
            simp only [Finsupp.sum, Finset.mul_sum] }
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun g ↦ ?_
    change ((f₁ + f₂).sum fun i a ↦ a * g i) =
      (f₁.sum fun i a ↦ a * g i) + (f₂.sum fun i a ↦ a * g i)
    exact Finsupp.sum_add_index' (fun _ ↦ zero_mul _) (fun _ _ _ ↦ add_mul _ _ _)
  map_smul' r f := by
    refine LinearMap.ext fun g ↦ ?_
    change ((r • f).sum fun i a ↦ a * g i) = r * (f.sum fun i a ↦ a * g i)
    rw [Finsupp.sum_smul_index' (fun _ ↦ zero_mul _)]
    simp only [Finsupp.sum, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- `finsuppSumSquaresBilin F I` is symmetric. -/
lemma finsuppSumSquaresBilin_symm (F I : Type*) [Field F] :
    (finsuppSumSquaresBilin F I).IsSymm := by
  classical
  refine ⟨fun f g ↦ ?_⟩
  change (f.sum fun i a ↦ a * g i) = g.sum fun i b ↦ b * f i
  dsimp only [Finsupp.sum]
  rw [Finset.sum_subset (s₁ := f.support) (s₂ := f.support ∪ g.support) Finset.subset_union_left
      (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi]),
    Finset.sum_subset (s₁ := g.support) (s₂ := f.support ∪ g.support) Finset.subset_union_right
      (fun i _ hi ↦ by simp [Finsupp.notMem_support_iff.mp hi])]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Alternating bilinear form `(f, g) ↦ f i₀ * g i₁ - f i₁ * g i₀` on `I →₀ F`. -/
noncomputable def finsuppAltBilin {F I : Type*} [Field F] (i₀ i₁ : I) :
    LinearMap.BilinForm F (I →₀ F) where
  toFun f :=
    { toFun := fun g ↦ f i₀ * g i₁ - f i₁ * g i₀
      map_add' := fun g₁ g₂ ↦ by simp only [Finsupp.coe_add, Pi.add_apply]; ring
      map_smul' := fun r g ↦ by
        simp only [Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' f₁ f₂ := by
    refine LinearMap.ext fun g ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Finsupp.coe_add,
      Pi.add_apply]
    ring
  map_smul' r f := by
    refine LinearMap.ext fun g ↦ ?_
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Finsupp.coe_smul,
      Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

private lemma finsuppAltBilin_alt {F I : Type*} [Field F] (i₀ i₁ : I) :
    (finsuppAltBilin (F := F) i₀ i₁).IsAlt := fun f ↦ by
  change f i₀ * f i₁ - f i₁ * f i₀ = 0
  ring

/-- **Infinite-dimensional mixed examples**: for *any* index type `I` with at least two elements
(`[Nontrivial I]`) and any strictly ordered field `F` (such as `ℝ` or `ℚ`),
`V = ⊕_{i ∈ I} F v_i = (I →₀ F)` with `β(v_i, v_j) = δ_{ij}` yields a mixed Dedekind Poisson
algebra `TypeIISpace F false (Fin 0 → F) (I →₀ F)` whose active component `I →₀ F` has dimension
`#I`. -/
theorem rem_infinite_dim_mixed (F : Type u) (I : Type v) [Field F] [LinearOrder F]
    [IsStrictOrderedRing F] [Nontrivial I] :
    let β := finsuppSumSquaresBilin F I
    let _ : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (I →₀ F)) :=
      typeIIMul F false (Fin 0 → F) (I →₀ F) β (finsuppSumSquaresBilin_symm F I)
    ∃ (i₀ i₁ : I),
      let B := typeIIBracket F false (Fin 0 → F) (I →₀ F) (finsuppAltBilin (F := F) i₀ i₁)
      B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson ∧
        IsCanonicalTypeII F (TypeIISpace F false (Fin 0 → F) (I →₀ F)) B ∧
        Module.rank F (I →₀ F) = Cardinal.lift.{u} (Cardinal.mk I) := by
  classical
  let β := finsuppSumSquaresBilin F I
  let : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (I →₀ F)) :=
    typeIIMul F false (Fin 0 → F) (I →₀ F) β (finsuppSumSquaresBilin_symm F I)
  have : IsScalarTower F (TypeIISpace F false (Fin 0 → F) (I →₀ F))
      (TypeIISpace F false (Fin 0 → F) (I →₀ F)) :=
    typeIIMul_isScalarTower F false (Fin 0 → F) (I →₀ F) β (finsuppSumSquaresBilin_symm F I)
  have : SMulCommClass F (TypeIISpace F false (Fin 0 → F) (I →₀ F))
      (TypeIISpace F false (Fin 0 → F) (I →₀ F)) :=
    typeIIMul_smulCommClass F false (Fin 0 → F) (I →₀ F) β (finsuppSumSquaresBilin_symm F I)
  obtain ⟨i₀, i₁, hne⟩ := exists_pair_ne I
  let ω := finsuppAltBilin (F := F) i₀ i₁
  let B := typeIIBracket F false (Fin 0 → F) (I →₀ F) ω
  have hβ_aniso : ∀ f : I →₀ F, f ≠ 0 → β f f ≠ 0 := by
    intro f hf h0
    change ∑ i ∈ f.support, f i * f i = 0 at h0
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ mul_self_nonneg (f i)).mp h0
    apply hf
    ext i
    by_cases hi : i ∈ f.support
    · exact mul_self_eq_zero.mp (hzero i hi)
    · exact Finsupp.notMem_support_iff.mp hi
  have hB : B.IsNonUnitalPoissonBracket :=
    rem_no_compatibility F false (Fin 0 → F) (I →₀ F) β ω
      (finsuppSumSquaresBilin_symm F I) (finsuppAltBilin_alt i₀ i₁)
  have hII : IsCanonicalTypeII F (TypeIISpace F false (Fin 0 → F) (I →₀ F)) B :=
    TypeIISpace.isCanonicalTypeII F false (Fin 0 → F) (I →₀ F) β ω
      (finsuppSumSquaresBilin_symm F I) hβ_aniso (finsuppAltBilin_alt i₀ i₁)
  have hD : B.IsDedekindPoisson :=
    TypeIISpace.isDedekindPoisson F false (Fin 0 → F) (I →₀ F) β ω
      (finsuppSumSquaresBilin_symm F I) hβ_aniso (finsuppAltBilin_alt i₀ i₁)
  have hM : B.IsMixedPoisson := by
    rw [LinearMap.isMixedPoisson_iff_exists_mul_ne_zero_and_apply_ne_zero]
    let v₀ : I →₀ F := Finsupp.single i₀ 1
    let v₁ : I →₀ F := Finsupp.single i₁ 1
    have hv₀ : v₀ ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
    have hω_ne : ω v₀ v₁ ≠ 0 := by
      change (Finsupp.single i₀ (1 : F)) i₀ * (Finsupp.single i₁ (1 : F)) i₁ -
        (Finsupp.single i₀ (1 : F)) i₁ * (Finsupp.single i₁ (1 : F)) i₀ ≠ 0
      simp [hne, hne.symm]
    refine ⟨⟨⟨0, 0, v₀, 0⟩, ⟨0, 0, v₀, 0⟩, fun h ↦ ?_⟩,
        ⟨⟨0, 0, v₀, 0⟩, ⟨0, 0, v₁, 0⟩, fun h ↦ ?_⟩⟩
    · have hc := congrArg TypeIISpace.squareCoeff h
      change β v₀ v₀ = 0 at hc
      exact hβ_aniso v₀ hv₀ hc
    · have hc := congrArg TypeIISpace.squareCoeff h
      change ω v₀ v₁ = 0 at hc
      exact hω_ne hc
  exact ⟨i₀, i₁, hB, hD, hM, hII, rank_finsupp_self F I⟩

/-- **Finite fields of odd order (explicit form)**: for any field `F` and any non-square unit
`d : Fˣ` (which exists in particular over every finite field `𝔽_q` with `q` odd), the
`3`-dimensional algebra `F a ⊕ F b ⊕ F c` with `a^2 = c`, `b^2 = (-d) • c`, `a * b = 0`,
`[a, b] = c` is a mixed Dedekind Poisson algebra. -/
theorem ex_finite_odd (F : Type*) [Field F] (d : Fˣ) (hd : ¬ IsSquare (d : F)) :
    let β := Matrix.toBilin' (diagMatrixTwo (1 : F) (-d : F))
    let ω := Matrix.toBilin' (altMatrixTwo (F := F))
    let _ : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
      typeIIMul F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 (-d : F))
    let B := typeIIBracket F false (Fin 0 → F) (Fin 2 → F) ω
    B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson := by
  let β := Matrix.toBilin' (diagMatrixTwo (1 : F) (-d : F))
  let ω := Matrix.toBilin' (altMatrixTwo (F := F))
  let : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
    typeIIMul F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 (-d : F))
  have : IsScalarTower F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F))
      (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
    typeIIMul_isScalarTower F false (Fin 0 → F) (Fin 2 → F) β
      (diagBilinFormTwo_symm 1 (-d : F))
  have : SMulCommClass F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F))
      (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
    typeIIMul_smulCommClass F false (Fin 0 → F) (Fin 2 → F) β
      (diagBilinFormTwo_symm 1 (-d : F))
  let B := typeIIBracket F false (Fin 0 → F) (Fin 2 → F) ω
  have hβ_aniso : ∀ v : Fin 2 → F, v ≠ 0 → β v v ≠ 0 :=
    diagBilinFormTwo_aniso_of_neg_not_isSquare (by rwa [neg_neg])
  have hB : B.IsNonUnitalPoissonBracket :=
    rem_no_compatibility F false (Fin 0 → F) (Fin 2 → F) β ω
      (diagBilinFormTwo_symm 1 (-d : F)) altBilinFormTwo_alt
  have hD : B.IsDedekindPoisson :=
    TypeIISpace.isDedekindPoisson F false (Fin 0 → F) (Fin 2 → F) β ω
      (diagBilinFormTwo_symm 1 (-d : F)) hβ_aniso altBilinFormTwo_alt
  have hM : B.IsMixedPoisson := by
    rw [LinearMap.isMixedPoisson_iff_exists_mul_ne_zero_and_apply_ne_zero]
    let a : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 0 1, 0⟩
    let b : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 1 1, 0⟩
    refine ⟨⟨a, a, fun h ↦ ?_⟩, ⟨a, b, fun h ↦ ?_⟩⟩
    · have hc := congrArg TypeIISpace.squareCoeff h
      change β (Pi.single 0 1) (Pi.single 0 1) = 0 at hc
      rw [diagBilinFormTwo_apply] at hc
      simp at hc
    · have hc := congrArg TypeIISpace.squareCoeff h
      change ω (Pi.single 0 1) (Pi.single 1 1) = 0 at hc
      rw [altBilinFormTwo_apply] at hc
      simp at hc
  exact ⟨hB, hD, hM⟩

/-- Existence of the explicit family `ex_finite_odd` over every finite field of odd
characteristic. -/
theorem ex_finite_odd_exists (F : Type*) [Field F] [Finite F] (hchar : ringChar F ≠ 2) :
    ∃ d : Fˣ, ¬ IsSquare (d : F) ∧
      (let β := Matrix.toBilin' (diagMatrixTwo (1 : F) (-d : F))
       let ω := Matrix.toBilin' (altMatrixTwo (F := F))
       let _ : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
         typeIIMul F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 (-d : F))
       let B := typeIIBracket F false (Fin 0 → F) (Fin 2 → F) ω
       B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson) := by
  obtain ⟨d, hd⟩ := FiniteField.exists_nonsquare hchar
  have hd0 : d ≠ 0 := by
    rintro rfl
    exact hd ⟨0, by simp⟩
  let u : Fˣ := Units.mk0 d hd0
  exact ⟨u, hd, ex_finite_odd F u hd⟩

/-- Concrete specialization of `ex_finite_odd` over `𝔽_3` (`ZMod 3`) with `d = 2` (`-d = 1`),
giving `a^2 = b^2 = c` and `[a, b] = c`. -/
theorem ex_zmod3 :
    let u2 : (ZMod 3)ˣ := Units.mk0 2 (by decide)
    let β := Matrix.toBilin' (diagMatrixTwo (1 : ZMod 3) (-u2 : ZMod 3))
    let ω := Matrix.toBilin' (altMatrixTwo (F := ZMod 3))
    let _ : NonUnitalCommRing (TypeIISpace (ZMod 3) false (Fin 0 → ZMod 3) (Fin 2 → ZMod 3)) :=
      typeIIMul (ZMod 3) false (Fin 0 → ZMod 3) (Fin 2 → ZMod 3) β
        (diagBilinFormTwo_symm 1 (-u2 : ZMod 3))
    let B := typeIIBracket (ZMod 3) false (Fin 0 → ZMod 3) (Fin 2 → ZMod 3) ω
    B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson := by
  have hd : ¬ IsSquare ((Units.mk0 (2 : ZMod 3) (by decide) : (ZMod 3)ˣ) : ZMod 3) := by
    rintro ⟨r, hr⟩
    fin_cases r <;> revert hr <;> decide
  exact ex_finite_odd (ZMod 3) (Units.mk0 2 (by decide)) hd

/-- Symmetric `2 × 2` matrix `[[1, s], [s, d]]` over `F` used in `P_s`. -/
def offDiagMatrixTwo {F : Type*} [Field F] (s d : F) : Matrix (Fin 2) (Fin 2) F :=
  Matrix.of fun i j ↦ if i.val = 0 then (if j.val = 0 then 1 else s) else
    (if j.val = 0 then s else d)

/-- The bilinear form induced by `offDiagMatrixTwo s d` is symmetric. -/
lemma offDiagBilinFormTwo_symm {F : Type*} [Field F] (s d : F) :
    (Matrix.toBilin' (offDiagMatrixTwo s d)).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  simp only [Matrix.toBilin'_apply, offDiagMatrixTwo, Matrix.of_apply, Fin.sum_univ_two,
    Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  ring

private lemma offDiagBilinFormTwo_apply {F : Type*} [Field F] (s d : F) (x y : Fin 2 → F) :
    Matrix.toBilin' (offDiagMatrixTwo s d) x y =
      x 0 * y 0 + s * (x 0 * y 1 + x 1 * y 0) + d * (x 1 * y 1) := by
  simp only [Matrix.toBilin'_apply, offDiagMatrixTwo, Matrix.of_apply, Fin.sum_univ_two,
    Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte, one_ne_zero]
  ring

private lemma offDiagBilinFormTwo_det (s : RatFunc (ZMod 2)) :
    (LinearMap.BilinForm.toMatrix' (R₁ := RatFunc (ZMod 2)) (n := Fin 2)
      (Matrix.toBilin' (offDiagMatrixTwo s RatFunc.X))).det = RatFunc.X + s ^ 2 := by
  rw [LinearMap.BilinForm.toMatrix'_toBilin', Matrix.det_fin_two]
  simp only [offDiagMatrixTwo, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one,
    ↓reduceIte, one_ne_zero]
  rw [one_mul, sub_eq_add_neg, CharTwo.neg_eq, pow_two]

private lemma ratFunc_zmod2_aniso (s : RatFunc (ZMod 2)) (v : Fin 2 → RatFunc (ZMod 2))
    (hv : v ≠ 0) :
    Matrix.toBilin' (offDiagMatrixTwo s (RatFunc.X : RatFunc (ZMod 2))) v v ≠ 0 := by
  intro h0
  rw [offDiagBilinFormTwo_apply] at h0
  have hmid : s * (v 0 * v 1 + v 1 * v 0) = 0 := by
    have heq : v 0 * v 1 + v 1 * v 0 = (2 : RatFunc (ZMod 2)) * (v 0 * v 1) := by ring
    rw [heq, char2_two_eq_zero, zero_mul, mul_zero]
  rw [hmid, add_zero] at h0
  by_cases hv1 : v 1 = 0
  · have hv0 : v 0 = 0 := by
      rw [hv1, mul_zero, mul_zero, add_zero, mul_eq_zero] at h0
      exact h0.elim id id
    exact hv (funext fun i ↦ by fin_cases i <;> assumption)
  · apply Field.X_notMem_frobeniusSubfield_ratFunc_zmod 2
    refine Field.mem_frobeniusSubfield_iff.mpr ⟨v 0 / v 1, ?_⟩
    have hsq : RatFunc.X * (v 1 * v 1) = v 0 * v 0 := by
      rw [← sub_eq_zero, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
      exact h0
    rw [pow_two, div_mul_div_comm, div_eq_iff (mul_ne_zero hv1 hv1)]
    exact hsq.symm

/-- **An imperfect field of characteristic `2`**: over `F = 𝔽_2(t)` (`RatFunc (ZMod 2)`), the
`3`-dimensional algebra `F u ⊕ F v ⊕ F c` with `u^2 = c`, `v^2 = t c`, `u * v = 0`, `[u, v] = c`
is a mixed Dedekind Poisson algebra. -/
theorem ex_char2 :
    let F := RatFunc (ZMod 2)
    let β := Matrix.toBilin' (diagMatrixTwo (1 : F) RatFunc.X)
    let ω := Matrix.toBilin' (altMatrixTwo (F := F))
    let _ : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
      typeIIMul F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 RatFunc.X)
    let B := typeIIBracket F false (Fin 0 → F) (Fin 2 → F) ω
    B.IsNonUnitalPoissonBracket ∧ B.IsDedekindPoisson ∧ B.IsMixedPoisson := by
  let F := RatFunc (ZMod 2)
  let β := Matrix.toBilin' (diagMatrixTwo (1 : F) RatFunc.X)
  let ω := Matrix.toBilin' (altMatrixTwo (F := F))
  let : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
    typeIIMul F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 RatFunc.X)
  have : IsScalarTower F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F))
      (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
    typeIIMul_isScalarTower F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 RatFunc.X)
  have : SMulCommClass F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F))
      (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
    typeIIMul_smulCommClass F false (Fin 0 → F) (Fin 2 → F) β (diagBilinFormTwo_symm 1 RatFunc.X)
  let B := typeIIBracket F false (Fin 0 → F) (Fin 2 → F) ω
  have hβ_aniso : ∀ v : Fin 2 → F, v ≠ 0 → β v v ≠ 0 := by
    intro v hv h0
    apply ratFunc_zmod2_aniso 0 v hv
    rw [offDiagBilinFormTwo_apply, zero_mul, add_zero]
    rw [diagBilinFormTwo_apply, one_mul] at h0
    exact h0
  have hB : B.IsNonUnitalPoissonBracket :=
    rem_no_compatibility F false (Fin 0 → F) (Fin 2 → F) β ω
      (diagBilinFormTwo_symm 1 RatFunc.X) altBilinFormTwo_alt
  have hD : B.IsDedekindPoisson :=
    TypeIISpace.isDedekindPoisson F false (Fin 0 → F) (Fin 2 → F) β ω
      (diagBilinFormTwo_symm 1 RatFunc.X) hβ_aniso altBilinFormTwo_alt
  have hM : B.IsMixedPoisson := by
    rw [LinearMap.isMixedPoisson_iff_exists_mul_ne_zero_and_apply_ne_zero]
    let u : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 0 1, 0⟩
    let v : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 1 1, 0⟩
    refine ⟨⟨u, u, fun h ↦ ?_⟩, ⟨u, v, fun h ↦ ?_⟩⟩
    · have hc := congrArg TypeIISpace.squareCoeff h
      change β (Pi.single 0 1) (Pi.single 0 1) = 0 at hc
      rw [diagBilinFormTwo_apply] at hc
      simp at hc
    · have hc := congrArg TypeIISpace.squareCoeff h
      change ω (Pi.single 0 1) (Pi.single 1 1) = 0 at hc
      rw [altBilinFormTwo_apply] at hc
      simp at hc
  exact ⟨hB, hD, hM⟩

private lemma bilin_comp_matrix_det {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (β β' : LinearMap.BilinForm F (n → F)) (φ : (n → F) ≃ₗ[F] (n → F)) (lam : Fˣ)
    (hsim : ∀ u v, β' (φ u) (φ v) = (lam : F) * β u v) :
    (LinearMap.toMatrix' φ.toLinearMap).det ^ 2 *
        (LinearMap.BilinForm.toMatrix' (R₁ := F) (n := n) β').det =
      (lam : F) ^ Fintype.card n *
        (LinearMap.BilinForm.toMatrix' (R₁ := F) (n := n) β).det := by
  have hcomp : β'.comp φ.toLinearMap φ.toLinearMap = (lam : F) • β :=
    LinearMap.ext fun u ↦ LinearMap.ext fun v ↦ hsim u v
  have hmat := congrArg (LinearMap.BilinForm.toMatrix' (R₁ := F) (n := n)) hcomp
  rw [LinearMap.BilinForm.toMatrix'_comp, map_smul] at hmat
  have hdet := congrArg Matrix.det hmat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_smul] at hdet
  rw [pow_two]
  linear_combination hdet

/-- **Characteristic `2`: the off-diagonal family `P_s` over `𝔽_2(t)`**: for every
`s ∈ 𝔽_2(t)`, `P_s` with `u^2 = c`, `v^2 = t c`, `u * v = s c`, `[u, v] = c` is a mixed Dedekind
Poisson algebra, and `P_s ≅ P_{s'}` as Poisson algebras if and only if `s = s'` (via invariance
of `det B_s / det W = t + s^2` and injectivity of Frobenius). -/
theorem ex_char2_offdiag (s s' : RatFunc (ZMod 2)) :
    let F := RatFunc (ZMod 2)
    let βs := Matrix.toBilin' (offDiagMatrixTwo s RatFunc.X)
    let βs' := Matrix.toBilin' (offDiagMatrixTwo s' RatFunc.X)
    let ω := Matrix.toBilin' (altMatrixTwo (F := F))
    let insts : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
      typeIIMul F false (Fin 0 → F) (Fin 2 → F) βs (offDiagBilinFormTwo_symm s RatFunc.X)
    let insts' : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
      typeIIMul F false (Fin 0 → F) (Fin 2 → F) βs' (offDiagBilinFormTwo_symm s' RatFunc.X)
    let B := typeIIBracket F false (Fin 0 → F) (Fin 2 → F) ω
    (@LinearMap.IsNonUnitalPoissonBracket F _ _ insts _ B ∧
      @LinearMap.IsDedekindPoisson F _ _ insts _ B ∧
      @LinearMap.IsMixedPoisson F _ _ insts _ B) ∧
    ((LinearMap.BilinForm.toMatrix' (R₁ := F) (n := Fin 2) βs).det /
        (LinearMap.BilinForm.toMatrix' (R₁ := F) (n := Fin 2) ω).det = RatFunc.X + s ^ 2) ∧
    ((∃ e : @NonUnitalAlgEquiv F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F))
          (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) _ _ insts.toMul insts'.toMul _ _,
        @LinearMap.IsNonUnitalPoissonAlgHom F _ _ _ insts _ insts' _ B B
          (@NonUnitalAlgEquiv.toNonUnitalAlgHom F _ _ _
            insts.toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring _
            insts'.toNonUnitalRing.toNonUnitalSemiring.toNonUnitalNonAssocSemiring _ e)) ↔
        s = s') := by
  let F := RatFunc (ZMod 2)
  let βs := Matrix.toBilin' (offDiagMatrixTwo s RatFunc.X)
  let βs' := Matrix.toBilin' (offDiagMatrixTwo s' RatFunc.X)
  let ω := Matrix.toBilin' (altMatrixTwo (F := F))
  let insts := typeIIMul F false (Fin 0 → F) (Fin 2 → F) βs (offDiagBilinFormTwo_symm s RatFunc.X)
  let insts' :=
    typeIIMul F false (Fin 0 → F) (Fin 2 → F) βs' (offDiagBilinFormTwo_symm s' RatFunc.X)
  let B := typeIIBracket F false (Fin 0 → F) (Fin 2 → F) ω
  have hDetB : (LinearMap.BilinForm.toMatrix' (R₁ := F) (n := Fin 2) βs).det =
      RatFunc.X + s ^ 2 := offDiagBilinFormTwo_det s
  have hDetW : (LinearMap.BilinForm.toMatrix' (R₁ := F) (n := Fin 2) ω).det = 1 := by
    rw [LinearMap.BilinForm.toMatrix'_toBilin', Matrix.det_fin_two]
    simp only [altMatrixTwo, Matrix.of_apply, Fin.isValue, Fin.val_zero, Fin.val_one, ↓reduceIte,
      one_ne_zero, zero_mul, zero_sub, mul_neg, mul_one, neg_neg]
  refine ⟨?_, ?_, ?_⟩
  · let : NonUnitalCommRing (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) := insts
    let : IsScalarTower F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F))
        (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
      typeIIMul_isScalarTower F false (Fin 0 → F) (Fin 2 → F) βs
        (offDiagBilinFormTwo_symm s RatFunc.X)
    let : SMulCommClass F (TypeIISpace F false (Fin 0 → F) (Fin 2 → F))
        (TypeIISpace F false (Fin 0 → F) (Fin 2 → F)) :=
      typeIIMul_smulCommClass F false (Fin 0 → F) (Fin 2 → F) βs
        (offDiagBilinFormTwo_symm s RatFunc.X)
    refine ⟨rem_no_compatibility F false (Fin 0 → F) (Fin 2 → F) βs ω
        (offDiagBilinFormTwo_symm s RatFunc.X) altBilinFormTwo_alt,
      TypeIISpace.isDedekindPoisson F false (Fin 0 → F) (Fin 2 → F) βs ω
        (offDiagBilinFormTwo_symm s RatFunc.X) (ratFunc_zmod2_aniso s) altBilinFormTwo_alt, ?_⟩
    rw [LinearMap.isMixedPoisson_iff_exists_mul_ne_zero_and_apply_ne_zero]
    let u : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 0 1, 0⟩
    let v : TypeIISpace F false (Fin 0 → F) (Fin 2 → F) := ⟨0, 0, Pi.single 1 1, 0⟩
    refine ⟨⟨u, u, fun h ↦ ?_⟩, ⟨u, v, fun h ↦ ?_⟩⟩
    · have hc := congrArg TypeIISpace.squareCoeff h
      change βs (Pi.single 0 1) (Pi.single 0 1) = 0 at hc
      rw [offDiagBilinFormTwo_apply] at hc
      simp at hc
    · have hc := congrArg TypeIISpace.squareCoeff h
      change ω (Pi.single 0 1) (Pi.single 1 1) = 0 at hc
      rw [altBilinFormTwo_apply] at hc
      simp at hc
  · rw [hDetB, hDetW, div_one]
  · have hIso := @thm_isomorphism_typeII_concrete F _ false false (Fin 0 → F) (Fin 2 → F)
      _ _ _ _ _ (Fin 0 → F) (Fin 2 → F) _ _ _ _ _ βs ω (offDiagBilinFormTwo_symm s RatFunc.X)
      (ratFunc_zmod2_aniso s) βs' ω (offDiagBilinFormTwo_symm s' RatFunc.X)
      (ratFunc_zmod2_aniso s')
    constructor
    · intro hex
      obtain ⟨_, _, hSim⟩ := hIso.mp hex
      rcases hSim with ⟨φ, lam, hβ_sim, hω_sim⟩
      have hdetβ := bilin_comp_matrix_det βs βs' φ lam hβ_sim
      have hdetω := bilin_comp_matrix_det ω ω φ lam hω_sim
      rw [Fintype.card_fin] at hdetβ hdetω
      rw [hDetW, mul_one, mul_one] at hdetω
      have hDetB' : (LinearMap.BilinForm.toMatrix' (R₁ := F) (n := Fin 2) βs').det =
          RatFunc.X + s' ^ 2 := offDiagBilinFormTwo_det s'
      rw [hDetB, hDetB', hdetω] at hdetβ
      have hlam2 : (lam : F) ^ 2 ≠ 0 := pow_ne_zero 2 lam.ne_zero
      have hsum_eq : RatFunc.X + s' ^ 2 = RatFunc.X + s ^ 2 :=
        mul_left_cancel₀ hlam2 hdetβ
      have hsq_eq : s' ^ 2 = s ^ 2 := add_left_cancel hsum_eq
      have hdiff_sq : (s' - s) ^ 2 = 0 := by
        have h2 : (s' - s) ^ 2 = s' ^ 2 - 2 * s' * s + s ^ 2 := by ring
        rw [h2, char2_two_eq_zero, zero_mul, zero_mul, sub_zero, hsq_eq, ← two_mul,
          char2_two_eq_zero, zero_mul]
      exact (sub_eq_zero.mp (eq_zero_of_pow_eq_zero hdiff_sq)).symm
    · rintro rfl
      exact hIso.mpr ⟨rfl, rfl, SimultaneouslySimilar.refl βs ω⟩

/-- **Sharpness in characteristic `2`**: `[𝔽_2(t) : 𝔽_2(t)^2] = 2`, attained sharply by the
`2`-dimensional active component `V = 𝔽_2(t) u ⊕ 𝔽_2(t) v` of `P_s`. -/
theorem ex_char2_offdiag_sharpness :
    Field.imperfectionDegree (RatFunc (ZMod 2)) 2 = 2 ∧
      Module.finrank (RatFunc (ZMod 2)) (Fin 2 → RatFunc (ZMod 2)) = 2 :=
  ⟨Field.imperfectionDegree_ratFunc_zmod 2, Module.finrank_fin_fun (RatFunc (ZMod 2)) (n := 2)⟩

end Examples

end Papers.arxiv_2609_13767

end
