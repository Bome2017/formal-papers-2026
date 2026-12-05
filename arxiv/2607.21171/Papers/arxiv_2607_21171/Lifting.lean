module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayon Roy, Anupam Singh, "Surjectivity of
   Engel Maps over trace zero matrices in $\mathrm{M}_2(\mathcal{O})$", arXiv:2607.21171,
   https://arxiv.org/abs/2607.21171. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Lie.KostantRallis
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Papers.arxiv_2607_21171.Defs

import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Ideal.Quotient.PowTransition
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.ZMod.LocalRing

/-!
# Hensel-Type Lifting for Engel Maps over Complete Local Principal Ideal Rings

This module formalizes Section 2 of the source paper: level-tower compatibility and completeness
lifting (`lifting_complete_level`), surjectivity of the linearized Engel derivative map
$De_{m+1}$ over fields and local rings via the trace bilinear form and Nakayama's lemma,
length-2 lifting (`lemma_adelic_two`), full lifting over complete local principal ideal rings
(`prop_adelic_two`), and a concrete `ZMod 9` counterexample documenting the trace-condition
erratum in the paper's intermediate claims.

## Main declarations

- `Papers.arxiv_2607_21171.levelOneEquivResidueField`,
  `Papers.arxiv_2607_21171.residueFieldLevelRingEquiv`: canonical residue-field identifications
  for quotient rings $\mathcal{O}_j = \mathcal{O} / \mathfrak{m}^j$.
- `Papers.arxiv_2607_21171.lifting_complete_level`,
  `Papers.arxiv_2607_21171.lifting_complete_level_of_step`: Lemma 2.3, lifting compatible
  solutions across all quotient levels to $\mathrm{M}_n(\mathcal{O})$.
- `Papers.arxiv_2607_21171.surjective_slEngelDerivLin_field`,
  `Papers.arxiv_2607_21171.surjective_slEngelDerivLin_of_residue`: surjectivity of
  $De_{m+1}$ on $\mathfrak{sl}_2^\circ$ over fields and local rings.
- `Papers.arxiv_2607_21171.lemma_adelic_two`: Lemma 2.5 over length-2 local principal ideal
  rings.
- `Papers.arxiv_2607_21171.prop_adelic_two`: Proposition 2.6 over complete local principal
  ideal rings.
- `Papers.arxiv_2607_21171.erratum_zmod9_diag_mem_modMaximalSl2`,
  `Papers.arxiv_2607_21171.erratum_zmod9_deriv_ne_diag`: explicit `ZMod 9` witness showing
  $De_{m+1}$ lands in strict trace-zero matrices $\mathfrak{sl}_2^\circ$, not onto
  $\mathfrak{sl}_2(\mathcal{O}_{j+1})$.

## Source correspondence

- Section 2 (`Lie-Engel-maps.tex`, `arXiv:2607.21171`):
  - Lemma  (lines 15–20): `lifting_complete_level`.
  - Lemma  (lines 76–136): `lemma_adelic_two`, `lemma_adelic_two_sl2`.
  - Proposition  (lines 138–224): `prop_adelic_two`.

## Formalization Notes

- In `Lie-Engel-maps.tex` (lines 37, 53, 82, 126–135, 145,
  199–208, 223), the paper writes that the derivative map $De_{m+1}^{\mathcal{O}_{j+1}}$ maps
  onto $\mathfrak{sl}_2(\mathcal{O}_{j+1}) = \{P \in \mathrm{M}_2(\mathcal{O}_{j+1}) \mid
  \mathrm{tr}(P) \in \mathfrak{m}_{j+1}\}$. In fact $De_{m+1}$ is a difference of commutators
  and therefore always has trace zero (`trace_engelDeriv_succ`), so over $\mathcal{O}_2 =
  \mathbb{Z}/9\mathbb{Z}$ the matrix $\mathrm{diag}(3, 0) \in \mathfrak{sl}_2(\mathbb{Z}/9)$
  cannot lie in the image (`erratum_zmod9_deriv_ne_diag`). Modifying the remainder matrix $D_0$ by
  $-(2^{-1}\mathrm{tr}(D_0)) I$ (`exists_sl_sub_eq_smul_of_dvd`) keeps $\delta_j D = \delta_j D_0$
  while placing $D \in \mathfrak{sl}_2^\circ(\mathcal{O}_{j+1})$, where $De_{m+1}$ is genuinely
  surjective (`surjective_slEngelDerivLin_levelRing`).
-/

public section

namespace Papers.arxiv_2607_21171

open Matrix LieAlgebra.SpecialLinear

/-! ### Level-tower algebraic helpers -/

section LevelHelpers

variable (O : Type*) [CommRing O] [IsLocalRing O]

private theorem trace_map_ringHom {R S F : Type*} [CommRing R] [CommRing S]
    [FunLike F R S] [RingHomClass F R S] {n : Type*} [Fintype n]
    (f : F) (M : Matrix n n R) :
    Matrix.trace (M.map f) = f (Matrix.trace M) := by
  simp [Matrix.trace, Matrix.diag, map_sum]

theorem levelMk_surjective (j : ℕ) : Function.Surjective (levelMk O j) := by
  rw [levelMk_eq]
  exact Ideal.Quotient.mk_surjective

theorem levelMk_eq_zero_iff (j : ℕ) (x : O) :
    levelMk O j x = 0 ↔ x ∈ IsLocalRing.maximalIdeal O ^ j := by
  rw [levelMk_eq, Ideal.Quotient.eq_zero_iff_mem]

/-- Canonical ring isomorphism $\mathcal{O}_1 = \mathcal{O}/\mathfrak{m}^1 \simeq k$. -/
def levelOneEquivResidueField : levelRing O 1 ≃+* IsLocalRing.ResidueField O :=
  Ideal.quotEquivOfEq (pow_one (IsLocalRing.maximalIdeal O))

@[simp]
theorem levelOneEquivResidueField_levelMk (x : O) :
    levelOneEquivResidueField O (levelMk O 1 x) = IsLocalRing.residue O x := by
  rw [levelMk_eq]
  rfl

@[simp]
theorem levelOneEquivResidueField_symm_residue (x : O) :
    (levelOneEquivResidueField O).symm (IsLocalRing.residue O x) = levelMk O 1 x := by
  rw [levelMk_eq]
  rfl

theorem levelOneEquivResidueField_eq_levelToResidue (x : levelRing O 1) :
    levelOneEquivResidueField O x = levelToResidue O 1 le_rfl x := by
  obtain ⟨a, rfl⟩ := levelMk_surjective O 1 x
  rw [levelOneEquivResidueField_levelMk, levelToResidue_comp_levelMk]

theorem isLocalHom_levelMk (j : ℕ) (hj : 1 ≤ j) : IsLocalHom (levelMk O j) where
  map_nonunit a ha := by
    have hres : IsUnit (IsLocalRing.residue O a) := by
      rw [← levelToResidue_comp_levelMk O j hj a]
      exact ha.map (levelToResidue O j hj)
    exact isUnit_of_map_unit (IsLocalRing.residue O) a hres

theorem isLocalHom_levelToResidue (j : ℕ) (hj : 1 ≤ j) :
    IsLocalHom (levelToResidue O j hj) where
  map_nonunit x hx := by
    obtain ⟨a, rfl⟩ := levelMk_surjective O j x
    rw [levelToResidue_comp_levelMk] at hx
    exact (isUnit_of_map_unit (IsLocalRing.residue O) a hx).map (levelMk O j)

theorem levelToResidue_surjective (j : ℕ) (hj : 1 ≤ j) :
    Function.Surjective (levelToResidue O j hj) := by
  intro z
  obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
  exact ⟨levelMk O j a, levelToResidue_comp_levelMk O j hj a⟩

/-- Canonical isomorphism between the residue field of $\mathcal{O}_j$ ($j \ge 1$) and the
residue field of $\mathcal{O}$. -/
noncomputable def residueFieldLevelRingEquiv (j : ℕ) (hj : 1 ≤ j) :
    let _ : IsLocalRing (levelRing O j) := isLocalRing_levelRing O hj
    IsLocalRing.ResidueField (levelRing O j) ≃+* IsLocalRing.ResidueField O :=
  let _ : IsLocalRing (levelRing O j) := isLocalRing_levelRing O hj
  have : IsLocalHom (levelToResidue O j hj) := isLocalHom_levelToResidue O j hj
  have : IsLocalHom (levelMk O j) := isLocalHom_levelMk O j hj
  { toFun := IsLocalRing.ResidueField.lift (levelToResidue O j hj)
    invFun := IsLocalRing.ResidueField.map (levelMk O j)
    left_inv := fun z => by
      obtain ⟨x, rfl⟩ := IsLocalRing.residue_surjective z
      obtain ⟨a, rfl⟩ := levelMk_surjective O j x
      change IsLocalRing.ResidueField.map (levelMk O j)
          (IsLocalRing.ResidueField.lift (levelToResidue O j hj)
            (IsLocalRing.residue (levelRing O j) (levelMk O j a))) =
        IsLocalRing.residue (levelRing O j) (levelMk O j a)
      rw [IsLocalRing.ResidueField.lift_residue_apply, levelToResidue_comp_levelMk,
        IsLocalRing.ResidueField.map_residue]
    right_inv := fun z => by
      obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective z
      rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.lift_residue_apply,
        levelToResidue_comp_levelMk]
    map_mul' := map_mul _
    map_add' := map_add _ }

theorem residueFieldLevelRingEquiv_residue (j : ℕ) (hj : 1 ≤ j)
    [IsLocalRing (levelRing O j)] (x : levelRing O j) :
    residueFieldLevelRingEquiv O j hj (IsLocalRing.residue (levelRing O j) x) =
      levelToResidue O j hj x := by
  have : IsLocalHom (levelToResidue O j hj) := isLocalHom_levelToResidue O j hj
  exact IsLocalRing.ResidueField.lift_residue_apply (levelToResidue O j hj) x

@[simp]
theorem residueFieldLevelRingEquiv_residue_levelMk (j : ℕ) (hj : 1 ≤ j)
    [IsLocalRing (levelRing O j)] (x : O) :
    residueFieldLevelRingEquiv O j hj
      (IsLocalRing.residue (levelRing O j) (levelMk O j x)) = IsLocalRing.residue O x := by
  rw [residueFieldLevelRingEquiv_residue, levelToResidue_comp_levelMk]

@[simp]
theorem residueFieldLevelRingEquiv_symm_residue (j : ℕ) (hj : 1 ≤ j)
    [IsLocalRing (levelRing O j)] (x : O) :
    (residueFieldLevelRingEquiv O j hj).symm (IsLocalRing.residue O x) =
      IsLocalRing.residue (levelRing O j) (levelMk O j x) := by
  apply (residueFieldLevelRingEquiv O j hj).injective
  rw [RingEquiv.apply_symm_apply, residueFieldLevelRingEquiv_residue_levelMk]

theorem residue_levelMk_eq_zero_iff (j : ℕ) (hj : 1 ≤ j)
    [IsLocalRing (levelRing O j)] (x : O) :
    IsLocalRing.residue (levelRing O j) (levelMk O j x) = 0 ↔
      x ∈ IsLocalRing.maximalIdeal O := by
  rw [← (residueFieldLevelRingEquiv O j hj).map_eq_zero_iff,
    residueFieldLevelRingEquiv_residue_levelMk, IsLocalRing.residue_eq_zero_iff]

theorem neZero_two_residueField_levelRing (j : ℕ) (hj : 1 ≤ j)
    [NeZero (2 : IsLocalRing.ResidueField O)] :
    let _ : IsLocalRing (levelRing O j) := isLocalRing_levelRing O hj
    NeZero (2 : IsLocalRing.ResidueField (levelRing O j)) := by
  let _ : IsLocalRing (levelRing O j) := isLocalRing_levelRing O hj
  refine ⟨fun h => ?_⟩
  have h0 : residueFieldLevelRingEquiv O j hj
      (2 : IsLocalRing.ResidueField (levelRing O j)) = 0 := by
    rw [h, map_zero]
  rw [map_ofNat] at h0
  exact NeZero.ne (2 : IsLocalRing.ResidueField O) h0

theorem isUnit_two_levelRing (j : ℕ) [NeZero (2 : IsLocalRing.ResidueField O)] :
    IsUnit (2 : levelRing O j) := by
  have hu : IsUnit (2 : O) := isUnit_two_of_residue_char_ne_two (A := O)
  simpa only [map_ofNat] using hu.map (levelMk O j)

theorem ker_levelProj (j : ℕ) :
    RingHom.ker (levelProj O j) = (IsLocalRing.maximalIdeal O ^ j).map (levelMk O (j + 1)) := by
  ext x
  obtain ⟨a, rfl⟩ := levelMk_surjective O (j + 1) x
  rw [RingHom.mem_ker, levelProj_comp_levelMk, levelMk_eq_zero_iff]
  constructor
  · intro ha
    exact Ideal.mem_map_of_mem _ ha
  · intro hmem
    obtain ⟨b, hb, hba⟩ :=
      (Ideal.mem_map_iff_of_surjective (levelMk O (j + 1)) (levelMk_surjective O (j + 1))).mp hmem
    have hsub : a - b ∈ IsLocalRing.maximalIdeal O ^ (j + 1) := by
      rw [← levelMk_eq_zero_iff, map_sub, hba, sub_self]
    have hle : IsLocalRing.maximalIdeal O ^ (j + 1) ≤ IsLocalRing.maximalIdeal O ^ j :=
      Ideal.pow_le_pow_right (Nat.le_succ j)
    simpa using Ideal.add_mem _ (hle hsub) hb

theorem ker_levelProj_eq_span (j : ℕ) {π : O}
    (hπ : IsLocalRing.maximalIdeal O = Ideal.span {π}) :
    RingHom.ker (levelProj O j) = Ideal.span {levelMk O (j + 1) (π ^ j)} := by
  have hpow : IsLocalRing.maximalIdeal O ^ j = Ideal.span {π ^ j} := by
    rw [hπ, Ideal.span_singleton_pow]
  rw [ker_levelProj, hpow, Ideal.map_span, Set.image_singleton]

theorem levelProj_eq_zero_iff (j : ℕ) {π : O}
    (hπ : IsLocalRing.maximalIdeal O = Ideal.span {π}) (x : levelRing O (j + 1)) :
    levelProj O j x = 0 ↔ ∃ y : levelRing O (j + 1), x = levelMk O (j + 1) (π ^ j) * y := by
  rw [← RingHom.mem_ker, ker_levelProj_eq_span O j hπ, Ideal.mem_span_singleton, dvd_def]

theorem levelMk_pow_mul_self_eq_zero {j : ℕ} (hj : 1 ≤ j) {π : O}
    (hπ : IsLocalRing.maximalIdeal O = Ideal.span {π}) :
    levelMk O (j + 1) (π ^ j) * levelMk O (j + 1) (π ^ j) = 0 := by
  rw [← map_mul, levelMk_eq_zero_iff]
  have hmem : π ∈ IsLocalRing.maximalIdeal O :=
    hπ ▸ Ideal.subset_span (Set.mem_singleton π)
  have hpow : π ^ (j + j) ∈ IsLocalRing.maximalIdeal O ^ (j + j) := Ideal.pow_mem_pow hmem (j + j)
  have hle : IsLocalRing.maximalIdeal O ^ (j + j) ≤ IsLocalRing.maximalIdeal O ^ (j + 1) :=
    Ideal.pow_le_pow_right (by omega)
  rw [← pow_add]
  exact hle hpow

variable {O}

/-- If the difference of two trace-zero $2 \times 2$ matrices over a ring in which $2$ is a unit
is divisible entrywise by $\delta$, then it equals $\delta \cdot D$ for a trace-zero matrix $D$.
-/
theorem exists_sl_sub_eq_smul_of_dvd {R : Type*} [CommRing R] {δ : R} (h2 : IsUnit (2 : R))
    {A B : sl (Fin 2) R} (hdiv : ∀ i j, ∃ c : R, A.1 i j - B.1 i j = δ * c) :
    ∃ D : sl (Fin 2) R, A.1 - B.1 = δ • D.1 := by
  choose c hc using hdiv
  let D₀ : Matrix (Fin 2) (Fin 2) R := fun i j => c i j
  have hAB : A.1 - B.1 = δ • D₀ := by
    ext i j
    exact hc i j
  have htr : δ * Matrix.trace D₀ = 0 := by
    have hcongr := congrArg Matrix.trace hAB
    have hA : Matrix.trace A.1 = 0 := A.2
    have hB : Matrix.trace B.1 = 0 := B.2
    rw [Matrix.trace_sub, hA, hB, sub_zero, Matrix.trace_smul, smul_eq_mul] at hcongr
    exact hcongr.symm
  obtain ⟨u, hu⟩ := h2
  have h2u : (2 : R) * (u⁻¹ : Rˣ) = 1 := by
    rw [← hu]
    exact u.mul_inv
  let t : R := (u⁻¹ : Rˣ) * Matrix.trace D₀
  let D₁ : Matrix (Fin 2) (Fin 2) R := D₀ - t • (1 : Matrix (Fin 2) (Fin 2) R)
  have hD₁_tr : Matrix.trace D₁ = 0 := by
    simp only [D₁, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
      Nat.cast_ofNat, smul_eq_mul, t]
    have hmul : (2 : R) * ((u⁻¹ : Rˣ) * Matrix.trace D₀) = Matrix.trace D₀ := by
      rw [← mul_assoc, h2u, one_mul]
    rw [mul_comm _ (2 : R), hmul, sub_self]
  refine ⟨⟨D₁, hD₁_tr⟩, ?_⟩
  have hδt : δ * t = 0 := by
    calc δ * t = (u⁻¹ : Rˣ) * (δ * Matrix.trace D₀) := by simp only [t]; ring
      _ = 0 := by rw [htr, mul_zero]
  simp only [D₁, smul_sub, smul_smul, hδt, zero_smul, sub_zero, hAB]

theorem exists_sl_sub_eq_smul_levelRing [NeZero (2 : IsLocalRing.ResidueField O)]
    (j : ℕ) {π : O} (hπ : IsLocalRing.maximalIdeal O = Ideal.span {π})
    {A B : sl (Fin 2) (levelRing O (j + 1))}
    (heq : A.1.map (levelProj O j) = B.1.map (levelProj O j)) :
    ∃ D : sl (Fin 2) (levelRing O (j + 1)),
      A.1 - B.1 = levelMk O (j + 1) (π ^ j) • D.1 := by
  refine exists_sl_sub_eq_smul_of_dvd (isUnit_two_levelRing O (j + 1)) fun a b => ?_
  rw [← levelProj_eq_zero_iff O j hπ, map_sub]
  have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O j) => M a b) heq
  simpa [Matrix.map_apply] using sub_eq_zero.mpr hab

theorem exists_sl_sub_eq_smul_of_residue_eq {A : Type*} [CommRing A] [IsLocalRing A]
    [NeZero (2 : IsLocalRing.ResidueField A)] {π : A}
    (hπ : IsLocalRing.maximalIdeal A = Ideal.span {π})
    {P Q : sl (Fin 2) A}
    (heq : P.1.map (IsLocalRing.residue A) = Q.1.map (IsLocalRing.residue A)) :
    ∃ D : sl (Fin 2) A, P.1 - Q.1 = π • D.1 := by
  refine exists_sl_sub_eq_smul_of_dvd (isUnit_two_of_residue_char_ne_two (A := A)) fun a b => ?_
  have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField A) => M a b) heq
  have hmem : P.1 a b - Q.1 a b ∈ Ideal.span {π} := by
    rw [← hπ, ← IsLocalRing.residue_eq_zero_iff, map_sub, sub_eq_zero]
    simpa [Matrix.map_apply] using hab
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  exact ⟨c, hc⟩

end LevelHelpers

/-! ### Lemma 2.3: Completeness lifting across all quotient levels -/

section CompleteLevelLifting

private theorem smodEq_pow_iff_levelMk_eq {O : Type*} [CommRing O] [IsLocalRing O]
    (n : ℕ) (x y : O) :
    x ≡ y [SMOD (IsLocalRing.maximalIdeal O ^ n • (⊤ : Submodule O O))] ↔
      levelMk O n x = levelMk O n y := by
  rw [SModEq.sub_mem, smul_eq_mul, Ideal.mul_top, ← sub_eq_zero, ← map_sub, levelMk_eq_zero_iff]

theorem eq_of_levelMk_eq {O : Type*} [CommRing O] [IsLocalRing O]
    [IsHausdorff (IsLocalRing.maximalIdeal O) O] {X Y : O}
    (h : ∀ j : ℕ, levelMk O (j + 1) X = levelMk O (j + 1) Y) : X = Y := by
  rw [IsHausdorff.eq_iff_smodEq (I := IsLocalRing.maximalIdeal O)]
  intro n
  cases n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul]
    exact SModEq.top
  | succ j =>
    exact (smodEq_pow_iff_levelMk_eq (j + 1) X Y).mpr (h j)

/-- A compatible sequence across $\mathcal{O}_{j+1} = \mathcal{O}/\mathfrak{m}^{j+1}$ lifts to
a unique element of $\mathcal{O}$ when $\mathcal{O}$ is $\mathfrak{m}$-adically complete. -/
theorem exists_lift_of_coherent_levelRing {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    (x : ∀ j : ℕ, levelRing O (j + 1))
    (hx : ∀ j, levelProj O (j + 1) (x (j + 1)) = x j) :
    ∃! X : O, ∀ j, levelMk O (j + 1) X = x j := by
  choose f hf using fun n => levelMk_surjective O (n + 1) (x n)
  have hsucc : ∀ m : ℕ,
      f m ≡ f (m + 1) [SMOD (IsLocalRing.maximalIdeal O ^ (m + 1) • (⊤ : Submodule O O))] := by
    intro m
    rw [smodEq_pow_iff_levelMk_eq, hf m, ← hx m, ← hf (m + 1), levelProj_comp_levelMk]
  have hcauchy_succ : ∀ m : ℕ,
      f m ≡ f (m + 1) [SMOD (IsLocalRing.maximalIdeal O ^ m • (⊤ : Submodule O O))] := fun m =>
    SModEq.mono (Submodule.pow_smul_top_le (IsLocalRing.maximalIdeal O) O m.le_succ) (hsucc m)
  have hcauchy : ∀ {m n : ℕ}, m ≤ n →
      f m ≡ f n [SMOD (IsLocalRing.maximalIdeal O ^ m • (⊤ : Submodule O O))] :=
    (AdicCompletion.isAdicCauchy_iff (IsLocalRing.maximalIdeal O) O f).mpr hcauchy_succ
  obtain ⟨L, hL⟩ := IsPrecomplete.prec' f hcauchy
  have hL_eq : ∀ j : ℕ, levelMk O (j + 1) L = x j := by
    intro j
    have hcong :
        f j ≡ L [SMOD (IsLocalRing.maximalIdeal O ^ (j + 1) • (⊤ : Submodule O O))] :=
      (hsucc j).trans (hL (j + 1))
    rw [← hf j]
    exact ((smodEq_pow_iff_levelMk_eq (j + 1) (f j) L).mp hcong).symm
  exact ⟨L, hL_eq, fun L' hL' => eq_of_levelMk_eq fun j => by rw [hL' j, hL_eq j]⟩

theorem eq_of_map_levelMk_eq {O : Type*} [CommRing O] [IsLocalRing O]
    [IsHausdorff (IsLocalRing.maximalIdeal O) O] {n : Type*} {X Y : Matrix n n O}
    (h : ∀ j : ℕ, X.map (levelMk O (j + 1)) = Y.map (levelMk O (j + 1))) : X = Y := by
  ext a b
  apply eq_of_levelMk_eq
  intro j
  have hab := congrArg (fun M : Matrix n n (levelRing O (j + 1)) => M a b) (h j)
  simpa [Matrix.map_apply] using hab

theorem exists_lift_matrix_of_coherent_levelRing {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {n : Type*}
    (X : ∀ j : ℕ, Matrix n n (levelRing O (j + 1)))
    (hX : ∀ j, (X (j + 1)).map (levelProj O (j + 1)) = X j) :
    ∃! X_inf : Matrix n n O, ∀ j, X_inf.map (levelMk O (j + 1)) = X j := by
  have hentry : ∀ a b : n, ∃! x : O, ∀ j : ℕ, levelMk O (j + 1) x = X j a b := by
    intro a b
    refine exists_lift_of_coherent_levelRing (fun j => X j a b) fun j => ?_
    have hab := congrArg (fun M : Matrix n n (levelRing O (j + 1)) => M a b) (hX j)
    simpa [Matrix.map_apply] using hab
  choose X_inf hX_inf _ using hentry
  refine ⟨X_inf, fun j => ?_, fun Y hY => ?_⟩
  · ext a b
    exact hX_inf a b j
  · apply eq_of_map_levelMk_eq
    intro j
    rw [hY j]
    ext a b
    exact (hX_inf a b j).symm

theorem trace_eq_zero_of_forall_levelMk {O : Type*} [CommRing O] [IsLocalRing O]
    [IsHausdorff (IsLocalRing.maximalIdeal O) O] {n : Type*} [Fintype n]
    {X : Matrix n n O}
    (htr : ∀ j : ℕ, Matrix.trace (X.map (levelMk O (j + 1))) = 0) :
    Matrix.trace X = 0 := by
  apply eq_of_levelMk_eq
  intro j
  rw [map_zero, ← trace_map_ringHom]
  exact htr j

/-- Completeness lifting (`lifting complete level`): a coherent family of solutions to
$e_{m+1}(X_j, Y_j) = A \bmod \mathfrak{m}^{j+1}$ lifts to a solution over $\mathcal{O}$. -/
theorem lifting_complete_level {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {n : Type*} [Fintype n]
    (m : ℕ) (A : Matrix n n O)
    (X Y : ∀ j : ℕ, Matrix n n (levelRing O (j + 1)))
    (hX : ∀ j, (X (j + 1)).map (levelProj O (j + 1)) = X j)
    (hY : ∀ j, (Y (j + 1)).map (levelProj O (j + 1)) = Y j)
    (hsol : ∀ j, engelMap (m + 1) (X j) (Y j) = A.map (levelMk O (j + 1))) :
    ∃ X_inf Y_inf : Matrix n n O,
      (∀ j, X_inf.map (levelMk O (j + 1)) = X j) ∧
      (∀ j, Y_inf.map (levelMk O (j + 1)) = Y j) ∧
      engelMap (m + 1) X_inf Y_inf = A := by
  obtain ⟨X_inf, hX_inf, _⟩ := exists_lift_matrix_of_coherent_levelRing X hX
  obtain ⟨Y_inf, hY_inf, _⟩ := exists_lift_matrix_of_coherent_levelRing Y hY
  refine ⟨X_inf, Y_inf, hX_inf, hY_inf, ?_⟩
  apply eq_of_map_levelMk_eq
  intro j
  rw [engelMap_map, hX_inf j, hY_inf j, hsol j]

/-- Inductive wrapper for `lifting_complete_level`: given a level-1 base solution and an
inductive one-level lifting step preserving a predicate `P`, builds the coherent tower and lifts
to $\mathrm{M}_n(\mathcal{O})$. -/
theorem lifting_complete_level_of_step {O : Type*} [CommRing O] [IsLocalRing O]
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O] {n : Type*} [Fintype n]
    (m : ℕ) (A : Matrix n n O)
    (P : ∀ j : ℕ, Matrix n n (levelRing O (j + 1)) →
      Matrix n n (levelRing O (j + 1)) → Prop)
    (X₀ Y₀ : Matrix n n (levelRing O 1))
    (hP₀ : P 0 X₀ Y₀)
    (hsol₀ : engelMap (m + 1) X₀ Y₀ = A.map (levelMk O 1))
    (hstep : ∀ (j : ℕ) (Xj Yj : Matrix n n (levelRing O (j + 1))),
      P j Xj Yj → engelMap (m + 1) Xj Yj = A.map (levelMk O (j + 1)) →
      ∃ X' Y' : Matrix n n (levelRing O (j + 2)),
        P (j + 1) X' Y' ∧
        X'.map (levelProj O (j + 1)) = Xj ∧
        Y'.map (levelProj O (j + 1)) = Yj ∧
        engelMap (m + 1) X' Y' = A.map (levelMk O (j + 2))) :
    ∃ X_inf Y_inf : Matrix n n O,
      X_inf.map (levelMk O 1) = X₀ ∧
      Y_inf.map (levelMk O 1) = Y₀ ∧
      (∀ j, P j (X_inf.map (levelMk O (j + 1))) (Y_inf.map (levelMk O (j + 1)))) ∧
      engelMap (m + 1) X_inf Y_inf = A := by
  let S (j : ℕ) : Type _ :=
    { p : Matrix n n (levelRing O (j + 1)) × Matrix n n (levelRing O (j + 1)) //
      P j p.1 p.2 ∧ engelMap (m + 1) p.1 p.2 = A.map (levelMk O (j + 1)) }
  let stepFn : ∀ j : ℕ, S j → S (j + 1) := fun j ⟨⟨Xj, Yj⟩, hP, hsol⟩ =>
    let ex := hstep j Xj Yj hP hsol
    ⟨(Classical.choose ex, Classical.choose (Classical.choose_spec ex)),
      (Classical.choose_spec (Classical.choose_spec ex)).1,
      (Classical.choose_spec (Classical.choose_spec ex)).2.2.2⟩
  let seq : ∀ j : ℕ, S j := Nat.rec ⟨(X₀, Y₀), hP₀, hsol₀⟩ stepFn
  have hcohX : ∀ j : ℕ, ((seq (j + 1)).1.1).map (levelProj O (j + 1)) = (seq j).1.1 := fun j =>
    (Classical.choose_spec (Classical.choose_spec
      (hstep j _ _ (seq j).2.1 (seq j).2.2))).2.1
  have hcohY : ∀ j : ℕ, ((seq (j + 1)).1.2).map (levelProj O (j + 1)) = (seq j).1.2 := fun j =>
    (Classical.choose_spec (Classical.choose_spec
      (hstep j _ _ (seq j).2.1 (seq j).2.2))).2.2.1
  obtain ⟨X_inf, Y_inf, hX_inf, hY_inf, heq⟩ :=
    lifting_complete_level m A (fun j => (seq j).1.1) (fun j => (seq j).1.2)
      hcohX hcohY (fun j => (seq j).2.2)
  refine ⟨X_inf, Y_inf, ?_, ?_, ?_, heq⟩
  · simpa [seq] using hX_inf 0
  · simpa [seq] using hY_inf 0
  · intro j
    rw [hX_inf j, hY_inf j]
    exact (seq j).2.1

end CompleteLevelLifting

/-! ### Surjectivity of $De_{m+1}$ over fields and local rings -/

section DerivativeSurjectivity

private def slAdStep {k : Type*} [Field k] (g₂ : Matrix (Fin 2) (Fin 2) k) :
    ℕ → sl (Fin 2) k → sl (Fin 2) k
  | 0, T => T
  | r + 1, T =>
    ⟨g₂ * (slAdStep g₂ r T).1 - (slAdStep g₂ r T).1 * g₂, by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_sub, Matrix.trace_mul_comm,
        sub_self]⟩

private theorem slAdStep_succ {k : Type*} [Field k] (g₂ : Matrix (Fin 2) (Fin 2) k)
    (r : ℕ) (T : sl (Fin 2) k) :
    (slAdStep g₂ (r + 1) T).1 = g₂ * (slAdStep g₂ r T).1 - (slAdStep g₂ r T).1 * g₂ := rfl

private theorem trace_lie_left {k : Type*} [Field k]
    (X Y : Matrix (Fin 2) (Fin 2) k) (T : sl (Fin 2) k) :
    Matrix.trace ((X * Y - Y * X) * T.1) = Matrix.trace (X * (Y * T.1 - T.1 * Y)) := by
  have h1 : Matrix.trace (Y * X * T.1) = Matrix.trace (X * (T.1 * Y)) := by
    rw [Matrix.mul_assoc, Matrix.trace_mul_comm Y, Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc, h1]

private theorem trace_engelDeriv_zero_right_mul_slAdStep {k : Type*} [Field k]
    (g₁ g₂ : Matrix (Fin 2) (Fin 2) k) (X₀ T : sl (Fin 2) k) :
    ∀ r s : ℕ,
      Matrix.trace (engelDeriv r g₁ g₂ X₀.1 0 * (slAdStep g₂ s T).1) =
        Matrix.trace (X₀.1 * (slAdStep g₂ (s + r) T).1)
  | 0, s => by simp
  | r + 1, s => by
    have hstep : engelDeriv (r + 1) g₁ g₂ X₀.1 0 =
        engelDeriv r g₁ g₂ X₀.1 0 * g₂ - g₂ * engelDeriv r g₁ g₂ X₀.1 0 := by
      rw [engelDeriv_succ, engelMap_zero_left, sub_zero, engelMap_one]
    rw [hstep, trace_lie_left]
    change Matrix.trace (engelDeriv r g₁ g₂ X₀.1 0 * (slAdStep g₂ (s + 1) T).1) =
      Matrix.trace (X₀.1 * (slAdStep g₂ (s + (r + 1)) T).1)
    rw [trace_engelDeriv_zero_right_mul_slAdStep g₁ g₂ X₀ T r (s + 1),
      show s + 1 + r = s + (r + 1) by omega]

private theorem slAdStep_succ_mem_orthogonal {k : Type*} [Field k]
    (g₂ : Matrix (Fin 2) (Fin 2) k) (r : ℕ) (T : sl (Fin 2) k) :
    slAdStep g₂ (r + 1) T ∈ (traceBilinFormSl (Fin 2) k).orthogonal
      ((Subalgebra.centralizer k ({g₂} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
        (Submodule.ofClass (sl (Fin 2) k)).subtype) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff]
  intro γ hγ
  change γ.1 ∈ Subalgebra.centralizer k ({g₂} : Set (Matrix (Fin 2) (Fin 2) k)) at hγ
  rw [Subalgebra.mem_centralizer_iff] at hγ
  have hcomm : γ.1 * g₂ = g₂ * γ.1 := (hγ g₂ rfl).symm
  rw [traceBilinFormSl_apply, slAdStep_succ, Matrix.mul_sub, Matrix.trace_sub, ← Matrix.mul_assoc,
    hcomm, Matrix.mul_assoc, Matrix.trace_mul_comm g₂, ← Matrix.mul_assoc, sub_self]

private theorem traceBilinFormSl_orthogonal_eq_bot_iff {k : Type*} [Field k] [NeZero (2 : k)]
    (U : Submodule k (sl (Fin 2) k)) :
    (traceBilinFormSl (Fin 2) k).orthogonal U = ⊥ ↔ U = ⊤ := by
  have : Invertible (Fintype.card (Fin 2) : k) :=
    invertibleOfNonzero (by simpa using (NeZero.ne (2 : k)))
  have : Module.Finite k (sl (Fin 2) k) := Module.Finite.of_basis (TauCeti.slFinTwoBasis k)
  have hnd : (traceBilinFormSl (Fin 2) k).Nondegenerate :=
    nondegenerate_traceBilinFormSl (Fin 2) k
  constructor
  · intro hU
    have hdim : Module.finrank k ((traceBilinFormSl (Fin 2) k).orthogonal U) =
        Module.finrank k (sl (Fin 2) k) - Module.finrank k U :=
      LinearMap.BilinForm.finrank_orthogonal hnd U
    rw [hU, finrank_bot] at hdim
    have hle : Module.finrank k (sl (Fin 2) k) ≤ Module.finrank k U :=
      Nat.sub_eq_zero_iff_le.mp hdim.symm
    exact Submodule.eq_top_of_finrank_eq (le_antisymm (Submodule.finrank_le U) hle)
  · rintro rfl
    exact LinearMap.BilinForm.orthogonal_top_eq_bot hnd

/-- Over any field $k$ of characteristic $\neq 2$, if $Z(\bar e_m(g_1, g_2)) \cap Z(g_2) = 0$
and $Z(g_2) \cap Z(g_2)^\perp = 0$ in $\mathfrak{sl}_2(k)$, then the derivative map
$De_{m+1} \colon \mathfrak{sl}_2(k)^2 \to \mathfrak{sl}_2(k)$ is surjective. -/
theorem surjective_slEngelDerivLin_field {k : Type*} [Field k] [NeZero (2 : k)]
    (m : ℕ) (g₁ g₂ : Matrix (Fin 2) (Fin 2) k)
    (hZ :
      ((Subalgebra.centralizer k
          ({engelMap m g₁ g₂} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) k)).subtype) ⊓
        ((Subalgebra.centralizer k ({g₂} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) k)).subtype) = ⊥)
    (hO :
      ((Subalgebra.centralizer k ({g₂} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) k)).subtype) ⊓
        (traceBilinFormSl (Fin 2) k).orthogonal
          ((Subalgebra.centralizer k ({g₂} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
            (Submodule.ofClass (sl (Fin 2) k)).subtype) = ⊥) :
    Function.Surjective (slEngelDerivLin m g₁ g₂) := by
  have : Invertible (Fintype.card (Fin 2) : k) :=
    invertibleOfNonzero (by simpa using (NeZero.ne (2 : k)))
  rw [← LinearMap.range_eq_top, ← traceBilinFormSl_orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro T hT
  rw [LinearMap.BilinForm.mem_orthogonal_iff] at hT
  have hT_pair : ∀ X Y : sl (Fin 2) k,
      Matrix.trace (engelDeriv (m + 1) g₁ g₂ X.1 Y.1 * T.1) = 0 := by
    intro X Y
    have h := hT (slEngelDerivLin m g₁ g₂ (X, Y)) ⟨(X, Y), rfl⟩
    simpa [traceBilinFormSl_apply, val_slEngelDerivLin] using h
  have hUm1 : slAdStep g₂ (m + 1) T = 0 := by
    apply (nondegenerate_traceBilinFormSl (Fin 2) k).2
    intro X
    rw [traceBilinFormSl_apply]
    have h0 := hT_pair X 0
    simp only [ZeroMemClass.coe_zero] at h0
    have heq := trace_engelDeriv_zero_right_mul_slAdStep g₁ g₂ X T (m + 1) 0
    rw [zero_add] at heq
    change Matrix.trace (engelDeriv (m + 1) g₁ g₂ X.1 0 * T.1) =
      Matrix.trace (X.1 * (slAdStep g₂ (m + 1) T).1) at heq
    rw [h0] at heq
    exact heq.symm
  have hU_down : ∀ d : ℕ, d ≤ m → slAdStep g₂ (m + 1 - d) T = 0 := by
    intro d
    induction d with
    | zero =>
      intro _
      simpa using hUm1
    | succ d ih =>
      intro hd
      have ih' := ih (Nat.le_of_succ_le hd)
      obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m - d ≠ 0)
      have hm1 : m + 1 - d = s + 2 := by omega
      have hm2 : m + 1 - (d + 1) = s + 1 := by omega
      rw [hm2]
      rw [hm1] at ih'
      have hcent :
          slAdStep g₂ (s + 1) T ∈
            (Subalgebra.centralizer k ({g₂} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
              (Submodule.ofClass (sl (Fin 2) k)).subtype := by
        change (slAdStep g₂ (s + 1) T).1 ∈
          Subalgebra.centralizer k ({g₂} : Set (Matrix (Fin 2) (Fin 2) k))
        rw [Subalgebra.mem_centralizer_iff]
        intro M hM
        rcases hM with rfl
        have hsub : M * (slAdStep M (s + 1) T).1 - (slAdStep M (s + 1) T).1 * M = 0 := by
          rw [← slAdStep_succ, ih']
          rfl
        exact sub_eq_zero.mp hsub
      have hortho := slAdStep_succ_mem_orthogonal g₂ s T
      exact (Submodule.eq_bot_iff _).mp hO _ (Submodule.mem_inf.mpr ⟨hcent, hortho⟩)
  have hU1 : slAdStep g₂ 1 T = 0 := by
    have h := hU_down m le_rfl
    simpa using h
  have hT_g2 :
      T ∈ (Subalgebra.centralizer k ({g₂} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
        (Submodule.ofClass (sl (Fin 2) k)).subtype := by
    change T.1 ∈ Subalgebra.centralizer k ({g₂} : Set (Matrix (Fin 2) (Fin 2) k))
    rw [Subalgebra.mem_centralizer_iff]
    intro M hM
    rcases hM with rfl
    have hsub : M * T.1 - T.1 * M = 0 := by
      change M * (slAdStep M 0 T).1 - (slAdStep M 0 T).1 * M = 0
      rw [← slAdStep_succ, hU1]
      rfl
    exact sub_eq_zero.mp hsub
  let W : sl (Fin 2) k :=
    ⟨engelMap m g₁ g₂ * T.1 - T.1 * engelMap m g₁ g₂, by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_sub, Matrix.trace_mul_comm,
        sub_self]⟩
  have hW : W = 0 := by
    apply (nondegenerate_traceBilinFormSl (Fin 2) k).2
    intro Y
    rw [traceBilinFormSl_apply]
    have h0 := hT_pair 0 Y
    rw [engelDeriv_succ, engelMap_one, engelMap_one, Matrix.sub_mul, Matrix.trace_sub,
      trace_lie_left, trace_lie_left] at h0
    have hU1_val : g₂ * T.1 - T.1 * g₂ = 0 := by
      change (slAdStep g₂ 1 T).1 = 0
      rw [hU1]
      rfl
    rw [hU1_val, Matrix.mul_zero, Matrix.trace_zero, zero_sub, neg_eq_zero] at h0
    exact h0
  have hT_em :
      T ∈ (Subalgebra.centralizer k
          ({engelMap m g₁ g₂} : Set (Matrix (Fin 2) (Fin 2) k))).toSubmodule.comap
        (Submodule.ofClass (sl (Fin 2) k)).subtype := by
    change T.1 ∈ Subalgebra.centralizer k ({engelMap m g₁ g₂} : Set (Matrix (Fin 2) (Fin 2) k))
    rw [Subalgebra.mem_centralizer_iff]
    intro M hM
    rcases hM with rfl
    exact sub_eq_zero.mp (congrArg Subtype.val hW)
  exact (Submodule.eq_bot_iff _).mp hZ _ (Submodule.mem_inf.mpr ⟨hT_em, hT_g2⟩)

/-- Nakayama lifting of surjectivity of `slEngelDerivLin` along any surjective ring homomorphism
whose kernel lies in the Jacobson radical. -/
theorem surjective_slEngelDerivLin_of_ringHom {A k : Type*} [CommRing A] [CommRing k]
    (φ : A →+* k) (hφ : Function.Surjective φ) (hker : RingHom.ker φ ≤ Ring.jacobson A)
    (m : ℕ) (g₁ g₂ : Matrix (Fin 2) (Fin 2) A)
    (hsurj : Function.Surjective (slEngelDerivLin m (g₁.map φ) (g₂.map φ))) :
    Function.Surjective (slEngelDerivLin m g₁ g₂) := by
  have : Module.Finite A (sl (Fin 2) A) := Module.Finite.of_basis (TauCeti.slFinTwoBasis A)
  let I : Ideal A := RingHom.ker φ
  refine LinearMap.surjective_of_surjective_comp_mkQ (slEngelDerivLin m g₁ g₂) I hker ?_
  intro q
  obtain ⟨P, rfl⟩ := Submodule.Quotient.mk_surjective _ q
  let Pbar : sl (Fin 2) k :=
    ⟨P.1.map φ, by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
      have hP : Matrix.trace P.1 = 0 := P.2
      rw [hP, map_zero]⟩
  obtain ⟨⟨Xbar, Ybar⟩, hXYbar⟩ := hsurj Pbar
  have liftSl : ∀ Zbar : sl (Fin 2) k,
      ∃ Z : sl (Fin 2) A, Z.1.map φ = Zbar.1 := by
    intro Zbar
    obtain ⟨a₀₁, ha₀₁⟩ := hφ (Zbar.1 0 1)
    obtain ⟨a₁₀, ha₁₀⟩ := hφ (Zbar.1 1 0)
    obtain ⟨a₀₀, ha₀₀⟩ := hφ (Zbar.1 0 0)
    refine ⟨(TauCeti.slFinTwoEquivFun A).symm ![a₀₁, a₁₀, a₀₀], ?_⟩
    ext i j
    have htr : Zbar.1 1 1 = -Zbar.1 0 0 := TauCeti.val_one_one_eq_neg_val_zero_zero Zbar
    fin_cases i <;> fin_cases j <;> simp [ha₀₁, ha₁₀, ha₀₀, htr]
  obtain ⟨X, hX⟩ := liftSl Xbar
  obtain ⟨Y, hY⟩ := liftSl Ybar
  refine ⟨(X, Y), ?_⟩
  simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
  rw [Submodule.Quotient.eq]
  let R : sl (Fin 2) A := slEngelDerivLin m g₁ g₂ (X, Y)
  have hRP_map : R.1.map φ = P.1.map φ := by
    have hval := congrArg Subtype.val hXYbar
    simp only [val_slEngelDerivLin] at hval
    have hR_val : R.1 = engelDeriv (m + 1) g₁ g₂ X.1 Y.1 := val_slEngelDerivLin m g₁ g₂ (X, Y)
    rw [hR_val, engelDeriv_map, hX, hY]
    exact hval
  have hmem_ker : ∀ i j : Fin 2, (R - P).1 i j ∈ I := by
    intro i j
    rw [RingHom.mem_ker]
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) k => M i j) hRP_map
    simpa [Matrix.map_apply, sub_eq_zero] using hij
  have hexp := TauCeti.eq_smul_single_add_smul_single_add_smul_singleSubSingle
    (R - P) zero_ne_one
  rw [hexp]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem_smul (hmem_ker 0 1) Submodule.mem_top
  · exact Submodule.smul_mem_smul (hmem_ker 1 0) Submodule.mem_top
  · exact Submodule.smul_mem_smul (hmem_ker 0 0) Submodule.mem_top

/-- Over any local ring $A$, surjectivity of $De_{m+1}$ over the residue field lifts to
surjectivity of $De_{m+1}$ over $A$. -/
theorem surjective_slEngelDerivLin_of_residue {A : Type*} [CommRing A] [IsLocalRing A]
    (m : ℕ) (g₁ g₂ : Matrix (Fin 2) (Fin 2) A)
    (hsurj : Function.Surjective
      (slEngelDerivLin m (g₁.map (IsLocalRing.residue A)) (g₂.map (IsLocalRing.residue A)))) :
    Function.Surjective (slEngelDerivLin m g₁ g₂) :=
  surjective_slEngelDerivLin_of_ringHom (IsLocalRing.residue A)
    IsLocalRing.residue_surjective
    (by rw [IsLocalRing.ker_residue, IsLocalRing.ringJacobson_eq_maximalIdeal])
    m g₁ g₂ hsurj

theorem surjective_slEngelDerivLin_levelRing {O : Type*} [CommRing O] [IsLocalRing O]
    (j : ℕ) (hj : 1 ≤ j) (m : ℕ) (g₁ g₂ : Matrix (Fin 2) (Fin 2) (levelRing O j))
    (hsurj : Function.Surjective
      (slEngelDerivLin m (g₁.map (levelToResidue O j hj)) (g₂.map (levelToResidue O j hj)))) :
    Function.Surjective (slEngelDerivLin m g₁ g₂) := by
  let _ : IsLocalRing (levelRing O j) := isLocalRing_levelRing O hj
  have hker : RingHom.ker (levelToResidue O j hj) ≤ Ring.jacobson (levelRing O j) := by
    rw [IsLocalRing.ringJacobson_eq_maximalIdeal, maximalIdeal_levelRing_eq O hj]
    intro x hx
    obtain ⟨a, rfl⟩ := levelMk_surjective O j x
    rw [RingHom.mem_ker, levelToResidue_comp_levelMk, IsLocalRing.residue_eq_zero_iff] at hx
    exact Ideal.mem_map_of_mem _ hx
  exact surjective_slEngelDerivLin_of_ringHom (levelToResidue O j hj)
    (levelToResidue_surjective O j hj) hker m g₁ g₂ hsurj

end DerivativeSurjectivity

/-! ### Lemma 2.5: Lifting to length-2 local principal ideal rings -/

section LemmaAdelicTwo

/-- General-$m$ lifting over any local principal ideal ring $\mathcal{O}_2$ with
$\mathfrak{m}_2^2 = 0$ and residue characteristic $\neq 2$. -/
theorem lemma_adelic_of_maximalIdeal_sq_eq_bot {O₂ : Type*} [CommRing O₂] [IsLocalRing O₂]
    [IsPrincipalIdealRing O₂] [NeZero (2 : IsLocalRing.ResidueField O₂)]
    (hm2 : IsLocalRing.maximalIdeal O₂ ^ 2 = ⊥)
    (m : ℕ) (g₁bar g₂bar : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂))
    (hZ :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
          ({engelMap m g₁bar g₂bar} :
            Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) ⊓
        ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) = ⊥)
    (hO :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) ⊓
        (traceBilinFormSl (Fin 2) (IsLocalRing.ResidueField O₂)).orthogonal
          ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
            ({g₂bar} :
              Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
            (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) = ⊥)
    (h : sl (Fin 2) O₂)
    (hh : h.1.map (IsLocalRing.residue O₂) = engelMap (m + 1) g₁bar g₂bar) :
    ∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) O₂,
      h₁.map (IsLocalRing.residue O₂) = g₁bar ∧
      h₂.map (IsLocalRing.residue O₂) = g₂bar ∧
      engelMap (m + 1) h₁ h₂ = h.1 := by
  have liftMat : ∀ Mbar : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂),
      ∃ M : Matrix (Fin 2) (Fin 2) O₂, M.map (IsLocalRing.residue O₂) = Mbar := by
    intro Mbar
    choose f hf using fun i j => IsLocalRing.residue_surjective (Mbar i j)
    exact ⟨f, by ext i j; exact hf i j⟩
  obtain ⟨g₁, hg₁⟩ := liftMat g₁bar
  obtain ⟨g₂, hg₂⟩ := liftMat g₂bar
  obtain ⟨π, hπ⟩ := exists_generator_maximalIdeal O₂
  have hπ2 : π * π = 0 := by
    have hmem : π * π ∈ IsLocalRing.maximalIdeal O₂ ^ 2 := by
      rw [← sq]
      exact Ideal.pow_mem_pow (hπ ▸ Ideal.subset_span (Set.mem_singleton π)) 2
    rwa [hm2, Ideal.mem_bot] at hmem
  let B : sl (Fin 2) O₂ := ⟨engelMap (m + 1) g₁ g₂, trace_engelMap_succ m g₁ g₂⟩
  have hBh : B.1.map (IsLocalRing.residue O₂) = h.1.map (IsLocalRing.residue O₂) := by
    change (engelMap (m + 1) g₁ g₂).map (IsLocalRing.residue O₂) = h.1.map (IsLocalRing.residue O₂)
    rw [engelMap_map, hg₁, hg₂, hh]
  obtain ⟨D, hD⟩ := exists_sl_sub_eq_smul_of_residue_eq hπ hBh.symm
  have hsurj_bar : Function.Surjective
      (slEngelDerivLin m (g₁.map (IsLocalRing.residue O₂)) (g₂.map (IsLocalRing.residue O₂))) := by
    rw [hg₁, hg₂]
    exact surjective_slEngelDerivLin_field m g₁bar g₂bar hZ hO
  have hsurj := surjective_slEngelDerivLin_of_residue m g₁ g₂ hsurj_bar
  obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj D
  have hXY_val : engelDeriv (m + 1) g₁ g₂ X.1 Y.1 = D.1 := by
    have hcongr := congrArg Subtype.val hXY
    simpa [val_slEngelDerivLin] using hcongr
  have hπ_res : IsLocalRing.residue O₂ π = 0 :=
    (IsLocalRing.residue_eq_zero_iff π).mpr (hπ ▸ Ideal.subset_span (Set.mem_singleton π))
  refine ⟨g₁ + π • X.1, g₂ + π • Y.1, ?_, ?_, ?_⟩
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂) => M i j)
      hg₁
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, smul_eq_mul,
      map_mul, hπ_res, zero_mul, add_zero] at hij ⊢
    exact hij
  · ext i j
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂) => M i j)
      hg₂
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, smul_eq_mul,
      map_mul, hπ_res, zero_mul, add_zero] at hij ⊢
    exact hij
  · rw [engelMap_add_sq_zero hπ2 (m + 1) g₁ g₂ X.1 Y.1, hXY_val, ← hD]
    change engelMap (m + 1) g₁ g₂ + (h.1 - engelMap (m + 1) g₁ g₂) = h.1
    abel

/-- Length-2 lifting (`lem-adelic 2`): lifting $e_2$ across a local principal ideal ring
$\mathcal{O}_2$ with $\mathfrak{m}_2^2 = 0$. -/
theorem lemma_adelic_two {O₂ : Type*} [CommRing O₂] [IsLocalRing O₂]
    [IsPrincipalIdealRing O₂] [NeZero (2 : IsLocalRing.ResidueField O₂)]
    (hm2 : IsLocalRing.maximalIdeal O₂ ^ 2 = ⊥)
    (g₁bar g₂bar : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂))
    (hZ :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
          ({engelMap 1 g₁bar g₂bar} :
            Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) ⊓
        ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) = ⊥)
    (hO :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) ⊓
        (traceBilinFormSl (Fin 2) (IsLocalRing.ResidueField O₂)).orthogonal
          ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
            ({g₂bar} :
              Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
            (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) = ⊥)
    (h : sl (Fin 2) O₂)
    (hh : h.1.map (IsLocalRing.residue O₂) = engelMap 2 g₁bar g₂bar) :
    ∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) O₂,
      h₁.map (IsLocalRing.residue O₂) = g₁bar ∧
      h₂.map (IsLocalRing.residue O₂) = g₂bar ∧
      engelMap 2 h₁ h₂ = h.1 :=
  lemma_adelic_of_maximalIdeal_sq_eq_bot hm2 1 g₁bar g₂bar hZ hO h hh

/-- Specialization of `lemma_adelic_two` with $\bar{g}_1, \bar{g}_2 \in \mathrm{SL}_2(k)$. -/
theorem lemma_adelic_two_sl2 {O₂ : Type*} [CommRing O₂] [IsLocalRing O₂]
    [IsPrincipalIdealRing O₂] [NeZero (2 : IsLocalRing.ResidueField O₂)]
    (hm2 : IsLocalRing.maximalIdeal O₂ ^ 2 = ⊥)
    (g₁bar g₂bar : Matrix.SpecialLinearGroup (Fin 2) (IsLocalRing.ResidueField O₂))
    (hZ :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
          ({engelMap 1 g₁bar.1 g₂bar.1} :
            Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) ⊓
        ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
          ({g₂bar.1} :
            Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) = ⊥)
    (hO :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
          ({g₂bar.1} :
            Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) ⊓
        (traceBilinFormSl (Fin 2) (IsLocalRing.ResidueField O₂)).orthogonal
          ((Subalgebra.centralizer (IsLocalRing.ResidueField O₂)
            ({g₂bar.1} :
              Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O₂)))).toSubmodule.comap
            (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O₂))).subtype) = ⊥)
    (h : sl (Fin 2) O₂)
    (hh : h.1.map (IsLocalRing.residue O₂) = engelMap 2 g₁bar.1 g₂bar.1) :
    ∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) O₂,
      h₁.map (IsLocalRing.residue O₂) = g₁bar.1 ∧
      h₂.map (IsLocalRing.residue O₂) = g₂bar.1 ∧
      engelMap 2 h₁ h₂ = h.1 :=
  lemma_adelic_two hm2 g₁bar.1 g₂bar.1 hZ hO h hh

end LemmaAdelicTwo

/-! ### Proposition 2.6: Lifting to complete local principal ideal rings -/

section PropAdelicTwo

private theorem engelMap_map_ringEquiv {R S : Type*} [CommRing R] [CommRing S] {n : Type*}
    [Fintype n] (e : R ≃+* S) (m : ℕ) (X Y : Matrix n n R) :
    (engelMap m X Y).map e = engelMap m (X.map e) (Y.map e) :=
  engelMap_map (e : R →+* S) m X Y

private def slMapRingEquiv {k₁ k₂ : Type*} [Field k₁] [Field k₂] (e : k₁ ≃+* k₂) :
    sl (Fin 2) k₁ ≃+ sl (Fin 2) k₂ where
  toFun P :=
    ⟨P.1.map e, by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom e]
      have hP : Matrix.trace P.1 = 0 := P.2
      rw [hP, map_zero]⟩
  invFun Q :=
    ⟨Q.1.map e.symm, by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom e.symm]
      have hQ : Matrix.trace Q.1 = 0 := Q.2
      rw [hQ, map_zero]⟩
  left_inv P := by ext i j; simp
  right_inv Q := by ext i j; simp
  map_add' P Q := by ext i j; simp

private theorem mem_centralizer_comap_map_ringEquiv {k₁ k₂ : Type*} [Field k₁] [Field k₂]
    (e : k₁ ≃+* k₂) (D : Matrix (Fin 2) (Fin 2) k₁) (P : sl (Fin 2) k₁) :
    slMapRingEquiv e P ∈
        (Subalgebra.centralizer k₂ ({D.map e} : Set (Matrix (Fin 2) (Fin 2) k₂))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) k₂)).subtype ↔
      P ∈ (Subalgebra.centralizer k₁ ({D} : Set (Matrix (Fin 2) (Fin 2) k₁))).toSubmodule.comap
        (Submodule.ofClass (sl (Fin 2) k₁)).subtype := by
  change (slMapRingEquiv e P).1 ∈
      Subalgebra.centralizer k₂ ({D.map e} : Set (Matrix (Fin 2) (Fin 2) k₂)) ↔
    P.1 ∈ Subalgebra.centralizer k₁ ({D} : Set (Matrix (Fin 2) (Fin 2) k₁))
  rw [Subalgebra.mem_centralizer_iff, Subalgebra.mem_centralizer_iff]
  constructor
  · intro h M hM
    rcases hM with rfl
    have h' := h (M.map e) rfl
    change (M.map e) * (P.1.map e) = (P.1.map e) * (M.map e) at h'
    rw [← Matrix.map_mul, ← Matrix.map_mul] at h'
    ext i j
    exact e.injective (congrArg (fun N : Matrix (Fin 2) (Fin 2) k₂ => N i j) h')
  · intro h M hM
    rcases hM with rfl
    change (D.map e) * (P.1.map e) = (P.1.map e) * (D.map e)
    rw [← Matrix.map_mul, ← Matrix.map_mul, h D rfl]

private theorem mem_orthogonal_centralizer_map_ringEquiv {k₁ k₂ : Type*} [Field k₁] [Field k₂]
    (e : k₁ ≃+* k₂) (D : Matrix (Fin 2) (Fin 2) k₁) (T : sl (Fin 2) k₁) :
    slMapRingEquiv e T ∈ (traceBilinFormSl (Fin 2) k₂).orthogonal
        ((Subalgebra.centralizer k₂
          ({D.map e} : Set (Matrix (Fin 2) (Fin 2) k₂))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) k₂)).subtype) ↔
      T ∈ (traceBilinFormSl (Fin 2) k₁).orthogonal
        ((Subalgebra.centralizer k₁ ({D} : Set (Matrix (Fin 2) (Fin 2) k₁))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) k₁)).subtype) := by
  rw [LinearMap.BilinForm.mem_orthogonal_iff, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h Q hQ
    have hQ' := (mem_centralizer_comap_map_ringEquiv e D Q).mpr hQ
    have htr := h (slMapRingEquiv e Q) hQ'
    rw [traceBilinFormSl_apply] at htr ⊢
    change Matrix.trace ((Q.1.map e) * (T.1.map e)) = 0 at htr
    rw [← Matrix.map_mul, trace_map_ringHom e] at htr
    exact e.injective (by simpa using htr)
  · intro h Q' hQ'
    let Q : sl (Fin 2) k₁ := (slMapRingEquiv e).symm Q'
    have hQ'_eq : Q' = slMapRingEquiv e Q := ((slMapRingEquiv e).apply_symm_apply Q').symm
    have hQ := (mem_centralizer_comap_map_ringEquiv e D Q).mp (hQ'_eq ▸ hQ')
    have htr := h Q hQ
    rw [traceBilinFormSl_apply] at htr ⊢
    rw [hQ'_eq]
    change Matrix.trace ((Q.1.map e) * (T.1.map e)) = 0
    rw [← Matrix.map_mul, trace_map_ringHom e, htr, map_zero]

/-- Base lifting step ($j = 0 \to 1$) via `lemma_adelic_of_maximalIdeal_sq_eq_bot`: lifting from
the residue field $k$ to $\mathcal{O}_2 = \mathcal{O}/\mathfrak{m}^2$. -/
theorem exists_lift_engelMap_level_two {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [NeZero (2 : IsLocalRing.ResidueField O)]
    (m : ℕ) (g₁bar g₂bar : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O))
    (hZ :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
          ({engelMap m g₁bar g₂bar} :
            Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) ⊓
        ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) = ⊥)
    (hO :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) ⊓
        (traceBilinFormSl (Fin 2) (IsLocalRing.ResidueField O)).orthogonal
          ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
            ({g₂bar} :
              Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
            (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) = ⊥)
    (A : sl (Fin 2) (levelRing O 2))
    (hA : A.1.map (levelToResidue O 2 (by decide)) = engelMap (m + 1) g₁bar g₂bar) :
    ∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) (levelRing O 2),
      h₁.map (levelToResidue O 2 (by decide)) = g₁bar ∧
      h₂.map (levelToResidue O 2 (by decide)) = g₂bar ∧
      engelMap (m + 1) h₁ h₂ = A.1 := by
  let _ : IsLocalRing (levelRing O 2) := isLocalRing_levelRing O (by decide : 1 ≤ 2)
  have : IsPrincipalIdealRing (levelRing O 2) :=
    IsPrincipalIdealRing.of_surjective (levelMk O 2) (levelMk_surjective O 2)
  have : NeZero (2 : IsLocalRing.ResidueField (levelRing O 2)) :=
    neZero_two_residueField_levelRing O 2 (by decide)
  have hm2 : IsLocalRing.maximalIdeal (levelRing O 2) ^ 2 = ⊥ := by
    rw [maximalIdeal_levelRing_eq O (by decide), ← Ideal.map_pow, eq_bot_iff]
    intro x hx
    obtain ⟨a, ha, rfl⟩ :=
      (Ideal.mem_map_iff_of_surjective (levelMk O 2) (levelMk_surjective O 2)).mp hx
    rw [Ideal.mem_bot, levelMk_eq_zero_iff]
    exact ha
  let e := (residueFieldLevelRingEquiv O 2 (by decide : 1 ≤ 2)).symm
  let eFwd := residueFieldLevelRingEquiv O 2 (by decide : 1 ≤ 2)
  let g₁' := g₁bar.map e
  let g₂' := g₂bar.map e
  have hZ' :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField (levelRing O 2))
          ({engelMap m g₁' g₂'} :
            Set (Matrix (Fin 2) (Fin 2)
              (IsLocalRing.ResidueField (levelRing O 2))))).toSubmodule.comap
          (Submodule.ofClass
            (sl (Fin 2) (IsLocalRing.ResidueField (levelRing O 2)))).subtype) ⊓
        ((Subalgebra.centralizer (IsLocalRing.ResidueField (levelRing O 2))
          ({g₂'} :
            Set (Matrix (Fin 2) (Fin 2)
              (IsLocalRing.ResidueField (levelRing O 2))))).toSubmodule.comap
          (Submodule.ofClass
            (sl (Fin 2) (IsLocalRing.ResidueField (levelRing O 2)))).subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro T ⟨hT1, hT2⟩
    dsimp only [g₁', g₂'] at hT1 hT2
    rw [← engelMap_map_ringEquiv e] at hT1
    let T0 : sl (Fin 2) (IsLocalRing.ResidueField O) := (slMapRingEquiv e).symm T
    have hTeq : T = slMapRingEquiv e T0 := ((slMapRingEquiv e).apply_symm_apply T).symm
    rw [hTeq] at hT1 hT2
    have hT1' := (mem_centralizer_comap_map_ringEquiv e (engelMap m g₁bar g₂bar) T0).mp hT1
    have hT2' := (mem_centralizer_comap_map_ringEquiv e g₂bar T0).mp hT2
    have hT0 : T0 = 0 :=
      Subtype.ext (congrArg Subtype.val
        ((Submodule.eq_bot_iff _).mp hZ T0 (Submodule.mem_inf.mpr ⟨hT1', hT2'⟩)))
    exact Subtype.ext (by simp [hTeq, hT0])
  have hO' :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField (levelRing O 2))
          ({g₂'} :
            Set (Matrix (Fin 2) (Fin 2)
              (IsLocalRing.ResidueField (levelRing O 2))))).toSubmodule.comap
          (Submodule.ofClass
            (sl (Fin 2) (IsLocalRing.ResidueField (levelRing O 2)))).subtype) ⊓
        (traceBilinFormSl (Fin 2) (IsLocalRing.ResidueField (levelRing O 2))).orthogonal
          ((Subalgebra.centralizer (IsLocalRing.ResidueField (levelRing O 2))
            ({g₂'} :
              Set (Matrix (Fin 2) (Fin 2)
                (IsLocalRing.ResidueField (levelRing O 2))))).toSubmodule.comap
            (Submodule.ofClass
              (sl (Fin 2) (IsLocalRing.ResidueField (levelRing O 2)))).subtype) = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro T ⟨hT1, hT2⟩
    dsimp only [g₂'] at hT1 hT2
    let T0 : sl (Fin 2) (IsLocalRing.ResidueField O) := (slMapRingEquiv e).symm T
    have hTeq : T = slMapRingEquiv e T0 := ((slMapRingEquiv e).apply_symm_apply T).symm
    rw [hTeq] at hT1 hT2
    have hT1' := (mem_centralizer_comap_map_ringEquiv e g₂bar T0).mp hT1
    have hT2' := (mem_orthogonal_centralizer_map_ringEquiv e g₂bar T0).mp hT2
    have hT0 : T0 = 0 :=
      Subtype.ext (congrArg Subtype.val
        ((Submodule.eq_bot_iff _).mp hO T0 (Submodule.mem_inf.mpr ⟨hT1', hT2'⟩)))
    exact Subtype.ext (by simp [hTeq, hT0])
  have he_res : ∀ M : Matrix (Fin 2) (Fin 2) (levelRing O 2),
      M.map (IsLocalRing.residue (levelRing O 2)) =
        (M.map (levelToResidue O 2 (by decide))).map e := by
    intro M
    ext i j
    simp only [Matrix.map_apply]
    apply eFwd.injective
    rw [residueFieldLevelRingEquiv_residue]
    exact (eFwd.apply_symm_apply _).symm
  have hA' : A.1.map (IsLocalRing.residue (levelRing O 2)) = engelMap (m + 1) g₁' g₂' := by
    dsimp only [g₁', g₂']
    rw [he_res A.1, hA, engelMap_map_ringEquiv e]
  obtain ⟨h₁, h₂, hh₁, hh₂, hsol⟩ :=
    lemma_adelic_of_maximalIdeal_sq_eq_bot hm2 m g₁' g₂' hZ' hO' A hA'
  refine ⟨h₁, h₂, ?_, ?_, hsol⟩
  · ext i j
    have hij := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField (levelRing O 2)) => M i j) hh₁
    rw [he_res] at hij
    have hij' := congrArg eFwd hij
    simp only [Matrix.map_apply, g₁', e, eFwd, RingEquiv.apply_symm_apply] at hij'
    exact hij'
  · ext i j
    have hij := congrArg
      (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField (levelRing O 2)) => M i j) hh₂
    rw [he_res] at hij
    have hij' := congrArg eFwd hij
    simp only [Matrix.map_apply, g₂', e, eFwd, RingEquiv.apply_symm_apply] at hij'
    exact hij'

/-- Inductive step of complete-ring lifting: lifting an $e_{m+1}$ solution from level
$\mathcal{O}_j$ to $\mathcal{O}_{j+1}$ for any $j \ge 1$. -/
theorem exists_lift_engelMap_succ_level {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [NeZero (2 : IsLocalRing.ResidueField O)]
    (m : ℕ) (g₁bar g₂bar : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O))
    (hZ :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
          ({engelMap m g₁bar g₂bar} :
            Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) ⊓
        ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) = ⊥)
    (hO :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) ⊓
        (traceBilinFormSl (Fin 2) (IsLocalRing.ResidueField O)).orthogonal
          ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
            ({g₂bar} :
              Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
            (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) = ⊥)
    {j : ℕ} (hj : 1 ≤ j)
    (A : sl (Fin 2) (levelRing O (j + 1)))
    (B₁ B₂ : Matrix (Fin 2) (Fin 2) (levelRing O j))
    (hB₁ : B₁.map (levelToResidue O j hj) = g₁bar)
    (hB₂ : B₂.map (levelToResidue O j hj) = g₂bar)
    (hsol : engelMap (m + 1) B₁ B₂ = A.1.map (levelProj O j)) :
    ∃ C₁ C₂ : Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)),
      C₁.map (levelProj O j) = B₁ ∧
      C₂.map (levelProj O j) = B₂ ∧
      engelMap (m + 1) C₁ C₂ = A.1 := by
  have liftMat : ∀ M : Matrix (Fin 2) (Fin 2) (levelRing O j),
      ∃ M' : Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)), M'.map (levelProj O j) = M := by
    intro M
    choose f hf using fun a b => levelProj_surjective O j (M a b)
    exact ⟨f, by ext a b; exact hf a b⟩
  obtain ⟨C₁₀, hC₁₀⟩ := liftMat B₁
  obtain ⟨C₂₀, hC₂₀⟩ := liftMat B₂
  have hj1 : 1 ≤ j + 1 := Nat.le_succ_of_le hj
  have hC₁₀_res : C₁₀.map (levelToResidue O (j + 1) hj1) = g₁bar := by
    ext a b
    simp only [Matrix.map_apply]
    rw [← levelToResidue_comp_levelProj O j hj]
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O j) => M a b) hC₁₀
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) => M a b) hB₁
    simp only [Matrix.map_apply] at hab h1
    rw [hab, h1]
  have hC₂₀_res : C₂₀.map (levelToResidue O (j + 1) hj1) = g₂bar := by
    ext a b
    simp only [Matrix.map_apply]
    rw [← levelToResidue_comp_levelProj O j hj]
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O j) => M a b) hC₂₀
    have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) => M a b) hB₂
    simp only [Matrix.map_apply] at hab h2
    rw [hab, h2]
  obtain ⟨π, hπ⟩ := exists_generator_maximalIdeal O
  let δ : levelRing O (j + 1) := levelMk O (j + 1) (π ^ j)
  have hδ2 : δ * δ = 0 := levelMk_pow_mul_self_eq_zero O hj hπ
  have hδ_proj : levelProj O j δ = 0 := by
    rw [levelProj_eq_zero_iff O j hπ]
    exact ⟨1, by simp [δ]⟩
  let B : sl (Fin 2) (levelRing O (j + 1)) :=
    ⟨engelMap (m + 1) C₁₀ C₂₀, trace_engelMap_succ m C₁₀ C₂₀⟩
  have hBA : A.1.map (levelProj O j) = B.1.map (levelProj O j) := by
    change A.1.map (levelProj O j) = (engelMap (m + 1) C₁₀ C₂₀).map (levelProj O j)
    rw [engelMap_map, hC₁₀, hC₂₀, hsol]
  obtain ⟨D, hD⟩ := exists_sl_sub_eq_smul_levelRing j hπ hBA
  have hsurj_bar : Function.Surjective
      (slEngelDerivLin m (C₁₀.map (levelToResidue O (j + 1) hj1))
        (C₂₀.map (levelToResidue O (j + 1) hj1))) := by
    rw [hC₁₀_res, hC₂₀_res]
    exact surjective_slEngelDerivLin_field m g₁bar g₂bar hZ hO
  have hsurj := surjective_slEngelDerivLin_levelRing (j + 1) hj1 m C₁₀ C₂₀ hsurj_bar
  obtain ⟨⟨X, Y⟩, hXY⟩ := hsurj D
  have hXY_val : engelDeriv (m + 1) C₁₀ C₂₀ X.1 Y.1 = D.1 := by
    have hcongr := congrArg Subtype.val hXY
    simpa [val_slEngelDerivLin] using hcongr
  refine ⟨C₁₀ + δ • X.1, C₂₀ + δ • Y.1, ?_, ?_, ?_⟩
  · ext a b
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O j) => M a b) hC₁₀
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, smul_eq_mul,
      map_mul, hδ_proj, zero_mul, add_zero] at hab ⊢
    exact hab
  · ext a b
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O j) => M a b) hC₂₀
    simp only [Matrix.map_apply, Matrix.add_apply, Matrix.smul_apply, map_add, smul_eq_mul,
      map_mul, hδ_proj, zero_mul, add_zero] at hab ⊢
    exact hab
  · rw [engelMap_add_sq_zero hδ2 (m + 1) C₁₀ C₂₀ X.1 Y.1, hXY_val, ← hD]
    change engelMap (m + 1) C₁₀ C₂₀ + (A.1 - engelMap (m + 1) C₁₀ C₂₀) = A.1
    abel

/-- Complete-ring lifting (`adelic 2`): lifting a solution of $\bar e_{m+1}(\bar g_1, \bar g_2) =
\bar h$ from the residue field $k$ to the complete local principal ideal ring $\mathcal{O}$. -/
theorem prop_adelic_two {O : Type*} [CommRing O] [IsLocalRing O]
    [IsPrincipalIdealRing O] [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [NeZero (2 : IsLocalRing.ResidueField O)]
    (m : ℕ) (g₁bar g₂bar : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O))
    (hZ :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
          ({engelMap m g₁bar g₂bar} :
            Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) ⊓
        ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) = ⊥)
    (hO :
      ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
          ({g₂bar} : Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
          (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) ⊓
        (traceBilinFormSl (Fin 2) (IsLocalRing.ResidueField O)).orthogonal
          ((Subalgebra.centralizer (IsLocalRing.ResidueField O)
            ({g₂bar} :
              Set (Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O)))).toSubmodule.comap
            (Submodule.ofClass (sl (Fin 2) (IsLocalRing.ResidueField O))).subtype) = ⊥)
    (h : sl (Fin 2) O)
    (hh : h.1.map (IsLocalRing.residue O) = engelMap (m + 1) g₁bar g₂bar) :
    ∃ h₁ h₂ : Matrix (Fin 2) (Fin 2) O,
      h₁.map (IsLocalRing.residue O) = g₁bar ∧
      h₂.map (IsLocalRing.residue O) = g₂bar ∧
      engelMap (m + 1) h₁ h₂ = h.1 := by
  let P : ∀ j : ℕ, Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)) →
      Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)) → Prop := fun j Xj Yj =>
    Xj.map (levelToResidue O (j + 1) (Nat.le_add_left 1 j)) = g₁bar ∧
    Yj.map (levelToResidue O (j + 1) (Nat.le_add_left 1 j)) = g₂bar
  let X₀ : Matrix (Fin 2) (Fin 2) (levelRing O 1) :=
    g₁bar.map (levelOneEquivResidueField O).symm
  let Y₀ : Matrix (Fin 2) (Fin 2) (levelRing O 1) :=
    g₂bar.map (levelOneEquivResidueField O).symm
  have hX₀ : X₀.map (levelToResidue O 1 le_rfl) = g₁bar := by
    ext a b
    simp [X₀, Matrix.map_apply, ← levelOneEquivResidueField_eq_levelToResidue]
  have hY₀ : Y₀.map (levelToResidue O 1 le_rfl) = g₂bar := by
    ext a b
    simp [Y₀, Matrix.map_apply, ← levelOneEquivResidueField_eq_levelToResidue]
  have hsol₀ : engelMap (m + 1) X₀ Y₀ = h.1.map (levelMk O 1) := by
    dsimp only [X₀, Y₀]
    rw [← engelMap_map_ringEquiv (levelOneEquivResidueField O).symm]
    ext a b
    simp only [Matrix.map_apply]
    apply (levelOneEquivResidueField O).injective
    rw [RingEquiv.apply_symm_apply, levelOneEquivResidueField_levelMk]
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) => M a b) hh
    simpa [Matrix.map_apply] using h1.symm
  have hstep : ∀ (j : ℕ) (Xj Yj : Matrix (Fin 2) (Fin 2) (levelRing O (j + 1))),
      P j Xj Yj → engelMap (m + 1) Xj Yj = h.1.map (levelMk O (j + 1)) →
      ∃ X' Y' : Matrix (Fin 2) (Fin 2) (levelRing O (j + 2)),
        P (j + 1) X' Y' ∧
        X'.map (levelProj O (j + 1)) = Xj ∧
        Y'.map (levelProj O (j + 1)) = Yj ∧
        engelMap (m + 1) X' Y' = h.1.map (levelMk O (j + 2)) := by
    intro j Xj Yj ⟨hXj, hYj⟩ hsol
    have hj : 1 ≤ j + 1 := Nat.le_add_left 1 j
    let A : sl (Fin 2) (levelRing O (j + 2)) :=
      ⟨h.1.map (levelMk O (j + 2)), by
        rw [LieAlgebra.SpecialLinear.mem_sl_iff, trace_map_ringHom]
        have hh_tr : Matrix.trace h.1 = 0 := h.2
        rw [hh_tr, map_zero]⟩
    have hsol' : engelMap (m + 1) Xj Yj = A.1.map (levelProj O (j + 1)) := by
      rw [hsol]
      ext a b
      simp [A, Matrix.map_apply]
    obtain ⟨C₁, C₂, hC₁, hC₂, hCsol⟩ :=
      exists_lift_engelMap_succ_level m g₁bar g₂bar hZ hO hj A Xj Yj hXj hYj hsol'
    have hC₁_res : C₁.map (levelToResidue O (j + 2) (Nat.le_add_left 1 (j + 1))) = g₁bar := by
      ext a b
      simp only [Matrix.map_apply]
      rw [← levelToResidue_comp_levelProj O (j + 1) hj]
      have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)) => M a b) hC₁
      have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) => M a b) hXj
      simp only [Matrix.map_apply] at hab h1
      rw [hab, h1]
    have hC₂_res : C₂.map (levelToResidue O (j + 2) (Nat.le_add_left 1 (j + 1))) = g₂bar := by
      ext a b
      simp only [Matrix.map_apply]
      rw [← levelToResidue_comp_levelProj O (j + 1) hj]
      have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O (j + 1)) => M a b) hC₂
      have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) => M a b) hYj
      simp only [Matrix.map_apply] at hab h2
      rw [hab, h2]
    exact ⟨C₁, C₂, ⟨hC₁_res, hC₂_res⟩, hC₁, hC₂, hCsol⟩
  obtain ⟨h₁, h₂, hh₁, hh₂, _, hsol⟩ :=
    lifting_complete_level_of_step m h.1 P X₀ Y₀ ⟨hX₀, hY₀⟩ hsol₀ hstep
  refine ⟨h₁, h₂, ?_, ?_, hsol⟩
  · ext a b
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O 1) => M a b) hh₁
    have h1 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) => M a b) hX₀
    simp only [Matrix.map_apply] at hab h1 ⊢
    rw [← levelToResidue_comp_levelMk O 1 le_rfl, hab, h1]
  · ext a b
    have hab := congrArg (fun M : Matrix (Fin 2) (Fin 2) (levelRing O 1) => M a b) hh₂
    have h2 := congrArg (fun M : Matrix (Fin 2) (Fin 2) (IsLocalRing.ResidueField O) => M a b) hY₀
    simp only [Matrix.map_apply] at hab h2 ⊢
    rw [← levelToResidue_comp_levelMk O 1 le_rfl, hab, h2]

end PropAdelicTwo

/-! ### Source erratum witness over $\mathbb{Z}/9\mathbb{Z}$ -/

section ErratumWitness

theorem isLocalRing_zmod9 : IsLocalRing (ZMod 9) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  simpa [show (9 : ℕ) = 3 ^ 2 by norm_num] using (inferInstance : IsLocalRing (ZMod (3 ^ 2)))

theorem isPrincipalIdealRing_zmod (n : ℕ) : IsPrincipalIdealRing (ZMod n) := by
  cases n with
  | zero => exact (inferInstance : IsPrincipalIdealRing ℤ)
  | succ m =>
    exact IsPrincipalIdealRing.of_surjective (Int.castRingHom (ZMod (m + 1))) fun x =>
      ⟨(x.val : ℤ), by simp⟩

private theorem not_isUnit_three_zmod9 : ¬ IsUnit (3 : ZMod 9) := by
  intro hu
  obtain ⟨v, hv⟩ := isUnit_iff_exists_inv.mp hu
  have h3 : (3 : ZMod 9) * 3 = 0 := by decide
  have hmul : ((3 : ZMod 9) * 3) * v = 3 := by
    calc ((3 : ZMod 9) * 3) * v = 3 * (3 * v) := by ring
      _ = 3 * 1 := by rw [hv]
      _ = 3 := mul_one 3
  rw [h3, zero_mul] at hmul
  exact absurd hmul (by decide)

theorem maximalIdeal_zmod9_sq :
    let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
    IsLocalRing.maximalIdeal (ZMod 9) ^ 2 = ⊥ := by
  dsimp only
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  rw [sq, eq_bot_iff, Ideal.mul_le]
  intro x hx y hy
  rw [Ideal.mem_bot]
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hx hy
  have hdiv3 : ∀ z : ZMod 9, ¬ IsUnit z → ∃ q : ZMod 9, z = 3 * q := by
    intro z hz
    rw [← ZMod.natCast_zmod_val z, ZMod.isUnit_iff_coprime] at hz
    have hlt : z.val < 9 := ZMod.val_lt z
    have h3 : z.val % 3 = 0 := by
      by_contra hne
      have hcop3 : Nat.Coprime z.val 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr
          fun hd => hne (Nat.mod_eq_zero_of_dvd hd)).symm
      have hcop : Nat.Coprime z.val 9 :=
        show Nat.Coprime z.val (3 ^ 2) from Nat.Coprime.pow_right 2 hcop3
      exact hz hcop
    refine ⟨((z.val / 3 : ℕ) : ZMod 9), ?_⟩
    have hval : z.val = 3 * (z.val / 3) := by omega
    calc z = (z.val : ZMod 9) := (ZMod.natCast_zmod_val z).symm
      _ = ((3 * (z.val / 3) : ℕ) : ZMod 9) := by conv_lhs => rw [hval]
      _ = 3 * ((z.val / 3 : ℕ) : ZMod 9) := by push_cast; rfl
  obtain ⟨qx, rfl⟩ := hdiv3 x hx
  obtain ⟨qy, rfl⟩ := hdiv3 y hy
  calc (3 * qx) * (3 * qy) = (3 * 3 : ZMod 9) * (qx * qy) := by ring
    _ = 0 * (qx * qy) := by rw [show (3 * 3 : ZMod 9) = 0 by decide]
    _ = 0 := zero_mul _

theorem maximalIdeal_zmod9_ne_bot :
    let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
    IsLocalRing.maximalIdeal (ZMod 9) ≠ ⊥ := by
  dsimp only
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  intro hbot
  have hmem : (3 : ZMod 9) ∈ IsLocalRing.maximalIdeal (ZMod 9) :=
    (IsLocalRing.mem_maximalIdeal (3 : ZMod 9)).mpr not_isUnit_three_zmod9
  rw [hbot, Ideal.mem_bot] at hmem
  exact absurd hmem (by decide)

theorem neZero_two_residueField_zmod9 :
    let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
    NeZero (2 : IsLocalRing.ResidueField (ZMod 9)) := by
  dsimp only
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  refine ⟨fun h => ?_⟩
  have h2mem : (2 : ZMod 9) ∈ IsLocalRing.maximalIdeal (ZMod 9) := by
    rw [← IsLocalRing.residue_eq_zero_iff, map_ofNat]
    exact h
  rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at h2mem
  exact h2mem ⟨⟨2, 5, by decide, by decide⟩, rfl⟩

/-- Erratum witness: $\mathrm{diag}(3, 0)$ lies in $\mathfrak{sl}_2(\mathbb{Z}/9\mathbb{Z}) =
\{P \mid \mathrm{tr}(P) \in \mathfrak{m}\}$. -/
theorem erratum_zmod9_diag_mem_modMaximalSl2 :
    let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
    Matrix.diagonal ![(3 : ZMod 9), 0] ∈ modMaximalSl2 (ZMod 9) := by
  dsimp only
  let _ : IsLocalRing (ZMod 9) := isLocalRing_zmod9
  rw [mem_modMaximalSl2_iff]
  have htr : Matrix.trace (Matrix.diagonal ![(3 : ZMod 9), 0]) = 3 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [htr, IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
  exact not_isUnit_three_zmod9

/-- Erratum witness: for every $m$ and every $(g_1, g_2, X, Y)$ over $\mathbb{Z}/9\mathbb{Z}$,
$De_{m+1}(X, Y) \neq \mathrm{diag}(3, 0)$ because $\mathrm{tr}(De_{m+1}(X, Y)) = 0 \neq 3$. -/
theorem erratum_zmod9_deriv_ne_diag (m : ℕ)
    (g₁ g₂ X Y : Matrix (Fin 2) (Fin 2) (ZMod 9)) :
    engelDeriv (m + 1) g₁ g₂ X Y ≠ Matrix.diagonal ![(3 : ZMod 9), 0] := by
  intro heq
  have htr := congrArg Matrix.trace heq
  rw [trace_engelDeriv_succ] at htr
  have hdiag : Matrix.trace (Matrix.diagonal ![(3 : ZMod 9), 0]) = 3 := by
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  rw [hdiag] at htr
  exact absurd htr (by decide)

end ErratumWitness

end Papers.arxiv_2607_21171
