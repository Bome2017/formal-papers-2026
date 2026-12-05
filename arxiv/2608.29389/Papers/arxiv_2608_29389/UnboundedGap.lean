module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Duy Ho, "On systematicity of linear
   function-correcting codes", arXiv:2608.29389 (v1), https://arxiv.org/abs/2608.29389. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_29389.SmallSeparations

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Worked Examples and Unbounded Systematicity Gap at Separation `d = 3`

Formalizes the two worked examples at separation `d = 3` (zero gap for a non-coordinate kernel
over `𝔽_2` and strict gap `1` over `𝔽_3`) and proves that for every finite field `𝔽_q` and
every `N : ℕ`, there exist surjective linear functions with systematicity gap exceeding `N`.

## Main declarations

* `Papers.arxiv_2608_29389.noncoordEqualityFun`, `noncoordEqualityParity`,
  `noncoordEquality_projCoordNum`, `noncoordEquality_redundancies`,
  `noncoordEquality_explicit_enc`, `noncoordEquality_ker_ne_span_basis`:
  binary example (`ex:noncoordinate-equality`) with `r^{sys,lin}(3) = r^{free,lin}(3) = 3`
  whose kernel is not spanned by standard basis vectors.
* `Papers.arxiv_2608_29389.strictGapFun`, `strictGapParity`,
  `strictGap_projCoordNum`, `strictGap_redundancies`, `strictGap_explicit_enc`:
  ternary example (`ex:strict-systematicity-gap`) with `r^{free,lin}(3) = 2 < 3 = r^{sys,lin}(3)`.
* `Papers.arxiv_2608_29389.exists_surjective_linear_systematicity_gap` and
  `exists_unbounded_systematicity_gap`: lower bound
  `r_{f,E}^{sys,lin}(3) - r_f^{free,lin}(3) ≥ l - 1 - ⌈log_q l⌉` and unboundedness of the
  systematicity gap (`cor:unbounded-systematicity-gap`).

## Source correspondence

* `ex:noncoordinate-equality` (`systematicity.tex:1416-1477`): `noncoordEqualityFun`,
  `noncoordEqualityParity`, `noncoordEquality_projCoordNum`, `noncoordEquality_redundancies`,
  `noncoordEquality_explicit_enc`, `noncoordEquality_ker_ne_span_basis`
* `ex:strict-systematicity-gap` (`systematicity.tex:1479-1544`): `strictGapFun`,
  `strictGapParity`, `strictGap_projCoordNum`, `strictGap_redundancies`,
  `strictGap_explicit_enc`
* `cor:unbounded-systematicity-gap` (`systematicity.tex:1550-1602`):
  `exists_surjective_linear_systematicity_gap`, `exists_unbounded_systematicity_gap`
-/

namespace Papers.arxiv_2608_29389

open scoped Matrix

@[expose] public section

section BinaryExample

/-- Linear function `f : 𝔽_2^4 →ₗ[𝔽_2] 𝔽_2^3`,
`f(x_0, x_1, x_2, x_3) = (x_0 + x_3, x_1 + x_3, x_2 + x_3)` from Example
`ex:noncoordinate-equality`. -/
def noncoordEqualityFun : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin 3 → ZMod 2) where
  toFun x i := x ⟨i.1, by omega⟩ + x 3
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Explicit `4 × 3` parity matrix `P` over `𝔽_2` from Example `ex:noncoordinate-equality`. -/
def noncoordEqualityParity : Matrix (Fin 4) (Fin 3) (ZMod 2) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 1
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => 1
    | 3, 0 => 1
    | 3, 1 => 1
    | 3, 2 => 1
    | _, _ => 0

/-- Systematic linear encoding `Enc(x) = (x, x P)` for `noncoordEqualityFun`. -/
def noncoordEqualityEnc : (Fin 4 → ZMod 2) →ₗ[ZMod 2] (Fin (4 + 3) → ZMod 2) where
  toFun x := Fin.append x (x ᵥ* noncoordEqualityParity)
  map_add' x y := by
    rw [Matrix.add_vecMul]
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]
  map_smul' c x := by
    rw [Matrix.smul_vecMul, RingHom.id_apply]
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]

private lemma noncoordEquality_basis_apply (i : Fin 4) (j : Fin 3) :
    noncoordEqualityFun (Pi.basisFun (ZMod 2) (Fin 4) i) j =
      (if (⟨j.1, by omega⟩ : Fin 4) = i then 1 else 0) + (if (3 : Fin 4) = i then 1 else 0) := by
  simp [noncoordEqualityFun, Pi.basisFun_apply, Pi.single_apply]

/-- `noncoordEqualityFun` is surjective. -/
theorem noncoordEquality_surjective : Function.Surjective noncoordEqualityFun := by
  intro y
  refine ⟨fun i ↦ if hi : i.1 < 3 then y ⟨i.1, hi⟩ else 0, ?_⟩
  ext j
  have hj : j.1 < 3 := j.2
  simp [noncoordEqualityFun, hj]

/-- In Example `ex:noncoordinate-equality`, `ν_E(f) = 4`. -/
theorem noncoordEquality_projCoordNum :
    projCoordNum (Pi.basisFun (ZMod 2) (Fin 4)) noncoordEqualityFun = 4 := by
  classical
  let E := Pi.basisFun (ZMod 2) (Fin 4)
  have hne : ∀ i : Fin 4, noncoordEqualityFun (E i) ≠ 0 := by
    intro i
    fin_cases i <;> intro h0
    · have h := congr_fun h0 0
      rw [noncoordEquality_basis_apply] at h
      exact absurd h (by decide)
    · have h := congr_fun h0 1
      rw [noncoordEquality_basis_apply] at h
      exact absurd h (by decide)
    · have h := congr_fun h0 2
      rw [noncoordEquality_basis_apply] at h
      exact absurd h (by decide)
    · have h := congr_fun h0 0
      rw [noncoordEquality_basis_apply] at h
      exact absurd h (by decide)
  let phi : Fin 4 → Projectivization (ZMod 2) (Fin 3 → ZMod 2) :=
    fun i ↦ Projectivization.mk (ZMod 2) (noncoordEqualityFun (E i)) (hne i)
  have hinj : Function.Injective phi := by
    intro i j hij
    rcases (Projectivization.mk_eq_mk_iff (ZMod 2) _ _ _ _).mp hij with ⟨a, ha⟩
    have ha1 : a = 1 := Subsingleton.elim a 1
    subst ha1
    rw [one_smul] at ha
    have hc0 := congr_fun ha 0
    have hc1 := congr_fun ha 1
    dsimp [E] at hc0 hc1
    rw [noncoordEquality_basis_apply, noncoordEquality_basis_apply] at hc0 hc1
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd hc0 (by decide)
      | exact absurd hc1 (by decide)
  have himg : projImageSet E noncoordEqualityFun = Finset.univ.image phi := by
    ext P
    simp only [mem_projImageSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, _, rfl⟩
      exact ⟨i, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, hne i, rfl⟩
  rw [projCoordNum_def, himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- In Example `ex:noncoordinate-equality`, `r_f^{free,lin}(3) = 3` and
`r_{f,E}^{sys,lin}(3) = 3`. -/
theorem noncoordEquality_redundancies :
    optFreeLinRedundancy (k := 4) noncoordEqualityFun 3 = 3 ∧
      optSysLinRedundancy (Pi.basisFun (ZMod 2) (Fin 4)) noncoordEqualityFun 3 = 3 := by
  let E := Pi.basisFun (ZMod 2) (Fin 4)
  have hk : Module.finrank (ZMod 2) (Fin 4 → ZMod 2) = 4 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hcard : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hlam1 : numNonCoordPoints 2 1 = 0 := by decide
  have hlam2 : numNonCoordPoints 2 2 = 1 := by decide
  have hlam3 : numNonCoordPoints 2 3 = 4 := by decide
  have hfree : optFreeLinRedundancy (k := 4) noncoordEqualityFun 3 = 3 := by
    rw [optFreeLinRedundancy_three_eq hk noncoordEquality_surjective (by omega), hcard]
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, by omega⟩
    · refine le_csInf ⟨3, by omega, by omega⟩ ?_
      rintro r ⟨hr1, hr2⟩
      by_contra hlt
      have hcases : r = 1 ∨ r = 2 := by omega
      rcases hcases with rfl | rfl <;> omega
  have hsys : optSysLinRedundancy E noncoordEqualityFun 3 = 3 := by
    rw [optSysLinRedundancy_three_eq hk E noncoordEquality_surjective (by omega), hcard,
      noncoordEquality_projCoordNum]
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, by omega⟩
    · refine le_csInf ⟨3, by omega, by omega⟩ ?_
      rintro r ⟨hr1, hr2⟩
      by_contra hlt
      have hcases : r = 1 ∨ r = 2 := by omega
      rcases hcases with rfl | rfl <;> omega
  exact ⟨hfree, hsys⟩

/-- In Example `ex:noncoordinate-equality`, the explicit systematic encoding with parity matrix
`noncoordEqualityParity` achieves separation `≥ 3`. -/
theorem noncoordEquality_explicit_enc :
    IsSystematic (Pi.basisFun (ZMod 2) (Fin 4)) noncoordEqualityEnc ∧
      ((3 : ℕ) : ℕ∞) ≤ funcSepDist noncoordEqualityEnc noncoordEqualityFun := by
  let E := Pi.basisFun (ZMod 2) (Fin 4)
  have hSys : IsSystematic E noncoordEqualityEnc :=
    ⟨fun x ↦ x ᵥ* noncoordEqualityParity, fun x ↦ by
      simp [E, noncoordEqualityEnc, Pi.basisFun_equivFun]⟩
  refine ⟨hSys, ?_⟩
  rw [le_funcSepDist_iff]
  intro u v huv
  have hfw : noncoordEqualityFun (u - v) ≠ 0 := by
    rw [map_sub, sub_ne_zero]; exact huv
  have hdist : hammingDist (noncoordEqualityEnc u) (noncoordEqualityEnc v) =
      hammingNorm (u - v) + hammingNorm ((u - v) ᵥ* noncoordEqualityParity) := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add, ← map_sub]
    change hammingNorm (Fin.append (u - v) ((u - v) ᵥ* noncoordEqualityParity)) = _
    rw [hammingNorm_append]
  rw [hdist]
  generalize u - v = w at hfw ⊢
  clear u v huv E hSys hdist
  revert w
  decide

/-- In Example `ex:noncoordinate-equality`, `ker f` is not spanned by any subset of the
standard basis `E`. -/
theorem noncoordEquality_ker_ne_span_basis (I : Finset (Fin 4)) :
    LinearMap.ker noncoordEqualityFun ≠
      Submodule.span (ZMod 2) ((Pi.basisFun (ZMod 2) (Fin 4)) '' (I : Set (Fin 4))) := by
  intro heq
  have hone : (fun _ : Fin 4 ↦ (1 : ZMod 2)) ∈ LinearMap.ker noncoordEqualityFun := by
    rw [LinearMap.mem_ker]
    ext j
    simp only [noncoordEqualityFun, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
    exact (by decide : (1 : ZMod 2) + 1 = 0)
  rw [heq] at hone
  have hsub :
      Submodule.span (ZMod 2) ((Pi.basisFun (ZMod 2) (Fin 4)) '' (I : Set (Fin 4))) ≤ ⊥ := by
    rw [Submodule.span_le]
    rintro _ ⟨i, hi, rfl⟩
    have hmem : Pi.basisFun (ZMod 2) (Fin 4) i ∈ LinearMap.ker noncoordEqualityFun := by
      rw [heq]
      exact Submodule.subset_span ⟨i, hi, rfl⟩
    rw [LinearMap.mem_ker] at hmem
    exfalso
    fin_cases i
    · have h := congr_fun hmem 0
      rw [noncoordEquality_basis_apply] at h
      exact absurd h (by decide)
    · have h := congr_fun hmem 1
      rw [noncoordEquality_basis_apply] at h
      exact absurd h (by decide)
    · have h := congr_fun hmem 2
      rw [noncoordEquality_basis_apply] at h
      exact absurd h (by decide)
    · have h := congr_fun hmem 0
      rw [noncoordEquality_basis_apply] at h
      exact absurd h (by decide)
  have hzero : (fun _ : Fin 4 ↦ (1 : ZMod 2)) = 0 := hsub hone
  exact one_ne_zero (congr_fun hzero 0)

end BinaryExample

section TernaryExample

/-- Linear function `f : 𝔽_3^4 →ₗ[𝔽_3] 𝔽_3^2`,
`f(x_0, x_1, x_2, x_3) = (x_0 + x_2 + 2 x_3, x_1 + x_2 + 2 x_3)` from Example
`ex:strict-systematicity-gap`. -/
def strictGapFun : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin 2 → ZMod 3) where
  toFun x i := x ⟨i.1, by omega⟩ + x 2 + 2 * x 3
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    ring
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- Explicit `4 × 3` parity matrix `P` over `𝔽_3` from Example `ex:strict-systematicity-gap`. -/
def strictGapParity : Matrix (Fin 4) (Fin 3) (ZMod 3) :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 1
    | 0, 1 => 1
    | 0, 2 => 0
    | 1, 0 => 1
    | 1, 1 => 0
    | 1, 2 => 1
    | 2, 0 => 0
    | 2, 1 => 1
    | 2, 2 => 1
    | 3, 0 => 0
    | 3, 1 => 2
    | 3, 2 => 2
    | _, _ => 0

/-- Systematic linear encoding `Enc(x) = (x, x P)` for `strictGapFun`. -/
def strictGapEnc : (Fin 4 → ZMod 3) →ₗ[ZMod 3] (Fin (4 + 3) → ZMod 3) where
  toFun x := Fin.append x (x ᵥ* strictGapParity)
  map_add' x y := by
    rw [Matrix.add_vecMul]
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]
  map_smul' c x := by
    rw [Matrix.smul_vecMul, RingHom.id_apply]
    ext idx
    refine Fin.addCases ?_ ?_ idx
    · intro i; simp [Fin.append_left]
    · intro j; simp [Fin.append_right]

private lemma strictGap_basis_apply (i : Fin 4) (j : Fin 2) :
    strictGapFun (Pi.basisFun (ZMod 3) (Fin 4) i) j =
      (if (⟨j.1, by omega⟩ : Fin 4) = i then 1 else 0) +
        (if (2 : Fin 4) = i then 1 else 0) +
        2 * (if (3 : Fin 4) = i then 1 else 0) := by
  simp [strictGapFun, Pi.basisFun_apply, Pi.single_apply]

/-- `strictGapFun` is surjective. -/
theorem strictGap_surjective : Function.Surjective strictGapFun := by
  intro y
  refine ⟨fun i ↦ if hi : i.1 < 2 then y ⟨i.1, hi⟩ else 0, ?_⟩
  ext j
  fin_cases j <;> simp [strictGapFun]

/-- In Example `ex:strict-systematicity-gap`, `ν_E(f) = 3`. -/
theorem strictGap_projCoordNum :
    projCoordNum (Pi.basisFun (ZMod 3) (Fin 4)) strictGapFun = 3 := by
  classical
  let E := Pi.basisFun (ZMod 3) (Fin 4)
  have hne : ∀ i : Fin 4, strictGapFun (E i) ≠ 0 := by
    intro i
    fin_cases i <;> intro h0
    · have h := congr_fun h0 0
      rw [strictGap_basis_apply] at h
      exact absurd h (by decide)
    · have h := congr_fun h0 1
      rw [strictGap_basis_apply] at h
      exact absurd h (by decide)
    · have h := congr_fun h0 0
      rw [strictGap_basis_apply] at h
      exact absurd h (by decide)
    · have h := congr_fun h0 0
      rw [strictGap_basis_apply] at h
      exact absurd h (by decide)
  let phi : Fin 3 → Projectivization (ZMod 3) (Fin 2 → ZMod 3) :=
    fun i ↦ Projectivization.mk (ZMod 3) (strictGapFun (E ⟨i.1, by omega⟩)) (hne ⟨i.1, by omega⟩)
  have hinj : Function.Injective phi := by
    intro i j hij
    rcases (Projectivization.mk_eq_mk_iff (ZMod 3) _ _ _ _).mp hij with ⟨a, ha⟩
    have hc0 := congr_fun ha 0
    have hc1 := congr_fun ha 1
    dsimp [E] at hc0 hc1
    rw [Units.smul_def] at hc0 hc1
    simp only [smul_eq_mul, strictGap_basis_apply] at hc0 hc1
    clear ha
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | (exfalso; revert a hc0 hc1; decide)
  have himg : projImageSet E strictGapFun = Finset.univ.image phi := by
    ext P
    simp only [mem_projImageSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, _, rfl⟩
      fin_cases i
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨2, rfl⟩
      · refine ⟨2, ?_⟩
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 2 (by decide), ?_⟩
        ext c
        dsimp [E]
        simp only [strictGap_basis_apply]
        fin_cases c <;> decide
    · rintro ⟨i, rfl⟩
      exact ⟨⟨i.1, by omega⟩, hne ⟨i.1, by omega⟩, rfl⟩
  rw [projCoordNum_def, himg, Finset.card_image_of_injective _ hinj, Finset.card_fin]

/-- In Example `ex:strict-systematicity-gap`, `r_f^{free,lin}(3) = 2 < 3 = r_{f,E}^{sys,lin}(3)`. -/
theorem strictGap_redundancies :
    optFreeLinRedundancy (k := 4) strictGapFun 3 = 2 ∧
      optSysLinRedundancy (Pi.basisFun (ZMod 3) (Fin 4)) strictGapFun 3 = 3 := by
  let E := Pi.basisFun (ZMod 3) (Fin 4)
  have hk : Module.finrank (ZMod 3) (Fin 4 → ZMod 3) = 4 := by
    rw [Module.finrank_pi, Fintype.card_fin]
  have hcard : Fintype.card (ZMod 3) = 3 := ZMod.card 3
  have hlam1 : numNonCoordPoints 3 1 = 0 := by decide
  have hlam2 : numNonCoordPoints 3 2 = 2 := by decide
  have hlam3 : numNonCoordPoints 3 3 = 10 := by decide
  have hfree : optFreeLinRedundancy (k := 4) strictGapFun 3 = 2 := by
    rw [optFreeLinRedundancy_three_eq hk strictGap_surjective (by omega), hcard]
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, by omega⟩
    · refine le_csInf ⟨2, by omega, by omega⟩ ?_
      rintro r ⟨hr1, hr2⟩
      by_contra hlt
      have hr_eq : r = 1 := by omega
      subst hr_eq
      omega
  have hsys : optSysLinRedundancy E strictGapFun 3 = 3 := by
    rw [optSysLinRedundancy_three_eq hk E strictGap_surjective (by omega), hcard,
      strictGap_projCoordNum]
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, by omega⟩
    · refine le_csInf ⟨3, by omega, by omega⟩ ?_
      rintro r ⟨hr1, hr2⟩
      by_contra hlt
      have hcases : r = 1 ∨ r = 2 := by omega
      rcases hcases with rfl | rfl <;> omega
  exact ⟨hfree, hsys⟩

/-- In Example `ex:strict-systematicity-gap`, the explicit systematic encoding with parity matrix
`strictGapParity` achieves separation `≥ 3`. -/
theorem strictGap_explicit_enc :
    IsSystematic (Pi.basisFun (ZMod 3) (Fin 4)) strictGapEnc ∧
      ((3 : ℕ) : ℕ∞) ≤ funcSepDist strictGapEnc strictGapFun := by
  let E := Pi.basisFun (ZMod 3) (Fin 4)
  have hSys : IsSystematic E strictGapEnc :=
    ⟨fun x ↦ x ᵥ* strictGapParity, fun x ↦ by
      simp [E, strictGapEnc, Pi.basisFun_equivFun]⟩
  refine ⟨hSys, ?_⟩
  rw [le_funcSepDist_iff]
  intro u v huv
  have hfw : strictGapFun (u - v) ≠ 0 := by
    rw [map_sub, sub_ne_zero]; exact huv
  have hdist : hammingDist (strictGapEnc u) (strictGapEnc v) =
      hammingNorm (u - v) + hammingNorm ((u - v) ᵥ* strictGapParity) := by
    rw [hammingDist_comm, hammingDist_eq_hammingNorm, ← sub_eq_neg_add, ← map_sub]
    change hammingNorm (Fin.append (u - v) ((u - v) ᵥ* strictGapParity)) = _
    rw [hammingNorm_append]
  rw [hdist]
  generalize u - v = w at hfw ⊢
  clear u v huv E hSys hdist
  revert w
  decide

end TernaryExample

section UnboundedSystematicityGap

private lemma le_pow_of_two_le {q n : ℕ} (hq : 2 ≤ q) : n + 1 ≤ q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      n + 2 ≤ 2 * (n + 1) := by omega
      _ ≤ q * q ^ n := Nat.mul_le_mul hq ih
      _ = q ^ (n + 1) := by ring

private lemma two_mul_add_two_le_pow {n : ℕ} : 2 * (n + 2) ≤ 2 ^ (n + 2) := by
  induction n with
  | zero => decide
  | succ n ih =>
    calc
      2 * (n + 1 + 2) ≤ 2 * (2 * (n + 2)) := by omega
      _ ≤ 2 * 2 ^ (n + 2) := Nat.mul_le_mul_left 2 ih
      _ = 2 ^ (n + 1 + 2) := by ring

/-- Corollary `cor:unbounded-systematicity-gap` (explicit lower bound): for any finite field
`F` of size `q`, any `1 ≤ l`, and any `F`-vector space `V` of dimension
`k = ∑_{i < l} q^i = (q^l - 1)/(q - 1)` with distinguished basis `E`, there exists a surjective
linear function `f : V →ₗ[F] (Fin l → F)` with `r_{f,E}^{sys,lin}(3) = l + 1`,
`r_f^{free,lin}(3) ≤ ⌈log_q l⌉ + 2`, and systematicity gap at least `l - 1 - ⌈log_q l⌉`. -/
theorem exists_surjective_linear_systematicity_gap
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {V : Type*} [AddCommGroup V] [Module F V] [Module.Finite F V]
    {l : ℕ} (hl : 1 ≤ l)
    (hk : Module.finrank F V = ∑ i ∈ Finset.range l, (Fintype.card F) ^ i)
    (E : Module.Basis (Fin (∑ i ∈ Finset.range l, (Fintype.card F) ^ i)) F V) :
    ∃ f : V →ₗ[F] (Fin l → F),
      Function.Surjective f ∧
      optSysLinRedundancy E f 3 = l + 1 ∧
      optFreeLinRedundancy (k := ∑ i ∈ Finset.range l, (Fintype.card F) ^ i) f 3 ≤
        Nat.clog (Fintype.card F) l + 2 ∧
      (l : ℤ) - 1 - (Nat.clog (Fintype.card F) l : ℤ) ≤
        (optSysLinRedundancy E f 3 : ℤ) -
          (optFreeLinRedundancy (k := ∑ i ∈ Finset.range l, (Fintype.card F) ^ i) f 3 : ℤ) := by
  classical
  let q : ℕ := Fintype.card F
  let k : ℕ := ∑ i ∈ Finset.range l, q ^ i
  have hq : 2 ≤ q := Fintype.one_lt_card
  have hpg_card : Nat.card (Projectivization F (Fin l → F)) = k := by
    rw [Projectivization.card_of_finrank (k := F) (V := Fin l → F)
      (by rw [Module.finrank_pi, Fintype.card_fin]), Nat.card_eq_fintype_card]
  have hfin_pg : Finite (Projectivization F (Fin l → F)) :=
    Nat.finite_of_card_ne_zero (by
      rw [hpg_card]
      have h0 : 0 ∈ Finset.range l := Finset.mem_range.mpr (by omega)
      have hle : q ^ 0 ≤ k := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) h0
      simp only [pow_zero] at hle
      omega)
  let : Fintype (Projectivization F (Fin l → F)) := Fintype.ofFinite _
  let ePG : Fin k ≃ Projectivization F (Fin l → F) :=
    (finCongr hpg_card.symm).trans (Finite.equivFin (Projectivization F (Fin l → F))).symm
  let f : V →ₗ[F] (Fin l → F) := E.constr F fun i ↦ (ePG i).rep
  have hfE : ∀ i : Fin k, f (E i) = (ePG i).rep := fun i ↦ E.constr_basis F _ i
  have hf_surj : Function.Surjective f := by
    intro y
    by_cases hy : y = 0
    · subst hy; exact ⟨0, map_zero f⟩
    · let P : Projectivization F (Fin l → F) := Projectivization.mk F y hy
      let i : Fin k := ePG.symm P
      have hmk : Projectivization.mk F (f (E i)) (by rw [hfE]; exact (ePG i).rep_ne_zero) = P := by
        have hrepr : f (E i) = P.rep := by
          rw [hfE]
          simp [i]
        have h1 : Projectivization.mk F (f (E i)) (by rw [hfE]; exact (ePG i).rep_ne_zero) =
            Projectivization.mk F P.rep P.rep_ne_zero := by
          simp [hrepr]
        rw [h1, Projectivization.mk_rep]
      rcases (Projectivization.mk_eq_mk_iff F _ _ _ _).mp hmk with ⟨a, ha⟩
      rw [Units.smul_def] at ha
      refine ⟨(a⁻¹ : F) • E i, ?_⟩
      rw [map_smul, ← ha, smul_smul, inv_mul_cancel₀ (Units.ne_zero a), one_smul]
  have hnu : projCoordNum E f = k := by
    have himg : projImageSet E f = Finset.univ := by
      ext P
      simp only [mem_projImageSet_iff, Finset.mem_univ, iff_true]
      have hrepr : f (E (ePG.symm P)) = P.rep := by
        rw [hfE]; simp
      refine ⟨ePG.symm P, by rw [hrepr]; exact P.rep_ne_zero, ?_⟩
      have h1 : Projectivization.mk F (f (E (ePG.symm P)))
          (by rw [hrepr]; exact P.rep_ne_zero) =
          Projectivization.mk F P.rep P.rep_ne_zero := by
        simp [hrepr]
      rw [h1, Projectivization.mk_rep]
    rw [projCoordNum_def, himg, Finset.card_univ, Nat.card_eq_fintype_card.symm, hpg_card]
  have hsys : optSysLinRedundancy E f 3 = l + 1 := by
    rw [optSysLinRedundancy_three_eq hk E hf_surj hl, hnu]
    have hmem_l1 : k ≤ numNonCoordPoints q (l + 1) := by
      have hpow_ge : l + 1 ≤ q ^ l := le_pow_of_two_le hq
      have hsum_l1 : ∑ i ∈ Finset.range (l + 1), q ^ i = k + q ^ l :=
        Finset.sum_range_succ _ l
      rw [numNonCoordPoints_def, hsum_l1]
      dsimp only [q, k] at *
      omega
    dsimp only [q, k] at hmem_l1 ⊢
    apply le_antisymm
    · exact Nat.sInf_le ⟨by omega, hmem_l1⟩
    · refine le_csInf ⟨l + 1, by omega, hmem_l1⟩ ?_
      rintro r ⟨hr1, hrk⟩
      by_contra hlt
      have hrl : r ≤ l := by omega
      have hsum_le : ∑ i ∈ Finset.range r, (Fintype.card F) ^ i ≤
          ∑ i ∈ Finset.range l, (Fintype.card F) ^ i :=
        Finset.sum_le_sum_of_subset (Finset.range_mono hrl)
      have hr_pos : 1 ≤ ∑ i ∈ Finset.range r, (Fintype.card F) ^ i := by
        have h0 : 0 ∈ Finset.range r := Finset.mem_range.mpr (by omega)
        have hle := Finset.single_le_sum (f := fun i ↦ (Fintype.card F) ^ i)
          (fun _ _ ↦ Nat.zero_le _) h0
        simpa using hle
      rw [numNonCoordPoints_def] at hrk
      omega
  let m : ℕ := Nat.clog q l
  have hfree : optFreeLinRedundancy (k := k) f 3 ≤ m + 2 := by
    rw [optFreeLinRedundancy_three_eq hk hf_surj hl]
    change sInf { r : ℕ | 1 ≤ r ∧ l ≤ numNonCoordPoints q r } ≤ m + 2
    have hqm : l ≤ q ^ m := (Nat.clog_le_iff_le_pow (by omega)).mp le_rfl
    have hqm_pos : m + 1 ≤ q ^ m := le_pow_of_two_le hq
    have hqm1 : 2 * l ≤ q ^ (m + 1) := by
      calc
        2 * l ≤ q * q ^ m := Nat.mul_le_mul hq hqm
        _ = q ^ (m + 1) := by ring
    have hsum_m2 : q ^ m + q ^ (m + 1) ≤ ∑ i ∈ Finset.range (m + 2), q ^ i := by
      have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (m + 2) := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        simp only [Finset.mem_range]
        omega
      have hne_m : m ≠ m + 1 := by omega
      calc
        q ^ m + q ^ (m + 1) = ∑ i ∈ ({m, m + 1} : Finset ℕ), q ^ i := by
              rw [Finset.sum_pair hne_m]
        _ ≤ ∑ i ∈ Finset.range (m + 2), q ^ i := Finset.sum_le_sum_of_subset hsub
    have hmem_m2 : l ≤ numNonCoordPoints q (m + 2) := by
      rw [numNonCoordPoints_def]
      dsimp only [q, m] at *
      omega
    exact Nat.sInf_le ⟨by omega, hmem_m2⟩
  refine ⟨f, hf_surj, hsys, hfree, ?_⟩
  dsimp only [q, k, m] at *
  omega

/-- Corollary `cor:unbounded-systematicity-gap` (unboundedness): over any finite field `F` and
for every `N : ℕ`, there exist `1 ≤ l`, `k = ∑_{i < l} |F|^i`, and a surjective linear map
`f : (Fin k → F) →ₗ[F] (Fin l → F)` whose systematicity gap at `d = 3` exceeds `N`. -/
theorem exists_unbounded_systematicity_gap
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (N : ℕ) :
    ∃ (l : ℕ), 1 ≤ l ∧
      let k : ℕ := ∑ i ∈ Finset.range l, (Fintype.card F) ^ i
      ∃ f : (Fin k → F) →ₗ[F] (Fin l → F),
        Function.Surjective f ∧
        N < optSysLinRedundancy (Pi.basisFun F (Fin k)) f 3 -
          optFreeLinRedundancy (k := k) f 3 := by
  let q : ℕ := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  let l : ℕ := q ^ (N + 2)
  have hl : 1 ≤ l := Nat.one_le_pow (N + 2) q (by omega)
  let k : ℕ := ∑ i ∈ Finset.range l, q ^ i
  have hk : Module.finrank F (Fin k → F) = k := by
    rw [Module.finrank_pi, Fintype.card_fin]
  obtain ⟨f, hf_surj, hsys, hfree, _⟩ :=
    exists_surjective_linear_systematicity_gap (V := Fin k → F) hl hk (Pi.basisFun F (Fin k))
  have hclog : Nat.clog q l ≤ N + 2 :=
    (Nat.clog_le_iff_le_pow (by omega)).mpr le_rfl
  have hl_ge : 2 * (N + 2) ≤ l := by
    calc
      2 * (N + 2) ≤ 2 ^ (N + 2) := two_mul_add_two_le_pow
      _ ≤ q ^ (N + 2) := Nat.pow_le_pow_left hq (N + 2)
  refine ⟨l, hl, f, hf_surj, ?_⟩
  change N < optSysLinRedundancy (Pi.basisFun F (Fin k)) f 3 -
    optFreeLinRedundancy (k := k) f 3
  dsimp only [q, k, l] at *
  omega

end UnboundedSystematicityGap

end

end Papers.arxiv_2608_29389
