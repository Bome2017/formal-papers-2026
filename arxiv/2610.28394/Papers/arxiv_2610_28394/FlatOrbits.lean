module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronan Egan, Pádraig Ó Catháin, "On complete
   morphisms of Butson Hadamard matrices", arXiv:2610.28394v1, https://arxiv.org/abs/2610.28394.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Papers.arxiv_2610_28394.ButsonMorphisms
public import Papers.arxiv_2610_28394.Defs
public import Papers.arxiv_2610_28394.Integrality

import PaperLib.RingTheory.RootsOfUnity.VanishingSum
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Cyclotomic.Expand

/-!
# Flat Orbits, Reconstruction, Nondegeneracy, and `(5, 6)` Non-Existence

This module formalizes Subsections 3.1 and 3.2 of Ronan Egan and Pádraig Ó Catháin,
*On complete morphisms of Butson Hadamard matrices* (`arXiv:2610.28394v1`), developing the theory
of $(p, t)$-flat orbits, unitary cyclotomic reconstruction, linear independence of orbits at block
size $m = p - 1$, Stage 1 monomial normalization and candidate counting, and the non-existence of
$(5, 6)$-flat orbits and $(5, 4, 6)$ morphisms.

## Main declarations

- Column vectors and flat orbits:
  `colVec`, `colVec_def`, `colVec_apply`, `colVec_mul`, `dotProduct_star_eq_euclideanInner`,
  `IsFlatOrbit`, `isFlatOrbit_def`, `isFlatOrbit_iff`, `IsFlatOrbitGenerator`,
  `isFlatOrbitGenerator_def`, `isFlatOrbitGenerator_iff`, `IsFlatPair.isFlatOrbit_colVec`,
  `IsAmiablePair.isFlatOrbit_colVec`, `IsAmiablePair.isFlatOrbitGenerator_colVec`
- Orbit reconstruction (Lemma 3.2 and Equation `eq:solve`):
  `orbitWindowMatrix`, `orbitWindowMatrix_def`, `orbitWindowMatrix_apply`, `orbitSolveMatrix`,
  `orbitSolveMatrix_def`, `exists_unitary_cyclotomic_orbit_iff`,
  `isFlatOrbit_iff_exists_unitary`, `eq_orbitSolveMatrix_of_orbit`,
  `eq_orbitSolveMatrix_of_orbit_fin`
- Orbit nondegeneracy (Lemma 3.4):
  `IsAmiablePair.linearIndependent_orbit_colVec`, `IsAmiablePair.eq_orbitSolveMatrix_colVec`
- Stage 1 normalization and monotone exponent count:
  `normalizeOrbitDiag`, `normalizeOrbitDiag_def`, `normalizeOrbitDiag_apply`,
  `isRootMonomial_normalizeOrbitDiag`, `normalizeOrbitDiag_mulVec_zero`,
  `isFlatOrbit_map_mulVec_of_isRootMonomial`, `linearIndependent_map_mulVec_of_isRootMonomial`,
  `permMatrix_mulVec_ones`, `exists_perm_monotone_exponents`, `card_orderHom_fin`,
  `natCard_orderHom_fin`, `card_orderHom_six_six`, `choose_eleven_five`,
  `card_orderHom_six_six_eq`, `card_orderHom_pred_eq`, `star_dotProduct_star`,
  `dotProduct_star_self_of_pow_eq_one`, `IsFlatOrbit.dotProduct_neg`,
  `IsFlatOrbit.dotProduct_seven_cases`, `IsFlatOrbit.last_eq_neg_sum`,
  `IsAmiablePair.exists_normalized_flatOrbit_of_prime_sub_one`
- Stage 2 orthogonal clique characterization:
  `conjTranspose_mul_eq_smul_one_iff_mul_conjTranspose`,
  `mul_conjTranspose_eq_smul_one_iff_colVec`,
  `IsFlatOrbitGenerator.norm_sq_and_norm_eq_sqrt`,
  `isAmiablePair_iff_forall_isFlatOrbitGenerator_and_pairwise_orth`,
  `IsAmiablePair.colVec_injective`, `exists_isAmiablePair_iff_exists_finset_flatOrbitGenerator`
- Remark 3.5 `(5, 6)` non-existence:
  `not_exists_five_six_adjacent_orbit`, `not_exists_flatOrbit_five_six`,
  `isEmpty_amiablePair_four_five_six`, `isEmpty_completeMorphism_five_four_six`

## Source correspondence

- `OCathainEganCompleteMorphisms.tex` (`arXiv:2610.28394v1`):
  - Subsection 3.1 (`Flat orbits`): `colVec`, `IsFlatOrbit`, `IsFlatOrbitGenerator`,
    `IsFlatPair.isFlatOrbit_colVec`, `IsAmiablePair.isFlatOrbit_colVec`.
  - Lemma 3.2 (`\label{lem:orbit}`) and Remark (`\label{eq:solve}`):
    `orbitWindowMatrix`, `orbitSolveMatrix`, `exists_unitary_cyclotomic_orbit_iff`,
    `isFlatOrbit_iff_exists_unitary`, `eq_orbitSolveMatrix_of_orbit`.
  - Lemma 3.4 (`\label{lem:nondegenerate}`):
    `IsAmiablePair.linearIndependent_orbit_colVec`, `IsAmiablePair.eq_orbitSolveMatrix_colVec`.
  - Subsection 3.2 (`\label{subsec:search}`):
    `normalizeOrbitDiag`, `isRootMonomial_normalizeOrbitDiag`, `normalizeOrbitDiag_mulVec_zero`,
    `isFlatOrbit_map_mulVec_of_isRootMonomial`, `card_orderHom_fin`, `card_orderHom_six_six`,
    `choose_eleven_five`, `card_orderHom_pred_eq`, `IsFlatOrbit.dotProduct_neg`,
    `IsFlatOrbit.dotProduct_seven_cases`, `IsFlatOrbit.last_eq_neg_sum`,
    `IsAmiablePair.exists_normalized_flatOrbit_of_prime_sub_one`,
    `isAmiablePair_iff_forall_isFlatOrbitGenerator_and_pairwise_orth`,
    `exists_isAmiablePair_iff_exists_finset_flatOrbitGenerator`.
  - Remark 3.5 (`\label{rem:cost}`):
    `not_exists_five_six_adjacent_orbit`, `not_exists_flatOrbit_five_six`,
    `isEmpty_amiablePair_four_five_six`, `isEmpty_completeMorphism_five_four_six`.
-/

public section

namespace Papers.arxiv_2610_28394

open Matrix
open scoped Polynomial

section FlatOrbitDefs

/-- The `s`-th column vector `r ↦ Z r s` of a square matrix `Z : Matrix (Fin m) (Fin m) ℂ`. -/
def colVec {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) (s : Fin m) : Fin m → ℂ :=
  fun r ↦ Z r s

lemma colVec_def {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) (s : Fin m) :
    colVec Z s = fun r ↦ Z r s := (rfl)

@[simp, grind =]
theorem colVec_apply {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) (s r : Fin m) :
    colVec Z s r = Z r s := (rfl)

@[simp, grind =]
theorem colVec_mul {m : ℕ} (A B : Matrix (Fin m) (Fin m) ℂ) (s : Fin m) :
    colVec (A * B) s = A *ᵥ colVec B s := by
  ext r; simp [colVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]

/-- The Hermitian dot product `dotProduct (star u) v` agrees with the complex inner product on
`EuclideanSpace ℂ (Fin m)`. -/
theorem dotProduct_star_eq_euclideanInner {m : ℕ} (u v : Fin m → ℂ) :
    dotProduct (star u) v =
      @inner ℂ (EuclideanSpace ℂ (Fin m)) _
        ((EuclideanSpace.equiv (Fin m) ℂ).symm u)
        ((EuclideanSpace.equiv (Fin m) ℂ).symm v) := by
  rw [dotProduct_comm]
  exact (EuclideanSpace.inner_toLp_toLp u v).symm

private lemma dotProduct_star_mulVec_left {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ)
    (u v : Fin m → ℂ) :
    dotProduct (star (A *ᵥ u)) v = dotProduct (star u) (Aᴴ *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul',
    Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma dotProduct_star_mulVec_unitary {m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ) (u v : Fin m → ℂ) :
    dotProduct (star (U *ᵥ u)) (U *ᵥ v) = dotProduct (star u) v := by
  have hUU : Uᴴ * U = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU
  rw [dotProduct_star_mulVec_left, Matrix.mulVec_mulVec, hUU, Matrix.one_mulVec]

/-- A sequence `c : Fin p → Fin m → ℂ` is a `(p, t)`-flat orbit if every entry lies in `μ_t`,
`dotProduct (star (c i)) (c j)` depends only on `j - i` modulo `p`, and `∑ j, c j = 0`. -/
def IsFlatOrbit (p t m : ℕ) (c : Fin p → Fin m → ℂ) : Prop :=
  (∀ j r, (c j r) ^ t = 1) ∧
    (∀ i₁ j₁ i₂ j₂ : Fin p, j₁ - i₁ = j₂ - i₂ →
      dotProduct (star (c i₁)) (c j₁) = dotProduct (star (c i₂)) (c j₂)) ∧
    ∑ j : Fin p, c j = 0

lemma isFlatOrbit_def (p t m : ℕ) (c : Fin p → Fin m → ℂ) :
    IsFlatOrbit p t m c =
      ((∀ j r, (c j r) ^ t = 1) ∧
        (∀ i₁ j₁ i₂ j₂ : Fin p, j₁ - i₁ = j₂ - i₂ →
          dotProduct (star (c i₁)) (c j₁) = dotProduct (star (c i₂)) (c j₂)) ∧
        ∑ j : Fin p, c j = 0) := (rfl)

@[simp, grind =]
theorem isFlatOrbit_iff {p t m : ℕ} {c : Fin p → Fin m → ℂ} :
    IsFlatOrbit p t m c ↔
      (∀ j r, (c j r) ^ t = 1) ∧
        (∀ i₁ j₁ i₂ j₂ : Fin p, j₁ - i₁ = j₂ - i₂ →
          dotProduct (star (c i₁)) (c j₁) = dotProduct (star (c i₂)) (c j₂)) ∧
        ∑ j : Fin p, c j = 0 := Iff.rfl

/-- A vector `c : Fin m → ℂ` is a `(p, t)`-flat orbit generator for `U` if the orbit
`fun j : Fin p ↦ (U ^ j.val) *ᵥ c` is a `(p, t)`-flat orbit. -/
def IsFlatOrbitGenerator (p t m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (c : Fin m → ℂ) : Prop :=
  IsFlatOrbit p t m (fun j : Fin p ↦ (U ^ j.val) *ᵥ c)

lemma isFlatOrbitGenerator_def (p t m : ℕ) (U : Matrix (Fin m) (Fin m) ℂ) (c : Fin m → ℂ) :
    IsFlatOrbitGenerator p t m U c =
      IsFlatOrbit p t m (fun j : Fin p ↦ (U ^ j.val) *ᵥ c) := (rfl)

@[simp, grind =]
theorem isFlatOrbitGenerator_iff {p t m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ} {c : Fin m → ℂ} :
    IsFlatOrbitGenerator p t m U c ↔
      IsFlatOrbit p t m (fun j : Fin p ↦ (U ^ j.val) *ᵥ c) := Iff.rfl

private lemma aeval_cyclotomic_prime_eq_sum {p m : ℕ} (hp : p.Prime)
    (U : Matrix (Fin m) (Fin m) ℂ) :
    Polynomial.aeval U (Polynomial.cyclotomic p ℂ) = ∑ j : Fin p, U ^ j.val := by
  let _ : Fact p.Prime := ⟨hp⟩
  rw [Polynomial.cyclotomic_prime, map_sum]
  simp_rw [map_pow, Polynomial.aeval_X]
  exact (Fin.sum_univ_eq_sum_range (fun j ↦ U ^ j) p).symm

private lemma sum_fun_mulVec_eq {p m : ℕ} (A : ℕ → Matrix (Fin m) (Fin m) ℂ)
    (v : Fin m → ℂ) :
    (∑ j : Fin p, A j.val) *ᵥ v = ∑ j : Fin p, (A j.val) *ᵥ v := by
  ext r
  simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm

private lemma pow_mod_eq_of_pow_eq_one {p m : ℕ} {U : Matrix (Fin m) (Fin m) ℂ}
    (hUp : U ^ p = 1) (n : ℕ) : U ^ (n % p) = U ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n p]
  rw [pow_add, pow_mul, hUp, one_pow, one_mul]

private lemma dotProduct_star_pow_mulVec_eq {p m : ℕ} (hp : 0 < p)
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hUp : U ^ p = 1) (c₀ : Fin m → ℂ) (i j : Fin p) :
    dotProduct (star ((U ^ i.val) *ᵥ c₀)) ((U ^ j.val) *ᵥ c₀) =
      dotProduct (star c₀) ((U ^ (j - i).val) *ᵥ c₀) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have hsum_val : (U ^ i.val) * (U ^ (j - i).val) = U ^ j.val := by
    have hmod : (i.val + (j - i).val) % p = j.val := by
      have hadd : (i + (j - i)).val = (i.val + (j - i).val) % p := Fin.val_add i (j - i)
      rw [← hadd, add_sub_cancel]
    rw [← pow_add, ← pow_mod_eq_of_pow_eq_one hUp, hmod]
  rw [← hsum_val, ← Matrix.mulVec_mulVec]
  exact dotProduct_star_mulVec_unitary (pow_mem hU i.val) c₀ ((U ^ (j - i).val) *ᵥ c₀)

/-- Every column of `Z` in a `(p, t)`-flat pair `(U, Z)` (with `p` prime) generates a `(p, t)`-flat
orbit under `U`. -/
theorem IsFlatPair.isFlatOrbit_colVec {p t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsFlatPair p t U Z) (hp : p.Prime) (s : Fin m) :
    IsFlatOrbit p t m (fun j : Fin p ↦ (U ^ j.val) *ᵥ colVec Z s) := by
  refine isFlatOrbit_iff.mpr ⟨?_, ?_, ?_⟩
  · intro j r
    have heq : ((U ^ j.val) *ᵥ colVec Z s) r = (U ^ j.val * Z) r s := by
      rw [← colVec_mul, colVec_apply]
    rw [heq]
    exact h.pow_mul_entry_pow_eq_one j.isLt r s
  · intro i₁ j₁ i₂ j₂ hdiff
    rw [dotProduct_star_pow_mulVec_eq hp.pos h.mem_unitaryGroup h.pow_eq_one,
      dotProduct_star_pow_mulVec_eq hp.pos h.mem_unitaryGroup h.pow_eq_one, hdiff]
  · have hsumU : ∑ j : Fin p, U ^ j.val = 0 := by
      rw [← aeval_cyclotomic_prime_eq_sum hp U]
      exact h.aeval_cyclotomic
    rw [← sum_fun_mulVec_eq, hsumU, Matrix.zero_mulVec]

/-- Every column of `Z` in a `(p, t)`-amiable pair `(U, Z)` (with `p` prime) generates a
`(p, t)`-flat orbit under `U`. -/
theorem IsAmiablePair.isFlatOrbit_colVec {p t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAmiablePair p t U Z) (hp : p.Prime) (s : Fin m) :
    IsFlatOrbit p t m (fun j : Fin p ↦ (U ^ j.val) *ᵥ colVec Z s) :=
  h.isFlatPair.isFlatOrbit_colVec hp s

/-- Every column of `Z` in a `(p, t)`-amiable pair `(U, Z)` (with `p` prime) is a `(p, t)`-flat
orbit generator for `U`. -/
theorem IsAmiablePair.isFlatOrbitGenerator_colVec {p t m : ℕ} {U Z : Matrix (Fin m) (Fin m) ℂ}
    (h : IsAmiablePair p t U Z) (hp : p.Prime) (s : Fin m) :
    IsFlatOrbitGenerator p t m U (colVec Z s) :=
  h.isFlatOrbit_colVec hp s

end FlatOrbitDefs

section OrbitCharacterization

/-- The `m × m` matrix whose columns are `m` consecutive orbit vectors `c_k, ..., c_{k+m-1}`. -/
def orbitWindowMatrix (m k : ℕ) {p : ℕ} (c : Fin p → Fin m → ℂ) (hk : k + m ≤ p) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun r j ↦ c ⟨k + j.val, by omega⟩ r

lemma orbitWindowMatrix_def (m k : ℕ) {p : ℕ} (c : Fin p → Fin m → ℂ) (hk : k + m ≤ p) :
    orbitWindowMatrix m k c hk = Matrix.of fun r j ↦ c ⟨k + j.val, by omega⟩ r := (rfl)

@[simp, grind =]
theorem orbitWindowMatrix_apply (m k : ℕ) {p : ℕ} (c : Fin p → Fin m → ℂ) (hk : k + m ≤ p)
    (r j : Fin m) :
    orbitWindowMatrix m k c hk r j = c ⟨k + j.val, by omega⟩ r := (rfl)

/-- Explicit reconstruction matrix `M₂ * M₁⁻¹` from the first `m + 1` vectors `c_0, ..., c_m` of
an orbit of length `p` (`m ≤ p - 1`). -/
noncomputable def orbitSolveMatrix {p m : ℕ} (hp : p.Prime) (hm : m ≤ p - 1)
    (c : Fin p → Fin m → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  orbitWindowMatrix m 1 c (by have := hp.pos; omega) *
    (orbitWindowMatrix m 0 c (by have := hp.pos; omega))⁻¹

lemma orbitSolveMatrix_def {p m : ℕ} (hp : p.Prime) (hm : m ≤ p - 1) (c : Fin p → Fin m → ℂ) :
    orbitSolveMatrix hp hm c =
      orbitWindowMatrix m 1 c (by have := hp.pos; omega) *
        (orbitWindowMatrix m 0 c (by have := hp.pos; omega))⁻¹ := (rfl)

private lemma mul_orbitWindowMatrix_eq_iff {p m k : ℕ} (c : Fin p → Fin m → ℂ) (hk : k + m ≤ p)
    (A B : Matrix (Fin m) (Fin m) ℂ) :
    A * orbitWindowMatrix m k c hk = B ↔
      ∀ j : Fin m, A *ᵥ c ⟨k + j.val, by omega⟩ = B.col j := by
  constructor
  · intro hAB j
    ext r
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using
      congrFun (congrFun hAB r) j
  · intro hcol
    ext r j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.col_apply] using
      congrFun (hcol j) r

private lemma isUnit_det_orbitWindowMatrix_zero {p m : ℕ} (hp : p.Prime) (hm : m ≤ p - 1)
    {c : Fin p → Fin m → ℂ}
    (hli : LinearIndependent ℂ (fun j : Fin m ↦ c ⟨j.val, by have := hp.pos; omega⟩)) :
    IsUnit (orbitWindowMatrix m 0 c (by have := hp.pos; omega)).det := by
  let M₁ := orbitWindowMatrix m 0 c (by have := hp.pos; omega)
  have hcol : M₁.col = fun j : Fin m ↦ c ⟨j.val, by have := hp.pos; omega⟩ := by
    ext j r
    simp [M₁, Matrix.col_apply]
  have hli' : LinearIndependent ℂ M₁.col := by rw [hcol]; exact hli
  have hdet_ne : M₁.det ≠ 0 := by
    intro h0
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin m, v j • M₁.col j = 0 := by
      ext r
      have hr := congrFun hv_mul r
      rw [Matrix.mulVec, dotProduct] at hr
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm] using hr
    exact hv_ne (funext ((Fintype.linearIndependent_iff.mp hli') v hsum))
  exact isUnit_iff_ne_zero.mpr hdet_ne

private lemma orbitWindowMatrix_conjTranspose_mul {p m k : ℕ} (hp : 0 < p)
    {c : Fin p → Fin m → ℂ} (hm : m ≤ p) (hk : k + m ≤ p)
    (hinner : ∀ i₁ j₁ i₂ j₂ : Fin p, j₁ - i₁ = j₂ - i₂ →
      dotProduct (star (c i₁)) (c j₁) = dotProduct (star (c i₂)) (c j₂)) :
    (orbitWindowMatrix m k c hk)ᴴ * orbitWindowMatrix m k c hk =
      (orbitWindowMatrix m 0 c (by omega))ᴴ * orbitWindowMatrix m 0 c (by omega) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  ext i j
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, orbitWindowMatrix_apply]
  have hadd : ∀ (x : ℕ) (hx : x < m),
      (⟨k + x, by omega⟩ : Fin p) = (⟨k, by omega⟩ : Fin p) + ⟨0 + x, by omega⟩ :=
    fun x hx ↦ by
      apply Fin.ext
      change k + x = (k + (0 + x)) % p
      rw [Nat.zero_add, Nat.mod_eq_of_lt (by omega)]
  have heq : (⟨k + j.val, by omega⟩ : Fin p) - ⟨k + i.val, by omega⟩ =
      ⟨0 + j.val, by omega⟩ - ⟨0 + i.val, by omega⟩ := by
    rw [hadd j.val j.isLt, hadd i.val i.isLt, add_sub_add_left_eq_sub]
  simpa [dotProduct] using hinner _ _ _ _ heq

private lemma isUnit_det_conjTranspose_of_conjTranspose_mul_eq {m : ℕ}
    {W M₁ : Matrix (Fin m) (Fin m) ℂ} (hM₁ : IsUnit M₁.det) (heq : Wᴴ * W = M₁ᴴ * M₁) :
    IsUnit Wᴴ.det := by
  have hdet_M₁ : M₁.det ≠ 0 := hM₁.ne_zero
  have hdet_prod : (Wᴴ * W).det = star M₁.det * M₁.det := by
    rw [heq, Matrix.det_mul, Matrix.det_conjTranspose]
  rw [Matrix.det_mul, Matrix.det_conjTranspose] at hdet_prod
  have hW_ne : W.det ≠ 0 := fun h0 ↦ by
    rw [h0, star_zero, zero_mul] at hdet_prod
    exact (mul_ne_zero (star_ne_zero.mpr hdet_M₁) hdet_M₁) hdet_prod.symm
  exact isUnit_iff_ne_zero.mpr (by rw [Matrix.det_conjTranspose]; exact star_ne_zero.mpr hW_ne)

/-- Uniqueness of the unitary reconstruction matrix `U = M₂ * M₁⁻¹` (`\label{eq:solve}`). -/
theorem eq_orbitSolveMatrix_of_orbit {p m : ℕ} (hp : p.Prime) (hm : m ≤ p - 1)
    {c : Fin p → Fin m → ℂ}
    (hli : LinearIndependent ℂ (fun j : Fin m ↦ c ⟨j.val, by have := hp.pos; omega⟩))
    {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : ∀ j (hj : j ≤ m), (U ^ j) *ᵥ c ⟨0, hp.pos⟩ = c ⟨j, by have := hp.pos; omega⟩) :
    U = orbitSolveMatrix hp hm c := by
  rcases Nat.eq_zero_or_pos m with rfl | hm_pos
  · exact Subsingleton.elim _ _
  let M₁ := orbitWindowMatrix m 0 c (by have := hp.pos; omega)
  let M₂ := orbitWindowMatrix m 1 c (by have := hp.pos; omega)
  have hM₁ : IsUnit M₁.det := isUnit_det_orbitWindowMatrix_zero hp hm hli
  have hmul : U * M₁ = M₂ := by
    rw [mul_orbitWindowMatrix_eq_iff]
    intro j
    have hj_lt : j.val < m := j.isLt
    have h0_eq : (⟨0 + j.val, by have := hp.pos; omega⟩ : Fin p) =
        ⟨j.val, by have := hp.pos; omega⟩ := Fin.ext (Nat.zero_add _)
    have hj0 : U *ᵥ c ⟨0 + j.val, by have := hp.pos; omega⟩ =
        (U ^ (j.val + 1)) *ᵥ c ⟨0, hp.pos⟩ := by
      rw [h0_eq, ← hU j.val hj_lt.le, Matrix.mulVec_mulVec, ← pow_succ']
    rw [hj0, hU (j.val + 1) hj_lt]
    ext r
    simp [M₂, Matrix.col_apply, add_comm]
  calc
    U = U * (M₁ * M₁⁻¹) := by rw [Matrix.mul_nonsing_inv M₁ hM₁, mul_one]
    _ = (U * M₁) * M₁⁻¹ := by rw [mul_assoc]
    _ = orbitSolveMatrix hp hm c := by rw [hmul]; rfl

/-- Uniqueness of `U = M₂ * M₁⁻¹` when `U ^ j.val *ᵥ c 0 = c j` holds for all `j : Fin p`. -/
theorem eq_orbitSolveMatrix_of_orbit_fin {p m : ℕ} (hp : p.Prime) (hm : m ≤ p - 1)
    {c : Fin p → Fin m → ℂ}
    (hli : LinearIndependent ℂ (fun j : Fin m ↦ c ⟨j.val, by have := hp.pos; omega⟩))
    {U : Matrix (Fin m) (Fin m) ℂ} (hU : ∀ j : Fin p, (U ^ j.val) *ᵥ c ⟨0, hp.pos⟩ = c j) :
    U = orbitSolveMatrix hp hm c :=
  eq_orbitSolveMatrix_of_orbit hp hm hli fun j hj ↦ hU ⟨j, by have := hp.pos; omega⟩

/-- **Lemma 3.2 (`\label{lem:orbit}`)** without root-of-unity entry assumptions: for prime `p`,
`m ≤ p - 1`, and `c_0, ..., c_{m-1}` linearly independent, there exists a unitary `U` with
`U ^ j *ᵥ c_0 = c_j`, `U ^ p = 1`, and `Φ_p(U) = 0` iff inner products depend only on `j - i`
modulo `p` and `∑ j, c_j = 0`. -/
theorem exists_unitary_cyclotomic_orbit_iff {p m : ℕ} (hp : p.Prime) (hm : m ≤ p - 1)
    {c : Fin p → Fin m → ℂ}
    (hli : LinearIndependent ℂ (fun j : Fin m ↦ c ⟨j.val, by have := hp.pos; omega⟩)) :
    (∃ U : Matrix (Fin m) (Fin m) ℂ,
      U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
      (∀ j : Fin p, (U ^ j.val) *ᵥ c ⟨0, hp.pos⟩ = c j) ∧
      U ^ p = 1 ∧ Polynomial.aeval U (Polynomial.cyclotomic p ℂ) = 0) ↔
    (∀ i₁ j₁ i₂ j₂ : Fin p, j₁ - i₁ = j₂ - i₂ →
      dotProduct (star (c i₁)) (c j₁) = dotProduct (star (c i₂)) (c j₂)) ∧
    ∑ j : Fin p, c j = 0 := by
  constructor
  · rintro ⟨U, hU, horb, hUp, hcyc⟩
    refine ⟨?_, ?_⟩
    · intro i₁ j₁ i₂ j₂ hdiff
      rw [← horb i₁, ← horb j₁, ← horb i₂, ← horb j₂,
        dotProduct_star_pow_mulVec_eq hp.pos hU hUp,
        dotProduct_star_pow_mulVec_eq hp.pos hU hUp, hdiff]
    · have hsumU : ∑ j : Fin p, U ^ j.val = 0 := by
        rw [← aeval_cyclotomic_prime_eq_sum hp U]
        exact hcyc
      have hsum_orb : ∑ j : Fin p, c j = (∑ j : Fin p, U ^ j.val) *ᵥ c ⟨0, hp.pos⟩ := by
        rw [sum_fun_mulVec_eq]
        exact Finset.sum_congr rfl fun j _ ↦ (horb j).symm
      rw [hsum_orb, hsumU, Matrix.zero_mulVec]
  · rintro ⟨hinner, hsum⟩
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact ⟨1, one_mem _, fun _ ↦ Subsingleton.elim _ _, one_pow p, Subsingleton.elim _ _⟩
    let _ : NeZero p := ⟨hp.ne_zero⟩
    let M₁ := orbitWindowMatrix m 0 c (by have := hp.pos; omega)
    let M₂ := orbitWindowMatrix m 1 c (by have := hp.pos; omega)
    let U := orbitSolveMatrix hp hm c
    have hM₁ : IsUnit M₁.det := isUnit_det_orbitWindowMatrix_zero hp hm hli
    have hM₁_rinv : M₁ * M₁⁻¹ = 1 := Matrix.mul_nonsing_inv M₁ hM₁
    have hM₁_linv : M₁⁻¹ * M₁ = 1 := Matrix.nonsing_inv_mul M₁ hM₁
    have hUM₁ : U * M₁ = M₂ := by
      change (M₂ * M₁⁻¹) * M₁ = M₂
      rw [mul_assoc, hM₁_linv, mul_one]
    have hgram₂ : M₂ᴴ * M₂ = M₁ᴴ * M₁ :=
      orbitWindowMatrix_conjTranspose_mul hp.pos (by omega) (by have := hp.pos; omega) hinner
    have hU_unit : U ∈ Matrix.unitaryGroup (Fin m) ℂ := by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
      have hconj : M₁ᴴ * (Uᴴ * U) * M₁ = M₁ᴴ * 1 * M₁ := by
        calc
          M₁ᴴ * (Uᴴ * U) * M₁ = (U * M₁)ᴴ * (U * M₁) := by
            simp only [Matrix.conjTranspose_mul, mul_assoc]
          _ = M₁ᴴ * 1 * M₁ := by rw [hUM₁, hgram₂, mul_one]
      have hM₁h : IsUnit M₁ᴴ.det :=
        isUnit_det_conjTranspose_of_conjTranspose_mul_eq hM₁ (rfl : M₁ᴴ * M₁ = M₁ᴴ * M₁)
      have hM₁h_linv : M₁ᴴ⁻¹ * M₁ᴴ = 1 := Matrix.nonsing_inv_mul M₁ᴴ hM₁h
      calc
        Uᴴ * U = (M₁ᴴ⁻¹ * M₁ᴴ) * (Uᴴ * U) * (M₁ * M₁⁻¹) := by
          rw [hM₁h_linv, hM₁_rinv, one_mul, mul_one]
        _ = M₁ᴴ⁻¹ * (M₁ᴴ * (Uᴴ * U) * M₁) * M₁⁻¹ := by simp only [mul_assoc]
        _ = M₁ᴴ⁻¹ * (M₁ᴴ * 1 * M₁) * M₁⁻¹ := by rw [hconj]
        _ = 1 := by simp only [mul_one, ← mul_assoc, hM₁h_linv, one_mul, hM₁_rinv]
    have hstep_base : ∀ j : Fin m,
        U *ᵥ c ⟨j.val, by have := hp.pos; omega⟩ =
          c ⟨j.val + 1, by have := hp.pos; omega⟩ := fun j ↦ by
      have hc := (mul_orbitWindowMatrix_eq_iff c (by have := hp.pos; omega) U M₂).mp hUM₁ j
      have hj_lt : j.val < m := j.isLt
      have h0 : (⟨0 + j.val, by have := hp.pos; omega⟩ : Fin p) =
          ⟨j.val, by have := hp.pos; omega⟩ := Fin.ext (Nat.zero_add _)
      rw [← h0, hc]
      ext r
      simp [M₂, Matrix.col_apply, add_comm]
    have hstep : ∀ l : ℕ, (hl : l < p - 1) →
        U *ᵥ c ⟨l, by omega⟩ = c ⟨l + 1, by omega⟩ := by
      intro l
      induction l using Nat.strong_induction_on with
      | ind l ih =>
        intro hl
        by_cases hlm : l < m
        · exact hstep_base ⟨l, hlm⟩
        · have hm_le : m ≤ l := le_of_not_gt hlm
          let k := l - m + 1
          have hkm : k + m ≤ p := by omega
          let W := orbitWindowMatrix m k c hkm
          have hW_gram : Wᴴ * W = M₁ᴴ * M₁ :=
            orbitWindowMatrix_conjTranspose_mul hp.pos (by omega) hkm hinner
          have hWh_unit : IsUnit Wᴴ.det :=
            isUnit_det_conjTranspose_of_conjTranspose_mul_eq hM₁ hW_gram
          have hW_eq : Wᴴ *ᵥ (U *ᵥ c ⟨l, by omega⟩) = Wᴴ *ᵥ c ⟨l + 1, by omega⟩ := by
            ext i
            have hW_row : ∀ v : Fin m → ℂ,
                (Wᴴ *ᵥ v) i = dotProduct (star (c ⟨k + i.val, by omega⟩)) v := fun v ↦ by
              simp [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, W]
            rw [hW_row, hW_row]
            let idx : ℕ := k + i.val
            have hidx_pos : 0 < idx := by omega
            have hidx_pred_lt : idx - 1 < l := by omega
            have hidx_lt : idx < p := by omega
            have hc_idx : c ⟨idx, hidx_lt⟩ = U *ᵥ c ⟨idx - 1, by omega⟩ := by
              have hst := ih (idx - 1) hidx_pred_lt (by omega)
              have hidx_eq : (⟨idx - 1 + 1, by omega⟩ : Fin p) = ⟨idx, hidx_lt⟩ :=
                Fin.ext (by dsimp; omega)
              rw [← hidx_eq]; exact hst.symm
            have hstar_rew :
                dotProduct (star (c ⟨k + i.val, by omega⟩)) (U *ᵥ c ⟨l, by omega⟩) =
                  dotProduct (star (c ⟨idx - 1, by omega⟩)) (c ⟨l, by omega⟩) := by
              change dotProduct (star (c ⟨idx, hidx_lt⟩)) (U *ᵥ c ⟨l, by omega⟩) = _
              rw [hc_idx, dotProduct_star_mulVec_unitary hU_unit]
            rw [hstar_rew]
            have hdiff : (⟨l, by omega⟩ : Fin p) - ⟨idx - 1, by omega⟩ =
                ⟨l + 1, by omega⟩ - ⟨k + i.val, by omega⟩ := by
              have h1 : (⟨l + 1, by omega⟩ : Fin p) = (1 : Fin p) + ⟨l, by omega⟩ := by
                apply Fin.ext
                change l + 1 = (1 % p + l) % p
                rw [Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt (by omega), add_comm]
              have h2 : (⟨k + i.val, by omega⟩ : Fin p) =
                  (1 : Fin p) + ⟨idx - 1, by omega⟩ := by
                apply Fin.ext
                change k + i.val = (1 % p + (idx - 1)) % p
                rw [Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt (by omega)]
                dsimp only [idx]; omega
              rw [h1, h2, add_sub_add_left_eq_sub]
            exact hinner _ _ _ _ hdiff
          have hWh_linv : Wᴴ⁻¹ * Wᴴ = 1 := Matrix.nonsing_inv_mul Wᴴ hWh_unit
          calc
            U *ᵥ c ⟨l, by omega⟩ = (Wᴴ⁻¹ * Wᴴ) *ᵥ (U *ᵥ c ⟨l, by omega⟩) := by
              rw [hWh_linv, Matrix.one_mulVec]
            _ = Wᴴ⁻¹ *ᵥ (Wᴴ *ᵥ (U *ᵥ c ⟨l, by omega⟩)) := (Matrix.mulVec_mulVec _ _ _).symm
            _ = Wᴴ⁻¹ *ᵥ (Wᴴ *ᵥ c ⟨l + 1, by omega⟩) := congrArg (Wᴴ⁻¹ *ᵥ ·) hW_eq
            _ = (Wᴴ⁻¹ * Wᴴ) *ᵥ c ⟨l + 1, by omega⟩ := Matrix.mulVec_mulVec _ _ _
            _ = c ⟨l + 1, by omega⟩ := by rw [hWh_linv, Matrix.one_mulVec]
    have horb_nat : ∀ k : ℕ, (hk : k < p) → (U ^ k) *ᵥ c ⟨0, hp.pos⟩ = c ⟨k, hk⟩ := fun k ↦ by
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [pow_succ', ← Matrix.mulVec_mulVec, ih (by omega)]
        exact hstep k (by omega)
    have horb : ∀ j : Fin p, (U ^ j.val) *ᵥ c ⟨0, hp.pos⟩ = c j := fun j ↦ by
      simpa using horb_nat j.val j.isLt
    have hU_last : U *ᵥ c ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ = c ⟨0, hp.pos⟩ := by
      have hqp : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      let e : Fin (p - 1 + 1) ≃ Fin p := (Fin.castOrderIso hqp).toEquiv
      have hcast : ∑ j : Fin p, c j =
          (∑ j : Fin (p - 1), c ⟨j.val, by omega⟩) +
            c ⟨p - 1, Nat.sub_lt hp.pos Nat.one_pos⟩ := by
        rw [← e.sum_comp c, Fin.sum_univ_castSucc]; rfl
      have hsucc : ∑ j : Fin p, c j =
          c ⟨0, hp.pos⟩ + ∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ := by
        rw [← e.sum_comp c, Fin.sum_univ_succ]; rfl
      have hUsum : U *ᵥ (∑ j : Fin p, c j) = 0 := by rw [hsum, Matrix.mulVec_zero]
      rw [hcast, Matrix.mulVec_add] at hUsum
      have hmap : U *ᵥ (∑ j : Fin (p - 1), c ⟨j.val, by omega⟩) =
          ∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ := by
        have hlin := map_sum (Matrix.mulVecLin U)
          (fun j : Fin (p - 1) ↦ c ⟨j.val, by omega⟩) Finset.univ
        change U *ᵥ (∑ j : Fin (p - 1), c ⟨j.val, by omega⟩) =
          ∑ j : Fin (p - 1), U *ᵥ c ⟨j.val, by omega⟩ at hlin
        rw [hlin]
        exact Finset.sum_congr rfl fun j _ ↦ hstep j.val j.isLt
      rw [hmap] at hUsum
      have hzero : c ⟨0, hp.pos⟩ + ∑ j : Fin (p - 1), c ⟨j.val + 1, by omega⟩ = 0 := by
        rw [← hsucc, hsum]
      rw [← hUsum, add_comm] at hzero
      exact add_left_cancel hzero.symm
    have hUp0 : (U ^ p) *ᵥ c ⟨0, hp.pos⟩ = c ⟨0, hp.pos⟩ := by
      have hqp : p - 1 + 1 = p := Nat.sub_add_cancel hp.pos
      have hpow_p : U ^ p = U * U ^ (p - 1) := by conv_lhs => rw [← hqp, pow_succ']
      rw [hpow_p, ← Matrix.mulVec_mulVec,
        horb_nat (p - 1) (Nat.sub_lt hp.pos Nat.one_pos), hU_last]
    have hUp : U ^ p = 1 := by
      have hmul : (U ^ p) * M₁ = 1 * M₁ := by
        rw [mul_orbitWindowMatrix_eq_iff]
        intro j
        have hj_lt : j.val < m := j.isLt
        have h0 : (⟨0 + j.val, by have := hp.pos; omega⟩ : Fin p) =
            ⟨j.val, by have := hp.pos; omega⟩ := Fin.ext (Nat.zero_add _)
        rw [h0, ← horb_nat j.val (by have := hp.pos; omega), Matrix.mulVec_mulVec, ← pow_add,
          add_comm p j.val, pow_add, ← Matrix.mulVec_mulVec, hUp0,
          horb_nat j.val (by have := hp.pos; omega), Matrix.one_mul]
        ext r; simp [M₁, Matrix.col_apply]
      have h1 := congrArg (· * M₁⁻¹) hmul
      simpa [mul_assoc, hM₁_rinv] using h1
    have hcyc : Polynomial.aeval U (Polynomial.cyclotomic p ℂ) = 0 := by
      let S := Polynomial.aeval U (Polynomial.cyclotomic p ℂ)
      have hS_eq : S = ∑ i : Fin p, U ^ i.val := aeval_cyclotomic_prime_eq_sum hp U
      have hS0 : S *ᵥ c ⟨0, hp.pos⟩ = 0 := by
        rw [hS_eq, sum_fun_mulVec_eq]
        exact (Finset.sum_congr rfl fun j _ ↦ horb j).trans hsum
      have hmul : S * M₁ = 0 * M₁ := by
        rw [mul_orbitWindowMatrix_eq_iff]
        intro j
        have hj_lt : j.val < m := j.isLt
        have h0 : (⟨0 + j.val, by have := hp.pos; omega⟩ : Fin p) =
            ⟨j.val, by have := hp.pos; omega⟩ := Fin.ext (Nat.zero_add _)
        have hcomm : S * U ^ j.val = U ^ j.val * S := by
          rw [hS_eq, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← pow_add, ← pow_add, add_comm]
        rw [h0, ← horb_nat j.val (by have := hp.pos; omega), Matrix.mulVec_mulVec, hcomm,
          ← Matrix.mulVec_mulVec, hS0, Matrix.mulVec_zero, Matrix.zero_mul]
        ext r; simp [Matrix.col_apply]
      have h1 := congrArg (· * M₁⁻¹) hmul
      simpa [mul_assoc, hM₁_rinv] using h1
    exact ⟨U, hU_unit, horb, hUp, hcyc⟩

/-- **Lemma 3.2 (`\label{lem:orbit}`)** characterizing `IsFlatOrbit`: for prime `p`, `m ≤ p - 1`,
and `c_0, ..., c_{m-1}` linearly independent, `c` is a `(p, t)`-flat orbit iff its entries lie in
`μ_t` and `c` is the orbit of `c_0` under a unitary `U` with `U ^ p = 1` and `Φ_p(U) = 0`. -/
theorem isFlatOrbit_iff_exists_unitary {p t m : ℕ} (hp : p.Prime) (hm : m ≤ p - 1)
    {c : Fin p → Fin m → ℂ}
    (hli : LinearIndependent ℂ (fun j : Fin m ↦ c ⟨j.val, by have := hp.pos; omega⟩)) :
    IsFlatOrbit p t m c ↔
      (∀ j r, (c j r) ^ t = 1) ∧
      ∃ U : Matrix (Fin m) (Fin m) ℂ,
        U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
        (∀ j : Fin p, (U ^ j.val) *ᵥ c ⟨0, hp.pos⟩ = c j) ∧
        U ^ p = 1 ∧ Polynomial.aeval U (Polynomial.cyclotomic p ℂ) = 0 := by
  rw [isFlatOrbit_iff, and_congr_right_iff]
  intro _
  exact (exists_unitary_cyclotomic_orbit_iff hp hm hli).symm

/-- **Lemma 3.2 (`\label{lem:orbit}`)** when `c_j ∈ μ_t^m` is given in advance. -/
theorem isFlatOrbit_iff_exists_unitary_of_pow_eq_one {p t m : ℕ} (hp : p.Prime) (hm : m ≤ p - 1)
    {c : Fin p → Fin m → ℂ} (hc : ∀ j r, (c j r) ^ t = 1)
    (hli : LinearIndependent ℂ (fun j : Fin m ↦ c ⟨j.val, by have := hp.pos; omega⟩)) :
    IsFlatOrbit p t m c ↔
      ∃ U : Matrix (Fin m) (Fin m) ℂ,
        U ∈ Matrix.unitaryGroup (Fin m) ℂ ∧
        (∀ j : Fin p, (U ^ j.val) *ᵥ c ⟨0, hp.pos⟩ = c j) ∧
        U ^ p = 1 ∧ Polynomial.aeval U (Polynomial.cyclotomic p ℂ) = 0 := by
  rw [isFlatOrbit_iff_exists_unitary hp hm hli]
  exact and_iff_right hc

end OrbitCharacterization

section OrbitNondegeneracy

private lemma aeval_mapMatrix_algebraMap {m : ℕ} {K : Type*} [Field K] [Algebra K ℂ]
    (A : Matrix (Fin m) (Fin m) K) (P : K[X]) :
    (Polynomial.aeval A P).map (algebraMap K ℂ) =
      Polynomial.aeval (A.map (algebraMap K ℂ)) (P.map (algebraMap K ℂ)) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, Polynomial.map_add, map_add]
    change (RingHom.mapMatrix (algebraMap K ℂ))
        (Polynomial.aeval A p + Polynomial.aeval A q) = _
    rw [map_add]
    exact congrArg₂ (· + ·) hp hq
  | monomial n a =>
    have hpow : (A ^ n).map (algebraMap K ℂ) = (A.map (algebraMap K ℂ)) ^ n := by
      simpa using (RingHom.mapMatrix (algebraMap K ℂ)).map_pow A n
    rw [Polynomial.aeval_monomial, Polynomial.map_monomial, Polynomial.aeval_monomial]
    ext r s
    simp [Algebra.algebraMap_eq_smul_one, ← hpow, mul_smul]

/-- **Lemma 3.4 (`\label{lem:nondegenerate}`)**: for prime `p`, `0 < t` with `p ∤ t`, and any
`(p, t)`-amiable pair `(U, Z)` of size `p - 1`, the first `p - 1` vectors `U ^ j *ᵥ c` of the
orbit of any column `c` of `Z` are linearly independent over `ℂ`. -/
theorem IsAmiablePair.linearIndependent_orbit_colVec {p t : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hpt : ¬ p ∣ t) {U Z : Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ} (hpair : IsAmiablePair p t U Z)
    (s : Fin (p - 1)) :
    LinearIndependent ℂ (fun j : Fin (p - 1) ↦ (U ^ j.val) *ᵥ colVec Z s) := by
  have hm : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  set ζt : ℂ := ((zetaRoot t ht : ℂˣ) : ℂ)
  have hζt : IsPrimitiveRoot ζt t := isPrimitiveRoot_zetaRoot t ht
  set K := IntermediateField.adjoin ℚ ({ζt} : Set ℂ)
  have hU_mem : ∀ r s' : Fin (p - 1), U r s' ∈ K :=
    fun r s' ↦ hpair.U_entry_mem_adjoin_rat hp.pos ht hm hζt r s'
  let U_K : Matrix (Fin (p - 1)) (Fin (p - 1)) K := fun r s' ↦ ⟨U r s', hU_mem r s'⟩
  have hU_map : U_K.map (algebraMap K ℂ) = U := by ext r s'; rfl
  let _ : NeZero t := ⟨ht.ne'⟩
  have hc_mem : ∀ r : Fin (p - 1), colVec Z s r ∈ K := fun r ↦ by
    have hpow : (Z r s) ^ t = 1 := by
      simpa using hpair.isFlatPair.pow_mul_entry_pow_eq_one hp.pos r s
    obtain ⟨k, _, hk⟩ := hζt.eq_pow_of_pow_eq_one hpow
    rw [colVec_apply, ← hk]
    exact pow_mem (IntermediateField.mem_adjoin_simple_self ℚ ζt) k
  let c_K : Fin (p - 1) → K := fun r ↦ ⟨colVec Z s r, hc_mem r⟩
  have hcyc_K : Polynomial.aeval U_K (Polynomial.cyclotomic p K) = 0 := by
    have hmap : (Polynomial.aeval U_K (Polynomial.cyclotomic p K)).map (algebraMap K ℂ) = 0 := by
      rw [aeval_mapMatrix_algebraMap, hU_map, Polynomial.map_cyclotomic]
      exact hpair.isFlatPair.aeval_cyclotomic
    ext r s'
    exact congrFun (congrFun hmap r) s'
  let M₁_K : Matrix (Fin (p - 1)) (Fin (p - 1)) K :=
    fun r j ↦ ((U_K ^ j.val) *ᵥ c_K) r
  have hM₁_map : M₁_K.map (algebraMap K ℂ) =
      Matrix.of fun r j ↦ ((U ^ j.val) *ᵥ colVec Z s) r := by
    ext r j
    have hpow : (U_K ^ j.val).map (algebraMap K ℂ) = U ^ j.val := by
      simpa [hU_map] using (RingHom.mapMatrix (algebraMap K ℂ)).map_pow U_K j.val
    change algebraMap K ℂ (∑ l, (U_K ^ j.val) r l * c_K l) = ∑ l, (U ^ j.val) r l * colVec Z s l
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, ← hpow]
    rfl
  have hli_K : LinearIndependent K M₁_K.col := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    let Q : K[X] := ∑ j : Fin (p - 1), Polynomial.C (a j) * Polynomial.X ^ j.val
    have haeval_Q : (Polynomial.aeval U_K Q) *ᵥ c_K = 0 := by
      have hlin : (Polynomial.aeval U_K Q) *ᵥ c_K =
          ∑ j : Fin (p - 1), a j • ((U_K ^ j.val) *ᵥ c_K) := by
        simp only [Q, map_sum, map_mul, Polynomial.aeval_C, map_pow, Polynomial.aeval_X,
          Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        funext r
        simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
          Finset.sum_apply, Pi.smul_apply, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun l _ ↦ mul_assoc _ _ _
      rw [hlin]
      exact ha
    have hQ_zero : Q = 0 := by
      by_contra hQ_ne
      have hdeg_le : Q.natDegree ≤ p - 2 :=
        Polynomial.natDegree_sum_le_of_forall_le Finset.univ _ fun j _ ↦
          (Polynomial.natDegree_C_mul_X_pow_le (a j) j.val).trans (Nat.le_pred_of_lt j.isLt)
      have hcyc_deg : (Polynomial.cyclotomic p K).natDegree = p - 1 := by
        rw [Polynomial.natDegree_cyclotomic, Nat.totient_prime hp]
      have hndvd : ¬ Polynomial.cyclotomic p K ∣ Q := fun hdvd ↦ by
        have hle := Polynomial.natDegree_le_of_dvd hdvd hQ_ne
        omega
      obtain ⟨A, B, hAB⟩ :=
        (irreducible_cyclotomic_adjoin_of_prime_not_dvd hp ht hpt hζt).coprime_iff_not_dvd.mpr
          hndvd
      have haeval_one := congrArg (Polynomial.aeval U_K) hAB
      rw [map_add, map_mul, map_mul, hcyc_K, mul_zero, zero_add, map_one] at haeval_one
      have hc0 : c_K = 0 := by
        calc
          c_K = (1 : Matrix (Fin (p - 1)) (Fin (p - 1)) K) *ᵥ c_K := (Matrix.one_mulVec c_K).symm
          _ = (Polynomial.aeval U_K B * Polynomial.aeval U_K Q) *ᵥ c_K := by rw [← haeval_one]
          _ = Polynomial.aeval U_K B *ᵥ (Polynomial.aeval U_K Q *ᵥ c_K) :=
            (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [haeval_Q, Matrix.mulVec_zero]
      have hr0 : colVec Z s ⟨0, hm⟩ = 0 := by
        change algebraMap K ℂ (c_K ⟨0, hm⟩) = 0
        rw [hc0, Pi.zero_apply, map_zero]
      have hpow0 : (colVec Z s ⟨0, hm⟩) ^ t = 1 := by
        simpa using hpair.isFlatPair.pow_mul_entry_pow_eq_one hp.pos ⟨0, hm⟩ s
      rw [hr0, zero_pow ht.ne'] at hpow0
      exact zero_ne_one hpow0
    intro j
    have hcoeff : Q.coeff j.val = a j := by
      dsimp only [Q]
      rw [← Polynomial.lcoeff_apply, map_sum, Finset.sum_eq_single j]
      · simp [Polynomial.lcoeff_apply]
      · intro i _ hij
        rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · exact absurd (Fin.ext h.symm) hij
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ j) hmem
    rw [← hcoeff, hQ_zero, Polynomial.coeff_zero]
  have hdet_K : M₁_K.det ≠ 0 := fun h0 ↦ by
    obtain ⟨v, hv_ne, hv_mul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0
    have hsum : ∑ j : Fin (p - 1), v j • M₁_K.col j = 0 := by
      funext r
      have hr := congrFun hv_mul r
      rw [Matrix.mulVec, dotProduct] at hr
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply, mul_comm] using hr
    exact hv_ne (funext ((Fintype.linearIndependent_iff.mp hli_K) v hsum))
  have hdet_C : (M₁_K.map (algebraMap K ℂ)).det ≠ 0 := by
    change Matrix.det ((RingHom.mapMatrix (algebraMap K ℂ)) M₁_K) ≠ 0
    rw [← RingHom.map_det]
    exact (map_ne_zero (algebraMap K ℂ)).mpr hdet_K
  have hli_C := Matrix.linearIndependent_cols_of_det_ne_zero hdet_C
  have hcol : (M₁_K.map (algebraMap K ℂ)).col =
      fun j : Fin (p - 1) ↦ (U ^ j.val) *ᵥ colVec Z s := by
    ext j r
    rw [Matrix.col_apply, hM₁_map]
    rfl
  rwa [← hcol]

/-- Explicit reconstruction `U = orbitSolveMatrix ...` for any `(p, t)`-amiable pair `(U, Z)`
of size `p - 1` with `p` prime, `0 < t`, and `p ∤ t`. -/
theorem IsAmiablePair.eq_orbitSolveMatrix_colVec {p t : ℕ} (hp : p.Prime) (ht : 0 < t)
    (hpt : ¬ p ∣ t) {U Z : Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ} (hpair : IsAmiablePair p t U Z)
    (s : Fin (p - 1)) :
    U = orbitSolveMatrix hp le_rfl (fun j : Fin p ↦ (U ^ j.val) *ᵥ colVec Z s) := by
  refine eq_orbitSolveMatrix_of_orbit_fin hp le_rfl ?_ (fun _ ↦ by simp)
  simpa using hpair.linearIndependent_orbit_colVec hp ht hpt s

end OrbitNondegeneracy

section StageOneNormalizationAndCount

/-- Diagonal monomial matrix `diag(star (c 0))` normalizing the initial vector `c 0` of an orbit
to the all-ones vector. -/
def normalizeOrbitDiag {p m : ℕ} (hp : 0 < p) (c : Fin p → Fin m → ℂ) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.diagonal (fun r ↦ star (c ⟨0, hp⟩ r))

lemma normalizeOrbitDiag_def {p m : ℕ} (hp : 0 < p) (c : Fin p → Fin m → ℂ) :
    normalizeOrbitDiag hp c = Matrix.diagonal (fun r ↦ star (c ⟨0, hp⟩ r)) := (rfl)

@[simp, grind =]
theorem normalizeOrbitDiag_apply {p m : ℕ} (hp : 0 < p) (c : Fin p → Fin m → ℂ)
    (r s : Fin m) :
    normalizeOrbitDiag hp c r s = if r = s then star (c ⟨0, hp⟩ r) else 0 :=
  Matrix.diagonal_apply _ r s

/-- `normalizeOrbitDiag hp c` is monomial over `μ_t` when `c 0` has entries in `μ_t`. -/
theorem isRootMonomial_normalizeOrbitDiag {p t m : ℕ} (hp : 0 < p) {c : Fin p → Fin m → ℂ}
    (hc : ∀ r, (c ⟨0, hp⟩ r) ^ t = 1) :
    IsRootMonomial t (normalizeOrbitDiag hp c) :=
  IsRootMonomial.diagonal fun r ↦ by rw [← star_pow, hc r, star_one]

/-- `normalizeOrbitDiag hp c` maps `c 0` to the all-ones vector `fun _ ↦ 1` when `c 0 ∈ μ_t^m`. -/
theorem normalizeOrbitDiag_mulVec_zero {p t m : ℕ} (hp : 0 < p) (ht : 0 < t)
    {c : Fin p → Fin m → ℂ} (hc : ∀ r, (c ⟨0, hp⟩ r) ^ t = 1) :
    normalizeOrbitDiag hp c *ᵥ c ⟨0, hp⟩ = fun _ ↦ 1 := by
  ext r
  rw [normalizeOrbitDiag_def, Matrix.mulVec_diagonal]
  have hnorm : ‖c ⟨0, hp⟩ r‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hc r) ht.ne'
  rw [Complex.star_def, Complex.conj_mul', hnorm]
  norm_num

/-- Left multiplication by a matrix `P` monomial over `μ_t` (`t > 0`) preserves `IsFlatOrbit`. -/
theorem isFlatOrbit_map_mulVec_of_isRootMonomial {p t m : ℕ} (ht : 0 < t)
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P) {c : Fin p → Fin m → ℂ}
    (hc : IsFlatOrbit p t m c) :
    IsFlatOrbit p t m (fun j ↦ P *ᵥ c j) := by
  rcases isFlatOrbit_iff.mp hc with ⟨hc_pow, hc_inner, hc_sum⟩
  refine isFlatOrbit_iff.mpr ⟨?_, ?_, ?_⟩
  · intro j r
    rcases isRootMonomial_iff.mp hP with ⟨σ, w, hw, hP_entry⟩
    have hsingle : ∀ l : Fin m, l ≠ σ⁻¹ r → P r l * c j l = 0 := fun l hl ↦ by
      have hne : σ l ≠ r := fun h ↦ hl (by rw [← h]; exact (σ.symm_apply_apply l).symm)
      simp [hP_entry r l, hne]
    have happ : σ (σ⁻¹ r) = r := by rw [Equiv.Perm.inv_def, σ.apply_symm_apply]
    rw [Matrix.mulVec, dotProduct, Fintype.sum_eq_single (σ⁻¹ r) hsingle, hP_entry r (σ⁻¹ r),
      ite_eq_left_iff.mpr (fun hne ↦ (hne happ).elim), mul_pow, hw r, hc_pow j (σ⁻¹ r), one_mul]
  · intro i₁ j₁ i₂ j₂ hdiff
    have hPu := hP.mem_unitaryGroup ht
    rw [dotProduct_star_mulVec_unitary hPu, dotProduct_star_mulVec_unitary hPu]
    exact hc_inner i₁ j₁ i₂ j₂ hdiff
  · have hlin := map_sum (Matrix.mulVecLin P) c Finset.univ
    change P *ᵥ (∑ j : Fin p, c j) = ∑ j : Fin p, P *ᵥ c j at hlin
    rw [← hlin, hc_sum, Matrix.mulVec_zero]

/-- Left multiplication by a matrix `P` monomial over `μ_t` (`t > 0`) preserves `LinearIndependent`
over `ℂ`. -/
theorem linearIndependent_map_mulVec_of_isRootMonomial {ι t m : ℕ} (ht : 0 < t)
    {P : Matrix (Fin m) (Fin m) ℂ} (hP : IsRootMonomial t P) {v : Fin ι → Fin m → ℂ}
    (hv : LinearIndependent ℂ v) :
    LinearIndependent ℂ (fun j ↦ P *ᵥ v j) := by
  have hPsP : Pᴴ * P = 1 := Matrix.mem_unitaryGroup_iff'.mp (hP.mem_unitaryGroup ht)
  have hPPs : P * Pᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp (hP.mem_unitaryGroup ht)
  let e : (Fin m → ℂ) ≃ₗ[ℂ] (Fin m → ℂ) :=
    { toFun := fun x ↦ P *ᵥ x
      map_add' := Matrix.mulVec_add P
      map_smul' := Matrix.mulVec_smul P
      invFun := fun y ↦ Pᴴ *ᵥ y
      left_inv := fun x ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hPsP, Matrix.one_mulVec]
      right_inv := fun y ↦ by dsimp only; rw [Matrix.mulVec_mulVec, hPPs, Matrix.one_mulVec] }
  exact hv.map' e.toLinearMap e.ker

/-- Every permutation matrix fixes the all-ones column vector. -/
theorem permMatrix_mulVec_ones {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    σ.permMatrix ℂ *ᵥ (fun _ : Fin m ↦ (1 : ℂ)) = fun _ ↦ 1 := by
  rw [Matrix.permMatrix_mulVec]
  rfl

/-- Any vector `v ∈ μ_t^m` (`t > 0`) can be permuted so that its exponents relative to `zetaRoot t`
are non-decreasing (`Fin m →o Fin t`). -/
theorem exists_perm_monotone_exponents {t m : ℕ} (ht : 0 < t) {v : Fin m → ℂ}
    (hv : ∀ r, (v r) ^ t = 1) :
    ∃ (σ : Equiv.Perm (Fin m)) (e : Fin m →o Fin t),
      ∀ r, (σ.permMatrix ℂ *ᵥ v) r = (((zetaRoot t ht : ℂˣ) : ℂ)) ^ (e r).val := by
  let _ : NeZero t := ⟨ht.ne'⟩
  have hζ := isPrimitiveRoot_zetaRoot t ht
  choose exp hexp_lt hexp_eq using fun r ↦ hζ.eq_pow_of_pow_eq_one (hv r)
  let expFin : Fin m → Fin t := fun r ↦ ⟨exp r, hexp_lt r⟩
  let σ : Equiv.Perm (Fin m) := Tuple.sort expFin
  refine ⟨σ, ⟨expFin ∘ σ, Tuple.monotone_sort expFin⟩, fun r ↦ ?_⟩
  rw [Matrix.permMatrix_mulVec, Function.comp_apply]
  exact (hexp_eq (σ r)).symm

private lemma strictMono_fin_add_le {m n : ℕ} (f : Fin m ↪o Fin n) :
    ∀ d : ℕ, ∀ (i : Fin m) (hi : i.val + d < m),
      (f i).val + d ≤ (f ⟨i.val + d, hi⟩).val := by
  intro d
  induction d with
  | zero => intro i _; rfl
  | succ d ih =>
    intro i hi
    have hi' : i.val + d < m := by omega
    have hfin : (⟨i.val + d + 1, hi⟩ : Fin m) = ⟨i.val + (d + 1), hi⟩ :=
      Fin.ext (Nat.add_assoc _ _ _)
    have hlt : (f ⟨i.val + d, hi'⟩).val < (f ⟨i.val + d + 1, hi⟩).val :=
      f.strictMono (Fin.mk_lt_mk.mpr (by omega))
    have hle := ih i hi'
    rw [← hfin]
    omega

private noncomputable def orderHomEquivPowersetCard {m t : ℕ} (ht : 0 < t) :
    (Fin m →o Fin t) ≃ {S : Finset (Fin (m + t - 1)) // S.card = m} where
  toFun f := by
    let g : Fin m → Fin (m + t - 1) :=
      fun i ↦ ⟨(f i).val + i.val, by have := (f i).isLt; have := i.isLt; omega⟩
    have hg_strict : StrictMono g := fun i j hij ↦ by
      have hle : f i ≤ f j := f.monotone hij.le
      exact Fin.mk_lt_mk.mpr (by have : (f i).val ≤ (f j).val := hle; omega)
    refine ⟨Finset.univ.image g, ?_⟩
    rw [Finset.card_image_of_injective _ hg_strict.injective, Finset.card_fin]
  invFun S := by
    let e := S.1.orderEmbOfFin S.2
    refine ⟨fun k ↦ ⟨(e k).val - k.val, ?_⟩, fun i j hij ↦ ?_⟩
    · have hle := strictMono_fin_add_le e (m - 1 - k.val) k (by have := k.isLt; omega)
      have hlast : (e ⟨k.val + (m - 1 - k.val), by have := k.isLt; omega⟩).val < m + t - 1 :=
        (e _).isLt
      have hk0_fin : (⟨(⟨0, by omega⟩ : Fin m).val + k.val, by dsimp; omega⟩ : Fin m) = k :=
        Fin.ext (Nat.zero_add _)
      have hk0 := strictMono_fin_add_le e k.val ⟨0, by omega⟩ (by dsimp; omega)
      rw [hk0_fin] at hk0
      omega
    · have hle := strictMono_fin_add_le e (j.val - i.val) i (by have := j.isLt; omega)
      have hij_val : i.val ≤ j.val := hij
      have hji : (⟨i.val + (j.val - i.val), by have := j.isLt; omega⟩ : Fin m) = j :=
        Fin.ext (by dsimp; omega)
      rw [hji] at hle
      change (e i).val - i.val ≤ (e j).val - j.val
      omega
  left_inv f := by
    ext k
    dsimp only
    let g : Fin m → Fin (m + t - 1) :=
      fun i ↦ ⟨(f i).val + i.val, by have := (f i).isLt; have := i.isLt; omega⟩
    have hg_strict : StrictMono g := fun i j hij ↦ by
      have hle : f i ≤ f j := f.monotone hij.le
      exact Fin.mk_lt_mk.mpr (by have : (f i).val ≤ (f j).val := hle; omega)
    have hcard : (Finset.univ.image g).card = m := by
      rw [Finset.card_image_of_injective _ hg_strict.injective, Finset.card_fin]
    have heq := Finset.orderEmbOfFin_unique hcard
      (fun x ↦ Finset.mem_image_of_mem g (Finset.mem_univ x)) hg_strict
    have hk := congrArg (fun φ : Fin m → Fin (m + t - 1) ↦ (φ k).val) heq
    dsimp only [g] at hk
    change ((Finset.univ.image g).orderEmbOfFin hcard k).val - k.val = (f k).val
    rw [← hk]
    omega
  right_inv S := by
    apply Subtype.ext
    dsimp only
    let e := S.1.orderEmbOfFin S.2
    have he_ge : ∀ k : Fin m, k.val ≤ (e k).val := fun k ↦ by
      have hk0_fin : (⟨(⟨0, k.pos⟩ : Fin m).val + k.val, by dsimp; omega⟩ : Fin m) = k :=
        Fin.ext (Nat.zero_add _)
      have hk0 := strictMono_fin_add_le e k.val ⟨0, k.pos⟩ (by dsimp; omega)
      rw [hk0_fin] at hk0
      omega
    refine (Finset.image_congr fun i _ ↦
      Fin.ext (Nat.sub_add_cancel (he_ge i))).trans (Finset.image_orderEmbOfFin_univ S.1 S.2)

/-- Exact stars-and-bars count: `Fintype.card (Fin m →o Fin t) = (m + t - 1).choose m` for
`0 < t`. -/
theorem card_orderHom_fin {m t : ℕ} (ht : 0 < t) [Fintype (Fin m →o Fin t)] :
    Fintype.card (Fin m →o Fin t) = (m + t - 1).choose m := by
  classical
  rw [Fintype.card_congr (orderHomEquivPowersetCard ht),
    Fintype.card_of_subtype (Finset.univ.powersetCard m) (by simp),
    Finset.card_powersetCard, Finset.card_fin]

/-- Exact `Nat.card` form of `card_orderHom_fin`. -/
theorem natCard_orderHom_fin {m t : ℕ} (ht : 0 < t) :
    Nat.card (Fin m →o Fin t) = (m + t - 1).choose m := by
  let _ : Finite (Fin m →o Fin t) :=
    Finite.of_injective (fun f : Fin m →o Fin t ↦ (f : Fin m → Fin t)) DFunLike.coe_injective
  let _ : Fintype (Fin m →o Fin t) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, card_orderHom_fin ht]

/-- At `(m, t) = (6, 6)`, there are `Nat.choose 11 5` non-decreasing exponent sequences
`Fin 6 →o Fin 6`. -/
theorem card_orderHom_six_six :
    let _ : Fintype (Fin 6 →o Fin 6) := @Fintype.ofFinite _
      (Finite.of_injective (fun f : Fin 6 →o Fin 6 ↦ ⇑f) DFunLike.coe_injective)
    Fintype.card (Fin 6 →o Fin 6) = Nat.choose 11 5 := by
  intro _
  rw [card_orderHom_fin (by decide : 0 < 6)]
  exact Nat.choose_symm (by decide : 6 ≤ 11)

/-- Explicit value `Nat.choose 11 5 = 462`. -/
theorem choose_eleven_five : Nat.choose 11 5 = 462 := by decide

/-- Explicit Stage 1 candidate count `Fintype.card (Fin 6 →o Fin 6) = 462`. -/
theorem card_orderHom_six_six_eq :
    let _ : Fintype (Fin 6 →o Fin 6) := @Fintype.ofFinite _
      (Finite.of_injective (fun f : Fin 6 →o Fin 6 ↦ ⇑f) DFunLike.coe_injective)
    Fintype.card (Fin 6 →o Fin 6) = 462 :=
  card_orderHom_six_six.trans choose_eleven_five

/-- General Stage 1 candidate bound count $\binom{p + t - 2}{p - 1}$ for `p, t > 0`. -/
theorem card_orderHom_pred_eq {p t : ℕ} (hp : 0 < p) (ht : 0 < t)
    [Fintype (Fin (p - 1) →o Fin t)] :
    Fintype.card (Fin (p - 1) →o Fin t) = (p + t - 2).choose (p - 1) := by
  have hsum : p - 1 + t - 1 = p + t - 2 := by omega
  simpa [hsum] using card_orderHom_fin (m := p - 1) ht

/-- Conjugate symmetry of Hermitian dot products: `star (u⋆ ⬝ᵥ v) = v⋆ ⬝ᵥ u`. -/
theorem star_dotProduct_star {m : ℕ} (u v : Fin m → ℂ) :
    star (dotProduct (star u) v) = dotProduct (star v) u := by
  simp only [dotProduct, star_sum, star_mul', Pi.star_apply, star_star]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Self dot product of any entrywise `t`-th root of unity vector (`t > 0`) equals `m`. -/
theorem dotProduct_star_self_of_pow_eq_one {t m : ℕ} (ht : 0 < t) {v : Fin m → ℂ}
    (hv : ∀ r, v r ^ t = 1) :
    dotProduct (star v) v = m := by
  have hterm : ∀ r : Fin m, (starRingEnd ℂ) (v r) * v r = 1 := fun r ↦ by
    have hnorm : ‖v r‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hv r) ht.ne'
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
    norm_num
  simp only [dotProduct, Pi.star_apply, Complex.star_def]
  rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
  simp

/-- Inner-product reflection `γ_{-r} = star γ_r` for a `(p, t)`-flat orbit. -/
theorem IsFlatOrbit.dotProduct_neg {p t m : ℕ} (hp : 0 < p) {c : Fin p → Fin m → ℂ}
    (hc : IsFlatOrbit p t m c) (r : Fin p) :
    dotProduct (star (c ⟨0, hp⟩)) (c (-r)) = star (dotProduct (star (c ⟨0, hp⟩)) (c r)) := by
  let _ : NeZero p := ⟨hp.ne'⟩
  have hzero : (⟨0, hp⟩ : Fin p) = 0 := Fin.ext rfl
  rw [hzero, star_dotProduct_star]
  exact hc.2.1 0 (-r) r 0 (by simp)

/-- At `p = 7`, every orbit inner product `⟨c_i, c_j⟩` equals either `m` (when `i = j`) or one
of `γ_1, γ_2, γ_3` or their complex conjugates. -/
theorem IsFlatOrbit.dotProduct_seven_cases {t m : ℕ} (ht : 0 < t) {c : Fin 7 → Fin m → ℂ}
    (hc : IsFlatOrbit 7 t m c) (i j : Fin 7) :
    dotProduct (star (c i)) (c j) = m ∨
      ∃ r : Fin 3,
        dotProduct (star (c i)) (c j) = dotProduct (star (c 0)) (c ⟨r.val + 1, by omega⟩) ∨
        dotProduct (star (c i)) (c j) =
          star (dotProduct (star (c 0)) (c ⟨r.val + 1, by omega⟩)) := by
  have heq : dotProduct (star (c i)) (c j) = dotProduct (star (c 0)) (c (j - i)) :=
    hc.2.1 i j 0 (j - i) (by simp)
  rw [heq]
  generalize j - i = d
  fin_cases d
  · left; exact dotProduct_star_self_of_pow_eq_one ht (hc.1 0)
  · right; exact ⟨0, Or.inl rfl⟩
  · right; exact ⟨1, Or.inl rfl⟩
  · right; exact ⟨2, Or.inl rfl⟩
  · right; refine ⟨2, Or.inr ?_⟩
    exact hc.dotProduct_neg (by decide : 0 < 7) ⟨3, by decide⟩
  · right; refine ⟨1, Or.inr ?_⟩
    exact hc.dotProduct_neg (by decide : 0 < 7) ⟨2, by decide⟩
  · right; refine ⟨0, Or.inr ?_⟩
    exact hc.dotProduct_neg (by decide : 0 < 7) ⟨1, by decide⟩

/-- The last vector `c_{p-1}` of any `(p, t)`-flat orbit (`p > 0`) is uniquely forced as
`-∑_{j < p - 1} c_j`. -/
theorem IsFlatOrbit.last_eq_neg_sum {p t m : ℕ} (hp : 0 < p) {c : Fin p → Fin m → ℂ}
    (hc : IsFlatOrbit p t m c) :
    c ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ = - ∑ j : Fin (p - 1), c ⟨j.val, by omega⟩ := by
  have hqp : p - 1 + 1 = p := Nat.sub_add_cancel hp
  let e : Fin (p - 1 + 1) ≃ Fin p := (Fin.castOrderIso hqp).toEquiv
  have hsum : ∑ j : Fin p, c j =
      (∑ j : Fin (p - 1), c ⟨j.val, by omega⟩) + c ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ := by
    rw [← e.sum_comp c, Fin.sum_univ_castSucc]
    rfl
  have hz : (∑ j : Fin (p - 1), c ⟨j.val, by omega⟩) +
      c ⟨p - 1, Nat.sub_lt hp Nat.one_pos⟩ = 0 := hsum.symm.trans hc.2.2
  exact eq_neg_of_add_eq_zero_right hz

/-- **Stage 1 normalization theorem (`\label{subsec:search}`)**: every `(p, t)`-amiable pair
`(U, Z)` of size `p - 1` (`p` prime, `0 < t`, `p ∤ t`) is monomially equivalent via a matrix `P`
monomial over `μ_t` to `(U', P * Z)` where the `s`-th column orbit `c` of `(U', P * Z)` is a
flat orbit with `c_0 = 1`, `c_1` having non-decreasing `ζ_t`-exponents, first `p - 1` vectors
linearly independent, `U' = orbitSolveMatrix hp le_rfl c`, and `(p - 1) • U'` integral over
`ℤ[ζ_t]`. -/
theorem IsAmiablePair.exists_normalized_flatOrbit_of_prime_sub_one {p t : ℕ} (hp : p.Prime)
    (ht : 0 < t) (hpt : ¬ p ∣ t) {U Z : Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ}
    (hpair : IsAmiablePair p t U Z) (s : Fin (p - 1)) :
    ∃ (P : Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ)
      (c : Fin p → Fin (p - 1) → ℂ) (e : Fin (p - 1) →o Fin t),
      IsRootMonomial t P ∧
      IsAmiablePair p t (P * U * P⁻¹) (P * Z) ∧
      IsFlatOrbit p t (p - 1) c ∧
      (∀ j : Fin p, c j = (((P * U * P⁻¹) ^ j.val) *ᵥ colVec (P * Z) s)) ∧
      c ⟨0, hp.pos⟩ = (fun _ ↦ 1) ∧
      (∀ r : Fin (p - 1),
        c ⟨1, hp.one_lt⟩ r = (((zetaRoot t ht : ℂˣ) : ℂ)) ^ (e r).val) ∧
      LinearIndependent ℂ (fun j : Fin (p - 1) ↦ c ⟨j.val, by have := hp.pos; omega⟩) ∧
      P * U * P⁻¹ = orbitSolveMatrix hp le_rfl c ∧
      ∀ r s' : Fin (p - 1),
        (((p - 1 : ℕ) : ℂ) • (P * U * P⁻¹)) r s' ∈
          Algebra.adjoin ℤ ({(((zetaRoot t ht : ℂˣ) : ℂ))} : Set ℂ) := by
  let cOrig : Fin p → Fin (p - 1) → ℂ := fun j ↦ (U ^ j.val) *ᵥ colVec Z s
  have hcOrig : IsFlatOrbit p t (p - 1) cOrig := hpair.isFlatOrbit_colVec hp s
  let D := normalizeOrbitDiag hp.pos cOrig
  have hD : IsRootMonomial t D := isRootMonomial_normalizeOrbitDiag hp.pos (hcOrig.1 ⟨0, hp.pos⟩)
  let cMid : Fin p → Fin (p - 1) → ℂ := fun j ↦ D *ᵥ cOrig j
  have hcMid : IsFlatOrbit p t (p - 1) cMid := isFlatOrbit_map_mulVec_of_isRootMonomial ht hD hcOrig
  obtain ⟨σ, e, he_eq⟩ := exists_perm_monotone_exponents ht (hcMid.1 ⟨1, hp.one_lt⟩)
  let P : Matrix (Fin (p - 1)) (Fin (p - 1)) ℂ := σ.permMatrix ℂ * D
  have hP : IsRootMonomial t P := (IsRootMonomial.permMatrix t σ).mul hD
  have hpair' : IsAmiablePair p t (P * U * P⁻¹) (P * Z) := by
    simpa [Matrix.mul_one] using hpair.conj_isRootMonomial ht hP IsRootMonomial.one
  let c : Fin p → Fin (p - 1) → ℂ := fun j ↦ ((P * U * P⁻¹) ^ j.val) *ᵥ colVec (P * Z) s
  have hPu : P ∈ Matrix.unitaryGroup (Fin (p - 1)) ℂ := hP.mem_unitaryGroup ht
  have hP_inv_mul : P⁻¹ * P = 1 := by
    rw [hP.inv_eq_conjTranspose ht]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hPu
  have hP_pow (j : ℕ) : (P * U * P⁻¹) ^ j * P = P * U ^ j := by
    induction j with
    | zero => simp
    | succ j ih =>
      calc
        (P * U * P⁻¹) ^ (j + 1) * P = (P * U * P⁻¹) ^ j * (P * U * P⁻¹) * P := by rw [pow_succ]
        _ = (P * U * P⁻¹) ^ j * P * U * (P⁻¹ * P) := by simp only [mul_assoc]
        _ = P * U ^ j * U * 1 := by rw [ih, hP_inv_mul]
        _ = P * U ^ (j + 1) := by rw [mul_one, mul_assoc, ← pow_succ]
  have hc_mul (j : Fin p) : c j = P *ᵥ cOrig j := by
    dsimp only [c, cOrig]
    rw [colVec_mul, Matrix.mulVec_mulVec, hP_pow j.val, ← Matrix.mulVec_mulVec]
  have hc_mid (j : Fin p) : c j = σ.permMatrix ℂ *ᵥ cMid j := by
    rw [hc_mul j]
    change (σ.permMatrix ℂ * D) *ᵥ cOrig j = σ.permMatrix ℂ *ᵥ (D *ᵥ cOrig j)
    exact (Matrix.mulVec_mulVec _ _ _).symm
  have hc0 : c ⟨0, hp.pos⟩ = fun _ ↦ 1 := by
    rw [hc_mid ⟨0, hp.pos⟩]
    dsimp only [cMid, D]
    rw [normalizeOrbitDiag_mulVec_zero hp.pos ht (hcOrig.1 ⟨0, hp.pos⟩), permMatrix_mulVec_ones]
  have hc1 : ∀ r : Fin (p - 1),
      c ⟨1, hp.one_lt⟩ r = (((zetaRoot t ht : ℂˣ) : ℂ)) ^ (e r).val := fun r ↦ by
    rw [hc_mid ⟨1, hp.one_lt⟩]
    exact he_eq r
  have hli := hpair'.linearIndependent_orbit_colVec hp ht hpt s
  have hsolve : P * U * P⁻¹ = orbitSolveMatrix hp le_rfl c :=
    hpair'.eq_orbitSolveMatrix_colVec hp ht hpt s
  have hint := fun r s' ↦ hpair'.smul_U_entry_mem_adjoin_zetaRoot hp.pos ht r s'
  exact ⟨P, c, e, hP, hpair', hpair'.isFlatOrbit_colVec hp s, fun _ ↦ rfl, hc0, hc1,
    by simpa [c] using hli, hsolve, hint⟩

end StageOneNormalizationAndCount

section StageTwoCliqueCharacterization

/-- For square matrices over `ℂ`, `Zᴴ * Z = m • 1` holds iff `Z * Zᴴ = m • 1`. -/
theorem conjTranspose_mul_eq_smul_one_iff_mul_conjTranspose {m : ℕ}
    (Z : Matrix (Fin m) (Fin m) ℂ) :
    Zᴴ * Z = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ↔
      Z * Zᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · exact ⟨fun _ ↦ Subsingleton.elim _ _, fun _ ↦ Subsingleton.elim _ _⟩
  · have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have hcomm : Z * ((m : ℂ)⁻¹ • Zᴴ) = 1 ↔ ((m : ℂ)⁻¹ • Zᴴ) * Z = 1 :=
      mul_eq_one_comm
    have h1 : Z * Zᴴ = (m : ℂ) • 1 ↔ Z * ((m : ℂ)⁻¹ • Zᴴ) = 1 := by
      constructor
      · intro h; rw [mul_smul_comm, h, smul_smul, inv_mul_cancel₀ hm0, one_smul]
      · intro h; rw [mul_smul_comm] at h
        have h' := congrArg ((m : ℂ) • ·) h
        rwa [smul_smul, mul_inv_cancel₀ hm0, one_smul] at h'
    have h2 : Zᴴ * Z = (m : ℂ) • 1 ↔ ((m : ℂ)⁻¹ • Zᴴ) * Z = 1 := by
      constructor
      · intro h; rw [smul_mul_assoc, h, smul_smul, inv_mul_cancel₀ hm0, one_smul]
      · intro h; rw [smul_mul_assoc] at h
        have h' := congrArg ((m : ℂ) • ·) h
        rwa [smul_smul, mul_inv_cancel₀ hm0, one_smul] at h'
    exact h2.trans (hcomm.symm.trans h1.symm)

/-- Column-orthogonality characterization of `Z * Zᴴ = m • 1`. -/
theorem mul_conjTranspose_eq_smul_one_iff_colVec {m : ℕ} (Z : Matrix (Fin m) (Fin m) ℂ) :
    Z * Zᴴ = (m : ℂ) • (1 : Matrix (Fin m) (Fin m) ℂ) ↔
      (∀ s : Fin m, dotProduct (star (colVec Z s)) (colVec Z s) = m) ∧
      Pairwise (fun r s : Fin m ↦ dotProduct (star (colVec Z r)) (colVec Z s) = 0) := by
  rw [← conjTranspose_mul_eq_smul_one_iff_mul_conjTranspose]
  have hent : ∀ r s : Fin m, (Zᴴ * Z) r s = dotProduct (star (colVec Z r)) (colVec Z s) := by
    intro r s; rfl
  constructor
  · intro h
    refine ⟨fun s ↦ ?_, fun r s hrs ↦ ?_⟩
    · have hs := congr($h s s); simpa [hent s s] using hs
    · have hrs' := congr($h r s); simpa [hent r s, hrs] using hrs'
  · rintro ⟨hdiag, horth⟩
    ext r s
    rw [hent r s, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp [hdiag r]
    · simp [hrs, horth hrs]

/-- Every `(p, t)`-flat orbit generator (`p > 0`, `t > 0`) has self dot product `m` and
Euclidean norm `√m`. -/
theorem IsFlatOrbitGenerator.norm_sq_and_norm_eq_sqrt {p t m : ℕ} (hp : 0 < p) (ht : 0 < t)
    {U : Matrix (Fin m) (Fin m) ℂ} {c : Fin m → ℂ} (hc : IsFlatOrbitGenerator p t m U c) :
    dotProduct (star c) c = m ∧
      ‖(EuclideanSpace.equiv (Fin m) ℂ).symm c‖ = Real.sqrt m := by
  have hpow : ∀ r, c r ^ t = 1 := fun r ↦ by
    simpa using (isFlatOrbit_iff.mp hc).1 ⟨0, hp⟩ r
  have hdot : dotProduct (star c) c = m := dotProduct_star_self_of_pow_eq_one ht hpow
  have hnorm_sq : ‖(EuclideanSpace.equiv (Fin m) ℂ).symm c‖ ^ 2 = (m : ℝ) := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ r : Fin m, ‖c r‖ ^ 2 = 1 := fun r ↦ by
      rw [Complex.norm_eq_one_of_pow_eq_one (hpow r) ht.ne', one_pow]
    change ∑ r : Fin m, ‖c r‖ ^ 2 = (m : ℝ)
    rw [Finset.sum_congr rfl fun r _ ↦ hterm r]
    simp
  have hnorm : ‖(EuclideanSpace.equiv (Fin m) ℂ).symm c‖ = Real.sqrt m := by
    rw [← Real.sqrt_sq (norm_nonneg _), hnorm_sq]
  exact ⟨hdot, hnorm⟩

/-- **Stage 2 column characterization (`\label{subsec:search}`)**: for `p` prime, `t > 0`, and a
fixed unitary matrix `U` with `Φ_p(U) = 0`, a matrix `Z` completes `(U, Z)` to a `(p, t)`-amiable
pair iff every column of `Z` is a `(p, t)`-flat orbit generator of `U` and the columns of `Z`
are pairwise orthogonal. -/
theorem isAmiablePair_iff_forall_isFlatOrbitGenerator_and_pairwise_orth {p t m : ℕ}
    (hp : p.Prime) (ht : 0 < t) {U Z : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hcyc : Polynomial.aeval U (Polynomial.cyclotomic p ℂ) = 0) :
    IsAmiablePair p t U Z ↔
      (∀ s : Fin m, IsFlatOrbitGenerator p t m U (colVec Z s)) ∧
      Pairwise (fun r s : Fin m ↦ dotProduct (star (colVec Z r)) (colVec Z s) = 0) := by
  constructor
  · intro hpair
    refine ⟨fun s ↦ hpair.isFlatOrbitGenerator_colVec hp s, ?_⟩
    exact ((mul_conjTranspose_eq_smul_one_iff_colVec Z).mp hpair.mul_conjTranspose_Z).2
  · rintro ⟨hgen, horth⟩
    refine isAmiablePair_iff.mpr ⟨isFlatPair_iff.mpr ⟨hU, hcyc, fun j hj r s ↦ ?_⟩, ?_⟩
    · have hpow := (isFlatOrbit_iff.mp (hgen s)).1 ⟨j, hj⟩ r
      have hent : (U ^ j * Z) r s = ((U ^ j) *ᵥ colVec Z s) r := by
        rw [← colVec_mul, colVec_apply]
      rw [hent]
      exact hpow
    · refine (mul_conjTranspose_eq_smul_one_iff_colVec Z).mpr ⟨fun s ↦ ?_, horth⟩
      exact ((hgen s).norm_sq_and_norm_eq_sqrt hp.pos ht).1

/-- For `m > 0`, the columns of `Z` in any `(p, t)`-amiable pair `(U, Z)` are pairwise distinct
(`colVec Z` is injective). -/
theorem IsAmiablePair.colVec_injective {p t m : ℕ} (hp : p.Prime) (ht : 0 < t) (hm : 0 < m)
    {U Z : Matrix (Fin m) (Fin m) ℂ} (hpair : IsAmiablePair p t U Z) :
    Function.Injective (colVec Z) := by
  intro r s heq
  by_contra hne
  have horth := ((mul_conjTranspose_eq_smul_one_iff_colVec Z).mp hpair.mul_conjTranspose_Z).2 hne
  dsimp only at horth
  have hnorm := ((hpair.isFlatOrbitGenerator_colVec hp r).norm_sq_and_norm_eq_sqrt hp.pos ht).1
  rw [← heq, hnorm] at horth
  exact (Nat.cast_ne_zero.mpr hm.ne') horth

/-- **Stage 2 clique characterization (`\label{subsec:search}`)**: for `p` prime, `m, t > 0`,
and a fixed unitary `U` with `Φ_p(U) = 0`, `U` extends to a `(p, t)`-amiable pair `(U, Z)` iff
there exists an `m`-clique `S` (a `Finset` of cardinality `m`) of pairwise orthogonal `(p, t)`-flat
orbit generators of `U` of Euclidean norm `√m`. -/
theorem exists_isAmiablePair_iff_exists_finset_flatOrbitGenerator {p t m : ℕ}
    (hp : p.Prime) (ht : 0 < t) (hm : 0 < m) {U : Matrix (Fin m) (Fin m) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin m) ℂ)
    (hcyc : Polynomial.aeval U (Polynomial.cyclotomic p ℂ) = 0) :
    (∃ Z : Matrix (Fin m) (Fin m) ℂ, IsAmiablePair p t U Z) ↔
      ∃ S : Finset (Fin m → ℂ), S.card = m ∧
        (∀ c ∈ S, IsFlatOrbitGenerator p t m U c ∧
          ‖(EuclideanSpace.equiv (Fin m) ℂ).symm c‖ = Real.sqrt m) ∧
        (S : Set (Fin m → ℂ)).Pairwise (fun u v ↦ dotProduct (star u) v = 0) := by
  constructor
  · rintro ⟨Z, hpair⟩
    refine ⟨Finset.univ.image (colVec Z), ?_, ?_, ?_⟩
    · rw [Finset.card_image_of_injective _ (hpair.colVec_injective hp ht hm), Finset.card_fin]
    · intro c hc
      rcases Finset.mem_image.mp hc with ⟨s, _, rfl⟩
      have hg := hpair.isFlatOrbitGenerator_colVec hp s
      exact ⟨hg, (hg.norm_sq_and_norm_eq_sqrt hp.pos ht).2⟩
    · intro u hu v hv huv
      rcases Finset.mem_image.mp hu with ⟨r, _, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨s, _, rfl⟩
      have hrs : r ≠ s := fun h ↦ huv (congrArg (colVec Z) h)
      exact ((mul_conjTranspose_eq_smul_one_iff_colVec Z).mp hpair.mul_conjTranspose_Z).2 hrs
  · rintro ⟨S, hcard, hmem, horth⟩
    let e : Fin m ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
    let Z : Matrix (Fin m) (Fin m) ℂ := Matrix.of fun r s ↦ (e s).1 r
    have hcol : ∀ s, colVec Z s = (e s).1 := fun _ ↦ rfl
    refine ⟨Z, (isAmiablePair_iff_forall_isFlatOrbitGenerator_and_pairwise_orth hp ht hU hcyc).mpr
      ⟨fun s ↦ (hmem (e s).1 (e s).2).1, fun r s hrs ↦ ?_⟩⟩
    dsimp only
    rw [hcol r, hcol s]
    exact horth (e r).2 (e s).2 (fun h ↦ hrs (e.injective (Subtype.ext h)))

end StageTwoCliqueCharacterization

section FiveSixNonexistence

private lemma zmod3_neg_one_pow_eq (k : ℕ) :
    ((-1 : ZMod 3) ^ k) = if decide (k % 2 = 0) then (1 : ZMod 3) else -1 := by
  rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simp [← two_mul, pow_mul]
  · have hmod : (2 * m + 1) % 2 = 1 := by omega
    simp [hmod, pow_add, pow_mul]

private lemma zmod3_sum_bool_vanish_flip_card (v : Fin 5 → Bool)
    (hv : (∑ j : Fin 5, if v j then (1 : ZMod 3) else -1) = 0) :
    (Finset.univ.filter (fun j : Fin 5 ↦ v j ≠ v (j + 1))).card = 2 := by
  revert v hv
  decide

private lemma zmod3_sum_bool_vanish_flip_next (v : Fin 5 → Bool)
    (hv : (∑ j : Fin 5, if v j then (1 : ZMod 3) else -1) = 0) (j₀ : Fin 5)
    (hflip : v j₀ ≠ v (j₀ + 1)) :
    v (j₀ + 2) = v (j₀ + 3) := by
  revert v hv j₀ hflip
  decide

private lemma eval_neg_one_cyclotomic_six :
    (Polynomial.cyclotomic 6 ℤ).eval (-1) = 3 := by
  rw [Polynomial.cyclotomic_six ℤ]
  norm_num

private lemma cyclotomic_six_dvd_eval_zmod3 {ζ : ℂ} (hζ : IsPrimitiveRoot ζ 6) (P : ℤ[X])
    (hP : Polynomial.aeval ζ P = 0) :
    ((P.eval (-1) : ℤ) : ZMod 3) = 0 := by
  obtain ⟨Q, hQ⟩ := (hζ.aeval_eq_zero_iff_cyclotomic_int_dvd (by decide : 6 ≠ 0) P).mp hP
  have heval := congrArg (Polynomial.eval (-1)) hQ
  rw [Polynomial.eval_mul, eval_neg_one_cyclotomic_six] at heval
  rw [heval, Int.cast_mul, show ((3 : ℤ) : ZMod 3) = 0 by decide, zero_mul]

/-- **Remark 3.5 (`\label{rem:cost}`)**: no length-`5` sequence `c : Fin 5 → Fin 4 → ℂ` in `μ_6^4`
with constant adjacent inner products and zero sum exists. -/
theorem not_exists_five_six_adjacent_orbit :
    ¬ ∃ c : Fin 5 → Fin 4 → ℂ,
      (∀ j r, (c j r) ^ 6 = 1) ∧
      (∀ j : Fin 5, dotProduct (star (c j)) (c (j + 1)) = dotProduct (star (c 0)) (c 1)) ∧
      ∑ j : Fin 5, c j = 0 := by
  rintro ⟨c, hc_pow, hc_adj, hc_sum⟩
  set ζ₆ : ℂ := ((zetaRoot 6 (by decide) : ℂˣ) : ℂ)
  have hζ₆ : IsPrimitiveRoot ζ₆ 6 := isPrimitiveRoot_zetaRoot 6 (by decide)
  let _ : NeZero 6 := ⟨by decide⟩
  choose e he_lt he_eq using fun j r ↦ hζ₆.eq_pow_of_pow_eq_one (hc_pow j r)
  let s : Fin 5 → Fin 4 → Bool := fun j r ↦ decide (e j r % 2 = 0)
  have hs_sum : ∀ r : Fin 4, (∑ j : Fin 5, if s j r then (1 : ZMod 3) else -1) = 0 := by
    intro r
    let P : ℤ[X] := ∑ j : Fin 5, Polynomial.X ^ e j r
    have hP_eval : Polynomial.aeval ζ₆ P = 0 := by
      have hcoord := congrFun hc_sum r
      simp only [Finset.sum_apply, Pi.zero_apply] at hcoord
      simpa [P, map_sum, map_pow, Polynomial.aeval_X, he_eq] using hcoord
    have hzmod := cyclotomic_six_dvd_eval_zmod3 hζ₆ P hP_eval
    change ((Polynomial.evalRingHom (-1) P : ℤ) : ZMod 3) = 0 at hzmod
    simpa [P, map_sum, map_pow, Polynomial.coe_evalRingHom, s, zmod3_neg_one_pow_eq] using
      hzmod
  have hstar_pow : ∀ j r, star (c j r) = ζ₆ ^ (6 - e j r) := fun j r ↦ by
    have hmul : c j r * star (c j r) = 1 := by
      have hnorm : ‖c j r‖ = 1 := Complex.norm_eq_one_of_pow_eq_one (hc_pow j r) (by decide)
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    apply mul_left_cancel₀ (pow_ne_zero (e j r) (hζ₆.ne_zero (by decide)))
    rw [he_eq j r, hmul, ← he_eq j r, ← pow_add, Nat.add_sub_of_le (he_lt j r).le,
      hζ₆.pow_eq_one]
  let f : Fin 5 → ℕ := fun j ↦ (Finset.univ.filter (fun r : Fin 4 ↦ s j r ≠ s (j + 1) r)).card
  have hf_mod : ∀ j : Fin 5, (f j : ZMod 3) = (f 0 : ZMod 3) := by
    intro j
    let Pj : ℤ[X] :=
      (∑ r : Fin 4, Polynomial.X ^ (6 - e j r + e (j + 1) r)) -
        ∑ r : Fin 4, Polynomial.X ^ (6 - e 0 r + e 1 r)
    have hPj : Polynomial.aeval ζ₆ Pj = 0 := by
      have hadj := sub_eq_zero.mpr (hc_adj j)
      have hrew : ∀ k : Fin 5,
          dotProduct (star (c k)) (c (k + 1)) =
            ∑ r : Fin 4, ζ₆ ^ (6 - e k r + e (k + 1) r) := fun k ↦ by
        simp only [dotProduct]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Pi.star_apply, hstar_pow k r, ← he_eq (k + 1) r, ← pow_add]
      have hrew0 : dotProduct (star (c 0)) (c 1) =
          ∑ r : Fin 4, ζ₆ ^ (6 - e 0 r + e 1 r) := by
        simpa using hrew 0
      rw [hrew j, hrew0] at hadj
      simpa [Pj, map_sub, map_sum, map_pow, Polynomial.aeval_X] using hadj
    have hzmod := cyclotomic_six_dvd_eval_zmod3 hζ₆ Pj hPj
    have hterm : ∀ k : Fin 5, ∀ r : Fin 4,
        ((-1 : ZMod 3) ^ (6 - e k r + e (k + 1) r)) =
          (1 : ZMod 3) + if s k r ≠ s (k + 1) r then (1 : ZMod 3) else 0 := fun k r ↦ by
      rw [zmod3_neg_one_pow_eq]
      have hpar : (6 - e k r + e (k + 1) r) % 2 = 0 ↔
          (e k r % 2 = 0 ↔ e (k + 1) r % 2 = 0) := by
        have := he_lt k r; omega
      by_cases h₁ : e k r % 2 = 0 <;> by_cases h₂ : e (k + 1) r % 2 = 0
      · have hp : (6 - e k r + e (k + 1) r) % 2 = 0 := hpar.mpr ⟨fun _ ↦ h₂, fun _ ↦ h₁⟩
        simp [s, hp, h₁, h₂]
      · have hp : ¬ (6 - e k r + e (k + 1) r) % 2 = 0 := fun h ↦ h₂ ((hpar.mp h).mp h₁)
        simp only [s, hp, h₁, h₂, decide_false, decide_true]; decide
      · have hp : ¬ (6 - e k r + e (k + 1) r) % 2 = 0 := fun h ↦ h₁ ((hpar.mp h).mpr h₂)
        simp only [s, hp, h₁, h₂, decide_false, decide_true]; decide
      · have hp : (6 - e k r + e (k + 1) r) % 2 = 0 :=
          hpar.mpr ⟨fun h ↦ absurd h h₁, fun h ↦ absurd h h₂⟩
        simp [s, hp, h₁, h₂]
    have hsum_f : ∀ k : Fin 5,
        (∑ r : Fin 4, (-1 : ZMod 3) ^ (6 - e k r + e (k + 1) r)) =
          (4 : ZMod 3) + (f k : ZMod 3) := fun k ↦ by
      simp_rw [hterm k, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul, mul_one]
      rfl
    have hev : (∑ r : Fin 4, (-1 : ZMod 3) ^ (6 - e j r + e (j + 1) r)) -
        (∑ r : Fin 4, (-1 : ZMod 3) ^ (6 - e 0 r + e 1 r)) = 0 := by
      change ((Polynomial.evalRingHom (-1) Pj : ℤ) : ZMod 3) = 0 at hzmod
      simpa [Pj, map_sub, map_sum, map_pow, Polynomial.coe_evalRingHom] using hzmod
    have hsum_f0 : (∑ r : Fin 4, (-1 : ZMod 3) ^ (6 - e 0 r + e 1 r)) =
        (4 : ZMod 3) + (f 0 : ZMod 3) := by
      simpa using hsum_f 0
    rw [hsum_f j, hsum_f0] at hev
    exact add_left_cancel (sub_eq_zero.mp hev)
  have hf_sum : ∑ j : Fin 5, f j = 8 := by
    simp only [f, Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine (Finset.sum_congr rfl fun r _ ↦ ?_).trans (by decide : ∑ _ : Fin 4, 2 = 8)
    have hcard := zmod3_sum_bool_vanish_flip_card (fun j ↦ s j r) (hs_sum r)
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using hcard
  have hf0 : (f 0 : ZMod 3) = 1 := by
    have hmod8 : (5 : ZMod 3) * (f 0 : ZMod 3) = (8 : ZMod 3) := by
      calc
        (5 : ZMod 3) * (f 0 : ZMod 3) = ∑ _ : Fin 5, (f 0 : ZMod 3) := by simp
        _ = ∑ j : Fin 5, (f j : ZMod 3) := Finset.sum_congr rfl fun j _ ↦ (hf_mod j).symm
        _ = (8 : ZMod 3) := by rw [← Nat.cast_sum, hf_sum]; norm_cast
    generalize (f 0 : ZMod 3) = x at hmod8
    revert x hmod8
    decide
  have hf_le : ∀ j : Fin 5, f j ≤ 4 := fun j ↦
    (Finset.card_le_univ _).trans_eq (Fintype.card_fin 4)
  have hf_cases : ∀ j : Fin 5, f j = 1 ∨ f j = 4 := fun j ↦ by
    have hm3 : (f j : ZMod 3) = 1 := (hf_mod j).trans hf0
    have hle := hf_le j
    interval_cases f j
    · exact absurd hm3 (by decide)
    · exact Or.inl rfl
    · exact absurd hm3 (by decide)
    · exact absurd hm3 (by decide)
    · exact Or.inr rfl
  have hex_four : ∃ j₀ : Fin 5, f j₀ = 4 := by
    by_contra hno
    push Not at hno
    have hall1 : ∀ j : Fin 5, f j = 1 := fun j ↦ (hf_cases j).resolve_right (hno j)
    have hsum5 : ∑ j : Fin 5, f j = 5 := by simp [hall1]
    omega
  obtain ⟨j₀, hj₀⟩ := hex_four
  have hfilt_eq : Finset.univ.filter (fun r : Fin 4 ↦ s j₀ r ≠ s (j₀ + 1) r) = Finset.univ :=
    Finset.eq_univ_of_card _ (by simpa [f] using hj₀)
  have hall_flip : ∀ r : Fin 4, s j₀ r ≠ s (j₀ + 1) r := fun r ↦ by
    have hmem : r ∈ Finset.univ.filter (fun r : Fin 4 ↦ s j₀ r ≠ s (j₀ + 1) r) := by
      rw [hfilt_eq]; exact Finset.mem_univ r
    exact (Finset.mem_filter.mp hmem).2
  have hall_eq : ∀ r : Fin 4, s (j₀ + 2) r = s (j₀ + 3) r := fun r ↦
    zmod3_sum_bool_vanish_flip_next (fun j ↦ s j r) (hs_sum r) j₀ (hall_flip r)
  have hj2_zero : f (j₀ + 2) = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro r _
    push Not
    simpa [add_assoc] using hall_eq r
  rcases hf_cases (j₀ + 2) with h | h <;> omega

/-- **Remark 3.5 (`\label{rem:cost}`)**: no `(5, 6)`-flat orbit of dimension `4` exists. -/
theorem not_exists_flatOrbit_five_six :
    ¬ ∃ c : Fin 5 → Fin 4 → ℂ, IsFlatOrbit 5 6 4 c := by
  rintro ⟨c, hc⟩
  rcases isFlatOrbit_iff.mp hc with ⟨hc_pow, hc_inner, hc_sum⟩
  exact not_exists_five_six_adjacent_orbit
    ⟨c, hc_pow, fun j ↦ hc_inner j (j + 1) 0 1 (by simp), hc_sum⟩

/-- No `(5, 6)`-amiable pair of `4 × 4` matrices exists. -/
theorem isEmpty_amiablePair_four_five_six : IsEmpty (AmiablePair 4 5 6) := by
  refine ⟨fun P ↦ ?_⟩
  exact not_exists_flatOrbit_five_six
    ⟨_, P.isAmiablePair.isFlatOrbit_colVec (by decide : Nat.Prime 5) ⟨0, by decide⟩⟩

/-- **Remark 3.5 (`\label{rem:cost}`)**: no complete morphism `BH(n, 5) → BH(4n, 6)` exists. -/
theorem isEmpty_completeMorphism_five_four_six : IsEmpty (CompleteMorphism 5 4 6) := by
  refine ⟨fun φ ↦ ?_⟩
  exact isEmpty_amiablePair_four_five_six.false
    (completeMorphismEquivAmiablePair (by decide) (by decide) (by decide) φ)

end FiveSixNonexistence

end Papers.arxiv_2610_28394
