module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gyula Károlyi, József Solymosi, "A
   Salem-Spencer-Type Construction for Large Subsets of Integer Grids with No Isosceles Right
   Triangles", arXiv:2607.22828, https://arxiv.org/abs/2607.22828v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_22828.Defs

/-!
# Diagonal Coordinates and Carry-Free Diamond Regions (`arXiv:2607.22828v1`)

This module formalizes the algebraic diagonal-coordinate framework and carry-free diamond region of
Gyula Károlyi and József Solymosi (`arXiv:2607.22828v1`) under standard Lean axioms:

1. **Diagonal coordinates**: `diagU z = z.re + z.im` and `diagV z = z.re - z.im`, with their
   transformation laws under `i`, `1 + i`, and the IRT carry expression `a + i * c - (1 + i) * b`.
2. **Base divisibility**: for `β = (2k + 1) + (2k + 1)i` (`diagBase k`), divisibility `β ∣ z`
   is equivalent to `(4k + 2) ∣ diagU z ∧ (4k + 2) ∣ diagV z` (`diagBase_dvd_iff`).
3. **Fundamental domain and carry-free diamond**: the centrally located fundamental domain
   `fundamentalDomain k` is a partial residue system modulo `diagBase k`, and the smaller diamond
   `carryFreeDiamond k` is IRT-carry-free in base `diagBase k` (`isIRTCarryFree_carryFreeDiamond`).

## Main declarations

* `diagU`, `diagV`, `diagU_gaussianI_mul`, `diagV_gaussianI_mul`,
  `diagU_one_add_gaussianI_mul`, `diagV_one_add_gaussianI_mul`.
* `diagBase`, `isNontrivialGaussian_diagBase`, `norm_diagBase`, `diagBase_dvd_iff`.
* `fundamentalDomain`, `isPartialResidueSystem_fundamentalDomain`.
* `carryFreeDiamond`, `carryFreeDiamond_subset_fundamentalDomain`,
  `isIRTCarryFree_carryFreeDiamond`.

## Source correspondence

* `main.tex` (Section `\ref{sec:specscheme}`):
  * Diagonal coordinates and Equation `\eqref{eq:beta-divisibility}`:
    `diagU`, `diagV`, `diagBase`, `diagBase_dvd_iff`.
  * Fundamental domain `Ω` and diamond `\eqref{eq:carry-free-diamond}`:
    `fundamentalDomain`, `carryFreeDiamond`.
  * Lemma `\label{lem:carry-free}`: `isIRTCarryFree_carryFreeDiamond`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_22828

/-! ### Diagonal coordinates `U` and `V` -/

section DiagonalCoords

/-- First diagonal coordinate `U(z) = x + y` for `z = x + i y ∈ ℤ[i]`. -/
def diagU (z : GaussianInt) : ℤ := z.re + z.im

/-- Definitional unfolding of `diagU`. -/
theorem diagU_def (z : GaussianInt) : diagU z = z.re + z.im := by rfl

/-- Second diagonal coordinate `V(z) = x - y` for `z = x + i y ∈ ℤ[i]`. -/
def diagV (z : GaussianInt) : ℤ := z.re - z.im

/-- Definitional unfolding of `diagV`. -/
theorem diagV_def (z : GaussianInt) : diagV z = z.re - z.im := by rfl

@[simp, grind =]
theorem diagU_zero : diagU 0 = 0 := by simp [diagU_def]

@[simp, grind =]
theorem diagV_zero : diagV 0 = 0 := by simp [diagV_def]

@[simp, grind =]
theorem diagU_add (z w : GaussianInt) : diagU (z + w) = diagU z + diagU w := by
  simp only [diagU_def, Zsqrtd.re_add, Zsqrtd.im_add]
  ring

@[simp, grind =]
theorem diagV_add (z w : GaussianInt) : diagV (z + w) = diagV z + diagV w := by
  simp only [diagV_def, Zsqrtd.re_add, Zsqrtd.im_add]
  ring

@[simp, grind =]
theorem diagU_neg (z : GaussianInt) : diagU (-z) = -diagU z := by
  simp only [diagU_def, Zsqrtd.re_neg, Zsqrtd.im_neg]
  ring

@[simp, grind =]
theorem diagV_neg (z : GaussianInt) : diagV (-z) = -diagV z := by
  simp only [diagV_def, Zsqrtd.re_neg, Zsqrtd.im_neg]
  ring

@[simp, grind =]
theorem diagU_sub (z w : GaussianInt) : diagU (z - w) = diagU z - diagU w := by
  simp only [sub_eq_add_neg, diagU_add, diagU_neg]

@[simp, grind =]
theorem diagV_sub (z w : GaussianInt) : diagV (z - w) = diagV z - diagV w := by
  simp only [sub_eq_add_neg, diagV_add, diagV_neg]

/-- `U(i z) = V(z)`. -/
@[simp, grind =]
theorem diagU_gaussianI_mul (z : GaussianInt) : diagU (gaussianI * z) = diagV z := by
  simp [diagU_def, diagV_def, gaussianI_def]
  ring

/-- `V(i z) = -U(z)`. -/
@[simp, grind =]
theorem diagV_gaussianI_mul (z : GaussianInt) : diagV (gaussianI * z) = -diagU z := by
  simp [diagU_def, diagV_def, gaussianI_def]
  ring

/-- `U((1 + i) z) = U(z) + V(z)`. -/
@[simp, grind =]
theorem diagU_one_add_gaussianI_mul (z : GaussianInt) :
    diagU ((1 + gaussianI) * z) = diagU z + diagV z := by
  rw [add_mul, one_mul, diagU_add, diagU_gaussianI_mul]

/-- `V((1 + i) z) = V(z) - U(z)`. -/
@[simp, grind =]
theorem diagV_one_add_gaussianI_mul (z : GaussianInt) :
    diagV ((1 + gaussianI) * z) = diagV z - diagU z := by
  rw [add_mul, one_mul, diagV_add, diagV_gaussianI_mul]
  ring

/-- A Gaussian integer vanishes iff both `U(z)` and `V(z)` vanish. -/
theorem eq_zero_iff_diagU_diagV_eq_zero (z : GaussianInt) :
    z = 0 ↔ diagU z = 0 ∧ diagV z = 0 := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨hu, hv⟩
    rw [diagU_def] at hu
    rw [diagV_def] at hv
    ext <;> simp <;> omega

end DiagonalCoords

/-! ### Base `β = (2k + 1) + (2k + 1)i`, divisibility, and carry-free diamond -/

section Diamond

/-- Symmetric diagonal base `β = (2k + 1) + (2k + 1)i ∈ ℤ[i]`. -/
def diagBase (k : ℕ) : GaussianInt := ⟨2 * k + 1, 2 * k + 1⟩

/-- Definitional unfolding of `diagBase`. -/
theorem diagBase_def (k : ℕ) : diagBase k = ⟨2 * k + 1, 2 * k + 1⟩ := by rfl

/-- Real part of `diagBase k`. -/
@[simp, grind =]
theorem diagBase_re (k : ℕ) : (diagBase k).re = 2 * k + 1 := by rfl

/-- Imaginary part of `diagBase k`. -/
@[simp, grind =]
theorem diagBase_im (k : ℕ) : (diagBase k).im = 2 * k + 1 := by rfl

/-- Factorization `diagBase k = (2k + 1) * (1 + i)`. -/
theorem diagBase_eq_mul_one_add_gaussianI (k : ℕ) :
    diagBase k = ((2 * (k : ℤ) + 1 : ℤ) : GaussianInt) * (1 + gaussianI) := by
  ext <;> simp [diagBase_def, gaussianI_def]

/-- Norm of `diagBase k` is `2 * (2k + 1) ^ 2`. -/
theorem norm_diagBase (k : ℕ) : (diagBase k).norm = 2 * (2 * (k : ℤ) + 1) ^ 2 := by
  rw [diagBase_def, Zsqrtd.norm_def]
  ring

/-- `diagBase k` is a nontrivial Gaussian integer for every `k : ℕ`. -/
theorem isNontrivialGaussian_diagBase (k : ℕ) : IsNontrivialGaussian (diagBase k) := by
  rw [isNontrivialGaussian_iff_one_lt_norm, norm_diagBase]
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  nlinarith

/-- Divisibility characterization modulo `diagBase k = (2k + 1) + (2k + 1)i`:
`diagBase k ∣ z` iff `4k + 2 ∣ diagU z` and `4k + 2 ∣ diagV z`. -/
theorem diagBase_dvd_iff (k : ℕ) (z : GaussianInt) :
    diagBase k ∣ z ↔ (4 * (k : ℤ) + 2) ∣ diagU z ∧ (4 * (k : ℤ) + 2) ∣ diagV z := by
  constructor
  · rintro ⟨w, rfl⟩
    have hu : diagU (diagBase k * w) = (4 * (k : ℤ) + 2) * w.re := by
      rw [diagBase_def, diagU_def]
      simp
      ring
    have hv : diagV (diagBase k * w) = (4 * (k : ℤ) + 2) * (-w.im) := by
      rw [diagBase_def, diagV_def]
      simp
      ring
    exact ⟨⟨w.re, hu⟩, ⟨-w.im, hv⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    refine ⟨⟨a, -b⟩, ?_⟩
    rw [diagU_def] at ha
    rw [diagV_def] at hb
    ext
    · simp only [diagBase_def, Zsqrtd.re_mul]
      linarith
    · simp only [diagBase_def, Zsqrtd.im_mul]
      linarith

/-- Centrally located fundamental domain `Ω` modulo `diagBase k`. -/
def fundamentalDomain (k : ℕ) : Set GaussianInt :=
  {z | -(2 * (k : ℤ)) - 1 ≤ diagU z ∧ diagU z ≤ 2 * (k : ℤ) ∧
    -(2 * (k : ℤ)) - 1 ≤ diagV z ∧ diagV z ≤ 2 * (k : ℤ)}

/-- Definitional unfolding of `fundamentalDomain`. -/
theorem fundamentalDomain_def (k : ℕ) :
    fundamentalDomain k =
      {z | -(2 * (k : ℤ)) - 1 ≤ diagU z ∧ diagU z ≤ 2 * (k : ℤ) ∧
        -(2 * (k : ℤ)) - 1 ≤ diagV z ∧ diagV z ≤ 2 * (k : ℤ)} := by
  rfl

/-- Membership characterization for `fundamentalDomain k`. -/
@[simp, grind =]
theorem mem_fundamentalDomain {k : ℕ} {z : GaussianInt} :
    z ∈ fundamentalDomain k ↔
      -(2 * (k : ℤ)) - 1 ≤ diagU z ∧ diagU z ≤ 2 * (k : ℤ) ∧
        -(2 * (k : ℤ)) - 1 ≤ diagV z ∧ diagV z ≤ 2 * (k : ℤ) := by
  rfl

/-- `fundamentalDomain k` is a partial system of residues modulo `diagBase k`. -/
theorem isPartialResidueSystem_fundamentalDomain (k : ℕ) :
    IsPartialResidueSystem (diagBase k) (fundamentalDomain k) := by
  rw [isPartialResidueSystem_iff]
  intro a ha b hb hne hdvd
  rw [mem_fundamentalDomain] at ha hb
  rw [diagBase_dvd_iff] at hdvd
  rcases hdvd with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
  rw [diagU_sub] at hq1
  rw [diagV_sub] at hq2
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hq1_zero : q1 = 0 := by nlinarith
  have hq2_zero : q2 = 0 := by nlinarith
  have hu0 : diagU (a - b) = 0 := by rw [diagU_sub, hq1, hq1_zero, mul_zero]
  have hv0 : diagV (a - b) = 0 := by rw [diagV_sub, hq2, hq2_zero, mul_zero]
  exact hne (sub_eq_zero.mp ((eq_zero_iff_diagU_diagV_eq_zero (a - b)).mpr ⟨hu0, hv0⟩))

/-- The smaller carry-free diamond
`C = {z ∈ ℤ[i] : -k - 1 ≤ U(z) ≤ k ∧ -k ≤ V(z) ≤ k}`. -/
def carryFreeDiamond (k : ℕ) : Set GaussianInt :=
  {z | -(k : ℤ) - 1 ≤ diagU z ∧ diagU z ≤ k ∧ -(k : ℤ) ≤ diagV z ∧ diagV z ≤ k}

/-- Definitional unfolding of `carryFreeDiamond`. -/
theorem carryFreeDiamond_def (k : ℕ) :
    carryFreeDiamond k =
      {z | -(k : ℤ) - 1 ≤ diagU z ∧ diagU z ≤ k ∧ -(k : ℤ) ≤ diagV z ∧ diagV z ≤ k} := by
  rfl

/-- Membership characterization for `carryFreeDiamond k`. -/
@[simp, grind =]
theorem mem_carryFreeDiamond {k : ℕ} {z : GaussianInt} :
    z ∈ carryFreeDiamond k ↔
      -(k : ℤ) - 1 ≤ diagU z ∧ diagU z ≤ k ∧ -(k : ℤ) ≤ diagV z ∧ diagV z ≤ k := by
  rfl

/-- Every point of `carryFreeDiamond k` lies in `fundamentalDomain k`. -/
theorem carryFreeDiamond_subset_fundamentalDomain (k : ℕ) :
    carryFreeDiamond k ⊆ fundamentalDomain k := by
  intro z hz
  rw [mem_carryFreeDiamond] at hz
  rw [mem_fundamentalDomain]
  refine ⟨by omega, by omega, by omega, by omega⟩

/-- The diamond `carryFreeDiamond k` is IRT-carry-free in base `diagBase k = (2k + 1) + (2k + 1)i`.
-/
theorem isIRTCarryFree_carryFreeDiamond (k : ℕ) :
    IsIRTCarryFree (diagBase k) (carryFreeDiamond k) := by
  rw [isIRTCarryFree_iff]
  refine ⟨isNontrivialGaussian_diagBase k,
    (isPartialResidueSystem_fundamentalDomain k).mono (carryFreeDiamond_subset_fundamentalDomain k),
    fun a ha b hb c hc hdvd ↦ ?_⟩
  rw [mem_carryFreeDiamond] at ha hb hc
  set δ : GaussianInt := a + gaussianI * c - (1 + gaussianI) * b
  have hUδ : diagU δ = diagU a + diagV c - diagU b - diagV b := by
    dsimp only [δ]
    rw [diagU_sub, diagU_add, diagU_gaussianI_mul, diagU_one_add_gaussianI_mul]
    ring
  have hVδ : diagV δ = diagV a - diagU c - diagV b + diagU b := by
    dsimp only [δ]
    rw [diagV_sub, diagV_add, diagV_gaussianI_mul, diagV_one_add_gaussianI_mul]
    ring
  have hU_bd : -(4 * (k : ℤ)) - 1 ≤ diagU δ ∧ diagU δ ≤ 4 * (k : ℤ) + 1 := by
    constructor <;> omega
  have hV_bd : -(4 * (k : ℤ)) - 1 ≤ diagV δ ∧ diagV δ ≤ 4 * (k : ℤ) + 1 := by
    constructor <;> omega
  rw [diagBase_dvd_iff] at hdvd
  rcases hdvd with ⟨⟨q1, hq1⟩, ⟨q2, hq2⟩⟩
  have hk : (0 : ℤ) ≤ k := Int.natCast_nonneg k
  have hq1_zero : q1 = 0 := by nlinarith
  have hq2_zero : q2 = 0 := by nlinarith
  have hδU : diagU δ = 0 := by rw [hq1, hq1_zero, mul_zero]
  have hδV : diagV δ = 0 := by rw [hq2, hq2_zero, mul_zero]
  exact sub_eq_zero.mp ((eq_zero_iff_diagU_diagV_eq_zero δ).mpr ⟨hδU, hδV⟩)

end Diamond

end Papers.arxiv_2607_22828
