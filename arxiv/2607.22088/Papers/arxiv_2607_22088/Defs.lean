module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fei Meng, Bin Cheng, Jianan Li, Man-Hong
   Yung, "Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson Sampling",
   arXiv:2607.22088, https://arxiv.org/abs/2607.22088. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Basic
public import TauCeti.Probability.RandomMatrices.Ginibre.Basic
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.PDF
import TauCeti.Probability.RandomMatrices.Ginibre.Support

/-!
# Core Definitions and Row-Exposure Infrastructure (`arXiv:2607.22088`)

Core definitions, algebraic cofactor identities, and measure-preserving row/column decompositions
for the formalization of *Weak Permanent Anti-Concentration for Random Gaussian Matrices in Boson
Sampling* (`arXiv:2607.22088`).

## Main definitions

* `Papers.arxiv_2607_22088.complexGaussian`: scalar proper complex Gaussian law
  `ℂ𝒩(μ, σ²)` built on `TauCeti.Probability.properComplexGaussianMeasure`.
* `Papers.arxiv_2607_22088.minorPermanent`: permanent of the `k × k` minor formed by the
  first `k` rows and columns indexed by `A : Finset (Fin n)`.
* `Papers.arxiv_2607_22088.eventE` and `Papers.arxiv_2607_22088.eventF`: the heavy-minor
  events `E_{k, N, λ}` and complement-disjoint heavy-minor events `F_{j, N, λ}` from
  `arXiv:2607.22088` §§4–6.
* `Papers.arxiv_2607_22088.PermanentAntiConcentrationConjecture`: Aaronson–Arkhipov Permanent
  Anti-Concentration Conjecture (`conj:PACC`, `main.tex:212-218`).

## Main results

* `Papers.arxiv_2607_22088.minorPermanent_cofactor`: cofactor expansion of `minorPermanent`
  along the `(k + 1)`-th row (`eq:cofactor_sketch`).
* `Papers.arxiv_2607_22088.measurePreserving_appendRow`: row-exposure product decomposition
  of `TauCeti.Probability.ginibreComplex`.
* `Papers.arxiv_2607_22088.measureReal_inter_ge_of_row_bound`: Fubini transition bound for
  row-exposure events.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Matrix Finset Equiv
open TauCeti.Probability
open scoped ENNReal NNReal

namespace Papers.arxiv_2607_22088

/-! ### Complex Gaussian scalar and row laws -/

/-- The complex Gaussian distribution `ℂ𝒩(μ, σ²)` with mean `μ`, variance `σ²`, and zero
pseudocovariance (relation `C = 0`), constructed via
`TauCeti.Probability.properComplexGaussianMeasure`. -/
def complexGaussian (μ : ℂ) (σ : ℝ) : Measure ℂ :=
  (properComplexGaussianMeasure (fun _ : Unit ↦ μ)
    (Matrix.of fun _ _ : Unit ↦ ((σ ^ 2 : ℝ) : ℂ))).map (fun z ↦ z ())

/-- The probability density function `p(z) = (π σ²)⁻¹ exp(-|z - μ|² / σ²)` of `ℂ𝒩(μ, σ²)`. -/
def complexGaussianPDFReal (μ : ℂ) (σ : ℝ) (z : ℂ) : ℝ :=
  Real.exp (-‖z - μ‖ ^ 2 / σ ^ 2) / (Real.pi * σ ^ 2)

/-- `complexGaussian μ σ` as the scalar coordinate marginal of `properComplexGaussianMeasure`. -/
theorem complexGaussian_eq_map (μ : ℂ) (σ : ℝ) :
    complexGaussian μ σ =
      (properComplexGaussianMeasure (fun _ : Unit ↦ μ)
        (Matrix.of fun _ _ : Unit ↦ ((σ ^ 2 : ℝ) : ℂ))).map (fun z ↦ z ()) := by
  rfl

/-- Pointwise formula for `complexGaussianPDFReal`. -/
theorem complexGaussianPDFReal_eq (μ : ℂ) (σ : ℝ) (z : ℂ) :
    complexGaussianPDFReal μ σ z = Real.exp (-‖z - μ‖ ^ 2 / σ ^ 2) / (Real.pi * σ ^ 2) := by
  rfl

instance isProbabilityMeasure_complexGaussian (μ : ℂ) (σ : ℝ) :
    IsProbabilityMeasure (complexGaussian μ σ) := by
  unfold complexGaussian
  exact (Measure.isProbabilityMeasure_map_iff (measurable_pi_apply ()).aemeasurable).2 inferInstance

/-- The standard complex Gaussian `ℂ𝒩(0, 1)` coincides with
`TauCeti.Probability.properComplexGaussianScalar`. -/
theorem complexGaussian_zero_one : complexGaussian 0 1 = properComplexGaussianScalar := by
  unfold complexGaussian
  rw [properComplexGaussianScalar_def]
  congr 2
  ext i j
  simp

/-- The i.i.d. standard complex Gaussian row law `𝒢ⁿ` on `Fin n → ℂ`. -/
abbrev rowVector (n : ℕ) : Measure (Fin n → ℂ) :=
  Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar

theorem rowVector_eq (n : ℕ) :
    rowVector n = Measure.pi fun _ : Fin n ↦ properComplexGaussianScalar := by
  rfl

/-- The constant `η := e / (e - 1)` governing single-row minor survival (`main.tex:305`). -/
def eta : ℝ := Real.exp 1 / (Real.exp 1 - 1)

theorem eta_pos : 0 < eta := by
  unfold eta
  have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  exact div_pos (Real.exp_pos 1) (sub_pos.mpr h1)

theorem one_lt_eta : 1 < eta := by
  unfold eta
  have h1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  rw [one_lt_div (sub_pos.mpr h1)]
  linarith

theorem inv_eta_eq : eta⁻¹ = 1 - Real.exp (-1) := by
  unfold eta
  have he : Real.exp 1 ≠ 0 := (Real.exp_pos 1).ne'
  rw [inv_div, Real.exp_neg]
  field_simp [he]

theorem inv_eta_pos : 0 < eta⁻¹ := inv_pos.mpr eta_pos

theorem inv_eta_lt_one : eta⁻¹ < 1 := inv_lt_one_of_one_lt₀ one_lt_eta

/-- The endgame parameter `L := ⌊log n / 100⌋` (`main.tex:853`). -/
def endgameL (n : ℕ) : ℕ := Nat.floor (Real.log (n : ℝ) / 100)

theorem endgameL_eq (n : ℕ) : endgameL n = Nat.floor (Real.log (n : ℝ) / 100) := by rfl

/-! ### Prefix submatrices, row appending, and `k × k` minors -/

/-- The first `k` rows `M^{(k)}` of an `m × n` complex matrix (`main.tex:302`). -/
def prefixMatrix {m n : ℕ} (k : ℕ) (hk : k ≤ m) (M : Matrix (Fin m) (Fin n) ℂ) :
    Matrix (Fin k) (Fin n) ℂ :=
  Matrix.of fun i j ↦ M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ j

@[simp]
theorem prefixMatrix_apply {m n : ℕ} (k : ℕ) (hk : k ≤ m) (M : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin k) (j : Fin n) :
    prefixMatrix k hk M i j = M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ j := by
  rfl

/-- Append a `(k + 1)`-th row `x : Fin n → ℂ` below a `k × n` matrix `M₀`. -/
def appendRow {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ) :
    Matrix (Fin (k + 1)) (Fin n) ℂ :=
  Matrix.of (Fin.snoc (fun i ↦ M₀ i) x)

@[simp]
theorem appendRow_castSucc {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ)
    (i : Fin k) (j : Fin n) : appendRow M₀ x i.castSucc j = M₀ i j := by
  simp [appendRow, Fin.snoc_castSucc]

@[simp]
theorem appendRow_last {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ) (j : Fin n) :
    appendRow M₀ x (Fin.last k) j = x j := by
  simp [appendRow, Fin.snoc_last]

@[simp]
theorem prefixMatrix_appendRow {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ) :
    prefixMatrix k (Nat.le_succ k) (appendRow M₀ x) = M₀ := by
  ext i j
  exact appendRow_castSucc M₀ x i j

@[simp]
theorem prefixMatrix_self {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) :
    prefixMatrix m le_rfl M = M := by
  ext i j
  simp [prefixMatrix]

theorem prefixMatrix_prefixMatrix {m n k₁ k₂ : ℕ} (h₁ : k₁ ≤ k₂) (h₂ : k₂ ≤ m)
    (M : Matrix (Fin m) (Fin n) ℂ) :
    prefixMatrix k₁ h₁ (prefixMatrix k₂ h₂ M) = prefixMatrix k₁ (h₁.trans h₂) M := by
  ext i j
  simp [prefixMatrix]

theorem appendRow_prefixMatrix_row {m n k : ℕ} (hk : k + 1 ≤ m) (M : Matrix (Fin m) (Fin n) ℂ) :
    appendRow (prefixMatrix k (Nat.le_of_succ_le hk) M) (fun j ↦ M ⟨k, hk⟩ j) =
      prefixMatrix (k + 1) hk M := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp [appendRow, prefixMatrix]
  · simp [appendRow, prefixMatrix]

/-- The `k × k` minor `M_A` formed by the first `k` rows of `M` and columns indexed by `A`
in increasing order (`main.tex:303`). -/
def minorMatrix {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m)
    (A : Finset (Fin n)) (hA : A.card = k) : Matrix (Fin k) (Fin k) ℂ :=
  Matrix.of fun i j ↦ M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ((A.orderIsoOfFin hA) j).val

/-- The permanent `Per(M_A)` of the `k × k` minor formed by the first `k` rows of `M` and
columns indexed by `A` (`main.tex:303`). -/
def minorPermanent {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m)
    (A : Finset (Fin n)) (hA : A.card = k) : ℂ :=
  (minorMatrix M k hk A hA).permanent

/-- `minorPermanent` does not depend on the chosen ordering of the column set `A`. -/
theorem minorPermanent_eq_of_equiv {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m)
    (A : Finset (Fin n)) (hA : A.card = k) (e : Fin k ≃ A) :
    minorPermanent M k hk A hA =
      (Matrix.of fun i j : Fin k ↦ M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ (e j).val).permanent := by
  let σ : Perm (Fin k) := e.trans (A.orderIsoOfFin hA).toEquiv.symm
  have hsub :
      (minorMatrix M k hk A hA).submatrix id σ =
        Matrix.of fun i j : Fin k ↦ M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ (e j).val := by
    ext i j
    change M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩
        ((A.orderIsoOfFin hA) ((A.orderIsoOfFin hA).symm (e j))).val =
      M ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ (e j).val
    simp
  rw [← hsub, Matrix.permanent_permute_rows]
  rfl

/-- `minorPermanent` depends only on the underlying `Finset` `A` (proof-irrelevance in `hA`). -/
theorem minorPermanent_congr {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m)
    {A B : Finset (Fin n)} (hAB : A = B) (hA : A.card = k) (hB : B.card = k) :
    minorPermanent M k hk A hA = minorPermanent M k hk B hB := by
  subst hAB
  rfl

/-- `minorPermanent` depends only on the first `k` rows of `M`. -/
theorem minorPermanent_prefixMatrix {m n k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ m)
    (M : Matrix (Fin m) (Fin n) ℂ) (A : Finset (Fin n)) (hA : A.card = k) :
    minorPermanent (prefixMatrix k' hk' M) k hk A hA =
      minorPermanent M k (hk.trans hk') A hA := by
  unfold minorPermanent minorMatrix prefixMatrix
  rfl

/-- `minorPermanent` of a `1 × 1` minor `{j}` is the `(0, j)` entry. -/
theorem minorPermanent_singleton {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (h1 : 1 ≤ m)
    (j : Fin n) :
    minorPermanent M 1 h1 {j} (Finset.card_singleton j) = M ⟨0, h1⟩ j := by
  unfold minorPermanent
  rw [Matrix.permanent_unique]
  simp [minorMatrix]

/-- `minorPermanent` of the full `n × n` matrix is `Matrix.permanent M`. -/
theorem minorPermanent_univ {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    minorPermanent M n le_rfl Finset.univ (by simp) = M.permanent := by
  let e : Fin n ≃ (Finset.univ : Finset (Fin n)) :=
    { toFun := fun i ↦ ⟨i, Finset.mem_univ i⟩
      invFun := fun x ↦ x.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [minorPermanent_eq_of_equiv M n le_rfl Finset.univ (by simp) e]
  congr 1

/-- Permuting columns of `M` transports `minorPermanent` via `Finset.map`. -/
theorem minorPermanent_submatrix_perm {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m)
    (σ : Perm (Fin n)) (A : Finset (Fin n)) (hA : A.card = k) :
    minorPermanent (M.submatrix id σ) k hk A hA =
      minorPermanent M k hk (A.map σ.toEmbedding) (by simpa using hA) := by
  let eA : Fin k ≃ A := (A.orderIsoOfFin hA).toEquiv
  let eMap : Fin k ≃ (A.map σ.toEmbedding) :=
    eA.trans
      { toFun := fun x ↦ ⟨σ x.val, Finset.mem_map.mpr ⟨x.val, x.property, rfl⟩⟩
        invFun := fun y ↦ ⟨σ.symm y.val, by
          rcases Finset.mem_map.mp y.property with ⟨a, ha, hya⟩
          have : σ.symm y.val = a := by simp [← hya]
          rwa [this]⟩
        left_inv := fun x ↦ by ext; simp
        right_inv := fun y ↦ by ext; simp }
  rw [minorPermanent_eq_of_equiv M k hk (A.map σ.toEmbedding) (by simpa using hA) eMap]
  unfold minorPermanent minorMatrix
  congr 1

/-- Cofactor expansion of `Matrix.permanent` along the last row `Fin.last k`. -/
theorem permanent_expand_last_row {k : ℕ} (N : Matrix (Fin (k + 1)) (Fin (k + 1)) ℂ) :
    N.permanent =
      ∑ c : Fin (k + 1), N (Fin.last k) c *
        (N.submatrix Fin.castSucc c.succAbove).permanent := by
  have hsum :
      N.permanent =
        ∑ c : Fin (k + 1), ∑ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (k + 1)) ↦
            σ (Fin.last k) = c), ∏ i : Fin (k + 1), N i (σ i) := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Perm (Fin (k + 1)) ↦ σ (Fin.last k))
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun σ _ ↦ ?_
    exact Finset.prod_congr rfl fun i _ ↦ rfl
  rw [hsum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  have htrans : (N.submatrix Fin.castSucc c.succAbove).permanent =
      ∑ τ : Perm (Fin k), ∏ i : Fin k, N i.castSucc (c.succAbove (τ i)) := by
    rw [← Matrix.permanent_transpose]
    rfl
  rw [htrans, Finset.mul_sum]
  let toPerm : Perm (Fin k) → Perm (Fin (k + 1)) := fun τ ↦
    { toFun := Fin.lastCases c (fun i ↦ c.succAbove (τ i))
      invFun := c.succAboveCases (Fin.last k) (fun j ↦ (τ.symm j).castSucc)
      left_inv := fun i ↦ by
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> simp
      right_inv := fun j ↦ by
        refine Fin.succAboveCases c ?_ (fun j' ↦ ?_) j <;> simp }
  have htoPerm_inj : Function.Injective toPerm := by
    intro τ₁ τ₂ h
    ext i
    have hi := congrArg (fun σ : Perm (Fin (k + 1)) ↦ σ i.castSucc) h
    simp only [toPerm, Equiv.coe_fn_mk, Fin.lastCases_castSucc] at hi
    exact congrArg Fin.val (c.succAbove_right_injective hi)
  have htoPerm_mem : ∀ τ : Perm (Fin k),
      toPerm τ ∈ Finset.univ.filter (fun σ : Perm (Fin (k + 1)) ↦ σ (Fin.last k) = c) := by
    intro τ
    simp [toPerm]
  have htoPerm_surj : ∀ σ ∈ Finset.univ.filter (fun σ : Perm (Fin (k + 1)) ↦
      σ (Fin.last k) = c), ∃ τ : Perm (Fin k), toPerm τ = σ := by
    intro σ hσ
    have hσc : σ (Fin.last k) = c := (Finset.mem_filter.mp hσ).2
    have hne : ∀ i : Fin k, σ i.castSucc ≠ c := fun i h ↦
      Fin.castSucc_ne_last i (σ.injective (h.trans hσc.symm))
    have hne_inv : ∀ j : Fin k, σ.symm (c.succAbove j) ≠ Fin.last k := fun j h ↦ by
      have := congrArg σ h
      simp only [Equiv.apply_symm_apply, hσc] at this
      exact c.succAbove_ne j this
    let f : Fin k → Fin k := fun i ↦ (Fin.exists_succAbove_eq (hne i)).choose
    have hf : ∀ i : Fin k, c.succAbove (f i) = σ i.castSucc :=
      fun i ↦ (Fin.exists_succAbove_eq (hne i)).choose_spec
    let g : Fin k → Fin k := fun j ↦
      ⟨(σ.symm (c.succAbove j)).val,
        Nat.lt_of_le_of_ne (Nat.le_of_lt_succ (σ.symm (c.succAbove j)).isLt)
          (fun hval ↦ hne_inv j (Fin.ext hval))⟩
    have hg : ∀ j : Fin k, (g j).castSucc = σ.symm (c.succAbove j) := fun _ ↦ by ext; rfl
    refine ⟨⟨f, g, fun i ↦ ?_, fun j ↦ ?_⟩, ?_⟩
    · apply Fin.castSucc_injective
      rw [hg, hf, Equiv.symm_apply_apply]
    · apply c.succAbove_right_injective
      rw [hf, hg, Equiv.apply_symm_apply]
    · ext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp [toPerm, hσc]
      · simp [toPerm, hf]
  symm
  refine Finset.sum_nbij toPerm (fun τ _ ↦ htoPerm_mem τ)
    (fun τ₁ _ τ₂ _ h ↦ htoPerm_inj h)
    (fun σ hσ ↦ by rcases htoPerm_surj σ hσ with ⟨τ, rfl⟩; exact ⟨τ, Finset.mem_univ _, rfl⟩)
    (fun τ _ ↦ ?_)
  rw [Fin.prod_univ_castSucc, mul_comm]
  simp [toPerm]

/-- Cofactor expansion of `minorPermanent` along row `k` (the `(k + 1)`-th row):
`Per(M_B) = ∑_{x ∈ B} M_{k, x} Per(M_{B \ {x}})` (`eq:cofactor_sketch`, `main.tex:293`). -/
theorem minorPermanent_cofactor {m n k : ℕ} (hk : k + 1 ≤ m) (M : Matrix (Fin m) (Fin n) ℂ)
    (B : Finset (Fin n)) (hB : B.card = k + 1) :
    minorPermanent M (k + 1) hk B hB =
      ∑ x : B, M ⟨k, hk⟩ x.val *
        minorPermanent M k (Nat.le_of_succ_le hk) (B.erase x.val)
          (by rw [Finset.card_erase_of_mem x.property, hB]; simp) := by
  conv_lhs => unfold minorPermanent
  rw [permanent_expand_last_row]
  let iso : Fin (k + 1) ≃ B := (B.orderIsoOfFin hB).toEquiv
  refine Fintype.sum_equiv iso _ _ fun c ↦ ?_
  have hM : minorMatrix M (k + 1) hk B hB (Fin.last k) c = M ⟨k, hk⟩ (iso c).val := rfl
  rw [hM]
  congr 1
  have herase : (B.erase (iso c).val).card = k := by
    rw [Finset.card_erase_of_mem (iso c).property, hB]; simp
  let e : Fin k ≃ (B.erase (iso c).val) :=
    { toFun := fun j ↦
        ⟨(iso (c.succAbove j)).val,
          Finset.mem_erase.mpr ⟨fun heq ↦ c.succAbove_ne j (iso.injective (Subtype.ext heq)),
            (iso (c.succAbove j)).property⟩⟩
      invFun := fun y ↦
        have hne : iso.symm ⟨y.val, Finset.mem_of_mem_erase y.property⟩ ≠ c := fun heq ↦
          (Finset.mem_erase.mp y.property).1
            (by simpa only [Equiv.apply_symm_apply] using congrArg (fun t ↦ (iso t).val) heq)
        (Fin.exists_succAbove_eq hne).choose
      left_inv := fun j ↦ by
        dsimp only
        have hne : iso.symm ⟨(iso (c.succAbove j)).val, (iso (c.succAbove j)).property⟩ ≠ c := by
          simp [c.succAbove_ne j]
        apply c.succAbove_right_injective
        have hspec := (Fin.exists_succAbove_eq hne).choose_spec
        simp
      right_inv := fun y ↦ by
        apply Subtype.ext
        dsimp only
        have hne : iso.symm ⟨y.val, Finset.mem_of_mem_erase y.property⟩ ≠ c := fun heq ↦
          (Finset.mem_erase.mp y.property).1
            (by simpa only [Equiv.apply_symm_apply] using congrArg (fun t ↦ (iso t).val) heq)
        have hspec := (Fin.exists_succAbove_eq hne).choose_spec
        have h1 := congrArg (fun t ↦ (iso t).val) hspec
        simpa using h1 }
  rw [minorPermanent_eq_of_equiv M k (Nat.le_of_succ_le hk) (B.erase (iso c).val) herase e]
  congr 1

/-- Cofactor expansion of `minorPermanent` for `insert i A` with `i ∉ A` when appending row `x`
to `M₀` (`eq:cofactor_sketch`, `main.tex:293,545-547`):
`Per((appendRow M₀ x)_{A ∪ {i}}) = x i * Per(M₀_A) + ∑_{j ∈ A} x j * Per(M₀_{(A ∪ {i}) \ {j}})`. -/
theorem minorPermanent_appendRow_insert {k n : ℕ} (M₀ : Matrix (Fin k) (Fin n) ℂ) (x : Fin n → ℂ)
    (A : Finset (Fin n)) (hA : A.card = k) {i : Fin n} (hi : i ∉ A) :
    minorPermanent (appendRow M₀ x) (k + 1) le_rfl (insert i A)
        (by rw [Finset.card_insert_of_notMem hi, hA]) =
      x i * minorPermanent M₀ k le_rfl A hA +
        ∑ j : A, x j.val *
          minorPermanent M₀ k le_rfl ((insert i A).erase j.val)
            (by rw [Finset.card_erase_of_mem (Finset.mem_insert_of_mem j.property),
              Finset.card_insert_of_notMem hi, hA]; simp) := by
  have hins : (insert i A).card = k + 1 := by rw [Finset.card_insert_of_notMem hi, hA]
  rw [minorPermanent_cofactor le_rfl (appendRow M₀ x) (insert i A) hins]
  have hstep :
      ∀ y : ↥(insert i A),
        appendRow M₀ x ⟨k, Nat.lt_succ_self k⟩ y.val *
          minorPermanent (appendRow M₀ x) k (Nat.le_succ k) ((insert i A).erase y.val)
            (by rw [Finset.card_erase_of_mem y.property, hins]; simp) =
        x y.val * minorPermanent M₀ k le_rfl ((insert i A).erase y.val)
            (by rw [Finset.card_erase_of_mem y.property, hins]; simp) := by
    intro y
    have hrow : appendRow M₀ x ⟨k, Nat.lt_succ_self k⟩ y.val = x y.val :=
      appendRow_last M₀ x y.val
    have hmp : minorPermanent (appendRow M₀ x) k (Nat.le_succ k) ((insert i A).erase y.val)
        (by rw [Finset.card_erase_of_mem y.property, hins]; simp) =
      minorPermanent M₀ k le_rfl ((insert i A).erase y.val)
        (by rw [Finset.card_erase_of_mem y.property, hins]; simp) := by
      simpa only [prefixMatrix_appendRow] using
        (minorPermanent_prefixMatrix (hk := le_rfl) (hk' := Nat.le_succ k) (appendRow M₀ x)
          ((insert i A).erase y.val) _).symm
    rw [hrow, hmp]
  simp_rw [hstep]
  let e : Option A ≃ ↥(insert i A) :=
    { toFun := fun o ↦ match o with
        | none => ⟨i, Finset.mem_insert_self i A⟩
        | some j => ⟨j.val, Finset.mem_insert_of_mem j.property⟩
      invFun := fun y ↦
        if hy : y.val = i then none
        else some ⟨y.val, (Finset.mem_insert.mp y.property).resolve_left hy⟩
      left_inv := fun o ↦ by
        cases o with
        | none => simp
        | some j =>
          have hne : j.val ≠ i := fun h ↦ hi (h ▸ j.property)
          simp [hne]
      right_inv := fun y ↦ by
        by_cases hy : y.val = i
        · simp only [dite_eq_left hy]
          exact Subtype.ext hy.symm
        · simp [hy] }
  rw [← Fintype.sum_equiv e _ _ fun o ↦ rfl]
  rw [Fintype.sum_option]
  congr 1
  simp only [e, Equiv.coe_fn_mk]
  congr 1
  exact minorPermanent_congr M₀ k le_rfl (Finset.erase_insert hi) _ hA

/-! ### Heavy minors and events `E_{k, N, λ}` and `F_{j, N, λ}` -/

/-- A `k`-minor indexed by `A` is `λ`-heavy if `|Per(M_A)| ≥ λ` (`main.tex:304`). -/
def isHeavy {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m) (lam : ℝ)
    (A : Finset (Fin n)) (hA : A.card = k) : Prop :=
  lam ≤ ‖minorPermanent M k hk A hA‖

@[simp]
theorem isHeavy_iff {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m) (lam : ℝ)
    (A : Finset (Fin n)) (hA : A.card = k) :
    isHeavy M k hk lam A hA ↔ lam ≤ ‖minorPermanent M k hk A hA‖ := by
  rfl

/-- The number of `λ`-heavy `k × k` minors of `M` (`main.tex:304`). -/
def heavyMinorCount {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m) (lam : ℝ) : ℕ :=
  ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach.filter fun A ↦
    lam ≤ ‖minorPermanent M k hk A.val (Finset.mem_powersetCard.mp A.property).2‖).card

theorem heavyMinorCount_eq {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m)
    (lam : ℝ) :
    heavyMinorCount M k hk lam =
      ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach.filter fun A ↦
        lam ≤ ‖minorPermanent M k hk A.val (Finset.mem_powersetCard.mp A.property).2‖).card := by
  rfl

theorem heavyMinorCount_le_choose {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℂ) (k : ℕ) (hk : k ≤ m)
    (lam : ℝ) : heavyMinorCount M k hk lam ≤ Nat.choose n k := by
  unfold heavyMinorCount
  calc _ ≤ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach.card :=
        Finset.card_filter_le _ _
    _ = Nat.choose n k := by simp

/-- `heavyMinorCount` depends only on the first `k` rows of `M`. -/
theorem heavyMinorCount_prefixMatrix {m n k k' : ℕ} (hk : k ≤ k') (hk' : k' ≤ m)
    (M : Matrix (Fin m) (Fin n) ℂ) (lam : ℝ) :
    heavyMinorCount (prefixMatrix k' hk' M) k hk lam =
      heavyMinorCount M k (hk.trans hk') lam := by
  unfold heavyMinorCount
  congr 1

/-- Event `E_{k, N, λ}`: at least `N` (equivalently `⌈N⌉`) of the `k × k` minors of `M` are
`λ`-heavy (`main.tex:304`). -/
def eventE (n k : ℕ) (hk : k ≤ n) (N lam : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | N ≤ (heavyMinorCount M k hk lam : ℝ)}

@[simp]
theorem mem_eventE_iff {n k : ℕ} {hk : k ≤ n} {N lam : ℝ} {M : Matrix (Fin n) (Fin n) ℂ} :
    M ∈ eventE n k hk N lam ↔ N ≤ (heavyMinorCount M k hk lam : ℝ) := by
  rfl

/-- Prefix-matrix version of `E_{k, N, λ}` depending only on the first `k` rows. -/
def eventEPrefix (n k : ℕ) (N lam : ℝ) : Set (Matrix (Fin k) (Fin n) ℂ) :=
  {M₀ | N ≤ (heavyMinorCount M₀ k le_rfl lam : ℝ)}

@[simp]
theorem mem_eventEPrefix_iff {n k : ℕ} {N lam : ℝ} {M₀ : Matrix (Fin k) (Fin n) ℂ} :
    M₀ ∈ eventEPrefix n k N lam ↔ N ≤ (heavyMinorCount M₀ k le_rfl lam : ℝ) := by
  rfl

theorem eventE_eq_preimage_prefix (n k : ℕ) (hk : k ≤ n) (N lam : ℝ) :
    eventE n k hk N lam = prefixMatrix k hk ⁻¹' eventEPrefix n k N lam := by
  ext M
  simp only [eventE, eventEPrefix, Set.mem_preimage, Set.mem_ofPred_eq,
    heavyMinorCount_prefixMatrix]

theorem eventE_mono_N {n k : ℕ} {hk : k ≤ n} {N₁ N₂ lam : ℝ} (hN : N₁ ≤ N₂) :
    eventE n k hk N₂ lam ⊆ eventE n k hk N₁ lam :=
  fun _ hM ↦ hN.trans hM

theorem eventE_mono_lam {n k : ℕ} {hk : k ≤ n} {N lam₁ lam₂ : ℝ} (hlam : lam₁ ≤ lam₂) :
    eventE n k hk N lam₂ ⊆ eventE n k hk N lam₁ := by
  intro M hM
  change N ≤ (heavyMinorCount M k hk lam₂ : ℝ) at hM
  change N ≤ (heavyMinorCount M k hk lam₁ : ℝ)
  refine hM.trans ?_
  unfold heavyMinorCount
  refine Nat.cast_le.mpr (Finset.card_le_card fun A hA ↦ ?_)
  simp only [Finset.mem_filter, Finset.mem_attach, true_and] at hA ⊢
  exact hlam.trans hA

/-- Event `F_{j, N, λ}` (`main.tex:875-877`): there exist `N` `λ`-heavy `(n - j)`-minors
`A_1, ..., A_N` whose complements `[n] \ A_1, ..., [n] \ A_N` are pairwise disjoint. -/
def eventF (n j : ℕ) (N : ℕ) (lam : ℝ) : Set (Matrix (Fin n) (Fin n) ℂ) :=
  {M | ∃ (A : Fin N → Finset (Fin n)) (hcard : ∀ i, (A i).card = n - j),
    (∀ i, lam ≤ ‖minorPermanent M (n - j) (Nat.sub_le n j) (A i) (hcard i)‖) ∧
    Pairwise fun i₁ i₂ ↦ Disjoint (A i₁)ᶜ (A i₂)ᶜ}

/-- Prefix-matrix version of `F_{j, N, λ}` depending only on the first `n - j` rows. -/
def eventFPrefix (n j : ℕ) (N : ℕ) (lam : ℝ) : Set (Matrix (Fin (n - j)) (Fin n) ℂ) :=
  {M₀ | ∃ (A : Fin N → Finset (Fin n)) (hcard : ∀ i, (A i).card = n - j),
    (∀ i, lam ≤ ‖minorPermanent M₀ (n - j) le_rfl (A i) (hcard i)‖) ∧
    Pairwise fun i₁ i₂ ↦ Disjoint (A i₁)ᶜ (A i₂)ᶜ}

theorem mem_eventF_iff {n j N : ℕ} {lam : ℝ} {M : Matrix (Fin n) (Fin n) ℂ} :
    M ∈ eventF n j N lam ↔
      ∃ (A : Fin N → Finset (Fin n)) (hcard : ∀ i, (A i).card = n - j),
        (∀ i, lam ≤ ‖minorPermanent M (n - j) (Nat.sub_le n j) (A i) (hcard i)‖) ∧
        Pairwise fun i₁ i₂ ↦ Disjoint (A i₁)ᶜ (A i₂)ᶜ := by
  rfl

theorem mem_eventFPrefix_iff {n j N : ℕ} {lam : ℝ} {M₀ : Matrix (Fin (n - j)) (Fin n) ℂ} :
    M₀ ∈ eventFPrefix n j N lam ↔
      ∃ (A : Fin N → Finset (Fin n)) (hcard : ∀ i, (A i).card = n - j),
        (∀ i, lam ≤ ‖minorPermanent M₀ (n - j) le_rfl (A i) (hcard i)‖) ∧
        Pairwise fun i₁ i₂ ↦ Disjoint (A i₁)ᶜ (A i₂)ᶜ := by
  rfl

theorem eventF_eq_preimage_prefix (n j : ℕ) (N : ℕ) (lam : ℝ) :
    eventF n j N lam = prefixMatrix (n - j) (Nat.sub_le n j) ⁻¹' eventFPrefix n j N lam := by
  ext M
  simp only [eventF, eventFPrefix, Set.mem_preimage, Set.mem_ofPred_eq,
    minorPermanent_prefixMatrix]

/-! ### Permanent Anti-Concentration Conjecture (`conj:PACC` & `eq:PACC_original`) -/

/-- Conjecture 1 (`conj:PACC`, `main.tex:212-218`, Aaronson–Arkhipov):
there exists a positive bivariate polynomial `p` such that for all `n ≥ 1` and `δ > 0`,
`Pr_{M ~ 𝒢^{n × n}}(|Per(M)| < √(n!) / p(n, 1/δ)) < δ`. -/
def PermanentAntiConcentrationConjecture : Prop :=
  ∃ p : MvPolynomial (Fin 2) ℝ,
    (∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → 0 < MvPolynomial.eval ![(n : ℝ), δ⁻¹] p) ∧
    ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
      (ginibreComplex n n).real
        {M | ‖M.permanent‖ < Real.sqrt (Nat.factorial n) / MvPolynomial.eval ![(n : ℝ), δ⁻¹] p} <
        δ

/-- Equivalent power-law formulation (`eq:PACC_original`, `main.tex:220-224`):
there exist positive constants `C, D, β` such that for all `n ≥ 1` and `ε > 0`,
`Pr_{M ~ 𝒢^{n × n}}(|Per(M)| < ε √(n!)) < C n^D ε^β`. -/
def PermanentAntiConcentrationConjectureAlt : Prop :=
  ∃ C D β : ℝ, 0 < C ∧ 0 < D ∧ 0 < β ∧
    ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
      (ginibreComplex n n).real {M | ‖M.permanent‖ < ε * Real.sqrt (Nat.factorial n)} <
        C * (n : ℝ) ^ D * ε ^ β

/-- Characterization of `PermanentAntiConcentrationConjecture`. -/
theorem permanentAntiConcentrationConjecture_iff_exists :
    PermanentAntiConcentrationConjecture ↔
      ∃ p : MvPolynomial (Fin 2) ℝ,
        (∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ → 0 < MvPolynomial.eval ![(n : ℝ), δ⁻¹] p) ∧
        ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
          (ginibreComplex n n).real
            {M | ‖M.permanent‖ <
              Real.sqrt (Nat.factorial n) / MvPolynomial.eval ![(n : ℝ), δ⁻¹] p} < δ := by
  rfl

/-- Characterization of `PermanentAntiConcentrationConjectureAlt`. -/
theorem permanentAntiConcentrationConjectureAlt_iff_exists :
    PermanentAntiConcentrationConjectureAlt ↔
      ∃ C D β : ℝ, 0 < C ∧ 0 < D ∧ 0 < β ∧
        ∀ n : ℕ, 1 ≤ n → ∀ ε : ℝ, 0 < ε →
          (ginibreComplex n n).real {M | ‖M.permanent‖ < ε * Real.sqrt (Nat.factorial n)} <
            C * (n : ℝ) ^ D * ε ^ β := by
  rfl

/-! ### Measurability and continuity -/

@[fun_prop]
theorem continuous_prefixMatrix {m n : ℕ} (k : ℕ) (hk : k ≤ m) :
    Continuous (prefixMatrix (m := m) (n := n) k hk) := by
  apply continuous_matrix
  intro i j
  unfold prefixMatrix
  simp only [Matrix.of_apply]
  exact (continuous_apply j).comp
    (continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin m))

@[fun_prop]
theorem measurable_prefixMatrix {m n : ℕ} (k : ℕ) (hk : k ≤ m) :
    Measurable (prefixMatrix (m := m) (n := n) k hk) :=
  (continuous_prefixMatrix k hk).measurable

@[fun_prop]
theorem continuous_appendRow {k n : ℕ} :
    Continuous (fun p : Matrix (Fin k) (Fin n) ℂ × (Fin n → ℂ) ↦ appendRow p.1 p.2) := by
  apply continuous_matrix
  intro i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i
  · simp only [appendRow_last]
    exact (continuous_apply j).comp continuous_snd
  · simp only [appendRow_castSucc]
    exact ((continuous_apply j).comp
      (continuous_apply (i' : Fin k) : Continuous fun M : Matrix (Fin k) (Fin n) ℂ ↦ M i')).comp
      continuous_fst

@[fun_prop]
theorem measurable_appendRow {k n : ℕ} :
    Measurable (fun p : Matrix (Fin k) (Fin n) ℂ × (Fin n → ℂ) ↦ appendRow p.1 p.2) :=
  continuous_appendRow.measurable

@[fun_prop]
theorem continuous_permanent {n : ℕ} :
    Continuous (Matrix.permanent : Matrix (Fin n) (Fin n) ℂ → ℂ) := by
  unfold Matrix.permanent
  fun_prop

@[fun_prop]
theorem measurable_permanent {n : ℕ} :
    Measurable (Matrix.permanent : Matrix (Fin n) (Fin n) ℂ → ℂ) :=
  continuous_permanent.measurable

@[fun_prop]
theorem continuous_minorPermanent {m n : ℕ} (k : ℕ) (hk : k ≤ m)
    (A : Finset (Fin n)) (hA : A.card = k) :
    Continuous (fun M : Matrix (Fin m) (Fin n) ℂ ↦ minorPermanent M k hk A hA) := by
  unfold minorPermanent minorMatrix
  refine continuous_permanent.comp (continuous_matrix fun i j ↦ ?_)
  exact (continuous_apply ((A.orderIsoOfFin hA) j).val).comp
    (continuous_apply (⟨i.val, lt_of_lt_of_le i.isLt hk⟩ : Fin m))

@[fun_prop]
theorem measurable_minorPermanent {m n : ℕ} (k : ℕ) (hk : k ≤ m)
    (A : Finset (Fin n)) (hA : A.card = k) :
    Measurable (fun M : Matrix (Fin m) (Fin n) ℂ ↦ minorPermanent M k hk A hA) :=
  (continuous_minorPermanent k hk A hA).measurable

@[fun_prop]
theorem measurable_heavyMinorCount {m n : ℕ} (k : ℕ) (hk : k ≤ m) (lam : ℝ) :
    Measurable (fun M : Matrix (Fin m) (Fin n) ℂ ↦ heavyMinorCount M k hk lam) := by
  have hsum : (fun M : Matrix (Fin m) (Fin n) ℂ ↦ heavyMinorCount M k hk lam) =
      fun M ↦ ∑ A ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
        if lam ≤ ‖minorPermanent M k hk A.val
          (Finset.mem_powersetCard.mp A.property).2‖ then 1 else 0 := by
    funext M
    simp [heavyMinorCount, Finset.sum_boole]
  rw [hsum]
  refine Finset.measurable_sum _ fun A _ ↦ ?_
  refine Measurable.ite ?_ measurable_const measurable_const
  exact measurableSet_le measurable_const
    (continuous_norm.measurable.comp (measurable_minorPermanent k hk A.val _))

@[measurability]
theorem measurableSet_eventEPrefix (n k : ℕ) (N lam : ℝ) :
    MeasurableSet (eventEPrefix n k N lam) :=
  measurableSet_le measurable_const
    ((measurable_from_top : Measurable (Nat.cast : ℕ → ℝ)).comp
      (measurable_heavyMinorCount k le_rfl lam))

@[measurability]
theorem measurableSet_eventE (n k : ℕ) (hk : k ≤ n) (N lam : ℝ) :
    MeasurableSet (eventE n k hk N lam) := by
  rw [eventE_eq_preimage_prefix]
  exact measurableSet_eventEPrefix n k N lam |>.preimage (measurable_prefixMatrix k hk)

@[measurability]
theorem measurableSet_eventFPrefix (n j : ℕ) (N : ℕ) (lam : ℝ) :
    MeasurableSet (eventFPrefix n j N lam) := by
  have hset : eventFPrefix n j N lam =
      ⋃ (A : Fin N → Finset (Fin n))
        (_ : (∀ i, (A i).card = n - j) ∧ Pairwise fun i₁ i₂ ↦ Disjoint (A i₁)ᶜ (A i₂)ᶜ),
        ⋂ (i : Fin N), {M₀ : Matrix (Fin (n - j)) (Fin n) ℂ |
          ∀ h : (A i).card = n - j, lam ≤ ‖minorPermanent M₀ (n - j) le_rfl (A i) h‖} := by
    ext M₀
    simp only [eventFPrefix, Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter]
    constructor
    · rintro ⟨A, hcard, hheavy, hdisj⟩
      exact ⟨A, ⟨hcard, hdisj⟩, fun i _ ↦ hheavy i⟩
    · rintro ⟨A, ⟨hcard, hdisj⟩, hheavy⟩
      exact ⟨A, hcard, fun i ↦ hheavy i (hcard i), hdisj⟩
  rw [hset]
  refine MeasurableSet.iUnion fun A ↦ MeasurableSet.iUnion fun hA ↦ MeasurableSet.iInter fun i ↦ ?_
  have heq :
      {M₀ : Matrix (Fin (n - j)) (Fin n) ℂ |
        ∀ h : (A i).card = n - j, lam ≤ ‖minorPermanent M₀ (n - j) le_rfl (A i) h‖} =
      {M₀ : Matrix (Fin (n - j)) (Fin n) ℂ |
        lam ≤ ‖minorPermanent M₀ (n - j) le_rfl (A i) (hA.1 i)‖} := by
    ext M₀; simp [hA.1 i]
  rw [heq]
  exact measurableSet_le measurable_const
    (continuous_norm.measurable.comp (measurable_minorPermanent (n - j) le_rfl (A i) (hA.1 i)))

@[measurability]
theorem measurableSet_eventF (n j : ℕ) (N : ℕ) (lam : ℝ) :
    MeasurableSet (eventF n j N lam) := by
  rw [eventF_eq_preimage_prefix]
  exact measurableSet_eventFPrefix n j N lam |>.preimage
    (measurable_prefixMatrix (n - j) (Nat.sub_le n j))

/-! ### Measure-preserving row and column decompositions of `ginibreComplex` -/

private theorem measurable_matrix_of {m n : ℕ} :
    Measurable (Matrix.of : (Fin m → Fin n → ℂ) → Matrix (Fin m) (Fin n) ℂ) :=
  (Matrix.ofMeasurableEquiv (Fin m) (Fin n) ℂ).measurable

/-- `ginibreComplex m n` is the pushforward of `Measure.pi (fun _ : Fin m ↦ rowVector n)`
under `Matrix.of`. -/
theorem ginibreComplex_eq_map_pi_rows (m n : ℕ) :
    ginibreComplex m n = (Measure.pi fun _ : Fin m ↦ rowVector n).map Matrix.of := by
  rw [ginibreComplex_def]
  have hcurry := (TauCeti.measurePreserving_curry
    (fun (_ : Fin m) (_ : Fin n) ↦ properComplexGaussianScalar)).map_eq
  rw [← hcurry,
    Measure.map_map measurable_matrix_of (MeasurableEquiv.curry (Fin m) (Fin n) ℂ).measurable]
  congr 1

/-- Restricting a complex Ginibre matrix to its first `k` rows preserves the complex Ginibre
law. -/
theorem measurePreserving_prefixMatrix {m n : ℕ} (k : ℕ) (hk : k ≤ m) :
    MeasurePreserving (prefixMatrix (m := m) (n := n) k hk)
      (ginibreComplex m n) (ginibreComplex k n) := by
  refine ⟨measurable_prefixMatrix k hk, ?_⟩
  rw [ginibreComplex_eq_map_pi_rows m n, ginibreComplex_eq_map_pi_rows k n,
    Measure.map_map (measurable_prefixMatrix k hk) measurable_matrix_of]
  let emb : Fin k ↪ Fin m :=
    ⟨fun i ↦ ⟨i.val, lt_of_lt_of_le i.isLt hk⟩,
      fun _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h)⟩
  have hmp := (TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin m ↦ rowVector n) emb).map_eq
  rw [← hmp, Measure.map_map measurable_matrix_of (by fun_prop)]
  congr 1

/-- Appending an independent complex Gaussian row to a `k × n` complex Ginibre matrix yields
a `(k + 1) × n` complex Ginibre matrix. -/
theorem measurePreserving_appendRow (k n : ℕ) :
    MeasurePreserving (fun p : Matrix (Fin k) (Fin n) ℂ × (Fin n → ℂ) ↦ appendRow p.1 p.2)
      ((ginibreComplex k n).prod (rowVector n)) (ginibreComplex (k + 1) n) := by
  refine ⟨measurable_appendRow, ?_⟩
  have hpi :
      MeasurePreserving
        (fun p : (Fin k → Fin n → ℂ) × (Fin n → ℂ) ↦ Fin.snoc p.1 p.2)
        ((Measure.pi fun _ : Fin k ↦ rowVector n).prod (rowVector n))
        (Measure.pi fun _ : Fin (k + 1) ↦ rowVector n) := by
    have hswap := Measure.measurePreserving_swap
      (μ := Measure.pi fun _ : Fin k ↦ rowVector n) (ν := rowVector n)
    have hsucc := (measurePreserving_piFinSuccAbove
      (fun _ : Fin (k + 1) ↦ rowVector n) (Fin.last k)).symm
    have hcomp := hsucc.comp hswap
    have hfun : (MeasurableEquiv.piFinSuccAbove
        (fun _ : Fin (k + 1) ↦ Fin n → ℂ) (Fin.last k)).symm ∘ Prod.swap =
        fun p : (Fin k → Fin n → ℂ) × (Fin n → ℂ) ↦ Fin.snoc p.1 p.2 := by
      funext ⟨f, x⟩
      funext i
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [MeasurableEquiv.piFinSuccAbove_symm_apply]
    rwa [hfun] at hcomp
  rw [ginibreComplex_eq_map_pi_rows k n, ginibreComplex_eq_map_pi_rows (k + 1) n,
    ← hpi.map_eq]
  have hprod :
      ((Measure.pi fun _ : Fin k ↦ rowVector n).map Matrix.of).prod (rowVector n) =
        ((Measure.pi fun _ : Fin k ↦ rowVector n).prod (rowVector n)).map
          (Prod.map Matrix.of id) := by
    rw [← Measure.map_prod_map _ _ measurable_matrix_of measurable_id, Measure.map_id]
  rw [hprod,
    Measure.map_map measurable_appendRow (measurable_matrix_of.prodMap measurable_id),
    Measure.map_map measurable_matrix_of hpi.measurable]
  congr 1

/-- Permuting the columns of a complex Ginibre matrix preserves its law. -/
theorem measurePreserving_submatrix_perm (m n : ℕ) (σ : Perm (Fin n)) :
    MeasurePreserving (fun M : Matrix (Fin m) (Fin n) ℂ ↦ M.submatrix id σ)
      (ginibreComplex m n) (ginibreComplex m n) := by
  have hmeas : Measurable (fun M : Matrix (Fin m) (Fin n) ℂ ↦ M.submatrix id σ) :=
    (continuous_matrix fun i j ↦
      (continuous_apply (σ j)).comp (continuous_apply i)).measurable
  have hreshape : Measurable
      (fun z : Fin m × Fin n → ℂ ↦ Matrix.of fun i j ↦ z (i, j)) :=
    measurable_matrix_of.comp measurable_curry
  refine ⟨hmeas, ?_⟩
  rw [ginibreComplex_def, Measure.map_map hmeas hreshape]
  let emb : Fin m × Fin n ≃ Fin m × Fin n := (Equiv.refl (Fin m)).prodCongr σ
  have hmp := (TauCeti.measurePreserving_pi_comp_embedding
    (fun _ : Fin m × Fin n ↦ properComplexGaussianScalar) emb.toEmbedding).map_eq
  rw [← hmp, Measure.map_map hreshape (by fun_prop)]
  congr 1

/-- **Row-exposure Fubini transition lemma**: if `A` depends only on the first `k` rows,
`B` depends only on the first `k + 1` rows, and for every `M₀ ∈ A` the probability over the
`(k + 1)`-th row `x ~ rowVector n` that `appendRow M₀ x ∈ B` is at least `p`, then
`Pr(A ∩ B) ≥ p * Pr(A)`. -/
theorem measureReal_inter_ge_of_row_bound {n k : ℕ} (hk : k + 1 ≤ n)
    {A : Set (Matrix (Fin k) (Fin n) ℂ)} {B : Set (Matrix (Fin (k + 1)) (Fin n) ℂ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {p : ℝ} (hp : 0 ≤ p)
    (hstep : ∀ M₀ ∈ A, p ≤ (rowVector n).real {x | appendRow M₀ x ∈ B}) :
    p * (ginibreComplex n n).real (prefixMatrix k (Nat.le_of_succ_le hk) ⁻¹' A) ≤
      (ginibreComplex n n).real
        ((prefixMatrix k (Nat.le_of_succ_le hk) ⁻¹' A) ∩ (prefixMatrix (k + 1) hk ⁻¹' B)) := by
  have hpreA :
      (ginibreComplex n n).real (prefixMatrix k (Nat.le_of_succ_le hk) ⁻¹' A) =
        (ginibreComplex k n).real A := by
    rw [measureReal_def, measureReal_def,
      (measurePreserving_prefixMatrix k (Nat.le_of_succ_le hk)).measure_preimage
        hA.nullMeasurableSet]
  have hpreAB :
      (ginibreComplex n n).real
        ((prefixMatrix k (Nat.le_of_succ_le hk) ⁻¹' A) ∩ (prefixMatrix (k + 1) hk ⁻¹' B)) =
      (ginibreComplex (k + 1) n).real
        ((prefixMatrix k (Nat.le_succ k) ⁻¹' A) ∩ B) := by
    have heq :
        (prefixMatrix k (Nat.le_of_succ_le hk) ⁻¹' A) ∩ (prefixMatrix (k + 1) hk ⁻¹' B) =
          prefixMatrix (k + 1) hk ⁻¹' ((prefixMatrix k (Nat.le_succ k) ⁻¹' A) ∩ B) := by
      ext M
      simp [prefixMatrix_prefixMatrix]
    rw [heq, measureReal_def, measureReal_def,
      (measurePreserving_prefixMatrix (k + 1) hk).measure_preimage
        ((hA.preimage (measurable_prefixMatrix k (Nat.le_succ k))).inter hB).nullMeasurableSet]
  rw [hpreA, hpreAB]
  have hS : MeasurableSet ((prefixMatrix k (Nat.le_succ k) ⁻¹' A) ∩ B) :=
    (hA.preimage (measurable_prefixMatrix k (Nat.le_succ k))).inter hB
  have happ :
      ginibreComplex (k + 1) n ((prefixMatrix k (Nat.le_succ k) ⁻¹' A) ∩ B) =
        ∫⁻ M₀, rowVector n {x | M₀ ∈ A ∧ appendRow M₀ x ∈ B} ∂ginibreComplex k n := by
    rw [← (measurePreserving_appendRow k n).measure_preimage hS.nullMeasurableSet,
      Measure.prod_apply (hS.preimage measurable_appendRow)]
    refine lintegral_congr fun M₀ ↦ ?_
    congr 1
    ext x
    simp [Set.mem_preimage, prefixMatrix_appendRow]
  have hle :
      ENNReal.ofReal p * ginibreComplex k n A ≤
        ginibreComplex (k + 1) n ((prefixMatrix k (Nat.le_succ k) ⁻¹' A) ∩ B) := by
    rw [happ, ← lintegral_indicator_const hA]
    refine lintegral_mono fun M₀ ↦ ?_
    by_cases hM₀ : M₀ ∈ A
    · simp only [Set.indicator_of_mem hM₀, hM₀, true_and]
      have h1 := hstep M₀ hM₀
      rw [measureReal_def] at h1
      calc ENNReal.ofReal p ≤ ENNReal.ofReal (rowVector n {x | appendRow M₀ x ∈ B}).toReal :=
            ENNReal.ofReal_le_ofReal h1
        _ = rowVector n {x | appendRow M₀ x ∈ B} :=
            ENNReal.ofReal_toReal (measure_ne_top _ _)
    · simp [Set.indicator_of_notMem hM₀]
  have htoReal := ENNReal.toReal_mono (measure_ne_top _ _) hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hp] at htoReal
  simpa [measureReal_def] using htoReal

/-- Conditional probability corollary of `measureReal_inter_ge_of_row_bound`: when the
conditioning event has positive measure, `Pr(B | A) ≥ p`. -/
theorem cond_ge_of_row_bound {n k : ℕ} (hk : k + 1 ≤ n)
    {A : Set (Matrix (Fin k) (Fin n) ℂ)} {B : Set (Matrix (Fin (k + 1)) (Fin n) ℂ)}
    (hA : MeasurableSet A) (hB : MeasurableSet B) {p : ℝ} (hp : 0 ≤ p)
    (hpos : 0 < (ginibreComplex n n).real (prefixMatrix k (Nat.le_of_succ_le hk) ⁻¹' A))
    (hstep : ∀ M₀ ∈ A, p ≤ (rowVector n).real {x | appendRow M₀ x ∈ B}) :
    p ≤ ((ginibreComplex n n)[prefixMatrix (k + 1) hk ⁻¹' B |
      prefixMatrix k (Nat.le_of_succ_le hk) ⁻¹' A]).toReal := by
  have hmain := measureReal_inter_ge_of_row_bound hk hA hB hp hstep
  rw [cond_apply (hA.preimage (measurable_prefixMatrix k (Nat.le_of_succ_le hk))),
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  rw [measureReal_def] at hpos hmain
  rw [← div_eq_inv_mul, le_div_iff₀ hpos]
  exact hmain

/-- `eventE n k hk N lam` has strictly positive `ginibreComplex n n` probability whenever
`N ≤ Nat.choose n k` (for `1 ≤ k ≤ n`). -/
theorem measureReal_eventE_pos {n k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ n) {N lam : ℝ}
    (hN : N ≤ (Nat.choose n k : ℝ)) :
    0 < (ginibreComplex n n).real (eventE n k hk N lam) := by
  let C : ℝ := max 1 (|lam| + 1)
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCpos : 0 < C := lt_of_lt_of_le zero_lt_one hC1
  let M₀ : Matrix (Fin n) (Fin n) ℂ := Matrix.of fun _ _ ↦ (C : ℂ)
  have hM₀_perm : ∀ (A : Finset (Fin n)) (hA : A.card = k),
      ‖minorPermanent M₀ k hk A hA‖ = (Nat.factorial k : ℝ) * C ^ k := by
    intro A hA
    have hmat : minorMatrix M₀ k hk A hA = Matrix.of fun _ _ : Fin k ↦ (C : ℂ) := by
      ext i j; rfl
    unfold minorPermanent
    rw [hmat, Matrix.permanent]
    have hprod : (∏ _ : Fin k, (C : ℂ)) = (C : ℂ) ^ k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [Matrix.of_apply, hprod, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    rw [norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_real, Real.norm_of_nonneg hCpos.le]
  have hstrict : ∀ (A : Finset (Fin n)) (hA : A.card = k),
      lam < ‖minorPermanent M₀ k hk A hA‖ := by
    intro A hA
    rw [hM₀_perm A hA]
    have hfac : (1 : ℝ) ≤ Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
    have hpow : C ≤ C ^ k := by
      simpa using pow_le_pow_right₀ hC1 hk1
    have hlamC : lam < C :=
      lt_of_le_of_lt (le_abs_self lam) (lt_of_lt_of_le (lt_add_one _) (le_max_right _ _))
    calc lam < C := hlamC
      _ ≤ 1 * C ^ k := by linarith
      _ ≤ (Nat.factorial k : ℝ) * C ^ k := mul_le_mul_of_nonneg_right hfac (pow_nonneg hCpos.le k)
  let U : Set (Matrix (Fin n) (Fin n) ℂ) :=
    ⋂ A ∈ (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach,
      {M | lam < ‖minorPermanent M k hk A.val (Finset.mem_powersetCard.mp A.property).2‖}
  have hU_open : IsOpen U :=
    isOpen_biInter_finset fun A _ ↦
      isOpen_lt continuous_const
        (continuous_norm.comp (continuous_minorPermanent k hk A.val _))
  have hM₀_mem : M₀ ∈ U := by
    simp only [U, Set.mem_iInter]
    intro A _
    exact hstrict A.val _
  have hU_sub : U ⊆ eventE n k hk N lam := by
    intro M hM
    simp only [eventE, Set.mem_ofPred_eq]
    have hfilt :
        ((Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach.filter fun A ↦
          lam ≤ ‖minorPermanent M k hk A.val (Finset.mem_powersetCard.mp A.property).2‖) =
        (Finset.powersetCard k (Finset.univ : Finset (Fin n))).attach := by
      refine Finset.filter_true_of_mem fun A hA ↦ ?_
      have := Set.mem_iInter.mp (Set.mem_iInter.mp hM A) hA
      exact le_of_lt this
    have hcard : heavyMinorCount M k hk lam = Nat.choose n k := by
      unfold heavyMinorCount
      rw [hfilt, Finset.card_attach, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    exact hN
  have hM₀_supp : M₀ ∈ (ginibreComplex n n).support := by
    rw [support_ginibreComplex]
    trivial
  have hU_pos : 0 < ginibreComplex n n U := by
    by_contra h0
    have hzero : ginibreComplex n n U = 0 := le_antisymm (not_lt.mp h0) zero_le
    have hfreq := Measure.mem_support_iff.mp hM₀_supp
    have hev : ∀ᶠ u in (nhds M₀).smallSets, ¬ (0 < ginibreComplex n n u) :=
      Filter.eventually_smallSets.mpr ⟨U, hU_open.mem_nhds hM₀_mem, fun u hu ↦ by
        rw [not_lt]
        exact (measure_mono hu).trans hzero.le⟩
    exact hfreq hev
  have hE_pos : 0 < ginibreComplex n n (eventE n k hk N lam) :=
    lt_of_lt_of_le hU_pos (measure_mono hU_sub)
  rw [measureReal_def]
  exact ENNReal.toReal_pos hE_pos.ne' (measure_ne_top _ _)

end Papers.arxiv_2607_22088
