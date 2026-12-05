module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Valorani, "The Algebra of Units: From
   Buckingham's Pi-grec Theorem to Latent-Variable Learning", arXiv:2606.16737 (v1),
   https://arxiv.org/abs/2606.16737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Papers.arxiv_2606_16737.Basic
public import Papers.arxiv_2606_16737.IntegerLattice
public import Papers.arxiv_2606_16737.SVDRecovery
import Mathlib.Data.Fin.VecNotation
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Turbomachinery Test Case and Complete Integer-Lattice Catalogue

This module formalizes Section 7 (`sec:testcase`) and Appendix B (`app:lattice_full`, Table B.1)
of `arXiv:2606.16737v1` (`paper_archiv.tex`), under standard Lean
axioms:

1. **Dimensional structure (`ssec:dimstructure`)**: the $5 \times 2$ dimensional exponent matrix
   `turboAlpha` for $(Q, H, N, D, a)$ in base units $(L, T)$, unimodularity of the repeating
   variable block $\{N, D\}$, exact subspace dimensions ($\dim \ker(\alpha^T) = 3$,
   $\dim \mathrm{col}(\alpha) = 2$), monomial identities for $\varphi$, $\psi$, and $\mathrm{Ma}$,
   pairwise non-orthogonality and the resulting impossibility of orthogonal rotation alignment,
   Buckingham $\mathbb{Z}$-basis characterization, and the $H/a^2$ equivalence remark.
2. **Synthetic performance map (`ssec:perfmap`)**: the compressor performance map
   $\psi(\varphi, \mathrm{Ma})$ and its qualitative compressibility properties on
   $\mathrm{Ma} \in [0.20, 0.65]$.
3. **Gauge-variation data generation (`ssec:datagen`) and non-vacuity witness**: logarithmic
   decomposition of physical realizations, the repaired within-cluster deviation factorization
   $\Delta Y = \Delta G\,\alpha^T$, and a concrete 3-row single-cluster dataset in the paper's
   operating domain instantiating `HasGaugeVariation` and exact within-cluster SVD recovery.
4. **Full integer-lattice catalogue (`ssec:latticeresults`, Table B.1)**: complete enumeration of
   all 69 canonical primitive lattice vectors in $[-4, 4]^5$, exact characterization of the
   repeating-variable filter selecting $\{\mathrm{Ma}, \psi, \varphi\}$, unique condition-(a)
   rejection of $H/a^2$, and 65 condition-(b) rejections.
-/

public section

namespace Papers.arxiv_2606_16737

open scoped RealInnerProductSpace Matrix

section PrivateFinHelpers

private lemma fin2_forall {P : Fin 2 → Prop} (h0 : P 0) (h1 : P 1) : ∀ j : Fin 2, P j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1

private lemma fin5_forall {P : Fin 5 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) : ∀ j : Fin 5, P j := by
  intro j
  fin_cases j
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

private lemma fin5_eq_cases (j : Fin 5) : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  fin_cases j <;> simp

private lemma vec5_eval_0 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → α) 0 = a₀ := rfl

private lemma vec5_eval_1 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → α) 1 = a₁ := rfl

private lemma vec5_eval_2 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → α) 2 = a₂ := rfl

private lemma vec5_eval_3 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → α) 3 = a₃ := rfl

private lemma vec5_eval_4 {α : Type*} (a₀ a₁ a₂ a₃ a₄ : α) :
    (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → α) 4 = a₄ := rfl

private lemma vec3_eval_0 {α : Type*} (a₀ a₁ a₂ : α) : (![a₀, a₁, a₂] : Fin 3 → α) 0 = a₀ := rfl
private lemma vec3_eval_1 {α : Type*} (a₀ a₁ a₂ : α) : (![a₀, a₁, a₂] : Fin 3 → α) 1 = a₁ := rfl
private lemma vec3_eval_2 {α : Type*} (a₀ a₁ a₂ : α) : (![a₀, a₁, a₂] : Fin 3 → α) 2 = a₂ := rfl

private lemma vec2_eval_0 {α : Type*} (a₀ a₁ : α) : (![a₀, a₁] : Fin 2 → α) 0 = a₀ := rfl
private lemma vec2_eval_1 {α : Type*} (a₀ a₁ : α) : (![a₀, a₁] : Fin 2 → α) 1 = a₁ := rfl

end PrivateFinHelpers

section DimensionalStructure

/-- The $5 \times 2$ integer dimensional exponent matrix for the turbomachinery variables
$(Q, H, N, D, a)$ in base units $(L, T)$. -/
def turboAlpha : Matrix (Fin 5) (Fin 2) ℤ :=
  Matrix.of fun i j ↦
    match i with
    | ⟨0, _⟩ => (![3, -1] : Fin 2 → ℤ) j
    | ⟨1, _⟩ => (![2, -2] : Fin 2 → ℤ) j
    | ⟨2, _⟩ => (![0, -1] : Fin 2 → ℤ) j
    | ⟨3, _⟩ => (![1, 0] : Fin 2 → ℤ) j
    | ⟨4, _⟩ => (![1, -1] : Fin 2 → ℤ) j

theorem turboAlpha_def :
    turboAlpha = Matrix.of fun i j ↦
      match i with
      | ⟨0, _⟩ => (![3, -1] : Fin 2 → ℤ) j
      | ⟨1, _⟩ => (![2, -2] : Fin 2 → ℤ) j
      | ⟨2, _⟩ => (![0, -1] : Fin 2 → ℤ) j
      | ⟨3, _⟩ => (![1, 0] : Fin 2 → ℤ) j
      | ⟨4, _⟩ => (![1, -1] : Fin 2 → ℤ) j := by rfl

@[simp]
theorem turboAlpha_apply (i : Fin 5) (j : Fin 2) :
    turboAlpha i j =
      match i with
      | ⟨0, _⟩ => (![3, -1] : Fin 2 → ℤ) j
      | ⟨1, _⟩ => (![2, -2] : Fin 2 → ℤ) j
      | ⟨2, _⟩ => (![0, -1] : Fin 2 → ℤ) j
      | ⟨3, _⟩ => (![1, 0] : Fin 2 → ℤ) j
      | ⟨4, _⟩ => (![1, -1] : Fin 2 → ℤ) j := by rfl

/-- Real-valued turbomachinery dimensional exponent matrix `intToRealMatrix turboAlpha`. -/
def turboAlphaReal : Matrix (Fin 5) (Fin 2) ℝ :=
  intToRealMatrix turboAlpha

theorem turboAlphaReal_def : turboAlphaReal = intToRealMatrix turboAlpha := by rfl

@[simp]
theorem turboAlphaReal_apply (i : Fin 5) (j : Fin 2) :
    turboAlphaReal i j =
      match i with
      | ⟨0, _⟩ => (![3, -1] : Fin 2 → ℝ) j
      | ⟨1, _⟩ => (![2, -2] : Fin 2 → ℝ) j
      | ⟨2, _⟩ => (![0, -1] : Fin 2 → ℝ) j
      | ⟨3, _⟩ => (![1, 0] : Fin 2 → ℝ) j
      | ⟨4, _⟩ => (![1, -1] : Fin 2 → ℝ) j := by
  fin_cases i <;> fin_cases j <;> simp [turboAlphaReal_def]

/-- Embedding of the two repeating variables $N$ (index `2`) and $D$ (index `3`) into `Fin 5`. -/
def turboRepeatingIdx : Fin 2 ↪ Fin 5 :=
  ⟨fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3, by decide⟩

theorem turboRepeatingIdx_def :
    turboRepeatingIdx = ⟨fun | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3, by decide⟩ := by rfl

@[simp]
theorem turboRepeatingIdx_apply (i : Fin 2) :
    turboRepeatingIdx i = match i with | ⟨0, _⟩ => 2 | ⟨1, _⟩ => 3 := by rfl

/-- Finset of repeating variable indices $\{N, D\} = \{2, 3\} \subseteq \mathrm{Fin}\,5$. -/
def turboRepeatingSet : Finset (Fin 5) :=
  Finset.univ.map turboRepeatingIdx

theorem turboRepeatingSet_def : turboRepeatingSet = Finset.univ.map turboRepeatingIdx := by rfl

/-- Explicit element characterization of the repeating-variable set `{2, 3}`. -/
theorem turboRepeatingSet_eq : turboRepeatingSet = {2, 3} := by
  ext j
  fin_cases j <;> decide

/-- Integer exponent vector for the flow coefficient $\varphi = Q / (N D^3)$. -/
def aPhi : Fin 5 → ℤ := ![1, 0, -1, -3, 0]

theorem aPhi_def : aPhi = ![1, 0, -1, -3, 0] := by rfl

@[simp]
theorem aPhi_apply (j : Fin 5) : aPhi j = (![1, 0, -1, -3, 0] : Fin 5 → ℤ) j := by rfl

theorem aPhi_zero : aPhi 0 = 1 := by rfl
theorem aPhi_one : aPhi 1 = 0 := by rfl
theorem aPhi_two : aPhi 2 = -1 := by rfl
theorem aPhi_three : aPhi 3 = -3 := by rfl
theorem aPhi_four : aPhi 4 = 0 := by rfl

/-- Integer exponent vector for the head coefficient $\psi = H / (N^2 D^2)$. -/
def aPsi : Fin 5 → ℤ := ![0, 1, -2, -2, 0]

theorem aPsi_def : aPsi = ![0, 1, -2, -2, 0] := by rfl

@[simp]
theorem aPsi_apply (j : Fin 5) : aPsi j = (![0, 1, -2, -2, 0] : Fin 5 → ℤ) j := by rfl

theorem aPsi_zero : aPsi 0 = 0 := by rfl
theorem aPsi_one : aPsi 1 = 1 := by rfl
theorem aPsi_two : aPsi 2 = -2 := by rfl
theorem aPsi_three : aPsi 3 = -2 := by rfl
theorem aPsi_four : aPsi 4 = 0 := by rfl

/-- Integer exponent vector for the machine Mach number $\mathrm{Ma} = N D / a$. -/
def aMa : Fin 5 → ℤ := ![0, 0, 1, 1, -1]

theorem aMa_def : aMa = ![0, 0, 1, 1, -1] := by rfl

@[simp]
theorem aMa_apply (j : Fin 5) : aMa j = (![0, 0, 1, 1, -1] : Fin 5 → ℤ) j := by rfl

theorem aMa_zero : aMa 0 = 0 := by rfl
theorem aMa_one : aMa 1 = 0 := by rfl
theorem aMa_two : aMa 2 = 1 := by rfl
theorem aMa_three : aMa 3 = 1 := by rfl
theorem aMa_four : aMa 4 = -1 := by rfl

/-- Integer exponent vector for the alternative dimensionless head group
$H / a^2 = \psi \cdot \mathrm{Ma}^2$. -/
def aHOverASq : Fin 5 → ℤ := ![0, 1, 0, 0, -2]

theorem aHOverASq_def : aHOverASq = ![0, 1, 0, 0, -2] := by rfl

@[simp]
theorem aHOverASq_apply (j : Fin 5) : aHOverASq j = (![0, 1, 0, 0, -2] : Fin 5 → ℤ) j := by rfl

theorem aHOverASq_zero : aHOverASq 0 = 0 := by rfl
theorem aHOverASq_one : aHOverASq 1 = 1 := by rfl
theorem aHOverASq_two : aHOverASq 2 = 0 := by rfl
theorem aHOverASq_three : aHOverASq 3 = 0 := by rfl
theorem aHOverASq_four : aHOverASq 4 = -2 := by rfl

/-- The $2 \times 2$ repeating-variable submatrix for $\{N, D\}$ has determinant `1`. -/
theorem det_turboRepeatingBlock_eq_one :
    (turboAlpha.submatrix turboRepeatingIdx id).det = 1 := by
  rw [Matrix.det_fin_two]
  decide

/-- The repeating-variable submatrix for $\{N, D\}$ is unimodular. -/
theorem isUnit_det_turboRepeatingBlock :
    IsUnit (turboAlpha.submatrix turboRepeatingIdx id).det := by
  rw [det_turboRepeatingBlock_eq_one]
  exact isUnit_one

/-- The turbomachinery dimensional exponent matrix has full column rank `2`. -/
theorem rank_turboAlphaReal : turboAlphaReal.rank = 2 := by
  have hker : LinearMap.ker turboAlphaReal.toEuclideanLin = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 2) hx
    have h3 := congrArg (fun v : EuclideanSpace ℝ (Fin 5) ↦ v 3) hx
    simp only [toEuclideanLin_apply_coord, Fin.sum_univ_two, turboAlphaReal_apply,
      vec2_eval_0, vec2_eval_1, PiLp.zero_apply] at h2 h3
    ext j
    revert j
    refine fin2_forall ?_ ?_
    · simp only [PiLp.zero_apply]; linarith
    · simp only [PiLp.zero_apply]; linarith
  have hrn := LinearMap.finrank_range_add_finrank_ker turboAlphaReal.toEuclideanLin
  rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin,
    ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hrn
  exact hrn

/-- The turbomachinery $\Pi$-group subspace $\ker(\alpha^T) \subseteq \mathbb{R}^5$ has
dimension `3`. -/
theorem finrank_piSubspace_turbo :
    Module.finrank ℝ (piSubspace turboAlphaReal) = 3 := by
  rw [finrank_piSubspace_of_fullRank rank_turboAlphaReal]

/-- The turbomachinery gauge subspace $\mathrm{col}(\alpha) \subseteq \mathbb{R}^5$ has
dimension `2`. -/
theorem finrank_gaugeSubspace_turbo :
    Module.finrank ℝ (gaugeSubspace turboAlphaReal) = 2 := by
  rw [finrank_gaugeSubspace_of_fullRank rank_turboAlphaReal]

/-- The flow-coefficient exponent vector lies in `integerLattice turboAlpha`. -/
theorem aPhi_mem_integerLattice : aPhi ∈ integerLattice turboAlpha := by
  rw [mem_integerLattice_iff]
  ext i
  fin_cases i <;> decide

/-- The head-coefficient exponent vector lies in `integerLattice turboAlpha`. -/
theorem aPsi_mem_integerLattice : aPsi ∈ integerLattice turboAlpha := by
  rw [mem_integerLattice_iff]
  ext i
  fin_cases i <;> decide

/-- The machine Mach-number exponent vector lies in `integerLattice turboAlpha`. -/
theorem aMa_mem_integerLattice : aMa ∈ integerLattice turboAlpha := by
  rw [mem_integerLattice_iff]
  ext i
  fin_cases i <;> decide

/-- The alternative head-group exponent vector $H/a^2$ lies in `integerLattice turboAlpha`. -/
theorem aHOverASq_mem_integerLattice : aHOverASq ∈ integerLattice turboAlpha := by
  rw [mem_integerLattice_iff]
  ext i
  fin_cases i <;> decide

/-- Monomial evaluation for the flow coefficient: $\Pi(a_\varphi, q) = Q / (N D^3)$. -/
theorem monomial_aPhi {Q H N D a : ℝ} (hq : IsPosVec ![Q, H, N, D, a]) :
    monomial (fun j ↦ (aPhi j : ℝ)) ![Q, H, N, D, a] = Q / (N * D ^ 3) := by
  have hN : 0 < N := (isPosVec_iff _).mp hq 2
  have hD : 0 < D := (isPosVec_iff _).mp hq 3
  rw [monomial_def, Fin.prod_univ_five]
  simp only [aPhi_zero, aPhi_one, aPhi_two, aPhi_three, aPhi_four,
    vec5_eval_0, vec5_eval_1, vec5_eval_2, vec5_eval_3, vec5_eval_4,
    Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_ofNat,
    Real.rpow_one, Real.rpow_zero, mul_one, Real.rpow_neg hN.le, Real.rpow_neg hD.le]
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hN.ne', hD.ne']

/-- Monomial evaluation for the head coefficient: $\Pi(a_\psi, q) = H / (N^2 D^2)$. -/
theorem monomial_aPsi {Q H N D a : ℝ} (hq : IsPosVec ![Q, H, N, D, a]) :
    monomial (fun j ↦ (aPsi j : ℝ)) ![Q, H, N, D, a] = H / (N ^ 2 * D ^ 2) := by
  have hN : 0 < N := (isPosVec_iff _).mp hq 2
  have hD : 0 < D := (isPosVec_iff _).mp hq 3
  rw [monomial_def, Fin.prod_univ_five]
  simp only [aPsi_zero, aPsi_one, aPsi_two, aPsi_three, aPsi_four,
    vec5_eval_0, vec5_eval_1, vec5_eval_2, vec5_eval_3, vec5_eval_4,
    Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_ofNat,
    Real.rpow_one, Real.rpow_zero, one_mul, mul_one, Real.rpow_neg hN.le, Real.rpow_neg hD.le]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  field_simp [hN.ne', hD.ne']

/-- Monomial evaluation for the machine Mach number: $\Pi(a_{\mathrm{Ma}}, q) = N D / a$. -/
theorem monomial_aMa {Q H N D a : ℝ} (hq : IsPosVec ![Q, H, N, D, a]) :
    monomial (fun j ↦ (aMa j : ℝ)) ![Q, H, N, D, a] = N * D / a := by
  have ha : 0 < a := (isPosVec_iff _).mp hq 4
  rw [monomial_def, Fin.prod_univ_five]
  simp only [aMa_zero, aMa_one, aMa_two, aMa_three, aMa_four,
    vec5_eval_0, vec5_eval_1, vec5_eval_2, vec5_eval_3, vec5_eval_4,
    Int.cast_one, Int.cast_zero, Int.cast_neg, Real.rpow_one, Real.rpow_zero, one_mul,
    Real.rpow_neg ha.le]
  field_simp [ha.ne']

/-- Monomial evaluation for the alternative head group: $\Pi(a_{H/a^2}, q) = H / a^2$. -/
theorem monomial_aHOverASq {Q H N D a : ℝ} (hq : IsPosVec ![Q, H, N, D, a]) :
    monomial (fun j ↦ (aHOverASq j : ℝ)) ![Q, H, N, D, a] = H / a ^ 2 := by
  have ha : 0 < a := (isPosVec_iff _).mp hq 4
  rw [monomial_def, Fin.prod_univ_five]
  simp only [aHOverASq_zero, aHOverASq_one, aHOverASq_two, aHOverASq_three, aHOverASq_four,
    vec5_eval_0, vec5_eval_1, vec5_eval_2, vec5_eval_3, vec5_eval_4,
    Int.cast_one, Int.cast_zero, Int.cast_neg, Int.cast_ofNat,
    Real.rpow_one, Real.rpow_zero, one_mul, mul_one, Real.rpow_neg ha.le]
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [ha.ne']

/-- Inner product between the flow and head coefficient exponent vectors:
$a_\varphi \cdot a_\psi = 8$. -/
theorem dotProduct_aPhi_aPsi :
    dotProduct (fun j ↦ (aPhi j : ℝ)) (fun j ↦ (aPsi j : ℝ)) = 8 := by
  simp only [dotProduct, Fin.sum_univ_five, aPhi_zero, aPhi_one, aPhi_two, aPhi_three, aPhi_four,
    aPsi_zero, aPsi_one, aPsi_two, aPsi_three, aPsi_four]
  norm_num

/-- Inner product between the flow and Mach-number exponent vectors:
$a_\varphi \cdot a_{\mathrm{Ma}} = -4$. -/
theorem dotProduct_aPhi_aMa :
    dotProduct (fun j ↦ (aPhi j : ℝ)) (fun j ↦ (aMa j : ℝ)) = -4 := by
  simp only [dotProduct, Fin.sum_univ_five, aPhi_zero, aPhi_one, aPhi_two, aPhi_three, aPhi_four,
    aMa_zero, aMa_one, aMa_two, aMa_three, aMa_four]
  norm_num

/-- Inner product between the head and Mach-number exponent vectors:
$a_\psi \cdot a_{\mathrm{Ma}} = -4$. -/
theorem dotProduct_aPsi_aMa :
    dotProduct (fun j ↦ (aPsi j : ℝ)) (fun j ↦ (aMa j : ℝ)) = -4 := by
  simp only [dotProduct, Fin.sum_univ_five, aPsi_zero, aPsi_one, aPsi_two, aPsi_three, aPsi_four,
    aMa_zero, aMa_one, aMa_two, aMa_three, aMa_four]
  norm_num

/-- Because $a_\varphi$, $a_\psi$, and $a_{\mathrm{Ma}}$ are pairwise non-orthogonal, no
orthogonal rotation of any orthonormal basis `V` (in particular, any orthonormal basis of
`piSubspace turboAlphaReal`) can align two distinct columns with nonzero scalar multiples of any
pair among them. -/
theorem turbo_no_orthogonal_rotation {V : Matrix (Fin 5) (Fin 3) ℝ}
    (hV : V.IsOrthonormalCols) {p q : Fin 3} (hpq : p ≠ q) :
    (¬ ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        ∃ c₁ c₂ : ℝ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
          (fun i ↦ (V * R) i p) = c₁ • (fun j ↦ (aPhi j : ℝ)) ∧
          (fun i ↦ (V * R) i q) = c₂ • (fun j ↦ (aPsi j : ℝ))) ∧
      (¬ ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        ∃ c₁ c₂ : ℝ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
          (fun i ↦ (V * R) i p) = c₁ • (fun j ↦ (aPhi j : ℝ)) ∧
          (fun i ↦ (V * R) i q) = c₂ • (fun j ↦ (aMa j : ℝ))) ∧
      (¬ ∃ R : Matrix (Fin 3) (Fin 3) ℝ, R ∈ Matrix.orthogonalGroup (Fin 3) ℝ ∧
        ∃ c₁ c₂ : ℝ, c₁ ≠ 0 ∧ c₂ ≠ 0 ∧
          (fun i ↦ (V * R) i p) = c₁ • (fun j ↦ (aPsi j : ℝ)) ∧
          (fun i ↦ (V * R) i q) = c₂ • (fun j ↦ (aMa j : ℝ))) := by
  refine ⟨?_, ?_, ?_⟩
  · exact no_orthogonal_rotation_aligns_nonorthogonal hV
      (by rw [dotProduct_aPhi_aPsi]; norm_num) hpq
  · exact no_orthogonal_rotation_aligns_nonorthogonal hV
      (by rw [dotProduct_aPhi_aMa]; norm_num) hpq
  · exact no_orthogonal_rotation_aligns_nonorthogonal hV
      (by rw [dotProduct_aPsi_aMa]; norm_num) hpq

private theorem turbo_buckingham_eq_of_spec {i : Fin 5} (hi : i ∉ Finset.univ.map turboRepeatingIdx)
    {a : Fin 5 → ℤ} (hlat : a ∈ integerLattice turboAlpha) (hprim : IsCanonicalPrimitive a)
    (hai : a i ≠ 0) (hsupp : ∀ j, j ∉ Finset.univ.map turboRepeatingIdx → a j ≠ 0 → j = i) :
    buckinghamVector turboAlpha turboRepeatingIdx i = a := by
  have hdet : (turboAlpha.submatrix turboRepeatingIdx id).det ≠ 0 := by
    rw [det_turboRepeatingBlock_eq_one]
    decide
  obtain ⟨u, _, hu_uniq⟩ := existsUnique_canonicalPrimitive_condB_at turboAlpha turboRepeatingIdx
    hdet hi
  have hb := hu_uniq (buckinghamVector turboAlpha turboRepeatingIdx i)
    ⟨buckinghamVector_mem_integerLattice turboAlpha turboRepeatingIdx hi,
      buckinghamVector_isCanonicalPrimitive turboAlpha turboRepeatingIdx hdet i,
      buckinghamVector_apply_self_ne_zero turboAlpha turboRepeatingIdx hdet i,
      fun j hj hne ↦ by
        by_contra hji
        exact hne (buckinghamVector_apply_of_not_mem_of_ne turboAlpha turboRepeatingIdx hj hji)⟩
  have ha := hu_uniq a ⟨hlat, hprim, hai, hsupp⟩
  exact hb.trans ha.symm

/-- The Buckingham vector for non-repeating variable $Q$ (index `0`) is `aPhi`. -/
theorem buckinghamVector_turbo_zero :
    buckinghamVector turboAlpha turboRepeatingIdx 0 = aPhi := by
  have hprim : IsCanonicalPrimitive aPhi := by
    rw [isCanonicalPrimitive_iff, isPrimitive_iff, vectorGcd_def, firstNonzeroPos_iff]
    exact ⟨⟨by decide, by decide⟩, ⟨0, by decide, fun i hi ↦ absurd hi (Fin.not_lt_zero i)⟩⟩
  apply turbo_buckingham_eq_of_spec (by decide) aPhi_mem_integerLattice hprim (by decide)
  intro j hj hne
  fin_cases j <;> simp_all [turboRepeatingIdx_apply]

/-- The Buckingham vector for non-repeating variable $H$ (index `1`) is `aPsi`. -/
theorem buckinghamVector_turbo_one :
    buckinghamVector turboAlpha turboRepeatingIdx 1 = aPsi := by
  have hprim : IsCanonicalPrimitive aPsi := by
    rw [isCanonicalPrimitive_iff, isPrimitive_iff, vectorGcd_def, firstNonzeroPos_iff]
    refine ⟨⟨by decide, by decide⟩, ⟨1, by decide, fun i hi ↦ ?_⟩⟩
    fin_cases i <;> simp_all
  apply turbo_buckingham_eq_of_spec (by decide) aPsi_mem_integerLattice hprim (by decide)
  intro j hj hne
  fin_cases j <;> simp_all [turboRepeatingIdx_apply]

/-- The Buckingham vector for non-repeating variable $a$ (index `4`) is `aMa`. -/
theorem buckinghamVector_turbo_four :
    buckinghamVector turboAlpha turboRepeatingIdx 4 = aMa := by
  have hprim : IsCanonicalPrimitive aMa := by
    rw [isCanonicalPrimitive_iff, isPrimitive_iff, vectorGcd_def, firstNonzeroPos_iff]
    refine ⟨⟨by decide, by decide⟩, ⟨2, by decide, fun i hi ↦ ?_⟩⟩
    fin_cases i <;> simp_all
  apply turbo_buckingham_eq_of_spec (by decide) aMa_mem_integerLattice hprim (by decide)
  intro j hj hne
  fin_cases j <;> simp_all [turboRepeatingIdx_apply]

/-- Explicit $\mathbb{Z}$-basis characterization of `integerLattice turboAlpha`: an integer
5-vector lies in the lattice iff it is the integer combination
$a_0 a_\varphi + a_1 a_\psi + (-a_4) a_{\mathrm{Ma}}$. -/
theorem turbo_integerLattice_zBasis (a : Fin 5 → ℤ) :
    a ∈ integerLattice turboAlpha ↔ a = a 0 • aPhi + a 1 • aPsi + (-a 4) • aMa := by
  constructor
  · intro ha
    rw [mem_integerLattice_iff] at ha
    have h0 := congrArg (fun v : Fin 2 → ℤ ↦ v 0) ha
    have h1 := congrArg (fun v : Fin 2 → ℤ ↦ v 1) ha
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_five,
      turboAlpha_apply, vec2_eval_0, vec2_eval_1, Pi.zero_apply] at h0 h1
    ext j
    revert j
    refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;>
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aPhi_zero, aPhi_one, aPhi_two,
        aPhi_three, aPhi_four, aPsi_zero, aPsi_one, aPsi_two, aPsi_three, aPsi_four,
        aMa_zero, aMa_one, aMa_two, aMa_three, aMa_four] <;>
      omega
  · intro ha
    rw [ha]
    exact Submodule.add_mem _
      (Submodule.add_mem _ (Submodule.smul_mem _ _ aPhi_mem_integerLattice)
        (Submodule.smul_mem _ _ aPsi_mem_integerLattice))
      (Submodule.smul_mem _ _ aMa_mem_integerLattice)

/-- Algebraic equivalence between the two head groups:
$a_{H/a^2} = a_\psi + 2 a_{\mathrm{Ma}}$. -/
theorem aHOverASq_eq_aPsi_add_two_smul_aMa :
    aHOverASq = aPsi + (2 : ℤ) • aMa := by
  ext j
  fin_cases j <;> decide

/-- Squared Euclidean norm of `aHOverASq`: $\|a_{H/a^2}\|_2^2 = 5$. -/
theorem l2NormSq_aHOverASq : l2NormSq aHOverASq = 5 := by
  rw [l2NormSq_def]
  decide

/-- Squared Euclidean norm of `aMa`: $\|a_{\mathrm{Ma}}\|_2^2 = 3$. -/
theorem l2NormSq_aMa : l2NormSq aMa = 3 := by
  rw [l2NormSq_def]
  decide

/-- Squared Euclidean norm of `aPsi`: $\|a_\psi\|_2^2 = 9$. -/
theorem l2NormSq_aPsi : l2NormSq aPsi = 9 := by
  rw [l2NormSq_def]
  decide

/-- Squared Euclidean norm of `aPhi`: $\|a_\varphi\|_2^2 = 11$. -/
theorem l2NormSq_aPhi : l2NormSq aPhi = 11 := by
  rw [l2NormSq_def]
  decide

/-- The vector $H/a^2$ fails repeating-variable filter condition (a) because it involves neither
$N$ nor $D$. -/
theorem not_passesRepeatingCondA_aHOverASq :
    ¬ passesRepeatingCondA turboRepeatingSet aHOverASq := by
  rw [passesRepeatingCondA_iff, turboRepeatingSet_eq]
  decide

/-- The vector $H/a^2$ also fails repeating-variable filter condition (b) because it involves two
non-repeating variables ($H$ and $a$). -/
theorem not_passesRepeatingCondB_aHOverASq :
    ¬ passesRepeatingCondB turboRepeatingSet aHOverASq := by
  rw [passesRepeatingCondB_iff, turboRepeatingSet_eq]
  decide

end DimensionalStructure

section SyntheticPerformanceMap

/-- Peak head coefficient $\psi_{\mathrm{peak}}(\mathrm{Ma}) = 0.55(1 - 0.50\,\mathrm{Ma}^2)$. -/
noncomputable def psiPeak (Ma : ℝ) : ℝ :=
  (55 / 100) * (1 - (1 / 2) * Ma ^ 2)

theorem psiPeak_def (Ma : ℝ) :
    psiPeak Ma = (55 / 100) * (1 - (1 / 2) * Ma ^ 2) := by rfl

/-- Design flow coefficient $\varphi_{\mathrm{opt}}(\mathrm{Ma}) = 0.25 + 0.10\,\mathrm{Ma}$. -/
noncomputable def phiOpt (Ma : ℝ) : ℝ :=
  25 / 100 + (1 / 10) * Ma

theorem phiOpt_def (Ma : ℝ) :
    phiOpt Ma = 25 / 100 + (1 / 10) * Ma := by rfl

/-- Operating-range half-width $w(\mathrm{Ma}) = 0.18 - 0.06\,\mathrm{Ma}$. -/
noncomputable def mapWidth (Ma : ℝ) : ℝ :=
  18 / 100 - (6 / 100) * Ma

theorem mapWidth_def (Ma : ℝ) :
    mapWidth Ma = 18 / 100 - (6 / 100) * Ma := by rfl

/-- Synthetic compressor performance map
$\psi(\varphi, \mathrm{Ma}) = \psi_{\mathrm{peak}}(\mathrm{Ma})
\bigl(1 - ((\varphi - \varphi_{\mathrm{opt}}(\mathrm{Ma})) / w(\mathrm{Ma}))^2\bigr)$. -/
noncomputable def perfMap (φ Ma : ℝ) : ℝ :=
  psiPeak Ma * (1 - ((φ - phiOpt Ma) / mapWidth Ma) ^ 2)

theorem perfMap_def (φ Ma : ℝ) :
    perfMap φ Ma = psiPeak Ma * (1 - ((φ - phiOpt Ma) / mapWidth Ma) ^ 2) := by rfl

/-- Peak head coefficient is strictly positive across the operating Mach range $[0.20, 0.65]$. -/
theorem psiPeak_pos_on_domain {Ma : ℝ} (hMa : Ma ∈ Set.Icc (20 / 100 : ℝ) (65 / 100)) :
    0 < psiPeak Ma := by
  rw [psiPeak_def]
  rcases hMa with ⟨hlo, hhi⟩
  nlinarith

/-- Compressibility effect: peak head coefficient strictly decreases with Mach number on
$[0.20, 0.65]$. -/
theorem psiPeak_strictAntiOn_domain :
    StrictAntiOn psiPeak (Set.Icc (20 / 100 : ℝ) (65 / 100)) := by
  intro a ha b hb hab
  rw [psiPeak_def, psiPeak_def]
  nlinarith [ha.1, hb.1]

/-- Compressibility effect: design flow coefficient strictly increases with Mach number on
$[0.20, 0.65]$. -/
theorem phiOpt_strictMonoOn_domain :
    StrictMonoOn phiOpt (Set.Icc (20 / 100 : ℝ) (65 / 100)) := by
  intro a _ b _ hab
  rw [phiOpt_def, phiOpt_def]
  linarith

/-- Uniform positive lower bound $0.141 \le w(\mathrm{Ma})$ on the Mach range $[0.20, 0.65]$. -/
theorem mapWidth_ge_on_domain {Ma : ℝ} (hMa : Ma ∈ Set.Icc (20 / 100 : ℝ) (65 / 100)) :
    (141 / 1000 : ℝ) ≤ mapWidth Ma := by
  rw [mapWidth_def]
  linarith [hMa.2]

/-- Operating-range half-width is strictly positive on $[0.20, 0.65]$. -/
theorem mapWidth_pos_on_domain {Ma : ℝ} (hMa : Ma ∈ Set.Icc (20 / 100 : ℝ) (65 / 100)) :
    0 < mapWidth Ma := by
  linarith [mapWidth_ge_on_domain hMa]

/-- Compressibility effect: operating-range half-width strictly decreases with Mach number on
$[0.20, 0.65]$. -/
theorem mapWidth_strictAntiOn_domain :
    StrictAntiOn mapWidth (Set.Icc (20 / 100 : ℝ) (65 / 100)) := by
  intro a _ b _ hab
  rw [mapWidth_def, mapWidth_def]
  linarith

/-- At the design flow coefficient $\varphi = \varphi_{\mathrm{opt}}(\mathrm{Ma})$, the
performance map achieves $\psi_{\mathrm{peak}}(\mathrm{Ma})$. -/
theorem perfMap_at_phiOpt (Ma : ℝ) : perfMap (phiOpt Ma) Ma = psiPeak Ma := by
  rw [perfMap_def]
  simp

/-- Across the operating Mach range $[0.20, 0.65]$, the performance map is globally bounded above
by $\psi_{\mathrm{peak}}(\mathrm{Ma})$. -/
theorem perfMap_le_psiPeak {φ Ma : ℝ} (hMa : Ma ∈ Set.Icc (20 / 100 : ℝ) (65 / 100)) :
    perfMap φ Ma ≤ psiPeak Ma := by
  rw [perfMap_def]
  have hpeak : 0 < psiPeak Ma := psiPeak_pos_on_domain hMa
  have hsq : 0 ≤ ((φ - phiOpt Ma) / mapWidth Ma) ^ 2 := sq_nonneg _
  nlinarith

/-- On the operating Mach range $[0.20, 0.65]$, the performance map attains
$\psi_{\mathrm{peak}}(\mathrm{Ma})$ iff $\varphi = \varphi_{\mathrm{opt}}(\mathrm{Ma})$. -/
theorem perfMap_eq_psiPeak_iff {φ Ma : ℝ} (hMa : Ma ∈ Set.Icc (20 / 100 : ℝ) (65 / 100)) :
    perfMap φ Ma = psiPeak Ma ↔ φ = phiOpt Ma := by
  constructor
  · intro heq
    rw [perfMap_def] at heq
    have hpeak : 0 < psiPeak Ma := psiPeak_pos_on_domain hMa
    have hw : 0 < mapWidth Ma := mapWidth_pos_on_domain hMa
    have hsq : ((φ - phiOpt Ma) / mapWidth Ma) ^ 2 = 0 := by nlinarith
    have hdiv : (φ - phiOpt Ma) / mapWidth Ma = 0 := sq_eq_zero_iff.mp hsq
    have hsub : φ - phiOpt Ma = 0 := (div_eq_zero_iff.mp hdiv).resolve_right hw.ne'
    linarith
  · rintro rfl
    exact perfMap_at_phiOpt Ma

end SyntheticPerformanceMap

section DataGenerationAndRecoveryWitness

/-- Physical realization $(Q, H, N, D, a)$ reconstructed from dimensionless operating point
$(\varphi, \psi, \mathrm{Ma})$ and characteristic scales $(N, D)$. -/
noncomputable def turboRealization (φ ψ Ma N D : ℝ) : Fin 5 → ℝ :=
  ![φ * N * D ^ 3, ψ * N ^ 2 * D ^ 2, N, D, N * D / Ma]

theorem turboRealization_def (φ ψ Ma N D : ℝ) :
    turboRealization φ ψ Ma N D = ![φ * N * D ^ 3, ψ * N ^ 2 * D ^ 2, N, D, N * D / Ma] := by
  rfl

@[simp]
theorem turboRealization_apply (φ ψ Ma N D : ℝ) (j : Fin 5) :
    turboRealization φ ψ Ma N D j =
      (![φ * N * D ^ 3, ψ * N ^ 2 * D ^ 2, N, D, N * D / Ma] : Fin 5 → ℝ) j := by rfl

/-- Every physical realization constructed from positive $(\varphi, \psi, \mathrm{Ma}, N, D)$ is
strictly positive entry-wise. -/
theorem isPosVec_turboRealization {φ ψ Ma N D : ℝ}
    (hφ : 0 < φ) (hψ : 0 < ψ) (hMa : 0 < Ma) (hN : 0 < N) (hD : 0 < D) :
    IsPosVec (turboRealization φ ψ Ma N D) := by
  rw [isPosVec_iff]
  refine fin5_forall ?_ ?_ ?_ ?_ ?_
  · rw [turboRealization_apply, vec5_eval_0]; positivity
  · rw [turboRealization_apply, vec5_eval_1]; positivity
  · rw [turboRealization_apply, vec5_eval_2]; exact hN
  · rw [turboRealization_apply, vec5_eval_3]; exact hD
  · rw [turboRealization_apply, vec5_eval_4]; positivity

/-- Evaluating the three named monomials on `turboRealization φ ψ Ma N D` recovers
$(\varphi, \psi, \mathrm{Ma})$. -/
theorem monomials_turboRealization {φ ψ Ma N D : ℝ}
    (hφ : 0 < φ) (hψ : 0 < ψ) (hMa : 0 < Ma) (hN : 0 < N) (hD : 0 < D) :
    monomial (fun j ↦ (aPhi j : ℝ)) (turboRealization φ ψ Ma N D) = φ ∧
      monomial (fun j ↦ (aPsi j : ℝ)) (turboRealization φ ψ Ma N D) = ψ ∧
      monomial (fun j ↦ (aMa j : ℝ)) (turboRealization φ ψ Ma N D) = Ma := by
  have hpos : IsPosVec (turboRealization φ ψ Ma N D) :=
    isPosVec_turboRealization hφ hψ hMa hN hD
  refine ⟨?_, ?_, ?_⟩
  · rw [turboRealization_def, monomial_aPhi hpos]
    field_simp [hN.ne', hD.ne']
  · rw [turboRealization_def, monomial_aPsi hpos]
    field_simp [hN.ne', hD.ne']
  · rw [turboRealization_def, monomial_aMa hpos]
    field_simp [hMa.ne', hN.ne', hD.ne']

/-- Log-space decomposition of a physical realization into an operating-point baseline plus a
gauge displacement $\alpha \cdot (\log D, -\log N)^T \in \mathrm{col}(\alpha)$. -/
theorem logVec_turboRealization {φ ψ Ma N D : ℝ}
    (hφ : 0 < φ) (hψ : 0 < ψ) (hMa : 0 < Ma) (hN : 0 < N) (hD : 0 < D) :
    logVec (turboRealization φ ψ Ma N D) =
      WithLp.toLp 2 ![Real.log φ, Real.log ψ, 0, 0, -Real.log Ma] +
        turboAlphaReal.toEuclideanLin (WithLp.toLp 2 ![Real.log D, -Real.log N]) := by
  ext j
  revert j
  refine fin5_forall ?_ ?_ ?_ ?_ ?_
  · simp only [logVec_apply, turboRealization_apply, PiLp.add_apply, toEuclideanLin_apply_coord,
      Fin.sum_univ_two, turboAlphaReal_apply, vec5_eval_0, vec2_eval_0, vec2_eval_1]
    change Real.log (φ * N * D ^ 3) = Real.log φ + (3 * Real.log D + -1 * -Real.log N)
    rw [Real.log_mul (mul_pos hφ hN).ne' (pow_pos hD 3).ne', Real.log_mul hφ.ne' hN.ne',
      Real.log_pow]
    push_cast
    ring
  · simp only [logVec_apply, turboRealization_apply, PiLp.add_apply, toEuclideanLin_apply_coord,
      Fin.sum_univ_two, turboAlphaReal_apply, vec5_eval_1, vec2_eval_0, vec2_eval_1]
    change Real.log (ψ * N ^ 2 * D ^ 2) = Real.log ψ + (2 * Real.log D + -2 * -Real.log N)
    rw [Real.log_mul (mul_pos hψ (pow_pos hN 2)).ne' (pow_pos hD 2).ne',
      Real.log_mul hψ.ne' (pow_pos hN 2).ne', Real.log_pow, Real.log_pow]
    push_cast
    ring
  · simp only [logVec_apply, turboRealization_apply, PiLp.add_apply, toEuclideanLin_apply_coord,
      Fin.sum_univ_two, turboAlphaReal_apply, vec5_eval_2, vec2_eval_0, vec2_eval_1]
    change Real.log N = 0 + (0 * Real.log D + -1 * -Real.log N)
    ring
  · simp only [logVec_apply, turboRealization_apply, PiLp.add_apply, toEuclideanLin_apply_coord,
      Fin.sum_univ_two, turboAlphaReal_apply, vec5_eval_3, vec2_eval_0, vec2_eval_1]
    change Real.log D = 0 + (1 * Real.log D + 0 * -Real.log N)
    ring
  · simp only [logVec_apply, turboRealization_apply, PiLp.add_apply, toEuclideanLin_apply_coord,
      Fin.sum_univ_two, turboAlphaReal_apply, vec5_eval_4, vec2_eval_0, vec2_eval_1]
    change Real.log (N * D / Ma) = -Real.log Ma + (1 * Real.log D + -1 * -Real.log N)
    rw [Real.log_div (mul_pos hN hD).ne' hMa.ne', Real.log_mul hN.ne' hD.ne']
    ring

/-- Repaired within-cluster deviation factorization for clustered turbomachinery realizations:
subtracting the cluster mean yields $\Delta Y = \Delta G\,\alpha^T$, where $\Delta G$ is the
within-cluster deviation of the gauge coordinates $(\log D_i, -\log N_i)^T$. -/
theorem withinClusterDev_turboRealization {m : ℕ} {C : Type*} [DecidableEq C]
    (label : Fin m → C) (φ ψ Ma : C → ℝ) (N D : Fin m → ℝ)
    (hφ : ∀ c, 0 < φ c) (hψ : ∀ c, 0 < ψ c) (hMa : ∀ c, 0 < Ma c)
    (hN : ∀ i, 0 < N i) (hD : ∀ i, 0 < D i) :
    let Y : Matrix (Fin m) (Fin 5) ℝ :=
      logDataMatrix (Matrix.of fun i ↦
        turboRealization (φ (label i)) (ψ (label i)) (Ma (label i)) (N i) (D i))
    let G : Matrix (Fin m) (Fin 2) ℝ :=
      rowsMatrix (fun i ↦ WithLp.toLp 2 ![Real.log (D i), -Real.log (N i)])
    withinClusterDev Y label = withinClusterDev G label * turboAlphaRealᵀ := by
  intro Y G
  let y₀ : C → EuclideanSpace ℝ (Fin 5) :=
    fun c ↦ WithLp.toLp 2 ![Real.log (φ c), Real.log (ψ c), 0, 0, -Real.log (Ma c)]
  let g : Fin m → EuclideanSpace ℝ (Fin 2) :=
    fun i ↦ WithLp.toLp 2 ![Real.log (D i), -Real.log (N i)]
  refine withinClusterDev_eq_mul_transpose turboAlphaReal Y label y₀ g (fun i ↦ ?_)
  have hrow : rowVec Y i =
      logVec (turboRealization (φ (label i)) (ψ (label i)) (Ma (label i)) (N i) (D i)) := by
    ext j
    simp [Y, rowVec_apply, logDataMatrix_apply, logVec_apply]
  rw [hrow]
  exact logVec_turboRealization (hφ (label i)) (hψ (label i)) (hMa (label i)) (hN i) (hD i)

/-- Three rotational-speed values inside $[10^{0.5}, 10^3]$ for the single-cluster witness. -/
def turboWitnessN : Fin 3 → ℝ := ![10, 100, 10]

theorem turboWitnessN_def : turboWitnessN = ![10, 100, 10] := by rfl

@[simp]
theorem turboWitnessN_apply (i : Fin 3) :
    turboWitnessN i = (![10, 100, 10] : Fin 3 → ℝ) i := by rfl

/-- Three impeller diameters inside $[10^{-1.5}, 10^{0.5}]$ for the single-cluster witness. -/
noncomputable def turboWitnessD : Fin 3 → ℝ := ![1 / 10, 1 / 10, 1]

theorem turboWitnessD_def : turboWitnessD = ![1 / 10, 1 / 10, 1] := by rfl

@[simp]
theorem turboWitnessD_apply (i : Fin 3) :
    turboWitnessD i = (![10⁻¹, 10⁻¹, 1] : Fin 3 → ℝ) i := by
  fin_cases i <;> simp [turboWitnessD_def]

/-- Concrete $3 \times 5$ dimensional dataset at operating point
$\varphi = 0.25$, $\mathrm{Ma} = 0.20$, $\psi = \psi(0.25, 0.20)$ across three independent
$(N, D)$ scales. -/
noncomputable def turboWitnessX : Matrix (Fin 3) (Fin 5) ℝ :=
  Matrix.of fun i ↦
    turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100)
      (turboWitnessN i) (turboWitnessD i)

theorem turboWitnessX_def :
    turboWitnessX = Matrix.of fun i ↦
      turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100)
        (turboWitnessN i) (turboWitnessD i) := by rfl

theorem turboWitnessX_apply (i : Fin 3) (j : Fin 5) :
    turboWitnessX i j =
      turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100)
        (turboWitnessN i) (turboWitnessD i) j := by rfl

/-- Entry-wise logarithm of the 3-row turbomachinery witness dataset. -/
noncomputable def turboWitnessY : Matrix (Fin 3) (Fin 5) ℝ :=
  logDataMatrix turboWitnessX

theorem turboWitnessY_def : turboWitnessY = logDataMatrix turboWitnessX := by rfl

@[simp]
theorem turboWitnessY_apply (i : Fin 3) (j : Fin 5) :
    turboWitnessY i j = Real.log (turboWitnessX i j) := by
  rw [turboWitnessY_def, logDataMatrix_apply]

/-- Intended-domain non-vacuity witness for within-cluster SVD exact recovery on the
turbomachinery test case: a 3-row single-cluster dataset lying on the synthetic performance map
satisfies positivity, `HasGaugeVariation`, rank-2 within-cluster deviation, exact singular-value
gap ($\sigma_1, \sigma_2 > 0$ and $\sigma_3 = \sigma_4 = \sigma_5 = 0$), and exact recovery of
`piSubspace turboAlphaReal` and its orthogonal projector. -/
theorem turbo_hasGaugeVariation_witness :
    0 < perfMap (25 / 100) (20 / 100) ∧
      (∀ i : Fin 3, IsPosVec (turboWitnessX i)) ∧
      (∀ i : Fin 3,
        monomial (fun j ↦ (aPsi j : ℝ)) (turboWitnessX i) =
          perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (turboWitnessX i))
            (monomial (fun j ↦ (aMa j : ℝ)) (turboWitnessX i))) ∧
      HasGaugeVariation turboAlphaReal turboWitnessY (fun _ : Fin 3 ↦ ()) ∧
      let ΔY := withinClusterDev turboWitnessY (fun _ : Fin 3 ↦ ())
      ΔY.rank = 2 ∧
        LinearMap.ker ΔY.toEuclideanLin = piSubspace turboAlphaReal ∧
        LinearMap.range ΔYᵀ.toEuclideanLin = gaugeSubspace turboAlphaReal ∧
        ∀ D : Matrix.FullSVD 3 5, D.IsFullSVD ΔY →
          (0 < fullSingularValue D 0 ∧ 0 < fullSingularValue D 1) ∧
          (fullSingularValue D 2 = 0 ∧ fullSingularValue D 3 = 0 ∧ fullSingularValue D 4 = 0) ∧
          (rightSingularBlockLast D 2 (by decide)).IsOrthonormalCols ∧
          LinearMap.range (rightSingularBlockLast D 2 (by decide)).toEuclideanLin =
            piSubspace turboAlphaReal ∧
          LinearMap.toContinuousLinearMap
              ((rightSingularBlockLast D 2 (by decide)) *
                (rightSingularBlockLast D 2 (by decide))ᵀ).toEuclideanLin =
            (piSubspace turboAlphaReal).starProjection := by
  have hψ_pos : 0 < perfMap (25 / 100) (20 / 100) := by
    norm_num [perfMap_def, psiPeak_def, phiOpt_def, mapWidth_def]
  have hφ_pos : (0 : ℝ) < 25 / 100 := by norm_num
  have hMa_pos : (0 : ℝ) < 20 / 100 := by norm_num
  have hN_pos : ∀ i : Fin 3, 0 < turboWitnessN i := by
    intro i; fin_cases i <;> norm_num
  have hD_pos : ∀ i : Fin 3, 0 < turboWitnessD i := by
    intro i; fin_cases i <;> norm_num
  have hX_pos : ∀ i : Fin 3, IsPosVec (turboWitnessX i) := fun i ↦ by
    have hrow : turboWitnessX i = turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100))
        (20 / 100) (turboWitnessN i) (turboWitnessD i) := by
      ext j; exact turboWitnessX_apply i j
    rw [hrow]
    exact isPosVec_turboRealization hφ_pos hψ_pos hMa_pos (hN_pos i) (hD_pos i)
  have hX_map : ∀ i : Fin 3,
      monomial (fun j ↦ (aPsi j : ℝ)) (turboWitnessX i) =
        perfMap (monomial (fun j ↦ (aPhi j : ℝ)) (turboWitnessX i))
          (monomial (fun j ↦ (aMa j : ℝ)) (turboWitnessX i)) := fun i ↦ by
    have hrow : turboWitnessX i = turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100))
        (20 / 100) (turboWitnessN i) (turboWitnessD i) := by
      ext j; exact turboWitnessX_apply i j
    rw [hrow]
    rcases monomials_turboRealization hφ_pos hψ_pos hMa_pos (hN_pos i) (hD_pos i) with
      ⟨h1, h2, h3⟩
    rw [h1, h2, h3]
  let label : Fin 3 → Unit := fun _ ↦ ()
  let y₀ : Unit → EuclideanSpace ℝ (Fin 5) := fun _ ↦
    WithLp.toLp 2 ![Real.log (25 / 100), Real.log (perfMap (25 / 100) (20 / 100)), 0, 0,
      -Real.log (20 / 100)]
  let g : Fin 3 → EuclideanSpace ℝ (Fin 2) := fun i ↦
    WithLp.toLp 2 ![Real.log (turboWitnessD i), -Real.log (turboWitnessN i)]
  have hrowY : ∀ i : Fin 3,
      rowVec turboWitnessY i = y₀ (label i) + turboAlphaReal.toEuclideanLin (g i) := by
    intro i
    have hrow : rowVec turboWitnessY i =
        logVec (turboRealization (25 / 100) (perfMap (25 / 100) (20 / 100)) (20 / 100)
          (turboWitnessN i) (turboWitnessD i)) := by
      ext j; simp only [rowVec_apply, turboWitnessY_apply, turboWitnessX_apply, logVec_apply]
    rw [hrow]
    exact logVec_turboRealization hφ_pos hψ_pos hMa_pos (hN_pos i) (hD_pos i)
  have hrankG : (withinClusterDev (rowsMatrix g) label).rank = 2 := by
    let ΔG := withinClusterDev (rowsMatrix g) label
    have hlog10_pos : 0 < Real.log (10 : ℝ) := Real.log_pos (by norm_num)
    have hlog100 : Real.log (100 : ℝ) = 2 * Real.log (10 : ℝ) := by
      rw [show (100 : ℝ) = (10 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
      push_cast
      rfl
    have hlog_inv : Real.log ((10 : ℝ)⁻¹) = -Real.log (10 : ℝ) := Real.log_inv 10
    have hsize : clusterSize label () = 3 := by
      rw [clusterSize_apply]
      decide
    have hker : LinearMap.ker ΔG.toEuclideanLin = ⊥ := by
      rw [Submodule.eq_bot_iff]
      intro x hx
      rw [LinearMap.mem_ker] at hx
      have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hx
      have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) hx
      simp only [ΔG, toEuclideanLin_apply_coord, Fin.sum_univ_two, withinClusterDev_apply,
        rowsMatrix_apply, clusterMean_apply, hsize, label, Finset.filter_true, Fin.sum_univ_three,
        g, vec2_eval_0, vec2_eval_1, turboWitnessN_apply, turboWitnessD_apply,
        vec3_eval_0, vec3_eval_1, vec3_eval_2, hlog100, hlog_inv, Real.log_one,
        PiLp.zero_apply] at h0 h1
      have hx1 : x 1 = 0 := by
        have hdiff : Real.log (10 : ℝ) * x 1 = 0 := by linarith
        exact (mul_eq_zero.mp hdiff).resolve_left hlog10_pos.ne'
      have hx0 : x 0 = 0 := by
        rw [hx1] at h0
        have hmul : Real.log (10 : ℝ) * x 0 = 0 := by linarith
        exact (mul_eq_zero.mp hmul).resolve_left hlog10_pos.ne'
      ext j
      revert j
      refine fin2_forall ?_ ?_
      · simpa using hx0
      · simpa using hx1
    have hrn := LinearMap.finrank_range_add_finrank_ker ΔG.toEuclideanLin
    rw [hker, finrank_bot, add_zero, finrank_euclideanSpace_fin,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin] at hrn
    exact hrn
  have hgv : HasGaugeVariation turboAlphaReal turboWitnessY label := by
    rw [hasGaugeVariation_iff]
    refine ⟨fun c ↦ ?_, y₀, g, hrowY, hrankG⟩
    rcases c with ⟨⟩
    rw [clusterSize_apply]
    decide
  have hrec := hasGaugeVariation_exact_recovery turboAlphaReal rank_turboAlphaReal
    turboWitnessY label hgv
  rcases hrec with ⟨hrankΔY, hkerΔY, hrangeΔY, hsvd⟩
  refine ⟨hψ_pos, hX_pos, hX_map, hgv, hrankΔY, hkerΔY, hrangeΔY, fun D hD ↦ ?_⟩
  rcases hsvd D hD with ⟨hpos, hzero, _, _, _, _, hVker_orth, hVker_range, hproj⟩
  exact ⟨⟨hpos 0 (by decide), hpos 1 (by decide)⟩,
    ⟨hzero 2 (by decide), hzero 3 (by decide), hzero 4 (by decide)⟩,
    hVker_orth, hVker_range, hproj⟩

end DataGenerationAndRecoveryWitness

section IntegerLatticeCatalogue

/-- Convert an integer 5-tuple `(a₀, a₁, a₂, a₃, a₄)` into a vector `Fin 5 → ℤ`. -/
def vec5Tuple (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Fin 5 → ℤ :=
  ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2]

theorem vec5Tuple_def (t : ℤ × ℤ × ℤ × ℤ × ℤ) :
    vec5Tuple t = ![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] := by rfl

@[simp]
theorem vec5Tuple_apply (t : ℤ × ℤ × ℤ × ℤ × ℤ) (j : Fin 5) :
    vec5Tuple t j = (![t.1, t.2.1, t.2.2.1, t.2.2.2.1, t.2.2.2.2] : Fin 5 → ℤ) j := by rfl

/-- `vec5Tuple` is injective. -/
theorem vec5Tuple_injective : Function.Injective vec5Tuple := by
  intro ⟨a₀, a₁, a₂, a₃, a₄⟩ ⟨b₀, b₁, b₂, b₃, b₄⟩ h
  have h0 : a₀ = b₀ := congrFun h 0
  have h1 : a₁ = b₁ := congrFun h 1
  have h2 : a₂ = b₂ := congrFun h 2
  have h3 : a₃ = b₃ := congrFun h 3
  have h4 : a₄ = b₄ := congrFun h 4
  simp [h0, h1, h2, h3, h4]

/-- Complete ordered list of the 69 canonical primitive lattice 5-tuples in $[-4, 4]^5$, ordered
by Euclidean norm. -/
def turboTableTuples : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  [ (0, 0, 1, 1, -1), (1, -1, 1, -1, 0), (0, 1, -1, -1, -1),
    (0, 1, 0, 0, -2), (1, 0, 0, -2, -1), (1, 0, 1, -1, -2),
    (1, -1, 2, 0, -1), (1, -1, 0, -2, 1), (0, 1, -2, -2, 0),
    (1, -2, 2, 0, 1), (1, -2, 1, -1, 2), (1, 0, -1, -3, 0),
    (0, 1, 1, 1, -3), (1, 0, 2, 0, -3), (1, 1, 0, -2, -3),
    (1, -2, 3, 1, 0), (0, 2, -1, -1, -3), (2, -1, 1, -3, -1),
    (1, 1, -1, -3, -2), (1, -1, 3, 1, -2), (1, -1, -1, -3, 2),
    (2, -1, 2, -2, -2), (1, -2, 0, -2, 3), (2, -2, 3, -1, -1),
    (2, -2, 1, -3, 1), (1, 1, 1, -1, -4), (0, 1, -3, -3, 1),
    (2, -1, 0, -4, 0), (1, 0, -2, -4, 1), (2, 0, 1, -3, -3),
    (1, 1, -2, -4, -1), (1, -3, 2, 0, 3), (0, 2, -3, -3, -1),
    (2, -1, 3, -1, -3), (2, -3, 3, -1, 1), (1, -3, 3, 1, 2),
    (2, -3, 2, -2, 2), (0, 1, 2, 2, -4), (1, -2, 4, 2, -1),
    (1, 0, 3, 1, -4), (1, -3, 1, -1, 4), (2, -3, 4, 0, 0),
    (1, 2, -1, -3, -4), (1, -1, 4, 2, -3), (1, -1, -2, -4, 3),
    (1, -2, -1, -3, 4), (1, -3, 4, 2, 1), (2, -3, 1, -3, 3),
    (0, 3, -2, -2, -4), (3, -2, 2, -4, -1), (1, 2, -2, -4, -3),
    (3, -2, 3, -3, -2), (2, 1, 0, -4, -4), (2, -1, 4, 0, -4),
    (0, 1, -4, -4, 2), (3, -1, 2, -4, -3), (3, -3, 4, -2, -1),
    (3, -3, 2, -4, 1), (2, -4, 3, -1, 3), (3, -2, 4, -2, -3),
    (1, -4, 3, 1, 4), (3, -1, 3, -3, -4), (2, -3, 0, -4, 4),
    (0, 3, -4, -4, -2), (3, -4, 4, -2, 1), (1, -4, 4, 2, 3),
    (3, -4, 3, -3, 2), (3, -4, 2, -4, 3), (4, -3, 4, -4, -2) ]

theorem turboTableTuples_def :
    turboTableTuples =
      [ (0, 0, 1, 1, -1), (1, -1, 1, -1, 0), (0, 1, -1, -1, -1),
        (0, 1, 0, 0, -2), (1, 0, 0, -2, -1), (1, 0, 1, -1, -2),
        (1, -1, 2, 0, -1), (1, -1, 0, -2, 1), (0, 1, -2, -2, 0),
        (1, -2, 2, 0, 1), (1, -2, 1, -1, 2), (1, 0, -1, -3, 0),
        (0, 1, 1, 1, -3), (1, 0, 2, 0, -3), (1, 1, 0, -2, -3),
        (1, -2, 3, 1, 0), (0, 2, -1, -1, -3), (2, -1, 1, -3, -1),
        (1, 1, -1, -3, -2), (1, -1, 3, 1, -2), (1, -1, -1, -3, 2),
        (2, -1, 2, -2, -2), (1, -2, 0, -2, 3), (2, -2, 3, -1, -1),
        (2, -2, 1, -3, 1), (1, 1, 1, -1, -4), (0, 1, -3, -3, 1),
        (2, -1, 0, -4, 0), (1, 0, -2, -4, 1), (2, 0, 1, -3, -3),
        (1, 1, -2, -4, -1), (1, -3, 2, 0, 3), (0, 2, -3, -3, -1),
        (2, -1, 3, -1, -3), (2, -3, 3, -1, 1), (1, -3, 3, 1, 2),
        (2, -3, 2, -2, 2), (0, 1, 2, 2, -4), (1, -2, 4, 2, -1),
        (1, 0, 3, 1, -4), (1, -3, 1, -1, 4), (2, -3, 4, 0, 0),
        (1, 2, -1, -3, -4), (1, -1, 4, 2, -3), (1, -1, -2, -4, 3),
        (1, -2, -1, -3, 4), (1, -3, 4, 2, 1), (2, -3, 1, -3, 3),
        (0, 3, -2, -2, -4), (3, -2, 2, -4, -1), (1, 2, -2, -4, -3),
        (3, -2, 3, -3, -2), (2, 1, 0, -4, -4), (2, -1, 4, 0, -4),
        (0, 1, -4, -4, 2), (3, -1, 2, -4, -3), (3, -3, 4, -2, -1),
        (3, -3, 2, -4, 1), (2, -4, 3, -1, 3), (3, -2, 4, -2, -3),
        (1, -4, 3, 1, 4), (3, -1, 3, -3, -4), (2, -3, 0, -4, 4),
        (0, 3, -4, -4, -2), (3, -4, 4, -2, 1), (1, -4, 4, 2, 3),
        (3, -4, 3, -3, 2), (3, -4, 2, -4, 3), (4, -3, 4, -4, -2) ] := by rfl

/-- Compact 84-element candidate generator of lattice 5-tuples in $[-4, 4]^5$ with positive
leading coordinate, parameterized via the $\mathbb{Z}$-basis relations
$a_2 = a_3 + 2 a_0$ and $a_4 = -3 a_0 - 2 a_1 - a_3$. -/
def turboCandidateTuples : List (ℤ × ℤ × ℤ × ℤ × ℤ) :=
  let box : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
  (([1, 2, 3, 4] : List ℤ).flatMap fun q ↦
    (box.filter (· ≤ 4 - 2 * q)).flatMap fun d ↦
      box.filterMap fun h ↦
        let m := -3 * q - 2 * h - d
        if -4 ≤ m ∧ m ≤ 4 then some (q, h, d + 2 * q, d, m) else none) ++
  (([1, 2, 3, 4] : List ℤ).flatMap fun h ↦
    box.filterMap fun m ↦
      let nd := -2 * h - m
      if -4 ≤ nd ∧ nd ≤ 4 then some (0, h, nd, nd, m) else none) ++
  [(0, 0, 1, 1, -1)]

theorem turboCandidateTuples_def :
    turboCandidateTuples =
      let box : List ℤ := [-4, -3, -2, -1, 0, 1, 2, 3, 4]
      (([1, 2, 3, 4] : List ℤ).flatMap fun q ↦
        (box.filter (· ≤ 4 - 2 * q)).flatMap fun d ↦
          box.filterMap fun h ↦
            let m := -3 * q - 2 * h - d
            if -4 ≤ m ∧ m ≤ 4 then some (q, h, d + 2 * q, d, m) else none) ++
      (([1, 2, 3, 4] : List ℤ).flatMap fun h ↦
        box.filterMap fun m ↦
          let nd := -2 * h - m
          if -4 ≤ nd ∧ nd ≤ 4 then some (0, h, nd, nd, m) else none) ++
      [(0, 0, 1, 1, -1)] := by rfl

/-- Finite set of 84 candidate lattice vectors in $[-4, 4]^5$. -/
def turboLatticeCandidates : Finset (Fin 5 → ℤ) :=
  (turboCandidateTuples.map vec5Tuple).toFinset

theorem turboLatticeCandidates_def :
    turboLatticeCandidates = (turboCandidateTuples.map vec5Tuple).toFinset := by rfl

/-- Complete finite set of all 69 canonical primitive turbomachinery lattice vectors in
$[-4, 4]^5$. -/
def turboLatticeCatalogue : Finset (Fin 5 → ℤ) :=
  (turboTableTuples.map vec5Tuple).toFinset

theorem turboLatticeCatalogue_def :
    turboLatticeCatalogue = (turboTableTuples.map vec5Tuple).toFinset := by rfl

private def tupleGcd (t : ℤ × ℤ × ℤ × ℤ × ℤ) : ℕ :=
  Nat.gcd t.1.natAbs
    (Nat.gcd t.2.1.natAbs (Nat.gcd t.2.2.1.natAbs (Nat.gcd t.2.2.2.1.natAbs t.2.2.2.2.natAbs)))

private def tupleFirstPos (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide (0 < t.1) ||
    (decide (t.1 = 0) &&
      (decide (0 < t.2.1) ||
        (decide (t.2.1 = 0) &&
          (decide (0 < t.2.2.1) ||
            (decide (t.2.2.1 = 0) &&
              (decide (0 < t.2.2.2.1) ||
                (decide (t.2.2.2.1 = 0) && decide (0 < t.2.2.2.2))))))))

private def isCanonPrimTuple (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide (tupleGcd t = 1) && tupleFirstPos t

private def isValidLatticeBoxTuple (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide (3 * t.1 + 2 * t.2.1 + t.2.2.2.1 + t.2.2.2.2 = 0) &&
    decide (-t.1 - 2 * t.2.1 - t.2.2.1 - t.2.2.2.2 = 0) &&
    decide (|t.1| ≤ 4) && decide (|t.2.1| ≤ 4) && decide (|t.2.2.1| ≤ 4) &&
    decide (|t.2.2.2.1| ≤ 4) && decide (|t.2.2.2.2| ≤ 4)

private def passesCondATuple (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide (t.2.2.1 ≠ 0) || decide (t.2.2.2.1 ≠ 0)

private def passesCondBTuple (t : ℤ × ℤ × ℤ × ℤ × ℤ) : Bool :=
  decide ((if t.1 ≠ 0 then (1 : ℕ) else 0) + (if t.2.1 ≠ 0 then 1 else 0) +
    (if t.2.2.2.2 ≠ 0 then 1 else 0) = 1)

private lemma vectorGcd_vec5Tuple (t : ℤ × ℤ × ℤ × ℤ × ℤ) :
    vectorGcd (vec5Tuple t) = tupleGcd t := by
  rw [vectorGcd_def]
  have huniv : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
  rw [huniv]
  simp only [Finset.gcd_insert, Finset.gcd_singleton, vec5Tuple_apply,
    vec5_eval_0, vec5_eval_1, vec5_eval_2, vec5_eval_3, vec5_eval_4,
    normalize_eq, tupleGcd]
  rfl

private lemma firstNonzeroPos_vec5Tuple_iff (t : ℤ × ℤ × ℤ × ℤ × ℤ) :
    FirstNonzeroPos (vec5Tuple t) ↔ tupleFirstPos t = true := by
  rw [firstNonzeroPos_iff]
  rcases t with ⟨a₀, a₁, a₂, a₃, a₄⟩
  simp only [tupleFirstPos, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨j, hj_pos, hj_lt⟩
    fin_cases j
    · exact Or.inl hj_pos
    · exact Or.inr ⟨hj_lt 0 (by decide), Or.inl hj_pos⟩
    · exact Or.inr ⟨hj_lt 0 (by decide), Or.inr ⟨hj_lt 1 (by decide), Or.inl hj_pos⟩⟩
    · exact Or.inr ⟨hj_lt 0 (by decide), Or.inr ⟨hj_lt 1 (by decide),
        Or.inr ⟨hj_lt 2 (by decide), Or.inl hj_pos⟩⟩⟩
    · exact Or.inr ⟨hj_lt 0 (by decide), Or.inr ⟨hj_lt 1 (by decide),
        Or.inr ⟨hj_lt 2 (by decide), Or.inr ⟨hj_lt 3 (by decide), hj_pos⟩⟩⟩⟩
  · intro h
    rcases h with h0 | ⟨h0, h1 | ⟨h1, h2 | ⟨h2, h3 | ⟨h3, h4⟩⟩⟩⟩
    · exact ⟨0, h0, fun i hi ↦ absurd hi (Fin.not_lt_zero i)⟩
    · refine ⟨1, h1, fun i hi ↦ ?_⟩
      fin_cases i <;> simp_all
    · refine ⟨2, h2, fun i hi ↦ ?_⟩
      fin_cases i <;> simp_all
    · refine ⟨3, h3, fun i hi ↦ ?_⟩
      fin_cases i <;> simp_all
    · refine ⟨4, h4, fun i hi ↦ ?_⟩
      fin_cases i <;> simp_all

private lemma isCanonicalPrimitive_vec5Tuple_iff (t : ℤ × ℤ × ℤ × ℤ × ℤ) :
    IsCanonicalPrimitive (vec5Tuple t) ↔ isCanonPrimTuple t = true := by
  rw [isCanonicalPrimitive_iff, isPrimitive_iff, firstNonzeroPos_vec5Tuple_iff,
    vectorGcd_vec5Tuple]
  simp only [isCanonPrimTuple, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨_, hgcd⟩, hpos⟩
    exact ⟨hgcd, hpos⟩
  · rintro ⟨hgcd, hpos⟩
    refine ⟨⟨?_, hgcd⟩, hpos⟩
    intro h0
    have hz : vectorGcd (vec5Tuple t) = 0 := by rw [h0, vectorGcd_zero]
    rw [vectorGcd_vec5Tuple, hgcd] at hz
    exact Nat.one_ne_zero hz

private lemma passesCondA_vec5Tuple_iff (t : ℤ × ℤ × ℤ × ℤ × ℤ) :
    passesRepeatingCondA turboRepeatingSet (vec5Tuple t) ↔ passesCondATuple t = true := by
  rw [passesRepeatingCondA_iff, turboRepeatingSet_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
    vec5Tuple_apply, vec5_eval_2, vec5_eval_3, passesCondATuple, Bool.or_eq_true,
    decide_eq_true_eq]

private lemma passesCondB_vec5Tuple_iff (t : ℤ × ℤ × ℤ × ℤ × ℤ) :
    passesRepeatingCondB turboRepeatingSet (vec5Tuple t) ↔ passesCondBTuple t = true := by
  rw [passesRepeatingCondB_iff, turboRepeatingSet_eq]
  have hcard : (Finset.univ.filter
      (fun j : Fin 5 ↦ j ∉ ({2, 3} : Finset (Fin 5)) ∧ vec5Tuple t j ≠ 0)).card =
      (if t.1 ≠ 0 then 1 else 0) + (if t.2.1 ≠ 0 then 1 else 0) +
        (if t.2.2.2.2 ≠ 0 then 1 else 0) := by
    have hsplit : (Finset.univ : Finset (Fin 5)) = {0, 1, 2, 3, 4} := by decide
    rw [hsplit]
    simp only [Finset.filter_insert, Finset.filter_singleton, Finset.mem_insert,
      Finset.mem_singleton, vec5Tuple_apply, vec5_eval_0, vec5_eval_1, vec5_eval_2,
      vec5_eval_3, vec5_eval_4]
    by_cases h0 : t.1 ≠ 0 <;> by_cases h1 : t.2.1 ≠ 0 <;> by_cases h4 : t.2.2.2.2 ≠ 0 <;>
      simp [h0, h1, h4]
  rw [hcard]
  simp [passesCondBTuple]

private lemma mem_box4 {x : ℤ} (hlo : -4 ≤ x) (hhi : x ≤ 4) :
    x ∈ ([-4, -3, -2, -1, 0, 1, 2, 3, 4] : List ℤ) := by
  have hx : x = -4 ∨ x = -3 ∨ x = -2 ∨ x = -1 ∨ x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by
    omega
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

private lemma mem_pos4 {x : ℤ} (hlo : 1 ≤ x) (hhi : x ≤ 4) :
    x ∈ ([1, 2, 3, 4] : List ℤ) := by
  have hx : x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 := by omega
  rcases hx with rfl | rfl | rfl | rfl <;> decide

private lemma turboTableTuples_nodup : turboTableTuples.Nodup := by
  decide

private lemma turboTableTuples_subset_candidates :
    ∀ t ∈ turboTableTuples, t ∈ turboCandidateTuples ∧ isCanonPrimTuple t = true := by
  decide

private lemma turboCandidateTuples_filter_subset_table :
    ∀ t ∈ turboCandidateTuples, isCanonPrimTuple t = true → t ∈ turboTableTuples := by
  decide

private lemma turboTableTuples_valid :
    ∀ t ∈ turboTableTuples, isValidLatticeBoxTuple t = true := by
  decide

private lemma mem_turboCandidateTuples_of_lattice {a : Fin 5 → ℤ}
    (hlat : a ∈ integerLattice turboAlpha) (hprim : IsCanonicalPrimitive a)
    (hbox : ∀ j : Fin 5, |a j| ≤ 4) :
    (a 0, a 1, a 2, a 3, a 4) ∈ turboCandidateTuples := by
  rcases (isCanonicalPrimitive_iff a).mp hprim with ⟨hprim1, hfirst⟩
  rcases (isPrimitive_iff a).mp hprim1 with ⟨_, hgcd1⟩
  have hbasis := (turbo_integerLattice_zBasis a).mp hlat
  have ha2 : a 2 = -a 0 - 2 * a 1 - a 4 := by
    have h := congrFun hbasis 2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aPhi_two, aPsi_two, aMa_two] at h
    omega
  have ha3 : a 3 = -3 * a 0 - 2 * a 1 - a 4 := by
    have h := congrFun hbasis 3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, aPhi_three, aPsi_three, aMa_three] at h
    omega
  have hb0 : -4 ≤ a 0 ∧ a 0 ≤ 4 := abs_le.mp (hbox 0)
  have hb1 : -4 ≤ a 1 ∧ a 1 ≤ 4 := abs_le.mp (hbox 1)
  have hb2 : -4 ≤ a 2 ∧ a 2 ≤ 4 := abs_le.mp (hbox 2)
  have hb3 : -4 ≤ a 3 ∧ a 3 ≤ 4 := abs_le.mp (hbox 3)
  have hb4 : -4 ≤ a 4 ∧ a 4 ≤ 4 := abs_le.mp (hbox 4)
  have ha0_nonneg : 0 ≤ a 0 := by
    rcases (firstNonzeroPos_iff a).mp hfirst with ⟨j, hj_pos, hj_lt⟩
    rcases fin5_eq_cases j with rfl | rfl | rfl | rfl | rfl
    · exact hj_pos.le
    · rw [hj_lt 0 (by decide)]
    · rw [hj_lt 0 (by decide)]
    · rw [hj_lt 0 (by decide)]
    · rw [hj_lt 0 (by decide)]
  rw [turboCandidateTuples_def]
  by_cases h0 : 1 ≤ a 0
  · refine List.mem_append_left _ (List.mem_append_left _ ?_)
    refine List.mem_flatMap.mpr ⟨a 0, mem_pos4 h0 hb0.2, ?_⟩
    refine List.mem_flatMap.mpr ⟨a 3, List.mem_filter.mpr ⟨mem_box4 hb3.1 hb3.2, by
      simp only [decide_eq_true_eq]; omega⟩, ?_⟩
    refine List.mem_filterMap.mpr ⟨a 1, mem_box4 hb1.1 hb1.2, ?_⟩
    have hm : -3 * a 0 - 2 * a 1 - a 3 = a 4 := by omega
    have h2 : a 3 + 2 * a 0 = a 2 := by omega
    simp only [hm, h2, hb4.1, hb4.2, and_self, ↓reduceIte]
  · have ha0 : a 0 = 0 := by omega
    have ha1_nonneg : 0 ≤ a 1 := by
      rcases (firstNonzeroPos_iff a).mp hfirst with ⟨j, hj_pos, hj_lt⟩
      rcases fin5_eq_cases j with rfl | rfl | rfl | rfl | rfl
      · omega
      · exact hj_pos.le
      · rw [hj_lt 1 (by decide)]
      · rw [hj_lt 1 (by decide)]
      · rw [hj_lt 1 (by decide)]
    by_cases h1 : 1 ≤ a 1
    · refine List.mem_append_left _ (List.mem_append_right _ ?_)
      refine List.mem_flatMap.mpr ⟨a 1, mem_pos4 h1 hb1.2, ?_⟩
      refine List.mem_filterMap.mpr ⟨a 4, mem_box4 hb4.1 hb4.2, ?_⟩
      have hnd2 : -2 * a 1 - a 4 = a 2 := by omega
      have ha23 : a 2 = a 3 := by omega
      simp only [hnd2, ha23, hb3.1, hb3.2, and_self, ↓reduceIte, ha0]
    · have ha1 : a 1 = 0 := by omega
      have ha2_pos : 0 < a 2 := by
        rcases (firstNonzeroPos_iff a).mp hfirst with ⟨j, hj_pos, hj_lt⟩
        rcases fin5_eq_cases j with rfl | rfl | rfl | rfl | rfl
        · omega
        · omega
        · exact hj_pos
        · have := hj_lt 2 (by decide); omega
        · have := hj_lt 2 (by decide); omega
      have ha_smul : a = a 2 • aMa := by
        ext j
        revert j
        refine fin5_forall ?_ ?_ ?_ ?_ ?_ <;>
          simp only [Pi.smul_apply, smul_eq_mul, aMa_zero, aMa_one, aMa_two, aMa_three,
            aMa_four] <;>
          omega
      have hgcd : vectorGcd a = (a 2).natAbs := by
        conv_lhs => rw [ha_smul]
        rw [vectorGcd_smul]
        have hMa_gcd : vectorGcd aMa = 1 := by
          rw [vectorGcd_def]
          decide
        rw [hMa_gcd, mul_one]
      have ha2_eq : a 2 = 1 := by
        have h1' : (a 2).natAbs = 1 := hgcd.symm.trans hgcd1
        omega
      refine List.mem_append_right _ ?_
      simp only [List.mem_singleton, Prod.mk.injEq]
      omega

/-- The 69-element catalogue coincides with the canonical primitive filter of the 84-element
candidate generator. -/
theorem turboLatticeCatalogue_eq_filter :
    turboLatticeCatalogue = turboLatticeCandidates.filter (fun a ↦ IsCanonicalPrimitive a) := by
  ext a
  simp only [turboLatticeCatalogue_def, turboLatticeCandidates_def, Finset.mem_filter,
    List.mem_toFinset, List.mem_map]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have hsub := turboTableTuples_subset_candidates t ht
    exact ⟨⟨t, hsub.1, rfl⟩, (isCanonicalPrimitive_vec5Tuple_iff t).mpr hsub.2⟩
  · rintro ⟨⟨t, ht, rfl⟩, hprim⟩
    exact ⟨t, turboCandidateTuples_filter_subset_table t ht
      ((isCanonicalPrimitive_vec5Tuple_iff t).mp hprim), rfl⟩

/-- The complete turbomachinery lattice catalogue in $[-4, 4]^5$ contains exactly `69` distinct
canonical primitive vectors. -/
theorem turboLatticeCatalogue_card : turboLatticeCatalogue.card = 69 := by
  rw [turboLatticeCatalogue_def,
    List.toFinset_card_of_nodup (turboTableTuples_nodup.map vec5Tuple_injective), List.length_map,
    turboTableTuples_def]
  rfl

/-- Complete characterization of the catalogue: a vector belongs to `turboLatticeCatalogue` iff it
is a canonical primitive element of `integerLattice turboAlpha` lying in $[-4, 4]^5$. -/
theorem mem_turboLatticeCatalogue_iff (a : Fin 5 → ℤ) :
    a ∈ turboLatticeCatalogue ↔
      a ∈ integerLattice turboAlpha ∧ IsCanonicalPrimitive a ∧ ∀ j : Fin 5, |a j| ≤ 4 := by
  constructor
  · intro ha
    rw [turboLatticeCatalogue_def, List.mem_toFinset, List.mem_map] at ha
    rcases ha with ⟨t, ht, rfl⟩
    have hval := turboTableTuples_valid t ht
    simp only [isValidLatticeBoxTuple, Bool.and_eq_true, decide_eq_true_eq] at hval
    rcases hval with ⟨⟨⟨⟨⟨⟨heq0, heq1⟩, hb0⟩, hb1⟩, hb2⟩, hb3⟩, hb4⟩
    have hlat : vec5Tuple t ∈ integerLattice turboAlpha := by
      rw [mem_integerLattice_iff]
      ext i
      revert i
      refine fin2_forall ?_ ?_ <;>
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Fin.sum_univ_five,
          turboAlpha_apply, vec5Tuple_apply, vec2_eval_0, vec2_eval_1,
          vec5_eval_0, vec5_eval_1, vec5_eval_2, vec5_eval_3, vec5_eval_4, Pi.zero_apply] <;>
        omega
    have hprim : IsCanonicalPrimitive (vec5Tuple t) :=
      (isCanonicalPrimitive_vec5Tuple_iff t).mpr (turboTableTuples_subset_candidates t ht).2
    have hbox : ∀ j : Fin 5, |vec5Tuple t j| ≤ 4 := by
      refine fin5_forall ?_ ?_ ?_ ?_ ?_
      · simpa [vec5Tuple_apply, vec5_eval_0] using hb0
      · simpa [vec5Tuple_apply, vec5_eval_1] using hb1
      · simpa [vec5Tuple_apply, vec5_eval_2] using hb2
      · simpa [vec5Tuple_apply, vec5_eval_3] using hb3
      · simpa [vec5Tuple_apply, vec5_eval_4] using hb4
    exact ⟨hlat, hprim, hbox⟩
  · rintro ⟨hlat, hprim, hbox⟩
    have hcand := mem_turboCandidateTuples_of_lattice hlat hprim hbox
    have ha_eq : vec5Tuple (a 0, a 1, a 2, a 3, a 4) = a := by
      ext j; fin_cases j <;> rfl
    rw [turboLatticeCatalogue_eq_filter, Finset.mem_filter, turboLatticeCandidates_def,
      List.mem_toFinset, List.mem_map]
    exact ⟨⟨(a 0, a 1, a 2, a 3, a 4), hcand, ha_eq⟩, hprim⟩

/-- Repeating-variable filter recovery on the full 69-vector catalogue: the unique elements
passing both filter conditions with $\mathcal{R} = \{N, D\}$ are $\{a_{\mathrm{Ma}}, a_\psi,
a_\varphi\}$. -/
theorem turboLatticeCatalogue_filter_repeating :
    turboLatticeCatalogue.filter (passesRepeatingFilter turboRepeatingSet) = {aMa, aPsi, aPhi} := by
  have hcheck : ∀ t ∈ turboTableTuples,
      (passesCondATuple t && passesCondBTuple t) = true ↔
        t = (0, 0, 1, 1, -1) ∨ t = (0, 1, -2, -2, 0) ∨ t = (1, 0, -1, -3, 0) := by
    decide
  have hmem_named :
      (0, 0, 1, 1, -1) ∈ turboTableTuples ∧
        (0, 1, -2, -2, 0) ∈ turboTableTuples ∧
        (1, 0, -1, -3, 0) ∈ turboTableTuples :=
    ⟨List.elem_iff.mp (by decide), List.elem_iff.mp (by decide), List.elem_iff.mp (by decide)⟩
  have hMa_eq : aMa = vec5Tuple (0, 0, 1, 1, -1) := rfl
  have hPsi_eq : aPsi = vec5Tuple (0, 1, -2, -2, 0) := rfl
  have hPhi_eq : aPhi = vec5Tuple (1, 0, -1, -3, 0) := rfl
  ext a
  simp only [Finset.mem_filter, turboLatticeCatalogue_def, List.mem_toFinset, List.mem_map,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hpass⟩
    rw [passesRepeatingFilter_iff, passesCondA_vec5Tuple_iff, passesCondB_vec5Tuple_iff] at hpass
    have hbool : (passesCondATuple t && passesCondBTuple t) = true := by
      simp [hpass.1, hpass.2]
    rcases (hcheck t ht).mp hbool with rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  · rintro (rfl | rfl | rfl)
    · refine ⟨⟨(0, 0, 1, 1, -1), hmem_named.1, rfl⟩, ?_⟩
      rw [hMa_eq, passesRepeatingFilter_iff, passesCondA_vec5Tuple_iff, passesCondB_vec5Tuple_iff]
      decide
    · refine ⟨⟨(0, 1, -2, -2, 0), hmem_named.2.1, rfl⟩, ?_⟩
      rw [hPsi_eq, passesRepeatingFilter_iff, passesCondA_vec5Tuple_iff, passesCondB_vec5Tuple_iff]
      decide
    · refine ⟨⟨(1, 0, -1, -3, 0), hmem_named.2.2, rfl⟩, ?_⟩
      rw [hPhi_eq, passesRepeatingFilter_iff, passesCondA_vec5Tuple_iff, passesCondB_vec5Tuple_iff]
      decide

/-- In the 69-vector catalogue, $H / a^2$ is the unique vector failing repeating-variable filter
condition (a) (involving no repeating variable from $\{N, D\}$). -/
theorem turboLatticeCatalogue_fail_condA :
    turboLatticeCatalogue.filter (fun a ↦ ¬ passesRepeatingCondA turboRepeatingSet a) =
      {aHOverASq} := by
  have hcheck : ∀ t ∈ turboTableTuples,
      passesCondATuple t = false ↔ t = (0, 1, 0, 0, -2) := by
    decide
  have hmem : (0, 1, 0, 0, -2) ∈ turboTableTuples := List.elem_iff.mp (by decide)
  have hH_eq : aHOverASq = vec5Tuple (0, 1, 0, 0, -2) := rfl
  ext a
  simp only [Finset.mem_filter, turboLatticeCatalogue_def, List.mem_toFinset, List.mem_map,
    Finset.mem_singleton]
  constructor
  · rintro ⟨⟨t, ht, rfl⟩, hfail⟩
    rw [passesCondA_vec5Tuple_iff, Bool.not_eq_true] at hfail
    rw [(hcheck t ht).mp hfail]
    rfl
  · rintro rfl
    refine ⟨⟨(0, 1, 0, 0, -2), hmem, rfl⟩, ?_⟩
    rw [hH_eq, passesCondA_vec5Tuple_iff]
    decide

/-- Among the 69 vectors in the catalogue, exactly `65` pass condition (a) and fail condition (b)
(involving more than one non-repeating variable). -/
theorem turboLatticeCatalogue_fail_condB_card :
    (turboLatticeCatalogue.filter
      (fun a ↦ passesRepeatingCondA turboRepeatingSet a ∧
        ¬ passesRepeatingCondB turboRepeatingSet a)).card = 65 := by
  have hpart1 :
      (turboLatticeCatalogue.filter (fun a ↦ passesRepeatingCondA turboRepeatingSet a)).card +
        (turboLatticeCatalogue.filter (fun a ↦ ¬ passesRepeatingCondA turboRepeatingSet a)).card =
        turboLatticeCatalogue.card :=
    Finset.card_filter_add_card_filter_not (fun a ↦ passesRepeatingCondA turboRepeatingSet a)
  have hpart2 :
      ((turboLatticeCatalogue.filter (fun a ↦ passesRepeatingCondA turboRepeatingSet a)).filter
          (fun a ↦ passesRepeatingCondB turboRepeatingSet a)).card +
        ((turboLatticeCatalogue.filter (fun a ↦ passesRepeatingCondA turboRepeatingSet a)).filter
          (fun a ↦ ¬ passesRepeatingCondB turboRepeatingSet a)).card =
        (turboLatticeCatalogue.filter (fun a ↦ passesRepeatingCondA turboRepeatingSet a)).card :=
    Finset.card_filter_add_card_filter_not (fun a ↦ passesRepeatingCondB turboRepeatingSet a)
  have hpass_eq :
      (turboLatticeCatalogue.filter (fun a ↦ passesRepeatingCondA turboRepeatingSet a)).filter
          (fun a ↦ passesRepeatingCondB turboRepeatingSet a) =
        turboLatticeCatalogue.filter (passesRepeatingFilter turboRepeatingSet) := by
    ext a
    simp [passesRepeatingFilter_iff, and_assoc]
  have hfailB_eq :
      (turboLatticeCatalogue.filter (fun a ↦ passesRepeatingCondA turboRepeatingSet a)).filter
          (fun a ↦ ¬ passesRepeatingCondB turboRepeatingSet a) =
        turboLatticeCatalogue.filter
          (fun a ↦ passesRepeatingCondA turboRepeatingSet a ∧
            ¬ passesRepeatingCondB turboRepeatingSet a) := by
    ext a
    simp [and_assoc]
  have hcard_pass :
      (turboLatticeCatalogue.filter (passesRepeatingFilter turboRepeatingSet)).card = 3 := by
    rw [turboLatticeCatalogue_filter_repeating]
    have h1 : aMa ≠ aPsi := by decide
    have h2 : aMa ≠ aPhi := by decide
    have h3 : aPsi ≠ aPhi := by decide
    simp [Finset.card_insert_of_notMem, h1, h2, h3]
  have hcard_failA :
      (turboLatticeCatalogue.filter (fun a ↦ ¬ passesRepeatingCondA turboRepeatingSet a)).card =
        1 := by
    rw [turboLatticeCatalogue_fail_condA, Finset.card_singleton]
  rw [hpass_eq, hfailB_eq, hcard_pass] at hpart2
  rw [hcard_failA, turboLatticeCatalogue_card] at hpart1
  omega

end IntegerLatticeCatalogue

end Papers.arxiv_2606_16737

end
