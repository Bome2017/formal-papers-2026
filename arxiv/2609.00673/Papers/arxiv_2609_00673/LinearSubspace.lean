module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dae Won Yoon, Chul Woo Lee, Jae won Lee,
   "Intrinsic Finite-Step Characterizations of Discrete General Helices", arXiv:2609.00673,
   https://arxiv.org/abs/2609.00673. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_00673.FiniteStepAndPhase
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Matrix.Rank

import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear-Subspace Characterization and Computational Test for Discrete General Helices

Formalization of the linear-subspace characterization of non-orthogonal discrete general helices,
explicit rank-2 parameter reconstruction, the rank-1 alternating case, and the computational
matrix-rank and least-squares residual tests from Section 4.2 under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2609.00673».torsionPhaseOffset`,
  `Papers.«arxiv-2609.00673».linearSubspaceVecA`, `Papers.«arxiv-2609.00673».linearSubspaceVecB`,
  `Papers.«arxiv-2609.00673».linearSubspaceMatrixAB`,
  `Papers.«arxiv-2609.00673».linearSubspaceMatrixABX`:
  recursive offsets $\beta_i$, spanning vectors $a, b \in \mathbb{R}^{n-1}$, and matrices
  $[a\ b]$, $[a\ b\ x]$.
- `Papers.«arxiv-2609.00673».exists_phaseParametrization_iff_mem_span_linearSubspace`,
  `Papers.«arxiv-2609.00673».exists_phaseParametrization_iff_rank_eq`,
  `Papers.«arxiv-2609.00673».isNonOrthogonalDiscreteGeneralHelix_iff_mem_span_linearSubspace`,
  `Papers.«arxiv-2609.00673».isNonOrthogonalDiscreteGeneralHelix_iff_rank_eq`,
  `Papers.«arxiv-2609.00673».exists_frenet_helix_iff_mem_span_linearSubspace`,
  `Papers.«arxiv-2609.00673».exists_frenet_helix_iff_rank_eq`:
  linear-subspace characterizations in span and matrix-rank forms.
- `Papers.«arxiv-2609.00673».arg_eq_arctan_div_of_pos`,
  `Papers.«arxiv-2609.00673».linearSubspace_rank_two_formula`,
  `Papers.«arxiv-2609.00673».linearSubspace_rank_one_alternating`:
  unique rank-2 parameter reconstruction and the rank-1 fully alternating case.
- `Papers.«arxiv-2609.00673».rank_linearSubspaceMatrixAB_eq_one_iff`,
  `Papers.«arxiv-2609.00673».mem_span_linearSubspace_rejects_zero_torsion`,
  `Papers.«arxiv-2609.00673».rank_linearSubspaceMatrixAB_eq_two_iff_on_helical_locus`,
  `Papers.«arxiv-2609.00673».rank_linearSubspaceMatrixABX_le_two_of_vecB_eq_zero`,
  `Papers.«arxiv-2609.00673».rank_linearSubspaceMatrixABX_le_two_not_rank_eq_example`,
  `Papers.«arxiv-2609.00673».exists_norm_sub_span_linearSubspace_eq_iInf`,
  `Papers.«arxiv-2609.00673».iInf_norm_sub_span_linearSubspace_eq_zero_iff`:
  rank-drop torsion test, zero-torsion rejection, uniqueness-locus equivalence, rank-$\le 2$
  vacuity when $b = 0$, and least-squares residual equivalence.

## Source correspondence

- Section 4.2 (`arXiv:2609.00673`):
  - `\label{thm:linear-subspace}`: `torsionPhaseOffset`, `linearSubspaceVecA`,
    `linearSubspaceVecB`, `linearSubspaceMatrixAB`, `linearSubspaceMatrixABX`,
    `exists_phaseParametrization_iff_mem_span_linearSubspace`,
    `exists_phaseParametrization_iff_rank_eq`,
    `isNonOrthogonalDiscreteGeneralHelix_iff_mem_span_linearSubspace`,
    `isNonOrthogonalDiscreteGeneralHelix_iff_rank_eq`,
    `exists_frenet_helix_iff_mem_span_linearSubspace`,
    `exists_frenet_helix_iff_rank_eq`, `arg_eq_arctan_div_of_pos`,
    `linearSubspace_rank_two_formula`, `linearSubspace_rank_one_alternating`
  - `\label{rem:linear-test}`: `rank_linearSubspaceMatrixAB_eq_one_iff`,
    `mem_span_linearSubspace_rejects_zero_torsion`,
    `rank_linearSubspaceMatrixAB_eq_two_iff_on_helical_locus`,
    `rank_linearSubspaceMatrixABX_le_two_of_vecB_eq_zero`,
    `rank_linearSubspaceMatrixABX_le_two_not_rank_eq_example`,
    `exists_norm_sub_span_linearSubspace_eq_iInf`,
    `iInf_norm_sub_span_linearSubspace_eq_zero_iff`

-/

@[expose] public section

open scoped Real

namespace Papers.arxiv_2609_00673

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

section LinearSubspaceCharacterization

/-- Torsion-dependent offsets $\beta_i$ defined recursively by $\beta_0 = 0$ and
$\beta_{j+1} = \pi - \phi_j - \beta_j$. -/
noncomputable def torsionPhaseOffset {n : ℕ} (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) : ℝ :=
  Nat.rec 0
    (fun m acc => if hm : m < n - 2 then π - φ ⟨m, hm⟩ - acc else acc)
    i.1

/-- The initial offset $\beta_0$ is $0$. -/
@[simp]
theorem torsionPhaseOffset_zero {n : ℕ} (hn : 0 < n - 1) (φ : Fin (n - 2) → ℝ) :
    torsionPhaseOffset φ ⟨0, hn⟩ = 0 :=
  rfl

/-- Successor recurrence $\beta_{j+1} = \pi - \phi_j - \beta_j$ for `torsionPhaseOffset`. -/
theorem torsionPhaseOffset_succ {n : ℕ} (φ : Fin (n - 2) → ℝ) (j : Fin (n - 2)) :
    torsionPhaseOffset φ (currFrameIdx j) = π - φ j - torsionPhaseOffset φ (prevFrameIdx j) := by
  dsimp [torsionPhaseOffset]; simp [j.isLt]

/-- First basis vector $a_i = \cos\beta_i$ in the linear-subspace characterization. -/
noncomputable def linearSubspaceVecA {n : ℕ} (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) : ℝ :=
  Real.cos (torsionPhaseOffset φ i)

/-- Definitional unfolding of `linearSubspaceVecA`. -/
lemma linearSubspaceVecA_def {n : ℕ} (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) :
    linearSubspaceVecA φ i = Real.cos (torsionPhaseOffset φ i) :=
  rfl

/-- Second basis vector $b_i = -(-1)^i \sin\beta_i$ in the linear-subspace characterization. -/
noncomputable def linearSubspaceVecB {n : ℕ} (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) : ℝ :=
  -(-1 : ℝ) ^ i.1 * Real.sin (torsionPhaseOffset φ i)

/-- Definitional unfolding of `linearSubspaceVecB`. -/
lemma linearSubspaceVecB_def {n : ℕ} (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) :
    linearSubspaceVecB φ i = -(-1 : ℝ) ^ i.1 * Real.sin (torsionPhaseOffset φ i) :=
  rfl

/-- The initial entry $a_0$ of `linearSubspaceVecA` equals $1$. -/
@[simp]
theorem linearSubspaceVecA_zero {n : ℕ} (hn : 0 < n - 1) (φ : Fin (n - 2) → ℝ) :
    linearSubspaceVecA φ ⟨0, hn⟩ = 1 := by
  simp [linearSubspaceVecA_def]

/-- The initial entry $b_0$ of `linearSubspaceVecB` equals $0$. -/
@[simp]
theorem linearSubspaceVecB_zero {n : ℕ} (hn : 0 < n - 1) (φ : Fin (n - 2) → ℝ) :
    linearSubspaceVecB φ ⟨0, hn⟩ = 0 := by
  simp [linearSubspaceVecB_def]

/-- The $(n-1) \times 2$ matrix $[a\ b]$ formed by `linearSubspaceVecA` and
`linearSubspaceVecB`. -/
noncomputable def linearSubspaceMatrixAB {n : ℕ} (φ : Fin (n - 2) → ℝ) :
    Matrix (Fin (n - 1)) (Fin 2) ℝ :=
  Matrix.of fun i j => if j = 0 then linearSubspaceVecA φ i else linearSubspaceVecB φ i

/-- Definitional entry formula for `linearSubspaceMatrixAB`. -/
lemma linearSubspaceMatrixAB_def {n : ℕ} (φ : Fin (n - 2) → ℝ) (i : Fin (n - 1)) (j : Fin 2) :
    linearSubspaceMatrixAB φ i j =
      if j = 0 then linearSubspaceVecA φ i else linearSubspaceVecB φ i :=
  rfl

/-- The $(n-1) \times 3$ augmented matrix $[a\ b\ x]$. -/
noncomputable def linearSubspaceMatrixABX {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ) :
    Matrix (Fin (n - 1)) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    if j = 0 then linearSubspaceVecA φ i
    else if j = 1 then linearSubspaceVecB φ i
    else x i

/-- Definitional entry formula for `linearSubspaceMatrixABX`. -/
lemma linearSubspaceMatrixABX_def {n : ℕ} (x : Fin (n - 1) → ℝ) (φ : Fin (n - 2) → ℝ)
    (i : Fin (n - 1)) (j : Fin 3) :
    linearSubspaceMatrixABX x φ i j =
      if j = 0 then linearSubspaceVecA φ i
      else if j = 1 then linearSubspaceVecB φ i
      else x i :=
  rfl

private lemma range_cols_linearSubspaceMatrixAB {n : ℕ} (φ : Fin (n - 2) → ℝ) :
    Set.range (linearSubspaceMatrixAB φ).col =
      ({linearSubspaceVecA φ, linearSubspaceVecB φ} : Set (Fin (n - 1) → ℝ)) := by
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> [left; right] <;> ext i <;> simp [linearSubspaceMatrixAB, Matrix.col]
  · rintro (rfl | rfl)
    · exact ⟨0, by ext i; simp [linearSubspaceMatrixAB, Matrix.col]⟩
    · exact ⟨1, by ext i; simp [linearSubspaceMatrixAB, Matrix.col]⟩

private lemma range_cols_linearSubspaceMatrixABX {n : ℕ} (x : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) :
    Set.range (linearSubspaceMatrixABX x φ).col =
      ({x, linearSubspaceVecA φ, linearSubspaceVecB φ} : Set (Fin (n - 1) → ℝ)) := by
  ext v
  simp only [Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨j, rfl⟩
    fin_cases j <;> [ (right; left); (right; right); left ] <;>
      ext i <;> simp [linearSubspaceMatrixABX, Matrix.col]
  · rintro (rfl | rfl | rfl)
    · exact ⟨2, by ext i; simp [linearSubspaceMatrixABX, Matrix.col]⟩
    · exact ⟨0, by ext i; simp [linearSubspaceMatrixABX, Matrix.col]⟩
    · exact ⟨1, by ext i; simp [linearSubspaceMatrixABX, Matrix.col]⟩

/-- Matrix-rank equality $\mathrm{rank}[a\ b\ x] = \mathrm{rank}[a\ b]$ holds if and only if
$x \in \mathrm{span}\{a, b\}$. -/
theorem rank_linearSubspaceMatrixABX_eq_iff_mem_span {n : ℕ} (x : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) :
    (linearSubspaceMatrixABX x φ).rank = (linearSubspaceMatrixAB φ).rank ↔
      x ∈ Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ} := by
  rw [Matrix.rank_eq_finrank_span_cols, Matrix.rank_eq_finrank_span_cols,
    range_cols_linearSubspaceMatrixAB, range_cols_linearSubspaceMatrixABX]
  set S : Submodule ℝ (Fin (n - 1) → ℝ) :=
    Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ}
  set Sx : Submodule ℝ (Fin (n - 1) → ℝ) :=
    Submodule.span ℝ (insert x {linearSubspaceVecA φ, linearSubspaceVecB φ})
  have hle : S ≤ Sx := Submodule.span_mono (Set.subset_insert _ _)
  constructor
  · intro hrank
    rw [Submodule.eq_of_le_of_finrank_eq hle hrank.symm]
    exact Submodule.subset_span (Set.mem_insert _ _)
  · intro hx
    have hsup : Sx = S := le_antisymm
      (Submodule.span_le.mpr fun v hv =>
        hv.elim (fun h => h ▸ hx) (fun h => Submodule.subset_span h)) hle
    rw [hsup]

/-- Inductive phase-offset formula: any phase sequence $\psi$ satisfying
$\phi_j \equiv \pi - \psi_j - \psi_{j+1} \pmod{2\pi}$ satisfies
$\psi_i \equiv (-1)^i \psi_0 + \beta_i \pmod{2\pi}$ for every index $i$. -/
theorem phase_eq_angle_alt_add_offset {n : ℕ} {φ : Fin (n - 2) → ℝ} {ψ : Fin (n - 1) → ℝ}
    (hn1 : 0 < n - 1)
    (hφ : ∀ j : Fin (n - 2),
      (φ j : Real.Angle) = ((π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) : ℝ) : Real.Angle))
    (i : Fin (n - 1)) :
    (ψ i : Real.Angle) =
      (((-1 : ℝ) ^ i.1 * ψ ⟨0, hn1⟩ + torsionPhaseOffset φ i : ℝ) : Real.Angle) := by
  obtain ⟨m, hm⟩ := i
  induction m with
  | zero => simp [torsionPhaseOffset_zero hn1]
  | succ m ih =>
    have hm0 : m < n - 1 := Nat.lt_of_succ_lt hm
    let j : Fin (n - 2) := ⟨m, by omega⟩
    have hsucc : (torsionPhaseOffset φ ⟨m + 1, hm⟩ : Real.Angle) =
        ((π - φ j - torsionPhaseOffset φ ⟨m, hm0⟩ : ℝ) : Real.Angle) :=
      congrArg ((↑) : ℝ → Real.Angle) (torsionPhaseOffset_succ φ j)
    have hstep : (ψ ⟨m + 1, hm⟩ : Real.Angle) = ((π - φ j - ψ ⟨m, hm0⟩ : ℝ) : Real.Angle) := by
      have hφj := hφ j
      change (φ j : Real.Angle) = ((π - ψ ⟨m, hm0⟩ - ψ ⟨m + 1, hm⟩ : ℝ) : Real.Angle) at hφj
      rw [Real.Angle.coe_sub, Real.Angle.coe_sub] at hφj ⊢
      rw [hφj]; abel
    rw [hstep, Real.Angle.coe_sub, Real.Angle.coe_sub, ih hm0]
    simp only [Real.Angle.coe_add, hsucc, Real.Angle.coe_sub, Real.Angle.coe_neg, pow_succ,
      mul_neg_one, neg_mul]
    abel

private lemma linearSubspace_eval {r ψ₀ β : ℝ} {k : ℕ} :
    r * Real.cos ((-1 : ℝ) ^ k * ψ₀ + β) =
      (r * Real.cos ψ₀) * Real.cos β + (r * Real.sin ψ₀) * (-(-1 : ℝ) ^ k * Real.sin β) := by
  rw [Real.cos_add]
  have hcos : Real.cos ((-1 : ℝ) ^ k * ψ₀) = Real.cos ψ₀ := by
    rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]
  have hsin : Real.sin ((-1 : ℝ) ^ k * ψ₀) = (-1 : ℝ) ^ k * Real.sin ψ₀ := by
    rcases neg_one_pow_eq_or ℝ k with h | h <;> simp [h]
  rw [hcos, hsin]
  ring

private lemma phase_of_span_pair {n : ℕ} (hn1 : 0 < n - 1) {θ : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π) (φ : Fin (n - 2) → ℝ) {u v : ℝ}
    (huv : u • linearSubspaceVecA φ + v • linearSubspaceVecB φ = fun i => Real.tan (θ i / 2)) :
    let x : Fin (n - 1) → ℝ := fun i => Real.tan (θ i / 2)
    u = x ⟨0, hn1⟩ ∧ 0 < u ∧
      ∃ ψ : Fin (n - 1) → ℝ,
        IsPhaseParametrization θ φ (Real.arctan √(u ^ 2 + v ^ 2)) ψ ∧
        Real.tan (Real.arctan √(u ^ 2 + v ^ 2)) = √(u ^ 2 + v ^ 2) ∧
        ψ ⟨0, hn1⟩ = Complex.arg ⟨u, v⟩ := by
  intro x
  have hx_pos : ∀ i : Fin (n - 1), 0 < x i := fun i =>
    Real.tan_pos_of_pos_of_lt_pi_div_two (half_pos (hθ i).1)
      (div_lt_div_of_pos_right (hθ i).2 two_pos)
  have hu_eq : u = x ⟨0, hn1⟩ := by
    have h0 := congrFun huv ⟨0, hn1⟩
    simpa [linearSubspaceVecA_zero hn1, linearSubspaceVecB_zero hn1] using h0
  have hu_pos : 0 < u := hu_eq ▸ hx_pos ⟨0, hn1⟩
  let r : ℝ := √(u ^ 2 + v ^ 2)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by positivity)
  let α : ℝ := Real.arctan r
  have hα : α ∈ Set.Ioo 0 (π / 2) :=
    ⟨Real.arctan_pos.mpr hr_pos, Real.arctan_lt_pi_div_two r⟩
  have htanα : Real.tan α = r := Real.tan_arctan r
  let ψ₀ : ℝ := Complex.arg ⟨u, v⟩
  have hψ₀_mem : ψ₀ ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu_pos))
  have hnorm : ‖(⟨u, v⟩ : ℂ)‖ = r := by
    have hsq : ‖(⟨u, v⟩ : ℂ)‖ ^ 2 = r ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply, Real.sq_sqrt (by positivity)]; ring
    nlinarith [norm_nonneg (⟨u, v⟩ : ℂ)]
  have hne : (⟨u, v⟩ : ℂ) ≠ 0 := by rw [← norm_ne_zero_iff, hnorm]; exact hr_pos.ne'
  have hu_cos : u = r * Real.cos ψ₀ := by
    rw [Complex.cos_arg hne, hnorm]
    exact (mul_div_cancel₀ u hr_pos.ne').symm
  have hv_sin : v = r * Real.sin ψ₀ := by
    rw [Complex.sin_arg, hnorm]
    exact (mul_div_cancel₀ v hr_pos.ne').symm
  let ψ : Fin (n - 1) → ℝ := fun i =>
    (((-1 : ℝ) ^ i.1 * ψ₀ + torsionPhaseOffset φ i : ℝ) : Real.Angle).toReal
  have hcos_ψ : ∀ i : Fin (n - 1),
      Real.cos (ψ i) = Real.cos ((-1 : ℝ) ^ i.1 * ψ₀ + torsionPhaseOffset φ i) := fun i => by
    have hcoe : (ψ i : Real.Angle) =
        (((-1 : ℝ) ^ i.1 * ψ₀ + torsionPhaseOffset φ i : ℝ) : Real.Angle) := by
      dsimp only [ψ]
      rw [Real.Angle.coe_toReal, Real.Angle.coe_add]
    rw [← Real.Angle.cos_coe, hcoe, Real.Angle.cos_coe]
  have hx_repr : ∀ i : Fin (n - 1), x i = r * Real.cos (ψ i) := fun i => by
    have hi := congrFun huv i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, linearSubspaceVecA_def,
      linearSubspaceVecB_def] at hi
    dsimp [x]
    rw [← hi, hu_cos, hv_sin, hcos_ψ i]
    exact linearSubspace_eval.symm
  have hcos_pos : ∀ i : Fin (n - 1), 0 < Real.cos (ψ i) := fun i => by
    have hi := hx_repr i; have hxp := hx_pos i; nlinarith
  have hψ_mem : ∀ i : Fin (n - 1), ψ i ∈ Set.Ioo (-(π / 2)) (π / 2) := fun i => by
    have hle := Real.Angle.abs_toReal_le_pi
      ((((-1 : ℝ) ^ i.1 * ψ₀ + torsionPhaseOffset φ i : ℝ) : Real.Angle))
    change |ψ i| ≤ π at hle
    rcases abs_le.mp hle with ⟨hm, hp⟩
    have hcp := hcos_pos i
    by_contra hnot
    rw [Set.mem_Ioo, not_and_or, not_lt, not_lt] at hnot
    rcases hnot with h1 | h2
    · have hcn : Real.cos (ψ i) ≤ 0 := by
        have : Real.cos (-ψ i) ≤ 0 :=
          Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos])
        simpa [Real.cos_neg] using this
      linarith
    · have hcn : Real.cos (ψ i) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le h2 (by linarith [Real.pi_pos])
      linarith
  have hφ_eq : ∀ j : Fin (n - 2),
      (φ j : Real.Angle) = ((π - ψ (prevFrameIdx j) - ψ (currFrameIdx j) : ℝ) : Real.Angle) := by
    intro j
    have hp_ang : (ψ (prevFrameIdx j) : Real.Angle) =
        (((-1 : ℝ) ^ (prevFrameIdx j).1 * ψ₀ + torsionPhaseOffset φ (prevFrameIdx j) : ℝ) :
          Real.Angle) := Real.Angle.coe_toReal _
    have hc_ang : (ψ (currFrameIdx j) : Real.Angle) =
        (((-1 : ℝ) ^ (currFrameIdx j).1 * ψ₀ + torsionPhaseOffset φ (currFrameIdx j) : ℝ) :
          Real.Angle) := Real.Angle.coe_toReal _
    rw [Real.Angle.coe_sub, Real.Angle.coe_sub, hp_ang, hc_ang]
    simp only [prevFrameIdx_val, currFrameIdx_val, pow_succ, mul_neg_one, neg_mul,
      Real.Angle.coe_add, Real.Angle.coe_neg]
    have hsucc := congrArg ((↑) : ℝ → Real.Angle) (torsionPhaseOffset_succ φ j)
    simp only [Real.Angle.coe_sub] at hsucc
    rw [hsucc]
    abel
  have hψ0_eq : ψ ⟨0, hn1⟩ = ψ₀ := by
    change (((-1 : ℝ) ^ 0 * ψ₀ + torsionPhaseOffset φ ⟨0, hn1⟩ : ℝ) : Real.Angle).toReal = ψ₀
    rw [torsionPhaseOffset_zero hn1]
    simp only [pow_zero, one_mul, add_zero]
    exact Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr
      ⟨by linarith [hψ₀_mem.1, Real.pi_pos], by linarith [hψ₀_mem.2, Real.pi_pos]⟩
  exact ⟨hu_eq, hu_pos, ψ, ⟨hα, hψ_mem, fun i => by rw [htanα]; exact hx_repr i, hφ_eq⟩,
    htanα, hψ0_eq⟩

/-- **Linear-subspace characterization (span form)**: for $n \ge 3$ and Frenet data
$\theta \in (0, \pi)$, $\phi$, the data admit a phase parametrization if and only if
$x = (\tan(\theta_i / 2))$ lies in $\mathrm{span}\{a, b\}$. -/
theorem exists_phaseParametrization_iff_mem_span_linearSubspace {n : ℕ} (hn : 3 ≤ n)
    {θ : Fin (n - 1) → ℝ} (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π)
    (φ : Fin (n - 2) → ℝ) :
    (∃ α ψ, IsPhaseParametrization θ φ α ψ) ↔
      (fun i => Real.tan (θ i / 2)) ∈
        Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ} := by
  have hn1 : 0 < n - 1 := by omega
  let x : Fin (n - 1) → ℝ := fun i => Real.tan (θ i / 2)
  rw [Submodule.mem_span_pair]
  constructor
  · rintro ⟨α, ψ, -, -, hx_eq, hφ_eq⟩
    let r : ℝ := Real.tan α
    let ψ₀ : ℝ := ψ ⟨0, hn1⟩
    refine ⟨r * Real.cos ψ₀, r * Real.sin ψ₀, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, linearSubspaceVecA_def,
      linearSubspaceVecB_def]
    have hang := phase_eq_angle_alt_add_offset hn1 hφ_eq i
    have hcos : Real.cos (ψ i) =
        Real.cos ((-1 : ℝ) ^ i.1 * ψ₀ + torsionPhaseOffset φ i) := by
      rw [← Real.Angle.cos_coe, hang, Real.Angle.cos_coe]
    rw [hx_eq i, hcos]
    exact linearSubspace_eval.symm
  · rintro ⟨u, v, huv⟩
    obtain ⟨-, -, ψ, hparam, -, -⟩ := phase_of_span_pair hn1 hθ φ huv
    exact ⟨Real.arctan √(u ^ 2 + v ^ 2), ψ, hparam⟩

/-- **Linear-subspace characterization (matrix rank form)**: for $n \ge 3$ and Frenet data
$\theta \in (0, \pi)$, $\phi$, the data admit a phase parametrization if and only if
$\mathrm{rank}[a\ b\ x] = \mathrm{rank}[a\ b]$. -/
theorem exists_phaseParametrization_iff_rank_eq {n : ℕ} (hn : 3 ≤ n)
    {θ : Fin (n - 1) → ℝ} (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π)
    (φ : Fin (n - 2) → ℝ) :
    (∃ α ψ, IsPhaseParametrization θ φ α ψ) ↔
      (linearSubspaceMatrixABX (fun i => Real.tan (θ i / 2)) φ).rank =
        (linearSubspaceMatrixAB φ).rank := by
  rw [exists_phaseParametrization_iff_mem_span_linearSubspace hn hθ φ,
    rank_linearSubspaceMatrixABX_eq_iff_mem_span]

/-- **Linear-subspace characterization (polygon span form)**: a Frenet polygonal curve $P$ with
$n \ge 3$ is a non-orthogonal discrete general helix if and only if
$x \in \mathrm{span}\{a, b\}$. -/
theorem isNonOrthogonalDiscreteGeneralHelix_iff_mem_span_linearSubspace {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    IsNonOrthogonalDiscreteGeneralHelix P ↔
      halfTurningTan P ∈
        Submodule.span ℝ {linearSubspaceVecA (torsionAngle P),
          linearSubspaceVecB (torsionAngle P)} := by
  rw [isNonOrthogonalDiscreteGeneralHelix_iff_exists_phaseParametrization hn hP]
  exact exists_phaseParametrization_iff_mem_span_linearSubspace hn
    (turningAngle_mem_Ioo hP) (torsionAngle P)

/-- **Linear-subspace characterization (polygon rank form)**: a Frenet polygonal curve $P$ with
$n \ge 3$ is a non-orthogonal discrete general helix if and only if
$\mathrm{rank}[a\ b\ x] = \mathrm{rank}[a\ b]$. -/
theorem isNonOrthogonalDiscreteGeneralHelix_iff_rank_eq {n : ℕ} (hn : 3 ≤ n)
    {P : Fin (n + 1) → ℝ³} (hP : IsFrenetPolygonalCurve P) :
    IsNonOrthogonalDiscreteGeneralHelix P ↔
      (linearSubspaceMatrixABX (halfTurningTan P) (torsionAngle P)).rank =
        (linearSubspaceMatrixAB (torsionAngle P)).rank := by
  rw [isNonOrthogonalDiscreteGeneralHelix_iff_mem_span_linearSubspace hn hP,
    rank_linearSubspaceMatrixABX_eq_iff_mem_span]

/-- **Linear-subspace characterization (Frenet-data realizability, span form)**: prescribed Frenet
data $\theta \in (0, \pi)$ and $\phi \in (-\pi, \pi]$ with $n \ge 3$ arise from a non-orthogonal
discrete general helix if and only if $x = (\tan(\theta_i / 2)) \in \mathrm{span}\{a, b\}$. -/
theorem exists_frenet_helix_iff_mem_span_linearSubspace {n : ℕ} (hn : 3 ≤ n)
    {θ : Fin (n - 1) → ℝ} (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π)
    {φ : Fin (n - 2) → ℝ} (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π) :
    (∃ P : Fin (n + 1) → ℝ³,
        IsFrenetPolygonalCurve P ∧ turningAngle P = θ ∧ torsionAngle P = φ ∧
          IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (fun i => Real.tan (θ i / 2)) ∈
        Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ} := by
  rw [exists_frenet_helix_iff_exists_phaseParametrization hn hθ hφ]
  exact exists_phaseParametrization_iff_mem_span_linearSubspace hn hθ φ

/-- **Linear-subspace characterization (Frenet-data realizability, rank form)**: prescribed Frenet
data $\theta \in (0, \pi)$ and $\phi \in (-\pi, \pi]$ with $n \ge 3$ arise from a non-orthogonal
discrete general helix if and only if $\mathrm{rank}[a\ b\ x] = \mathrm{rank}[a\ b]$. -/
theorem exists_frenet_helix_iff_rank_eq {n : ℕ} (hn : 3 ≤ n)
    {θ : Fin (n - 1) → ℝ} (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π)
    {φ : Fin (n - 2) → ℝ} (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π) :
    (∃ P : Fin (n + 1) → ℝ³,
        IsFrenetPolygonalCurve P ∧ turningAngle P = θ ∧ torsionAngle P = φ ∧
          IsNonOrthogonalDiscreteGeneralHelix P) ↔
      (linearSubspaceMatrixABX (fun i => Real.tan (θ i / 2)) φ).rank =
        (linearSubspaceMatrixAB φ).rank := by
  rw [exists_frenet_helix_iff_mem_span_linearSubspace hn hθ hφ,
    rank_linearSubspaceMatrixABX_eq_iff_mem_span]

private lemma range_cols_linearSubspaceMatrixAB_eq_range_pair {n : ℕ} (φ : Fin (n - 2) → ℝ) :
    Set.range (linearSubspaceMatrixAB φ).col =
      Set.range ![linearSubspaceVecA φ, linearSubspaceVecB φ] := by
  ext v; simp only [Set.mem_range]
  constructor <;> rintro ⟨j, rfl⟩ <;> refine ⟨j, ?_⟩ <;>
    fin_cases j <;> ext i <;> simp [linearSubspaceMatrixAB, Matrix.col]

/-- For $n \ge 2$, the columns $a, b \in \mathbb{R}^{n-1}$ of `[a b]` are linearly independent if
and only if $b \neq 0$. -/
theorem linearIndependent_AB_iff_vecB_ne_zero {n : ℕ} (hn : 2 ≤ n)
    (φ : Fin (n - 2) → ℝ) :
    LinearIndependent ℝ ![linearSubspaceVecA φ, linearSubspaceVecB φ] ↔
      linearSubspaceVecB φ ≠ 0 := by
  have hn1 : 0 < n - 1 := Nat.sub_pos_of_lt hn
  constructor
  · intro hli hb0
    have h0 : (0 : ℝ) • linearSubspaceVecA φ + (1 : ℝ) • linearSubspaceVecB φ = 0 := by simp [hb0]
    have hcoeff := (linearIndependent_iff.mp hli) (Finsupp.single 1 1)
      (by simpa [Finsupp.linearCombination_single] using h0)
    exact one_ne_zero (by simpa using congrFun (congrArg DFunLike.coe hcoeff) 1 : (1 : ℝ) = 0)
  · intro hb_ne
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h0 := congrFun hc ⟨0, hn1⟩
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, linearSubspaceVecA_zero hn1, linearSubspaceVecB_zero hn1,
      mul_one, mul_zero, add_zero, Pi.zero_apply] at h0
    have hc1 : c 1 • linearSubspaceVecB φ = 0 := by
      ext i; have hi := congrFun hc i
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
        Pi.smul_apply, smul_eq_mul, h0, zero_mul, zero_add, Pi.zero_apply] at hi
      simpa [Pi.smul_apply, smul_eq_mul] using hi
    have h1 : c 1 = 0 := (smul_eq_zero.mp hc1).resolve_right hb_ne
    intro j; fin_cases j <;> [exact h0; exact h1]

/-- For $n \ge 2$, the matrix $[a\ b]$ has rank $1$ or $2$, with rank $2$ iff $b \neq 0$ and
rank $1$ iff $b = 0$. -/
theorem rank_linearSubspaceMatrixAB_eq_one_or_two {n : ℕ} (hn : 2 ≤ n)
    (φ : Fin (n - 2) → ℝ) :
    ((linearSubspaceMatrixAB φ).rank = 1 ∨ (linearSubspaceMatrixAB φ).rank = 2) ∧
      ((linearSubspaceMatrixAB φ).rank = 2 ↔ linearSubspaceVecB φ ≠ 0) ∧
      ((linearSubspaceMatrixAB φ).rank = 1 ↔ linearSubspaceVecB φ = 0) := by
  have hn1 : 0 < n - 1 := Nat.sub_pos_of_lt hn
  have hle : (linearSubspaceMatrixAB φ).rank ≤ 2 := by
    simpa using Matrix.rank_le_width (linearSubspaceMatrixAB φ)
  have hpos : 0 < (linearSubspaceMatrixAB φ).rank := by
    rw [Matrix.rank_eq_finrank_span_cols, range_cols_linearSubspaceMatrixAB]
    refine Nat.pos_of_ne_zero fun hzero => ?_
    rw [Submodule.finrank_eq_zero, Submodule.span_eq_bot] at hzero
    have h0 := congrFun (hzero _ (Set.mem_insert _ _)) ⟨0, hn1⟩
    rw [linearSubspaceVecA_zero hn1] at h0
    exact one_ne_zero h0
  have htwo : (linearSubspaceMatrixAB φ).rank = 2 ↔ linearSubspaceVecB φ ≠ 0 := by
    rw [Matrix.rank_eq_finrank_span_cols, range_cols_linearSubspaceMatrixAB_eq_range_pair]
    constructor
    · intro hrank
      have hli : LinearIndependent ℝ ![linearSubspaceVecA φ, linearSubspaceVecB φ] := by
        rw [linearIndependent_iff_card_eq_finrank_span, Set.finrank, Fintype.card_fin]
        exact hrank.symm
      exact (linearIndependent_AB_iff_vecB_ne_zero hn φ).mp hli
    · intro hb
      have hli := (linearIndependent_AB_iff_vecB_ne_zero hn φ).mpr hb
      simpa [Set.finrank] using finrank_span_eq_card hli
  have hone : (linearSubspaceMatrixAB φ).rank = 1 ↔ linearSubspaceVecB φ = 0 :=
    ⟨fun h1 => by by_contra hb; have := htwo.mpr hb; omega,
     fun hb0 => by by_contra h1; have h2 : (linearSubspaceMatrixAB φ).rank = 2 := by omega
                   exact (htwo.mp h2) hb0⟩
  exact ⟨by omega, htwo, hone⟩

/-- For $u > 0$ and $v \in \mathbb{R}$, the principal argument $\arg(u + \mathrm{i}v)$ equals
$\arctan(v / u)$, matching the two-argument $\mathrm{atan2}(v, u)$ branch on $u > 0$. -/
theorem arg_eq_arctan_div_of_pos {u v : ℝ} (hu : 0 < u) :
    Complex.arg ⟨u, v⟩ = Real.arctan (v / u) := by
  have hmem : Complex.arg ⟨u, v⟩ ∈ Set.Ioo (-(π / 2)) (π / 2) :=
    abs_lt.mp (Complex.abs_arg_lt_pi_div_two_iff.mpr (Or.inl hu))
  rw [← Real.arctan_tan hmem.1 hmem.2, Complex.tan_arg]

/-- **Linear-subspace rank-2 formula**: when $\mathrm{rank}[a\ b] = 2$ and
$x \in \mathrm{span}\{a, b\}$ with $x_i > 0$, the representation $x = u a + v b$ has unique
coefficients $(u, v)$, satisfies $u = x_0 > 0$, and reconstructs $\tan\alpha = \sqrt{u^2 + v^2}$
and $\psi_0 = \arg(u + \mathrm{i}v) = \arctan(v / u) \in (-\pi/2, \pi/2)$. -/
theorem linearSubspace_rank_two_formula {n : ℕ} (hn : 3 ≤ n) {θ : Fin (n - 1) → ℝ}
    (hθ : ∀ i : Fin (n - 1), θ i ∈ Set.Ioo 0 π) (φ : Fin (n - 2) → ℝ)
    (hrank : (linearSubspaceMatrixAB φ).rank = 2)
    (hmem : (fun i => Real.tan (θ i / 2)) ∈
      Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ}) :
    let x : Fin (n - 1) → ℝ := fun i => Real.tan (θ i / 2)
    ∃! uv : ℝ × ℝ,
      x = uv.1 • linearSubspaceVecA φ + uv.2 • linearSubspaceVecB φ ∧
      uv.1 = x ⟨0, by omega⟩ ∧ 0 < uv.1 ∧
      ∃ ψ : Fin (n - 1) → ℝ,
        IsPhaseParametrization θ φ (Real.arctan √(uv.1 ^ 2 + uv.2 ^ 2)) ψ ∧
        Real.tan (Real.arctan √(uv.1 ^ 2 + uv.2 ^ 2)) = √(uv.1 ^ 2 + uv.2 ^ 2) ∧
        ψ ⟨0, by omega⟩ = Complex.arg ⟨uv.1, uv.2⟩ := by
  intro x
  have hn1 : 0 < n - 1 := by omega
  have hli : LinearIndependent ℝ ![linearSubspaceVecA φ, linearSubspaceVecB φ] :=
    (linearIndependent_AB_iff_vecB_ne_zero (by omega) φ).mpr
      ((rank_linearSubspaceMatrixAB_eq_one_or_two (by omega) φ).2.1.mp hrank)
  rcases Submodule.mem_span_pair.mp hmem with ⟨u, v, huv⟩
  obtain ⟨hu_eq, hu_pos, ψ, hparam, htanα, hψ0_eq⟩ := phase_of_span_pair hn1 hθ φ huv
  refine ⟨(u, v), ⟨huv.symm, hu_eq, hu_pos, ψ, hparam, htanα, hψ0_eq⟩, ?_⟩
  rintro ⟨u', v'⟩ ⟨huv', -, -, -⟩
  have hdiff : (u' - u) • linearSubspaceVecA φ + (v' - v) • linearSubspaceVecB φ = 0 := by
    have heq' : u' • linearSubspaceVecA φ + v' • linearSubspaceVecB φ =
        u • linearSubspaceVecA φ + v • linearSubspaceVecB φ := huv'.symm.trans huv.symm
    ext i; have hi := congrFun heq' i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi ⊢; linarith
  have hc : ∀ j : Fin 2, (![u' - u, v' - v] j) = 0 := by
    refine (Fintype.linearIndependent_iff.mp hli) ![u' - u, v' - v] ?_
    simpa [Fin.sum_univ_two] using hdiff
  exact Prod.ext (sub_eq_zero.mp (hc 0)) (sub_eq_zero.mp (hc 1))

private lemma sin_angle_eq_zero_iff_zero_or_pi {φ : ℝ} (hφ : φ ∈ Set.Ioc (-π) π) :
    Real.sin φ = 0 ↔ φ = 0 ∨ φ = π := by
  have h := Real.Angle.sin_eq_zero_iff (θ := (φ : Real.Angle))
  rw [Real.Angle.sin_coe] at h; rw [h]
  constructor
  · rintro (h0 | hpi)
    · left; rw [← Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hφ, h0, Real.Angle.toReal_zero]
    · right; rw [← Real.Angle.toReal_coe_eq_self_iff_mem_Ioc.mpr hφ, hpi, Real.Angle.toReal_pi]
  · rintro (rfl | rfl) <;> [exact Or.inl Real.Angle.coe_zero; exact Or.inr rfl]

/-- **Rank-drop characterization (`\label{rem:linear-test}`)**: for $n \ge 3$ and
$\phi_j \in (-\pi, \pi]$,
$\mathrm{rank}[a\ b] = 1 \iff b = 0 \iff \forall j,\, \phi_j = 0 \lor \phi_j = \pi$. -/
theorem rank_linearSubspaceMatrixAB_eq_one_iff {n : ℕ} (hn : 3 ≤ n) {φ : Fin (n - 2) → ℝ}
    (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π) :
    ((linearSubspaceMatrixAB φ).rank = 1 ↔ linearSubspaceVecB φ = 0) ∧
      (linearSubspaceVecB φ = 0 ↔ ∀ j : Fin (n - 2), φ j = 0 ∨ φ j = π) := by
  have h1 := (rank_linearSubspaceMatrixAB_eq_one_or_two (by omega) φ).2.2
  have h2 : linearSubspaceVecB φ = 0 ↔ ∀ j : Fin (n - 2), φ j = 0 ∨ φ j = π := by
    constructor
    · intro hb0 j
      have hsin_all : ∀ i : Fin (n - 1), Real.sin (torsionPhaseOffset φ i) = 0 := fun i => by
        have hi := congrFun hb0 i
        rw [linearSubspaceVecB_def, Pi.zero_apply, mul_eq_zero] at hi
        exact hi.resolve_left (by rcases neg_one_pow_eq_or ℝ i.1 with h | h <;> simp [h])
      have hp : Real.Angle.sin (torsionPhaseOffset φ (prevFrameIdx j) : Real.Angle) = 0 := by
        simpa [Real.Angle.sin_coe] using hsin_all (prevFrameIdx j)
      have hc : Real.Angle.sin (torsionPhaseOffset φ (currFrameIdx j) : Real.Angle) = 0 := by
        simpa [Real.Angle.sin_coe] using hsin_all (currFrameIdx j)
      rw [Real.Angle.sin_eq_zero_iff] at hp hc
      have hφ_ang : (φ j : Real.Angle) =
          (π : Real.Angle) - (torsionPhaseOffset φ (prevFrameIdx j) : Real.Angle) -
            (torsionPhaseOffset φ (currFrameIdx j) : Real.Angle) := by
        have hsucc := congrArg ((↑) : ℝ → Real.Angle) (torsionPhaseOffset_succ φ j)
        rw [Real.Angle.coe_sub, Real.Angle.coe_sub] at hsucc; rw [hsucc]; abel
      have hφ_sin : Real.sin (φ j) = 0 := by
        rw [← Real.Angle.sin_coe, Real.Angle.sin_eq_zero_iff]
        rcases hp with hp | hp <;> rcases hc with hc | hc <;> rw [hp, hc] at hφ_ang
        · right; simpa using hφ_ang
        · left; rw [sub_zero, sub_self] at hφ_ang; exact hφ_ang
        · left; rw [sub_self, sub_zero] at hφ_ang; exact hφ_ang
        · right; rw [hφ_ang, sub_self, zero_sub, Real.Angle.neg_coe_pi]
      exact (sin_angle_eq_zero_iff_zero_or_pi (hφ j)).mp hφ_sin
    · intro hzp
      have hsin_all : ∀ (m : ℕ) (hm : m < n - 1), Real.sin (torsionPhaseOffset φ ⟨m, hm⟩) = 0 := by
        intro m; induction m with
        | zero => intro hm; rw [torsionPhaseOffset_zero hm, Real.sin_zero]
        | succ m ih =>
          intro hm; have hm0 : m < n - 1 := Nat.lt_of_succ_lt hm
          let j : Fin (n - 2) := ⟨m, by omega⟩
          change Real.sin (torsionPhaseOffset φ (currFrameIdx j)) = 0
          have hj_prev : prevFrameIdx j = ⟨m, hm0⟩ := rfl
          rw [torsionPhaseOffset_succ φ j, hj_prev,
            show π - φ j - torsionPhaseOffset φ ⟨m, hm0⟩ =
              π - (φ j + torsionPhaseOffset φ ⟨m, hm0⟩) by ring,
            Real.sin_pi_sub, Real.sin_add, ih hm0, mul_zero, add_zero]
          rcases hzp j with hj | hj <;> simp [hj]
      ext i; rw [linearSubspaceVecB_def, hsin_all i.1 i.2, mul_zero, Pi.zero_apply]
  exact ⟨h1, h2⟩

/-- **Linear-subspace rank-1 alternating case**: when $\mathrm{rank}[a\ b] = 1$,
$x \in \mathrm{span}\{a, b\}$, $x_i > 0$, and $\phi_j \in (-\pi, \pi]$, necessarily
$\phi_j = \pi$ for all $j$ and $x$ is constant. -/
theorem linearSubspace_rank_one_alternating {n : ℕ} (hn : 3 ≤ n) {x : Fin (n - 1) → ℝ}
    (hx : ∀ i : Fin (n - 1), 0 < x i) {φ : Fin (n - 2) → ℝ}
    (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π)
    (hrank : (linearSubspaceMatrixAB φ).rank = 1)
    (hmem : x ∈ Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ}) :
    (∀ j : Fin (n - 2), φ j = π) ∧ ∀ i : Fin (n - 1), x i = x ⟨0, by omega⟩ := by
  have hn1 : 0 < n - 1 := by omega
  have hb0 := (rank_linearSubspaceMatrixAB_eq_one_iff hn hφ).1.mp hrank
  have hzp := (rank_linearSubspaceMatrixAB_eq_one_iff hn hφ).2.mp hb0
  rcases Submodule.mem_span_pair.mp hmem with ⟨u, v, huv⟩
  have hx_eq : ∀ i : Fin (n - 1), x i = u * linearSubspaceVecA φ i := fun i => by
    have hi := congrFun huv i; have hbi := congrFun hb0 i
    rw [Pi.add_apply, Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul, hbi,
      Pi.zero_apply, mul_zero, add_zero] at hi
    exact hi.symm
  have hu_eq : u = x ⟨0, hn1⟩ := by
    have h0 := hx_eq ⟨0, hn1⟩; rw [linearSubspaceVecA_zero hn1, mul_one] at h0; exact h0.symm
  have hu_pos : 0 < u := hu_eq ▸ hx ⟨0, hn1⟩
  have ha_eq : ∀ i : Fin (n - 1), linearSubspaceVecA φ i = 1 := fun i => by
    have hsin : Real.sin (torsionPhaseOffset φ i) = 0 := by
      have hi := congrFun hb0 i; rw [linearSubspaceVecB_def, Pi.zero_apply, mul_eq_zero] at hi
      exact hi.resolve_left (by rcases neg_one_pow_eq_or ℝ i.1 with h | h <;> simp [h])
    have hsq := Real.sin_sq_add_cos_sq (torsionPhaseOffset φ i)
    rw [hsin, zero_pow two_ne_zero, zero_add, sq_eq_one_iff] at hsq
    rcases hsq with ha1 | ham1
    · exact ha1
    · have hneg : x i = -u := by rw [hx_eq i, linearSubspaceVecA_def, ham1]; ring
      linarith [hx i, hu_pos]
  have hpi : ∀ j : Fin (n - 2), φ j = π := fun j => by
    rcases hzp j with h0 | hpi
    · have hsucc := torsionPhaseOffset_succ φ j; rw [h0, sub_zero] at hsucc
      have hcos : linearSubspaceVecA φ (currFrameIdx j) =
          -linearSubspaceVecA φ (prevFrameIdx j) := by
        rw [linearSubspaceVecA_def, linearSubspaceVecA_def, hsucc, Real.cos_pi_sub]
      rw [ha_eq (currFrameIdx j), ha_eq (prevFrameIdx j)] at hcos; linarith
    · exact hpi
  exact ⟨hpi, fun i => by rw [hx_eq i, ha_eq i, mul_one, hu_eq]⟩

/-- **Zero-torsion rejection (`\label{rem:linear-test}`)**: if $\phi_j = 0$, then
$(a_{j+1}, b_{j+1}) = -(a_j, b_j)$, so any $x \in \mathrm{span}\{a, b\}$ satisfies
$x_{j+1} = -x_j$, contradicting $x_j, x_{j+1} > 0$. -/
theorem mem_span_linearSubspace_rejects_zero_torsion {n : ℕ} {x : Fin (n - 1) → ℝ}
    {φ : Fin (n - 2) → ℝ} (j : Fin (n - 2)) (hφj : φ j = 0) :
    linearSubspaceVecA φ (currFrameIdx j) = -linearSubspaceVecA φ (prevFrameIdx j) ∧
      linearSubspaceVecB φ (currFrameIdx j) = -linearSubspaceVecB φ (prevFrameIdx j) ∧
      (x ∈ Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ} →
        x (currFrameIdx j) = -x (prevFrameIdx j)) := by
  have ha : linearSubspaceVecA φ (currFrameIdx j) = -linearSubspaceVecA φ (prevFrameIdx j) := by
    rw [linearSubspaceVecA_def, linearSubspaceVecA_def, torsionPhaseOffset_succ φ j, hφj,
      sub_zero, Real.cos_pi_sub]
  have hb : linearSubspaceVecB φ (currFrameIdx j) = -linearSubspaceVecB φ (prevFrameIdx j) := by
    rw [linearSubspaceVecB_def, linearSubspaceVecB_def, torsionPhaseOffset_succ φ j, hφj,
      sub_zero, Real.sin_pi_sub, currFrameIdx_val, prevFrameIdx_val, pow_succ]; ring
  refine ⟨ha, hb, fun hmem => ?_⟩
  rcases Submodule.mem_span_pair.mp hmem with ⟨u, v, huv⟩
  have hc := congrFun huv (currFrameIdx j); have hp := congrFun huv (prevFrameIdx j)
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hc hp
  rw [← hc, ← hp, ha, hb]; ring

/-- **Equivalence of uniqueness conditions on the helical locus (`\label{rem:linear-test}`)**:
when $x_i > 0$, $\phi_j \in (-\pi, \pi]$, and $x \in \mathrm{span}\{a, b\}$, we have
$\mathrm{rank}[a\ b] = 2 \iff \exists j,\, \phi_j \neq \pi$. -/
theorem rank_linearSubspaceMatrixAB_eq_two_iff_on_helical_locus {n : ℕ} (hn : 3 ≤ n)
    {x : Fin (n - 1) → ℝ} (hx : ∀ i : Fin (n - 1), 0 < x i) {φ : Fin (n - 2) → ℝ}
    (hφ : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π)
    (hmem : x ∈ Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ}) :
    (linearSubspaceMatrixAB φ).rank = 2 ↔ ∃ j : Fin (n - 2), φ j ≠ π := by
  have h12 := (rank_linearSubspaceMatrixAB_eq_one_or_two (by omega) φ).1
  constructor
  · intro hr2; by_contra hall; push Not at hall
    have hb0 := (rank_linearSubspaceMatrixAB_eq_one_iff hn hφ).2.mpr (fun j => Or.inr (hall j))
    have hr1 := (rank_linearSubspaceMatrixAB_eq_one_iff hn hφ).1.mpr hb0
    omega
  · rintro ⟨j, hj⟩
    rcases h12 with hr1 | hr2
    · exact absurd ((linearSubspace_rank_one_alternating hn hx hφ hr1 hmem).1 j) hj
    · exact hr2

/-- **Vacuity of the weaker rank condition (`\label{rem:linear-test}`)**: whenever $b = 0$, every
vector $x \in \mathbb{R}^{n-1}$ (whether helical or not) satisfies
$\mathrm{rank}[a\ b\ x] \le 2$. -/
theorem rank_linearSubspaceMatrixABX_le_two_of_vecB_eq_zero {n : ℕ} (x : Fin (n - 1) → ℝ)
    {φ : Fin (n - 2) → ℝ} (hb0 : linearSubspaceVecB φ = 0) :
    (linearSubspaceMatrixABX x φ).rank ≤ 2 := by
  rw [Matrix.rank_eq_finrank_span_cols, range_cols_linearSubspaceMatrixABX, hb0]
  have hspan : Submodule.span ℝ
      ({x, linearSubspaceVecA φ, (0 : Fin (n - 1) → ℝ)} : Set (Fin (n - 1) → ℝ)) =
      Submodule.span ℝ (Set.range ![x, linearSubspaceVecA φ]) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro v (rfl | rfl | rfl)
      · exact Submodule.subset_span ⟨0, rfl⟩
      · exact Submodule.subset_span ⟨1, rfl⟩
      · exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      fin_cases j
      · exact Submodule.subset_span (Set.mem_insert _ _)
      · exact Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  rw [hspan]
  have hle := finrank_range_le_card (R := ℝ) ![x, linearSubspaceVecA φ]
  rw [Set.finrank] at hle; simpa using hle

/-- **Explicit non-helical witness for rank-$\le 2$ vacuity (`\label{rem:linear-test}`)**: for any
$n \ge 3$ with $\phi_j = \pi$ and positive nonconstant $x_i = i + 1$, one has
$\mathrm{rank}[a\ b] = 1$ and $\mathrm{rank}[a\ b\ x] \le 2$, yet $x \notin \mathrm{span}\{a, b\}$
and $\mathrm{rank}[a\ b\ x] \neq \mathrm{rank}[a\ b]$. -/
theorem rank_linearSubspaceMatrixABX_le_two_not_rank_eq_example {n : ℕ} (hn : 3 ≤ n) :
    let φ : Fin (n - 2) → ℝ := fun _ => π
    let x : Fin (n - 1) → ℝ := fun i => (i.1 : ℝ) + 1
    (∀ i : Fin (n - 1), 0 < x i) ∧
      (linearSubspaceMatrixAB φ).rank = 1 ∧
      (linearSubspaceMatrixABX x φ).rank ≤ 2 ∧
      (linearSubspaceMatrixABX x φ).rank ≠ (linearSubspaceMatrixAB φ).rank ∧
      x ∉ Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ} := by
  intro φ x
  have hx_pos : ∀ i : Fin (n - 1), 0 < x i := fun i => by dsimp [x]; positivity
  have hφ_mem : ∀ j : Fin (n - 2), φ j ∈ Set.Ioc (-π) π := fun _ =>
    ⟨by linarith [Real.pi_pos], le_rfl⟩
  have hb0 : linearSubspaceVecB φ = 0 :=
    (rank_linearSubspaceMatrixAB_eq_one_iff hn hφ_mem).2.mpr fun _ => Or.inr rfl
  have hrAB : (linearSubspaceMatrixAB φ).rank = 1 :=
    (rank_linearSubspaceMatrixAB_eq_one_iff hn hφ_mem).1.mpr hb0
  have hx_not_mem : x ∉ Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ} := by
    intro hmem
    have h1 := (linearSubspace_rank_one_alternating hn hx_pos hφ_mem hrAB hmem).2 ⟨1, by omega⟩
    dsimp [x] at h1; norm_num at h1
  exact ⟨hx_pos, hrAB, rank_linearSubspaceMatrixABX_le_two_of_vecB_eq_zero x hb0,
    mt (rank_linearSubspaceMatrixABX_eq_iff_mem_span x φ).mp hx_not_mem, hx_not_mem⟩

/-- **Existence of least-squares minimizer (`\label{rem:linear-test}`)**: for any
$x \in \mathbb{R}^{n-1}$ and torsion angles $\phi$, the residual infimum
$\inf_{u, v \in \mathbb{R}} \|x - ua - vb\|_2$ is attained at some $(u, v) \in \mathbb{R}^2$. -/
theorem exists_norm_sub_span_linearSubspace_eq_iInf {n : ℕ} (x : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) :
    ∃ p : ℝ × ℝ,
      ‖WithLp.toLp 2 (x - (p.1 • linearSubspaceVecA φ + p.2 • linearSubspaceVecB φ))‖ =
        ⨅ q : ℝ × ℝ,
          ‖WithLp.toLp 2 (x - (q.1 • linearSubspaceVecA φ + q.2 • linearSubspaceVecB φ))‖ := by
  let a' : EuclideanSpace ℝ (Fin (n - 1)) := WithLp.toLp 2 (linearSubspaceVecA φ)
  let b' : EuclideanSpace ℝ (Fin (n - 1)) := WithLp.toLp 2 (linearSubspaceVecB φ)
  let x' : EuclideanSpace ℝ (Fin (n - 1)) := WithLp.toLp 2 x
  let S' : Submodule ℝ (EuclideanSpace ℝ (Fin (n - 1))) := Submodule.span ℝ {a', b'}
  have hnorm_eq : ∀ q : ℝ × ℝ,
      ‖WithLp.toLp 2 (x - (q.1 • linearSubspaceVecA φ + q.2 • linearSubspaceVecB φ))‖ =
        ‖x' - (q.1 • a' + q.2 • b')‖ := fun q => by
    rw [WithLp.toLp_sub, WithLp.toLp_add, WithLp.toLp_smul, WithLp.toLp_smul]
  obtain ⟨v, hv_mem, hv_min⟩ :=
    S'.exists_norm_eq_iInf_of_complete_subspace S'.isComplete_of_finiteDimensional x'
  rcases Submodule.mem_span_pair.mp hv_mem with ⟨u, v₀, huv⟩
  refine ⟨(u, v₀), ?_⟩
  rw [hnorm_eq (u, v₀), huv, hv_min]
  have hbdd_S' : BddBelow (Set.range fun w : (S' : Set (EuclideanSpace ℝ (Fin (n - 1)))) =>
      ‖x' - (w : EuclideanSpace ℝ (Fin (n - 1)))‖) := ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
  have hbdd_q : BddBelow (Set.range fun q : ℝ × ℝ =>
      ‖WithLp.toLp 2 (x - (q.1 • linearSubspaceVecA φ + q.2 • linearSubspaceVecB φ))‖) :=
    ⟨0, by rintro _ ⟨q, rfl⟩; exact norm_nonneg _⟩
  apply le_antisymm
  · exact le_ciInf fun q => by
      rw [hnorm_eq q]
      exact ciInf_le hbdd_S' ⟨q.1 • a' + q.2 • b', Submodule.mem_span_pair.mpr ⟨q.1, q.2, rfl⟩⟩
  · refine le_ciInf fun w => ?_
    rcases Submodule.mem_span_pair.mp w.2 with ⟨q₁, q₂, hq⟩
    exact le_trans (ciInf_le hbdd_q (q₁, q₂)) (by rw [hnorm_eq (q₁, q₂), hq])

/-- **Least-squares residual equivalence (`\label{rem:linear-test}`)**: for any
$x \in \mathbb{R}^{n-1}$ and torsion angles $\phi$,
$\inf_{u, v \in \mathbb{R}} \|x - ua - vb\|_2 = 0$ if and only if
$x \in \mathrm{span}\{a, b\}$. -/
theorem iInf_norm_sub_span_linearSubspace_eq_zero_iff {n : ℕ} (x : Fin (n - 1) → ℝ)
    (φ : Fin (n - 2) → ℝ) :
    (⨅ p : ℝ × ℝ,
      ‖WithLp.toLp 2 (x - (p.1 • linearSubspaceVecA φ + p.2 • linearSubspaceVecB φ))‖) = 0 ↔
      x ∈ Submodule.span ℝ {linearSubspaceVecA φ, linearSubspaceVecB φ} := by
  have hbdd : BddBelow (Set.range fun p : ℝ × ℝ =>
      ‖WithLp.toLp 2 (x - (p.1 • linearSubspaceVecA φ + p.2 • linearSubspaceVecB φ))‖) :=
    ⟨0, by rintro _ ⟨p, rfl⟩; exact norm_nonneg _⟩
  constructor
  · intro hinf
    obtain ⟨p, hp⟩ := exists_norm_sub_span_linearSubspace_eq_iInf x φ
    rw [hinf, norm_eq_zero, WithLp.toLp_eq_zero, sub_eq_zero] at hp
    exact Submodule.mem_span_pair.mpr ⟨p.1, p.2, hp.symm⟩
  · intro hx
    rcases Submodule.mem_span_pair.mp hx with ⟨u, v, huv⟩
    exact le_antisymm (le_trans (ciInf_le hbdd (u, v)) (by simp [huv]))
      (le_ciInf fun _ => norm_nonneg _)

end LinearSubspaceCharacterization

end Papers.arxiv_2609_00673
