module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Debraj Banerjee, Santanu Mahapatra, Kunal N. Chaudhury,
"Local-Minima-Preserving Continuous Relaxation of Ising Problems",
arXiv:2606.30333 (v1), https://arxiv.org/abs/2606.30333.
Original paper copyright (c) 2026 by the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Optimization.Qubo.Basic
public import Mathlib.InformationTheory.Hamming

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Positivity

/-!
# Discrete Ising Model, One-Flip Local Optimality, Rigidity, and Margin

Discrete foundations for homogeneous and external-field Ising models on the Hamming cube
$\{-1, 1\}^n$ (in `namespace Papers.arxiv_2606_30333`):

1. Symmetric zero-diagonal coupling matrices `Papers.arxiv_2606_30333.IsCouplingMatrix`, the
   homogeneous Ising energy `Papers.arxiv_2606_30333.isingEnergy`, and the external-field Ising
   energy `Papers.arxiv_2606_30333.isingExtEnergy`.
2. Single-spin flip `Papers.arxiv_2606_30333.flipSpin`, the radius-1 Hamming ball
   `Papers.arxiv_2606_30333.hammingBallOne`, and one-flip local optimality
   `Papers.arxiv_2606_30333.IsOneFlipLocalMin`.
3. Characterization of one-flip local minima via `0 ≤ s i * (J *ᵥ s) i`
   (`Papers.arxiv_2606_30333.isOneFlipLocalMin_iff_coord_nonneg`) and the synchronization score
   `Papers.arxiv_2606_30333.syncScore`.
4. The rigidity lemma
   (`Papers.arxiv_2606_30333.coupling_eq_zero_of_forall_isIsingSpinVec_nonneg`), the violation
   margin `Papers.arxiv_2606_30333.isingMargin`, positivity for nonzero couplings, scaling
   homogeneity, and the finite-precision lower bound
   `Papers.arxiv_2606_30333.lsb_le_isingMargin`.

## Main declarations

- `Papers.arxiv_2606_30333.IsCouplingMatrix`, `Papers.arxiv_2606_30333.isingEnergy`,
  `Papers.arxiv_2606_30333.isingExtEnergy`.
- `Papers.arxiv_2606_30333.flipSpin`, `Papers.arxiv_2606_30333.hammingBallOne`,
  `Papers.arxiv_2606_30333.IsOneFlipLocalMin`, `Papers.arxiv_2606_30333.isingLocalMinSet`.
- `Papers.arxiv_2606_30333.isingEnergy_flipSpin_sub`,
  `Papers.arxiv_2606_30333.isOneFlipLocalMin_iff_coord_nonneg`,
  `Papers.arxiv_2606_30333.coord_eq_sign_of_isOneFlipLocalMin`,
  `Papers.arxiv_2606_30333.syncScore`, `Papers.arxiv_2606_30333.syncScore_eq_one_iff`.
- `Papers.arxiv_2606_30333.matrix_eq_zero_of_diag_zero_of_forall_isIsingSpinVec_nonneg`,
  `Papers.arxiv_2606_30333.coupling_eq_zero_of_forall_isIsingSpinVec_nonneg`,
  `Papers.arxiv_2606_30333.exists_violating_spin_of_ne_zero`,
  `Papers.arxiv_2606_30333.isingMarginSet`, `Papers.arxiv_2606_30333.isingMargin`,
  `Papers.arxiv_2606_30333.isingMargin_pos`, `Papers.arxiv_2606_30333.isingMargin_le_of_lt`,
  `Papers.arxiv_2606_30333.isingMargin_smul`,
  `Papers.arxiv_2606_30333.one_le_isingMargin_of_int`,
  `Papers.arxiv_2606_30333.lsb_le_isingMargin`,
  `Papers.arxiv_2606_30333.half_le_isingMargin_of_half_int`.

## Source correspondence

- `\label{eq:IsingModel}` (`isingExtEnergy`), `\label{eq:IsingE}` (`isingEnergy`).
- `\label{eq:hamming_dist}`, `\label{def{one_flip_loc_minima}}` (`hammingBallOne`,
  `IsOneFlipLocalMin`, `isingLocalMinSet`).
- `\label{lemma:one_flip_local_optima}` (`isingEnergy_flipSpin_sub`,
  `isOneFlipLocalMin_iff_coord_nonneg`, `coord_eq_sign_of_isOneFlipLocalMin`).
- `\label{eq:sync}` (`syncScore`, `syncScore_eq_one_iff`).
- `\label{lem:rigidity}` (`coupling_eq_zero_of_forall_isIsingSpinVec_nonneg`,
  `exists_violating_spin_of_ne_zero`).
- `\label{eq:define_gamma}` (`isingMarginSet`, `isingMargin`, `isingMargin_pos`,
  `isingMargin_smul`).
- `\label{prop:general_low_bound_gamma}` (`lsb_le_isingMargin`),
  `\label{rem:discuss_gamma}` (`one_le_isingMargin_of_int`, `half_le_isingMargin_of_half_int`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix

namespace Papers.arxiv_2606_30333

/-! ### Coupling matrices and Ising energies -/

section CouplingAndEnergy

variable {n : ℕ}

/-- A matrix `J : Matrix (Fin n) (Fin n) ℝ` is an Ising coupling matrix if it is symmetric and has
zero diagonal (`Jᵀ = J` and `J i i = 0` for all `i`). -/
def IsCouplingMatrix (J : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  J.IsSymm ∧ ∀ i, J i i = 0

/-- Definitional formula for `IsCouplingMatrix`. -/
theorem isCouplingMatrix_def (J : Matrix (Fin n) (Fin n) ℝ) :
    IsCouplingMatrix J = (J.IsSymm ∧ ∀ i, J i i = 0) := rfl

@[simp, grind =]
theorem isCouplingMatrix_iff {J : Matrix (Fin n) (Fin n) ℝ} :
    IsCouplingMatrix J ↔ J.IsSymm ∧ ∀ i, J i i = 0 := Iff.rfl

/-- Symmetry of a coupling matrix. -/
theorem IsCouplingMatrix.isSymm {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsCouplingMatrix J) :
    J.IsSymm := hJ.1

/-- Zero diagonal of a coupling matrix. -/
theorem IsCouplingMatrix.diag_zero {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsCouplingMatrix J)
    (i : Fin n) : J i i = 0 := hJ.2 i

/-- Entry symmetry of a coupling matrix. -/
theorem IsCouplingMatrix.apply_comm {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsCouplingMatrix J)
    (i j : Fin n) : J i j = J j i :=
  congrFun (congrFun hJ.1 j) i

/-- The zero matrix is a coupling matrix. -/
theorem isCouplingMatrix_zero : IsCouplingMatrix (0 : Matrix (Fin n) (Fin n) ℝ) :=
  ⟨Matrix.isSymm_zero, fun _ ↦ rfl⟩

/-- Scalar multiplication preserves `IsCouplingMatrix`. -/
theorem isCouplingMatrix_smul (c : ℝ) {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsCouplingMatrix J) :
    IsCouplingMatrix (c • J) :=
  ⟨hJ.isSymm.smul c, fun i ↦ by simp [hJ.diag_zero i]⟩

/-- Negation preserves `IsCouplingMatrix`. -/
theorem isCouplingMatrix_neg {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsCouplingMatrix J) :
    IsCouplingMatrix (-J) :=
  ⟨hJ.isSymm.neg, fun i ↦ by simp [hJ.diag_zero i]⟩

/-- Addition preserves `IsCouplingMatrix`. -/
theorem isCouplingMatrix_add {J₁ J₂ : Matrix (Fin n) (Fin n) ℝ}
    (h₁ : IsCouplingMatrix J₁) (h₂ : IsCouplingMatrix J₂) : IsCouplingMatrix (J₁ + J₂) :=
  ⟨h₁.isSymm.add h₂.isSymm, fun i ↦ by simp [h₁.diag_zero i, h₂.diag_zero i]⟩

/-- Homogeneous Ising energy `-(1 / 2) * (s ⬝ᵥ J *ᵥ s)`. -/
noncomputable def isingEnergy (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (s ⬝ᵥ (J *ᵥ s))

/-- Definitional formula for `isingEnergy`. -/
theorem isingEnergy_def (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    isingEnergy J s = -(1 / 2 : ℝ) * (s ⬝ᵥ (J *ᵥ s)) := rfl

@[simp, grind =]
theorem isingEnergy_apply (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    isingEnergy J s = -(1 / 2 : ℝ) * (s ⬝ᵥ (J *ᵥ s)) := rfl

/-- Homogeneous Ising energy is homogeneous of degree two under scalar multiplication. -/
theorem isingEnergy_smul (J : Matrix (Fin n) (Fin n) ℝ) (c : ℝ) (s : Fin n → ℝ) :
    isingEnergy J (c • s) = c ^ 2 * isingEnergy J s := by
  simp only [isingEnergy_apply, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

/-- Homogeneous Ising energy of `-s` equals that of `s`. -/
theorem isingEnergy_neg (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    isingEnergy J (-s) = isingEnergy J s := by
  simpa using isingEnergy_smul J (-1) s

/-- Ising energy with an external field vector `h`: `-(1 / 2) * (s ⬝ᵥ J *ᵥ s) - h ⬝ᵥ s`. -/
noncomputable def isingExtEnergy (J : Matrix (Fin n) (Fin n) ℝ) (h s : Fin n → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (s ⬝ᵥ (J *ᵥ s)) - h ⬝ᵥ s

/-- Definitional formula for `isingExtEnergy`. -/
theorem isingExtEnergy_def (J : Matrix (Fin n) (Fin n) ℝ) (h s : Fin n → ℝ) :
    isingExtEnergy J h s = -(1 / 2 : ℝ) * (s ⬝ᵥ (J *ᵥ s)) - h ⬝ᵥ s := rfl

@[simp, grind =]
theorem isingExtEnergy_apply (J : Matrix (Fin n) (Fin n) ℝ) (h s : Fin n → ℝ) :
    isingExtEnergy J h s = -(1 / 2 : ℝ) * (s ⬝ᵥ (J *ᵥ s)) - h ⬝ᵥ s := rfl

/-- With zero external field, `isingExtEnergy` reduces to `isingEnergy`. -/
theorem isingExtEnergy_zero_field (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    isingExtEnergy J 0 s = isingEnergy J s := by
  simp

end CouplingAndEnergy

/-! ### One-flip neighbors, Hamming ball, and one-flip local minima -/

section OneFlipLocalMin

variable {n : ℕ}

/-- Negate coordinate `i` of a vector `s : Fin n → ℝ`. -/
def flipSpin (s : Fin n → ℝ) (i : Fin n) : Fin n → ℝ :=
  Function.update s i (-s i)

/-- Definitional formula for `flipSpin`. -/
theorem flipSpin_def (s : Fin n → ℝ) (i : Fin n) :
    flipSpin s i = Function.update s i (-s i) := rfl

@[simp, grind =]
theorem flipSpin_apply_self (s : Fin n → ℝ) (i : Fin n) : flipSpin s i i = -s i := by
  rw [flipSpin_def, Function.update_self]

@[simp, grind =]
theorem flipSpin_apply_of_ne (s : Fin n → ℝ) {i j : Fin n} (hji : j ≠ i) :
    flipSpin s i j = s j := by
  rw [flipSpin_def, Function.update_of_ne hji]

/-- Flipping coordinate `i` twice returns `s`. -/
@[simp]
theorem flipSpin_flipSpin (s : Fin n → ℝ) (i : Fin n) : flipSpin (flipSpin s i) i = s := by
  ext j
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Flipping one coordinate preserves the Ising spin property `Optimization.Qubo.IsIsingSpinVec`. -/
theorem isIsingSpinVec_flipSpin {s : Fin n → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s)
    (i : Fin n) : Optimization.Qubo.IsIsingSpinVec (flipSpin s i) := by
  intro j
  by_cases hj : j = i
  · subst hj
    rcases hs j with h1 | hm1
    · right; simp [h1]
    · left; simp [hm1]
  · simpa [hj] using hs j

/-- Expressing `flipSpin s i` as `s - (2 * s i) • Pi.single i 1`. -/
theorem flipSpin_eq_sub_smul_single (s : Fin n → ℝ) (i : Fin n) :
    flipSpin s i = s - (2 * s i) • Pi.single i (1 : ℝ) := by
  ext j
  by_cases hj : j = i
  · subst hj; simp; ring
  · simp [hj]

/-- The Hamming ball of radius `1` around `s` in the spin cube `{-1, 1}^n`. -/
noncomputable def hammingBallOne (s : Fin n → ℝ) : Set (Fin n → ℝ) := by
  classical
  exact {s' | Optimization.Qubo.IsIsingSpinVec s' ∧ hammingDist s s' ≤ 1}

/-- Definitional formula for `hammingBallOne`. -/
theorem hammingBallOne_def (s : Fin n → ℝ) :
    hammingBallOne s = by
      classical exact {s' | Optimization.Qubo.IsIsingSpinVec s' ∧ hammingDist s s' ≤ 1} := rfl

/-- Membership in `hammingBallOne` for an explicit `DecidableEq ℝ` instance. -/
theorem mem_hammingBallOne_iff [DecidableEq ℝ] {s s' : Fin n → ℝ} :
    s' ∈ hammingBallOne s ↔ Optimization.Qubo.IsIsingSpinVec s' ∧ hammingDist s s' ≤ 1 := by
  rw [hammingBallOne_def, Set.mem_ofPred_eq]
  convert Iff.rfl

/-- For an Ising spin vector `s`, every one-spin flip `flipSpin s i` lies in `hammingBallOne s`. -/
theorem flipSpin_mem_hammingBallOne {s : Fin n → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s)
    (i : Fin n) : flipSpin s i ∈ hammingBallOne s := by
  classical
  rw [mem_hammingBallOne_iff]
  refine ⟨isIsingSpinVec_flipSpin hs i, ?_⟩
  have hne : s i ≠ -s i := by
    rcases hs i with h1 | hm1 <;> [rw [h1]; rw [hm1]] <;> norm_num
  have hfilt : (Finset.univ.filter fun j : Fin n ↦ s j ≠ flipSpin s i j) = {i} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hj : j = i
    · subst hj; simp [hne]
    · simp [hj]
  rw [hammingDist, hfilt, Finset.card_singleton]

/-- For an Ising spin vector `s`, `hammingBallOne s` consists exactly of `s` and its one-spin flips
`flipSpin s i`. -/
theorem mem_hammingBallOne_iff_eq_or_flipSpin {s s' : Fin n → ℝ}
    (hs : Optimization.Qubo.IsIsingSpinVec s) :
    s' ∈ hammingBallOne s ↔ s' = s ∨ ∃ i, s' = flipSpin s i := by
  classical
  constructor
  · intro hs'
    rw [mem_hammingBallOne_iff] at hs'
    rcases hs' with ⟨hs'_spin, hdist⟩
    by_cases heq : hammingDist s s' = 0
    · exact Or.inl (hammingDist_eq_zero.mp heq).symm
    · have hcard : (Finset.univ.filter fun j : Fin n ↦ s j ≠ s' j).card = 1 := by
        rw [hammingDist] at hdist heq
        omega
      obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
      refine Or.inr ⟨i, funext fun j ↦ ?_⟩
      by_cases hj : j = i
      · subst hj
        have hmem : j ∈ Finset.univ.filter fun k : Fin n ↦ s k ≠ s' k := by
          rw [hi]; exact Finset.mem_singleton_self j
        have hne : s j ≠ s' j := (Finset.mem_filter.mp hmem).2
        simp only [flipSpin_apply_self]
        rcases hs j with h1 | hm1 <;> rcases hs'_spin j with h1' | hm1'
        · exact absurd (h1.trans h1'.symm) hne
        · rw [h1, hm1']
        · rw [hm1, h1']; norm_num
        · exact absurd (hm1.trans hm1'.symm) hne
      · have hnot : j ∉ Finset.univ.filter fun k : Fin n ↦ s k ≠ s' k := by
          rw [hi, Finset.mem_singleton]; exact hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
        rw [flipSpin_apply_of_ne s hj, hnot]
  · rintro (rfl | ⟨i, rfl⟩)
    · rw [mem_hammingBallOne_iff]
      exact ⟨hs, by simp⟩
    · exact flipSpin_mem_hammingBallOne hs i

/-- A spin vector `s ∈ {-1, 1}^n` is a one-flip local minimum of `isingEnergy J` if its energy
is at most that of every point in `hammingBallOne s`. -/
def IsOneFlipLocalMin (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : Prop :=
  Optimization.Qubo.IsIsingSpinVec s ∧ ∀ s' ∈ hammingBallOne s, isingEnergy J s ≤ isingEnergy J s'

/-- Definitional formula for `IsOneFlipLocalMin`. -/
theorem isOneFlipLocalMin_def (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    IsOneFlipLocalMin J s = (Optimization.Qubo.IsIsingSpinVec s ∧
      ∀ s' ∈ hammingBallOne s, isingEnergy J s ≤ isingEnergy J s') := rfl

@[simp, grind =]
theorem isOneFlipLocalMin_iff (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    IsOneFlipLocalMin J s ↔ Optimization.Qubo.IsIsingSpinVec s ∧
      ∀ s' ∈ hammingBallOne s, isingEnergy J s ≤ isingEnergy J s' := Iff.rfl

/-- The set of one-flip local minima of `isingEnergy J` on `{-1, 1}^n`. -/
def isingLocalMinSet (J : Matrix (Fin n) (Fin n) ℝ) : Set (Fin n → ℝ) :=
  {s | IsOneFlipLocalMin J s}

/-- Definitional formula for `isingLocalMinSet`. -/
theorem isingLocalMinSet_def (J : Matrix (Fin n) (Fin n) ℝ) :
    isingLocalMinSet J = {s | IsOneFlipLocalMin J s} := rfl

@[simp, grind =]
theorem mem_isingLocalMinSet_iff (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    s ∈ isingLocalMinSet J ↔ IsOneFlipLocalMin J s := Iff.rfl

/-- Exact energy change caused by flipping coordinate `i` of `s` for a coupling matrix `J`. -/
theorem isingEnergy_flipSpin_sub {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsCouplingMatrix J)
    (s : Fin n → ℝ) (i : Fin n) :
    isingEnergy J (flipSpin s i) - isingEnergy J s = 2 * s i * (J *ᵥ s) i := by
  let v : Fin n → ℝ := (2 * s i) • Pi.single i (1 : ℝ)
  have hflip : flipSpin s i = s - v := flipSpin_eq_sub_smul_single s i
  have hv_left : v ⬝ᵥ (J *ᵥ s) = 2 * s i * (J *ᵥ s) i := by
    simp [v, smul_dotProduct, single_dotProduct]
  have hv_right : s ⬝ᵥ (J *ᵥ v) = 2 * s i * (J *ᵥ s) i := by
    have hcomm : s ⬝ᵥ (J *ᵥ v) = v ⬝ᵥ (Jᵀ *ᵥ s) := by
      rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose]
    rw [hcomm, hJ.isSymm.eq, hv_left]
  have hv_quad : v ⬝ᵥ (J *ᵥ v) = 0 := by
    simp [v, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, Matrix.mulVec_single,
      single_dotProduct, hJ.diag_zero i]
  have hsub : (s - v) ⬝ᵥ (J *ᵥ (s - v)) =
      s ⬝ᵥ (J *ᵥ s) - s ⬝ᵥ (J *ᵥ v) - v ⬝ᵥ (J *ᵥ s) + v ⬝ᵥ (J *ᵥ v) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    ring
  rw [isingEnergy_def, isingEnergy_def, hflip, hsub, hv_left, hv_right, hv_quad]
  ring

/-- Characterization of one-flip local minima: `s ∈ {-1, 1}^n` is a one-flip local minimum of
`isingEnergy J` if and only if `0 ≤ s i * (J *ᵥ s) i` for every `i`. -/
theorem isOneFlipLocalMin_iff_coord_nonneg {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) (s : Fin n → ℝ) :
    IsOneFlipLocalMin J s ↔
      Optimization.Qubo.IsIsingSpinVec s ∧ ∀ i, 0 ≤ s i * (J *ᵥ s) i := by
  rw [isOneFlipLocalMin_iff]
  refine and_congr_right fun hs ↦ ?_
  constructor
  · intro hmin i
    have hle := hmin (flipSpin s i) (flipSpin_mem_hammingBallOne hs i)
    have hdiff := isingEnergy_flipSpin_sub hJ s i
    linarith
  · intro hnonneg s' hs'
    rcases (mem_hammingBallOne_iff_eq_or_flipSpin hs).mp hs' with rfl | ⟨i, rfl⟩
    · exact le_rfl
    · have hdiff := isingEnergy_flipSpin_sub hJ s i
      linarith [hnonneg i]

/-- At a one-flip local minimum `s`, every coordinate `i` with `(J *ᵥ s) i ≠ 0` matches the sign
of `(J *ᵥ s) i`. -/
theorem coord_eq_sign_of_isOneFlipLocalMin {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) {s : Fin n → ℝ} (hmin : IsOneFlipLocalMin J s)
    {i : Fin n} (hne : (J *ᵥ s) i ≠ 0) :
    s i = if 0 ≤ (J *ᵥ s) i then 1 else -1 := by
  obtain ⟨hs, hcoord⟩ := (isOneFlipLocalMin_iff_coord_nonneg hJ s).mp hmin
  have hi := hcoord i
  split_ifs with hle
  · rcases hs i with h1 | hm1
    · exact h1
    · exfalso; rw [hm1, neg_one_mul] at hi; exact hne (by linarith)
  · rcases hs i with h1 | hm1
    · exfalso; rw [h1, one_mul] at hi; exact hle hi
    · exact hm1

end OneFlipLocalMin

/-! ### Synchronization score -/

section SyncScore

variable {n : ℕ}

/-- Fraction of spin coordinates satisfying the one-flip stationarity inequality
`0 ≤ s i * (J *ᵥ s) i`. -/
noncomputable def syncScore (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) : ℝ := by
  classical
  exact ((Finset.univ.filter fun i : Fin n ↦ 0 ≤ s i * (J *ᵥ s) i).card : ℝ) / n

/-- Definitional formula for `syncScore`. -/
theorem syncScore_def (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    syncScore J s = by
      classical
      exact ((Finset.univ.filter fun i : Fin n ↦ 0 ≤ s i * (J *ᵥ s) i).card : ℝ) / n := rfl

/-- `syncScore` is always nonnegative. -/
theorem syncScore_nonneg (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    0 ≤ syncScore J s := by
  classical
  rw [syncScore_def]
  positivity

/-- `syncScore` is always at most `1`. -/
theorem syncScore_le_one (J : Matrix (Fin n) (Fin n) ℝ) (s : Fin n → ℝ) :
    syncScore J s ≤ 1 := by
  classical
  rw [syncScore_def]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hcard : (Finset.univ.filter fun i : Fin n ↦ 0 ≤ s i * (J *ᵥ s) i).card ≤ n := by
      simpa using Finset.card_filter_le (Finset.univ : Finset (Fin n))
        (fun i ↦ 0 ≤ s i * (J *ᵥ s) i)
    rw [div_le_one (by exact_mod_cast hn)]
    exact_mod_cast hcard

/-- For a nonempty spin system (`0 < n`) and a coupling matrix `J`, `syncScore J s = 1` certifies
that `s` is a one-flip local minimum. -/
theorem syncScore_eq_one_iff (hn : 0 < n) {J : Matrix (Fin n) (Fin n) ℝ} (hJ : IsCouplingMatrix J)
    {s : Fin n → ℝ} (hs : Optimization.Qubo.IsIsingSpinVec s) :
    syncScore J s = 1 ↔ IsOneFlipLocalMin J s := by
  classical
  rw [isOneFlipLocalMin_iff_coord_nonneg hJ, and_iff_right hs, syncScore_def]
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_eq_one_iff_eq hn_pos.ne']
  have hcast :
      ((Finset.univ.filter fun i : Fin n ↦ 0 ≤ s i * (J *ᵥ s) i).card : ℝ) = (n : ℝ) ↔
        (Finset.univ.filter fun i : Fin n ↦ 0 ≤ s i * (J *ᵥ s) i).card = n :=
    Nat.cast_inj
  have hfilt := Finset.card_filter_eq_iff (p := fun i : Fin n ↦ 0 ≤ s i * (J *ᵥ s) i)
    (s := Finset.univ)
  rw [Finset.card_univ, Fintype.card_fin] at hfilt
  simpa [hcast] using hfilt

end SyncScore

/-! ### Rigidity lemma and violation margin -/

section RigidityAndMargin

variable {n : ℕ}

/-- **Rigidity lemma** (without symmetry assumption): if `J` has zero diagonal and
`0 ≤ s i * (J *ᵥ s) i` for all `s ∈ {-1, 1}^n` and all `i`, then `J = 0`. -/
theorem matrix_eq_zero_of_diag_zero_of_forall_isIsingSpinVec_nonneg
    {J : Matrix (Fin n) (Fin n) ℝ} (hdiag : ∀ i, J i i = 0)
    (hpos : ∀ s, Optimization.Qubo.IsIsingSpinVec s → ∀ i, 0 ≤ s i * (J *ᵥ s) i) : J = 0 := by
  have hrow : ∀ s, Optimization.Qubo.IsIsingSpinVec s → ∀ i, (J *ᵥ s) i = 0 := by
    intro s hs i
    let τ : Fin n → ℝ := Function.update (-s) i (s i)
    have hτ_spin : Optimization.Qubo.IsIsingSpinVec τ := by
      intro j
      by_cases hj : j = i
      · subst hj; simpa [τ] using hs j
      · rcases hs j with h1 | hm1
        · right; simp [τ, hj, h1]
        · left; simp [τ, hj, hm1]
    have hsum : (J *ᵥ s) i + (J *ᵥ τ) i = 0 := by
      change (∑ j, J i j * s j) + (∑ j, J i j * τ j) = 0
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : j = i
      · subst hj; simp [hdiag j]
      · simp [τ, hj]
    have h1 : 0 ≤ s i * (J *ᵥ s) i := hpos s hs i
    have h2 : 0 ≤ τ i * (J *ᵥ τ) i := hpos τ hτ_spin i
    have hτi : τ i = s i := Function.update_self i (s i) (-s)
    rw [hτi] at h2
    have hmul : s i * (J *ᵥ s) i = 0 := by
      have : s i * (J *ᵥ s) i + s i * (J *ᵥ τ) i = 0 := by
        calc
          s i * (J *ᵥ s) i + s i * (J *ᵥ τ) i = s i * ((J *ᵥ s) i + (J *ᵥ τ) i) := by ring
          _ = 0 := by rw [hsum, mul_zero]
      linarith
    have hsq : s i ^ 2 = 1 := hs.sq_eq_one i
    calc
      (J *ᵥ s) i = (s i ^ 2) * (J *ᵥ s) i := by rw [hsq, one_mul]
      _ = s i * (s i * (J *ᵥ s) i) := by ring
      _ = 0 := by rw [hmul, mul_zero]
  ext i k
  by_cases hki : k = i
  · subst hki; simp [hdiag k]
  · have h1 := hrow (1 : Fin n → ℝ) Optimization.Qubo.isIsingSpinVec_one i
    have h2 := hrow (flipSpin (1 : Fin n → ℝ) k)
      (isIsingSpinVec_flipSpin Optimization.Qubo.isIsingSpinVec_one k) i
    have hdiff : (J *ᵥ (1 : Fin n → ℝ)) i - (J *ᵥ flipSpin (1 : Fin n → ℝ) k) i = 2 * J i k := by
      change (∑ j, J i j * (1 : Fin n → ℝ) j) -
        (∑ j, J i j * flipSpin (1 : Fin n → ℝ) k j) = 2 * J i k
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single k]
      · simp; ring
      · intro j _ hjk; simp [hjk]
      · intro hk_univ; exact absurd (Finset.mem_univ k) hk_univ
    rw [h1, h2, sub_zero] at hdiff
    simp only [Matrix.zero_apply]
    linarith

/-- **Rigidity lemma**: if `J` is a coupling matrix and every `s ∈ {-1, 1}^n` satisfies
`0 ≤ s i * (J *ᵥ s) i` for all `i`, then `J = 0`. -/
theorem coupling_eq_zero_of_forall_isIsingSpinVec_nonneg {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J)
    (hpos : ∀ s, Optimization.Qubo.IsIsingSpinVec s → ∀ i, 0 ≤ s i * (J *ᵥ s) i) : J = 0 :=
  matrix_eq_zero_of_diag_zero_of_forall_isIsingSpinVec_nonneg hJ.diag_zero hpos

/-- For any nonzero coupling matrix `J`, there exists a violating spin configuration `(s, i)` with
`s i * (J *ᵥ s) i < 0`. -/
theorem exists_violating_spin_of_ne_zero {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) (hne : J ≠ 0) :
    ∃ s i, Optimization.Qubo.IsIsingSpinVec s ∧ s i * (J *ᵥ s) i < 0 := by
  by_contra hno
  push Not at hno
  exact hne (coupling_eq_zero_of_forall_isIsingSpinVec_nonneg hJ fun s hs i ↦ hno s i hs)

/-- For any nonzero coupling matrix `J`, `isingLocalMinSet J` is strictly contained in the full
spin cube `{s | Optimization.Qubo.IsIsingSpinVec s}`. -/
theorem isingLocalMinSet_ssubset_of_ne_zero {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) (hne : J ≠ 0) :
    isingLocalMinSet J ⊂ {s | Optimization.Qubo.IsIsingSpinVec s} := by
  refine ⟨fun s hs ↦ hs.1, ?_⟩
  intro hsub
  obtain ⟨s, i, hs, hlt⟩ := exists_violating_spin_of_ne_zero hJ hne
  have hmin : IsOneFlipLocalMin J s := hsub hs
  have hnn := ((isOneFlipLocalMin_iff_coord_nonneg hJ s).mp hmin).2 i
  linarith

/-- Set of local-field magnitudes `|(J *ᵥ s) i|` over all violating spin pairs `(s, i)`. -/
def isingMarginSet (J : Matrix (Fin n) (Fin n) ℝ) : Set ℝ :=
  {r | ∃ s i, Optimization.Qubo.IsIsingSpinVec s ∧ s i * (J *ᵥ s) i < 0 ∧ r = |(J *ᵥ s) i|}

/-- Definitional formula for `isingMarginSet`. -/
theorem isingMarginSet_def (J : Matrix (Fin n) (Fin n) ℝ) :
    isingMarginSet J =
      {r | ∃ s i, Optimization.Qubo.IsIsingSpinVec s ∧ s i * (J *ᵥ s) i < 0 ∧
        r = |(J *ᵥ s) i|} := rfl

/-- The minimum violation margin `γ(J)` of a coupling matrix `J`. -/
noncomputable def isingMargin (J : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  sInf (isingMarginSet J)

/-- Definitional formula for `isingMargin`. -/
theorem isingMargin_def (J : Matrix (Fin n) (Fin n) ℝ) :
    isingMargin J = sInf (isingMarginSet J) := rfl

/-- For a nonzero coupling matrix `J`, `isingMarginSet J` is nonempty. -/
theorem isingMarginSet_nonempty {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) (hne : J ≠ 0) : (isingMarginSet J).Nonempty := by
  obtain ⟨s, i, hs, hlt⟩ := exists_violating_spin_of_ne_zero hJ hne
  exact ⟨|(J *ᵥ s) i|, s, i, hs, hlt, rfl⟩

private lemma finite_csInf_mem {s : Set ℝ} (hfin : s.Finite) (hne : s.Nonempty) : sInf s ∈ s := by
  let t : Finset ℝ := hfin.toFinset
  have htne : t.Nonempty := hfin.toFinset_nonempty.mpr hne
  have hmin_mem : t.min' htne ∈ s := hfin.mem_toFinset.mp (t.min'_mem htne)
  have hle : sInf s ≤ t.min' htne := csInf_le hfin.bddBelow hmin_mem
  have hge : t.min' htne ≤ sInf s := le_csInf hne fun x hx ↦ t.min'_le x (hfin.mem_toFinset.mpr hx)
  rwa [le_antisymm hle hge]

/-- `isingMarginSet J` is finite because the Ising spin cube is finite. -/
theorem isingMarginSet_finite (J : Matrix (Fin n) (Fin n) ℝ) : (isingMarginSet J).Finite := by
  have hspin : {s : Fin n → ℝ | Optimization.Qubo.IsIsingSpinVec s}.Finite := by
    classical
    let f : (Fin n → Bool) → (Fin n → ℝ) := fun b i ↦ if b i then 1 else -1
    refine (Set.finite_range f).subset fun s hs ↦ ?_
    refine ⟨fun i ↦ decide (s i = 1), funext fun i ↦ ?_⟩
    rcases hs i with h1 | hm1
    · simp [f, h1]
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [f, hm1, hne]
  have hprod : ({s : Fin n → ℝ | Optimization.Qubo.IsIsingSpinVec s} ×ˢ
      (Set.univ : Set (Fin n))).Finite := hspin.prod Set.finite_univ
  refine (hprod.image fun p : (Fin n → ℝ) × Fin n ↦ |(J *ᵥ p.1) p.2|).subset ?_
  rintro r ⟨s, i, hs, _, rfl⟩
  exact ⟨(s, i), ⟨hs, Set.mem_univ i⟩, rfl⟩

/-- For a nonzero coupling matrix `J`, `isingMargin J` belongs to `isingMarginSet J`. -/
theorem isingMargin_mem_isingMarginSet {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) (hne : J ≠ 0) : isingMargin J ∈ isingMarginSet J := by
  have hneSet := isingMarginSet_nonempty hJ hne
  have hfin := isingMarginSet_finite J
  rw [isingMargin_def]
  exact finite_csInf_mem hfin hneSet

/-- For every nonzero coupling matrix `J`, `0 < isingMargin J`. -/
theorem isingMargin_pos {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) (hne : J ≠ 0) : 0 < isingMargin J := by
  obtain ⟨s, i, _, hlt, heq⟩ := isingMargin_mem_isingMarginSet hJ hne
  have hne_zero : (J *ᵥ s) i ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  rw [heq]
  exact abs_pos.mpr hne_zero

/-- Every violating spin pair `(s, i)` satisfies `isingMargin J ≤ |(J *ᵥ s) i|`. -/
theorem isingMargin_le_of_lt {J : Matrix (Fin n) (Fin n) ℝ} {s : Fin n → ℝ}
    (hs : Optimization.Qubo.IsIsingSpinVec s) {i : Fin n} (hlt : s i * (J *ᵥ s) i < 0) :
    isingMargin J ≤ |(J *ᵥ s) i| := by
  rw [isingMargin_def]
  exact csInf_le (isingMarginSet_finite J).bddBelow ⟨s, i, hs, hlt, rfl⟩

/-- Positive scalar homogeneity of the violation margin: `isingMargin (c • J) = c * isingMargin J`
for `0 < c`. -/
theorem isingMargin_smul {J : Matrix (Fin n) (Fin n) ℝ} {c : ℝ} (hc : 0 < c) :
    isingMargin (c • J) = c * isingMargin J := by
  have himage : isingMarginSet (c • J) = (fun r ↦ c * r) '' isingMarginSet J := by
    ext r
    constructor
    · rintro ⟨s, i, hs, hlt, rfl⟩
      rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul] at hlt ⊢
      have hlt' : s i * (J *ᵥ s) i < 0 := by
        have : s i * (c * (J *ᵥ s) i) = c * (s i * (J *ᵥ s) i) := by ring
        rw [this] at hlt
        exact (mul_neg_iff.mp hlt).elim
          (fun ⟨_, h⟩ ↦ h) (fun ⟨hc', _⟩ ↦ absurd hc' (not_lt.mpr hc.le))
      refine ⟨|(J *ᵥ s) i|, ⟨s, i, hs, hlt', rfl⟩, ?_⟩
      rw [abs_mul, abs_of_pos hc]
    · rintro ⟨r', ⟨s, i, hs, hlt, rfl⟩, rfl⟩
      refine ⟨s, i, hs, ?_, ?_⟩
      · rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
        have : s i * (c * (J *ᵥ s) i) = c * (s i * (J *ᵥ s) i) := by ring
        rw [this]
        exact mul_neg_of_pos_of_neg hc hlt
      · rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc]
  rw [isingMargin_def, isingMargin_def, himage]
  by_cases hne : (isingMarginSet J).Nonempty
  · have hbdd : BddBelow (isingMarginSet J) := (isingMarginSet_finite J).bddBelow
    have hbdd_im : BddBelow ((fun r ↦ c * r) '' isingMarginSet J) :=
      ((isingMarginSet_finite J).image _).bddBelow
    refine le_antisymm ?_ ?_
    · rw [← div_le_iff₀' hc]
      refine le_csInf hne fun x hx ↦ ?_
      rw [div_le_iff₀' hc]
      exact csInf_le hbdd_im ⟨x, hx, rfl⟩
    · refine le_csInf (hne.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hc.le
  · rw [Set.not_nonempty_iff_eq_empty] at hne
    simp [hne]

/-- For an integer coupling matrix `K ≠ 0` with zero diagonal,
`1 ≤ isingMargin (K.map Int.cast)`. -/
theorem one_le_isingMargin_of_int {K : Matrix (Fin n) (Fin n) ℤ}
    (hdiag : ∀ i, K i i = 0) (hne : K ≠ 0) :
    (1 : ℝ) ≤ isingMargin (K.map (Int.cast : ℤ → ℝ)) := by
  let J : Matrix (Fin n) (Fin n) ℝ := K.map (Int.cast : ℤ → ℝ)
  have hJ_diag : ∀ i, J i i = 0 := fun i ↦ by simp [J, hdiag i]
  have hJ_ne : J ≠ 0 := by
    intro h0
    apply hne
    ext i j
    have hij := congrFun (congrFun h0 i) j
    simpa [J] using hij
  have hnonempty : (isingMarginSet J).Nonempty := by
    by_contra hno
    rw [Set.not_nonempty_iff_eq_empty] at hno
    have hpos : ∀ s, Optimization.Qubo.IsIsingSpinVec s → ∀ i, 0 ≤ s i * (J *ᵥ s) i := by
      intro s hs i
      by_contra hlt
      push Not at hlt
      have : |(J *ᵥ s) i| ∈ isingMarginSet J := ⟨s, i, hs, hlt, rfl⟩
      rw [hno] at this
      exact this
    exact hJ_ne (matrix_eq_zero_of_diag_zero_of_forall_isIsingSpinVec_nonneg hJ_diag hpos)
  obtain ⟨s, i, hs, hlt, heq⟩ := finite_csInf_mem (isingMarginSet_finite J) hnonempty
  rw [← isingMargin_def] at heq
  let sInt : Fin n → ℤ := fun j ↦ if s j = 1 then 1 else -1
  have hs_cast : ∀ j, s j = (sInt j : ℝ) := fun j ↦ by
    rcases hs j with h1 | hm1
    · simp [sInt, h1]
    · simp [sInt, hm1]
  have hmul : (J *ᵥ s) i = ((K *ᵥ sInt) i : ℝ) := by
    change ∑ j, (K i j : ℝ) * s j = ((∑ j, K i j * sInt j : ℤ) : ℝ)
    push_cast
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hs_cast j]
  have hne_int : (K *ᵥ sInt) i ≠ 0 := by
    intro h0
    have h0R : (J *ᵥ s) i = 0 := by rw [hmul, h0, Int.cast_zero]
    rw [h0R, mul_zero] at hlt
    exact lt_irrefl 0 hlt
  have habs_int : (1 : ℤ) ≤ |(K *ᵥ sInt) i| := Int.one_le_abs hne_int
  have habs_real : (1 : ℝ) ≤ |(J *ᵥ s) i| := by
    rw [hmul, ← Int.cast_abs]
    exact_mod_cast habs_int
  linarith

/-- **Finite-precision lower bound on `isingMargin`**: if `J` is a nonzero coupling matrix
representable as `10^(-b) • K` for an integer matrix `K`, then `10^(-b) ≤ isingMargin J`. -/
theorem lsb_le_isingMargin {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) (hJ_ne : J ≠ 0) (b : ℤ) (K : Matrix (Fin n) (Fin n) ℤ)
    (hK : J = (10 : ℝ) ^ (-b) • K.map (Int.cast : ℤ → ℝ)) :
    (10 : ℝ) ^ (-b) ≤ isingMargin J := by
  have hpow_pos : (0 : ℝ) < (10 : ℝ) ^ (-b) := zpow_pos (by norm_num) (-b)
  have hK_diag : ∀ i, K i i = 0 := fun i ↦ by
    have hii := congrFun (congrFun hK i) i
    rw [hJ.diag_zero i, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hii
    rcases mul_eq_zero.mp hii.symm with h0 | h0
    · exact absurd h0 hpow_pos.ne'
    · exact Int.cast_eq_zero.mp h0
  have hK_ne : K ≠ 0 := by
    intro hK0
    apply hJ_ne
    rw [hK, hK0]
    ext i j
    simp
  rw [hK, isingMargin_smul hpow_pos]
  calc
    (10 : ℝ) ^ (-b) = (10 : ℝ) ^ (-b) * 1 := (mul_one _).symm
    _ ≤ (10 : ℝ) ^ (-b) * isingMargin (K.map (Int.cast : ℤ → ℝ)) :=
        mul_le_mul_of_nonneg_left (one_le_isingMargin_of_int hK_diag hK_ne) hpow_pos.le

/-- For half-integer coupling matrices `J = (1 / 2) • K` (such as unweighted MAX-CUT couplings),
`1 / 2 ≤ isingMargin J`. -/
theorem half_le_isingMargin_of_half_int {J : Matrix (Fin n) (Fin n) ℝ}
    (hJ : IsCouplingMatrix J) (hJ_ne : J ≠ 0) (K : Matrix (Fin n) (Fin n) ℤ)
    (hK : J = (1 / 2 : ℝ) • K.map (Int.cast : ℤ → ℝ)) :
    (1 / 2 : ℝ) ≤ isingMargin J := by
  have hhalf_pos : (0 : ℝ) < (1 / 2 : ℝ) := by norm_num
  have hK_diag : ∀ i, K i i = 0 := fun i ↦ by
    have hii := congrFun (congrFun hK i) i
    rw [hJ.diag_zero i, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply] at hii
    have hcast : ((K i i : ℤ) : ℝ) = 0 := by linarith
    exact Int.cast_eq_zero.mp hcast
  have hK_ne : K ≠ 0 := by
    intro hK0
    apply hJ_ne
    rw [hK, hK0]
    ext i j
    simp
  rw [hK, isingMargin_smul hhalf_pos]
  linarith [one_le_isingMargin_of_int hK_diag hK_ne]

end RigidityAndMargin

/-! ### Two-spin ferromagnetic sanity witness -/

section Witnesses

/-- Standard two-spin ferromagnetic coupling matrix `[[0, 1], [1, 0]]`. -/
def ferroTwoMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Definitional formula for `ferroTwoMatrix`. -/
theorem ferroTwoMatrix_def : ferroTwoMatrix = Matrix.of ![![0, 1], ![1, 0]] := rfl

@[simp, grind =]
theorem ferroTwoMatrix_apply (i j : Fin 2) :
    ferroTwoMatrix i j = (![![0, 1], ![1, 0]] : Fin 2 → Fin 2 → ℝ) i j := rfl

/-- Positive and negative `Fin 2` witness on the two-spin ferromagnet: `J` is a nonzero coupling
matrix with `![1, 1]` a one-flip local minimum, `![1, -1]` violating one-flip optimality, and
`isingMargin J = 1`. -/
theorem ferroTwoMatrix_witness :
    IsCouplingMatrix ferroTwoMatrix ∧ ferroTwoMatrix ≠ 0 ∧
      IsOneFlipLocalMin ferroTwoMatrix ![1, 1] ∧
      ¬ IsOneFlipLocalMin ferroTwoMatrix ![1, -1] ∧
      isingMargin ferroTwoMatrix = 1 := by
  have hJ : IsCouplingMatrix ferroTwoMatrix := by
    refine ⟨?_, fun i ↦ by fin_cases i <;> simp [ferroTwoMatrix]⟩
    ext i j
    fin_cases i <;> fin_cases j <;> simp [ferroTwoMatrix]
  have hne : ferroTwoMatrix ≠ 0 := by
    intro h0
    have h01 := congrFun (congrFun h0 0) 1
    simp [ferroTwoMatrix] at h01
  have hmin : IsOneFlipLocalMin ferroTwoMatrix ![1, 1] := by
    rw [isOneFlipLocalMin_iff_coord_nonneg hJ]
    refine ⟨fun i ↦ by fin_cases i <;> [exact Or.inl rfl; exact Or.inl rfl], fun i ↦ ?_⟩
    fin_cases i <;> simp [ferroTwoMatrix, Matrix.mulVec, dotProduct]
  have hnot : ¬ IsOneFlipLocalMin ferroTwoMatrix ![1, -1] := by
    rw [isOneFlipLocalMin_iff_coord_nonneg hJ]
    intro ⟨_, hc⟩
    have h0 := hc 0
    simp [ferroTwoMatrix, Matrix.mulVec, dotProduct] at h0
    norm_num at h0
  have hgamma : isingMargin ferroTwoMatrix = 1 := by
    refine le_antisymm ?_ ?_
    · have hs : Optimization.Qubo.IsIsingSpinVec ![(1 : ℝ), -1] := fun i ↦ by
        fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      have hlt : (![(1 : ℝ), -1] 0) * (ferroTwoMatrix *ᵥ ![(1 : ℝ), -1]) 0 < 0 := by
        simp [ferroTwoMatrix, Matrix.mulVec, dotProduct]
      have hle := isingMargin_le_of_lt hs hlt
      simpa [ferroTwoMatrix, Matrix.mulVec, dotProduct] using hle
    · have hK : ferroTwoMatrix = (10 : ℝ) ^ (-(0 : ℤ)) •
          (Matrix.of ![![0, 1], ![1, 0]] : Matrix (Fin 2) (Fin 2) ℤ).map Int.cast := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [ferroTwoMatrix]
      simpa using lsb_le_isingMargin hJ hne 0 (Matrix.of ![![0, 1], ![1, 0]]) hK
  exact ⟨hJ, hne, hmin, hnot, hgamma⟩

end Witnesses

end Papers.arxiv_2606_30333
